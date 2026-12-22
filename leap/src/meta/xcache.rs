//! Instance answers reused across declarations. Lean caches `synthInstance?` per declaration, keyed by the
//! goal and the local instances; across declarations the same problem comes back with other free variables
//! and metavariables. Here a problem is keyed by its goal and local instances with free variables and
//! metavariables numbered by first occurrence, the types and values of those variables, the instance scope,
//! the options that change unification, and the synthPending depth. Keys and answers are serialized, since
//! a declaration's terms are discarded after it.
//!
//! A declaration must not see its target, which is hidden. An answer is stored with the constants the
//! declaration that found it had looked up (by then or later, with all their prefixes), which include all its
//! search consulted directly or through the declaration's own caches, and a declaration whose target is among
//! them does not read it: a search elsewhere depends on an instance only by trying it, which looks it up. A
//! search that tried to look up its own declaration's target is not stored, nor one that had a hidden instance
//! among its candidates, which elsewhere it would have had. Nor is a search that started others inside it
//! (`synthPending` while unifying): those read and filled the declaration's own cache, whose answers Lean reuses
//! for later goals equal up to binder names, binder names included, which an answer replayed elsewhere would skip.
//!
//! The key assumes the instances, unification hints and reducibility statuses the answers were found under. A change
//! to the instances or the hints clears every answer, as it drops stock's persistent tier (`Environment.synthCache`).
//! A change to a constant's reducibility keeps the answers stored before that constant was added, which no search could
//! have observed, as stock keeps an entry whose logged declaration changes are all about later declarations
//! (`Environment.checkDeclChangeLog`); any other change to the reducibility statuses clears them.
use super::Meta;
use super::synth::Cached;
use crate::expr::{BI, E, Expr};
use crate::level::{LNode, Level};
use crate::name::Name;
use rustc_hash::FxHashMap;
use std::rc::Rc;

/// Append-only set backed by a shared base (`Arc`) and a small local overlay, so cloning for view switches
/// (`XCache::environment`) or mutating in a forked lane never clones or CoWs the inherited base table.
#[derive(Clone, Default)]
struct LayeredSet {
    base: std::sync::Arc<rustc_hash::FxHashSet<Name>>,
    own: im::HashSet<Name, rustc_hash::FxBuildHasher>,
    frozen: bool,
}

impl LayeredSet {
    #[inline]
    fn contains(&self, key: &Name) -> bool {
        self.base.contains(key) || (!self.own.is_empty() && self.own.contains(key))
    }

    #[inline]
    fn insert(&mut self, key: Name) {
        if self.contains(&key) { return; }
        if !self.frozen && self.own.is_empty() && let Some(base) = std::sync::Arc::get_mut(&mut self.base) {
            base.insert(key);
        } else {
            self.own.insert(key);
        }
    }

    fn freeze_for_lane(&mut self) {
        self.frozen = true;
    }
}

#[derive(Clone)]
struct XEntry {
    answer: Option<Rc<XAnswer>>,
    subtree_classes: u64,
    found: super::Found,
    consts: u32,
    stored: u64,
    /// `(class, class_sig)` for every class consulted during the search (or `(Name::ANON, all_classes_sig)`
    /// when none were recorded, e.g. direct test seeding).
    class_sigs: Box<[(Name, u64)]>,
    consulted_hints: bool,
    /// `maxSynthPendingDepth` value if the search actually read it via `synthPending`.
    read_pending_depth: Option<u32>,
    /// `Meta::overlay_hints_sig` when the entry was stored.
    hints_sig: u64,
    /// `Meta::overlay_red_hash` when the entry was stored (0 when no overlay reducibility changes were active).
    overlay_red_hash: u64,
    /// Active `branch_view` when the entry was stored (`None` when not branch-viewing).
    branch_view: Option<super::BranchView>,
    /// Whether the entry was computed under a custom `canUnfold` predicate (cleared at command end).
    has_custom_unfold: bool,
}

#[derive(Clone)]
struct RelevantEntry {
    classes: Box<[Name]>,
    rel_toks: Option<Rc<[u32]>>,
    entry: XEntry,
}

/// The instance registrations and rollback position at a command boundary.
/// Answers, in-progress search keys and dependency tracking stay in the evaluator.
#[derive(Clone)]
pub(super) struct Registrations {
    stored: u64,
    red_version: u64,
    inst_prefixes: LayeredSet,
    scoped: LayeredSet,
}

impl Registrations {
    pub(super) fn cache(&self) -> XCache {
        XCache { red_version: self.red_version, inst_prefixes: self.inst_prefixes.clone(),
            scoped: self.scoped.clone(), stores: self.stored, ..XCache::default() }
    }
}

#[derive(Clone, Default)]
pub struct XCache {
    /// Cached answers keyed by normalized goal + local-instance tokens, with a small bucket per key so entries
    /// under distinct per-class instance signatures (e.g. before/after `open N`) coexist.
    map: FxHashMap<Box<[u32]>, Vec<XEntry>>,
    /// Type-only index for `.noMVars` queries (Lean 4.37's `relevant` tier): answers keyed by the goal type alone
    /// and checked against only the local instances whose classes the search consulted.
    relevant: FxHashMap<Box<[u32]>, Vec<RelevantEntry>>,
    /// The version of the reducibility statuses (`info::Reducibility::version`) the answers were found under.
    pub(crate) red_version: u64,
    /// The hidden target last checked, and whether it is an instance or a prefix of one.
    hidden_inst: Option<(Name, bool)>,
    /// The instances' names and all their prefixes.
    inst_prefixes: LayeredSet,
    /// The serialized local instances of the contexts met in this declaration (see `xkey`), exact (`[0]`) and alpha (`[1]`).
    inst_blocks: [FxHashMap<Vec<u32>, Rc<InstBlock>>; 2],
    /// The shapes of the terms keys met in this declaration (`None`: a term no key writes), exact (`[0]`) and alpha (`[1]`).
    shaped: [FxHashMap<Expr, Option<Shaped>>; 2],
    /// The declaration `inst_blocks` and `shaped` belong to, by its set of looked-up constants, and the first term
    /// made after the checkpoint then (a term before it is written by its id).
    blocks_of: (super::Found, u32, u64),
    /// The interned shapes, which the keys in `map` name, and their generation: keys of an earlier one name shapes
    /// since forgotten.
    shapes: FxHashMap<Box<[u32]>, u32>,
    shape_generation: u32,
    shape_info: Vec<ShapeInfo>,
    shape_toks: Vec<u32>,
    /// The namespaces that have scoped instances.
    scoped: LayeredSet,
    pub hits: u64,
    pub stores: u64,
    /// Answers not read because the declaration that found them looked up the hidden target.
    pub refused: u64,
    /// Reusable scratch buffers for DAG answer serialization and deserialization (always empty outside those calls).
    answer_seen: FxHashMap<Expr, u32>,
    answer_memo: Vec<Expr>,
    answer_toks: Vec<u32>,
}

/// A block's tokens, variables, universe metavariables, and how many more tokens it has written as a tree.
type InstBlock = (Vec<u32>, Vec<(bool, u32)>, Vec<u32>, i64);

impl XCache {
    pub(super) fn with_red_version(red_version: u64) -> Self {
        Self { red_version, ..Self::default() }
    }
    /// Whether namespace `ns` has scoped instances.
    pub(super) fn has_scoped(&self, ns: &Name) -> bool {
        self.scoped.contains(ns)
    }
    /// Keep only the answers stored while the environment had at most `index` constants: those found before the constant
    /// at `index` was added, which no search they came from could have observed. A change to that constant's
    /// reducibility leaves them valid, as stock's persistent tier keeps an entry whose logged declaration changes are
    /// all about declarations added after it (`Environment.checkDeclChangeLog`).
    pub(crate) fn keep_older_than(&mut self, index: usize) {
        self.map.retain(|_, entries| {
            entries.retain(|e| e.consts as usize <= index);
            !entries.is_empty()
        });
        self.relevant.retain(|_, entries| {
            entries.retain(|r| r.entry.consts as usize <= index);
            !entries.is_empty()
        });
    }
    /// Drop only the cached answers whose search consulted unification hints (Lean 4.37's
    /// `unificationHintsExtension` dependency tracking).
    pub(crate) fn drop_consulted_hints(&mut self) {
        self.map.retain(|_, entries| {
            entries.retain(|e| !e.consulted_hints);
            !entries.is_empty()
        });
        self.relevant.retain(|_, entries| {
            entries.retain(|r| !r.entry.consulted_hints);
            !entries.is_empty()
        });
    }
    /// Drop entries computed under a custom `canUnfold` predicate (called at command end so closure
    /// addresses cannot be reused across commands).
    pub(crate) fn clear_custom_unfold(&mut self) {
        self.map.retain(|_, entries| {
            entries.retain(|e| !e.has_custom_unfold);
            !entries.is_empty()
        });
        self.relevant.retain(|_, entries| {
            entries.retain(|r| !r.entry.has_custom_unfold);
            !entries.is_empty()
        });
    }
    /// Drop the answers kept for later declarations.
    pub fn clear_answers(&mut self) {
        crate::shared::clear_map(&mut self.map);
        crate::shared::clear_map(&mut self.relevant);
        crate::shared::clear_map(&mut self.shapes);
        crate::shared::clear_vec(&mut self.shape_info);
        self.shape_generation += 1;
        for b in &mut self.inst_blocks { crate::shared::clear_map(b); }
        for s in &mut self.shaped { crate::shared::clear_map(s); }
    }
}

struct XAnswer {
    expr: Box<[u32]>,
    num_mvars: u32,
    lparams: Box<[Name]>,
    size: u32,
    dag: bool,
}

/// A problem's key, and its variables in key order: free variables and metavariables (`true` for free
/// variables), and universe metavariables.
#[derive(Clone)]
pub struct XKey {
    /// The generation of the shapes `toks` names.
    generation: u32,
    pub(super) alpha: bool,
    toks: Vec<u32>,
    vars: Vec<(bool, u32)>,
    lvars: Vec<u32>,
}

/// A term's shape: its tokens as a tree (`ser`) with its variables and universe metavariables numbered by first
/// occurrence in it and each subterm written by its shape and where its variables are in the term's, interned. Two
/// terms' trees are equal under a numbering exactly when their shapes are equal and their variables are numbered
/// alike: a key writes a term by its shape and the numbers of its variables, as long as a key with the tree.
#[derive(Clone)]
struct Shaped {
    id: u32,
    vars: Option<Rc<[(bool, u32)]>>,
    lvars: Option<Rc<[u32]>>,
}

/// Of a shape: its tree's number of tokens, and where in it the last subterm starts.
#[derive(Clone)]
struct ShapeInfo {
    len: u64,
    last: u64,
}

/// The tag of a term written by its shape.
const SHAPE: u32 = 16;
/// The tag of a shared subterm back-reference inside a DAG-encoded [`XAnswer`].
const ANSWER_REF: u32 = 17;
/// Maximum token count serialized as a plain tree before falling back to DAG encoding.
const TREE_ANSWER_BUDGET: usize = 256;

const TC_FVAR_BASE: u32 = 0xF000_0000;

/// The most tokens a key has: a larger problem's answer is not shared across declarations.
const MAX_KEY_TOKENS: usize = 1 << 20;

impl Meta {
    /// The indexes of the environment's instances that sharing across declarations consults; built with the
    /// environment, as they depend only on it.
    pub fn prepare_instance_indexes(&mut self) {
        let registered = self.info.instances.len() - self.local.local_count;
        for i in self.local.base..registered {
            let i = self.info.instances.at(i);
            let mut n = i.name;
            while n != Name::ANON && !self.xcache.inst_prefixes.contains(&n) {
                self.xcache.inst_prefixes.insert(n);
                n = self.st.names.prefix(n);
            }
            if let Some(ns) = i.scope && !self.xcache.scoped.contains(&ns) { self.xcache.scoped.insert(ns); }
        }
        self.prepare_instance_lparams();
        self.prepare_local_instances(registered);
    }

    /// Count `n` and its prefixes among the instances' names, for a local instance.
    pub(super) fn note_instance_name(&mut self, n: Name) {
        let mut n = n;
        while n != Name::ANON && !self.xcache.inst_prefixes.contains(&n) {
            self.xcache.inst_prefixes.insert(n);
            n = self.st.names.prefix(n);
        }
        self.xcache.hidden_inst = None;
    }

    /// Starts a computation whose result may be shared with later declarations (see `shared_end`).
    pub fn shared_begin(&mut self) -> bool {
        self.searching += 1;
        self.searched_hidden.replace(false)
    }
    /// Ends the computation `shared_begin` started, given its mark: the constants this declaration has looked
    /// up, by then or later, under which the result may be shared, or `None` when it tried to look up the hidden
    /// target.
    pub fn shared_end(&mut self, outer: bool) -> Option<super::Found> {
        self.searching -= 1;
        let hidden = self.searched_hidden.replace(outer || self.searched_hidden.get());
        (!hidden).then(|| self.found.clone())
    }
    /// Whether a result shared under `found` may be used in this declaration: no hidden constant is among them,
    /// and the declaration that stored it did not read an auxiliary declaration of its own.
    pub fn shared_readable(&self, found: &super::Found) -> bool {
        !found.borrow().aux && self.shared_readable_without_aux(found)
    }
    /// [`Meta::shared_readable`] for a result whose computation read no auxiliary declaration of the declaration that
    /// made it (`shared_end` gives none for one that did), so that one it read later does not matter.
    pub fn shared_readable_without_aux(&self, found: &super::Found) -> bool {
        let f = found.borrow();
        !self.hidden_names().any(|h| f.contains(h))
            && (!self.branch_viewing || !self.branch_view.keys().any(|&n| f.contains(n)))
    }

    /// Whether a hidden constant is an instance or a prefix of one, so that it may hide instances.
    pub(crate) fn hidden_may_be_instance(&mut self) -> bool {
        let Some(h) = self.hidden else { return false };
        if let Some((n, inst)) = self.xcache.hidden_inst
            && n == h
        {
            return inst;
        }
        let inst = self.hidden_names().any(|h| self.xcache.inst_prefixes.contains(&h));
        self.xcache.hidden_inst = Some((h, inst));
        inst
    }

    pub(crate) fn xkey(&mut self, key_ty: Expr, insts: &[u32], alpha_ok: bool) -> Option<XKey> {
        // Stock 4.36/4.37 persists and normalizes `.noMVars` top-level queries (no expression/level metavariables
        // before out-param erasure, and no let-bound fvars or unassigned-mvar fvar types) with `BEq`. If a
        // `.noMVars` query cannot be normalized (bails on let-bound fvar or unassigned mvar in fvar type), stock
        // does not share it across contexts either — do not fall back to `alpha = false`.
        self.xkey_mode(key_ty, insts, alpha_ok)
    }

    fn xkey_mode(&mut self, key_ty: Expr, insts: &[u32], alpha: bool) -> Option<XKey> {
        // The local instances and the variables they mention, the same for every problem in this context, then
        // the goal and the variables it adds.
        // The key is the tree's tokens with each term written by its shape (`Shaped`); `extra` counts the tokens the
        // tree has more (or fewer), for its size limit.
        let checkpoint = self.st.ex.checkpoint_lens().0;
        let alias_ver = self.st.fvar_alias_ver;
        if !Rc::ptr_eq(&self.xcache.blocks_of.0, &self.found)
            || self.xcache.blocks_of.1 != checkpoint
            || self.xcache.blocks_of.2 != alias_ver
        {
            for b in &mut self.xcache.inst_blocks { b.clear(); }
            for s in &mut self.xcache.shaped { s.clear(); }
            self.xcache.blocks_of = (self.found.clone(), checkpoint, alias_ver);
        }
        let slot = alpha as usize;
        let aliased = !self.st.fvar_alias.is_empty();
        let (mut toks, mut vars, mut lvars, mut extra) = match (!aliased).then(|| self.xcache.inst_blocks[slot].get(insts)).flatten() {
            Some(b) => (b.0.clone(), b.1.clone(), b.2.clone(), b.3),
            None => {
                let mut toks = Vec::with_capacity(64);
                let mut vars: Vec<(bool, u32)> = if aliased {
                    insts.iter().map(|&x| (true, self.st.fvar_root(x))).collect()
                } else {
                    insts.iter().map(|&x| (true, x)).collect()
                };
                let mut lvars: Vec<u32> = Vec::new();
                let mut extra = 0;
                self.ser_vars(0, &mut toks, &mut vars, &mut lvars, &mut extra, alpha)?;
                if alpha && (!lvars.is_empty() || vars.iter().any(|v| !v.0)) {
                    return None;
                }
                // Types with metavariables may change; others are fixed for the declaration.
                if !aliased && lvars.is_empty() && vars.iter().all(|v| v.0) {
                    self.xcache.inst_blocks[slot].insert(insts.to_vec(), Rc::new((toks.clone(), vars.clone(), lvars.clone(), extra)));
                }
                (toks, vars, lvars, extra)
            }
        };
        toks.push(u32::MAX - 2);
        let from = vars.len();
        self.ser_key(key_ty, &mut toks, &mut vars, &mut lvars, &mut extra, alpha)?;
        self.ser_vars(from, &mut toks, &mut vars, &mut lvars, &mut extra, alpha)?;
        if alpha && (!lvars.is_empty() || vars.iter().any(|v| !v.0)) {
            return None;
        }
        toks.push(u32::MAX);
        for &u in &lvars {
            toks.push(self.depth.saturating_sub(self.lmvars[u as usize].depth));
        }
        // Level normalization orders metavariables by creation order. A goal renamed by first
        // occurrence can reuse an answer only when the renaming also preserves that order.
        if lvars.len() > 1 {
            let mut order: smallvec::SmallVec<[u32; 4]> = (0..lvars.len() as u32).collect();
            order.sort_unstable_by_key(|&i| lvars[i as usize]);
            toks.extend(order);
        }
        toks.push(u32::MAX - 1);
        toks.push(self.synth.pending_depth);
        toks.push(self.cfg.bits());
        // Whether a let variable of the context unfolds.
        toks.push(self.zeta_delta as u32);
        toks.push(self.opts.synth_options_key() as u32);
        // Stock keys its cache by the size limit and by whether `Meta.synthInstance` traces, so that a traced search
        // is not answered by one that was not.
        toks.extend([self.opts.synth_max_size as u32, (self.opts.synth_max_size >> 32) as u32]);
        toks.push(self.opts.trace_meta.enabled(super::trace::Class::Synth) as u32);
        if self.can_unfold_id != 0 {
            toks.extend([self.can_unfold_id as u32, (self.can_unfold_id >> 32) as u32]);
        }
        // Per-class instance changes (`Open`, `Local`, `Erase`, `View`, global registrations) are validated against
        // each entry's consulted `class_sigs`; unresolved erasures and non-const-head view leaves bump `global_sig`.
        toks.extend([self.local.global_sig as u32, (self.local.global_sig >> 32) as u32]);
        toks.push(self.public_scope() as u32);
        toks.push(alpha as u32);
        Some(XKey { generation: self.xcache.shape_generation, alpha, toks, vars, lvars })
    }

    /// The types (and values, kinds and depths) of the variables from `vars[from]` on, adding the variables
    /// they mention.
    fn ser_vars(&mut self, from: usize, toks: &mut Vec<u32>, vars: &mut Vec<(bool, u32)>, lvars: &mut Vec<u32>, extra: &mut i64, alpha: bool) -> Option<()> {
        let mut k = from;
        while k < vars.len() {
            let (fv, i) = vars[k];
            toks.push(u32::MAX);
            if fv {
                let decl_id = if self.st.fvar_alias.is_empty() { i } else { self.local_fvar(self.lctx, i).unwrap_or(i) };
                let d = &self.fvars[decl_id as usize];
                let (ty, has_dep_val, has_any_val, bi) = (d.ty, d.val.is_some() && !d.nondep, d.val.is_some(), d.bi);
                if alpha && has_dep_val {
                    return None;
                }
                let val = if !alpha && has_any_val { self.fvar_val(decl_id) } else { None };
                let ty = self.instantiate_mvars(ty);
                if alpha && self.st.ex.has_any_mvar(ty) {
                    return None;
                }
                // Building a cross-declaration key is optional. Expanding a delayed proof
                // here can repeat the whole enclosing proof for every instance subgoal,
                // spending the search budget before the key even reaches its size check.
                if val.is_some_and(|v| self.st.ex.has_mvar(v)) {
                    return None;
                }
                let val = val.map(|v| self.instantiate_mvars(v));
                if !alpha {
                    toks.push(bi_code(bi));
                }
                self.ser_key(ty, toks, vars, lvars, extra, alpha)?;
                if let Some(v) = val {
                    self.ser_key(v, toks, vars, lvars, extra, alpha)?;
                }
            } else {
                if alpha {
                    return None;
                }
                let ty = self.mvar_ty(i);
                let d = &self.mvars[i as usize];
                let (kind, depth) = (d.kind, d.depth);
                let ty = self.instantiate_mvars(ty);
                toks.push(kind as u32);
                toks.push(self.depth.saturating_sub(depth));
                if self.assignment(i).is_some() || self.dassign.contains_key(&i) {
                    return None;
                }
                self.ser_key(ty, toks, vars, lvars, extra, alpha)?;
            }
            k += 1;
        }
        Some(())
    }

    fn entry_class_sigs_match(&self, e: &XEntry) -> bool {
        e.class_sigs.iter().all(|&(cls, sig)| {
            if cls == Name::ANON {
                self.local.all_classes_sig == sig
            } else {
                self.local.class_sig(cls) == sig
            }
        })
    }

    fn build_class_sigs(&self, deps: &super::synth::SynthDeps) -> Box<[(Name, u64)]> {
        if deps.classes.is_empty() {
            Box::from([(Name::ANON, self.local.all_classes_sig)])
        } else {
            deps.classes.iter().map(|&cls| (cls, self.local.class_sig(cls))).collect()
        }
    }

    fn branch_views_same(a: Option<&super::BranchView>, b: Option<&super::BranchView>) -> bool {
        match (a, b) {
            (None, None) => true,
            (Some(x), Some(y)) => std::sync::Arc::ptr_eq(x, y) || x == y,
            _ => false,
        }
    }

    /// Validate an `XEntry` against the current per-class instance signatures, hint/reducibility overlays,
    /// recorded options, hidden constants, and branch view. Returns `(valid, refused_by_visibility)`.
    fn entry_valid(&self, e: &XEntry) -> (bool, bool) {
        if !self.entry_class_sigs_match(e) {
            return (false, false);
        }
        if e.consulted_hints && e.hints_sig != self.overlay_hints_sig {
            return (false, false);
        }
        if let Some(d) = e.read_pending_depth && d != self.opts.max_synth_pending_depth {
            return (false, false);
        }
        if e.overlay_red_hash != self.overlay_red_hash {
            if e.overlay_red_hash != 0
                || !self.overlay_red_changes.iter().all(|&(name, _)| {
                    self.env.index_of(name).is_none_or(|idx| idx >= e.consts as usize)
                        && self.env.copies(name).is_none_or(|cs| cs.iter().all(|&c| c >= e.consts))
                })
            {
                return (false, false);
            }
        }
        let f = e.found.borrow();
        if self.hidden_names().any(|h| f.contains(h)) {
            return (false, true);
        }
        let readable = match (&e.branch_view, self.branch_viewing) {
            (None, false) => true,
            (None, true) => self.branch_view.iter().all(|(&n, &ov)| {
                !f.contains(n) || match ov {
                    None => self.env.index_of(n).is_none_or(|i| i >= e.consts as usize)
                        && self.env.copies(n).is_none_or(|cs| cs.iter().all(|&c| c >= e.consts)),
                    Some(old) => old < e.consts && self.env.index_of(n).is_some_and(|i| i >= e.consts as usize),
                }
            }),
            (Some(ebv), true) if std::sync::Arc::ptr_eq(ebv, &self.branch_view) || ebv == &self.branch_view => true,
            (Some(ebv), false) => !ebv.keys().any(|&n| f.contains(n)),
            (Some(ebv), true) => !ebv.keys().any(|&n| f.contains(n)) && !self.branch_view.keys().any(|&n| f.contains(n)),
        };
        if !readable {
            return (false, true);
        }
        (true, false)
    }

    fn merge_entry_deps(&mut self, e: &XEntry) {
        for &(cls, _) in &e.class_sigs {
            if cls != Name::ANON {
                self.synth.record_class(cls);
            }
        }
        if e.consulted_hints {
            self.synth.deps.hints = true;
        }
        if e.read_pending_depth.is_some() {
            self.synth.deps.read_pending_depth = e.read_pending_depth;
        }
    }

    pub(crate) fn xcache_get(&mut self, k: &XKey) -> Option<Option<Cached>> {
        self.xcache_get_sized(k).map(|(o, _)| o.map(|(c, _)| c))
    }

    pub(crate) fn xcache_get_sized(&mut self, k: &XKey) -> Option<(Option<(Cached, u32)>, u64)> {
        if k.generation != self.xcache.shape_generation {
            return None;
        }
        let entries = self.xcache.map.get(k.toks.as_slice())?;
        let mut refused = false;
        let mut matched: Option<XEntry> = None;
        for e in entries {
            let (ok, ref_vis) = self.entry_valid(e);
            if !ok {
                refused |= ref_vis;
                continue;
            }
            matched = Some(e.clone());
            break;
        }
        let Some(e) = matched else {
            if refused {
                self.xcache.refused += 1;
            }
            return None;
        };
        self.merge_entry_deps(&e);
        let a = e.answer;
        let subtree_classes = e.subtree_classes;
        self.xcache.hits += 1;
        Some((
            a.map(|a| {
                let expr = self.deser_xanswer(&a, &k.vars, &k.lvars);
                (Cached { expr, num_mvars: a.num_mvars, lparams: a.lparams.to_vec() }, a.size)
            }),
            subtree_classes,
        ))
    }

    /// Look up a `.noMVars` query by its type alone, matching entries whose consulted classes agree on the
    /// relevant subset of local instances (Lean 4.37's `findRelevantResult?`).
    pub(crate) fn xcache_get_relevant(&mut self, key_ty: Expr, insts: &[u32]) -> super::R<Option<Option<Cached>>> {
        let Some(base_key) = self.xkey_mode(key_ty, &[], true) else {
            return Ok(None);
        };
        if base_key.generation != self.xcache.shape_generation {
            return Ok(None);
        }
        let candidates: smallvec::SmallVec<[RelevantEntry; 4]> = {
            let Some(bucket) = self.xcache.relevant.get(base_key.toks.as_slice()) else {
                return Ok(None);
            };
            bucket.iter()
                .filter(|r| self.entry_valid(&r.entry).0)
                .cloned()
                .collect()
        };
        if candidates.is_empty() {
            return Ok(None);
        }
        let mut inst_classes: Option<smallvec::SmallVec<[(u32, Option<Name>); 8]>> = None;
        for r in candidates {
            let rel_insts: smallvec::SmallVec<[u32; 8]> = if insts.is_empty() {
                smallvec::SmallVec::new()
            } else {
                if inst_classes.is_none() {
                    let mut v = smallvec::SmallVec::with_capacity(insts.len());
                    for &x in insts {
                        let decl_id = if self.st.fvar_alias.is_empty() { x } else { self.local_fvar(self.lctx, x).unwrap_or(x) };
                        let xt = self.fvars[decl_id as usize].ty;
                        let cls = self.is_class(xt)?;
                        v.push((x, cls));
                    }
                    inst_classes = Some(v);
                }
                inst_classes.as_ref().expect("inst_classes").iter()
                    .filter_map(|&(x, cls)| cls.is_some_and(|c| r.classes.contains(&c)).then_some(x))
                    .collect()
            };
            let rel_key = if rel_insts.is_empty() {
                Some(&base_key)
            } else {
                None
            };
            let owned_rel;
            let rk = match rel_key {
                Some(bk) => bk,
                None => {
                    let Some(k) = self.xkey_mode(key_ty, &rel_insts, true) else {
                        continue;
                    };
                    owned_rel = k;
                    &owned_rel
                }
            };
            let expected_toks = r.rel_toks.as_deref().unwrap_or(base_key.toks.as_slice());
            if rk.toks.as_slice() != expected_toks {
                continue;
            }
            self.merge_entry_deps(&r.entry);
            self.xcache.hits += 1;
            let res = r.entry.answer.map(|a| {
                let expr = self.deser_xanswer(&a, &rk.vars, &rk.lvars);
                Cached { expr, num_mvars: a.num_mvars, lparams: a.lparams.to_vec() }
            });
            return Ok(Some(res));
        }
        Ok(None)
    }

    pub(crate) fn xcache_put(&mut self, k: XKey, v: &Option<Cached>) {
        let deps = super::synth::SynthDeps::default();
        self.xcache_put_sized(k, v, 1, u64::MAX, &deps);
    }

    fn serialize_answer(&mut self, k: &XKey, v: &Option<Cached>, size: u32) -> Option<Option<Rc<XAnswer>>> {
        match v {
            None => Some(None),
            Some(c) => {
                // An answer mentioning a metavariable of the problem depends on how it is solved.
                if self.st.has_mvar(c.expr) {
                    return None;
                }
                let mut toks = std::mem::take(&mut self.xcache.answer_toks);
                toks.clear();
                let mut vars = k.vars.clone();
                let mut lvars = k.lvars.clone();
                let (n, ln) = (vars.len(), lvars.len());
                // Fast path: small answers serialize as plain trees without hash-table overhead.
                let (ok, dag) = if self.ser(c.expr, &mut toks, &mut vars, &mut lvars, TREE_ANSWER_BUDGET).is_some() {
                    (vars.len() == n && lvars.len() == ln, false)
                } else {
                    toks.clear();
                    vars.truncate(n);
                    lvars.truncate(ln);
                    let mut seen = std::mem::take(&mut self.xcache.answer_seen);
                    seen.clear();
                    let mut next_id = 0u32;
                    let dag_ok = self.ser_answer(c.expr, &mut toks, &mut vars, &mut lvars, MAX_KEY_TOKENS, &mut seen, &mut next_id).is_some()
                        && vars.len() == n
                        && lvars.len() == ln;
                    if seen.capacity() <= 4096 {
                        seen.clear();
                        self.xcache.answer_seen = seen;
                    }
                    (dag_ok, true)
                };
                let expr = ok.then(|| toks.as_slice().into());
                if toks.capacity() <= 4096 {
                    toks.clear();
                    self.xcache.answer_toks = toks;
                }
                let expr = expr?;
                Some(Some(Rc::new(XAnswer {
                    expr,
                    num_mvars: c.num_mvars,
                    lparams: c.lparams.as_slice().into(),
                    size,
                    dag,
                })))
            }
        }
    }

    pub(crate) fn xcache_put_sized(&mut self, k: XKey, v: &Option<Cached>, size: u32, subtree_classes: u64, deps: &super::synth::SynthDeps) {
        // A key made before the answers were cleared names forgotten shapes, which later ones may have taken.
        if k.generation != self.xcache.shape_generation {
            return;
        }
        let Some(a) = self.serialize_answer(&k, v, size) else {
            return;
        };
        let class_sigs = self.build_class_sigs(deps);
        self.xcache.stores += 1;
        let found = self.found.clone();
        let consts = self.env.len() as u32;
        self.xcache_store_seq += 1;
        let branch_view = self.branch_viewing.then(|| self.branch_view.clone());
        let entry = XEntry {
            answer: a,
            subtree_classes,
            found,
            consts,
            stored: self.xcache_store_seq,
            class_sigs,
            consulted_hints: deps.hints,
            read_pending_depth: deps.read_pending_depth,
            hints_sig: self.overlay_hints_sig,
            overlay_red_hash: self.overlay_red_hash,
            branch_view,
            has_custom_unfold: self.can_unfold_custom.is_some(),
        };
        if let Some(bucket) = self.xcache.map.get_mut(k.toks.as_slice()) {
            if let Some(slot) = bucket.iter_mut().find(|e| {
                e.class_sigs == entry.class_sigs
                    && e.overlay_red_hash == entry.overlay_red_hash
                    && e.hints_sig == entry.hints_sig
                    && e.read_pending_depth == entry.read_pending_depth
                    && Self::branch_views_same(e.branch_view.as_ref(), entry.branch_view.as_ref())
            }) {
                *slot = entry;
            } else {
                if bucket.len() >= 8 {
                    bucket.remove(0);
                }
                bucket.push(entry);
            }
        } else {
            self.xcache.map.insert(k.toks.into_boxed_slice(), vec![entry]);
        }
    }

    /// Store a `.noMVars` search answer under its type-only key with only the relevant local instances
    /// (Lean 4.37's `cacheRelevantResult`).
    pub(crate) fn xcache_put_relevant(
        &mut self,
        key_ty: Expr,
        insts: &[u32],
        v: &Option<Cached>,
        size: u32,
        subtree_classes: u64,
        deps: &super::synth::SynthDeps,
    ) -> super::R<()> {
        if deps.classes.is_empty() {
            return Ok(());
        }
        let Some(base_key) = self.xkey_mode(key_ty, &[], true) else {
            return Ok(());
        };
        if base_key.generation != self.xcache.shape_generation {
            return Ok(());
        }
        let mut rel_insts: smallvec::SmallVec<[u32; 8]> = smallvec::SmallVec::new();
        for &x in insts {
            let decl_id = if self.st.fvar_alias.is_empty() { x } else { self.local_fvar(self.lctx, x).unwrap_or(x) };
            let xt = self.fvars[decl_id as usize].ty;
            if self.is_class(xt)?.is_some_and(|c| deps.classes.contains(&c)) {
                rel_insts.push(x);
            }
        }
        let owned_rel_key;
        let (rk, rel_toks): (&XKey, Option<Rc<[u32]>>) = if rel_insts.is_empty() {
            (&base_key, None)
        } else {
            let Some(k) = self.xkey_mode(key_ty, &rel_insts, true) else {
                return Ok(());
            };
            if k.generation != self.xcache.shape_generation {
                return Ok(());
            }
            let rt: Rc<[u32]> = k.toks.as_slice().into();
            owned_rel_key = k;
            (&owned_rel_key, Some(rt))
        };
        let Some(a) = self.serialize_answer(rk, v, size) else {
            return Ok(());
        };
        let class_sigs = self.build_class_sigs(deps);
        let found = self.found.clone();
        let consts = self.env.len() as u32;
        self.xcache_store_seq += 1;
        let branch_view = self.branch_viewing.then(|| self.branch_view.clone());
        let entry = XEntry {
            answer: a,
            subtree_classes,
            found,
            consts,
            stored: self.xcache_store_seq,
            class_sigs,
            consulted_hints: deps.hints,
            read_pending_depth: deps.read_pending_depth,
            hints_sig: self.overlay_hints_sig,
            overlay_red_hash: self.overlay_red_hash,
            branch_view,
            has_custom_unfold: self.can_unfold_custom.is_some(),
        };
        let rel_entry = RelevantEntry {
            classes: deps.classes.as_slice().into(),
            rel_toks,
            entry,
        };
        if let Some(bucket) = self.xcache.relevant.get_mut(base_key.toks.as_slice()) {
            if let Some(slot) = bucket.iter_mut().find(|r| {
                r.classes == rel_entry.classes
                    && r.rel_toks == rel_entry.rel_toks
                    && r.entry.class_sigs == rel_entry.entry.class_sigs
                    && r.entry.overlay_red_hash == rel_entry.entry.overlay_red_hash
                    && r.entry.hints_sig == rel_entry.entry.hints_sig
                    && r.entry.read_pending_depth == rel_entry.entry.read_pending_depth
                    && Self::branch_views_same(r.entry.branch_view.as_ref(), rel_entry.entry.branch_view.as_ref())
            }) {
                *slot = rel_entry;
            } else {
                if bucket.len() >= 16 {
                    bucket.remove(0);
                }
                bucket.push(rel_entry);
            }
        } else {
            self.xcache.relevant.insert(base_key.toks.into_boxed_slice(), vec![rel_entry]);
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn xcache_len(&self) -> usize {
        self.xcache.map.len()
    }

    /// `e` in a key: its shape, then the numbers in `vars` and `lvars` of its variables and universe metavariables
    /// (adding those not there); `None` where `ser` gives `None` for the tree, its size limit counting the `extra`
    /// tokens of the trees written before it.
    fn ser_key(&mut self, e: Expr, out: &mut Vec<u32>, vars: &mut Vec<(bool, u32)>, lvars: &mut Vec<u32>, extra: &mut i64, alpha: bool) -> Option<()> {
        let s = self.shape(e, alpha)?.0;
        let info = &self.xcache.shape_info[s.id as usize];
        // `ser` refuses a subterm it starts past the limit: the last one starts last.
        if out.len() as i64 + *extra + info.last as i64 > MAX_KEY_TOKENS as i64 {
            return None;
        }
        let len = info.len;
        let start = out.len();
        out.extend([SHAPE, s.id]);
        for &v in s.vars.iter().flat_map(|v| v.iter()) {
            out.push(number(vars, v));
        }
        for &u in s.lvars.iter().flat_map(|v| v.iter()) {
            out.push(number(lvars, u));
        }
        *extra += len as i64 - (out.len() - start) as i64;
        Some(())
    }

    /// The shape of `e` (see `Shaped`), and whether it is the same under every assignment of the universe
    /// metavariables now unassigned (the tree instantiates them); `None` where `ser` gives `None`.
    fn shape(&mut self, e: Expr, alpha: bool) -> Option<(Shaped, bool)> {
        let slot = alpha as usize;
        match self.xcache.shaped[slot].get(&e) {
            Some(None) => return None,
            Some(Some(s)) if s.lvars.iter().flat_map(|v| v.iter()).all(|&u| self.lassign[u as usize].is_none()) => {
                return Some((s.clone(), true));
            }
            _ => {}
        }
        let r = self.shape_of(e, alpha);
        match &r {
            None => {
                self.xcache.shaped[slot].insert(e, None);
            }
            Some((s, true)) => {
                self.xcache.shaped[slot].insert(e, Some(s.clone()));
            }
            Some((_, false)) => {}
        }
        r
    }

    fn shape_of(&mut self, e: Expr, alpha: bool) -> Option<(Shaped, bool)> {
        let mut toks = std::mem::take(&mut self.xcache.shape_toks);
        toks.clear();
        let leaf = |toks: Vec<u32>, vars: Option<Rc<[(bool, u32)]>>, lvars: Option<Rc<[u32]>>, clean: bool, me: &mut Self| {
            let len = toks.len() as u64;
            let id = me.intern_shape(&toks, len, 0);
            me.xcache.shape_toks = toks;
            Some((Shaped { id, vars, lvars }, clean))
        };
        if self.st.ex.is_before_checkpoint(e) && !self.st.ex.has_fvar(e) && !self.st.ex.has_any_mvar(e) && (!alpha || !self.expr_has_binder(e)) {
            toks.extend([14, e.0]);
            return leaf(toks, None, None, true, self);
        }
        let (tag, fields, kids): (u32, [u32; 2], smallvec::SmallVec<[Expr; 3]>) = match self.st.get(e) {
            E::BVar(i) => {
                toks.extend([0, i]);
                return leaf(toks, None, None, true, self);
            }
            E::FVar(i) if i >= TC_FVAR_BASE - 1 => {
                toks.extend([13, i]);
                return leaf(toks, None, None, true, self);
            }
            E::FVar(i) => {
                let i = if self.st.fvar_alias.is_empty() { i } else { self.st.fvar_root(i) };
                toks.extend([1, 0]);
                return leaf(toks, Some(Rc::from([(true, i)])), None, true, self);
            }
            E::MVar(i) => {
                toks.extend([2, 0]);
                return leaf(toks, Some(Rc::from([(false, i)])), None, true, self);
            }
            E::Nat(k) => {
                toks.extend([9, k as u32, (k >> 32) as u32]);
                return leaf(toks, None, None, true, self);
            }
            E::Sort(l) => {
                toks.push(3);
                let mut lv = Vec::new();
                let clean = self.shape_level(l, &mut toks, &mut lv);
                return leaf(toks, None, (!lv.is_empty()).then(|| lv.into()), clean, self);
            }
            E::Const(n, us) => {
                let k = self.st.lv.list_get(us).len();
                toks.extend([4, n.0, k as u32]);
                let mut lv = Vec::new();
                let mut clean = true;
                for i in 0..k {
                    let l = self.st.lv.list_get(us)[i];
                    clean &= self.shape_level(l, &mut toks, &mut lv);
                }
                return leaf(toks, None, (!lv.is_empty()).then(|| lv.into()), clean, self);
            }
            E::App(f, a) => (5, [0; 2], smallvec::smallvec![f, a]),
            E::Lam(x, bi, t, b) => (6, if alpha { [0, 0] } else { [x.0, bi_code(bi)] }, smallvec::smallvec![t, b]),
            E::Pi(x, bi, t, b) => (7, if alpha { [0, 0] } else { [x.0, bi_code(bi)] }, smallvec::smallvec![t, b]),
            E::Let(x, t, v, b, nd) => (8, if alpha { [0, nd as u32] } else { [x.0, nd as u32] }, smallvec::smallvec![t, v, b]),
            E::Proj(s, i, x) if let Some(i) = i.small() => (12, [s.0, i], smallvec::smallvec![x]),
            E::Proj(..) | E::BigNat(_) | E::Str(_) | E::MData(..) => {
                self.xcache.shape_toks = toks;
                return None;
            }
        };
        self.xcache.shape_toks = toks;
        let mut shaped: smallvec::SmallVec<[Shaped; 3]> = smallvec::SmallVec::new();
        let mut clean = true;
        for &k in &kids {
            let (s, c) = self.shape(k, alpha)?;
            clean &= c;
            shaped.push(s);
        }
        let mut toks = std::mem::take(&mut self.xcache.shape_toks);
        toks.clear();
        toks.push(tag);
        let head = if tag == 5 { 1 } else { 3 };
        toks.extend_from_slice(&fields[..head - 1]);
        let (mut len, mut last) = (head as u64, 0);
        for (j, s) in shaped.iter().enumerate() {
            toks.push(s.id);
            let info = &self.xcache.shape_info[s.id as usize];
            if j + 1 == shaped.len() {
                last = len + info.last;
            }
            len += info.len;
        }
        // The first subterm's variables are the term's first; each later one's are numbered in the term's.
        let vars = merge(&shaped, &mut toks, |s| &s.vars);
        let lvars = merge(&shaped, &mut toks, |s| &s.lvars);
        let id = self.intern_shape(&toks, len, last);
        self.xcache.shape_toks = toks;
        Some((Shaped { id, vars, lvars }, clean))
    }

    fn intern_shape(&mut self, toks: &[u32], len: u64, last: u64) -> u32 {
        if let Some(&id) = self.xcache.shapes.get(toks) {
            return id;
        }
        let id = self.xcache.shape_info.len() as u32;
        self.xcache.shape_info.push(ShapeInfo { len, last });
        self.xcache.shapes.insert(toks.into(), id);
        id
    }

    /// The tokens `ser_level` writes for `l` into `out`, its metavariables numbered in `lvars`, and whether
    /// instantiating it changed nothing.
    fn shape_level(&mut self, l: Level, out: &mut Vec<u32>, lvars: &mut Vec<u32>) -> bool {
        let i = self.instantiate_level(l);
        self.ser_level_go(i, out, lvars);
        i == l
    }

    /// `e` as tokens, with variables numbered by first occurrence in `vars`, and terms made before the
    /// declarations by their ids; `None` for universe metavariables, and strings and large literals of the
    /// declaration.
    pub(super) fn ser(&mut self, e: Expr, out: &mut Vec<u32>, vars: &mut Vec<(bool, u32)>, lvars: &mut Vec<u32>, max: usize) -> Option<()> {
        // A key written as a tree can be exponentially larger than its term (shared subterms, such as the let values
        // of a well-founded definition's unfolding, are written each time): past `max` tokens the problem is not
        // shared.
        if out.len() > max {
            return None;
        }
        let var = |fv: bool, i: u32, vars: &mut Vec<(bool, u32)>| match vars.iter().position(|&v| v == (fv, i)) {
            Some(k) => k as u32,
            None => {
                vars.push((fv, i));
                vars.len() as u32 - 1
            }
        };
        // A term made before the declarations is the only term of its shape, as the store is hash-consed. A
        // persisted term is written by its shape, which it had before it was persisted.
        if self.st.ex.is_before_checkpoint(e) && !self.st.ex.has_fvar(e) && !self.st.ex.has_any_mvar(e) {
            out.extend([14, e.0]);
            return Some(());
        }
        match self.st.get(e) {
            E::BVar(i) => out.extend([0, i]),
            E::FVar(i) if i >= TC_FVAR_BASE - 1 => out.extend([13, i]),
            E::FVar(i) => {
                let i = if self.st.fvar_alias.is_empty() { i } else { self.st.fvar_root(i) };
                let k = var(true, i, vars);
                out.extend([1, k]);
            }
            E::MVar(i) => {
                let k = var(false, i, vars);
                out.extend([2, k]);
            }
            E::Sort(l) => {
                out.push(3);
                self.ser_level(l, out, lvars)?;
            }
            E::Const(n, us) => {
                let k = self.st.lv.list_get(us).len();
                out.extend([4, n.0, k as u32]);
                for i in 0..k {
                    let l = self.st.lv.list_get(us)[i];
                    self.ser_level(l, out, lvars)?;
                }
            }
            E::App(f, a) => {
                out.push(5);
                self.ser(f, out, vars, lvars, max)?;
                self.ser(a, out, vars, lvars, max)?;
            }
            E::Lam(x, bi, t, b) | E::Pi(x, bi, t, b) => {
                out.extend([if matches!(self.st.get(e), E::Lam(..)) { 6 } else { 7 }, x.0, bi_code(bi)]);
                self.ser(t, out, vars, lvars, max)?;
                self.ser(b, out, vars, lvars, max)?;
            }
            E::Let(x, t, v, b, nd) => {
                out.extend([8, x.0, nd as u32]);
                self.ser(t, out, vars, lvars, max)?;
                self.ser(v, out, vars, lvars, max)?;
                self.ser(b, out, vars, lvars, max)?;
            }
            E::Nat(k) => out.extend([9, k as u32, (k >> 32) as u32]),
            E::Proj(s, i, x) => {
                out.extend([12, s.0, i.small()?]);
                self.ser(x, out, vars, lvars, max)?;
            }
            E::BigNat(_) | E::Str(_) | E::MData(..) => return None,
        }
        Some(())
    }
    /// DAG-encoded serialization for cached answers: repeated compound subterms emit `[ANSWER_REF, id]`
    /// referencing their post-order index in the decoder's memo table, preventing exponential tree blowup.
    fn ser_answer(
        &mut self,
        e: Expr,
        out: &mut Vec<u32>,
        vars: &mut Vec<(bool, u32)>,
        lvars: &mut Vec<u32>,
        max: usize,
        seen: &mut FxHashMap<Expr, u32>,
        next_id: &mut u32,
    ) -> Option<()> {
        if out.len() > max {
            return None;
        }
        if self.st.ex.is_before_checkpoint(e) && !self.st.ex.has_fvar(e) && !self.st.ex.has_any_mvar(e) {
            out.extend([14, e.0]);
            return Some(());
        }
        let node = self.st.get(e);
        let is_compound = matches!(node, E::App(..) | E::Lam(..) | E::Pi(..) | E::Let(..) | E::Proj(..));
        if is_compound {
            if let Some(&id) = seen.get(&e) {
                out.extend([ANSWER_REF, id]);
                return Some(());
            }
        }
        match node {
            E::BVar(i) => out.extend([0, i]),
            E::FVar(i) if i >= TC_FVAR_BASE - 1 => out.extend([13, i]),
            E::FVar(i) => {
                let i = if self.st.fvar_alias.is_empty() { i } else { self.st.fvar_root(i) };
                let k = number(vars, (true, i));
                out.extend([1, k]);
            }
            E::MVar(i) => {
                let k = number(vars, (false, i));
                out.extend([2, k]);
            }
            E::Sort(l) => {
                out.push(3);
                self.ser_level_bounded(l, out, lvars, max)?;
            }
            E::Const(n, us) => {
                let k = self.st.lv.list_get(us).len();
                out.extend([4, n.0, k as u32]);
                for i in 0..k {
                    let l = self.st.lv.list_get(us)[i];
                    self.ser_level_bounded(l, out, lvars, max)?;
                }
            }
            E::App(f, a) => {
                out.push(5);
                self.ser_answer(f, out, vars, lvars, max, seen, next_id)?;
                self.ser_answer(a, out, vars, lvars, max, seen, next_id)?;
            }
            E::Lam(x, bi, t, b) | E::Pi(x, bi, t, b) => {
                out.extend([if matches!(node, E::Lam(..)) { 6 } else { 7 }, x.0, bi_code(bi)]);
                self.ser_answer(t, out, vars, lvars, max, seen, next_id)?;
                self.ser_answer(b, out, vars, lvars, max, seen, next_id)?;
            }
            E::Let(x, t, v, b, nd) => {
                out.extend([8, x.0, nd as u32]);
                self.ser_answer(t, out, vars, lvars, max, seen, next_id)?;
                self.ser_answer(v, out, vars, lvars, max, seen, next_id)?;
                self.ser_answer(b, out, vars, lvars, max, seen, next_id)?;
            }
            E::Nat(k) => out.extend([9, k as u32, (k >> 32) as u32]),
            E::Proj(s, i, x) => {
                out.extend([12, s.0, i.small()?]);
                self.ser_answer(x, out, vars, lvars, max, seen, next_id)?;
            }
            E::BigNat(_) | E::Str(_) | E::MData(..) => return None,
        }
        if is_compound {
            let id = *next_id;
            *next_id += 1;
            seen.insert(e, id);
        }
        Some(())
    }
    fn ser_level_bounded(&mut self, l: Level, out: &mut Vec<u32>, lvars: &mut Vec<u32>, max: usize) -> Option<()> {
        if out.len() > max {
            return None;
        }
        let l = self.instantiate_level(l);
        self.ser_level_go_bounded(l, out, lvars, max)
    }
    fn ser_level_go_bounded(&self, l: Level, out: &mut Vec<u32>, lvars: &mut Vec<u32>, max: usize) -> Option<()> {
        if out.len() > max {
            return None;
        }
        match self.st.lv.get(l) {
            LNode::Zero => out.push(0),
            LNode::Succ(a) => {
                out.push(1);
                self.ser_level_go_bounded(a, out, lvars, max)?;
            }
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                out.push(if matches!(self.st.lv.get(l), LNode::Max(..)) { 2 } else { 3 });
                self.ser_level_go_bounded(a, out, lvars, max)?;
                self.ser_level_go_bounded(b, out, lvars, max)?;
            }
            LNode::Param(n) => out.extend([4, n.0]),
            LNode::MVar(i) => {
                let k = number(lvars, i);
                out.extend([5, k]);
            }
        }
        Some(())
    }
    fn ser_level(&mut self, l: Level, out: &mut Vec<u32>, lvars: &mut Vec<u32>) -> Option<()> {
        let l = self.instantiate_level(l);
        self.ser_level_go(l, out, lvars);
        Some(())
    }
    fn ser_level_go(&self, l: Level, out: &mut Vec<u32>, lvars: &mut Vec<u32>) {
        match self.st.lv.get(l) {
            LNode::Zero => out.push(0),
            LNode::Succ(a) => {
                out.push(1);
                self.ser_level_go(a, out, lvars);
            }
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                out.push(if matches!(self.st.lv.get(l), LNode::Max(..)) { 2 } else { 3 });
                self.ser_level_go(a, out, lvars);
                self.ser_level_go(b, out, lvars);
            }
            LNode::Param(n) => out.extend([4, n.0]),
            LNode::MVar(i) => {
                let k = match lvars.iter().position(|&u| u == i) {
                    Some(k) => k,
                    None => {
                        lvars.push(i);
                        lvars.len() - 1
                    }
                };
                out.extend([5, k as u32]);
            }
        }
    }

    #[inline]
    fn deser_xanswer(&mut self, a: &XAnswer, vars: &[(bool, u32)], lvars: &[u32]) -> Expr {
        if a.dag {
            self.deser_answer(&a.expr, vars, lvars)
        } else {
            let mut p = 0;
            self.deser(&a.expr, &mut p, vars, lvars)
        }
    }

    fn deser(&mut self, t: &[u32], p: &mut usize, vars: &[(bool, u32)], lvars: &[u32]) -> Expr {
        let tag = t[*p];
        *p += 1;
        let next = |p: &mut usize| {
            let x = t[*p];
            *p += 1;
            x
        };
        match tag {
            0 => {
                let i = next(p);
                self.st.bvar(i)
            }
            1 | 2 => {
                let (fv, i) = vars[next(p) as usize];
                if fv { self.st.fvar(i) } else { self.st.mvar(i) }
            }
            13 => {
                let i = next(p);
                self.st.fvar(i)
            }
            14 => Expr(next(p)),
            3 => {
                let l = self.deser_level(t, p, lvars);
                self.st.sort(l)
            }
            4 => {
                let n = Name(next(p));
                let k = next(p) as usize;
                let ls: smallvec::SmallVec<[Level; 4]> = (0..k).map(|_| self.deser_level(t, p, lvars)).collect();
                self.st.cnst(n, &ls)
            }
            5 => {
                let f = self.deser(t, p, vars, lvars);
                let a = self.deser(t, p, vars, lvars);
                self.st.app(f, a)
            }
            6 | 7 => {
                let x = Name(next(p));
                let bi = BI::of_code(next(p) as u8);
                let ty = self.deser(t, p, vars, lvars);
                let b = self.deser(t, p, vars, lvars);
                if tag == 6 { self.st.lam(x, bi, ty, b) } else { self.st.pi(x, bi, ty, b) }
            }
            8 => {
                let x = Name(next(p));
                let nd = next(p) != 0;
                let ty = self.deser(t, p, vars, lvars);
                let v = self.deser(t, p, vars, lvars);
                let b = self.deser(t, p, vars, lvars);
                self.st.mk(E::Let(x, ty, v, b, nd))
            }
            9 => {
                let lo = next(p) as u64;
                let hi = next(p) as u64;
                self.st.nat_lit(lo | hi << 32)
            }
            12 => {
                let s = Name(next(p));
                let i = next(p);
                let x = self.deser(t, p, vars, lvars);
                self.st.proj(s, i, x)
            }
            _ => unreachable!("instance cache: bad token"),
        }
    }

    fn deser_answer(&mut self, t: &[u32], vars: &[(bool, u32)], lvars: &[u32]) -> Expr {
        let mut p = 0;
        let mut memo = std::mem::take(&mut self.xcache.answer_memo);
        memo.clear();
        let e = self.deser_answer_go(t, &mut p, vars, lvars, &mut memo);
        if memo.capacity() <= 4096 {
            memo.clear();
            self.xcache.answer_memo = memo;
        }
        e
    }
    fn deser_answer_go(&mut self, t: &[u32], p: &mut usize, vars: &[(bool, u32)], lvars: &[u32], memo: &mut Vec<Expr>) -> Expr {
        let tag = t[*p];
        *p += 1;
        let next = |p: &mut usize| {
            let x = t[*p];
            *p += 1;
            x
        };
        match tag {
            0 => {
                let i = next(p);
                self.st.bvar(i)
            }
            1 | 2 => {
                let (fv, i) = vars[next(p) as usize];
                if fv { self.st.fvar(i) } else { self.st.mvar(i) }
            }
            13 => {
                let i = next(p);
                self.st.fvar(i)
            }
            14 => Expr(next(p)),
            ANSWER_REF => memo[next(p) as usize],
            3 => {
                let l = self.deser_level(t, p, lvars);
                self.st.sort(l)
            }
            4 => {
                let n = Name(next(p));
                let k = next(p) as usize;
                let ls: smallvec::SmallVec<[Level; 4]> = (0..k).map(|_| self.deser_level(t, p, lvars)).collect();
                self.st.cnst(n, &ls)
            }
            5 => {
                let f = self.deser_answer_go(t, p, vars, lvars, memo);
                let a = self.deser_answer_go(t, p, vars, lvars, memo);
                let e = self.st.app(f, a);
                memo.push(e);
                e
            }
            6 | 7 => {
                let x = Name(next(p));
                let bi = BI::of_code(next(p) as u8);
                let ty = self.deser_answer_go(t, p, vars, lvars, memo);
                let b = self.deser_answer_go(t, p, vars, lvars, memo);
                let e = if tag == 6 { self.st.lam(x, bi, ty, b) } else { self.st.pi(x, bi, ty, b) };
                memo.push(e);
                e
            }
            8 => {
                let x = Name(next(p));
                let nd = next(p) != 0;
                let ty = self.deser_answer_go(t, p, vars, lvars, memo);
                let v = self.deser_answer_go(t, p, vars, lvars, memo);
                let b = self.deser_answer_go(t, p, vars, lvars, memo);
                let e = self.st.mk(E::Let(x, ty, v, b, nd));
                memo.push(e);
                e
            }
            9 => {
                let lo = next(p) as u64;
                let hi = next(p) as u64;
                self.st.nat_lit(lo | hi << 32)
            }
            12 => {
                let s = Name(next(p));
                let i = next(p);
                let x = self.deser_answer_go(t, p, vars, lvars, memo);
                let e = self.st.proj(s, i, x);
                memo.push(e);
                e
            }
            _ => unreachable!("instance cache: bad answer token"),
        }
    }
    fn deser_level(&mut self, t: &[u32], p: &mut usize, lvars: &[u32]) -> Level {
        let tag = t[*p];
        *p += 1;
        match tag {
            0 => Level(0),
            1 => {
                let a = self.deser_level(t, p, lvars);
                self.st.lv.succ(a)
            }
            2 | 3 => {
                let a = self.deser_level(t, p, lvars);
                let b = self.deser_level(t, p, lvars);
                if tag == 2 { self.st.lv.max_raw(a, b) } else { self.st.lv.imax_raw(a, b) }
            }
            4 => {
                let n = Name(t[*p]);
                *p += 1;
                self.st.lv.param(n)
            }
            _ => {
                let u = lvars[t[*p] as usize];
                *p += 1;
                self.st.lv.mvar(u)
            }
        }
    }
}

/// The number of `v` in `vars`, adding it when it is not there.
fn number<T: PartialEq + Copy>(vars: &mut Vec<T>, v: T) -> u32 {
    match vars.iter().position(|&w| w == v) {
        Some(k) => k as u32,
        None => {
            vars.push(v);
            vars.len() as u32 - 1
        }
    }
}

/// The variables of a term whose subterms have `shaped`'s (by `of`), first occurrence first, writing into `toks`
/// the numbers of each subterm's but the first's.
fn merge<T: PartialEq + Copy>(shaped: &[Shaped], toks: &mut Vec<u32>, of: impl Fn(&Shaped) -> &Option<Rc<[T]>>) -> Option<Rc<[T]>> {
    let first = of(&shaped[0]).clone();
    let mut grown: Option<Vec<T>> = None;
    for s in &shaped[1..] {
        for &v in of(s).iter().flat_map(|v| v.iter()) {
            let have = grown.as_deref().or(first.as_deref()).unwrap_or(&[]);
            match have.iter().position(|&w| w == v) {
                Some(k) => toks.push(k as u32),
                None => {
                    let g = grown.get_or_insert_with(|| first.as_deref().unwrap_or(&[]).to_vec());
                    g.push(v);
                    toks.push(g.len() as u32 - 1);
                }
            }
        }
    }
    match grown {
        Some(g) => Some(g.into()),
        None => first,
    }
}

fn bi_code(bi: BI) -> u32 {
    bi.code() as u32
}

impl XCache {
    pub(crate) fn freeze_for_lane(&mut self) {
        self.inst_prefixes.freeze_for_lane();
        self.scoped.freeze_for_lane();
    }
    /// Drop answers written after the checkpoint, including replacements of older entries.
    pub(crate) fn keep_stored_by(&mut self, stored: u64) {
        self.map.retain(|_, entries| {
            entries.retain(|e| e.stored <= stored);
            !entries.is_empty()
        });
        self.relevant.retain(|_, entries| {
            entries.retain(|r| r.entry.stored <= stored);
            !entries.is_empty()
        });
    }
    pub(super) fn registrations(&self) -> Registrations {
        Registrations { stored: self.stores, red_version: self.red_version,
            inst_prefixes: self.inst_prefixes.clone(), scoped: self.scoped.clone() }
    }
    pub(crate) fn environment(&self) -> Self {
        self.registrations().cache()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};

    #[test]
    fn instance_cache_key_preserves_relative_universe_order() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let class = m.n("Class");
        let u = m.new_lmvar();
        let v = m.new_lmvar();
        let forward = m.st.cnst(class, &[u, v]);
        let reversed = m.st.cnst(class, &[v, u]);
        let u = m.new_lmvar();
        let v = m.new_lmvar();
        let fresh = m.st.cnst(class, &[u, v]);

        let forward = m.xkey(forward, &[], false).unwrap();
        let reversed = m.xkey(reversed, &[], false).unwrap();
        let fresh = m.xkey(fresh, &[], false).unwrap();
        assert_ne!(forward.toks, reversed.toks);
        assert_eq!(forward.toks, fresh.toks);
    }

    #[test]
    fn instance_cache_answer_preserves_universe_nodes() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let class = m.n("Class");
        let instance = m.n("instance");
        let name = m.n("u");
        let u = m.st.lv.param(name);
        let one = m.st.lv.one();
        let succ_u = m.st.lv.succ(u);
        let max = m.st.lv.max_raw(one, succ_u);
        let imax = m.st.lv.imax_raw(one, succ_u);
        let goal = m.st.cnst(class, &[u]);
        let expr = m.st.cnst(instance, &[max, imax]);

        let key = m.xkey(goal, &[], true).unwrap();
        m.xcache_put(key, &Some(Cached { expr, num_mvars: 0, lparams: Vec::new() }));
        let key = m.xkey(goal, &[], true).unwrap();

        assert_eq!(m.xcache_get(&key).flatten().unwrap().expr, expr);
    }

    /// A key made before the answers are cleared is not stored: its shape ids may name other terms' shapes since.
    #[test]
    fn instance_cache_drops_keys_of_forgotten_shapes() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let (a, b, instance) = (m.n("A"), m.n("B"), m.n("instance"));
        let (goal_a, goal_b) = (m.st.cnst(a, &[]), m.st.cnst(b, &[]));
        let expr = m.st.cnst(instance, &[]);
        let key_a = m.xkey(goal_a, &[], true).unwrap();
        m.xcache.clear_answers();
        let key_b = m.xkey(goal_b, &[], true).unwrap();
        m.xcache_put(key_a, &Some(Cached { expr, num_mvars: 0, lparams: Vec::new() }));
        assert!(m.xcache_get(&key_b).is_none());
    }

    #[test]
    fn cross_declaration_key_skips_a_delayed_let_value() {
        use super::super::MKind;
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = m.st.prop();
        let arg = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let delayed = m.new_mvar(prop, MKind::SyntheticOpaque);
        let pending = m.new_mvar(prop, MKind::SyntheticOpaque);
        let E::MVar(d) = m.st.get(delayed) else { unreachable!() };
        let E::MVar(p) = m.st.get(pending) else { unreachable!() };
        m.assign_delayed(d, vec![m.fvar_id(arg)], p);
        m.assign(p, arg);
        let value = m.st.app(delayed, arg);
        let local = m.push_local_raw(Name::ANON, prop, Some(value), BI::Default);
        assert!(m.xkey(local, &[], true).is_none());
        assert!(m.xkey(local, &[], false).is_none());
        assert_eq!(m.instantiate_mvars(value), arg);
        let resolved = m.push_local_raw(Name::ANON, prop, Some(arg), BI::Default);
        assert!(m.xkey(resolved, &[], true).is_some());
    }

    #[test]
    fn instance_cache_key_normalizes_fvar_aliases() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let (nc, nw, nwl, nwr, nil, nir) = (m.n("C"), m.n("W"), m.n("wl"), m.n("wr"), m.n("instL"), m.n("instR"));
        let cls = m.st.cnst(nc, &[]);
        let ty_w = m.st.cnst(nw, &[]);
        // Root variables wl_root, wr_root, and cleaned-up aliases wl_cur, wr_cur in the active lctx.
        let wl_root = m.push_local(nwl, ty_w, None, BI::Default, false);
        let wr_root = m.push_local(nwr, ty_w, None, BI::Default, false);
        let wl_cur = m.push_local(nwl, ty_w, None, BI::Default, false);
        let wr_cur = m.push_local(nwr, ty_w, None, BI::Default, false);
        let E::FVar(wl_root_id) = m.st.get(wl_root) else { unreachable!() };
        let E::FVar(wr_root_id) = m.st.get(wr_root) else { unreachable!() };
        let E::FVar(wl_cur_id) = m.st.get(wl_cur) else { unreachable!() };
        let E::FVar(wr_cur_id) = m.st.get(wr_cur) else { unreachable!() };
        m.st.add_fvar_alias(wl_cur_id, wl_root_id);
        m.st.add_fvar_alias(wr_cur_id, wr_root_id);
        let c_wl_cur = m.st.app(cls, wl_cur);
        let c_wr_cur = m.st.app(cls, wr_cur);
        let inst_l = m.push_local(nil, c_wl_cur, None, BI::Inst, false);
        let inst_r = m.push_local(nir, c_wr_cur, None, BI::Inst, false);
        let E::FVar(inst_l_id) = m.st.get(inst_l) else { unreachable!() };
        let E::FVar(inst_r_id) = m.st.get(inst_r) else { unreachable!() };
        let insts = [inst_r_id, inst_l_id];

        // Query mentioning the root fvar `wl_root` must not collide with one mentioning `wr_root`,
        // and must match the query mentioning `wl_cur`.
        let q_wl_root = m.st.app(cls, wl_root);
        let q_wr_root = m.st.app(cls, wr_root);
        let q_wl_cur = m.st.app(cls, wl_cur);
        let k_wl_root = m.xkey(q_wl_root, &insts, false).unwrap();
        let k_wr_root = m.xkey(q_wr_root, &insts, false).unwrap();
        let k_wl_cur = m.xkey(q_wl_cur, &insts, false).unwrap();
        assert_eq!(k_wl_root.toks, k_wl_cur.toks);
        assert_ne!(k_wl_root.toks, k_wr_root.toks);
        m.xcache_put(k_wl_root, &Some(Cached { expr: inst_l, num_mvars: 0, lparams: Vec::new() }));
        assert!(m.xcache_get(&k_wr_root).is_none());
        assert_eq!(m.xcache_get(&k_wl_cur).flatten().unwrap().expr, inst_l);
    }

    /// A key writes a term by its shape: two terms' shapes compare as their trees do, after the same variables and
    /// with universe metavariables assigned since a shape was made.
    #[test]
    fn instance_cache_key_shapes_compare_like_trees() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let (f, g, x, s) = (m.n("f"), m.n("g"), m.n("x"), m.n("S"));
        let (u, v) = (m.new_lmvar(), m.new_lmvar());
        let lid = |m: &Meta, l: Level| match m.st.lv.get(l) {
            LNode::MVar(i) => i,
            _ => unreachable!(),
        };
        let (ui, vi) = (lid(&m, u), lid(&m, v));
        let zero = Level(0);
        let su = m.st.lv.succ(u);
        let ty = m.st.sort(u);
        let a = m.new_mvar(ty, super::super::MKind::Natural);
        let b = m.new_mvar(ty, super::super::MKind::Natural);
        let p = m.push_local(x, ty, None, BI::Default, false);
        let var = |m: &Meta, e: Expr| match m.st.get(e) {
            E::FVar(i) => (true, i),
            E::MVar(i) => (false, i),
            _ => unreachable!(),
        };
        let (av, bv, pv) = (var(&m, a), var(&m, b), var(&m, p));
        let fu = m.st.cnst(f, &[u]);
        let fv = m.st.cnst(f, &[v]);
        let f0 = m.st.cnst(f, &[zero]);
        let fuv = m.st.cnst(f, &[u, v]);
        let fvu = m.st.cnst(f, &[v, u]);
        let fsu = m.st.cnst(f, &[su]);
        let gc = m.st.cnst(g, &[]);
        let mut terms = vec![fu, fv, f0, fuv, fvu, fsu, ty, m.st.sort(v), m.st.sort(zero), a, b, p];
        for (h, y) in [(fu, a), (fu, b), (fv, a), (f0, a), (fu, p), (gc, a), (gc, b), (gc, p)] {
            let hy = m.st.app(h, y);
            terms.push(hy);
            for z in [a, b, p] {
                terms.push(m.st.app(hy, z));
            }
        }
        let gab = m.st.app(gc, a);
        let gab = m.st.app(gab, b);
        let gba = m.st.app(gc, b);
        let gba = m.st.app(gba, a);
        for t in [gab, gba] {
            for h in [fu, fv, gc] {
                let pair = m.st.app(h, t);
                terms.push(m.st.app(pair, t));
                terms.push(m.st.app(pair, a));
            }
        }
        let bvar = m.st.bvar(0);
        let body = m.st.app(fu, bvar);
        let body_a = m.st.app(body, a);
        for (t, b) in [(ty, body), (ty, body_a), (m.st.sort(v), body), (fv, body_a)] {
            terms.push(m.st.lam(x, BI::Default, t, b));
            terms.push(m.st.pi(x, BI::Implicit, t, b));
            terms.push(m.st.mk(E::Let(x, t, a, b, false)));
            terms.push(m.st.mk(E::Let(x, t, b, a, true)));
        }
        terms.push(m.st.proj(s, 0, gab));
        terms.push(m.st.proj(s, 1, gab));
        terms.push(m.st.proj(s, 0, gba));
        let starts: [(&[(bool, u32)], &[u32]); 4] = [(&[], &[]), (&[av], &[vi]), (&[pv, bv], &[]), (&[bv, av], &[ui])];
        let check = |m: &mut Meta| {
            for (vars0, lvars0) in starts {
                let mut trees = Vec::new();
                let mut keys = Vec::new();
                for &e in &terms {
                    let (mut t, mut vs, mut ls) = (vec![7], vars0.to_vec(), lvars0.to_vec());
                    m.ser(e, &mut t, &mut vs, &mut ls, MAX_KEY_TOKENS).unwrap();
                    let (mut k, mut kvs, mut kls, mut extra) = (vec![7], vars0.to_vec(), lvars0.to_vec(), 0);
                    m.ser_key(e, &mut k, &mut kvs, &mut kls, &mut extra, false).unwrap();
                    assert_eq!((&vs, &ls), (&kvs, &kls));
                    assert_eq!(t.len() as i64, k.len() as i64 + extra);
                    trees.push(t);
                    keys.push(k);
                }
                for i in 0..terms.len() {
                    for j in 0..terms.len() {
                        assert_eq!(trees[i] == trees[j], keys[i] == keys[j], "terms {i} and {j}");
                    }
                }
            }
        };
        check(&mut m);
        m.lassign.set(ui as usize, Some(zero));
        check(&mut m);
        m.lassign.set(ui as usize, None);
        check(&mut m);
    }

    #[test]
    fn dag_answer_roundtrip_avoids_exponential_blowup() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let (fn_f, fn_x, fn_goal) = (m.n("f"), m.n("x"), m.n("Goal"));
        let f = m.st.cnst(fn_f, &[]);
        let x = m.st.cnst(fn_x, &[]);
        // Build a depth-24 sharing diamond (2^24 leaves as a tree, 25 nodes as a DAG).
        let mut dag = x;
        for _ in 0..24 {
            let fx = m.st.app(f, dag);
            dag = m.st.app(fx, dag);
        }
        let goal = m.st.cnst(fn_goal, &[]);
        let key = m.xkey(goal, &[], false).unwrap();
        let ans = m.serialize_answer(&key, &Some(Cached { expr: dag, num_mvars: 0, lparams: vec![] }), 1)
            .expect("DAG answer should serialize within MAX_KEY_TOKENS")
            .expect("Some answer");
        assert!(ans.dag, "large shared diamond should use DAG encoding");
        assert!(ans.expr.len() < 300, "DAG answer should stay compact, got {} tokens", ans.expr.len());
        let decoded = m.deser_xanswer(&ans, &key.vars, &key.lvars);
        let small = m.st.app(f, x);
        let small_ans = m.serialize_answer(&key, &Some(Cached { expr: small, num_mvars: 0, lparams: vec![] }), 1)
            .unwrap().unwrap();
        assert!(!small_ans.dag, "small answers should use the zero-hash tree fast path");
        assert_eq!(m.deser_xanswer(&small_ans, &key.vars, &key.lvars), small);
        assert_eq!(decoded, dag);
        m.xcache_put(key.clone(), &Some(Cached { expr: dag, num_mvars: 0, lparams: vec![] }));
        assert_eq!(m.xcache_get(&key).flatten().unwrap().expr, dag);

        // Also test xcache_put_relevant with no relevant local instances (rel_toks == None).
        let mut deps = super::super::synth::SynthDeps::default();
        let cls = m.n("C");
        deps.classes.push(cls);
        m.xcache_put_relevant(goal, &[], &Some(Cached { expr: dag, num_mvars: 0, lparams: vec![] }), 1, 0, &deps).unwrap();
        assert_eq!(m.xcache_get_relevant(goal, &[]).unwrap().flatten().unwrap().expr, dag);
    }

    #[test]
    fn dag_answer_roundtrip_covers_all_compound_kinds_and_vars() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let (fn_f, fn_s, fn_goal, n_x, n_y, n_z) = (m.n("f"), m.n("S"), m.n("Goal"), m.n("x"), m.n("y"), m.n("z"));
        let u = m.new_lmvar();
        let u2 = m.new_lmvar();
        let sort_u = m.st.sort(u);
        let sort_u2 = m.st.sort(u2);
        let e_fv1 = m.push_local(n_x, sort_u, None, BI::Default, false);
        let e_fv2 = m.push_local(n_x, sort_u2, None, BI::Default, false);

        let build = |m: &mut Meta, fv: Expr, lv: Level| {
            let f = m.st.cnst(fn_f, &[lv]);
            let sort_l = m.st.sort(lv);
            let nat = m.st.nat_lit(42);
            let b0 = m.st.bvar(0);
            let shared_app = m.st.app(f, fv);
            let shared_proj = m.st.proj(fn_s, 1, shared_app);
            let lam_body = m.st.app(shared_proj, b0);
            let shared_lam = m.st.lam(n_y, BI::Implicit, sort_l, lam_body);
            let pi_body = m.st.app(shared_lam, b0);
            let shared_pi = m.st.pi(n_z, BI::Inst, shared_proj, pi_body);
            let let_body = m.st.app(shared_lam, nat);
            let shared_let = m.st.mk(E::Let(n_y, shared_pi, shared_app, let_body, true));
            // Share all five compound kinds in a diamond past TREE_ANSWER_BUDGET.
            let mut acc = shared_let;
            for _ in 0..8 {
                let p = m.st.proj(fn_s, 0, acc);
                let pa = m.st.app(p, acc);
                let l = m.st.lam(n_y, BI::Default, shared_pi, pa);
                let ab = m.st.app(acc, b0);
                acc = m.st.mk(E::Let(n_z, shared_pi, l, ab, false));
            }
            acc
        };

        let g1 = m.st.cnst(fn_goal, &[u]);
        let g2 = m.st.cnst(fn_goal, &[u2]);
        let goal1 = m.st.app(g1, e_fv1);
        let goal2 = m.st.app(g2, e_fv2);
        let key1 = m.xkey(goal1, &[], false).unwrap();
        let key2 = m.xkey(goal2, &[], false).unwrap();
        let ans_expr1 = build(&mut m, e_fv1, u);
        let ans_expr2 = build(&mut m, e_fv2, u2);
        let ans = m.serialize_answer(&key1, &Some(Cached { expr: ans_expr1, num_mvars: 0, lparams: vec![] }), 1)
            .expect("compound DAG answer should serialize")
            .expect("Some answer");
        assert!(ans.dag, "shared compound DAG should exceed TREE_ANSWER_BUDGET and use DAG encoding");
        assert!(ans.expr.contains(&ANSWER_REF), "DAG encoding should emit ANSWER_REF back-references");
        assert_eq!(m.deser_xanswer(&ans, &key1.vars, &key1.lvars), ans_expr1);
        assert_eq!(m.deser_xanswer(&ans, &key2.vars, &key2.lvars), ans_expr2);
        m.xcache_put(key1, &Some(Cached { expr: ans_expr1, num_mvars: 0, lparams: vec![] }));
        assert_eq!(m.xcache_get(&key2).flatten().unwrap().expr, ans_expr2);

        // Verify `ser` and `ser_answer` emit identical tokens for a tree without sharing across all supported kinds.
        let tree = {
            let f1 = m.st.cnst(fn_f, &[u]);
            let f2 = m.st.cnst(fn_s, &[]);
            let b0 = m.st.bvar(0);
            let n7 = m.st.nat_lit(7);
            let a = m.st.app(f1, e_fv1);
            let p = m.st.proj(fn_s, 2, f2);
            let l = m.st.lam(n_y, BI::Default, sort_u, b0);
            let pi = m.st.pi(n_z, BI::StrictImplicit, n7, b0);
            let la = m.st.app(l, a);
            m.st.mk(E::Let(n_y, pi, p, la, false))
        };
        let (mut t1, mut v1, mut lv1) = (Vec::new(), Vec::new(), Vec::new());
        let (mut t2, mut v2, mut lv2) = (Vec::new(), Vec::new(), Vec::new());
        let (mut seen, mut next_id) = (FxHashMap::default(), 0u32);
        assert!(m.ser(tree, &mut t1, &mut v1, &mut lv1, MAX_KEY_TOKENS).is_some());
        assert!(m.ser_answer(tree, &mut t2, &mut v2, &mut lv2, MAX_KEY_TOKENS, &mut seen, &mut next_id).is_some());
        assert_eq!(t1, t2);
        assert_eq!(v1, v2);
        assert_eq!(lv1, lv2);
    }
}

#[cfg(test)]
mod invalidation_tests {
    use super::{XCache, XEntry};

    #[test]
    fn a_reducibility_change_keeps_the_answers_found_before_its_constant_existed() {
        let mut c = XCache::default();
        for (key, consts) in [(1u32, 5u32), (2, 7), (3, 10)] {
            c.map.insert(Box::from([key]), vec![XEntry {
                answer: None,
                subtree_classes: 0,
                found: Default::default(),
                consts,
                stored: 0,
                class_sigs: Box::default(),
                consulted_hints: false,
                read_pending_depth: None,
                hints_sig: 0,
                overlay_red_hash: 0,
                branch_view: None,
                has_custom_unfold: false,
            }]);
        }
        c.keep_older_than(7);
        let mut kept: Vec<u32> = c.map.keys().map(|k| k[0]).collect();
        kept.sort();
        assert_eq!(kept, [1, 2]);
    }
    #[test]
    fn alpha_xkey_bails_on_let_and_unassigned_mvar_type_without_fallback() {
        use super::super::{MKind, Meta};
        use crate::env::{Env, Store};
        use crate::expr::{BI, E};
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let (nc, nat, one_n, n_name, aux_n) = (m.n("C"), m.n("Nat"), m.n("one"), m.n("n"), m.n("Aux"));
        let cls = m.st.cnst(nc, &[]);
        let ty_nat = m.st.cnst(nat, &[]);
        let val_one = m.st.cnst(one_n, &[]);
        let aux_c = m.st.cnst(aux_n, &[]);
        // Dependent let-bound fvar bails under alpha_ok = true.
        let fv_let = m.push_local(n_name, ty_nat, Some(val_one), BI::Default, false);
        let q_let = m.st.app(cls, fv_let);
        assert!(m.xkey(q_let, &[], true).is_none());
        // Nondependent `have` fvar normalizes under alpha_ok = true.
        let fv_have = m.push_local(n_name, ty_nat, Some(val_one), BI::Default, true);
        let q_have = m.st.app(cls, fv_have);
        assert!(m.xkey(q_have, &[], true).is_some());
        // Local instance with unassigned mvar in its type bails under alpha_ok = true.
        let mv = m.new_mvar(ty_nat, MKind::Natural);
        let aux_ty = m.st.app(aux_c, mv);
        let aux_fv = m.push_local(aux_n, aux_ty, None, BI::Inst, false);
        let E::FVar(aux_id) = m.st.get(aux_fv) else { unreachable!() };
        assert!(m.xkey(cls, &[aux_id], true).is_none());
    }

    #[test]
    fn recorded_pending_depth_and_overlay_reducibility_validation() {
        use super::super::Meta;
        use super::super::synth::{Cached, SynthDeps};
        use crate::env::{Const, Env, Kind, Store};
        use crate::info::Red;
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let (nc, existing, fresh, inst) = (m.n("C"), m.n("Existing"), m.n("Fresh"), m.n("inst"));
        let sort0 = m.st.sort(crate::level::Level(0));
        m.env.push(Const { name: existing, lparams: vec![], ty: sort0, kind: Kind::Axiom, unsafe_: false });
        let goal = m.st.cnst(nc, &[]);
        let expr = m.st.cnst(inst, &[]);
        let k1 = m.xkey(goal, &[], true).unwrap();
        // Entry without recorded `maxSynthPendingDepth` hits even when option changes.
        m.xcache_put_sized(k1, &Some(Cached { expr, num_mvars: 0, lparams: vec![] }), 1, u64::MAX, &SynthDeps::default());
        m.opts.max_synth_pending_depth = 2;
        let k2 = m.xkey(goal, &[], true).unwrap();
        assert_eq!(m.xcache_get(&k2).flatten().unwrap().expr, expr);
        // Entry with recorded `maxSynthPendingDepth = 2` misses when changed to 3.
        m.xcache.clear_answers();
        let deps = SynthDeps { read_pending_depth: Some(2), ..Default::default() };
        let k5 = m.xkey(goal, &[], true).unwrap();
        m.xcache_put_sized(k5, &Some(Cached { expr, num_mvars: 0, lparams: vec![] }), 1, u64::MAX, &deps);
        m.opts.max_synth_pending_depth = 3;
        let k6 = m.xkey(goal, &[], true).unwrap();
        assert!(m.xcache_get(&k6).is_none());
        // Overlay reducibility on a newly added constant keeps the older entry; on an existing one invalidates it.
        m.opts.max_synth_pending_depth = 2;
        m.env.push(Const { name: fresh, lparams: vec![], ty: sort0, kind: Kind::Axiom, unsafe_: false });
        m.push_overlay_reducibility(&[(fresh, Red::Reducible)]);
        let k7 = m.xkey(goal, &[], true).unwrap();
        assert_eq!(m.xcache_get(&k7).flatten().unwrap().expr, expr);
        m.push_overlay_reducibility(&[(existing, Red::Reducible)]);
        let k8 = m.xkey(goal, &[], true).unwrap();
        assert!(m.xcache_get(&k8).is_none());
    }

    #[test]
    fn xcache_buckets_stay_compact_and_release_on_clear() {
        assert_eq!(std::mem::size_of::<Vec<super::RelevantEntry>>(), 24);
        assert_eq!(std::mem::size_of::<Vec<XEntry>>(), 24);
        assert!(std::mem::size_of::<XEntry>() <= 128, "XEntry grew to {}", std::mem::size_of::<XEntry>());
        assert!(std::mem::size_of::<super::RelevantEntry>() <= 160, "RelevantEntry grew to {}", std::mem::size_of::<super::RelevantEntry>());
        let mut c = XCache::default();
        c.map.reserve(10_000);
        c.relevant.reserve(10_000);
        c.shapes.reserve(20_000);
        c.shape_info.reserve(20_000);
        assert!(c.map.capacity() >= 10_000 && c.relevant.capacity() >= 10_000);
        c.clear_answers();
        assert_eq!(c.map.capacity(), 0);
        assert_eq!(c.relevant.capacity(), 0);
        assert_eq!(c.shapes.capacity(), 0);
        assert_eq!(c.shape_info.capacity(), 0);
    }

}
