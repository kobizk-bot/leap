//! Native info trees (`elab::info_tree`) as Lean `InfoTree`s, made when the declaration whose terms they refer to ends.
//! Scoped command contexts are captured where Lean saves them (`withSaveInfoContext`). Their terms, metavariables instantiated,
//! and local contexts outlive the declaration. Terms with no local dependencies keep their store handles. The
//! remaining nodes are rebuilt as Lean objects, also in trees recorded by Lean code (`Leap.freezeInfoTree`). The engine's free
//! variables and metavariables get names of the conversion's own, distinct from every other conversion's.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, boundary, env, handles, lcnf, parser, phm, state, syntax};
use crate::core::Core;
use crate::elab::info_tree::{Context, Elaborator, Info, InfoAssignment, LeanContext, LeanTree, TacticState, Tree};
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use crate::meta::{Ctx, MVarDecl};
use crate::meta::projection::{History, Metavariables, Reference, TacticVersion};
use crate::syntax::Syntax;
use handles::tags;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::name::{NameKey, NameMap, NameRef};
use lean_rt::obj::*;
use lean_rt::view::{Array, List, Opt, Prod};
use lean_rt::views::{self as lean, MetavarContext};
use rustc_hash::FxHashMap;
use std::rc::Rc;

type H<C> = MetaHost<C>;

/// A tactic's projected metavariable context, as Lean's, along with the declarations already populated
/// in `mctx.decls` / `mctx.lDecls` so adjacent projections never erase and re-insert unchanged declarations.
pub(super) struct Projection {
    meta: Rc<Metavariables>,
    mctx: Obj<MetavarContext>,
    decls: FxHashMap<u32, MVarDecl>,
    ldecls: FxHashMap<u32, u32>,
    next_expr: usize,
    next_level: usize,
}

/// A context requested by a tree owns its Lean value. On the way there keep just
/// the new declaration, so the hash map and array can extend in place. A second
/// visit promotes the prefix to a full context, bounding each step to two pushes.
enum LocalPrefix {
    Step(Obj<Opt<lean::LocalDecl>>),
    Full(Obj<lean::LocalContext>),
}

/// One conversion: its materialized objects, each map holding one reference.
pub struct Conv {
    /// `_uniq`, the prefix of the names the conversion gives the engine's free variables, metavariables and
    /// universe metavariables: `_uniq.n` as Lean's name generator names them, `n` in a range of each kind's own for
    /// the conversion (`var_bases`).
    fvar_prefix: Obj<lean::Name>,
    mvar_prefix: Obj<lean::Name>,
    lmvar_prefix: Obj<lean::Name>,
    /// Reserved prefix (`_leap_fvar`) for unreachable local-bearing assignments stored in `eAssignment`
    /// only for the unused-variables linter, without `decls` entries.
    fvar_only_prefix: Obj<lean::Name>,
    /// The first number of each kind's names (free variables, metavariables, universe metavariables).
    var_bases: [u64; 3],
    keep_var_names: bool,
    /// The name generator's prefix of the trees' command contexts, which Lean code making metavariables in them
    /// (`ContextInfo.runMetaM`) uses: distinct from the names of the metavariables the context declares.
    ngen_prefix: Obj<lean::Name>,
    exprs: FxHashMap<u32, Obj<lean::Expr>>,
    levels: FxHashMap<u32, Obj<lean::Level>>,
    lctxs: FxHashMap<u32, LocalPrefix>,
    raw_lctxs: FxHashMap<u32, LocalPrefix>,
    tactic_history: History,
    tactic_contexts: FxHashMap<TacticVersion, usize>,
    pending_contexts: Vec<(TacticVersion, TacticRoots, Shell, Obj<MetavarContext>)>,
    pending_frozen: Vec<((u32, u32, usize), Rc<Metavariables>, Shell, Obj<MetavarContext>)>,
    last_projection: Option<Projection>,
    /// Children of a tactic use its after context, up to another tactic or command context.
    tactic_roots: Option<TacticRoots>,
    stxs: FxHashMap<(usize, crate::syntax::Info), Obj<lean::Syntax>>,
    elaborators: FxHashMap<(u8, u32), Obj<lean::Name>>,
    /// Lean objects (terms, levels, local contexts) of Lean code's trees, by address, as materialized; the keys
    /// are held too, so that their addresses are not reused while the conversion runs.
    lean_levels: FxHashMap<usize, (Obj<lean::Level>, Obj<lean::Level>)>,
    lean_exprs: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>)>,
    lean_recorded_levels: FxHashMap<usize, (Obj<lean::Level>, Obj<lean::Level>)>,
    lean_recorded_exprs: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>)>,
    lean_mctxs: FxHashMap<usize, (Obj<MetavarContext>, Obj<MetavarContext>)>,
    lean_lctxs: FxHashMap<(usize, usize), (Option<Obj<MetavarContext>>, Obj<lean::LocalContext>, Obj<lean::LocalContext>)>,
    /// The engine's metavariables and universe metavariables the conversion's objects mention, which its
    /// metavariable context declares.
    mvars: Vec<u32>,
    mvars_seen: rustc_hash::FxHashSet<u32>,
    lmvars: Vec<u32>,
    lmvars_seen: rustc_hash::FxHashSet<u32>,
    tactic_unrecorded: rustc_hash::FxHashSet<Expr>,
    recorded_levels: rustc_hash::FxHashSet<Level>,
    recorded_todo: Vec<Expr>,
    recorded_level_todo: Vec<Level>,
    /// The holes of the trees made so far that the conversion's assignment can fill: native holes, and those of Lean
    /// code's trees it named.
    holes: Vec<u32>,
    /// When the conversion keeps asynchronous theorems' proof trees as Lean's `elabAsync` does, as holes its
    /// `lazyAssignment` fills: each hole's name and tree.
    lazy_bodies: Option<Vec<(Obj<lean::Name>, Obj<lean::InfoTree>)>>,
    /// The prefix of the conversion's hole names for them, its epoch's (`mkFreshMVarId`'s uniqueness).
    lazy_prefix: Obj<lean::Name>,
    insts: FxHashMap<u32, Obj<Array<lean::LocalInstance>>>,
    env: Obj,
    /// The conversion's metavariable context, made empty and given its declarations once the trees are made; for a
    /// live conversion, the Lean caller's.
    mctx: Option<Obj<MetavarContext>>,
    mctx_shell: Option<Shell>,
    /// A conversion for Lean code running in the declaration: the engine's terms, local contexts and variables as
    /// the meta layer gives them to Lean code, which the trees are frozen with when the declaration ends.
    live: bool,
}

#[derive(Default)]
struct TacticRoots {
    terms: Vec<Expr>,
    locals: Vec<Ctx>,
}

/// The metavariable contexts the current top-level command's conversions made, each owned so that its address names it
/// while the command's trees can hold it.
#[derive(Default)]
pub struct FrozenContexts {
    owned: FxHashMap<usize, (Obj<MetavarContext>, ContextStorage)>,
    live_after_sweep: usize,
    frozen_trees: FxHashMap<usize, Obj<lean::InfoTree>>,
    trees_after_sweep: usize,
    inst_caches: FxHashMap<usize, super::terms::Instantiated>,
    inst_entries: usize,
}

enum ContextStorage {
    Frozen,
    /// A native tactic context handed to Lean with live terms and names.
    Tactic((u32, u32, usize), Rc<Metavariables>),
}

/// Only frozen values cross command runtimes. Live tactic projections
/// still belong to their original metavariable context.
pub(super) enum FrozenKind { Context, Tree }

impl FrozenContexts {
    /// Each indexed root owns a reference in addition to the incoming
    /// edge in the command. Interior nodes with a sole owner need no probe.
    pub(super) fn mark(&self, node: Ref<'_>) -> Option<FrozenKind> {
        if node.is_sole_reference() || !matches!(node.object_kind(), lean_rt::obj::ObjKind::Ctor(_)) { return None; }
        if self.frozen_trees.contains_key(&node.addr()) { return Some(FrozenKind::Tree); }
        matches!(self.owned.get(&node.addr()), Some((_, ContextStorage::Frozen))).then_some(FrozenKind::Context)
    }

    pub(super) fn install(&mut self, index: Vec<(FrozenKind, usize)>, values: &[Obj]) -> std::result::Result<(), String> {
        for (kind, slot) in index {
            let node = values[slot].borrow();
            match kind {
                FrozenKind::Context => self.insert(node.downcast()?, ContextStorage::Frozen),
                FrozenKind::Tree => self.insert_frozen_tree(node.downcast()?),
            }
        }
        Ok(())
    }

    /// This context's bindings can be read after its declaration's metavariables retire.
    pub(super) fn is_frozen(&self, m: Ref<'_, MetavarContext>) -> bool {
        matches!(self.owned.get(&m.addr()), Some((_, ContextStorage::Frozen)))
    }

    /// Whether `t` was already materialized as a frozen top-level `InfoTree`.
    pub(super) fn is_frozen_tree(&self, t: Ref<'_, lean::InfoTree>) -> bool {
        self.frozen_trees.contains_key(&t.addr())
    }

    fn sweep_frozen_trees(&mut self, mut unused: impl FnMut(Ref<'_>) -> bool) {
        loop {
            let before = self.frozen_trees.len();
            self.frozen_trees.retain(|_, o| !unused(o.borrow().erase()));
            if self.frozen_trees.len() == before {
                break;
            }
        }
        self.trees_after_sweep = self.frozen_trees.len();
    }

    /// Record `t` as a frozen top-level `InfoTree` while any external reader holds it.
    pub(super) fn insert_frozen_tree(&mut self, t: Ref<'_, lean::InfoTree>) {
        if self.frozen_trees.len() >= self.trees_after_sweep.saturating_mul(2).max(64) {
            self.sweep_frozen_trees(|o| o.is_sole_reference());
        }
        self.frozen_trees.entry(t.addr()).or_insert_with(|| t.to_owned());
    }

    /// Take the instantiation memo cached for frozen context `m`, if `m` is frozen.
    pub(super) fn take_inst_cache(&mut self, m: Ref<'_, MetavarContext>) -> Option<super::terms::Instantiated> {
        let addr = m.addr();
        if !matches!(self.owned.get(&addr), Some((_, ContextStorage::Frozen))) {
            return None;
        }
        if let Some(cache) = self.inst_caches.remove(&addr) {
            self.inst_entries = self.inst_entries.saturating_sub(cache.len());
            Some(cache)
        } else {
            Some(super::terms::Instantiated::default())
        }
    }

    /// Return the instantiation memo for frozen context `m`, enforcing a deterministic entry cap.
    pub(super) fn put_inst_cache(&mut self, m: Ref<'_, MetavarContext>, cache: super::terms::Instantiated) {
        const MAX_FROZEN_INST_ENTRIES: usize = 8_192;
        let addr = m.addr();
        if !matches!(self.owned.get(&addr), Some((_, ContextStorage::Frozen))) {
            return;
        }
        let n = cache.len();
        if n == 0 || n > MAX_FROZEN_INST_ENTRIES {
            return;
        }
        if self.inst_entries + n > MAX_FROZEN_INST_ENTRIES {
            self.inst_caches.clear();
            self.inst_entries = 0;
        }
        self.inst_entries += n;
        self.inst_caches.insert(addr, cache);
    }

    /// Release the module's indexed contexts.
    pub(super) fn clear(&mut self) {
        self.owned.clear();
        self.live_after_sweep = 0;
        self.frozen_trees.clear();
        self.trees_after_sweep = 0;
        self.inst_caches.clear();
        self.inst_entries = 0;
    }

    fn insert(&mut self, m: Ref<'_, MetavarContext>, storage: ContextStorage) {
        m.note_task_free_mctx();
        // Readers, including deferred linters, can hold a context after its command returns. Release
        // contexts only this set holds once the set doubles (a persistent context is not exclusive).
        if self.owned.len() >= self.live_after_sweep.saturating_mul(2).max(64) {
            self.sweep_frozen_trees(|o| o.is_sole_reference());
            self.owned.retain(|_, (o, _)| !o.borrow().erase().is_sole_reference());
            self.live_after_sweep = self.owned.len();
            let owned = &self.owned;
            self.inst_caches.retain(|k, _| owned.contains_key(k));
            self.inst_entries = self.inst_caches.values().map(|c| c.len()).sum();
        }
        match self.owned.get_mut(&m.addr()) {
            Some(entry) => {
                if !matches!(storage, ContextStorage::Frozen) {
                    if let Some(old) = self.inst_caches.remove(&m.addr()) {
                        self.inst_entries = self.inst_entries.saturating_sub(old.len());
                    }
                }
                entry.1 = storage;
            }
            None => { self.owned.insert(m.addr(), (m.to_owned(), storage)); }
        }
    }

    pub(super) fn forget_tactics(&mut self, objects: &mut super::handles::Objects) {
        // Release tree roots and their certificates before looking for
        // contexts that only those trees held.
        objects.sweep_with(|unused| self.sweep_frozen_trees(unused));
        objects.sweep_with(|unused| {
            self.owned.retain(|_, (m, storage)| matches!(storage, ContextStorage::Frozen) && !unused(m.borrow().erase()));
        });
        self.live_after_sweep = self.owned.len();
        self.inst_caches.clear();
        self.inst_entries = 0;
    }
}

/// `o` as a value of type `T`, which its outermost object is checked to be.
fn typed<T: lean_rt::verified::Shape>(o: Obj) -> R<Obj<T>> {
    o.borrow().downcast::<T>().map(|t| t.to_owned()).map_err(lean_rt::interp::Trap)
}

/// `f` on the running conversion.
fn with_conv<C: Core, T>(rt: &mut Rt<H<C>>, f: impl FnOnce(&mut Conv, &mut Rt<H<C>>) -> R<T>) -> R<T> {
    let mut c = rt.host.info_conv.take().expect("an info tree conversion running");
    let r = f(&mut c, rt);
    rt.host.info_conv = Some(c);
    r
}

pub(super) fn empty_mctx_obj<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<MetavarContext>> {
    if let Some(m) = &rt.host.info_empty_mctx {
        return Ok(m.clone());
    }
    let m = lean_rt::calls::info_empty_mctx(rt, Obj::scalar(0))?;
    m.mark_persistent();
    rt.host.info_empty_mctx = Some(m.clone());
    Ok(m)
}

fn file_map_obj<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<lean::FileMap>> {
    if let Some(f) = &rt.host.diagnostic_file {
        return Ok(f.borrow().snd().to_owned());
    }
    let f = super::messages::initial_file(rt)?;
    let fm = f.borrow().snd().to_owned();
    rt.host.diagnostic_file = Some(f);
    Ok(fm)
}

fn name_of_parts(parts: &[&str]) -> Obj<lean::Name> {
    let mut n = Obj::<lean::Name>::anonymous_impl();
    for &part in parts {
        n = lean_rt::name::mk_str(n, part);
    }
    n
}

fn body_info_name_obj<C: Core>(rt: &mut Rt<H<C>>) -> Obj<lean::Name> {
    if let Some(n) = &rt.host.info_body_name {
        return n.clone();
    }
    let n = name_of_parts(&["Lean", "Elab", "Term", "BodyInfo"]);
    n.mark_persistent();
    rt.host.info_body_name = Some(n.clone());
    n
}

impl Conv {
    fn new([fvar_prefix, mvar_prefix, lmvar_prefix, ngen_prefix]: [Obj<lean::Name>; 4], var_bases: [u64; 3], env: Obj, mctx: Option<Obj<MetavarContext>>, mctx_shell: Option<Shell>, live: bool, keep_var_names: bool) -> Self {
        let fvar_only_prefix = Obj::<lean::Name>::of_str("_leap_fvar");
        Self {
            fvar_prefix, mvar_prefix, lmvar_prefix, fvar_only_prefix, var_bases, ngen_prefix, env, mctx, mctx_shell, live, keep_var_names,
            exprs: Default::default(), levels: Default::default(), lctxs: Default::default(),
            raw_lctxs: Default::default(), tactic_history: History::default(),
            tactic_contexts: Default::default(), pending_contexts: Vec::new(), pending_frozen: Vec::new(), last_projection: None,
            tactic_roots: None,
            stxs: Default::default(), elaborators: Default::default(), lean_levels: Default::default(), lean_exprs: Default::default(), lean_recorded_levels: Default::default(), lean_recorded_exprs: Default::default(), lean_mctxs: Default::default(), lean_lctxs: Default::default(),
            mvars: Vec::new(), mvars_seen: Default::default(), lmvars: Vec::new(), lmvars_seen: Default::default(),
            tactic_unrecorded: Default::default(), recorded_levels: Default::default(),
            recorded_todo: Vec::new(), recorded_level_todo: Vec::new(),
            holes: Vec::new(), lazy_bodies: None, lazy_prefix: Obj::<lean::Name>::of_str("_leap_async_body"), insts: Default::default(),
        }
    }

    /// The metavariable context of the conversion's trees.
    fn trees_mctx(&self) -> Obj<MetavarContext> {
        self.mctx.clone().expect("a conversion of trees has their metavariable context")
    }

    fn var(prefix: &Obj<lean::Name>, base: u64, i: u32) -> Obj<lean::Name> {
        lean_rt::name::mk_num(prefix.clone(), base + i as u64)
    }

    /// Every version of a local declaration has the same Lean free-variable ID.
    fn fvar<C: Core>(&self, rt: &mut Rt<H<C>>, i: u32) -> Obj<lean::Name> {
        if self.live || self.keep_var_names {
            return handles::fvar_name(&mut rt.host, i);
        }
        Self::var(&self.fvar_prefix, self.var_bases[0], rt.elab().m.st_ref().fvar_root(i))
    }

    /// The conversion's name for metavariable `m`.
    fn mvar<C: Core>(&self, rt: &mut Rt<H<C>>, m: u32) -> Obj<lean::Name> {
        if self.live || self.keep_var_names {
            return handles::mvar_name(&mut rt.host, m);
        }
        Self::var(&self.mvar_prefix, self.var_bases[1], m)
    }

    fn level<C: Core>(&mut self, rt: &mut Rt<H<C>>, l: Level) -> R<Obj<lean::Level>> {
        if let Some(o) = self.levels.get(&l.0) {
            return Ok(o.clone());
        }
        use super::terms::constructors::{mk_level_max, mk_level_mvar, mk_level_param, mk_level_succ};
        let n = rt.elab().m.st_ref().lv.get(l);
        let o = match n {
            LNode::Zero => Obj::<lean::Level>::zero_impl(),
            LNode::Succ(u) => {
                let u = self.level(rt, u)?;
                mk_level_succ(rt, u)?
            }
            LNode::Max(u, v) | LNode::IMax(u, v) => {
                let (u, v) = (self.level(rt, u)?, self.level(rt, v)?);
                mk_level_max(rt, matches!(n, LNode::IMax(..)), u, v)?
            }
            LNode::Param(p) => {
                let p = syntax::lean_name_owned(&mut rt.host, p);
                mk_level_param(p)
            }
            LNode::MVar(m) => {
                let name = if self.keep_var_names {
                    handles::level_name(&mut rt.host, m)
                } else {
                    Self::var(&self.lmvar_prefix, self.var_bases[2], m)
                };
                mk_level_mvar(name)
            }
        };
        self.levels.insert(l.0, o.clone());
        Ok(o)
    }

    fn levels<C: Core>(&mut self, rt: &mut Rt<H<C>>, us: crate::level::Levels) -> R<Obj<List<lean::Level>>> {
        let slice = rt.elab().m.st_ref().lv.list_get(us);
        if slice.is_empty() {
            return Ok(Obj::list_of(std::iter::empty()));
        }
        let us: smallvec::SmallVec<[Level; 4]> = slice.iter().copied().collect();
        let mut out: smallvec::SmallVec<[Obj<lean::Level>; 4]> = smallvec::SmallVec::with_capacity(us.len());
        for u in us {
            out.push(self.level(rt, u)?);
        }
        Ok(Obj::list_of(out.into_iter()))
    }

    /// `e`, its metavariables instantiated first by the caller, as a Lean term: children first, with an explicit
    /// stack since terms can be very deep.
    fn expr<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<Obj<lean::Expr>> {
        if self.live {
            return Ok(boundary::lean_expr(&mut rt.host, e));
        }
        self.expr_rec(rt, e, 0, false)
    }

    fn drain_tactic_unrecorded<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) {
        let st = rt.elab().m.st_ref();
        self.recorded_todo.clear();
        self.recorded_todo.push(e);
        while let Some(cur) = self.recorded_todo.pop() {
            match st.get(cur) {
                E::MVar(i) => {
                    if self.mvars_seen.insert(i) {
                        self.mvars.push(i);
                    }
                }
                E::Sort(l) => self.collect_recorded_level(&st.lv, l),
                E::Const(_, us) => {
                    for &l in st.lv.list_get(us) {
                        self.collect_recorded_level(&st.lv, l);
                    }
                }
                E::App(f, a) => {
                    if self.tactic_unrecorded.remove(&f) { self.recorded_todo.push(f); }
                    if self.tactic_unrecorded.remove(&a) { self.recorded_todo.push(a); }
                }
                E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => {
                    if self.tactic_unrecorded.remove(&d) { self.recorded_todo.push(d); }
                    if self.tactic_unrecorded.remove(&b) { self.recorded_todo.push(b); }
                }
                E::Let(_, t, v, b, _) => {
                    if self.tactic_unrecorded.remove(&t) { self.recorded_todo.push(t); }
                    if self.tactic_unrecorded.remove(&v) { self.recorded_todo.push(v); }
                    if self.tactic_unrecorded.remove(&b) { self.recorded_todo.push(b); }
                }
                E::Proj(_, _, x) | E::MData(_, x) => {
                    if self.tactic_unrecorded.remove(&x) { self.recorded_todo.push(x); }
                }
                _ => {}
            }
        }
    }

    /// The reader has the same stable store IDs and resolves each handle in
    /// its own runtime. Only a variable needs a name from this conversion.
    fn stable_expr<C: Core>(rt: &mut Rt<H<C>>, e: Expr) -> Option<Obj<lean::Expr>> {
        let ex = &rt.elab().m.st_ref().ex;
        (ex.is_stable(e) && !ex.has_any_mvar(e) && !ex.has_fvar(e))
            .then(|| handles::term(&mut rt.host, e))
    }

    fn expr_rec<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr, depth: u32, record: bool) -> R<Obj<lean::Expr>> {
        if let Some(o) = self.exprs.get(&e.0) {
            let o = o.clone();
            if record && !self.tactic_unrecorded.is_empty() && self.tactic_unrecorded.remove(&e) {
                self.drain_tactic_unrecorded(rt, e);
            }
            return Ok(o);
        }
        if let Some(o) = Self::stable_expr(rt, e) {
            return Ok(o);
        }
        if depth >= 2048 {
            return self.expr_iter(rt, e, record);
        }
        use super::terms::constructors::{mk_app, mk_binding, mk_const, mk_fvar, mk_let, mk_mvar, mk_sort};
        use super::terms::{mk_bvar, mk_mdata, mk_proj};
        let n = rt.elab().m.st_ref().get(e);
        let o = match n {
            E::BVar(j) => mk_bvar(rt, j as usize)?,
            E::FVar(i) => mk_fvar(self.fvar(rt, i)),
            E::MVar(m) => {
                if record && self.mvars_seen.insert(m) {
                    self.mvars.push(m);
                }
                mk_mvar(self.mvar(rt, m))
            }
            E::Sort(l) => {
                if record {
                    self.collect_recorded_level(&rt.elab().m.st_ref().lv, l);
                }
                let l = self.level(rt, l)?;
                mk_sort(rt, l)?
            }
            E::Const(c, us) => {
                if record {
                    let lv = &rt.elab().m.st_ref().lv;
                    for &l in lv.list_get(us) {
                        self.collect_recorded_level(lv, l);
                    }
                }
                let c = syntax::lean_name_owned(&mut rt.host, c);
                let us = self.levels(rt, us)?;
                mk_const(rt, c, us)?
            }
            E::Nat(k) => {
                let l = typed(handles::literal(&mut rt.host, e, n))?;
                let data = lean_rt::name::mix_hash(3, k) as u32 as u64;
                Obj::<lean::Expr>::lit_impl(data, l)
            }
            E::BigNat(i) => {
                let k = super::terms::constructors::bignat_hash(&rt.elab().m.st_ref().ex.bignats[i as usize]);
                let l = typed(handles::literal(&mut rt.host, e, n))?;
                let data = lean_rt::name::mix_hash(3, k) as u32 as u64;
                Obj::<lean::Expr>::lit_impl(data, l)
            }
            E::Str(i) => {
                let sh = lean_rt::name::string_hash(rt.elab().m.st_ref().ex.strs[i as usize].as_bytes());
                let l = typed(handles::literal(&mut rt.host, e, n))?;
                let data = lean_rt::name::mix_hash(3, sh) as u32 as u64;
                Obj::<lean::Expr>::lit_impl(data, l)
            }
            E::App(f, a) => {
                let f = self.expr_rec(rt, f, depth + 1, record)?;
                let a = self.expr_rec(rt, a, depth + 1, record)?;
                mk_app(rt, f, a)?
            }
            E::Lam(y, bi, t, b) | E::Pi(y, bi, t, b) => {
                let t = self.expr_rec(rt, t, depth + 1, record)?;
                let b = self.expr_rec(rt, b, depth + 1, record)?;
                let y = syntax::lean_name_owned(&mut rt.host, y);
                let bi = handles::bi_byte(bi) as u8;
                mk_binding(rt, if matches!(n, E::Lam(..)) { 6 } else { 7 }, y, t, b, bi)?
            }
            E::Let(y, t, v, b, nondep) => {
                let t = self.expr_rec(rt, t, depth + 1, record)?;
                let v = self.expr_rec(rt, v, depth + 1, record)?;
                let b = self.expr_rec(rt, b, depth + 1, record)?;
                let y = syntax::lean_name_owned(&mut rt.host, y);
                mk_let(rt, y, t, v, b, nondep)?
            }
            E::MData(kv, y) => {
                let y = self.expr_rec(rt, y, depth + 1, record)?;
                let kv = typed(handles::kvmap(&mut rt.host, kv))?;
                mk_mdata(rt, kv, y)?
            }
            E::Proj(s, j, y) => {
                let y = self.expr_rec(rt, y, depth + 1, record)?;
                let s = syntax::lean_name_owned(&mut rt.host, s);
                let index = handles::projection_index(&mut rt.host, j);
                mk_proj(rt, s, typed(index)?, y)?
            }
        };
        if !record && rt.elab().m.st_ref().ex.has_any_mvar(e) {
            self.tactic_unrecorded.insert(e);
        }
        self.exprs.insert(e.0, o.clone());
        Ok(o)
    }

    #[cold]
    #[inline(never)]
    fn expr_iter<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr, record: bool) -> R<Obj<lean::Expr>> {
        use super::terms::constructors::{mk_app, mk_binding, mk_const, mk_fvar, mk_let, mk_mvar, mk_sort};
        use super::terms::{mk_bvar, mk_mdata, mk_proj};
        let mut stack: smallvec::SmallVec<[(Expr, bool); 16]> = smallvec::smallvec![(e, false)];
        while let Some((x, ready)) = stack.pop() {
            if self.exprs.contains_key(&x.0) {
                if record && !self.tactic_unrecorded.is_empty() && self.tactic_unrecorded.remove(&x) {
                    self.drain_tactic_unrecorded(rt, x);
                }
                continue;
            }
            if !ready && let Some(o) = Self::stable_expr(rt, x) {
                self.exprs.insert(x.0, o);
                continue;
            }
            let n = rt.elab().m.st_ref().get(x);
            if !ready {
                let leaf = match n {
                    E::BVar(j) => Some(mk_bvar(rt, j as usize)?),
                    E::FVar(i) => Some(mk_fvar(self.fvar(rt, i))),
                    E::MVar(m) => {
                        if record && self.mvars_seen.insert(m) {
                            self.mvars.push(m);
                        }
                        Some(mk_mvar(self.mvar(rt, m)))
                    }
                    E::Sort(l) => {
                        if record {
                            self.collect_recorded_level(&rt.elab().m.st_ref().lv, l);
                        }
                        let l = self.level(rt, l)?;
                        Some(mk_sort(rt, l)?)
                    }
                    E::Const(c, us) => {
                        if record {
                            let lv = &rt.elab().m.st_ref().lv;
                            for &l in lv.list_get(us) {
                                self.collect_recorded_level(lv, l);
                            }
                        }
                        let c = syntax::lean_name_owned(&mut rt.host, c);
                        let us = self.levels(rt, us)?;
                        Some(mk_const(rt, c, us)?)
                    }
                    E::Nat(k) => {
                        let l = typed(handles::literal(&mut rt.host, x, n))?;
                        let data = lean_rt::name::mix_hash(3, k) as u32 as u64;
                        Some(Obj::<lean::Expr>::lit_impl(data, l))
                    }
                    E::BigNat(i) => {
                        let k = super::terms::constructors::bignat_hash(&rt.elab().m.st_ref().ex.bignats[i as usize]);
                        let l = typed(handles::literal(&mut rt.host, x, n))?;
                        let data = lean_rt::name::mix_hash(3, k) as u32 as u64;
                        Some(Obj::<lean::Expr>::lit_impl(data, l))
                    }
                    E::Str(i) => {
                        let sh = lean_rt::name::string_hash(rt.elab().m.st_ref().ex.strs[i as usize].as_bytes());
                        let l = typed(handles::literal(&mut rt.host, x, n))?;
                        let data = lean_rt::name::mix_hash(3, sh) as u32 as u64;
                        Some(Obj::<lean::Expr>::lit_impl(data, l))
                    }
                    E::App(f, a) => {
                        stack.push((x, true));
                        if !self.exprs.contains_key(&a.0) || (record && self.tactic_unrecorded.contains(&a)) { stack.push((a, false)); }
                        if !self.exprs.contains_key(&f.0) || (record && self.tactic_unrecorded.contains(&f)) { stack.push((f, false)); }
                        None
                    }
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                        stack.push((x, true));
                        if !self.exprs.contains_key(&b.0) || (record && self.tactic_unrecorded.contains(&b)) { stack.push((b, false)); }
                        if !self.exprs.contains_key(&t.0) || (record && self.tactic_unrecorded.contains(&t)) { stack.push((t, false)); }
                        None
                    }
                    E::Let(_, t, v, b, _) => {
                        stack.push((x, true));
                        if !self.exprs.contains_key(&b.0) || (record && self.tactic_unrecorded.contains(&b)) { stack.push((b, false)); }
                        if !self.exprs.contains_key(&v.0) || (record && self.tactic_unrecorded.contains(&v)) { stack.push((v, false)); }
                        if !self.exprs.contains_key(&t.0) || (record && self.tactic_unrecorded.contains(&t)) { stack.push((t, false)); }
                        None
                    }
                    E::Proj(_, _, y) | E::MData(_, y) => {
                        stack.push((x, true));
                        if !self.exprs.contains_key(&y.0) || (record && self.tactic_unrecorded.contains(&y)) { stack.push((y, false)); }
                        None
                    }
                };
                if let Some(o) = leaf {
                    if !record && rt.elab().m.st_ref().ex.has_any_mvar(x) {
                        self.tactic_unrecorded.insert(x);
                    }
                    self.exprs.insert(x.0, o);
                }
                continue;
            }
            let kid = |s: &Self, k: Expr| s.exprs[&k.0].clone();
            let name = |rt: &mut Rt<H<C>>, n| syntax::lean_name_owned(&mut rt.host, n);
            let o = match n {
                E::App(f, a) => mk_app(rt, kid(self, f), kid(self, a))?,
                E::Lam(y, bi, t, b) | E::Pi(y, bi, t, b) => {
                    let (y, bi) = (name(rt, y), handles::bi_byte(bi) as u8);
                    mk_binding(rt, if matches!(n, E::Lam(..)) { 6 } else { 7 }, y, kid(self, t), kid(self, b), bi)?
                }
                E::Let(y, t, v, b, nondep) => {
                    let y = name(rt, y);
                    mk_let(rt, y, kid(self, t), kid(self, v), kid(self, b), nondep)?
                }
                E::MData(kv, y) => {
                    let kv = typed(handles::kvmap(&mut rt.host, kv))?;
                    mk_mdata(rt, kv, kid(self, y))?
                }
                E::Proj(s, j, y) => {
                    let s = name(rt, s);
                    let index = handles::projection_index(&mut rt.host, j);
                    mk_proj(rt, s, typed(index)?, kid(self, y))?
                }
                _ => unreachable!("leaf expr handled on first visit"),
            };
            if !record && rt.elab().m.st_ref().ex.has_any_mvar(x) {
                self.tactic_unrecorded.insert(x);
            }
            self.exprs.insert(x.0, o);
        }
        Ok(self.exprs[&e.0].clone())
    }

    /// `e` with its metavariables instantiated, as a Lean term.
    fn term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<Obj<lean::Expr>> {
        if let Some(roots) = &mut self.tactic_roots {
            if rt.elab().m.st_ref().ex.has_any_mvar(e) {
                roots.terms.push(e);
            }
            return self.expr(rt, e);
        }
        if self.live {
            return self.expr(rt, e);
        }
        let e = rt.elab().m.instantiate_mvars(e);
        self.recorded_term(rt, e)
    }

    fn collect_recorded_level(&mut self, lv: &crate::level::LevelStore, l: Level) {
        if !lv.has_mvar(l) || !self.recorded_levels.insert(l) {
            return;
        }
        self.recorded_level_todo.clear();
        self.recorded_level_todo.push(l);
        while let Some(cur) = self.recorded_level_todo.pop() {
            match lv.get(cur) {
                crate::level::LNode::MVar(i) => {
                    if self.lmvars_seen.insert(i) {
                        self.lmvars.push(i);
                    }
                }
                crate::level::LNode::Succ(x) => {
                    if lv.has_mvar(x) && self.recorded_levels.insert(x) {
                        self.recorded_level_todo.push(x);
                    }
                }
                crate::level::LNode::Max(a, b) | crate::level::LNode::IMax(a, b) => {
                    if lv.has_mvar(b) && self.recorded_levels.insert(b) {
                        self.recorded_level_todo.push(b);
                    }
                    if lv.has_mvar(a) && self.recorded_levels.insert(a) {
                        self.recorded_level_todo.push(a);
                    }
                }
                _ => {}
            }
        }
    }

    /// Keep a recorded expression's metavariables for its tree context to interpret.
    fn recorded_term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<Obj<lean::Expr>> {
        if self.live {
            return Ok(boundary::lean_expr(&mut rt.host, e));
        }
        self.expr_rec(rt, e, 0, true)
    }

    /// A term info's term as the elaborator recorded it: in a declaration's trees, its metavariables kept, which the
    /// trees' context declares with their assignments, as Lean's trees hold it; a linter that reads it without
    /// instantiating (the index variable linter) sees no variable unification put in place afterwards.
    fn info_term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<Obj<lean::Expr>> {
        if self.live || self.tactic_roots.is_some() {
            return self.term(rt, e);
        }
        self.recorded_term(rt, e)
    }

    fn opt_term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Option<Expr>) -> R<Obj<Opt<lean::Expr>>> {
        Ok(match e {
            Some(e) => Obj::some(if self.live { self.term(rt, e)? } else { self.recorded_term(rt, e)? }),
            None => Obj::none(),
        })
    }

    /// The local context `c` as Lean's, built on its predecessor's.
    fn lctx<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: Ctx) -> R<Obj<lean::LocalContext>> {
        if let Some(roots) = &mut self.tactic_roots {
            roots.locals.push(c);
            return self.local_context(rt, c, true);
        }
        self.local_context(rt, c, false)
    }

    fn local_context<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: Ctx, raw: bool) -> R<Obj<lean::LocalContext>> {
        if self.live {
            return super::state::lean_lctx(rt, c);
        }
        let lookup = if raw { &self.raw_lctxs } else { &self.lctxs };
        let mut suffix = smallvec::SmallVec::<[_; 16]>::new();
        let mut prefix = c;
        let mut l = loop {
            let step = match lookup.get(&prefix.0) {
                Some(LocalPrefix::Full(l)) => break l.clone(),
                Some(LocalPrefix::Step(slot)) => Some(slot.clone()),
                None => None,
            };
            let Some((prev, x)) = rt.elab().m.ctx_tail(prefix) else { break state::lctx_empty_obj() };
            suffix.push((prefix, x, step));
            prefix = prev;
        };
        for (ctx, x, step) in suffix.into_iter().rev() {
            if let Some(slot) = step {
                l = state::lctx_reuse_slot(l, slot);
                let cache = if raw { &mut self.raw_lctxs } else { &mut self.lctxs };
                cache.insert(ctx.0, LocalPrefix::Full(l.clone()));
                continue;
            }
            let d = rt.elab().m.fdecl(x).clone();
            let id = self.fvar(rt, x);
            let un = syntax::lean_name_owned(&mut rt.host, d.name);
            let ty = if raw { self.expr(rt, d.ty)? } else { self.term(rt, d.ty)? };
            l = match (d.val, d.kind) {
                (None, crate::meta::LocalKind::AuxDecl(Some(full))) => {
                    let full = syntax::lean_name_owned(&mut rt.host, full);
                    lean_rt::calls::lctx_mk_aux_decl(rt, l, id, un, ty, full)?
                }
                (None, kind) => state::lctx_mk_local_decl(l, id, un, ty, handles::bi_byte(d.bi) as u8, kind.lean_index() as u8),
                (Some(v), kind) => {
                    let v = if raw { self.expr(rt, v)? } else { self.term(rt, v)? };
                    state::lctx_mk_let_decl(l, id, un, ty, v, d.nondep, kind.lean_index() as u8)
                }
            };
            // mkAuxDecl also extends auxDeclToFullName, which a slot alone cannot reproduce.
            let entry = if ctx == c || matches!(d.kind, crate::meta::LocalKind::AuxDecl(Some(_))) {
                LocalPrefix::Full(l.clone())
            } else {
                LocalPrefix::Step(state::pa_last(l.borrow().decls()).expect("just appended a declaration").to_owned())
            };
            let cache = if raw { &mut self.raw_lctxs } else { &mut self.lctxs };
            cache.insert(ctx.0, entry);
        }
        Ok(l)
    }

    /// Native syntax as Lean's, a subtree converted once.
    fn syntax<C: Core>(&mut self, rt: &mut Rt<H<C>>, s: &Syntax) -> Obj<lean::Syntax> {
        use crate::syntax::Node;
        let key = (std::sync::Arc::as_ptr(&s.0) as usize, s.1);
        if let Some(o) = self.stxs.get(&key) {
            return o.clone();
        }
        let o = match &*s.0 {
            Node::Missing => Obj::<lean::Syntax>::missing(),
            Node::Node(k, args) => {
                let mut xs: smallvec::SmallVec<[Obj<lean::Syntax>; 8]> = smallvec::SmallVec::with_capacity(args.len());
                for a in args {
                    xs.push(self.syntax(rt, a));
                }
                let info = parser::encode_info(rt.host.source.borrow(), s.1);
                Obj::<lean::Syntax>::node(info, syntax::lean_name_owned(&mut rt.host, *k), Obj::array_of(xs.into_iter()))
            }
            Node::Atom(v) => {
                let info = parser::encode_info(rt.host.source.borrow(), s.1);
                Obj::<lean::Syntax>::atom(info, Obj::string_of(v))
            }
            Node::Ident(n, pre) => {
                let (a, b) = match s.1 {
                    crate::syntax::Info::Orig { pos, end, .. } => (pos, end),
                    _ => (0, 0),
                };
                let info = parser::encode_info(rt.host.source.borrow(), s.1);
                let sub = parser::substring(rt.host.source.borrow(), a, b);
                let val = syntax::lean_name_owned(&mut rt.host, *n);
                Obj::<lean::Syntax>::ident(info, sub, val, parser::encode_preresolved(&mut rt.host, pre))
            }
        };
        self.stxs.insert(key, o.clone());
        o
    }

    fn elaborator<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Elaborator) -> R<Obj<lean::Name>> {
        let (cat, kind) = match e {
            Elaborator::Anonymous => return Ok(Obj::<lean::Name>::anonymous_impl()),
            Elaborator::Decl(n) => return Ok(syntax::lean_name_owned(&mut rt.host, n)),
            Elaborator::TermKind(k) => (0u8, k),
            Elaborator::CommandKind(k) => (1, k),
            Elaborator::TacticKind(k) => (2, k),
        };
        if let Some(o) = self.elaborators.get(&(cat, kind.0)) {
            return Ok(o.clone());
        }
        if let Some(key) = env::elaborator_exts_key(rt, self.env.borrow())? {
            if rt.host.info_elaborators_key.as_ref() != Some(&key) {
                rt.host.info_elaborators.clear();
                rt.host.info_elaborators_key = Some(key);
            }
            if let Some(o) = rt.host.info_elaborators.get(&(cat, kind.0)) {
                let o = o.clone();
                self.elaborators.insert((cat, kind.0), o.clone());
                return Ok(o);
            }
            let k = syntax::lean_name_owned(&mut rt.host, kind);
            let category = Obj::<lean_rt::view::Nat>::small(cat as usize);
            let o = lean_rt::calls::elaborator_of(rt, self.env.clone(), category.borrow(), k.borrow())?;
            o.mark_persistent();
            rt.host.info_elaborators.insert((cat, kind.0), o.clone());
            self.elaborators.insert((cat, kind.0), o.clone());
            return Ok(o);
        }
        let k = syntax::lean_name_owned(&mut rt.host, kind);
        let category = Obj::<lean_rt::view::Nat>::small(cat as usize);
        let o = lean_rt::calls::elaborator_of(rt, self.env.clone(), category.borrow(), k.borrow())?;
        o.mark_persistent();
        self.elaborators.insert((cat, kind.0), o.clone());
        Ok(o)
    }

    fn info<C: Core>(&mut self, rt: &mut Rt<H<C>>, i: &Info, roots: TacticRoots) -> R<Obj<lean::Info>> {
        use lean_rt::calls::{async_body_info, choice_resolution_info, coe_expansion_info, decl_value_info, unused_simp_args_info};
        let name = |rt: &mut Rt<H<C>>, n: crate::name::Name| syntax::lean_name_owned(&mut rt.host, n);
        let out = match i {
            Info::Term { elaborator, stx, lctx, expected, expr, is_binder, displayable } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                let expr = self.info_term(rt, *expr)?;
                Obj::<lean::Info>::of_term_info(Obj::<lean::TermInfo>::new(
                    Obj::<lean::ElabInfo>::new(el, stx), lctx, expected, expr, *is_binder, *displayable,
                ))
            }
            Info::PartialTerm { elaborator, stx, lctx, expected } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                Obj::<lean::Info>::of_partial_term_info(Obj::<lean::PartialTermInfo>::new(
                    Obj::<lean::ElabInfo>::new(el, stx), lctx, expected,
                ))
            }
            Info::Command { elaborator, stx } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                Obj::<lean::Info>::of_command_info(Obj::<lean::ElabInfo>::new(el, stx))
            }
            Info::Tactic { elaborator, stx, before, after } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                let goals = |s: &Self, rt: &mut Rt<H<C>>, gs: &[u32]| -> Obj<List<lean::MVarId>> {
                    let mut out: smallvec::SmallVec<[Obj<lean::MVarId>; 4]> = smallvec::SmallVec::with_capacity(gs.len());
                    for &m in gs {
                        out.push(s.mvar(rt, m));
                    }
                    Obj::list_of(out.into_iter())
                };
                let goals_before = goals(self, rt, &before.goals);
                let goals_after = goals(self, rt, &after.goals);
                let mctx_before = self.tactic_context(rt, before, &[], TacticRoots::default())?;
                let mctx_after = self.tactic_context(rt, after, &before.goals, roots)?;
                Obj::<lean::Info>::of_tactic_info(Obj::<lean::TacticInfo>::new(
                    Obj::<lean::ElabInfo>::new(el, stx), mctx_before, goals_before, mctx_after, goals_after,
                ))
            }
            Info::MacroExpansion { lctx, stx, output } => {
                let lctx = self.lctx(rt, *lctx)?;
                let (stx, output) = (self.syntax(rt, stx), self.syntax(rt, output));
                Obj::<lean::Info>::of_macro_expansion_info(Obj::<lean::MacroExpansionInfo>::new(lctx, stx, output))
            }
            Info::FieldCompletion { stx, name: n, lctx, structure } => {
                let stx = self.syntax(rt, stx);
                let n = name(rt, *n);
                let lctx = self.lctx(rt, *lctx)?;
                let structure = name(rt, *structure);
                Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::field_id(stx, Obj::some(n), lctx, structure))
            }
            Info::DotTermCompletion { stx, lctx, expr, expected } => {
                let stx = self.syntax(rt, stx);
                let lctx = self.lctx(rt, *lctx)?;
                let expr = self.term(rt, *expr)?;
                let expected = self.opt_term(rt, *expected)?;
                let ti = Obj::<lean::TermInfo>::new(
                    Obj::<lean::ElabInfo>::new(Obj::<lean::Name>::anonymous_impl(), stx),
                    lctx, expected.clone(), expr, false, false,
                );
                Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::dot(ti, expected))
            }
            Info::DotCompletion { stx, name: n, lctx, expected } => {
                let stx = self.syntax(rt, stx);
                let n = name(rt, *n);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::dot_id(stx, n, lctx, expected))
            }
            Info::IdCompletion { stx, id, dangling, lctx, expected } => {
                let stx = self.syntax(rt, stx);
                let id = name(rt, *id);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::id_(stx, id, *dangling, lctx, expected))
            }
            Info::EndSectionCompletion { stx, id, dangling, scopes } => {
                let stx = self.syntax(rt, stx);
                let id = id.map_or_else(Obj::none, |n| Obj::some(name(rt, n)));
                let scopes = Obj::list_of(scopes.iter().map(|s| Obj::string_of(s)).collect::<Vec<_>>().into_iter());
                Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::end_section(stx, id, *dangling, scopes))
            }
            Info::ErrorNameCompletion { stx, partial } => {
                let stx = self.syntax(rt, stx);
                let partial = self.syntax(rt, partial);
                Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::error_name(stx, partial))
            }
            Info::ErrorName { stx, name: n } => {
                let stx = self.syntax(rt, stx);
                let n = name(rt, *n);
                Obj::<lean::Info>::of_error_name_info(Obj::<lean::ErrorNameInfo>::new(stx, n))
            }
            Info::Field { proj, field, lctx, val, stx } => {
                let (proj, field) = (name(rt, *proj), name(rt, *field));
                let lctx = self.lctx(rt, *lctx)?;
                let val = self.term(rt, *val)?;
                let stx = self.syntax(rt, stx);
                Obj::<lean::Info>::of_field_info(Obj::<lean::FieldInfo>::new(proj, field, lctx, val, stx))
            }
            Info::FieldRedecl { stx } => {
                let stx = self.syntax(rt, stx);
                Obj::<lean::Info>::of_field_redecl_info(stx)
            }
            Info::FVarAlias { user_name, id, base } => {
                let un = name(rt, *user_name);
                let (id, base) = (self.fvar(rt, *id), self.fvar(rt, *base));
                Obj::<lean::Info>::of_f_var_alias_info(Obj::<lean::FVarAliasInfo>::new(un, id, base))
            }
            Info::DeclValue { stx, decl_name, header_ref, is_proof } => {
                let stx = self.syntax(rt, stx);
                let decl_name = name(rt, *decl_name);
                let header_ref = self.syntax(rt, header_ref);
                decl_value_info(rt, stx, decl_name, header_ref, *is_proof)?
            }
            Info::Body { stx, value } => {
                let stx = self.syntax(rt, stx);
                let value = self.opt_term(rt, *value)?;
                let dyn_val = Obj::pair(body_info_name_obj(rt), value.erase());
                Obj::<lean::Info>::of_custom_info(Obj::<lean::CustomInfo>::new(stx, dyn_val.erase()))
            }
            Info::AsyncBody { stx } => {
                let stx = self.syntax(rt, stx);
                async_body_info(rt, stx)?
            }
            Info::CoeExpansion { stx, declarations } => {
                let stx = self.syntax(rt, stx);
                let names: Vec<_> = declarations.iter().map(|&n| name(rt, n)).collect();
                coe_expansion_info(rt, stx, Obj::array_of(names.into_iter()))?
            }
            Info::UnusedSimpArgs { stx, mask } => {
                let stx = self.syntax(rt, stx);
                let mask = Obj::array_of(mask.iter().map(|&b| Obj::scalar(b as usize)).collect::<Vec<_>>().into_iter());
                unused_simp_args_info(rt, stx, mask)?
            }
            Info::Choice { elaborator, stx } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                Obj::<lean::Info>::of_choice_info(Obj::<lean::ElabInfo>::new(el, stx))
            }
            Info::ChoiceResolution { stx, chosen_alt_idx } => {
                let stx = self.syntax(rt, stx);
                choice_resolution_info(rt, stx, Obj::<lean_rt::view::Nat>::of_u64(*chosen_alt_idx as u64))?
            }
        };
        out.borrow().note_task_free_info();
        Ok(out)
    }

    fn context<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: &Context) -> R<Obj<lean::PartialContextInfo>> {
        let out = match c {
            Context::Command => {
                let opts = super::options::caller(rt)?;
                let ns = rt.elab().command.scope.ns;
                let ns = syntax::lean_name_owned(&mut rt.host, ns);
                let opens = super::open_decls(&mut rt.host);
                let file_map = file_map_obj(rt)?;
                let ngen = Obj::<lean::NameGenerator>::new(self.ngen_prefix.clone(), Obj::small(1));
                Obj::<lean::PartialContextInfo>::command_ctx(Obj::<lean::CommandContextInfo>::new(
                    self.env.clone(), Obj::none(), file_map, self.trees_mctx(), opts, ns, opens, ngen,
                ))
            }
            Context::SavedCommand(context) => {
                let file_map = file_map_obj(rt)?;
                let ngen = Obj::<lean::NameGenerator>::new(self.ngen_prefix.clone(), Obj::small(1));
                Obj::<lean::PartialContextInfo>::command_ctx(Obj::<lean::CommandContextInfo>::new(
                    context.env.clone(), Obj::none(), file_map, self.trees_mctx(),
                    context.options.clone(), context.namespace.clone(), context.opens.clone(), ngen,
                ))
            }
            Context::ParentDecl(n) => {
                let n = syntax::lean_name_owned(&mut rt.host, *n);
                Obj::<lean::PartialContextInfo>::parent_decl_ctx(n)
            }
            Context::AutoImplicit(xs) => {
                let mut v = Vec::with_capacity(xs.len());
                for &x in xs {
                    v.push(self.term(rt, x)?);
                }
                Obj::<lean::PartialContextInfo>::auto_implicit_ctx(Obj::array_of(v.into_iter()))
            }
        };
        Ok(out)
    }

    /// A free variable or metavariable ID of Lean code's trees: the conversion's name for an engine variable, Lean's
    /// own ones as they are.
    fn lean_var_id<C: Core>(&mut self, rt: &mut Rt<H<C>>, n: Ref<'_, lean::Name>, mvar: bool) -> Obj<lean::Name> {
        let hs = &rt.host.hs;
        let known = if mvar { hs.mvar_bindings().get(&NameRef(n)) } else { hs.fvar_of.get(&NameRef(n)) };
        match known {
            Some(&i) if mvar => {
                if !self.live && self.mvars_seen.insert(i) { self.mvars.push(i); }
                self.mvar(rt, i)
            }
            Some(&i) => self.fvar(rt, i),
            None => n.to_owned(),
        }
    }

    /// The local instances of context `c` (`LocalInstances`), their variables the conversion's.
    fn insts<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: Ctx) -> R<Obj<Array<lean::LocalInstance>>> {
        if self.live {
            return state::lean_insts(rt, c);
        }
        if let Some(o) = self.insts.get(&c.0) {
            return Ok(o.clone());
        }
        let mut v = Vec::new();
        for x in rt.elab().m.ctx_insts(c) {
            let Some(cls) = rt.elab().m.fdecl(x).inst_class else { continue };
            let fv = rt.elab().m.st().fvar(x);
            let fv = self.expr(rt, fv)?;
            v.push(Obj::<lean::LocalInstance>::new(syntax::lean_name_owned(&mut rt.host, cls), fv));
        }
        let a = Obj::array_of(v.into_iter().rev());
        self.insts.insert(c.0, a.clone());
        Ok(a)
    }

    fn tactic_context<C: Core>(&mut self, rt: &mut Rt<H<C>>, point: &TacticState, extra_goals: &[u32], roots: TacticRoots) -> R<Obj<MetavarContext>> {
        let i = match self.tactic_contexts.get(&point.version) {
            Some(&i) => i,
            None => {
                let empty = empty_mctx_obj(rt)?;
                let shell = Shell::of(empty.borrow().erase());
                let target = shell.object().downcast::<MetavarContext>().expect("MetavarContext shell");
                drop(empty);
                let i = self.pending_contexts.len();
                self.pending_contexts.push((point.version.clone(), TacticRoots::default(), shell, target));
                self.tactic_contexts.insert(point.version.clone(), i);
                i
            }
        };
        let (_, pending, _, target) = &mut self.pending_contexts[i];
        pending.terms.extend(point.goals.iter().chain(extra_goals).map(|&g| rt.elab().m.st().mvar(g)));
        pending.terms.extend(roots.terms);
        pending.locals.extend(roots.locals);
        Ok(target.clone())
    }

    /// Each recorded state shares one projection of everything the converted trees read in
    /// that state. Fill its context before handing the trees to Lean.
    fn finish_tactics<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<()> {
        // An enclosing tactic's after-state precedes its children in the tree. Materialize
        // their snapshots in capture order so adjacent versions share persistent map paths.
        let mut frozen = std::mem::take(&mut self.pending_frozen);
        frozen.sort_by_key(|(order, ..)| *order);
        for (_, projection, shell, target) in frozen {
            let built = self.projected_context(rt, projection)?;
            fill_context(shell, built.borrow());
            rt.host.frozen_mctxs.insert(target.borrow(), ContextStorage::Frozen);
        }
        let mut pending = std::mem::take(&mut self.pending_contexts);
        pending.sort_by_key(|(version, _, _, _)| version.order());
        for (version, mut roots, shell, target) in pending {
            roots.terms.sort_unstable();
            roots.terms.dedup();
            roots.locals.sort_unstable_by_key(|c| c.0);
            roots.locals.dedup();
            let projection = Rc::new(rt.elab().m.project_tactic_version(&version, &mut self.tactic_history, roots.terms, &roots.locals));
            let built = self.projected_context(rt, projection.clone())?;
            fill_context(shell, built.borrow());
            let storage = if self.live { ContextStorage::Tactic(version.order(), projection) } else { ContextStorage::Frozen };
            rt.host.frozen_mctxs.insert(target.borrow(), storage);
        }
        Ok(())
    }

    /// Adjacent projections share the unchanged entries of their persistent maps.
    fn projected_context<C: Core>(&mut self, rt: &mut Rt<H<C>>, projection: Rc<Metavariables>) -> R<Obj<MetavarContext>> {
        let last = self.last_projection.take();
        let empty_fvars = im::OrdMap::new();
        let (old_meta, mut m, mut decls, mut ldecls, mut max_expr, mut max_level) = match last {
            Some(prev) => (Some(prev.meta), prev.mctx, prev.decls, prev.ldecls, prev.next_expr, prev.next_level),
            None => (None, empty_mctx_obj(rt)?, FxHashMap::default(), FxHashMap::default(), 0, 0),
        };
        let (old_exprs, old_levels, old_fvars) = match &old_meta {
            Some(old) => (old.exprs.as_slice(), old.levels.as_slice(), &old.fvar_assignments),
            None => (&[][..], &[][..], &empty_fvars),
        };
        m = state::with_depth(m, projection.depth, projection.level_assign_depth);
        let (mut e_erases, mut e_inserts, mut e_new) = (0usize, 0usize, projection.fvar_assignments.len());
        let (mut d_erases, mut d_inserts, mut d_new) = (0usize, 0usize, 0usize);
        for (old, new) in projection_delta(old_exprs, &projection.exprs, |d| d.0) {
            let nv = new.and_then(|d| d.2);
            if nv.is_some() { e_new += 1; }
            if nv != old.and_then(|d| d.2) {
                if nv.is_some() { e_inserts += 1; } else { e_erases += 1; }
            }
            let nd = new.and_then(|d| d.3.as_ref());
            if nd.is_some() { d_new += 1; }
            if nd != old.and_then(|d| d.3.as_ref()) {
                if nd.is_some() { d_inserts += 1; } else { d_erases += 1; }
            }
        }
        let reset_e = e_erases > 0 && e_new < e_erases + e_inserts;
        let reset_d = d_erases > 0 && d_new < d_erases + d_inserts;
        let mut empty_mctx: Option<Obj<MetavarContext>> = None;
        if reset_e {
            let empty = match &empty_mctx {
                Some(e) => e,
                None => empty_mctx.insert(empty_mctx_obj(rt)?),
            };
            m = state::with_map_field(m, state::mctx::EASSIGNMENT, empty.borrow());
        }
        if reset_d {
            let empty = match &empty_mctx {
                Some(e) => e,
                None => empty_mctx.insert(empty_mctx_obj(rt)?),
            };
            m = state::with_map_field(m, state::mctx::DASSIGNMENT, empty.borrow());
        }
        for (old, new) in projection_delta(old_exprs, &projection.exprs, |d| d.0) {
            let i = new.or(old).expect("a declaration to update").0;
            let mut id_cache: Option<Obj<lean::Name>> = None;
            if let Some((_, d, _, _)) = new && !d.declared() {
                if decls.remove(&i).is_some() {
                    let id = id_cache.get_or_insert_with(|| self.mvar(rt, i));
                    m = state::erase_field(m, state::mctx::DECLS, id.borrow());
                }
            } else if let Some((_, d, _, _)) = new && decls.get(&i) != Some(d) {
                let id = id_cache.get_or_insert_with(|| self.mvar(rt, i));
                let user = syntax::lean_name_owned(&mut rt.host, d.user_name);
                let lctx = self.local_context(rt, d.lctx, true)?;
                let insts = self.insts(rt, d.lctx)?;
                let ty = self.expr(rt, d.ty)?;
                let kind = match d.kind {
                    crate::meta::MKind::Natural => 0,
                    crate::meta::MKind::Synthetic => 1,
                    crate::meta::MKind::SyntheticOpaque => 2,
                };
                let d_obj = state::expr_decl(user, lctx, insts, ty, kind, d.num_scope_args as usize, d.depth, i as usize);
                m = state::add_decl_of(m, id.borrow(), d_obj);
                decls.insert(i, d.clone());
            }
            let value = new.and_then(|d| d.2);
            if reset_e {
                if let Some(e) = value {
                    let id = id_cache.get_or_insert_with(|| self.mvar(rt, i));
                    let v = self.expr(rt, e)?;
                    m = state::assign_expr(m, id.borrow(), v);
                }
            } else if value != old.and_then(|d| d.2) {
                let id = id_cache.get_or_insert_with(|| self.mvar(rt, i));
                let value = value.map(|e| self.expr(rt, e)).transpose()?;
                m = match value { Some(v) => state::assign_expr(m, id.borrow(), v), None => state::erase_field(m, state::mctx::EASSIGNMENT, id.borrow()) };
            }
            let delayed = new.and_then(|d| d.3.as_ref());
            if reset_d {
                if let Some(delayed) = delayed {
                    let id = id_cache.get_or_insert_with(|| self.mvar(rt, i));
                    let fvars = delayed.fvars.iter().map(|&i| {
                        let e = rt.elab().m.st().fvar(i);
                        self.expr(rt, e)
                    }).collect::<R<Vec<_>>>()?;
                    let pending = self.mvar(rt, delayed.pending);
                    let v = Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(fvars.into_iter()), pending);
                    m = state::assign_delayed(m, id.borrow(), v);
                }
            } else if delayed != old.and_then(|d| d.3.as_ref()) {
                let id = id_cache.get_or_insert_with(|| self.mvar(rt, i));
                let value = if let Some(delayed) = delayed {
                    let fvars = delayed.fvars.iter().map(|&i| {
                        let e = rt.elab().m.st().fvar(i);
                        self.expr(rt, e)
                    }).collect::<R<Vec<_>>>()?;
                    let pending = self.mvar(rt, delayed.pending);
                    Some(Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(fvars.into_iter()), pending))
                } else {
                    None
                };
                m = match value { Some(v) => state::assign_delayed(m, id.borrow(), v), None => state::erase_field(m, state::mctx::DASSIGNMENT, id.borrow()) };
            }
        }
        if reset_e {
            for (&i, &e) in &projection.fvar_assignments {
                let id = Self::var(&self.fvar_only_prefix, 0, i);
                let v = self.expr(rt, e)?;
                m = state::assign_expr(m, id.borrow(), v);
            }
        } else if !(old_fvars.ptr_eq(&projection.fvar_assignments)
            || (old_fvars.is_empty() && projection.fvar_assignments.is_empty()))
        {
            for diff in old_fvars.diff(&projection.fvar_assignments) {
                let (i, value) = match diff {
                    im::ordmap::DiffItem::Add(i, e) | im::ordmap::DiffItem::Update { new: (i, e), .. } => (*i, Some(*e)),
                    im::ordmap::DiffItem::Remove(i, _) => (*i, None),
                };
                let id = Self::var(&self.fvar_only_prefix, 0, i);
                let value = value.map(|e| self.expr(rt, e)).transpose()?;
                m = match value { Some(v) => state::assign_expr(m, id.borrow(), v), None => state::erase_field(m, state::mctx::EASSIGNMENT, id.borrow()) };
            }
        }
        let (mut l_erases, mut l_inserts, mut l_new) = (0usize, 0usize, 0usize);
        for (old, new) in projection_delta(old_levels, &projection.levels, |d| d.0) {
            let nv = new.and_then(|d| d.2);
            if nv.is_some() { l_new += 1; }
            if nv != old.and_then(|d| d.2) {
                if nv.is_some() { l_inserts += 1; } else { l_erases += 1; }
            }
        }
        let reset_l = l_erases > 0 && l_new < l_erases + l_inserts;
        if reset_l {
            let empty = match &empty_mctx {
                Some(e) => e,
                None => empty_mctx.insert(empty_mctx_obj(rt)?),
            };
            m = state::with_map_field(m, state::mctx::LASSIGNMENT, empty.borrow());
        }
        for (old, new) in projection_delta(old_levels, &projection.levels, |d| d.0) {
            let i = new.or(old).expect("a universe declaration to update").0;
            let mut id_cache: Option<Obj<lean::Name>> = None;
            let make_id = |rt: &mut Rt<H<C>>| if self.live {
                handles::level_name(&mut rt.host, i)
            } else {
                Self::var(&self.lmvar_prefix, self.var_bases[2], i)
            };
            if let Some(&(_, depth, _)) = new
                && ldecls.get(&i).copied().unwrap_or(u32::MAX) != depth
            {
                let id = id_cache.get_or_insert_with(|| make_id(rt));
                m = state::project_level_decl(m, id.borrow(), depth, || i as usize);
                ldecls.insert(i, depth);
            }
            let value = new.and_then(|d| d.2);
            if reset_l {
                if let Some(l) = value {
                    let id = id_cache.get_or_insert_with(|| make_id(rt));
                    let v = if self.live {
                        handles::level(&mut rt.host, l)
                    } else {
                        self.level(rt, l)?
                    };
                    m = state::assign_level(m, id.borrow(), v);
                }
            } else if value != old.and_then(|d| d.2) {
                let id = id_cache.get_or_insert_with(|| make_id(rt));
                let value = value.map(|l| if self.live {
                    Ok(handles::level(&mut rt.host, l))
                } else {
                    self.level(rt, l)
                }).transpose()?;
                m = match value { Some(v) => state::assign_level(m, id.borrow(), v), None => state::erase_field(m, state::mctx::LASSIGNMENT, id.borrow()) };
            }
        }
        // A name can be shared by several metavariables. Rebuild its table in declaration order when the names change.
        let old_names = old_exprs.iter().filter(|d| d.1.declared() && !d.1.user_name.is_anon()).map(|d| (d.0, d.1.user_name));
        let new_names = projection.exprs.iter().filter(|d| d.1.declared() && !d.1.user_name.is_anon()).map(|d| (d.0, d.1.user_name));
        if !old_names.eq(new_names.clone()) {
            let empty = match &empty_mctx {
                Some(e) => e,
                None => empty_mctx.insert(empty_mctx_obj(rt)?),
            };
            m = state::with_user_names(m, empty.borrow());
            for (i, name) in new_names {
                let id = self.mvar(rt, i);
                let name = syntax::lean_name_owned(&mut rt.host, name);
                m = state::add_user_name(m, name, id.borrow());
            }
        }
        max_expr = max_expr.max(projection.exprs.iter().rev().find(|d| d.1.declared()).map_or(0, |d| d.0 as usize + 1));
        max_level = max_level.max(projection.levels.iter().rev().find(|d| d.1 != u32::MAX).map_or(0, |d| d.0 as usize + 1));
        m = state::with_counters(m, max_expr, max_level);
        let out = m.clone();
        self.last_projection = Some(Projection {
            meta: projection,
            mctx: m,
            decls,
            ldecls,
            next_expr: max_expr,
            next_level: max_level,
        });
        Ok(out)
    }

    /// The conversion's metavariable context given the declarations of the metavariables its objects mention,
    /// and of those their declarations mention in turn.
    fn declare<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<()> {
        struct DeclParts {
            un: Obj<lean::Name>,
            lctx: Obj<lean::LocalContext>,
            insts: Obj<Array<lean::LocalInstance>>,
            ty: Obj<lean::Expr>,
            kind: u8,
            num_scope_args: usize,
        }
        // Each declaration's parts first (they can mention more metavariables), then the declarations in the order
        // the metavariables were made (Lean's `MetavarDecl.index`), so that each one's context and type mention only
        // earlier ones.
        let mut decls = Vec::new();
        let mut assigns = Vec::new();
        let mut delays = Vec::new();
        let mut i = 0;
        while i < self.mvars.len() {
            let x = self.mvars[i];
            i += 1;
            let d = rt.elab().m.mdecl(x).clone();
            // Lean's own metavariables keep Lean's declarations, as the meta layer's synchronization leaves them.
            if !d.declared() {
                continue;
            }
            let un = syntax::lean_name_owned(&mut rt.host, d.user_name);
            let lctx = self.lctx(rt, d.lctx)?;
            let insts = self.insts(rt, d.lctx)?;
            let ty = self.term(rt, d.ty)?;
            let kind = match d.kind {
                crate::meta::MKind::Natural => 0,
                crate::meta::MKind::Synthetic => 1,
                crate::meta::MKind::SyntheticOpaque => 2,
            };
            decls.push((x, DeclParts { un, lctx, insts, ty, kind, num_scope_args: d.num_scope_args as usize }));
            // Its assignment, instantiated (`mctxAfter.eAssignment`, where the unused variables linter finds the uses
            // in a tactic's proof); the metavariables it mentions are declared too.
            if let Some(v) = rt.elab().m.assignment(x) {
                let v = rt.elab().m.instantiate_mvars(v);
                let v = self.term(rt, v)?;
                assigns.push((x, v));
            }
            // Its delayed assignment, through which Lean instantiates a recorded term that abstracts a metavariable
            // over locals (the value of a `let rec` whose body elaboration postponed): the pending metavariable is
            // declared too.
            if let Some(d) = rt.elab().m.delayed(x).cloned() {
                let mut fvars = Vec::with_capacity(d.fvars.len());
                for &i in &d.fvars {
                    let e = rt.elab().m.st().fvar(i);
                    fvars.push(self.term(rt, e)?);
                }
                if self.mvars_seen.insert(d.pending) {
                    self.mvars.push(d.pending);
                }
                delays.push((x, fvars, d.pending));
            }
        }
        // Each declaration after the metavariables its type and context mention, as declared (instantiated).
        let declared: rustc_hash::FxHashSet<u32> = decls.iter().map(|(x, _)| *x).collect();
        let mut fvar_mvars: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut ctx_mvars: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut deps: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        for &(x, _) in &decls {
            let (ty, lctx) = {
                let d = rt.elab().m.mdecl(x);
                (d.ty, d.lctx)
            };
            let mut ds = Vec::new();
            let ty_inst = rt.elab().m.instantiate_mvars(ty);
            ds.extend(rt.elab().m.collect_mvars(ty_inst).into_iter().filter(|y| *y != x && declared.contains(y)));
            let ctx_ds = if let Some(cached) = ctx_mvars.get(&lctx.0) {
                cached
            } else {
                let fvs = rt.elab().m.ctx_fvars(lctx);
                let mut acc = Vec::new();
                for y in fvs {
                    let fds = if let Some(cached_fv) = fvar_mvars.get(&y) {
                        cached_fv
                    } else {
                        let (fty, fval) = {
                            let fd = rt.elab().m.fdecl(y);
                            (fd.ty, fd.val)
                        };
                        let mut one = Vec::new();
                        let t_inst = rt.elab().m.instantiate_mvars(fty);
                        one.extend(rt.elab().m.collect_mvars(t_inst).into_iter().filter(|m| declared.contains(m)));
                        if let Some(v) = fval {
                            let v_inst = rt.elab().m.instantiate_mvars(v);
                            one.extend(rt.elab().m.collect_mvars(v_inst).into_iter().filter(|m| declared.contains(m)));
                        }
                        one.sort_unstable();
                        one.dedup();
                        fvar_mvars.entry(y).or_insert(one)
                    };
                    acc.extend_from_slice(fds);
                }
                acc.sort_unstable();
                acc.dedup();
                ctx_mvars.entry(lctx.0).or_insert(acc)
            };
            ds.extend(ctx_ds.iter().copied().filter(|&y| y != x));
            deps.insert(x, ds);
        }
        let mut order = Vec::with_capacity(decls.len());
        let mut done = rustc_hash::FxHashSet::default();
        let mut open = rustc_hash::FxHashSet::default();
        let mut ids: Vec<u32> = decls.iter().map(|(x, _)| *x).collect();
        ids.sort();
        for x in ids {
            let mut stack = vec![(x, false)];
            while let Some((y, ready)) = stack.pop() {
                if done.contains(&y) {
                    continue;
                }
                if ready {
                    done.insert(y);
                    order.push(y);
                    continue;
                }
                if !open.insert(y) {
                    continue;
                }
                stack.push((y, true));
                stack.extend(deps[&y].iter().filter(|z| !done.contains(z)).map(|&z| (z, false)));
            }
        }
        let mut parts_of: FxHashMap<u32, DeclParts> = decls.into_iter().collect();
        let mut m = empty_mctx_obj(rt)?;
        let num_exprs = order.len();
        for (idx, x) in order.into_iter().enumerate() {
            let p = parts_of.remove(&x).expect("a declaration's parts");
            let name = Self::var(&self.mvar_prefix, self.var_bases[1], x);
            let un_for_map = (!p.un.borrow().is_scalar()).then(|| p.un.clone());
            let d = state::expr_decl(p.un, p.lctx, p.insts, p.ty, p.kind, p.num_scope_args, 0, idx);
            m = state::add_decl_of(m, name.borrow(), d);
            if let Some(un) = un_for_map {
                m = state::add_user_name(m, un, name.borrow());
            }
        }
        self.lmvars.sort_unstable();
        let num_levels = self.lmvars.len();
        for (idx, &l) in self.lmvars.iter().enumerate() {
            let name = Self::var(&self.lmvar_prefix, self.var_bases[2], l);
            m = state::add_level_decl(m, name.borrow(), 0, idx);
        }
        m = state::with_counters(m, num_exprs, num_levels);
        for (x, v) in assigns {
            let name = Self::var(&self.mvar_prefix, self.var_bases[1], x);
            m = state::assign_expr(m, name.borrow(), v);
        }
        for (x, fvars, pending) in delays {
            let name = Self::var(&self.mvar_prefix, self.var_bases[1], x);
            let pending = Self::var(&self.mvar_prefix, self.var_bases[1], pending);
            m = state::assign_delayed(m, name.borrow(), Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(fvars.into_iter()), pending));
        }
        // The context every object of the conversion shares, which no one has read yet, takes the declarations; later
        // conversions keep it as it is (`frozen_mctx_in`).
        let shell = self.mctx_shell.take().expect("conversion shell");
        let target = self.trees_mctx();
        fill_context(shell, m.borrow());
        rt.host.frozen_mctxs.insert(target.borrow(), ContextStorage::Frozen);
        Ok(())
    }

    /// A universe level of Lean code's trees, materialized. When `RECORDED` is true, engine and bound
    /// universe metavariables are kept uninstantiated (recorded for `trees_mctx`) rather than instantiated.
    fn lean_level_mode<const RECORDED: bool, C: Core>(&mut self, rt: &mut Rt<H<C>>, o: Ref<'_, lean::Level>) -> R<Obj<lean::Level>> {
        if o.is_scalar() {
            return Ok(o.to_owned());
        }
        let cache = if RECORDED { &self.lean_recorded_levels } else { &self.lean_levels };
        if let Some((_, r)) = cache.get(&o.addr()) {
            return Ok(r.clone());
        }
        use lean::LevelView as V;
        use super::terms::constructors::{mk_level_max, mk_level_succ};
        let r = if o.is_external() {
            let (k, l) = handles::handle_id(o.erase())?;
            if k != handles::K_LEVEL {
                return Err(Trap(format!("an external object of kind {k} as a level")));
            }
            let l = if RECORDED {
                Level(l)
            } else {
                rt.elab().m.instantiate_level(Level(l))
            };
            self.command_level(rt, l)?
        } else {
            match o.view(rt)? {
                V::Succ(x) => {
                    let u = x.field0(rt)?;
                    let nu = self.lean_level_mode::<RECORDED, C>(rt, u)?;
                    if nu.borrow().same(u) { o.to_owned() } else { mk_level_succ(rt, nu)? }
                }
                V::Max(x) => {
                    let (u, v) = (x.field0(rt)?, x.field1(rt)?);
                    let (nu, nv) = (self.lean_level_mode::<RECORDED, C>(rt, u)?, self.lean_level_mode::<RECORDED, C>(rt, v)?);
                    if nu.borrow().same(u) && nv.borrow().same(v) { o.to_owned() } else { mk_level_max(rt, false, nu, nv)? }
                }
                V::Imax(x) => {
                    let (u, v) = (x.field0(rt)?, x.field1(rt)?);
                    let (nu, nv) = (self.lean_level_mode::<RECORDED, C>(rt, u)?, self.lean_level_mode::<RECORDED, C>(rt, v)?);
                    if nu.borrow().same(u) && nv.borrow().same(v) { o.to_owned() } else { mk_level_max(rt, true, nu, nv)? }
                }
                V::Mvar(x) => match { let id = x.field0(rt)?; rt.host.hs.lmvar_bindings().get(&NameRef(id)).copied() } {
                    Some(m) => {
                        let l = rt.elab().m.st().lv.mvar(m);
                        let l = if RECORDED {
                            l
                        } else {
                            rt.elab().m.instantiate_level(l)
                        };
                        self.command_level(rt, l)?
                    }
                    None => o.to_owned(),
                },
                V::Zero | V::Param(_) => o.to_owned(),
            }
        };
        let cache = if RECORDED { &mut self.lean_recorded_levels } else { &mut self.lean_levels };
        cache.insert(o.addr(), (o.to_owned(), r.clone()));
        Ok(r)
    }

    fn command_level<C: Core>(&mut self, rt: &mut Rt<H<C>>, l: Level) -> R<Obj<lean::Level>> {
        for &reference in self.tactic_history.level_references(&rt.elab().m, l) {
            if let Reference::Level(i) = reference
                && self.lmvars_seen.insert(i) {
                self.lmvars.push(i);
            }
        }
        self.level(rt, l)
    }

    /// A term of Lean code's trees, materialized: an engine term instantiated as the native trees' are, Lean's own
    /// terms rebuilt around the engine terms and variables they contain.
    fn lean_expr<C: Core>(&mut self, rt: &mut Rt<H<C>>, o: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
        self.lean_expr_mode::<false, C>(rt, o)
    }

    /// A recorded term of Lean code's trees, materialized without instantiating engine or bound metavariables
    /// (matching [`Conv::recorded_term`] for `CompletionInfo.id` / `CompletionInfo.dot` expected types).
    fn lean_expr_recorded<C: Core>(&mut self, rt: &mut Rt<H<C>>, o: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
        self.lean_expr_mode::<true, C>(rt, o)
    }

    fn lean_expr_mode<const RECORDED: bool, C: Core>(&mut self, rt: &mut Rt<H<C>>, o: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
        if o.is_scalar() {
            return Ok(o.to_owned());
        }
        if !o.is_external()
            && o.is_persistent()
            && rt.host.hs.immutable_image_contains(&rt.host.im, o.addr())
            && (o.erase().scalar_field::<u64>(o.erase().num_objs(), 0) & (0b111u64 << 40)) == 0
        {
            return Ok(o.to_owned());
        }
        let cache = if RECORDED { &self.lean_recorded_exprs } else { &self.lean_exprs };
        if let Some((_, r)) = cache.get(&o.addr()) {
            return Ok(r.clone());
        }
        use lean::ExprView as V;
        use super::terms::constructors::{mk_app, mk_binding, mk_const, mk_fvar, mk_let, mk_sort};
        use super::terms::{mk_mdata, mk_proj};
        let r = if o.is_external() {
            // Imported constants have no local variables to rename. Their
            // lazy roots locate the artifact independently in each runtime.
            if o.erase().external::<super::lazy_value::LazyValue>().is_some() {
                return Ok(o.to_owned());
            }
            let (kind, id) = handles::handle_id(o.erase())?;
            if kind != handles::K_EXPR {
                return Err(Trap(format!("an external object of kind {kind} as a term")));
            }
            let e = Expr(id);
            if RECORDED { self.recorded_term(rt, e)? } else { self.term(rt, e)? }
        } else {
            match o.view(rt)? {
                V::Fvar(x) => {
                    let id = x.fvar_id(rt)?;
                    let new_id = self.lean_var_id(rt, id, false);
                    if new_id.borrow().same(id) { o.to_owned() } else { mk_fvar(new_id) }
                }
                V::Mvar(x) => match { let id = x.mvar_id(rt)?; rt.host.hs.mvar_bindings().get(&NameRef(id)).copied() } {
                    Some(m) => {
                        let e = rt.elab().m.st().mvar(m);
                        if RECORDED { self.recorded_term(rt, e)? } else { self.term(rt, e)? }
                    }
                    None => o.to_owned(),
                },
                V::Sort(x) => {
                    let u = x.u(rt)?;
                    let l = self.lean_level_mode::<RECORDED, C>(rt, u)?;
                    if l.borrow().same(u) { o.to_owned() } else { mk_sort(rt, l)? }
                }
                V::Const(x) => {
                    let (c, us) = (x.decl_name(rt)?, x.us(rt)?);
                    if us.is_scalar() {
                        o.to_owned()
                    } else {
                        let mut changed = false;
                        let mut out = smallvec::SmallVec::<[Obj<lean::Level>; 4]>::new();
                        for u in us.iter() {
                            let nu = self.lean_level_mode::<RECORDED, C>(rt, u)?;
                            if !nu.borrow().same(u) { changed = true; }
                            out.push(nu);
                        }
                        if !changed { o.to_owned() } else { mk_const(rt, c.to_owned(), Obj::list_of(out.into_iter()))? }
                    }
                }
                V::App(x) => {
                    let (f, a) = (x.fn_(rt)?, x.arg(rt)?);
                    let (nf, na) = (self.lean_expr_mode::<RECORDED, C>(rt, f)?, self.lean_expr_mode::<RECORDED, C>(rt, a)?);
                    if nf.borrow().same(f) && na.borrow().same(a) { o.to_owned() } else { mk_app(rt, nf, na)? }
                }
                V::Lam(x) => {
                    let (y, t, b, bi) = (x.binder_name(rt)?, x.binder_type(rt)?, x.body(rt)?, x.binder_info(rt)?);
                    let (nt, nb) = (self.lean_expr_mode::<RECORDED, C>(rt, t)?, self.lean_expr_mode::<RECORDED, C>(rt, b)?);
                    if nt.borrow().same(t) && nb.borrow().same(b) { o.to_owned() } else { mk_binding(rt, 6, y.to_owned(), nt, nb, bi)? }
                }
                V::ForallE(x) => {
                    let (y, t, b, bi) = (x.binder_name(rt)?, x.binder_type(rt)?, x.body(rt)?, x.binder_info(rt)?);
                    let (nt, nb) = (self.lean_expr_mode::<RECORDED, C>(rt, t)?, self.lean_expr_mode::<RECORDED, C>(rt, b)?);
                    if nt.borrow().same(t) && nb.borrow().same(b) { o.to_owned() } else { mk_binding(rt, 7, y.to_owned(), nt, nb, bi)? }
                }
                V::LetE(x) => {
                    let (y, t, v, b, nondep) = (x.decl_name(rt)?, x.type_(rt)?, x.value(rt)?, x.body(rt)?, x.nondep(rt)?);
                    let (nt, nv, nb) = (
                        self.lean_expr_mode::<RECORDED, C>(rt, t)?,
                        self.lean_expr_mode::<RECORDED, C>(rt, v)?,
                        self.lean_expr_mode::<RECORDED, C>(rt, b)?,
                    );
                    if nt.borrow().same(t) && nv.borrow().same(v) && nb.borrow().same(b) {
                        o.to_owned()
                    } else {
                        mk_let(rt, y.to_owned(), nt, nv, nb, nondep)?
                    }
                }
                V::Mdata(x) => {
                    let (kv, y) = (x.data(rt)?, x.expr(rt)?);
                    let ny = self.lean_expr_mode::<RECORDED, C>(rt, y)?;
                    if ny.borrow().same(y) { o.to_owned() } else { mk_mdata(rt, kv.to_owned(), ny)? }
                }
                V::Proj(x) => {
                    let (s, i, y) = (x.type_name(rt)?, x.idx(rt)?, x.struct_(rt)?);
                    let ny = self.lean_expr_mode::<RECORDED, C>(rt, y)?;
                    if ny.borrow().same(y) { o.to_owned() } else { mk_proj(rt, s.to_owned(), i.to_owned(), ny)? }
                }
                V::Bvar(_) | V::Lit(_) => o.to_owned(),
            }
        };
        let cache = if RECORDED { &mut self.lean_recorded_exprs } else { &mut self.lean_exprs };
        cache.insert(o.addr(), (o.to_owned(), r.clone()));
        Ok(r)
    }
}

/// Represent a rejected declaration's preliminary terms as Lean objects that outlive their metavariable context.
pub(super) fn preliminary_terms<C: Core>(rt: &mut Rt<H<C>>, ty: Expr, value: Option<Expr>) -> R<(env::State, Option<env::State>)> {
    let mut conv = Conv::new(std::array::from_fn(|_| Obj::<lean::Name>::anonymous_impl()), [0; 3], Obj::scalar(0), None, None, false, true);
    let ty = env::State::from(conv.expr(rt, ty)?.erase());
    let value = value.map(|e| conv.expr(rt, e).map(|e| env::State::from(e.erase()))).transpose()?;
    Ok((ty, value))
}

/// Lean code's term `o` as a frozen info tree holds it, through a conversion that is not live ([`Conv::lean_expr`]).
#[cfg(test)]
pub(super) fn frozen_term<C: Core>(rt: &mut Rt<H<C>>, o: Obj<lean::Expr>) -> R<Obj<lean::Expr>> {
    let mut conv = Conv::new(std::array::from_fn(|_| Obj::<lean::Name>::anonymous_impl()), [0; 3], Obj::scalar(0), None, None, false, true);
    conv.lean_expr(rt, o.borrow())
}

/// The native holes of Lean's info tree `t`, whose metavariable names are those under the name at address `prefix`
/// (`Conv::var`).
fn lean_holes(t: Ref<'_, lean_rt::views::InfoTree>, prefix: usize, base: u64, out: &mut Vec<u32>) {
    use lean_rt::views::{InfoTreeView, NameView, PersistentArrayNode, PersistentArrayNodeView};
    fn children(n: Ref<'_, PersistentArrayNode<lean_rt::views::InfoTree>>, prefix: usize, base: u64, out: &mut Vec<u32>) {
        match n.view() {
            PersistentArrayNodeView::Node(n) => for c in n.cs().iter() { children(c, prefix, base, out) },
            PersistentArrayNodeView::Leaf(l) => for t in l.vs().iter() { lean_holes(t, prefix, base, out) },
        }
    }
    match t.view() {
        InfoTreeView::Context(c) => lean_holes(c.t(), prefix, base, out),
        InfoTreeView::Node(n) => {
            let cs = n.children();
            children(cs.root(), prefix, base, out);
            for t in cs.tail().iter() {
                lean_holes(t, prefix, base, out);
            }
        }
        InfoTreeView::Hole(h) => {
            if let NameView::Num(n) = h.mvar_id().view()
                && n.pre().addr() == prefix
                && let Some(index) = n.i().to_machine::<u64>().and_then(|n| n.checked_sub(base)).and_then(|i| u32::try_from(i).ok())
            {
                out.push(index);
            }
        }
    }
}

/// The changed entries of two projections sorted by declaration index.
fn projection_delta<'a, T: PartialEq>(
    mut old: &'a [T], mut new: &'a [T], id: impl Fn(&T) -> u32,
) -> impl Iterator<Item = (Option<&'a T>, Option<&'a T>)> {
    use std::cmp::Ordering;
    std::iter::from_fn(move || loop {
        match (old.split_first(), new.split_first()) {
            (Some((a, xs)), Some((b, ys))) => match id(a).cmp(&id(b)) {
                Ordering::Less => { old = xs; return Some((Some(a), None)); }
                Ordering::Greater => { new = ys; return Some((None, Some(b))); }
                Ordering::Equal => {
                    (old, new) = (xs, ys);
                    if a != b { return Some((Some(a), Some(b))); }
                }
            },
            (Some((a, xs)), None) => { old = xs; return Some((Some(a), None)); }
            (None, Some((b, ys))) => { new = ys; return Some((None, Some(b))); }
            (None, None) => return None,
        }
    })
}

/// Install completed fields in a context whose readers have yet to receive it.
fn fill_context(mut target: Shell, source: Ref<'_, MetavarContext>) {
    for (k, field) in source.erase().children().enumerate() {
        target.set(k, field.to_owned());
    }
    drop(target.finish());
}

/// The Lean tree of `t`.
fn tree<C: Core>(rt: &mut Rt<H<C>>, t: &Tree) -> R<Obj<lean::InfoTree>> {
    match t {
        Tree::Context(_, body) if matches!(**body, Tree::Node(Info::AsyncBody { .. }, _))
            && with_conv(rt, |cv, _| Ok(cv.lazy_bodies.is_some()))? =>
        {
            // `elabAsync`'s hole for the proof's trees, which `lazyAssignment` fills once the proof is elaborated.
            let full = tree_now(rt, t)?;
            with_conv(rt, |cv, _| {
                let bodies = cv.lazy_bodies.as_mut().expect("collecting asynchronous proof trees");
                let id = lean_rt::name::mk_num(cv.lazy_prefix.clone(), bodies.len() as u64);
                bodies.push((id.clone(), full));
                Ok(Obj::<lean::InfoTree>::hole(id))
            })
        }
        _ => tree_now(rt, t),
    }
}

fn tree_now<C: Core>(rt: &mut Rt<H<C>>, t: &Tree) -> R<Obj<lean::InfoTree>> {
    match t {
        Tree::Context(c, t) => {
            let outer = if matches!(c, Context::Command | Context::SavedCommand(_)) {
                with_conv(rt, |cv, _| Ok(cv.tactic_roots.take()))?
            } else { None };
            let c = with_conv(rt, |cv, rt| cv.context(rt, c))?;
            let t = tree(rt, t)?;
            if outer.is_some() {
                with_conv(rt, |cv, _| { cv.tactic_roots = outer; Ok(()) })?;
            }
            Ok(Obj::<lean::InfoTree>::context(c, t))
        }
        Tree::Node(i, cs) => {
            let tactic = matches!(i, Info::Tactic { .. });
            let mut info = if tactic { None } else {
                Some(with_conv(rt, |cv, rt| cv.info(rt, i, TacticRoots::default()))?)
            };
            let outer = if tactic {
                with_conv(rt, |cv, _| Ok(cv.tactic_roots.replace(TacticRoots::default())))?
            } else { None };
            let mut v = Vec::with_capacity(cs.len());
            for c in cs {
                v.push(tree(rt, c)?);
            }
            if tactic {
                info = Some(with_conv(rt, |cv, rt| {
                    let roots = std::mem::replace(&mut cv.tactic_roots, outer).expect("a tactic's child roots");
                    cv.info(rt, i, roots)
                })?);
            }
            Ok(Obj::<lean::InfoTree>::node(info.expect("converted info node"), state::pa_from_vec(v)))
        }
        Tree::Hole(m) => {
            let m = with_conv(rt, |cv, rt| {
                cv.holes.push(*m);
                Ok(cv.mvar(rt, *m))
            })?;
            Ok(Obj::<lean::InfoTree>::hole(m))
        }
        Tree::Lean(t) => {
            let t = t.0.clone();
            if rt.host.info_conv.as_ref().is_some_and(|c| c.live)
                || rt.host.frozen_mctxs.is_frozen_tree(t.borrow())
            {
                return Ok(t);
            }
            let frozen = freeze_info_tree_in(rt, None, t.borrow())?;
            with_conv(rt, |cv, _| {
                lean_holes(frozen.borrow(), cv.mvar_prefix.borrow().addr(), cv.var_bases[1], &mut cv.holes);
                Ok(())
            })?;
            Ok(frozen)
        }
        Tree::Frozen(t) => Ok(t.0.clone()),
    }
}

/// The command context's scoped values, kept until its native info tree is converted.
pub(super) fn snapshot_command_context<C: Core>(rt: &mut Rt<H<C>>) -> R<LeanContext> {
    let module = rt.elab().module;
    let environment = env::environment(rt, module)?;
    let options = super::options::caller(rt)?;
    let namespace = rt.elab().command.scope.ns;
    let namespace = syntax::lean_name_owned(&mut rt.host, namespace);
    let opens = super::open_decls(&mut rt.host);
    Ok(LeanContext { env: environment.into_obj(), options, namespace, opens })
}

/// A command split at a theorem signature reserves a conversion epoch
/// before its attributes can trigger further elaboration. The variable
/// names in the header and proof must agree even after nested conversions.
pub(super) fn reserve_epoch<C: Core>(rt: &mut Rt<H<C>>) -> usize {
    rt.host.info_epoch += 1;
    rt.host.info_epoch
}

/// The trees `ts` of the current declaration as Lean's, their holes, also those of the trees Lean code recorded,
/// filled in by the trees `holes` assigns. Lean's trees are the objects its elaborator made; making them anew is the
/// boundary's work, which counts no heartbeats, the engine's terms it makes neither.
pub(super) fn convert<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment) -> R<Vec<LeanTree>> {
    let epoch = reserve_epoch(rt);
    convert_keeping(rt, ts, holes, None, epoch)
}

/// [`convert`], asynchronous theorems' proof trees kept apart as `elabAsync` keeps them: holes in the trees, each
/// hole's name and tree in `lazy` (`InfoState.lazyAssignment`).
pub(super) fn convert_lazy<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment, lazy: &mut Vec<(Obj<lean::Name>, Obj<lean::InfoTree>)>) -> R<Vec<LeanTree>> {
    let epoch = rt.elab().info.proof_epoch.take().unwrap_or_else(|| reserve_epoch(rt));
    convert_keeping(rt, ts, holes, Some(lazy), epoch)
}

pub(super) fn convert_keeping<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment, lazy: Option<&mut Vec<(Obj<lean::Name>, Obj<lean::InfoTree>)>>, epoch: usize) -> R<Vec<LeanTree>> {
    // Already frozen trees have their own context. They need no conversion
    // environment, metavariable projection or declaration walk.
    if ts.iter().all(|t| matches!(t, Tree::Frozen(_))) {
        return Ok(ts.iter().map(|t| match t {
            Tree::Frozen(t) => t.clone(),
            _ => unreachable!(),
        }).collect());
    }
    let mark = rt.elab().m.import_work_begin();
    let empty = empty_mctx_obj(rt)?;
    let shell = Shell::of(empty.borrow().erase());
    let mctx = shell.object().downcast::<MetavarContext>().expect("MetavarContext shell");
    drop(empty);
    let r = convert_with(rt, ts, holes, mctx, Some(shell), false, lazy, epoch);
    // Drop any live instantiation cache populated while freezing Lean info trees so its
    // cached terms and `MetavarContext` maps do not outlive the conversion.
    rt.host.live_inst_cache = None;
    rt.host.direct_inst_cache.clear();
    rt.elab().m.import_work_end(mark);
    r
}

fn convert_with<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment, mctx: Obj<MetavarContext>, mctx_shell: Option<Shell>, live: bool, lazy: Option<&mut Vec<(Obj<lean::Name>, Obj<lean::InfoTree>)>>, epoch: usize) -> R<Vec<LeanTree>> {
    let module = rt.elab().module;
    let env = env::environment(rt, module)?.into_obj();
    // The variables' names are Lean's `_uniq.n`, each kind of each conversion numbered in a range of 2^32 of its own,
    // above the ranges of Lean code's runs (`frame::RUN_NAMES`); Lean code's name generator in the trees' contexts
    // takes a prefix of its own.
    let uniq = Obj::<lean::Name>::of_str("_uniq");
    let base = |kind: u64| (1u64 << 62) | (kind << 60) | ((epoch as u64 & ((1 << 28) - 1)) << 32);
    let ngen = lean_rt::name::mk_num(Obj::<lean::Name>::of_str("_leap_info_uniq"), epoch as u64);
    let mut conv = Box::new(Conv::new([uniq.clone(), uniq.clone(), uniq, ngen], [base(0), base(1), base(2)], env, Some(mctx), mctx_shell, live, false));
    if lazy.is_some() {
        conv.lazy_bodies = Some(Vec::new());
        conv.lazy_prefix = lean_rt::name::mk_num(Obj::<lean::Name>::of_str("_leap_async_body"), epoch as u64);
    }
    // A live conversion continues the declaration's last tactic context and projection history: it names the
    // variables by their handles, so each context shares the unchanged entries of the one before, as Lean's tactic
    // infos share its one context, and the terms' and local contexts' references stay those of the declaration's
    // terms and contexts (the history reindexes the assignment trail when it changed).
    if live {
        conv.last_projection = rt.host.info_projection.take();
        conv.tactic_history = std::mem::take(&mut rt.host.info_history);
    }
    let outer = rt.host.info_conv.replace(conv);
    let r = convert_all(rt, ts, holes).and_then(|ts| {
        with_conv(rt, |c, rt| {
            c.finish_tactics(rt)?;
            if live {
                rt.host.info_projection = c.last_projection.take();
                rt.host.info_history = std::mem::take(&mut c.tactic_history);
            }
            let bodies = c.lazy_bodies.take().unwrap_or_default();
            if !live {
                c.declare(rt)?;
                for t in ts.iter().map(|t| &t.0).chain(bodies.iter().map(|(_, t)| t)) {
                    rt.host.frozen_mctxs.insert_frozen_tree(t.borrow());
                }
            }
            Ok((ts, bodies))
        })
    });
    rt.host.info_conv = outer;
    let (ts, bodies) = r?;
    if let Some(lazy) = lazy {
        lazy.extend(bodies);
    }
    Ok(ts)
}

type Trees = Obj<Array<lean::InfoTree>>;
type Bodies = Obj<Array<Prod<lean::Name, lean::InfoTree>>>;

/// A command's info, frozen before its scratch storage can be reused. Only
/// commands with lazy assignments need a shared cache for the completed trees.
#[derive(Clone)]
pub(crate) struct CommandInfo {
    pub(super) stx: Obj<lean::Syntax>,
    trees: Trees,
    bodies: Option<Rc<ProofBodies>>,
}

/// `Lean.Elab.InfoTree.substitute` over a Lean `PersistentHashMap MVarId InfoTree`,
/// sharing unchanged subtrees by pointer identity.
fn substitute_info_tree_phm<'a>(
    mut t: Ref<'a, lean::InfoTree>,
    assignment: Ref<'a, lean::PersistentHashMap<lean::MVarId, lean::InfoTree>>,
    depth: u32,
) -> Obj<lean::InfoTree> {
    use lean::InfoTreeView as V;
    loop {
        match t.view() {
            V::Context(c) => {
                if depth >= 512 {
                    return substitute_info_tree_phm_iter(t, assignment);
                }
                let sub = substitute_info_tree_phm(c.t(), assignment, depth + 1);
                return if sub.borrow().same(c.t()) {
                    t.to_owned()
                } else {
                    Obj::<lean::InfoTree>::context(c.i().to_owned(), sub)
                };
            }
            V::Node(n) => {
                if depth >= 512 {
                    return substitute_info_tree_phm_iter(t, assignment);
                }
                let Ok(cs) = state::pa_map_ref(n.children(), &mut |ch| -> Result<_, std::convert::Infallible> {
                    Ok(substitute_info_tree_phm(ch, assignment, depth + 1))
                });
                return if cs.borrow().same(n.children()) {
                    t.to_owned()
                } else {
                    Obj::<lean::InfoTree>::node(n.i().to_owned(), cs)
                };
            }
            V::Hole(h) => {
                let id = h.mvar_id();
                let hash = lean_rt::name::mix_hash(0, lean_rt::name::hash(id));
                let Ok(found) = phm::phm_find(assignment, hash, |k| -> Result<_, std::convert::Infallible> {
                    Ok(lean_rt::name::eq(k, id))
                });
                match found {
                    Some((_, rep)) => t = rep,
                    None => return t.to_owned(),
                }
            }
        }
    }
}

/// Iterative fallback for [`substitute_info_tree_phm`] on deeply nested trees (`depth >= 512`).
#[cold]
#[inline(never)]
fn substitute_info_tree_phm_iter<'a>(
    root: Ref<'a, lean::InfoTree>,
    assignment: Ref<'a, lean::PersistentHashMap<lean::MVarId, lean::InfoTree>>,
) -> Obj<lean::InfoTree> {
    use lean::InfoTreeView as V;
    enum Frame<'a> {
        Context { orig: Ref<'a, lean::InfoTree>, info: Ref<'a, lean::PartialContextInfo>, child: Ref<'a, lean::InfoTree> },
        Node { orig: Ref<'a, lean::InfoTree>, info: Ref<'a, lean::Info>, children: Ref<'a, lean::PersistentArray<lean::InfoTree>>, count: usize },
    }
    enum Work<'a> {
        Visit(Ref<'a, lean::InfoTree>),
        Finish(Frame<'a>),
    }
    let mut work: Vec<Work<'_>> = vec![Work::Visit(root)];
    let mut results: Vec<Obj<lean::InfoTree>> = Vec::new();
    let mut scratch: Vec<Ref<'_, lean::InfoTree>> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Work::Visit(mut t) => loop {
                match t.view() {
                    V::Context(c) => {
                        let child = c.t();
                        work.push(Work::Finish(Frame::Context { orig: t, info: c.i(), child }));
                        work.push(Work::Visit(child));
                        break;
                    }
                    V::Node(n) => {
                        let pa = n.children();
                        scratch.clear();
                        state::pa_elems(pa, &mut scratch);
                        let count = scratch.len();
                        if count == 0 {
                            results.push(t.to_owned());
                            break;
                        }
                        work.push(Work::Finish(Frame::Node { orig: t, info: n.i(), children: pa, count }));
                        for &ch in scratch.iter().rev() {
                            work.push(Work::Visit(ch));
                        }
                        break;
                    }
                    V::Hole(h) => {
                        let id = h.mvar_id();
                        let hash = lean_rt::name::mix_hash(0, lean_rt::name::hash(id));
                        let Ok(found) = phm::phm_find(assignment, hash, |k| -> Result<_, std::convert::Infallible> {
                            Ok(lean_rt::name::eq(k, id))
                        });
                        match found {
                            Some((_, rep)) => t = rep,
                            None => {
                                results.push(t.to_owned());
                                break;
                            }
                        }
                    }
                }
            },
            Work::Finish(Frame::Context { orig, info, child }) => {
                let sub = results.pop().expect("context child result");
                let out = if sub.borrow().same(child) {
                    orig.to_owned()
                } else {
                    Obj::<lean::InfoTree>::context(info.to_owned(), sub)
                };
                results.push(out);
            }
            Work::Finish(Frame::Node { orig, info, children, count }) => {
                let start = results.len() - count;
                let mut iter = results.drain(start..);
                let Ok(cs) = state::pa_map_ref(children, &mut |_| -> Result<_, std::convert::Infallible> {
                    Ok(iter.next().expect("node child result"))
                });
                drop(iter);
                let out = if cs.borrow().same(children) {
                    orig.to_owned()
                } else {
                    Obj::<lean::InfoTree>::node(info.to_owned(), cs)
                };
                results.push(out);
            }
        }
    }
    results.pop().expect("root result")
}

struct ProofBodies {
    lazy: Bodies,
    complete: std::cell::OnceCell<Trees>,
}

/// Root slots are in the same graph as the frozen environment. In
/// particular, the environments occurring in tactic contexts retain the same
/// identity as the corresponding command and declaration environments.
pub(super) struct InfoRoots {
    stx: usize,
    trees: usize,
    lazy: Option<usize>,
}

impl InfoRoots {
    pub(super) fn read(self, values: &[Obj]) -> std::result::Result<CommandInfo, String> {
        let bodies = if let Some(i) = self.lazy {
            Some(Rc::new(ProofBodies { lazy: values[i].clone().downcast()?, complete: Default::default() }))
        } else { None };
        Ok(CommandInfo {
            stx: values[self.stx].clone().downcast()?,
            trees: values[self.trees].clone().downcast()?,
            bodies,
        })
    }
}

impl CommandInfo {
    pub(super) fn roots(&self, roots: &mut env::reader::Roots) -> InfoRoots {
        InfoRoots {
            stx: roots.add(self.stx.borrow().erase()),
            trees: roots.add(self.trees.borrow().erase()),
            lazy: self.bodies.as_ref().map(|b| roots.add(b.lazy.borrow().erase())),
        }
    }

    pub(super) fn new(
        stx: Obj<lean::Syntax>, trees: Vec<LeanTree>, bodies: Vec<(Obj<lean::Name>, Obj<lean::InfoTree>)>,
    ) -> Self {
        let trees = Obj::array_of(trees.into_iter().map(|t| t.0));
        let bodies = (!bodies.is_empty()).then(|| Rc::new(ProofBodies {
            lazy: Obj::array_of(bodies.into_iter().map(|(id, t)| Obj::pair(id, t))),
            complete: Default::default(),
        }));
        Self { stx, trees, bodies }
    }

    /// The command creates the asynchronous body node and any binder
    /// information already available at the header. Attach the task's
    /// children before the first consumer can substitute that assignment.
    pub(super) fn finish_proof(&mut self, trees: Vec<Obj<lean::InfoTree>>) -> std::result::Result<(), String> {
        if trees.is_empty() { return Ok(()); }
        let bodies = self.bodies.as_ref().ok_or("missing proof assignment")?;
        if bodies.complete.get().is_some() || bodies.lazy.borrow().len() != 1 {
            return Err("proof assignment is ambiguous or already read".into());
        }
        let entry = bodies.lazy.borrow().get(0).expect("one proof");
        let lean::InfoTreeView::Context(ctx) = entry.snd().view() else { return Err("missing proof context".into()); };
        let lean::InfoTreeView::Node(node) = ctx.t().view() else { return Err("missing proof body".into()); };
        let children = trees.into_iter().fold(node.children().to_owned(), state::pa_push);
        let body = Obj::<lean::InfoTree>::node(node.i().to_owned(), children);
        let full = Obj::<lean::InfoTree>::context(ctx.i().to_owned(), body);
        self.bodies = Some(Rc::new(ProofBodies {
            lazy: Obj::array_of(std::iter::once(Obj::pair(entry.fst().to_owned(), full))),
            complete: Default::default(),
        }));
        Ok(())
    }

    pub(super) fn complete(&self) -> Trees {
        let Some(bodies) = &self.bodies else { return self.trees.clone() };
        bodies.complete.get_or_init(|| substitute_lazy(self.trees.borrow(), bodies.lazy.borrow())).clone()
    }

    /// `runLintersAsync` and the editor read `InfoState.substituteLazy`.
    /// Linters running in the command itself observe the pre-substitution
    /// state, even when the editor has already read the complete version.
    pub(super) fn linter_input(&self, in_place: bool) -> (Trees, Bodies) {
        if in_place && let Some(bodies) = &self.bodies {
            return (self.trees.clone(), bodies.lazy.clone());
        }
        (self.complete(), Obj::empty())
    }
}

/// The trees `ts` with the holes `lazy` names filled by its trees (`InfoState.substituteLazy`).
fn substitute_lazy(
    ts: Ref<'_, Array<lean::InfoTree>>,
    lazy: Ref<'_, Array<Prod<lean::Name, lean::InfoTree>>>,
) -> Obj<Array<lean::InfoTree>> {
    if lazy.is_empty() {
        return ts.to_owned();
    }
    let map: NameMap<_> = lazy.iter().map(|entry| {
        (NameKey::from_owned(entry.fst().to_owned()), entry.snd().to_owned())
    }).collect();
    Obj::array_of(ts.iter().map(|t| substitute_info_tree(t, &map)))
}

/// Substitute the postponed terms resolved by the native elaborator.
fn substitute_info_tree(t: Ref<'_, lean::InfoTree>, map: &NameMap<Obj<lean::InfoTree>>) -> Obj<lean::InfoTree> {
    substitute_using(t, &|id| map.get(&NameRef(id)).map(Obj::borrow))
}

/// `Lean.Elab.InfoTree.substitute`. Only paths to assigned holes change.
/// In particular, a proof tree with no pending work stays shared between
/// the elaborator, every linter and the document.
fn substitute_using<'a>(
    t: Ref<'_, lean::InfoTree>,
    lookup: &impl Fn(Ref<'_, lean::MVarId>) -> Option<Ref<'a, lean::InfoTree>>,
) -> Obj<lean::InfoTree> {
    use lean::InfoTreeView as V;
    match t.view() {
        V::Context(c) => {
            let sub = substitute_using(c.t(), lookup);
            if sub.borrow().same(c.t()) { t.to_owned() } else { Obj::<lean::InfoTree>::context(c.i().to_owned(), sub) }
        }
        V::Node(n) => {
            let Ok(cs) = state::pa_map_ref(n.children(), &mut |ch| -> Result<_, std::convert::Infallible> {
                Ok(substitute_using(ch, lookup))
            });
            if cs.borrow().same(n.children()) { t.to_owned() } else { Obj::<lean::InfoTree>::node(n.i().to_owned(), cs) }
        }
        V::Hole(h) => match lookup(h.mvar_id()) {
            Some(rep) => substitute_using(rep, lookup),
            None => t.to_owned(),
        },
    }
}

lean_rt::prim! {
    /// `InfoState.substituteLazy` applies the assignments to every root, even
    /// when the command produced no holes. An empty map needs no tree walk.
    fn substitute[C: Core](_rt: H<C>) for lean_rt::overrides::InfoTreeSubstitute => (tree, assignment) -> Obj<lean::InfoTree> {
        if super::phm::phm_empty(assignment) {
            return Ok(tree);
        }
        Ok(substitute_info_tree_phm(tree.borrow(), assignment, 0))
    }
}

fn substitute_converted(
    out: &mut [Obj<lean::InfoTree>],
    lazy_bodies: Option<&mut [(Obj<lean::Name>, Obj<lean::InfoTree>)]>,
    map: &NameMap<Obj<lean::InfoTree>>,
) {
    if map.is_empty() {
        return;
    }
    for t in out {
        *t = substitute_info_tree(t.borrow(), map);
    }
    if let Some(bodies) = lazy_bodies {
        for (_, t) in bodies {
            *t = substitute_info_tree(t.borrow(), map);
        }
    }
}

fn convert_all<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment) -> R<Vec<LeanTree>> {
    let mut out = Vec::with_capacity(ts.len());
    for t in ts {
        out.push(tree(rt, t)?);
    }
    // The holes the trees reach, also through the trees filling them: `InfoTree.substitute` looks up no others.
    let mut map: NameMap<Obj<lean::InfoTree>> = NameMap::default();
    let mut filled = rustc_hash::FxHashSet::default();
    while let Some(m) = with_conv(rt, |c, _| Ok(c.holes.pop()))? {
        let Some(t) = holes.get(&m) else { continue };
        if !filled.insert(m) { continue; }
        let id = with_conv(rt, |c, _| Ok(Conv::var(&c.mvar_prefix, c.var_bases[1], m)))?;
        let val = tree(rt, t)?;
        map.insert(NameKey::from_owned(id), val);
    }
    if !map.is_empty() {
        with_conv(rt, |c, _| {
            substitute_converted(&mut out, c.lazy_bodies.as_deref_mut(), &map);
            Ok(())
        })?;
    }
    Ok(out.into_iter().map(LeanTree).collect())
}

/// Hand the trees the native elaborator recorded for a command Lean code had it elaborate to the command state
/// `s_ref` (`Command.State` in a reference) of that Lean code.
pub(super) fn push_command_trees<C: Core>(rt: &mut Rt<H<C>>, s_ref: Ref<'_, lean_rt::view::StRef<lean_rt::views::CommandState>>, ts: &[Tree], holes: &InfoAssignment) -> R<()> {
    // Asynchronous theorems' proof trees stay behind their holes, in the state's `lazyAssignment`, as `elabAsync`
    // leaves them for the caller (`#guard_msgs`'s `elabCommandTopLevel`), whose linters decide when to fill them.
    let mut lazy: Vec<_> = std::mem::take(&mut rt.elab().info.lazy).into_iter().map(|b| (b.0, b.1.0)).collect();
    let trees = convert_lazy(rt, ts, holes, &mut lazy)?;
    let lazy: Obj<Array<lean_rt::view::Prod<lean::Name, lean::InfoTree>>> = Obj::array_of(lazy.into_iter().map(|(id, t)| Obj::pair(id, t)));
    s_ref.take_with(rt, |rt, st| {
        if !st.borrow().info_state().enabled() || trees.is_empty() {
            return Ok((st, ()));
        }
        let mut st = st.into_mut();
        let mut failed = None;
        st.update_info_state(|is| {
            let mut is = is.into_mut();
            is.update_trees(|mut pa| {
                for t in trees {
                    pa = state::pa_push(pa, t.0);
                }
                pa
            });
            let is = is.into_obj();
            if lazy.borrow().len() == 0 { return is; }
            match lean_rt::calls::add_lazy_info(rt, is.clone(), lazy.borrow()) {
                Ok(is) => is,
                Err(t) => { failed = Some(t); is }
            }
        });
        if let Some(t) = failed { return Err(t); }
        Ok((st.into_obj(), ()))
    })
}

/// The trees of a Lean `Array InfoTree` (borrowed).
pub(super) fn lean_trees(a: Ref<'_, lean_rt::view::Array<lean_rt::views::InfoTree>>) -> Vec<LeanTree> {
    a.iter().map(|t| LeanTree(t.to_owned())).collect()
}

fn freeze_expr_in<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
    if rt.host.info_conv.is_none() {
        return Ok(e.to_owned());
    }
    with_conv(rt, |c, rt| c.lean_expr(rt, e))
}

fn freeze_expr_recorded<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
    if rt.host.info_conv.is_none() {
        return Ok(e.to_owned());
    }
    with_conv(rt, |c, rt| c.lean_expr_recorded(rt, e))
}

fn freeze_opt_expr_recorded<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, Opt<lean::Expr>>) -> R<Obj<Opt<lean::Expr>>> {
    match e.get() {
        Some(inner) => {
            let new_inner = freeze_expr_recorded(rt, inner)?;
            if new_inner.borrow().same(inner) { Ok(e.to_owned()) } else { Ok(Obj::some(new_inner)) }
        }
        None => Ok(e.to_owned()),
    }
}

fn freeze_expr_in_mctx<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, e: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
    if let Some(m) = mctx
        && (handles::expr_data(rt, e.erase())? >> 41) & 3 != 0
    {
        let inst = if rt.host.frozen_mctxs.is_frozen(m) {
            super::terms::instantiate_frozen_mvars(rt, m, e)?
        } else {
            super::terms::instantiate_mvars_in(rt, m, e)?
        };
        return freeze_expr_in(rt, inst.borrow());
    }
    freeze_expr_in(rt, e)
}

fn freeze_opt_expr_in_mctx<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, e: Ref<'_, Opt<lean::Expr>>) -> R<Obj<Opt<lean::Expr>>> {
    match e.get() {
        Some(inner) => {
            let new_inner = freeze_expr_in_mctx(rt, mctx, inner)?;
            if new_inner.borrow().same(inner) { Ok(e.to_owned()) } else { Ok(Obj::some(new_inner)) }
        }
        None => Ok(e.to_owned()),
    }
}

fn freeze_var_in<const MVAR: bool, C: Core>(rt: &mut Rt<H<C>>, x: Ref<'_, lean::Name>) -> R<Obj<lean::Name>> {
    if rt.host.info_conv.is_none() {
        return Ok(x.to_owned());
    }
    with_conv(rt, |c, rt| Ok(c.lean_var_id(rt, x, MVAR)))
}

/// The context a frozen tree's `m` stands for: a context a conversion made, itself; any other (Lean code's own, or one
/// Lean code made from a frozen context, which can declare and assign more since), the conversion's.
fn frozen_mctx_in<C: Core>(rt: &mut Rt<H<C>>, m: Ref<'_, MetavarContext>) -> R<Obj<MetavarContext>> {
    let Some(c) = rt.host.info_conv.as_ref() else {
        return Ok(m.to_owned());
    };
    match rt.host.frozen_mctxs.owned.get(&m.addr()) {
        Some((_, ContextStorage::Frozen)) => Ok(m.to_owned()),
        Some((_, ContextStorage::Tactic(order, projection))) => {
            if let Some((_, frozen)) = c.lean_mctxs.get(&m.addr()) {
                return Ok(frozen.clone());
            }
            let order = *order;
            let projection = projection.clone();
            let defer = c.mctx_shell.is_some();
            with_conv(rt, |cv, rt| {
                let frozen = if defer {
                    let empty = empty_mctx_obj(rt)?;
                    let shell = Shell::of(empty.borrow().erase());
                    let target = shell.object().downcast::<MetavarContext>().expect("MetavarContext shell");
                    cv.pending_frozen.push((order, projection, shell, target.clone()));
                    target
                } else {
                    let frozen = cv.projected_context(rt, projection)?;
                    rt.host.frozen_mctxs.insert(frozen.borrow(), ContextStorage::Frozen);
                    frozen
                };
                cv.lean_mctxs.insert(m.addr(), (m.to_owned(), frozen.clone()));
                Ok(frozen)
            })
        }
        None => Ok(c.trees_mctx()),
    }
}

fn freeze_lctx_in_mctx<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, l: Ref<'_, lean::LocalContext>) -> R<Obj<lean::LocalContext>> {
    let Some(c) = &rt.host.info_conv else {
        return Ok(l.to_owned());
    };
    let key = (mctx.map_or(0, |m| m.addr()), l.addr());
    if let Some((_, _, r)) = c.lean_lctxs.get(&key) {
        return Ok(r.clone());
    }
    let mut raw_elems = Vec::new();
    state::pa_elems(l.decls(), &mut raw_elems);
    let mut all_unchanged = l.aux_decl_to_full_name().is_scalar();
    let mut frozen: Vec<(Obj<lean::FVarId>, Obj<lean::LocalDecl>)> = Vec::with_capacity(raw_elems.len());
    for (pos, entry) in raw_elems.iter().enumerate() {
        let Some(d) = entry.get() else {
            all_unchanged = false;
            continue;
        };
        let idx = frozen.len();
        match d.view() {
            lean::LocalDeclView::Cdecl(v) => {
                let old_id = v.fvar_id();
                let old_ty = v.type_();
                let new_id = freeze_var_in::<false, C>(rt, old_id)?;
                let new_ty = freeze_expr_in_mctx(rt, mctx, old_ty)?;
                let same_idx = v.index_().small() == Some(idx) && pos == idx;
                if same_idx && new_id.borrow().same(old_id) && new_ty.borrow().same(old_ty) {
                    frozen.push((new_id, d.to_owned()));
                } else {
                    all_unchanged = false;
                    let decl = Obj::<lean::LocalDecl>::cdecl(
                        Obj::small(idx), new_id.clone(), v.user_name().to_owned(), new_ty, v.bi(), v.kind(),
                    );
                    frozen.push((new_id, decl));
                }
            }
            lean::LocalDeclView::Ldecl(v) => {
                let old_id = v.fvar_id();
                let old_ty = v.type_();
                let old_val = v.value();
                let new_id = freeze_var_in::<false, C>(rt, old_id)?;
                let new_ty = freeze_expr_in_mctx(rt, mctx, old_ty)?;
                let new_val = freeze_expr_in_mctx(rt, mctx, old_val)?;
                let same_idx = v.index_().small() == Some(idx) && pos == idx;
                if same_idx && new_id.borrow().same(old_id) && new_ty.borrow().same(old_ty) && new_val.borrow().same(old_val) {
                    frozen.push((new_id, d.to_owned()));
                } else {
                    all_unchanged = false;
                    let decl = Obj::<lean::LocalDecl>::ldecl(
                        Obj::small(idx), new_id.clone(), v.user_name().to_owned(), new_ty, new_val, v.nondep(), v.kind(),
                    );
                    frozen.push((new_id, decl));
                }
            }
        }
    }
    let r = if all_unchanged {
        l.to_owned()
    } else {
        let mut out = state::lctx_empty_obj();
        for (id, decl) in frozen {
            out = state::lctx_add_decl(out, id, decl);
        }
        out
    };
    with_conv(rt, |c, _| {
        c.lean_lctxs.insert(key, (mctx.map(|m| m.to_owned()), l.to_owned(), r.clone()));
        Ok(())
    })?;
    Ok(r)
}

fn freeze_term_info_in<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, i: Ref<'_, lean::TermInfo>) -> R<Obj<lean::TermInfo>> {
    let new_lctx = freeze_lctx_in_mctx(rt, mctx, i.lctx())?;
    let new_expected = freeze_opt_expr_in_mctx(rt, mctx, i.expected_type())?;
    let new_expr = freeze_expr_in_mctx(rt, mctx, i.expr())?;
    if new_lctx.borrow().same(i.lctx())
        && new_expected.borrow().same(i.expected_type())
        && new_expr.borrow().same(i.expr())
    {
        return Ok(i.to_owned());
    }
    Ok(Obj::<lean::TermInfo>::new(
        i.to_elab_info().to_owned(), new_lctx, new_expected, new_expr, i.is_binder(), i.is_displayable_term(),
    ))
}

fn freeze_mvar_list<C: Core>(rt: &mut Rt<H<C>>, list: Ref<'_, List<lean::MVarId>>) -> R<Obj<List<lean::MVarId>>> {
    if list.is_scalar() {
        return Ok(list.to_owned());
    }
    let mut changed = false;
    let mut out = smallvec::SmallVec::<[Obj<lean::MVarId>; 4]>::new();
    for m in list.iter() {
        let nm = freeze_var_in::<true, C>(rt, m)?;
        if !nm.borrow().same(m) { changed = true; }
        out.push(nm);
    }
    if !changed { Ok(list.to_owned()) } else { Ok(Obj::list_of(out.into_iter())) }
}

fn freeze_object_in<C: Core>(rt: &mut Rt<H<C>>, a: Ref<'_>) -> R<Obj> {
    if rt.host.info_conv.is_none() {
        return Ok(a.to_owned());
    }
    env::retain_value(rt, a)
}

fn freeze_info_in<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, info: Ref<'_, lean::Info>) -> R<Obj<lean::Info>> {
    use lean::{CompletionInfoView as CV, InfoView as IV};
    match info.view() {
        IV::OfTermInfo(v) => {
            let ti = v.i();
            let new_ti = freeze_term_info_in(rt, mctx, ti)?;
            if new_ti.borrow().same(ti) { Ok(info.to_owned()) } else { Ok(Obj::<lean::Info>::of_term_info(new_ti)) }
        }
        IV::OfPartialTermInfo(v) => {
            let i = v.i();
            let new_lctx = freeze_lctx_in_mctx(rt, mctx, i.lctx())?;
            let new_expected = freeze_opt_expr_in_mctx(rt, mctx, i.expected_type())?;
            if new_lctx.borrow().same(i.lctx()) && new_expected.borrow().same(i.expected_type()) {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_partial_term_info(Obj::<lean::PartialTermInfo>::new(
                    i.to_elab_info().to_owned(), new_lctx, new_expected,
                )))
            }
        }
        IV::OfTacticInfo(v) => {
            let i = v.i();
            let mb = frozen_mctx_in(rt, i.mctx_before())?;
            let gb = freeze_mvar_list(rt, i.goals_before())?;
            let ma = frozen_mctx_in(rt, i.mctx_after())?;
            let ga = freeze_mvar_list(rt, i.goals_after())?;
            if mb.borrow().same(i.mctx_before()) && gb.borrow().same(i.goals_before())
                && ma.borrow().same(i.mctx_after()) && ga.borrow().same(i.goals_after())
            {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_tactic_info(Obj::<lean::TacticInfo>::new(
                    i.to_elab_info().to_owned(), mb, gb, ma, ga,
                )))
            }
        }
        IV::OfMacroExpansionInfo(v) => {
            let i = v.i();
            let new_lctx = freeze_lctx_in_mctx(rt, mctx, i.lctx())?;
            if new_lctx.borrow().same(i.lctx()) {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_macro_expansion_info(Obj::<lean::MacroExpansionInfo>::new(
                    new_lctx, i.stx().to_owned(), i.output().to_owned(),
                )))
            }
        }
        IV::OfFieldInfo(v) => {
            let i = v.i();
            let new_lctx = freeze_lctx_in_mctx(rt, mctx, i.lctx())?;
            let new_val = freeze_expr_in_mctx(rt, mctx, i.val())?;
            if new_lctx.borrow().same(i.lctx()) && new_val.borrow().same(i.val()) {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_field_info(Obj::<lean::FieldInfo>::new(
                    i.proj_name().to_owned(), i.field_name().to_owned(), new_lctx, new_val, i.stx().to_owned(),
                )))
            }
        }
        IV::OfCompletionInfo(v) => {
            let c = v.i();
            let new_c = match c.view() {
                CV::Dot(d) => {
                    let ti = freeze_term_info_in(rt, mctx, d.term_info())?;
                    // Stock `CompletionInfo.format` prints `.dot`'s `expectedType?` raw without
                    // instantiating `ctx.mctx`, and LSP `dotCompletion` ignores it.
                    let exp = freeze_opt_expr_recorded(rt, d.expected_type())?;
                    if ti.borrow().same(d.term_info()) && exp.borrow().same(d.expected_type()) {
                        return Ok(info.to_owned());
                    }
                    Obj::<lean::CompletionInfo>::dot(ti, exp)
                }
                CV::Id(d) => {
                    let lctx = freeze_lctx_in_mctx(rt, mctx, d.lctx())?;
                    // Stock `CompletionInfo.format` prints `.id`'s `expectedType?` raw without
                    // instantiating `ctx.mctx`, and LSP `idCompletion` ignores it.
                    let exp = freeze_opt_expr_recorded(rt, d.expected_type())?;
                    if lctx.borrow().same(d.lctx()) && exp.borrow().same(d.expected_type()) {
                        return Ok(info.to_owned());
                    }
                    Obj::<lean::CompletionInfo>::id_(d.stx().to_owned(), d.id_().to_owned(), d.dangling_dot(), lctx, exp)
                }
                CV::DotId(d) => {
                    let lctx = freeze_lctx_in_mctx(rt, mctx, d.lctx())?;
                    let exp = freeze_opt_expr_in_mctx(rt, mctx, d.expected_type())?;
                    if lctx.borrow().same(d.lctx()) && exp.borrow().same(d.expected_type()) {
                        return Ok(info.to_owned());
                    }
                    Obj::<lean::CompletionInfo>::dot_id(d.stx().to_owned(), d.id_().to_owned(), lctx, exp)
                }
                CV::FieldId(d) => {
                    let lctx = freeze_lctx_in_mctx(rt, mctx, d.lctx())?;
                    if lctx.borrow().same(d.lctx()) {
                        return Ok(info.to_owned());
                    }
                    Obj::<lean::CompletionInfo>::field_id(d.stx().to_owned(), d.id_().to_owned(), lctx, d.struct_name().to_owned())
                }
                CV::NamespaceId(_) | CV::Option(_) | CV::ErrorName(_) | CV::EndSection(_) | CV::Tactic(_) => {
                    return Ok(info.to_owned());
                }
            };
            Ok(Obj::<lean::Info>::of_completion_info(new_c))
        }
        IV::OfFVarAliasInfo(v) => {
            let i = v.i();
            let id = freeze_var_in::<false, C>(rt, i.id_())?;
            let base = freeze_var_in::<false, C>(rt, i.base_id())?;
            if id.borrow().same(i.id_()) && base.borrow().same(i.base_id()) {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_f_var_alias_info(Obj::<lean::FVarAliasInfo>::new(
                    i.user_name().to_owned(), id, base,
                )))
            }
        }
        IV::OfCustomInfo(v) => {
            let ci = v.i();
            let dyn_val: Ref<'_, Prod<lean::Name, Any>> = ci.value().downcast().map_err(Trap)?;
            let type_name = dyn_val.fst();
            let new_val = if syntax::is_name_path(type_name, &[b"Lean", b"Elab", b"Term", b"BodyInfo"]) {
                let body: Ref<'_, Opt<lean::Expr>> = dyn_val.snd().downcast().map_err(Trap)?;
                let new_body = freeze_opt_expr_in_mctx(rt, mctx, body)?;
                if new_body.borrow().same(body) {
                    return Ok(info.to_owned());
                }
                Obj::pair(type_name.to_owned(), new_body.erase()).erase()
            } else if syntax::is_name_path(type_name, &[b"Lean", b"Elab", b"InlayHint"]) {
                let hint: Ref<'_, lean::InlayHint> = dyn_val.snd().downcast().map_err(Trap)?;
                let new_lctx = freeze_lctx_in_mctx(rt, mctx, hint.lctx())?;
                let new_hint = if new_lctx.borrow().same(hint.lctx()) {
                    hint.to_owned()
                } else {
                    Obj::<lean::InlayHint>::new(
                        hint.to_inlay_hint_info().to_owned(), new_lctx, hint.deferred_resolution().to_owned(),
                    )
                };
                let wrapped = Obj::pair(type_name.to_owned(), new_hint.erase()).erase();
                freeze_object_in(rt, wrapped.borrow())?
            } else {
                freeze_object_in(rt, ci.value())?
            };
            if new_val.borrow().same(ci.value()) {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_custom_info(Obj::<lean::CustomInfo>::new(ci.stx().to_owned(), new_val)))
            }
        }
        IV::OfUserWidgetInfo(v) => {
            let i = v.i();
            let w = i.to_widget_instance();
            let new_props = freeze_object_in(rt, w.props())?;
            if new_props.borrow().same(w.props()) {
                Ok(info.to_owned())
            } else {
                let new_w = Obj::<lean::WidgetInstance>::new(w.id_().to_owned(), w.javascript_hash(), new_props);
                Ok(Obj::<lean::Info>::of_user_widget_info(Obj::<lean::UserWidgetInfo>::new(new_w, i.stx().to_owned())))
            }
        }
        IV::OfDelabTermInfo(v) => {
            let i = v.i();
            let new_ti = freeze_term_info_in(rt, mctx, i.to_term_info())?;
            let new_doc_raw = freeze_object_in(rt, i.mk_doc_string().erase())?;
            let new_doc: Obj<Opt<Any>> = new_doc_raw.borrow().downcast().map(|r| r.to_owned()).map_err(Trap)?;
            if new_ti.borrow().same(i.to_term_info()) && new_doc.borrow().same(i.mk_doc_string()) {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_delab_term_info(Obj::<lean::DelabTermInfo>::new(
                    new_ti, i.location().to_owned(), new_doc, i.explicit(),
                )))
            }
        }
        IV::OfCommandInfo(_) | IV::OfOptionInfo(_) | IV::OfErrorNameInfo(_) | IV::OfFieldRedeclInfo(_)
        | IV::OfChoiceInfo(_) | IV::OfChoiceResolutionInfo(_) | IV::OfDocInfo(_) | IV::OfDocElabInfo(_) => Ok(info.to_owned()),
    }
}

fn freeze_partial_context_in<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, c: Ref<'_, lean::PartialContextInfo>) -> R<Obj<lean::PartialContextInfo>> {
    use lean::PartialContextInfoView as V;
    match c.view() {
        V::CommandCtx(cc) => {
            let ci = cc.info();
            let new_m = frozen_mctx_in(rt, ci.mctx())?;
            if new_m.borrow().same(ci.mctx()) {
                Ok(c.to_owned())
            } else {
                let mut ci_mut = ci.to_owned().into_mut();
                ci_mut.set_mctx(new_m);
                Ok(Obj::<lean::PartialContextInfo>::command_ctx(ci_mut.into_obj()))
            }
        }
        V::AutoImplicitCtx(ai) => {
            let xs = ai.auto_implicits();
            if xs.is_empty() {
                return Ok(c.to_owned());
            }
            let mut changed = false;
            let mut out = Vec::with_capacity(xs.len());
            for x in xs.iter() {
                let nx = freeze_expr_in_mctx(rt, mctx, x)?;
                if !nx.borrow().same(x) { changed = true; }
                out.push(nx);
            }
            if !changed { Ok(c.to_owned()) } else { Ok(Obj::<lean::PartialContextInfo>::auto_implicit_ctx(Obj::array_of(out.into_iter()))) }
        }
        V::ParentDeclCtx(_) => Ok(c.to_owned()),
    }
}

/// Pure-Rust `Leap.freezeInfoTreeIn`: materializes engine handles/variables in a Lean-created `InfoTree`
/// with pointer-identity short-circuiting for unchanged subtrees.
fn freeze_info_tree_in<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, t: Ref<'_, lean::InfoTree>) -> R<Obj<lean::InfoTree>> {
    use lean::{InfoTreeView as TV, PartialContextInfoView as CV};
    if rt.host.frozen_mctxs.is_frozen_tree(t)
        && (mctx.is_none() || matches!(t.view(), TV::Context(c) if matches!(c.i().view(), CV::CommandCtx(_))))
    {
        return Ok(t.to_owned());
    }
    match t.view() {
        TV::Context(c) => {
            let pci = c.i();
            let inner = match pci.view() {
                CV::CommandCtx(cc) => Some(cc.info().mctx()),
                _ => mctx,
            };
            let new_pci = freeze_partial_context_in(rt, mctx, pci)?;
            let new_t = freeze_info_tree_in(rt, inner, c.t())?;
            if new_pci.borrow().same(pci) && new_t.borrow().same(c.t()) {
                Ok(t.to_owned())
            } else {
                Ok(Obj::<lean::InfoTree>::context(new_pci, new_t))
            }
        }
        TV::Node(n) => {
            let new_info = freeze_info_in(rt, mctx, n.i())?;
            new_info.borrow().note_task_free_info();
            let new_cs = state::pa_map_ref(n.children(), &mut |ch| freeze_info_tree_in(rt, mctx, ch))?;
            if new_info.borrow().same(n.i()) && new_cs.borrow().same(n.children()) {
                Ok(t.to_owned())
            } else {
                Ok(Obj::<lean::InfoTree>::node(new_info, new_cs))
            }
        }
        TV::Hole(h) => {
            // A postponed term's hole indexes the info assignment made by its original elaboration.
            // A later Lean context can rebind the same name to a different engine metavariable.
            let new_m = match rt.host.hs.generated_mvar_id(h.mvar_id()) {
                Some(i) => with_conv(rt, |c, rt| Ok(c.mvar(rt, i)))?,
                None => freeze_var_in::<true, C>(rt, h.mvar_id())?,
            };
            if new_m.borrow().same(h.mvar_id()) { Ok(t.to_owned()) } else { Ok(Obj::<lean::InfoTree>::hole(new_m)) }
        }
    }
}

lean_rt::prim! {
    /// `Leap.freezeExpr (e : @&)`.
    fn freeze_expr[C: Core](rt: H<C>) for lean_rt::overrides::LeapFreezeExpr => (e) -> Obj<lean::Expr> {
        freeze_expr_in(rt, e)
    }
}

lean_rt::prim! {
    /// `Leap.instantiateInContext (mctx : @&) (e : @&)`: `e` read in Lean's metavariable context `mctx`, which need
    /// not be a context the engine synchronized (a tree's context, once its declaration's frames ended).
    fn instantiate_in_context[C: Core](rt: H<C>) for lean_rt::overrides::LeapInstantiateInContext => (mctx, e) -> Obj<lean::Expr> {
        if rt.host.frozen_mctxs.is_frozen(mctx) { super::terms::instantiate_frozen_mvars(rt, mctx, e) }
        else { super::terms::instantiate_mvars_in(rt, mctx, e) }
    }
}

lean_rt::prim! {
    /// `Leap.freezeFVarId (x : @&)` and `Leap.freezeMVarId (m : @&)`.
    fn freeze_fvar[C: Core](rt: H<C>) for lean_rt::overrides::LeapFreezeFVarId => (x) -> Obj<lean::Name> {
        freeze_var_in::<false, C>(rt, x)
    }
}

lean_rt::prim! {
    /// `Leap.freezeMVarId (m : @&)`.
    fn freeze_mvar[C: Core](rt: H<C>) for lean_rt::overrides::LeapFreezeMVarId => (x) -> Obj<lean::Name> {
        freeze_var_in::<true, C>(rt, x)
    }
}

lean_rt::prim! {
    /// `Leap.frozenMCtx (m : @&)`.
    fn frozen_mctx[C: Core](rt: H<C>) for lean_rt::overrides::LeapFrozenMCtx => (m) -> Obj<MetavarContext> {
        frozen_mctx_in(rt, m)
    }
}

lean_rt::prim! {
    /// `Leap.freezeObject (α) (a : @&)`.
    fn freeze_object[C: Core](rt: H<C>, _t: lean_rt::typed::Erased, a: Ref) -> Obj {
        freeze_object_in(rt, a)
    }
}

lean_rt::prim! {
    /// `Leap.freezeLCtx (lctx : @&)`.
    fn freeze_lctx[C: Core](rt: H<C>) for lean_rt::overrides::LeapFreezeLCtx => (lctx) -> Obj<lean::LocalContext> {
        freeze_lctx_in_mctx(rt, None, lctx)
    }
}

/// Whether `k` is a synthetic `_leap_fvar.<i>` key carrying an unreachable local-bearing
/// assignment in `eAssignment` for the unused-variables linter (without a `decls` entry).
pub(super) fn is_fvar_only_mvar(k: Ref<'_, lean_rt::views::Name>) -> bool {
    use lean_rt::views::NameView;
    let NameView::Num(n) = k.view() else { return false };
    let NameView::Str(p) = n.pre().view() else { return false };
    matches!(p.pre().view(), NameView::Anonymous) && p.str().as_str() == "_leap_fvar"
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(substitute::<C>());
    rt.over_sig(freeze_expr::<C>());
    rt.over_sig(instantiate_in_context::<C>());
    rt.over_sig(freeze_fvar::<C>());
    rt.over_sig(freeze_mvar::<C>());
    rt.over_sig(frozen_mctx::<C>());
    rt.over_sig(freeze_lctx::<C>());
    rt.over_typed("Leap.freezeObject", freeze_object::<C>());
}

/// Hand the trees the native elaborator recorded for Lean code that had it elaborate in the current declaration to
/// that code's `Core.State` (in the reference `s_ref`), whose metavariable context is `mctx` (borrowed): the trees
/// Lean's own elaborator would have recorded there (`withInfoContext'` in the caller), live, and the holes `filled` the
/// native elaborator filled meanwhile in that state's assignment (`assignInfoHoleId`).
pub(super) fn push_core_trees<C: Core>(rt: &mut Rt<H<C>>, s_ref: Ref<'_, lean_rt::view::StRef<lean_rt::views::CoreState>>, mctx: Obj<MetavarContext>,
    ts: &[Tree], filled: &[(u32, std::rc::Rc<Tree>)],
) -> R<()> {
    if ts.is_empty() && filled.is_empty() {
        return Ok(());
    }
    let enabled = s_ref.with_value(rt, |core| core.info_state().enabled());
    if !enabled {
        return Ok(());
    }
    let all: Vec<Tree> = ts.iter().cloned().chain(filled.iter().map(|(_, t)| (**t).clone())).collect();
    let epoch = reserve_epoch(rt);
    let converted = convert_with(rt, &all, &InfoAssignment::default(), mctx, None, true, None, epoch)?;
    let mut iter = converted.into_iter();
    let trees: Vec<Obj<lean::InfoTree>> = iter.by_ref().take(ts.len()).map(|t| t.0).collect();
    let vals: Vec<Obj<lean::InfoTree>> = iter.map(|t| t.0).collect();
    let ids: Vec<Obj<lean::MVarId>> = filled.iter().map(|&(m, _)| handles::mvar_name(&mut rt.host, m)).collect();
    s_ref.take_with(rt, |_, st| {
        if !st.borrow().info_state().enabled() {
            return Ok((st, ()));
        }
        let mut st = st.into_mut();
        st.update_info_state(|is| {
            let mut is = is.into_mut();
            if !ids.is_empty() {
                is.update_assignment(|mut a| {
                    for (id, t) in ids.into_iter().zip(vals) {
                        a = state::mvar_phm_insert(a, id, t);
                    }
                    a
                });
            }
            if !trees.is_empty() {
                is.update_trees(|mut pa| {
                    for t in trees {
                        pa = state::pa_push(pa, t);
                    }
                    pa
                });
            }
            is.into_obj()
        });
        Ok((st.into_obj(), ()))
    })
}

/// The trees in the info state of the command state `s_ref` (`Command.State` in a reference) of Lean code, which can
/// hold the trees the native elaborator gave it live, frozen (`Leap.freezeInfoTree`) before a command the code has
/// the native elaborator elaborate ends the declaration their terms are of.
pub(super) fn freeze_command_trees<C: Core>(rt: &mut Rt<H<C>>, cell: Ref<'_, lean_rt::view::StRef<lean_rt::views::CommandState>>) -> R<()> {
    let mut elems: Vec<Obj<lean::InfoTree>> = Vec::new();
    let mut unfrozen_idx: Vec<usize> = Vec::new();
    let mut unfrozen_ts: Vec<Tree> = Vec::new();
    cell.with_value(rt, |st| {
        let mut borrowed = Vec::new();
        state::pa_elems(st.info_state().trees(), &mut borrowed);
        if borrowed.iter().all(|t| rt.host.frozen_mctxs.is_frozen_tree(*t)) {
            return;
        }
        elems.reserve(borrowed.len());
        for (i, t) in borrowed.into_iter().enumerate() {
            let owned = t.to_owned();
            if !rt.host.frozen_mctxs.is_frozen_tree(t) {
                unfrozen_idx.push(i);
                unfrozen_ts.push(Tree::Lean(LeanTree(owned.clone())));
            }
            elems.push(owned);
        }
    });
    if unfrozen_ts.is_empty() {
        return Ok(());
    }
    let frozen = convert(rt, &unfrozen_ts, &InfoAssignment::default())?;
    for (i, f) in unfrozen_idx.into_iter().zip(frozen) {
        elems[i] = f.0;
    }
    cell.take_with(rt, |_, st| {
        let mut st = st.into_mut();
        st.update_info_state(|is| {
            let mut is = is.into_mut();
            is.set_trees(state::pa_from_vec(elems));
            is.into_obj()
        });
        Ok((st.into_obj(), ()))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn frozen_assignments_follow_undeclared_pending_variables() {
        use crate::elab::lean_meta::lend::Lend as _;
        use crate::meta::{MKind, projection::TacticVersion};
        use super::super::phm;
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut meta = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(crate::meta::Meta::new(
                crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default(),
            ));
            meta.rt.with_test_elab(&mut elab, |rt| {
                let mut conv = Conv::new(std::array::from_fn(|_| Obj::<lean::Name>::of_str("_uniq")),
                    [0; 3], Obj::scalar(0), None, None, false, false);
                let m = &mut rt.elab().m;
                let prop = m.st.prop();
                let one = m.st.lv.succ(Level(0));
                let ty = m.st.sort(one);
                let tag = m.n("goal");
                let x = m.new_mvar_named(ty, MKind::Natural, tag);
                let y = m.new_mvar(ty, MKind::Natural);
                let E::MVar(a) = m.st.get(x) else { unreachable!() };
                let E::MVar(b) = m.st.get(y) else { unreachable!() };
                m.assign(a, prop);
                m.assign_delayed(b, vec![], a);
                let before = TacticVersion::capture(m);
                m.undeclare_mvar(a, tag);
                m.undeclare_mvar(b, tag);
                let erased = TacticVersion::capture(m);
                let mut history = History::default();
                let ax = conv.mvar(rt, a);
                let by = conv.mvar(rt, b);
                let name = syntax::lean_name_owned(&mut rt.host, tag);
                for (version, declared, next) in [(&erased, false, 0), (&before, true, b + 1), (&erased, false, b + 1)] {
                    let snapshot = version.project(&mut rt.elab().m, &mut history, vec![y], &[]);
                    let mctx = conv.projected_context(rt, Rc::new(snapshot)).unwrap();
                    let m = mctx.borrow();
                    assert_eq!(m.mvar_counter().small(), Some(next as usize));
                    assert_eq!(phm::id_value(m.decls(), ax.borrow()).is_some(), declared);
                    assert_eq!(phm::id_value(m.decls(), by.borrow()).is_some(), declared);
                    assert_eq!(phm::name_value(m.user_names(), name.borrow()).is_some(), declared);
                    assert!(phm::id_value(m.e_assignment(), ax.borrow()).is_some());
                    assert!(phm::id_value(m.d_assignment(), by.borrow()).unwrap().mvar_id_pending().eq(ax.borrow()));
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn info_nodes_release_their_temporary_children() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut meta = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let mvar = super::super::syntax::lean_name_owned(&mut meta.rt.host, crate::name::Name::ANON);
            let child = Obj::<lean::InfoTree>::hole(mvar);
            let children = Obj::array_of(std::iter::once(child.clone()));
            let info = Obj::<lean::Info>::of_field_redecl_info(Obj::<lean::Syntax>::missing());
            let node = lean_rt::calls::info_node(&mut meta.rt, info, children.borrow()).unwrap();
            drop(children);
            assert!(!child.is_exclusive());
            drop(node);
            assert!(child.is_exclusive());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn frozen_levels_follow_declaration_erasure_and_reinsertion() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut meta = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let prefix = Obj::<lean::Name>::of_str("_uniq");
            let id = Conv::var(&prefix, 0, 3);
            let mut conv = Conv::new(std::array::from_fn(|_| prefix.clone()), [0; 3], Obj::scalar(0), None, None, false, false);
            for (depth, next) in [(u32::MAX, 0), (0, 4), (u32::MAX, 4), (1, 4)] {
                let projection = Rc::new(Metavariables {
                    depth: 0, level_assign_depth: 0, exprs: vec![], levels: vec![(3, depth, None)], fvar_assignments: im::OrdMap::new(),
                });
                let m = conv.projected_context(&mut meta.rt, projection).unwrap();
                let decl = super::super::phm::id_value(m.borrow().l_decls(), id.borrow());
                assert_eq!(decl.is_some(), depth != u32::MAX);
                assert_eq!(conv.last_projection.as_ref().unwrap().next_level, next);
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn frozen_local_contexts_share_slots_across_branches() {
        use crate::elab::lean_meta::lend::Lend as _;
        use crate::expr::BI;
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut meta = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(crate::meta::Meta::new(
                crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default(),
            ));
            meta.rt.with_test_elab(&mut elab, |rt| {
                let mut conv = Conv::new(std::array::from_fn(|_| Obj::<lean::Name>::of_str("_uniq")),
                    [0; 3], Obj::scalar(0), None, None, false, false);
                let m = &mut rt.elab().m;
                let ty = m.st.sort(Level(0));
                let name = m.n("rec");
                m.push_lean_local(name, ty, None, BI::Default, false, crate::meta::LocalKind::AuxDecl(Some(name)));
                let aux = m.lctx();
                let mut chain = Vec::new();
                for i in 0..64 {
                    let name = m.n(&format!("x{i}"));
                    m.push_local_raw(name, ty, (i == 16).then_some(ty), BI::Default);
                    chain.push(m.lctx());
                }
                let fork = chain[31];
                m.set_lctx(fork);
                let name = m.n("sibling");
                m.push_local_raw(name, ty, None, BI::Implicit);
                let sibling = m.lctx();

                for raw in [false, true] {
                    let a = conv.local_context(rt, chain[63], raw).unwrap();
                    let cache = if raw { &conv.raw_lctxs } else { &conv.lctxs };
                    assert!(matches!(cache[&aux.0], LocalPrefix::Full(_)));
                    assert!(matches!(cache[&fork.0], LocalPrefix::Step(_)));
                    let b = conv.local_context(rt, sibling, raw).unwrap();
                    let prefix = conv.local_context(rt, fork, raw).unwrap();
                    assert!(prefix.borrow().same(conv.local_context(rt, fork, raw).unwrap().borrow()));
                    assert!(a.borrow().aux_decl_to_full_name().same(b.borrow().aux_decl_to_full_name()));
                    let (mut left, mut right) = (Vec::new(), Vec::new());
                    state::pa_elems(a.borrow().decls(), &mut left);
                    state::pa_elems(b.borrow().decls(), &mut right);
                    assert_eq!((left.len(), right.len()), (65, 34));
                    for i in 0..33 { assert!(left[i].same(right[i])); }
                    assert!(!left[33].same(right[33]));
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn frozen_contexts_follow_their_readers_across_declarations() {
        use super::super::metam::testing::empty_map;
        let context = || Obj::<MetavarContext>::new(
            Obj::small(0), Obj::small(0), Obj::small(0), Obj::small(0),
            empty_map(), empty_map(), empty_map(), empty_map(), empty_map(), empty_map(), empty_map(),
        );
        let mut contexts = FrozenContexts::default();
        let saved = context();
        contexts.insert(saved.borrow(), ContextStorage::Frozen);
        saved.mark_mt();
        let tree = Obj::<lean::InfoTree>::hole(Obj::<lean::Name>::of_str("pending"));
        contexts.insert_frozen_tree(tree.borrow());
        tree.mark_mt();
        let mut others = Vec::new();
        for _ in 0..128 {
            let m = context();
            contexts.insert(m.borrow(), ContextStorage::Frozen);
            others.push(m);
        }
        {
            use lean_rt::containers::transfer::{Access, Heap};
            let roots = [saved.borrow().erase(), tree.borrow().erase()];
            let (heap, selected) = Heap::<()>::publish_indexed(
                &roots, &mut contexts, |_, _| Ok(Access::Inspect), FrozenContexts::mark,
            ).unwrap();
            let copies = heap.open(1, |_, _| unreachable!()).unwrap();
            let mut reader = FrozenContexts::default();
            reader.install(selected, &copies).unwrap();
            assert!(reader.is_frozen(copies[0].borrow().downcast().unwrap()));
            assert!(reader.is_frozen_tree(copies[1].borrow().downcast().unwrap()));
            assert_eq!(reader.owned.len(), 1);
            assert!(!reader.is_frozen(others[0].borrow()));
        }
        let mut objects = super::super::handles::Objects::default();
        objects.certify_published(saved.borrow().erase());
        objects.certify_published(tree.borrow().erase());
        for m in &others { objects.certify_published(m.borrow().erase()); }
        drop(others);
        contexts.forget_tactics(&mut objects);
        assert!(contexts.is_frozen(saved.borrow()));
        assert_eq!(contexts.owned.len(), 1);
        assert!(contexts.is_frozen_tree(tree.borrow()));
        drop((saved, tree));
        contexts.forget_tactics(&mut objects);
        assert!(contexts.owned.is_empty());
        assert!(contexts.frozen_trees.is_empty());
    }

    #[test]
    fn collect_recorded_level_visits_max_left_to_right() {
        let mut lv = crate::level::LevelStore::new();
        let u = lv.mvar(0);
        let v = lv.mvar(1);
        let mx = lv.max(u, v);
        let uniq = Obj::<lean::Name>::of_str("_uniq");
        let ngen = Obj::<lean::Name>::of_str("_leap_test_ngen");
        let mut conv = Conv::new([uniq.clone(), uniq.clone(), uniq, ngen], [0, 0, 0], Obj::scalar(0), None, None, false, false);
        conv.collect_recorded_level(&lv, mx);
        assert_eq!(conv.lmvars, vec![0, 1]);
    }

    #[test]
    fn lazy_body_holes_are_substituted_with_outer_trees() {
        let lazy_id = lean_rt::name::mk_num(Obj::<lean::Name>::of_str("_leap_async_body"), 0);
        let postponed = lean_rt::name::mk_num(Obj::<lean::Name>::of_str("_uniq"), 7);
        let leaf = Obj::<lean::InfoTree>::node(
            Obj::<lean::Info>::of_field_redecl_info(Obj::<lean::Syntax>::missing()),
            state::pa_from_vec(Vec::new()),
        );
        let mut out = vec![Obj::<lean::InfoTree>::hole(lazy_id.clone())];
        let mut lazy_bodies = vec![(lazy_id, Obj::<lean::InfoTree>::hole(postponed.clone()))];
        let mut map = NameMap::default();
        map.insert(NameKey::from_owned(postponed), leaf.clone());

        substitute_converted(&mut out, Some(&mut lazy_bodies), &map);

        assert!(obj_eq(lazy_bodies[0].1.borrow().erase(), leaf.borrow().erase()));
        let trees = Obj::array_of(out.into_iter());
        let empty = Obj::array_of(std::iter::empty());
        assert!(substitute_lazy(trees.borrow(), empty.borrow()).borrow().same(trees.borrow()));
        let lazy = Obj::array_of(lazy_bodies.into_iter().map(|(id, t)| Obj::pair(id, t)));
        let expanded = substitute_lazy(trees.borrow(), lazy.borrow());
        assert!(expanded.borrow().get(0).unwrap().same(leaf.borrow()));
        assert!(matches!(trees.borrow().get(0).unwrap().view(), lean::InfoTreeView::Hole(_)));
    }

    #[test]
    fn the_editor_and_async_linter_share_one_substitution() {
        let id = Obj::<lean::Name>::of_str("body");
        let body = Obj::<lean::InfoTree>::node(
            Obj::<lean::Info>::of_field_redecl_info(Obj::<lean::Syntax>::missing()), state::pa_from_vec(Vec::new()),
        );
        let info = CommandInfo::new(Obj::<lean::Syntax>::missing(),
            vec![LeanTree(Obj::<lean::InfoTree>::hole(id.clone()))], vec![(id, body.clone())]);
        let editor = info.clone();
        let (before, lazy) = info.linter_input(true);
        assert!(info.bodies.as_ref().unwrap().complete.get().is_none());
        assert_eq!(lazy.borrow().len(), 1);
        assert!(matches!(before.borrow().get(0).unwrap().view(), lean::InfoTreeView::Hole(_)));
        let (resolved, empty) = info.linter_input(false);
        assert!(empty.borrow().is_empty());
        assert!(resolved.borrow().get(0).unwrap().same(body.borrow()));
        assert!(editor.complete().borrow().same(resolved.borrow()));
        let (after, later) = info.linter_input(true);
        assert!(before.borrow().same(after.borrow()) && lazy.borrow().same(later.borrow()));
    }

    #[test]
    fn substituting_a_proof_shares_unaffected_children() {
        let id = Obj::<lean::Name>::of_str("proof");
        let later = Obj::<lean::Name>::of_str("postponed");
        let info = Obj::<lean::Info>::of_field_redecl_info(Obj::<lean::Syntax>::missing());
        let leaf = Obj::<lean::InfoTree>::node(info.clone(), state::pa_from_vec(Vec::new()));
        let mut children = vec![leaf.clone(); 70];
        children[33] = Obj::<lean::InfoTree>::hole(id.clone());
        let source = Obj::<lean::InfoTree>::node(info.clone(), state::pa_from_vec(children));
        let answer = Obj::<lean::InfoTree>::node(info.clone(), state::pa_from_vec(vec![leaf.clone()]));
        let empty = Obj::<lean::PhmNode<_, _>>::entries(Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<_, _, _>>::null())));
        let partly = state::mvar_phm_insert(empty, later.clone(), answer.clone());
        let same = substitute_using(source.borrow(), &|n| super::super::phm::id_value(partly.borrow(), n));
        assert!(same.borrow().same(source.borrow()));
        let all = state::mvar_phm_insert(partly, id, Obj::<lean::InfoTree>::hole(later));
        let expanded = substitute_using(source.borrow(), &|n| super::super::phm::id_value(all.borrow(), n));
        let lean::InfoTreeView::Node(node) = expanded.borrow().view() else { panic!() };
        let mut children = Vec::new();
        state::pa_elems(node.children(), &mut children);
        assert_eq!(children.len(), 70);
        for (index, child) in children.into_iter().enumerate() {
            assert!(child.same(if index == 33 { answer.borrow() } else { leaf.borrow() }));
        }
    }

    fn obj_eq(a: Ref, b: Ref) -> bool {
        if a.same(b) { return true; }
        if a.is_scalar() || b.is_scalar() { return a.is_scalar() && b.is_scalar() && a.unbox() == b.unbox(); }
        if a.obj_tag() != b.obj_tag() { return false; }
        match a.obj_tag() {
            246 => {
                let (aa, ba) = (a.downcast::<Array<Any>>().unwrap(), b.downcast::<Array<Any>>().unwrap());
                aa.len() == ba.len() && aa.iter().zip(ba.iter()).all(|(x, y)| obj_eq(x, y))
            }
            249 => a.downcast::<lean_rt::view::Str>().unwrap().bytes() == b.downcast::<lean_rt::view::Str>().unwrap().bytes(),
            t if t < 244 => {
                a.num_objs() == b.num_objs()
                    && a.scalars() == b.scalars()
                    && a.children().zip(b.children()).all(|(x, y)| obj_eq(x, y))
            }
            _ => false,
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn pure_rust_info_constructors_freeze_and_substitute_match_lean_ir() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut meta = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(crate::meta::Meta::new(
                crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default(),
            ));
            use crate::elab::lean_meta::lend::Lend as _;
            meta.rt.with_test_elab(&mut elab, |rt| {
                // 1. Compare Obj::<lean::Info> constructors against LeapMeta IR helpers.
                let n_elab = name_of_parts(&["Test", "elab"]);
                let stx = Obj::<lean::Syntax>::missing();
                let lctx = state::lctx_empty_obj();
                let expr = super::super::terms::constructors::mk_sort(rt, Obj::<lean::Level>::zero_impl()).unwrap();
                let opt_expr = Obj::some(expr.clone());

                let rust_term = Obj::<lean::Info>::of_term_info(Obj::<lean::TermInfo>::new(
                    Obj::<lean::ElabInfo>::new(n_elab.clone(), stx.clone()),
                    lctx.clone(), opt_expr.clone(), expr.clone(), true, true,
                ));
                let lean_term = lean_rt::calls::term_info(
                    rt, n_elab.clone(), stx.clone(), lctx.clone(), opt_expr.clone(), expr.clone(), Obj::small(3).borrow(),
                ).unwrap();
                assert!(obj_eq(rust_term.borrow().erase(), lean_term.borrow().erase()), "TermInfo mismatch");

                let rust_body = Obj::<lean::Info>::of_custom_info(Obj::<lean::CustomInfo>::new(
                    stx.clone(), Obj::pair(name_of_parts(&["Lean", "Elab", "Term", "BodyInfo"]), opt_expr.clone().erase()).erase(),
                ));
                let lean_body = lean_rt::calls::body_info(rt, stx.clone(), opt_expr.clone()).unwrap();
                assert!(obj_eq(rust_body.borrow().erase(), lean_body.borrow().erase()), "BodyInfo mismatch");

                let empty_m = empty_mctx_obj(rt).unwrap();
                let g0 = name_of_parts(&["_uniq", "10"]);
                let rust_tactic = Obj::<lean::Info>::of_tactic_info(Obj::<lean::TacticInfo>::new(
                    Obj::<lean::ElabInfo>::new(n_elab.clone(), stx.clone()),
                    empty_m.clone(), Obj::list_of(std::iter::once(g0.clone())),
                    empty_m.clone(), Obj::list_of(std::iter::empty()),
                ));
                let lean_tactic = lean_rt::calls::tactic_info(
                    rt, n_elab.clone(), stx.clone(),
                    empty_m.clone(), Obj::array_of(std::iter::once(g0.clone())),
                    empty_m.clone(), Obj::empty(),
                ).unwrap();
                assert!(obj_eq(rust_tactic.borrow().erase(), lean_tactic.borrow().erase()), "TacticInfo mismatch");

                // 2. Compare InfoTree.node across both < 32 and > 32 children against Leap.infoNode.
                for count in [0usize, 1, 5, 31, 32, 40] {
                    let kids: Vec<Obj<lean::InfoTree>> = (0..count)
                        .map(|i| Obj::<lean::InfoTree>::hole(lean_rt::name::mk_num(name_of_parts(&["_uniq"]), i as u64)))
                        .collect();
                    let rust_node = Obj::<lean::InfoTree>::node(rust_term.clone(), state::pa_from_vec(kids.clone()));
                    let kids_arr = Obj::array_of(kids.into_iter());
                    let lean_node = lean_rt::calls::info_node(rt, rust_term.clone(), kids_arr.borrow()).unwrap();
                    assert!(obj_eq(rust_node.borrow().erase(), lean_node.borrow().erase()), "InfoTree.node mismatch for count={count}");
                }

                // 3. Compare substitute_info_tree against Leap.substituteInfoTrees (including nested substitution).
                let h1 = lean_rt::name::mk_num(name_of_parts(&["_uniq"]), 100);
                let h2 = lean_rt::name::mk_num(name_of_parts(&["_uniq"]), 200);
                let leaf = Obj::<lean::InfoTree>::node(rust_body.clone(), state::pa_from_vec(Vec::new()));
                let tree_orig = Obj::<lean::InfoTree>::node(
                    rust_term.clone(),
                    state::pa_from_vec(vec![Obj::<lean::InfoTree>::hole(h1.clone()), leaf.clone()]),
                );
                let fill1 = Obj::<lean::InfoTree>::hole(h2.clone());
                let fill2 = Obj::<lean::InfoTree>::node(rust_tactic.clone(), state::pa_from_vec(Vec::new()));
                let mut smap = NameMap::default();
                smap.insert(NameKey::from_owned(h1.clone()), fill1.clone());
                smap.insert(NameKey::from_owned(h2.clone()), fill2.clone());
                let rust_sub = substitute_info_tree(tree_orig.borrow(), &smap);
                let lean_subs = lean_rt::calls::substitute_info_trees(
                    rt,
                    Obj::array_of(std::iter::once(tree_orig.clone())),
                    Obj::array_of([h1.clone(), h2.clone()].into_iter()).borrow(),
                    Obj::array_of([fill1, fill2].into_iter()).borrow(),
                ).unwrap();
                let lean_sub = lean_subs.borrow().get(0).unwrap().to_owned();
                assert!(obj_eq(rust_sub.borrow().erase(), lean_sub.borrow().erase()), "substitute_info_tree mismatch");

                // 4. Compare freeze_info_tree_in against Leap.freezeInfoTree with an active Conv.
                let uniq = Obj::<lean::Name>::of_str("_uniq");
                let ngen = Obj::<lean::Name>::of_str("_leap_test_ngen");
                let mctx_for_conv = empty_m.clone();
                let conv = Box::new(Conv::new([uniq.clone(), uniq.clone(), uniq, ngen], [1000, 2000, 3000], Obj::scalar(0), Some(mctx_for_conv), None, false, false));
                rt.host.info_conv = Some(conv);
                let rust_frozen = freeze_info_tree_in(rt, None, tree_orig.borrow()).unwrap();
                let lean_frozen = lean_rt::calls::freeze_info_tree(rt, tree_orig.clone()).unwrap();
                rt.host.info_conv = None;
                assert!(obj_eq(rust_frozen.borrow().erase(), lean_frozen.borrow().erase()), "freeze_info_tree_in mismatch");

                // 5. Frozen trees short-circuit pointer-identically and are swept once external readers drop them.
                rt.host.frozen_mctxs.insert_frozen_tree(rust_frozen.borrow());
                assert!(rt.host.frozen_mctxs.is_frozen_tree(rust_frozen.borrow()));
                let uniq2 = Obj::<lean::Name>::of_str("_uniq");
                let ngen2 = Obj::<lean::Name>::of_str("_leap_test_ngen2");
                rt.host.info_conv = Some(Box::new(Conv::new([uniq2.clone(), uniq2.clone(), uniq2, ngen2], [4000, 5000, 6000], Obj::scalar(0), Some(empty_m.clone()), None, false, false)));
                let refrozen = freeze_info_tree_in(rt, None, rust_frozen.borrow()).unwrap();
                rt.host.info_conv = None;
                assert!(refrozen.borrow().same(rust_frozen.borrow()), "already-frozen tree should short-circuit");
                drop(refrozen);
                let frozen_addr = rust_frozen.borrow().addr();
                drop(rust_frozen);
                drop(lean_frozen);
                drop(tree_orig);
                rt.host.exts.forget_tactics(&mut rt.host.frozen_mctxs);
                assert!(!rt.host.frozen_mctxs.frozen_trees.contains_key(&frozen_addr), "unreferenced frozen tree should be swept");

                // 6. Tactic-to-recorded cache reuse records both expr and level mvars, and finish_mctx declares level mvars in creation order.
                let u0 = rt.elab().m.new_lmvar();
                let u1 = rt.elab().m.new_lmvar();
                let u_rev = rt.elab().m.st().lv.max(u1, u0);
                let s_rev = rt.elab().m.st().sort(u_rev);
                let m_expr = rt.elab().m.new_mvar(s_rev, crate::meta::MKind::Natural);
                let E::MVar(m_id) = rt.elab().m.st_ref().get(m_expr) else { unreachable!() };
                let mixed = rt.elab().m.st().app(m_expr, s_rev);
                let uniq3 = Obj::<lean::Name>::of_str("_uniq");
                let ngen3 = Obj::<lean::Name>::of_str("_leap_test_ngen3");
                let shell = Shell::of(empty_m.borrow().erase());
                let shell_mctx = shell.object().downcast::<MetavarContext>().unwrap();
                let mut conv3 = Conv::new([uniq3.clone(), uniq3.clone(), uniq3, ngen3], [7000, 8000, 9000], Obj::scalar(0), Some(shell_mctx.clone()), Some(shell), false, false);
                // First convert without recording (tactic path), populating exprs + tactic_unrecorded.
                let o1 = conv3.expr(rt, mixed).unwrap();
                assert!(conv3.mvars.is_empty());
                assert!(conv3.lmvars.is_empty());
                assert!(conv3.tactic_unrecorded.contains(&mixed));
                // Then record the same cached term; both expr mvar and both level mvars must be collected.
                let o2 = conv3.recorded_term(rt, mixed).unwrap();
                assert!(o1.borrow().same(o2.borrow()));
                assert!(conv3.mvars.contains(&m_id), "cached expr mvar missed by recorded_term");
                assert_eq!(conv3.lmvars.len(), 2, "cached level mvars missed by recorded_term");
                conv3.declare(rt).unwrap();
                assert_eq!(conv3.lmvars, vec![0, 1], "level mvars must be declared in creation order");
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn substitute_info_tree_phm_shares_unchanged_and_handles_deep_trees() {
        use super::super::metam::testing::empty_map;
        let info = Obj::<lean::Info>::of_field_redecl_info(Obj::<lean::Syntax>::missing());
        let ctx_info = Obj::<lean::PartialContextInfo>::parent_decl_ctx(Obj::<lean::Name>::of_str("P"));
        let h1 = Obj::<lean::Name>::of_str("h1");
        let h2 = Obj::<lean::Name>::of_str("h2");
        let other = Obj::<lean::Name>::of_str("other");
        let leaf = Obj::<lean::InfoTree>::node(info.clone(), state::pa_empty());
        let sibling = Obj::<lean::InfoTree>::context(ctx_info.clone(), leaf.clone());
        let root = Obj::<lean::InfoTree>::node(
            info.clone(),
            state::pa_from_vec(vec![Obj::<lean::InfoTree>::hole(h1.clone()), sibling.clone()]),
        );

        // 1. Empty map is detected in O(1) and returns pointer-identical tree.
        let empty: Obj<lean::PersistentHashMap<lean::MVarId, lean::InfoTree>> = empty_map();
        assert!(lcnf::is_phm_empty(empty.borrow()));
        let out_empty = substitute_info_tree_phm(root.borrow(), empty.borrow(), 0);
        assert!(out_empty.borrow().same(root.borrow()));

        // 2. Non-empty map with no matching holes preserves pointer identity of the whole tree.
        let unrelated = state::mvar_phm_insert(empty.clone(), other, leaf.clone());
        assert!(!lcnf::is_phm_empty(unrelated.borrow()));
        let out_unrelated = substitute_info_tree_phm(root.borrow(), unrelated.borrow(), 0);
        assert!(out_unrelated.borrow().same(root.borrow()));

        // 3. Chained hole substitution (h1 -> node(h2), h2 -> leaf) preserves unchanged sibling.
        let fill1 = Obj::<lean::InfoTree>::node(info.clone(), state::pa_from_vec(vec![Obj::<lean::InfoTree>::hole(h2.clone())]));
        let map = state::mvar_phm_insert(empty.clone(), h1.clone(), fill1);
        let map = state::mvar_phm_insert(map, h2.clone(), leaf.clone());
        let out = substitute_info_tree_phm(root.borrow(), map.borrow(), 0);
        assert!(!out.borrow().same(root.borrow()));
        let lean::InfoTreeView::Node(n) = out.borrow().view() else { panic!("expected node"); };
        let mut chs = Vec::new();
        state::pa_elems(n.children(), &mut chs);
        assert_eq!(chs.len(), 2);
        assert!(chs[1].same(sibling.borrow()), "unchanged sibling must be shared by pointer");
        let lean::InfoTreeView::Node(n0) = chs[0].view() else { panic!("expected filled node"); };
        let mut inner = Vec::new();
        state::pa_elems(n0.children(), &mut inner);
        assert_eq!(inner.len(), 1);
        assert!(inner[0].same(leaf.borrow()), "chained hole h1 -> h2 must resolve to leaf");

        // 4. Deep tree (> 512) exercises iterative fallback for both unchanged sharing and deep hole replacement.
        let mut deep_unchanged = leaf.clone();
        let mut deep_with_hole = Obj::<lean::InfoTree>::hole(h1);
        for _ in 0..600 {
            deep_unchanged = Obj::<lean::InfoTree>::context(ctx_info.clone(), deep_unchanged);
            deep_with_hole = Obj::<lean::InfoTree>::context(ctx_info.clone(), deep_with_hole);
        }
        let out_deep_same = substitute_info_tree_phm(deep_unchanged.borrow(), map.borrow(), 0);
        assert!(out_deep_same.borrow().same(deep_unchanged.borrow()), "deep unchanged tree must share root");

        let out_deep_sub = substitute_info_tree_phm(deep_with_hole.borrow(), map.borrow(), 0);
        let mut cur = out_deep_sub.borrow();
        for _ in 0..600 {
            let lean::InfoTreeView::Context(c) = cur.view() else { panic!("expected context"); };
            cur = c.t();
        }
        let lean::InfoTreeView::Node(dn) = cur.view() else { panic!("expected deep filled node"); };
        let mut deep_inner = Vec::new();
        state::pa_elems(dn.children(), &mut deep_inner);
        assert_eq!(deep_inner.len(), 1);
        assert!(deep_inner[0].same(leaf.borrow()));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn freeze_completion_expected_type_preserves_recorded_mvars() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut meta = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(crate::meta::Meta::new(
                crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default(),
            ));
            use crate::elab::lean_meta::lend::Lend as _;
            use super::super::terms::constructors::{mk_level_mvar, mk_level_succ, mk_sort};
            meta.rt.with_test_elab(&mut elab, |rt| {
                let empty_m = empty_mctx_obj(rt).unwrap();
                let stx = Obj::<lean::Syntax>::missing();
                let lctx = state::lctx_empty_obj();
                let n_elab = name_of_parts(&["Test", "elab"]);
                let id_name = name_of_parts(&["Nat"]);

                // 1. Live Lean MetavarContext assigning a Lean-only level mvar `?u_lean := 1`.
                let u_lean_name = lean_rt::name::mk_num(name_of_parts(&["_uniq"]), 42);
                let l_one = mk_level_succ(rt, Obj::<lean::Level>::zero_impl()).unwrap();
                let live_mctx = state::assign_level(empty_m.clone(), u_lean_name.borrow(), l_one.clone());
                let sort_u_lean = mk_sort(rt, mk_level_mvar(u_lean_name.clone())).unwrap();
                let sort_one = mk_sort(rt, l_one).unwrap();

                // 2. Engine level mvar `?eng_u := 1`, tested both as an external `K_EXPR` handle
                //    `Sort ?eng_u` and as a Lean `Sort (Level.mvar id)` bound in `lmvar_bindings`.
                let eng_u = rt.elab().m.new_lmvar();
                let crate::level::LNode::MVar(eng_u_id) = rt.elab().m.st_ref().lv.get(eng_u) else { unreachable!() };
                let eng_one = rt.elab().m.st().lv.succ(crate::level::LevelStore::ZERO);
                rt.elab().m.set_level_assignment(eng_u_id, Some(eng_one));
                let eng_sort = rt.elab().m.st().sort(eng_u);
                let eng_sort_handle = boundary::lean_expr(&mut rt.host, eng_sort);
                let bound_u_name = handles::level_name(&mut rt.host, eng_u_id);
                let bound_sort = mk_sort(rt, mk_level_mvar(bound_u_name)).unwrap();

                let id_lean = Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::id_(
                    stx.clone(), id_name.clone(), false, lctx.clone(), Obj::some(sort_u_lean.clone()),
                ));
                let id_eng = Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::id_(
                    stx.clone(), id_name.clone(), false, lctx.clone(), Obj::some(eng_sort_handle),
                ));
                let id_bound = Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::id_(
                    stx.clone(), id_name.clone(), false, lctx.clone(), Obj::some(bound_sort),
                ));
                let dot_ti = Obj::<lean::TermInfo>::new(
                    Obj::<lean::ElabInfo>::new(n_elab.clone(), stx.clone()),
                    lctx.clone(), Obj::none(), sort_u_lean.clone(), false, true,
                );
                let dot_info = Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::dot(
                    dot_ti, Obj::some(sort_u_lean.clone()),
                ));
                let dot_id_info = Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::dot_id(
                    stx.clone(), id_name.clone(), lctx.clone(), Obj::some(sort_u_lean.clone()),
                ));
                let term_info = Obj::<lean::Info>::of_term_info(Obj::<lean::TermInfo>::new(
                    Obj::<lean::ElabInfo>::new(n_elab, stx),
                    lctx, Obj::some(sort_u_lean.clone()), sort_u_lean.clone(), false, true,
                ));

                let empty_pa = state::pa_from_vec(Vec::new());
                let kids = state::pa_from_vec(vec![
                    Obj::<lean::InfoTree>::node(id_lean, empty_pa.clone()),
                    Obj::<lean::InfoTree>::node(id_eng, empty_pa.clone()),
                    Obj::<lean::InfoTree>::node(id_bound, empty_pa.clone()),
                    Obj::<lean::InfoTree>::node(dot_info, empty_pa.clone()),
                    Obj::<lean::InfoTree>::node(dot_id_info, empty_pa.clone()),
                    Obj::<lean::InfoTree>::node(term_info, empty_pa),
                ]);
                let dummy_root = Obj::<lean::Info>::of_command_info(Obj::<lean::ElabInfo>::new(
                    Obj::<lean::Name>::anonymous_impl(), Obj::<lean::Syntax>::missing(),
                ));
                let inner_tree = Obj::<lean::InfoTree>::node(dummy_root, kids);
                let opts = super::super::options::caller(rt).unwrap();
                let file_map = file_map_obj(rt).unwrap();
                let ngen = Obj::<lean::NameGenerator>::new(Obj::<lean::Name>::of_str("_test"), Obj::small(1));
                let cmd_ctx = Obj::<lean::PartialContextInfo>::command_ctx(Obj::<lean::CommandContextInfo>::new(
                    Obj::scalar(0), Obj::none(), file_map, live_mctx,
                    opts, Obj::<lean::Name>::anonymous_impl(), Obj::list_of(std::iter::empty()), ngen,
                ));
                let tree = Obj::<lean::InfoTree>::context(cmd_ctx, inner_tree);

                let uniq = Obj::<lean::Name>::of_str("_uniq");
                let conv = Box::new(Conv::new(
                    [uniq.clone(), uniq.clone(), uniq.clone(), Obj::<lean::Name>::of_str("_ngen")],
                    [1000, 2000, 3000], Obj::scalar(0), Some(empty_m), None, false, false,
                ));
                rt.host.info_conv = Some(conv);
                let frozen = freeze_info_tree_in(rt, None, tree.borrow()).unwrap();
                let conv = rt.host.info_conv.take().unwrap();

                let lean::InfoTreeView::Context(ctx_v) = frozen.borrow().view() else { panic!("expected Context") };
                let lean::InfoTreeView::Node(root_v) = ctx_v.t().view() else { panic!("expected Node") };
                let mut child_trees = Vec::new();
                state::pa_elems(root_v.children(), &mut child_trees);
                assert_eq!(child_trees.len(), 6);

                // Child 0: CompletionInfo.id keeps Lean-only Sort.{?_uniq.42} uninstantiated.
                let lean::InfoTreeView::Node(n0) = child_trees[0].view() else { panic!() };
                let lean::InfoView::OfCompletionInfo(c0) = n0.i().view() else { panic!() };
                let lean::CompletionInfoView::Id(id0) = c0.i().view() else { panic!() };
                let exp0 = id0.expected_type().get().expect("id expectedType?");
                assert!(obj_eq(exp0.erase(), sort_u_lean.borrow().erase()),
                    "CompletionInfo.id expectedType? must stay uninstantiated");

                // Child 1 & 2: CompletionInfo.id materializes external K_EXPR and bound LMVar without instantiating.
                let expected_eng_name = lean_rt::name::mk_num(uniq, 3000);
                let expected_eng_sort = mk_sort(rt, mk_level_mvar(expected_eng_name)).unwrap();
                for idx in [1usize, 2usize] {
                    let lean::InfoTreeView::Node(n) = child_trees[idx].view() else { panic!() };
                    let lean::InfoView::OfCompletionInfo(c) = n.i().view() else { panic!() };
                    let lean::CompletionInfoView::Id(id) = c.i().view() else { panic!() };
                    let exp = id.expected_type().get().expect("id eng/bound expectedType?");
                    assert!(obj_eq(exp.erase(), expected_eng_sort.borrow().erase()),
                        "CompletionInfo.id child {idx} must keep its recorded level mvar");
                }
                assert_eq!(conv.lmvars, vec![0], "engine level mvar must be recorded for trees_mctx");

                // Child 3: CompletionInfo.dot instantiates termInfo.expr, keeps .dot expectedType? raw.
                let lean::InfoTreeView::Node(n3) = child_trees[3].view() else { panic!() };
                let lean::InfoView::OfCompletionInfo(c3) = n3.i().view() else { panic!() };
                let lean::CompletionInfoView::Dot(d3) = c3.i().view() else { panic!() };
                assert!(obj_eq(d3.term_info().expr().erase(), sort_one.borrow().erase()),
                    "CompletionInfo.dot termInfo.expr must still instantiate mctx");
                let exp3 = d3.expected_type().get().expect("dot expectedType?");
                assert!(obj_eq(exp3.erase(), sort_u_lean.borrow().erase()),
                    "CompletionInfo.dot expectedType? must stay uninstantiated");

                // Child 4: CompletionInfo.dotId still instantiates expectedType? for LSP dot-id completion.
                let lean::InfoTreeView::Node(n4) = child_trees[4].view() else { panic!() };
                let lean::InfoView::OfCompletionInfo(c4) = n4.i().view() else { panic!() };
                let lean::CompletionInfoView::DotId(d4) = c4.i().view() else { panic!() };
                let exp4 = d4.expected_type().get().expect("dotId expectedType?");
                assert!(obj_eq(exp4.erase(), sort_one.borrow().erase()),
                    "CompletionInfo.dotId expectedType? must instantiate mctx");

                // Child 5: TermInfo still instantiates both expr and expectedType? for formatting/synthetic completion.
                let lean::InfoTreeView::Node(n5) = child_trees[5].view() else { panic!() };
                let lean::InfoView::OfTermInfo(t5) = n5.i().view() else { panic!() };
                assert!(obj_eq(t5.i().expr().erase(), sort_one.borrow().erase()),
                    "TermInfo.expr must instantiate mctx");
                let exp5 = t5.i().expected_type().get().expect("TermInfo expectedType?");
                assert!(obj_eq(exp5.erase(), sort_one.borrow().erase()),
                    "TermInfo.expectedType? must instantiate mctx");
            });
        }).unwrap().join().unwrap();
    }
}
