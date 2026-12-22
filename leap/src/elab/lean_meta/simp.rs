//! Lean's `Simp.mainCore` on the native simp. The simp context Lean code hands it maps onto a native one: its
//! simp sets are the extensions' states with theorems added and erased, found by comparing persistent maps with
//! the sets' states (shared subtrees skipped by identity); the simprocs and the discharger of `Simp.mkMethods`
//! that the native simp does not implement are Lean functions it calls back. A context that does not map (other
//! methods, a configuration the native simp lacks) runs from IR, and the run log counts why.
use crate::elab::lean_meta::lend::Lend as _;
use super::handles::to_expr;
use super::syntax::native_name_ref;
use super::{MetaHost, boundary, env, state};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::simp::{SRes, SimpCfg, SimpCtx, Step};
use crate::meta::discr::Key;
use crate::name::Name;
use lean_rt::interp::{R, Rt, trap};
use lean_rt::name::NameRef;
use lean_rt::obj::*;
use rustc_hash::FxHashMap;
use std::rc::Rc;
use std::hash::{Hash, Hasher};
use super::phm::{phm_all, phm_diff, phm_empty, phm_extension, phm_find};
use lean_rt::view::{Array, IoResult, Nat, Opt, Prod, StRef};
use lean_rt::typed::Erased;
use lean_rt::views::{self as lean, DiscrKeyView, DiscrTree, DiscrTrie, LiteralView, PhmNode, SimpOriginView, TreeImplView};

type H<C> = MetaHost<C>;

pub(super) mod trie;

pub(crate) type CongrView = Rc<FxHashMap<Name, Rc<[crate::info::CongrThm]>>>;

fn congr_view<C: Core>(rt: &mut Rt<H<C>>, state: Obj<CongrTheorems>) -> R<CongrView> {
    // Persistent values belong to their image, so this cache can retain only reference-counted states.
    let cacheable = !state.borrow().is_scalar() && !state.borrow().is_persistent();
    if cacheable && let Some((source, view)) = &rt.host.simp_congr_cache && source.borrow().addr() == state.borrow().addr() {
        return Ok(view.clone());
    }
    let entries = lean_rt::calls::simp_congr_entries(rt, state.borrow())?;
    let entries = entries.borrow();
    let to_u32 = |n: Ref<'_, Nat>| n.to_machine::<u32>().unwrap_or(u32::MAX);
    let mut view = FxHashMap::default();
    for pair in entries.iter() {
        let head = super::syntax::native_name_ref(&mut rt.host, pair.fst());
        let theorems: Vec<_> = pair.snd().iter().map(|thm| {
            let name = super::syntax::native_name_ref(&mut rt.host, thm.theorem_name());
            crate::info::CongrThm { name, hyps: thm.hypotheses_pos().iter().map(to_u32).collect(), prio: to_u32(thm.priority()) }
        }).collect();
        view.insert(head, Rc::from(theorems));
    }
    let view = Rc::new(view);
    if cacheable {
        rt.host.simp_congr_cache = Some((state, view.clone()));
    }
    Ok(view)
}

/// Lean's `SimpCongrTheorems`' map.
pub(super) type CongrTheorems = lean::SMap<lean::Name, lean_rt::view::List<lean::MetaSimpCongrTheorem>>;

/// A Lean function a native simp run calls (a closure, one reference held). It runs in the run's `LeanEnv`, or, for
/// a native simp tactic's run, in a context made for each call with the run's configuration.
pub struct LeanFn {
    f: Obj,
}

/// The `SimpM` and `MetaM` context of the `mainCore` call a native simp run stands for, where its Lean functions run.
#[derive(Clone)]
pub struct LeanEnv {
    run: Rc<SimpEnv>,
    /// Prefix of native local theorems already present in the caller's context.
    initial_locals: usize,
}

/// A native run's theorems as Lean's `SimpTheoremsArray`s for the Lean code it calls back: its simp sets before its
/// local changes, and with the overlay of its local theorems and erasures at `version` (`SimpCtx::overlay_version`).
#[derive(Clone)]
pub struct LeanThms {
    sets: Vec<Name>,
    base: Option<Name>,
    thms: Obj<Array<lean::MetaSimpTheorems>>,
    version: u32,
    full: Obj<Array<lean::MetaSimpTheorems>>,
}

/// A `SimpM` and `MetaM` context: methods, `Simp.Context`, `Simp.State` reference, `Meta.Context`, `Meta.State`
/// reference, `Core.Context`, `Core.State` reference (references held). Its callbacks' metavariable contexts are a
/// run of the synchronization (`state::run_entered`), by its address (`SimpEnv::id`).
/// How one of `Simp.Methods`'s four procedure slots (`pre`, `post`, `dpre`, `dpost`) runs in native `simp`.
#[derive(Clone, Default)]
pub enum LeanMethod {
    /// Lean's `*Default` over the run's simprocs array: runs natively.
    #[default]
    Default,
    /// Proven side-effect-free `return .continue`: zero-cost no-op.
    NoOp,
    /// Proven side-effect-free `return .done { expr := e }` / `return .done e`.
    DoneSame,
    /// Arbitrary Lean `Simproc` / `DSimproc` closure invoked as a callback.
    Custom(Rc<LeanFn>),
}

struct SimpEnv {
    /// `Simp.MethodsRef`.
    methods: Obj,
    sctx: Obj<lean::MetaSimpContext>,
    sref: Obj<StRef<lean::MetaSimpState>>,
    meta_ctx: Obj<lean::MetaContext>,
    ms_ref: Obj<StRef<lean::MetaState>>,
    core_ctx: Obj<lean::CoreContext>,
    cs_ref: Obj<StRef<lean::CoreState>>,
    /// Cached `Meta.Context` with `lctx`/`local_instances` populated for the last native `Ctx`.
    last_meta_ctx: std::cell::RefCell<Option<(crate::meta::Ctx, Obj<lean::MetaContext>)>>,
}

impl SimpEnv {
    fn id(self: &Rc<Self>) -> usize {
        Rc::as_ptr(self) as usize
    }
}


/// A native simp run whose Lean callback runs: the `Simp.Methods` the callback receives and the run's context, which
/// the run hands over while the callback runs. A callback that simplifies or discharges with those methods
/// (`Simp.simp`, `Simp.dsimp`, `Simp.Methods.pre`/`post`/`discharge?`) continues this run in that context.
pub struct ActiveRun {
    /// The methods' address.
    methods: usize,
    /// The `Simp.State` ref and `Simp.Context` theorems/config addresses handed to the callback.
    sref: usize,
    simp_theorems: usize,
    config: usize,
    /// Local context when the callback entered Lean; nested `Simp.simp`/`Simp.dsimp` under a changed
    /// local context (e.g. `withExistingLocalDecls` / `Simp.withNewLemmas`) isolates caches.
    lctx: crate::meta::Ctx,
    ctx: SimpCtx,
}

/// A discharger written in Lean.
#[derive(Clone)]
pub struct LeanDisch(Rc<LeanFn>);

/// A simproc (or `dsimproc`) of a `Simprocs` table, with the keys it is indexed by; a native one (`native`) runs
/// natively, not from its Lean code.
#[derive(Clone)]
pub struct LeanSimproc {
    pub name: Name,
    pub post: bool,
    pub dsimp: bool,
    pub native: bool,
    /// Whether this entry came from a forced `DiscrTree.Trie.node` rather than `.suffix` in Lean 4.37.
    pub forced: bool,
    pub grind: Option<crate::elab::simp_grind::GrindSimproc>,
    pub keys: Vec<Key>,
    pub h: Rc<LeanFn>,
}

/// Why `mainCore` calls ran from IR, and how many ran on the native simp.
#[derive(Default)]
pub struct Counts {
    /// Calls and instructions (those of callbacks included), and the instructions mapping took.
    pub native: (u64, u64),
    pub mapping: u64,
    /// Callbacks: calls, instructions before (the contexts), in Lean code, after (synchronization).
    pub callbacks: (u64, u64, u64, u64),
    pub fallback: FxHashMap<String, (u64, u64)>,
}

/// Lean's `BEq Origin`: declarations by name and direction, the others by key.
pub(super) fn origin_eq(a: Ref<'_, lean::SimpOrigin>, b: Ref<'_, lean::SimpOrigin>) -> bool {
    match (a.view(), b.view()) {
        (SimpOriginView::Decl(x), SimpOriginView::Decl(y)) => x.decl_name().eq(y.decl_name()) && x.inv() == y.inv(),
        (SimpOriginView::Fvar(x), SimpOriginView::Fvar(y)) => x.fvar_id().eq(y.fvar_id()),
        (SimpOriginView::Stx(x), SimpOriginView::Stx(y)) => x.id_().eq(y.id_()),
        (SimpOriginView::Other(x), SimpOriginView::Other(y)) => x.name().eq(y.name()),
        _ => false,
    }
}

/// `DiscrTree.Key` equality.
fn key_eq(a: Ref<'_, lean::DiscrKey>, b: Ref<'_, lean::DiscrKey>) -> bool {
    use DiscrKeyView as K;
    match (a.view(), b.view()) {
        (K::Star, K::Star) | (K::Other, K::Other) | (K::Arrow, K::Arrow) => true,
        (K::Lit(x), K::Lit(y)) => lit_eq(x.field0(), y.field0()),
        (K::Fvar(x), K::Fvar(y)) => x.field0().eq(y.field0()) && x.field1().eq(y.field1()),
        (K::Const(x), K::Const(y)) => x.field0().eq(y.field0()) && x.field1().eq(y.field1()),
        (K::Proj(x), K::Proj(y)) => x.field0().eq(y.field0()) && x.field1().eq(y.field1()) && x.field2().eq(y.field2()),
        _ => false,
    }
}

fn lit_eq(a: Ref<'_, lean::Literal>, b: Ref<'_, lean::Literal>) -> bool {
    match (a.view(), b.view()) {
        (LiteralView::NatVal(x), LiteralView::NatVal(y)) => x.val().eq(y.val()),
        (LiteralView::StrVal(x), LiteralView::StrVal(y)) => x.val().bytes() == y.val().bytes(),
        _ => false,
    }
}

/// Borrowed discrimination-tree keys, with the same equality as the Lean-object comparison.
#[derive(Clone, Copy)]
struct TreeKey<'a>(Ref<'a, lean::DiscrKey>);

impl PartialEq for TreeKey<'_> {
    fn eq(&self, other: &Self) -> bool { key_eq(self.0, other.0) }
}
impl Eq for TreeKey<'_> {}
impl Hash for TreeKey<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        use DiscrKeyView as K;
        let nat = |n: Ref<'_, Nat>| n.to_machine::<u64>();
        match self.0.view() {
            K::Star => 0u8.hash(state),
            K::Other => 1u8.hash(state),
            K::Arrow => 5u8.hash(state),
            K::Lit(x) => {
                2u8.hash(state);
                match x.field0().view() {
                    LiteralView::NatVal(n) => nat(n.val()).hash(state),
                    LiteralView::StrVal(t) => t.val().bytes().hash(state),
                }
            }
            K::Fvar(x) => { 3u8.hash(state); lean_rt::name::hash(x.field0()).hash(state); nat(x.field1()).hash(state); }
            K::Const(x) => { 4u8.hash(state); lean_rt::name::hash(x.field0()).hash(state); nat(x.field1()).hash(state); }
            K::Proj(x) => {
                6u8.hash(state);
                lean_rt::name::hash(x.field0()).hash(state);
                nat(x.field1()).hash(state);
                nat(x.field2()).hash(state);
            }
        }
    }
}


/// Unpack `DiscrTrie` one step to `Chain` or `Node` (forcing `Lazy` thunks and unfolding one key of `Suffix`).
fn unpack_trie_step<C: Core, T: lean_rt::verified::Shape + 'static>(
    mut rt: Option<&mut Rt<H<C>>>,
    mut node: Obj<DiscrTrie<T>>,
) -> R<Obj<DiscrTrie<T>>> {
    loop {
        match node.borrow().try_concrete().expect("a concrete trie node") {
            lean_rt::containers::ConcreteDiscrTrie::Chain { .. }
            | lean_rt::containers::ConcreteDiscrTrie::Node { .. } => return Ok(node),
            lean_rt::containers::ConcreteDiscrTrie::Lazy { t: thunk } => {
                let rt = rt.as_deref_mut().expect("runtime to force lazy trie");
                node = lean_rt::prims::sys::thunk_force(rt, thunk)?
                    .downcast::<DiscrTrie<T>>()
                    .map_err(lean_rt::interp::Trap)?;
            }
            lean_rt::containers::ConcreteDiscrTrie::Suffix { keys, i, v } => {
                let idx = i.to_machine::<usize>().unwrap_or(usize::MAX);
                return Ok(if idx < keys.len() {
                    let k = keys.get(idx).unwrap().to_owned();
                    let rest = Obj::<DiscrTrie<T>>::suffix(
                        keys.to_owned(),
                        Obj::<Nat>::of_u64((idx + 1) as u64),
                        v.to_owned(),
                    );
                    Obj::<DiscrTrie<T>>::chain(k, rest)
                } else {
                    Obj::<DiscrTrie<T>>::node(Obj::array_of([v.to_owned()].into_iter()), Obj::empty())
                });
            }
        }
    }
}

/// The values a `DiscrTree` trie node `new` has that `old` lacks (by identity), children matched by key.
fn trie_added<C: Core, T: lean_rt::verified::Shape + 'static>(
    mut rt: Option<&mut Rt<H<C>>>,
    old: Option<Obj<DiscrTrie<T>>>,
    new: Obj<DiscrTrie<T>>,
    out: &mut Vec<Obj<T>>,
) -> R<()> {
    if old.as_ref().is_some_and(|o| o.borrow().same(new.borrow())) {
        return Ok(());
    }
    if old.is_none()
        && let Some(lean_rt::containers::ConcreteDiscrTrie::Suffix { v, .. }) = new.borrow().try_concrete()
    {
        out.push(v.to_owned());
        return Ok(());
    }
    let new = unpack_trie_step(rt.as_deref_mut(), new)?;
    let old = match old {
        Some(o) => Some(unpack_trie_step(rt.as_deref_mut(), o)?),
        None => None,
    };
    match new.borrow().try_concrete().expect("an unpacked trie node") {
        lean_rt::containers::ConcreteDiscrTrie::Chain { key: nkey, child: nchild } => {
            let nk = TreeKey(nkey);
            let old_child = old.as_ref().and_then(|o| match o.borrow().try_concrete().expect("an unpacked trie node") {
                lean_rt::containers::ConcreteDiscrTrie::Chain { key: okey, child: ochild } => (TreeKey(okey) == nk).then(|| ochild.to_owned()),
                lean_rt::containers::ConcreteDiscrTrie::Node { children: ocs, .. } => ocs.iter().find(|c| TreeKey(c.fst()) == nk).map(|c| c.snd().to_owned()),
                _ => unreachable!("unpack_trie_step yields chain or node"),
            });
            trie_added(rt.as_deref_mut(), old_child, nchild.to_owned(), out)?;
        }
        lean_rt::containers::ConcreteDiscrTrie::Node { vs, children: cs } => {
            let ovs = old.as_ref().and_then(|o| match o.borrow().try_concrete().expect("an unpacked trie node") {
                lean_rt::containers::ConcreteDiscrTrie::Node { vs, .. } => Some(vs),
                lean_rt::containers::ConcreteDiscrTrie::Chain { .. } => None,
                _ => unreachable!("unpack_trie_step yields chain or node"),
            });
            if !ovs.is_some_and(|o| o.same(vs)) {
                for v in vs.iter() {
                    if !ovs.is_some_and(|ovs| ovs.iter().any(|w| w.same(v))) {
                        out.push(v.to_owned());
                    }
                }
            }
            if cs.is_empty() { return Ok(()); }
            match old.as_ref().map(|o| o.borrow().try_concrete().expect("an unpacked trie node")) {
                Some(lean_rt::containers::ConcreteDiscrTrie::Chain { key: okey, child: ochild }) => {
                    let ok = TreeKey(okey);
                    for c in cs.iter() {
                        let oc_match = (TreeKey(c.fst()) == ok).then(|| ochild.to_owned());
                        trie_added(rt.as_deref_mut(), oc_match, c.snd().to_owned(), out)?;
                    }
                }
                Some(lean_rt::containers::ConcreteDiscrTrie::Node { children: ocs, .. }) => {
                    let mut old_children = FxHashMap::default();
                    for child in ocs.iter() {
                        old_children.entry(TreeKey(child.fst())).or_insert(child.snd());
                    }
                    for c in cs.iter() {
                        let oc = old_children.get(&TreeKey(c.fst())).map(|x| (*x).to_owned());
                        trie_added(rt.as_deref_mut(), oc, c.snd().to_owned(), out)?;
                    }
                }
                None => {
                    for c in cs.iter() {
                        trie_added(rt.as_deref_mut(), None, c.snd().to_owned(), out)?;
                    }
                }
                _ => unreachable!("unpack_trie_step yields chain or node"),
            }
        }
        _ => unreachable!("unpack_trie_step yields chain or node"),
    }
    Ok(())
}

/// The values a `DiscrTree` (its root map) has that `old` lacks.
fn discr_added<C: Core>(rt: &mut Rt<H<C>>, old: Option<Ref<'_, DiscrTree<lean::MetaSimpTheorem>>>, new: Ref<'_, DiscrTree<lean::MetaSimpTheorem>>, out: &mut Vec<Obj<lean::MetaSimpTheorem>>) -> R<()> {
    let mut ch = Vec::new();
    let mut removed = false;
    phm_diff(old, new, &key_eq, &mut ch, &mut removed);
    for (_, t, ot) in ch {
        let fast = trie::lazy::added_by(rt, ot, t)?;
        if let Some(added) = &fast && !trie::lazy::check_mode(rt) {
            out.extend(added.iter().map(|v| (*v).to_owned()));
            continue;
        }
        let t = trie::lazy::resolved(rt, t)?.to_owned();
        let ot = match ot { Some(ot) => Some(trie::lazy::resolved(rt, ot)?.to_owned()), None => None };
        let from = out.len();
        trie_added(Some(rt), ot, t, out)?;
        if let Some(added) = fast
            && (added.len() != out.len() - from || added.iter().zip(&out[from..]).any(|(a, b)| !a.same(b.borrow())))
        {
            return trap(format!("the lazy subtree diff found {} theorems where the built subtrees give {}", added.len(), out.len() - from));
        }
    }
    Ok(())
}

/// The keys of a `Std.TreeSet`.
fn tree_keys<'a, K, V>(t: Ref<'a, lean::TreeImpl<K, V>>, out: &mut Vec<Ref<'a, K>>) {
    if let TreeImplView::Inner(x) = t.view() {
        tree_keys(x.l(), out);
        out.push(x.k());
        tree_keys(x.r(), out);
    }
}

/// The entries of a `Std.HashMap`.
pub(super) fn hashmap_entries<'a, K, V>(m: Ref<'a, lean::HashMapRaw<K, V>>) -> Vec<(Ref<'a, K>, Ref<'a, V>)> {
    let mut v = Vec::new();
    for mut l in m.buckets().iter() {
        while let lean::AssocListView::Cons(x) = l.view() {
            v.push((x.key(), x.value()));
            l = x.tail();
        }
    }
    v
}

/// The state `σ` of a `ScopedEnvExtension` in `env`, when built: `PersistentEnvExtensionState.state` is the
/// `StateStack`, whose first `State` holds it.
fn scoped_state<C: Core, A: lean_rt::verified::Shape + lean_rt::obj::Erasable, B: lean_rt::verified::Shape + lean_rt::obj::Erasable, S: lean_rt::verified::Shape + lean_rt::obj::Erasable>(rt: &mut Rt<H<C>>, sext: Ref<'_, lean::ScopedEnvExtension<A, B, S>>, env: Ref<'_>) -> R<Option<Obj<S>>> {
    let ext = sext.ext().to_env_extension();
    let Some(ps) = env::built_state(rt, ext.erase(), super::env::Env::of(env)?)? else { return Ok(None) };
    let ps: Ref<'_, lean::PersistentEnvExtensionState<lean::ScopedEntry<A>, lean::ScopedStateStack<A, B, S>>> =
        ps.ref_handle().downcast().map_err(lean_rt::interp::Trap)?;
    Ok(ps.state().state_stack().uncons().map(|(top, _)| top.state().to_owned()))
}

/// The scoped extensions by name an `IO.Ref (Std.HashMap Name ScopedEnvExtension)` holds (`simpExtensionMapRef`,
/// `Simp.simprocExtensionMapRef`), of states `S`.
type ExtensionMapRef<A, B, S> = Obj<StRef<lean::HashMapRaw<lean::Name, lean::ScopedEnvExtension<A, B, S>>>>;

/// The registered names and built states of the extensions in the extension map `map`.
type Bases<S> = Vec<(Obj<lean::Name>, Obj<S>)>;

/// The built states of the extensions in the extension map `map`.
fn bases<C: Core, A: lean_rt::verified::Shape + lean_rt::obj::Erasable, B: lean_rt::verified::Shape + lean_rt::obj::Erasable, S: lean_rt::verified::Shape + lean_rt::obj::Erasable>(rt: &mut Rt<H<C>>, map: ExtensionMapRef<A, B, S>, env: Ref<'_>) -> R<(Bases<S>, Vec<(usize, Option<usize>)>)> {
    let m = map.borrow().get_owned();
    let mut v = Vec::new();
    let mut watched = Vec::new();
    for (n, ext) in hashmap_entries(m.borrow()) {
        let idx = env::persistent_ext_idx(ext.ext().erase());
        if let Some(s) = scoped_state(rt, ext, env)? {
            v.push((n.to_owned(), s));
        }
        watched.push((idx, env::built_state_snapshot(rt, idx, env)?));
    }
    Ok((v, watched))
}

/// The built states of all simp sets exported to native indices (`Leap.simpSets`), including `grind` and `norm_cast`.
fn simp_bases<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>) -> R<(Bases<lean::MetaSimpTheorems>, Vec<(usize, Option<usize>)>)> {
    let sets = lean_rt::calls::simp_sets(rt, Erased)?;
    let sets = super::io_value(rt, sets, "Leap.simpSets")?;
    let mut v = Vec::new();
    let mut watched = Vec::new();
    for pair in sets.borrow().iter() {
        let ext = pair.snd();
        let idx = env::persistent_ext_idx(ext.ext().erase());
        if let Some(s) = scoped_state(rt, ext, env)? {
            v.push((pair.fst().to_owned(), s));
        }
        watched.push((idx, env::built_state_snapshot(rt, idx, env)?));
    }
    Ok((v, watched))
}

/// A set Lean builds from an extension's state: its names and erased names, keyed by `K`.
trait ErasingSet: Sized {
    type K;
    fn names(this: Ref<'_, Self>) -> Ref<'_, PhmNode<Self::K, Any>>;
    fn erased(this: Ref<'_, Self>) -> Ref<'_, PhmNode<Self::K, Any>>;
    fn key_eq(a: Ref<'_, Self::K>, b: Ref<'_, Self::K>) -> bool;
    fn is_erased(erased: Ref<'_, PhmNode<Self::K, Any>>, k: Ref<'_, Self::K>) -> bool;
    fn imported_compatible(_base: Ref<'_, Self>, _target: Ref<'_, Self>) -> bool { true }
    fn removed_diff_ok(_base: Ref<'_, Self>, _target: Ref<'_, Self>, _removable: &impl Fn(Ref<'_, Self::K>) -> bool, _limit: usize, _changes: &mut usize) -> bool { true }
}

fn no_import_table(s: Ref<'_, lean::SimpLemmaNames>) -> bool {
    s.imported().owned_keys().is_empty() && phm_empty(s.imported().foreign())
}

/// Whether a base without an index can be omitted from simplification. `SimpModuleSummary.addImported`
/// gives every module an owned-key array, including modules without any theorems in this set.
/// Check the keys themselves here, keeping the table identity check for matching overlays.
fn empty_simp_base(s: Ref<'_, lean::MetaSimpTheorems>) -> bool {
    let names = s.lemma_names();
    phm_empty(s.to_unfold())
        && phm_empty(s.erased())
        && phm_empty(s.pre())
        && phm_empty(s.post())
        && phm_empty(names.added())
        && phm_empty(names.imported().foreign())
        && names.imported().owned_keys().iter().all(|keys| keys.is_empty())
}

/// `SimpTheorems`: `lemmaNames` (`DeclKeyedMap`) and `erased`, by origin.
impl ErasingSet for lean::MetaSimpTheorems {
    type K = lean::SimpOrigin;
    fn names(this: Ref<'_, Self>) -> Ref<'_, PhmNode<Self::K, Any>> { this.lemma_names().added() }
    fn erased(this: Ref<'_, Self>) -> Ref<'_, PhmNode<Self::K, Any>> { this.erased() }
    fn key_eq(a: Ref<'_, Self::K>, b: Ref<'_, Self::K>) -> bool { origin_eq(a, b) }
    fn is_erased(erased: Ref<'_, PhmNode<Self::K, Any>>, k: Ref<'_, Self::K>) -> bool { trie::map::origin_in(erased, k) }
    fn imported_compatible(base: Ref<'_, Self>, target: Ref<'_, Self>) -> bool {
        // DeclKeyedMap.insert and erase preserve the imported table. Comparing only the overlays
        // lets an empty extension tie with the real base and reindex every import as a local theorem.
        let (b, t) = (base.lemma_names(), target.lemma_names());
        b.imported().same(t.imported()) || (no_import_table(t) && no_import_table(b))
    }
    fn removed_diff_ok(base: Ref<'_, Self>, target: Ref<'_, Self>, removable: &impl Fn(Ref<'_, Self::K>) -> bool, limit: usize, changes: &mut usize) -> bool {
        let (br, tr) = (base.lemma_names().removed(), target.lemma_names().removed());
        if br.same(tr) {
            return true;
        }
        // Every newly removed imported key in `tr` not in `br` must be erased in `target`.
        phm_extension(tr, br, &origin_eq, removable, limit, changes)
    }
}

/// `Simprocs`: `simprocNames` and `erased`, by name.
impl ErasingSet for lean::MetaSimpSimprocs {
    type K = lean::Name;
    fn names(this: Ref<'_, Self>) -> Ref<'_, PhmNode<Self::K, Any>> { this.simproc_names() }
    fn erased(this: Ref<'_, Self>) -> Ref<'_, PhmNode<Self::K, Any>> { this.erased() }
    fn key_eq(a: Ref<'_, Self::K>, b: Ref<'_, Self::K>) -> bool { a.eq(b) }
    fn is_erased(erased: Ref<'_, PhmNode<Self::K, Any>>, k: Ref<'_, Self::K>) -> bool {
        phm_find(erased, k.hash(), |g| Ok::<_, std::convert::Infallible>(g.eq(k))).unwrap().is_some()
    }
}

/// The base whose names need the fewest changes to reach `t`'s. A candidate must retain every name but those `t`
/// erased (`SimpTheorems.erase` and `Simprocs.erase` take an erased name out of the names they keep), and ties follow
/// the registry order, unless the state itself matches.
/// Number of non-null top-level `PhmNode::Entries` slots shared by pointer with `target`.
fn shared_root_slots<K, V>(base: Ref<'_, PhmNode<K, V>>, target: Ref<'_, PhmNode<K, V>>) -> usize {
    use lean::{PhmEntryView, PhmNodeView};
    if base.same(target) {
        return usize::MAX;
    }
    let (PhmNodeView::Entries(eb), PhmNodeView::Entries(et)) = (base.view(), target.view()) else { return 0 };
    if eb.es().len() != et.es().len() {
        return 0;
    }
    eb.es().iter().zip(et.es().iter())
        .filter(|&(a, b)| a.same(b) && !matches!(a.view(), PhmEntryView::Null))
        .count()
}

fn closest<S: ErasingSet>(bases: &[(Obj<lean::Name>, Obj<S>)], t: Ref<'_, S>) -> Option<usize> {
    if let Some(i) = bases.iter().position(|(_, b)| b.borrow().same(t)) {
        return Some(i);
    }
    let erased = S::erased(t);
    let removable = |k: Ref<'_, S::K>| S::is_erased(erased, k);
    let target = S::names(t);
    // Test candidates sharing the most top-level PHM subtrees with `target` first so the true base
    // establishes a small `limit` immediately instead of walking huge unrelated sets under `usize::MAX`.
    let mut order: smallvec::SmallVec<[(usize, usize); 32]> = bases.iter().enumerate()
        .map(|(i, (_, base))| (shared_root_slots(S::names(base.borrow()), target), i))
        .collect();
    order.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let mut best: Option<(usize, usize)> = None;
    for (_, i) in order {
        let limit = match best {
            None => usize::MAX,
            Some((best_i, best_changes)) => {
                if best_changes == 0 && i > best_i { continue; }
                if i < best_i { best_changes.saturating_add(1) } else { best_changes }
            }
        };
        let base = bases[i].1.borrow();
        if !S::imported_compatible(base, t) { continue; }
        let mut changes = 0;
        if !phm_extension(S::names(base), target, &S::key_eq, &removable, limit, &mut changes) { continue; }
        if !S::removed_diff_ok(base, t, &removable, limit, &mut changes) { continue; }
        let better = match best {
            None => true,
            Some((best_i, best_changes)) => changes < best_changes || (changes == best_changes && i < best_i),
        };
        if better {
            best = Some((i, changes));
            if changes == 0 && i == 0 { break; }
        }
    }
    best.map(|(i, _)| i)
}

/// What a `Simp.Context` and `Methods` map to, or why they do not.
struct Mapped {
    ctx: SimpCtx,
    /// The entries added to each leaf, in the incoming theorem tree's order.
    added: Vec<MappedThm>,
    /// The origins Lean's theorems erased. Erasure keeps a theorem in its tree, so the added theorems include erased
    /// ones: these are erased again once the theorems are added.
    erased: Vec<crate::elab::simp_stats::OriginId>,
    /// The Lean origins of the theorem terms, by key: what the run records when it uses them.
    term_origins: HeldOrigins,
}

/// `Expr.const`'s constructor tag.
const EXPR_CONST: u8 = 4;

enum MappedThm {
    Decl((Name, bool, bool, u32)),
    /// A declaration's preprocessed theorem, whose auxiliary constant needs fresh universe levels at each use.
    Aux(crate::elab::simp::LocalThm),
    /// A theorem with declaration origin whose stored proof and index are specific to this entry.
    Stored { proof: Obj<lean::Expr>, levels: Vec<Name>, post: bool, perm: bool, rfl: bool, backward_rfl: bool,
        name: Name, inv: bool, keys: Vec<Key>, prio: u32 },
    Term { proof: Obj<lean::Expr>, post: bool, key: Name, prio: u32 },
}

/// Lean `Simp.Origin`s by key.
struct HeldOrigins(Vec<(Name, Obj<lean::SimpOrigin>)>);

/// `Origin.key`'s name: a declaration's, a hypothesis's, a term's or another origin's.
fn origin_key(o: Ref<'_, lean::SimpOrigin>) -> Ref<'_, lean::Name> {
    match o.view() {
        SimpOriginView::Decl(x) => x.decl_name(),
        SimpOriginView::Fvar(x) => x.fvar_id(),
        SimpOriginView::Stx(x) => x.id_(),
        SimpOriginView::Other(x) => x.name(),
    }
}

fn unmapped<T>(why: &str) -> Result<T, String> {
    Err(why.to_string())
}

/// User options elaborated by Lean's `elabSimpConfig`, retained for simproc callbacks.
#[derive(Clone)]
pub struct LeanSimpOptions(Obj<lean::Options>);

fn read_config(c: Ref<'_, lean::MetaSimpConfig>) -> SimpCfg {
    let nat = |n: Ref<'_, Nat>| n.to_machine().unwrap_or(u32::MAX);
    SimpCfg {
        max_steps: nat(c.max_steps()),
        max_discharge_depth: nat(c.max_discharge_depth()),
        eta_struct: c.eta_struct(),
        max_suggestions: c.max_suggestions().get().map(nat),
        contextual: c.contextual(),
        memoize: c.memoize(),
        single_pass: c.single_pass(),
        zeta: c.zeta(),
        beta: c.beta(),
        eta: c.eta(),
        iota: c.iota(),
        proj: c.proj(),
        decide: c.decide(),
        arith: c.arith(),
        auto_unfold: c.auto_unfold(),
        dsimp: c.dsimp(),
        fail_if_unchanged: c.fail_if_unchanged(),
        ground: c.ground(),
        unfold_partial_app: c.unfold_partial_app(),
        zeta_delta: c.zeta_delta(),
        index: c.index_(),
        implicit_def_eq_proofs: c.implicit_def_eq_proofs(),
        zeta_unused: c.zeta_unused(),
        catch_runtime: c.catch_runtime(),
        zeta_have: c.zeta_have(),
        let_to_have: c.let_to_have(),
        congr_consts: c.congr_consts(),
        bit_vec_of_nat: c.bit_vec_of_nat(),
        warn_exponents: c.warn_exponents(),
        suggestions: c.suggestions(),
        locals: c.locals(),
        instances: c.instances(),
    }
}

fn lean_config(cfg: &SimpCfg) -> Obj<lean::MetaSimpConfig> {
    let nat = |n: u32| Obj::<Nat>::of_u64(n.into());
    let max_suggestions = cfg.max_suggestions.map_or_else(Obj::none, |n| Obj::some(nat(n)));
    Obj::<lean::MetaSimpConfig>::new(nat(cfg.max_steps), nat(cfg.max_discharge_depth), cfg.contextual, cfg.memoize, cfg.single_pass, cfg.zeta,
        cfg.beta, cfg.eta, cfg.eta_struct, cfg.iota, cfg.proj, cfg.decide, cfg.arith, cfg.auto_unfold, cfg.dsimp, cfg.fail_if_unchanged,
        cfg.ground, cfg.unfold_partial_app, cfg.zeta_delta, cfg.index, cfg.implicit_def_eq_proofs, cfg.zeta_unused, cfg.catch_runtime,
        cfg.zeta_have, cfg.let_to_have, cfg.congr_consts, cfg.bit_vec_of_nat, cfg.warn_exponents, cfg.suggestions, max_suggestions,
        cfg.locals, cfg.instances)
}

impl<C: Core> Elab<C> {
    pub(crate) fn lean_simp_fvar_name(&mut self, x: u32) -> Name {
        let local_name = self.m.local_name(self.m.lctx(), x);
        let Some(mut meta) = super::Meta::enter(self) else { return local_name };
        let host = &mut meta.rt.host;
        let name = super::handles::fvar_name(host, x);
        super::syntax::native_name_ref(host, name.borrow())
    }

    pub(in crate::elab) fn elab_simp_config(
        &mut self, stx: &crate::syntax::Syntax, goals: &[u32], kind: crate::elab::simp_args::SimpKind,
    ) -> crate::meta::R<(SimpCfg, Option<LeanSimpOptions>)> {
        use crate::elab::simp_args::SimpKind;
        use crate::meta::Ex;
        let mut cfg = SimpCfg { contextual: kind == SimpKind::SimpAll, ..Default::default() };
        let mut user = None;
        if stx.arg(0).nargs() != 0 {
            let roots: Vec<_> = goals.iter().map(|&g| self.m.st().mvar(g)).collect();
            let recover = self.tactic_recover;
            let kind: u8 = match kind { SimpKind::Simp => 0, SimpKind::SimpAll => 1, SimpKind::DSimp => 2 };
            let lctx = self.m.lctx();
            let mut meta = super::Meta::enter(self).ok_or_else(|| Ex::error("simp configuration requires the Lean meta layer"))?;
            let rt = &mut meta.rt;
            let result = super::messages::run_frame(rt, stx, lctx, &roots, |rt, spec| {
                let stx = super::syntax::to_lean_owned(&mut rt.host, stx);
                let goals = super::lean_goals(&mut rt.host, goals);
                lean_rt::calls::elab_simp_config(rt, spec, stx, goals, kind, recover, lean_rt::typed::Erased)
            });
            drop(meta);
            self.m.set_lctx(lctx);
            let value = result?;
            cfg = read_config(value.borrow().fst());
            user = Some(LeanSimpOptions(value.borrow().snd().to_owned()));
        }
        cfg.instances |= self.m.opts().dsimp_instances;
        if cfg.arith {
            let support = self.m.n("Nat.Internal.Linear.ExprCnstr.eq_of_toNormPoly_eq");
            cfg.arith = self.m.find(support).is_some();
        }
        Ok((cfg, user))
    }

    /// `norm_cast`'s configuration `stx` (its `optConfig`, with items) as Lean's `elabNormCastConfig` elaborates it on
    /// `goals`: the simp configuration its passes run with (`NormCastConfig.toConfig`).
    pub(in crate::elab) fn elab_norm_cast_config(&mut self, stx: &crate::syntax::Syntax, goals: &[u32]) -> crate::meta::R<SimpCfg> {
        use crate::meta::Ex;
        let roots: Vec<_> = goals.iter().map(|&g| self.m.st().mvar(g)).collect();
        let recover = self.tactic_recover;
        let lctx = self.m.lctx();
        let mut meta = super::Meta::enter(self).ok_or_else(|| Ex::error("norm_cast configuration requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let result = super::messages::run_frame(rt, stx, lctx, &roots, |rt, spec| {
            let stx = super::syntax::to_lean_owned(&mut rt.host, stx);
            let goals = super::lean_goals(&mut rt.host, goals);
            lean_rt::calls::elab_norm_cast_config(rt, spec, stx, goals, recover, lean_rt::typed::Erased)
        });
        drop(meta);
        self.m.set_lctx(lctx);
        let value = result?;
        Ok(read_config(value.borrow()))
    }
}

/// The closure's function name, when `c` is one with `fixed` arguments.
fn closure_of<C: Core>(rt: &Rt<H<C>>, c: Ref<'_>, fixed: usize) -> Option<String> {
    let c = c.closure().filter(|c| c.fixed() == fixed)?;
    Some(rt.name_of(c.fun_id()))
}

/// Cbv imports the complete simproc tree. Keep the keys that native simp
/// declines when selecting its own subset, including arbitrary natural literals.
pub(super) fn cbv_key<C: Core>(rt: &mut Rt<H<C>>, k: Ref<'_, lean::DiscrKey>) -> Result<Key, String> {
    match k.view() {
        DiscrKeyView::Fvar(x) => {
            let id = x.field0();
            let arity = x.field1().to_machine().ok_or("key arity")?;
            let var = match rt.host.hs.fvar_of.get(&NameRef(id)) {
                Some(&i) => i,
                None => {
                    let e = super::handles::undeclared_fvar(&mut rt.host, id);
                    rt.elab().m.fvar_id(e)
                }
            };
            return Ok(Key::FVar(rt.elab().m.st_ref().fvar_root(var), arity));
        }
        DiscrKeyView::Lit(x) => {
            if let LiteralView::NatVal(v) = x.field0().view() {
                if let Some(n) = v.val().to_machine() {
                    return Ok(Key::Lit(n));
                }
                let n = v.val().big().to_biguint().expect("a natural literal");
                let table = &mut *rt.elab().m.info_mut().big_lits;
                let next = table.len() as u32;
                return Ok(Key::BigLit(*table.entry(n).or_insert(next)));
            }
        }
        _ => {}
    }
    native_key(rt, k)
}

/// Lean's `DiscrTree.Key` as the native one.
fn native_key<C: Core>(rt: &mut Rt<H<C>>, k: Ref<'_, lean::DiscrKey>) -> Result<Key, String> {
    use DiscrKeyView as K;
    let n = |o: Ref<'_, Nat>| o.to_machine().ok_or("key arity".to_string());
    Ok(match k.view() {
        K::Star => Key::Star,
        K::Other => Key::Other,
        K::Arrow => Key::Arrow,
        K::Lit(x) => match x.field0().view() {
            LiteralView::StrVal(t) => Key::string(&mut rt.elab().m.st().names, t.val().as_str()),
            LiteralView::NatVal(v) => match v.val().to_machine() {
                Some(v) => Key::Lit(v),
                None => return unmapped("a key literal beyond u64"),
            },
        },
        K::Fvar(_) => return unmapped("a key of a free variable"),
        K::Const(x) => Key::Const(native_name_ref(&mut rt.host, x.field0()), n(x.field1())?),
        K::Proj(x) => Key::Proj(native_name_ref(&mut rt.host, x.field0()), n(x.field1())?, n(x.field2())?),
    })
}

/// The simprocs a native simp runs itself instead of calling Lean's back: `reduceIte` and `reduceDIte` (which
/// simplify the condition with Lean's simp, the native ones natively) and `reduceCtorEq`.
fn native_simproc(name: &str) -> bool {
    matches!(name, "reduceIte" | "reduceDIte" | "reduceCtorEq")
}

fn map<C: Core>(rt: &mut Rt<H<C>>, args: &MainCore<'_>, cfg: SimpCfg) -> Result<Mapped, String> {
    let (sctx, methods) = (args.ctx.borrow(), args.methods.borrow());
    let env = args.m.csref.with_value(rt, |st| st.env().to_owned());
    let tr = |t: lean_rt::interp::Trap| format!("meta layer: {}", t.0);
    let procs = [methods.pre(), methods.post(), methods.dpre(), methods.dpost()];
    let defaults = [
        "Lean.Meta.Simp.preDefault._boxed",
        "Lean.Meta.Simp.postDefault._boxed",
        "Lean.Meta.Simp.dpreDefault._boxed",
        "Lean.Meta.Simp.dpostDefault._boxed",
    ];
    let mut simprocs: Option<Ref<'_, Array<lean::MetaSimpSimprocs>>> = None;
    let mut mapped_methods: [LeanMethod; 4] = Default::default();
    let pre_default = rt.host.fns.simp_pre_default.expect("the meta layer's functions");
    for (idx, (&c, &def_name)) in procs.iter().zip(&defaults).enumerate() {
        if closure_of(rt, c, 1).as_deref() == Some(def_name) {
            let sp = if idx == 0 {
                c.closure().and_then(|cl| pre_default.fixed_arg::<0>(cl))
            } else {
                c.closure().and_then(|cl| cl.arg(0)).and_then(|a| a.downcast::<Array<lean::MetaSimpSimprocs>>().ok())
            };
            let Some(sp) = sp else {
                return unmapped("methods other than mkMethods'");
            };
            if let Some(prev) = simprocs && prev.addr() != sp.addr() {
                return unmapped("methods over different simprocs");
            }
            simprocs = Some(sp);
            mapped_methods[idx] = LeanMethod::Default;
        } else if let Some(cl) = c.closure().filter(|cl| cl.fixed() == 0) {
            let fid = cl.fun_id();
            let kind = if let Some(&k) = rt.host.simp_method_const_cache.get(&fid) {
                k
            } else {
                let k = rt.classify_simp_method(fid);
                if rt.host.simp_method_const_cache.len() < 4096 {
                    rt.host.simp_method_const_cache.insert(fid, k);
                }
                k
            };
            mapped_methods[idx] = match kind {
                lean_rt::interp::SimpMethodConst::ContinueNone => LeanMethod::NoOp,
                lean_rt::interp::SimpMethodConst::DoneResultSame if idx < 2 => LeanMethod::DoneSame,
                lean_rt::interp::SimpMethodConst::DoneExprSame if idx >= 2 => LeanMethod::DoneSame,
                _ => LeanMethod::Custom(Rc::new(LeanFn { f: c.to_owned().erase() })),
            };
        } else {
            mapped_methods[idx] = LeanMethod::Custom(Rc::new(LeanFn { f: c.to_owned().erase() }));
        }
    }
    let [lean_pre, lean_post, lean_dpre, lean_dpost] = mapped_methods;
    let mut ctx = SimpCtx::new(Vec::new(), cfg);
    ctx.lean_pre = lean_pre;
    ctx.lean_post = lean_post;
    ctx.lean_dpre = lean_dpre;
    ctx.lean_dpost = lean_dpost;
    // The native simprocs run only as the simprocs array has them: all with the default set, else the ones listed.
    ctx.simprocs = false;
    ctx.discharge_depth = sctx.discharge_depth();
    // Simp sets: the base set, theorems added (to the first set only, as the native simp has them) and erased,
    // declarations to unfold.
    let thms = sctx.simp_theorems();
    let simp_bases = if thms.is_empty() {
        Rc::new(Vec::new())
    } else {
        let map = lean_rt::calls::simp_extension_map_ref(rt).map_err(tr)?;
        let m_val = map.borrow().get_owned();
        let hit = if let Some((ce, cm, _, _, _)) = &rt.host.simp_bases_cache
            && ce.borrow().same(env.borrow())
            && cm.borrow().same(m_val.borrow().erase())
        {
            let (ce, cm, cs, cw, cb) = rt.host.simp_bases_cache.take().unwrap();
            let same = env::same_ext_states(rt, env.borrow(), &cs, &cw).map_err(tr)?;
            if same {
                let cs = env::built_state_stamp(rt, env.borrow()).map_err(tr)?;
                let out = cb.clone();
                rt.host.simp_bases_cache = Some((ce, cm, cs, cw, cb));
                Some(out)
            } else {
                None
            }
        } else {
            None
        };
        if let Some(cb) = hit {
            cb
        } else {
            let (built, watched) = simp_bases(rt, env.borrow()).map_err(tr)?;
            let built = Rc::new(built);
            let stamp = env::built_state_stamp(rt, env.borrow()).map_err(tr)?;
            rt.host.simp_bases_cache = Some((env.clone(), m_val.erase(), stamp, watched, built.clone()));
            rt.host.simp_closest_cache.clear();
            built
        }
    };
    let (mut entries, mut erased_ids) = (Vec::new(), Vec::new());
    let mut decls = rustc_hash::FxHashSet::default();
    let mut term_origins = HeldOrigins(Vec::new());
    for (i, t) in thms.iter().enumerate() {
        let base = if let Some((_, cached)) = rt.host.simp_closest_cache.get(&t.addr()) {
            *cached
        } else {
            let found = closest(&simp_bases, t);
            if rt.host.simp_closest_cache.len() >= 64 {
                rt.host.simp_closest_cache.clear();
            }
            rt.host.simp_closest_cache.insert(t.addr(), (t.to_owned(), found));
            found
        };
        // SAFETY: a base of the simp extensions is a `SimpTheorems`.
        let b = base.map(|j| simp_bases[j].1.borrow());
        if let (Some(j), Some(state)) = (base, b) {
            let n = native_name_ref(&mut rt.host, simp_bases[j].0.borrow());
            // A set without theorems or declarations to unfold has no native index (the export has no entries).
            if rt.elab().m.simp_set(n).is_some() {
                // The first theorem set (`thmsArray[0]`) holds the context's erasures.
                if i == 0 {
                    ctx.base = Some(n);
                }
                ctx.sets.push(n);
                // Its declarations to unfold (`SimpTheorems.toUnfold`), as the native simp's own contexts take them.
                rt.elab().add_set_state(&mut ctx, n);
                // `Leap.localSimpRecords` omits `SimpUnfold` when `SimpUnfoldThms` is present for the same declaration;
                // mirror any such local `unfold_thms` key that is actually in Lean's `t.to_unfold()`.
                let candidates: Vec<(Name, u64)> = {
                    let m = &rt.elab().m;
                    let names = &m.st_ref().names;
                    m.info().simp_data.get(&n)
                        .map(|s| {
                            s.unfold_thms.keys().copied()
                                .filter(|u| !ctx.unfold.contains(u))
                                .map(|u| (u, names.lean_hash(u)))
                                .collect()
                        })
                        .unwrap_or_default()
                };
                if !candidates.is_empty() {
                    let to_unfold = t.to_unfold();
                    for (u, h) in candidates {
                        if phm_find(to_unfold, h, |k: Ref<'_, lean::Name>| Ok::<_, ()>(native_name_ref(&mut rt.host, k) == u)).unwrap_or(None).is_some() {
                            ctx.unfold.insert(u);
                        }
                    }
                }
            } else if !empty_simp_base(state) {
                return Err(format!("simp set {} with no native index", rt.elab().m.st_ref().names.display(n)));
            }
        }
        let mut added = Vec::new();
        discr_added(rt, b.map(|b| b.pre()), t.pre(), &mut added).map_err(|e| format!("{e:?}"))?;
        discr_added(rt, b.map(|b| b.post()), t.post(), &mut added).map_err(|e| format!("{e:?}"))?;
        if !added.is_empty() && i > 0 {
            return unmapped("theorems added to a later simp set");
        }
        for th in added {
            let th = th.borrow();
            let (post, origin, lps, proof) = (th.post(), th.origin(), th.level_params(), th.proof());
            let Some(prio) = th.priority().to_machine() else {
                return unmapped("a theorem priority beyond u32");
            };
            let keys = |rt: &mut Rt<H<C>>| th.keys().iter().map(|k| native_key(rt, k)).collect::<Result<Vec<_>, _>>();
            // A proof that is a constant (not a host handle): its name.
            let proof_const = (proof.erase().obj_tag() == EXPR_CONST as usize && !proof.is_external())
                .then(|| proof.erase().field(0).downcast::<lean::Name>().expect("a constant's name"));
            match origin.view() {
                SimpOriginView::Decl(d) => {
                    let n = native_name_ref(&mut rt.host, d.decl_name());
                    let inv = d.inv() != 0;
                    let constant = proof_const.map(|c| native_name_ref(&mut rt.host, c));
                    if constant == Some(n) {
                        if decls.insert((n, inv, post)) {
                            entries.push(MappedThm::Decl((n, inv, post, prio)));
                        }
                    } else if let Some(aux) = constant {
                        let keys = keys(rt)?;
                        let origin = crate::elab::simp_stats::Origin::Decl { name: n, post, inv };
                        let proof = crate::elab::simp::LocalProof::Const(aux);
                        entries.push(MappedThm::Aux(crate::elab::simp::LocalThm { proof, post, perm: th.perm(), rfl: th.rfl(), backward_rfl: false, origin, keys, prio }));
                    } else {
                        let keys = keys(rt)?;
                        let levels = lps.iter().map(|l| native_name_ref(&mut rt.host, l)).collect();
                        entries.push(MappedThm::Stored { proof: proof.to_owned(), levels, post, perm: th.perm(), rfl: th.rfl(),
                            backward_rfl: th.backward_rfl(), name: n, inv, keys, prio });
                    }
                }
                _ => {
                    if !lps.is_empty() {
                        return unmapped("a theorem term with universe parameters");
                    }
                    let key = native_name_ref(&mut rt.host, origin_key(origin));
                    entries.push(MappedThm::Term { proof: proof.to_owned(), post, key, prio });
                    if !term_origins.0.iter().any(|(k, _)| *k == key) {
                        term_origins.0.push((key, origin.to_owned()));
                    }
                }
            }
        }
        let mut erased = Vec::new();
        let mut removed = false;
        phm_diff(b.map(|b| b.erased()), t.erased(), &origin_eq, &mut erased, &mut removed);
        for (o, _, _) in erased {
            // `Origin.key`: a declaration with its direction, a hypothesis or term by its name.
            let n = native_name_ref(&mut rt.host, origin_key(o));
            if let SimpOriginView::Decl(d) = o.view() {
                erased_ids.push(crate::elab::simp_stats::OriginId::Decl(n, d.inv() != 0));
                // `SimpTheorems.eraseCore` takes an erased declaration out of `toUnfold` too.
                ctx.unfold.remove(&n);
            } else {
                erased_ids.push(crate::elab::simp_stats::OriginId::Key(n));
            }
        }
        let mut unfold = Vec::new();
        let mut removed = false;
        phm_diff(b.map(|b| b.to_unfold()), t.to_unfold(), &|x: Ref<'_, lean::Name>, y| x.eq(y), &mut unfold, &mut removed);
        // `addLetDeclToUnfold` puts a `let` variable's name among the declarations (`isLetDeclToUnfold`).
        for (n, _, _) in unfold {
            match rt.host.hs.fvar_of.get(&NameRef(n)) {
                Some(&id) => {
                    ctx.add_unfold_fvar(id, rt.elab().m.st_ref().fvar_root(id));
                }
                None => {
                    let n = native_name_ref(&mut rt.host, n);
                    ctx.unfold.insert(n);
                }
            }
        }
    }
    // The caller's `zetaDeltaSet` and the let variables unfolded when it prepared the context.
    let mut zd = Vec::new();
    let (zeta_delta, init_used) = (sctx.zeta_delta_set(), sctx.init_used_zeta_delta());
    tree_keys(zeta_delta, &mut zd);
    for x in zd {
        match rt.host.hs.fvar_of.get(&NameRef(x)) {
            Some(&id) => {
                ctx.add_unfold_fvar(id, rt.elab().m.st_ref().fvar_root(id));
                ctx.index_zeta_set.insert(id);
                ctx.zeta_delta_args.push(id);
            }
            None => return unmapped("an unknown zetaDelta variable"),
        }
    }
    let mut used = Vec::new();
    tree_keys(init_used, &mut used);
    ctx.init_used_zeta_delta.extend(used.into_iter().filter_map(|x| rt.host.hs.fvar_of.get(&NameRef(x)).copied()));
    ctx.congr_view = Some(congr_view(rt, sctx.congr_theorems().to_owned()).map_err(tr)?);
    // Simprocs: the default set turns the native ones on; the Lean ones the native simp does not run are called
    // back.
    if let Some(sp) = simprocs {
        take_simprocs(rt, &mut ctx, sp, env)?;
    }
    ctx.lean_well_behaved_discharge = methods.well_behaved_discharge();
    let disch = methods.discharge();
    if closure_of(rt, disch, 0).as_deref() != Some("Lean.Meta.Simp.dischargeDefault?._boxed") {
        let is_none = if let Some(cl) = disch.closure().filter(|cl| cl.fixed() == 0) {
            let fid = cl.fun_id();
            let kind = if let Some(&k) = rt.host.simp_method_const_cache.get(&fid) {
                k
            } else {
                let k = rt.classify_simp_method(fid);
                if rt.host.simp_method_const_cache.len() < 4096 {
                    rt.host.simp_method_const_cache.insert(fid, k);
                }
                k
            };
            kind == lean_rt::interp::SimpMethodConst::OptionNone
        } else {
            false
        };
        if is_none {
            ctx.lean_disch_none = true;
        } else {
            ctx.lean_disch = Some(LeanDisch(Rc::new(LeanFn { f: disch.to_owned().erase() })));
        }
    }
    Ok(Mapped { ctx, added: entries, erased: erased_ids, term_origins })
}

/// The Lean simprocs of `simprocs` (a `SimprocsArray`, borrowed) that the native simp does not implement, into `ctx`,
/// called back in the run's context (`SimpCtx::lean_env`): their erasures too, and the native ones on when the array
/// has the default set.
fn take_simprocs<C: Core>(rt: &mut Rt<H<C>>, ctx: &mut SimpCtx, simprocs: Ref<'_, Array<lean::MetaSimpSimprocs>>, env: Obj) -> Result<(), String> {
    let tr = |t: lean_rt::interp::Trap| format!("meta layer: {}", t.0);
    let map = lean_rt::calls::simproc_extension_map_ref(rt).map_err(tr)?;
    let m_val = map.borrow().get_owned();
    let sp_bases = {
        let hit = if let Some((ce, cm, _, _, _)) = &rt.host.simproc_bases_cache
            && ce.borrow().same(env.borrow())
            && cm.borrow().same(m_val.borrow().erase())
        {
            let (ce, cm, cs, cw, cb) = rt.host.simproc_bases_cache.take().unwrap();
            let same = env::same_ext_states(rt, env.borrow(), &cs, &cw).map_err(tr)?;
            if same {
                let cs = env::built_state_stamp(rt, env.borrow()).map_err(tr)?;
                let out = cb.clone();
                rt.host.simproc_bases_cache = Some((ce, cm, cs, cw, cb));
                Some(out)
            } else {
                None
            }
        } else {
            None
        };
        if let Some(cb) = hit {
            cb
        } else {
            let (built, watched) = bases(rt, map, env.borrow()).map_err(tr)?;
            let built = Rc::new(built);
            let stamp = env::built_state_stamp(rt, env.borrow()).map_err(tr)?;
            rt.host.simproc_bases_cache = Some((env.clone(), m_val.erase(), stamp, watched, built.clone()));
            built
        }
    };
    for sp in simprocs.iter() {
        let s = cached_simprocs_of(rt, sp, &sp_bases)?;
        add_simprocs(ctx, &s);
    }
    Ok(())
}

/// `simprocs_of` of `sp` (borrowed), cached per its trees and its default-set interpretation under `sp_bases`.
fn cached_simprocs_of<C: Core>(rt: &mut Rt<H<C>>, sp: Ref<'_, lean::MetaSimpSimprocs>, sp_bases: &[(Obj<lean::Name>, Obj<lean::MetaSimpSimprocs>)]) -> Result<Rc<SimprocsOf>, String> {
    // A reference-counted state, held by the cache, keeps its address while the entry lives; a persistent one can be
    // reclaimed with its environment, so it is converted on each call.
    let cached = !sp.is_persistent();
    // Equal wrappers share their immutable trees. The source reference keeps those trees alive; the default-set
    // interpretation is recomputed under the current environment's registry.
    let default = default_simprocs(sp, sp_bases);
    let key = ([sp.pre().addr(), sp.post().addr(), sp.simproc_names().addr(), sp.erased().addr()], default);
    if cached && let Some((_, s)) = rt.host.simprocs_cache.get(&key) {
        return Ok(s.clone());
    }
    let s = Rc::new(simprocs_of(rt, sp, default)?);
    if cached {
        if rt.host.simprocs_cache.len() >= 256 {
            clear_simprocs_cache(rt);
        }
        rt.host.simprocs_cache.insert(key, (sp.to_owned(), s.clone()));
    }
    Ok(s)
}

/// What one `Simprocs` of a `SimprocsArray` gives a native run: whether it is the default set (the native default
/// simprocs run), the simprocs it erases, its simprocs the native simp runs itself, and all of its simprocs.
pub struct SimprocsOf {
    default: bool,
    erased: Vec<Name>,
    natives: Vec<(Name, bool)>,
    procs: Vec<LeanSimproc>,
    /// The table's simprocs with their discrimination trees, shared by every context that includes this table.
    indexes: std::cell::OnceCell<crate::elab::simp::SimprocTable>,
}

/// Whether `sp` extends the default set in this environment's extension registry.
fn default_simprocs(sp: Ref<'_, lean::MetaSimpSimprocs>, sp_bases: &[(Obj<lean::Name>, Obj<lean::MetaSimpSimprocs>)]) -> bool {
    let default_n = Obj::<lean::Name>::of_str("simprocAttr");
    // SAFETY: the bases' keys are the extensions' names.
    closest(sp_bases, sp).is_some_and(|j| sp_bases[j].0.borrow().eq(default_n.borrow()))
}

/// Whether `a` and `b` (`Sum Simproc DSimproc`) represent the exact same builtin simproc callback:
/// matching `Sum` tag (`.inl Simproc` vs `.inr DSimproc`) and either pointer-identical inner objects
/// or closures with identical function id, arity, fixed count, and captured arguments.
fn same_simproc_callback(a: Ref<'_>, b: Ref<'_>) -> bool {
    if a.same(b) {
        return true;
    }
    if a.obj_tag() != b.obj_tag() || a.num_objs() != 1 || b.num_objs() != 1 {
        return false;
    }
    let (fa, fb) = (a.field(0), b.field(0));
    if fa.same(fb) {
        return true;
    }
    let (Some(ca), Some(cb)) = (fa.closure(), fb.closure()) else {
        return false;
    };
    ca.fun_id() == cb.fun_id()
        && ca.arity() == cb.arity()
        && ca.fixed() == cb.fixed()
        && (0..ca.fixed()).all(|i| ca.arg(i).zip(cb.arg(i)).is_some_and(|(x, y)| x.same(y)))
}

/// Look up the genuine `Sum Simproc DSimproc` callback registered in `builtinSimprocDeclsRef.procs`
/// for `g`, cached per immutable `BuiltinSimprocs` object pointer.
fn builtin_grind_simproc_callback<C: Core>(
    rt: &mut Rt<H<C>>,
    g: crate::elab::simp_grind::GrindSimproc,
) -> Option<Obj> {
    let builtin_ref = lean_rt::calls::builtin_simproc_decls_ref(rt).ok()?;
    let builtin = builtin_ref.borrow().get_owned();
    let hit = rt
        .host
        .builtin_grind_simprocs
        .as_ref()
        .is_some_and(|(cached, _)| cached.borrow().same(builtin.borrow()));
    if !hit {
        let mut map = rustc_hash::FxHashMap::default();
        if builtin.borrow().num_objs() >= 2
            && let Ok(procs) = builtin.borrow().field(1).downcast::<lean::HashMapRaw<lean::Name, Any>>()
        {
            let entries: Vec<(Obj<lean::Name>, Obj)> =
                hashmap_entries(procs).into_iter().map(|(k, v)| (k.to_owned(), v.to_owned())).collect();
            for (k, v) in entries {
                let name = native_name_ref(&mut rt.host, k.borrow());
                if let Some(kind) = crate::elab::simp_grind::classify_grind_simproc(&rt.elab().m.st_ref().names, name) {
                    map.insert(kind, v);
                }
            }
        }
        rt.host.builtin_grind_simprocs = Some((builtin, map));
    }
    rt.host.builtin_grind_simprocs.as_ref().and_then(|(_, map)| map.get(&g).cloned())
}

/// The `Simprocs` `sp` (borrowed) for a native run.
fn simprocs_of<C: Core>(rt: &mut Rt<H<C>>, sp: Ref<'_, lean::MetaSimpSimprocs>, default: bool) -> Result<SimprocsOf, String> {
    let mut erased = Vec::new();
    phm_all(sp.erased(), &mut erased);
    let erased: Vec<Name> = erased.into_iter().map(|(n, _)| native_name_ref(&mut rt.host, n)).collect();
    let mut entries = Vec::new();
    trie_entries(rt, sp.pre(), &mut entries).map_err(|e| format!("{e:?}"))?;
    trie_entries(rt, sp.post(), &mut entries).map_err(|e| format!("{e:?}"))?;
    let (mut natives, mut procs) = (Vec::new(), Vec::new());
    for (e, forced) in entries {
        let e = e.borrow();
        let (ole, proc_) = (e.to_simproc_o_lean_entry(), e.proc());
        let name = native_name_ref(&mut rt.host, ole.decl_name());
        let display = rt.elab().m.st_ref().names.display(name);
        let post = ole.post();
        let native = native_simproc(&display);
        let grind = crate::elab::simp_grind::classify_grind_simproc(&rt.elab().m.st_ref().names, name)
            .filter(|&g| {
                builtin_grind_simproc_callback(rt, g)
                    .is_some_and(|builtin| same_simproc_callback(proc_, builtin.borrow()))
            });
        if native {
            natives.push((name, post));
        }
        let keys = ole.keys().iter().map(|k| native_key(rt, k)).collect::<Result<Vec<_>, _>>()?;
        // `Simproc` (constructor 0) or `DSimproc` (1), each of one field.
        let (dsimp, f) = (proc_.obj_tag() == 1, proc_.field(0).to_owned());
        let h = Rc::new(LeanFn { f: f.erase() });
        procs.push(LeanSimproc { name, post, dsimp, native, forced, grind, keys, h });
    }
    Ok(SimprocsOf { default, erased, natives, procs, indexes: Default::default() })
}

fn simproc_table_of(s: &SimprocsOf) -> crate::elab::simp::SimprocTable {
    s.indexes.get_or_init(|| {
        let (mut pre, mut post) = (crate::meta::discr::Trie::new(), crate::meta::discr::Trie::new());
        for (i, sp) in s.procs.iter().enumerate() {
            let trie = if sp.post { &mut post } else { &mut pre };
            trie.insert(&sp.keys, i as u32);
            if sp.forced {
                trie.mark_forced(&sp.keys);
            }
        }
        let erased = Rc::new(s.erased.iter().copied().collect());
        crate::elab::simp::SimprocTable { procs: Rc::new(s.procs.clone()), pre, post, erased }
    }).clone()
}

/// Resolve `attr` to a registered simproc extension (`Simproc.lean:423–444`): direct key, else
/// `simp -> simprocAttr`, `seval -> sevalprocAttr`, or `attr.appendAfter "_proc"`.
fn is_registered_simproc_ext(
    names: &mut crate::name::Names,
    registered: &rustc_hash::FxHashSet<Name>,
    attr: Name,
) -> bool {
    if registered.contains(&attr) {
        return true;
    }
    let simp = names.of("simp");
    let seval = names.of("seval");
    let alias = if attr == simp {
        names.of("simprocAttr")
    } else if attr == seval {
        names.of("sevalprocAttr")
    } else {
        names.append_after(attr, "_proc")
    };
    registered.contains(&alias)
}

fn install_simproc_table(ctx: &mut SimpCtx, is_default: bool, natives: &[(Name, bool)], table: crate::elab::simp::SimprocTable) {
    if table.procs.is_empty() {
        return;
    }
    ctx.simprocs |= is_default;
    for &(n, post) in natives {
        if !table.erased.contains(&n) {
            ctx.listed_simprocs.insert(n);
            ctx.native_phases.insert((n, post));
        }
    }
    ctx.lean_simproc_tables.push(table);
}

/// Apply ordered `SimprocArg` erasure/re-addition semantics (`Elab/Tactic/Simp.lean:444–471`,
/// `Simproc.lean:266–274`) to the tables already built in one Lean `simprocsArray` call:
/// - `tables[0]` already has all `Add` entries inserted in order by Lean's `SimprocsArray.add`
///   (with `DiscrTree.insertKeyValue` BEq replacement and forced suffix preservation).
/// - `tables[1..]` holds each resolved `Ext` table in order (matching `getSimprocExtension?`).
/// - Replaying `actions` updates only `.erased` sets: `Ext` activates the next table, `Erase(n)`
///   erases `n` from tables `0..active`, and `Add { name, .. }` removes `name` from `tables[0].erased`.
/// - Explicit `Add` names that survive `tables[0].erased` are kept in `ctx.listed_simprocs` /
///   `ctx.native_phases` so non-`sp.native` native fast paths (`reduceBEq`, `reduceOrd`, `reduceCtorIdx`,
///   literal dsimprocs) still dispatch via `simproc_listed`.
fn apply_simproc_action_erasures(
    ctx: &mut SimpCtx,
    mut tables: Vec<(bool, &[(Name, bool)], crate::elab::simp::SimprocTable)>,
    ext_active: &[bool],
    actions: &[crate::elab::simp_args::SimprocArg],
) {
    use crate::elab::simp_args::SimprocArg;
    if tables.is_empty() {
        return;
    }
    let mut active = 1usize;
    let mut ext_pos = 0usize;
    for &action in actions {
        match action {
            SimprocArg::Ext(_) => {
                if ext_active.get(ext_pos).copied().unwrap_or(false) && active < tables.len() {
                    active += 1;
                }
                ext_pos += 1;
            }
            SimprocArg::Erase(n) => {
                for (_, _, table) in &mut tables[..active] {
                    if !table.erased.contains(&n) {
                        Rc::make_mut(&mut table.erased).insert(n);
                    }
                }
            }
            SimprocArg::Add { name, .. } => {
                if tables[0].2.erased.contains(&name) {
                    Rc::make_mut(&mut tables[0].2.erased).remove(&name);
                }
            }
        }
    }
    ctx.simprocs = false;
    ctx.erased_simprocs.clear();
    ctx.listed_simprocs.clear();
    ctx.native_phases.clear();
    let base_erased = tables[0].2.erased.clone();
    for (is_default, natives, table) in tables {
        install_simproc_table(ctx, is_default, natives, table);
    }
    for &action in actions {
        if let SimprocArg::Add { name, post } = action
            && !base_erased.contains(&name)
        {
            ctx.listed_simprocs.insert(name);
            ctx.native_phases.insert((name, post));
        }
    }
}

/// Add the simprocs `s` gives to `ctx`: each table stays separate in `ctx.lean_simproc_tables` with its own
/// `erased` set so its discrimination tree matches and filters erased entries independently, as Lean's
/// `simprocArrayCore` / `dsimprocArrayCore` do (`Simproc.lean:279-313`). Native and erased simprocs stay in the
/// table's tree, as Lean matches the table before skipping erased entries.
fn add_simprocs(ctx: &mut SimpCtx, s: &SimprocsOf) {
    if s.procs.is_empty() {
        return;
    }
    let table = simproc_table_of(s);
    install_simproc_table(ctx, s.default, &s.natives, table);
}

/// The entries of every node of a `DiscrTree` (its root map), together with whether each entry came
/// from a forced `Trie.node` (`true`) rather than a single-entry `.suffix` (`false`).
fn trie_entries<C: Core, T: lean_rt::verified::Shape + 'static>(
    rt: &mut Rt<H<C>>,
    root: Ref<'_, DiscrTree<T>>,
    out: &mut Vec<(Obj<T>, bool)>,
) -> R<()> {
    let mut ts = Vec::new();
    phm_all(root, &mut ts);
    let mut stack: Vec<Obj<DiscrTrie<T>>> = ts.into_iter().map(|(_, t)| t.to_owned()).collect();
    while let Some(t) = stack.pop() {
        match t.borrow().try_concrete().expect("a concrete trie node") {
            lean_rt::containers::ConcreteDiscrTrie::Chain { child, .. } => stack.push(child.to_owned()),
            lean_rt::containers::ConcreteDiscrTrie::Node { vs, children } => {
                out.extend(vs.iter().map(|v| (v.to_owned(), true)));
                stack.extend(children.iter().map(|c| c.snd().to_owned()));
            }
            lean_rt::containers::ConcreteDiscrTrie::Suffix { v, .. } => out.push((v.to_owned(), false)),
            lean_rt::containers::ConcreteDiscrTrie::Lazy { t: thunk } => {
                let forced = lean_rt::prims::sys::thunk_force(rt, thunk)?
                    .downcast::<DiscrTrie<T>>()
                    .map_err(lean_rt::interp::Trap)?;
                stack.push(forced);
            }
        }
    }
    Ok(())
}

type MainOut = Obj<lean::EstOut<Any, Any, Prod<lean::MetaSimpResult, lean::MetaSimpState>>>;

fn main_ir<C: Core>(rt: &mut Rt<H<C>>, args: &MainCore<'_>, why: String) -> R<MainOut> {
    let m = args.m;
    let prof = rt.profile.is_some() || rt.trace_frames;
    let t = if prof { crate::instr::count() } else { 0 };
    let r = rt.fallback_fn((args.e.clone(), args.ctx.clone(), args.s.clone(), args.methods.clone(), m.ctx, m.sref, m.cctx, m.csref, Erased));
    let d = if prof { crate::instr::count() - t } else { 0 };
    if rt.trace_frames {
        eprintln!("[simp] IR {why}: {:.1} M", d as f64 / 1e6);
    }
    let c = rt.host.simp_counts.fallback.entry(why).or_default();
    c.0 += 1;
    c.1 += d;
    r
}

/// `mainCore`'s arguments: the expression, the Simp context, state and methods it takes, and the `MetaM` references
/// it borrows.
struct MainCore<'a> {
    e: Obj<lean::Expr>,
    ctx: Obj<lean::MetaSimpContext>,
    s: Obj<lean::MetaSimpState>,
    methods: Obj<lean::MetaSimpMethods>,
    m: boundary::MetaRefs<'a>,
}


lean_rt::prim! {
    /// `mainCore (e) (ctx) (s) (methods)` in `MetaM`.
    fn main_core[C: Core](rt: H<C>) for lean_rt::overrides::SimpMainCore => (e, ctx, s, methods, mctx, msref, cctx, csref, _w) -> Obj<lean_rt::views::EstOut<Any, Any, lean_rt::view::Prod<lean::MetaSimpResult, lean::MetaSimpState>>> {
        let args = MainCore { e, ctx, s, methods, m: boundary::MetaRefs { ctx: mctx, sref: msref, cctx, csref } };
        main_core_in(rt, &args)
    }
}

fn main_core_in<C: Core>(rt: &mut Rt<H<C>>, args: &MainCore<'_>) -> R<MainOut> {
    if !args.m.native(rt) {
        return main_ir(rt, args, "Lean frontend environment".into());
    }
    // Configuration checks need no native state. Unsupported runs enter their original IR directly.
    let (context, simp_state, meta_ctx) = (args.ctx.borrow(), args.s.borrow(), args.m.ctx);
    if context.in_d_simp() {
        return main_ir(rt, args, "inDSimp".into());
    }
    let cfg = SimpCfg { max_discharge_depth: context.max_discharge_depth(), ..read_config(context.config()) };
    // The context shared by the callbacks: `Simp.State` for them is a fresh reference to `s`.
    let sref = rt.new_ref(args.s.clone());
    // The callbacks run as `SimpM.run`'s `withSimpContext` runs them: at reducible transparency,
    // with `ctx.config.etaStruct` and `withTrackingZetaDeltaSet ctx.zetaDeltaSet`.
    let meta_ctx = {
        let kc = meta_ctx.keyed_config();
        let cur = kc.config();
        let new_kc = if cur.transparency() == 2 && cur.eta_struct() == cfg.eta_struct {
            None
        } else if let Some((orig, eta, red)) = &rt.host.simp_reducible_cfg_cache
            && orig.borrow().addr() == kc.addr()
            && *eta == cfg.eta_struct
        {
            Some(red.clone())
        } else {
            let mut c = cur.to_owned().into_mut();
            c.set_transparency(2);
            c.set_eta_struct(cfg.eta_struct);
            let c = c.into_obj();
            let key = super::config::key_in(c.borrow());
            let mut built = kc.to_owned().into_mut();
            built.set_config(c);
            built.set_key(key);
            let built = built.into_obj();
            rt.host.simp_reducible_cfg_cache = Some((kc.to_owned(), cfg.eta_struct, built.clone()));
            Some(built)
        };
        let zd = context.zeta_delta_set();
        let zd_empty = zd.is_scalar();
        let track_changed = meta_ctx.track_zeta_delta() != !zd_empty;
        let zd_changed = !zd_empty && !meta_ctx.zeta_delta_set().same(zd);
        if new_kc.is_none() && !track_changed && !zd_changed {
            meta_ctx.to_owned()
        } else {
            let mut m = meta_ctx.to_owned().into_mut();
            if let Some(kc) = new_kc {
                m.set_keyed_config(kc);
            }
            if track_changed {
                m.set_track_zeta_delta(!zd_empty);
            }
            if zd_changed {
                m.set_zeta_delta_set(zd.to_owned());
            }
            m.into_obj()
        }
    };
    let refs = args.m;
    let env = SimpEnv { methods: args.methods.clone().erase(), sctx: args.ctx.clone(), sref, meta_ctx,
        ms_ref: refs.sref.to_owned(), core_ctx: refs.cctx.to_owned(), cs_ref: refs.csref.to_owned(), last_meta_ctx: std::cell::RefCell::new(None) };
    let old = refs.enter(rt)?;
    let senv = Rc::new(env);
    let prof = rt.profile.is_some() || rt.trace_frames;
    let orig_steps = simp_state.num_steps().to_machine().unwrap_or(u32::MAX);
    enum SimpRunOut {
        Fallback(String),
        Ran {
            r: R<crate::meta::R<SRes>>,
            rec: Option<RecordedKind>,
            caches: Option<crate::elab::simp::SimpCaches>,
            run: usize,
            t: u64,
            t_simp: u64,
        },
    }
    let run_out = super::overlay::with_core(rt, refs.csref, |rt| {
        let t0 = if prof { crate::instr::count() } else { 0 };
        let mapped = map(rt, args, cfg);
        if prof { rt.host.simp_counts.mapping += crate::instr::count() - t0; }
        let mut m = match mapped {
            Ok(m) => m,
            Err(why) => return Ok(SimpRunOut::Fallback(why)),
        };
        let run = senv.id();
        state::run_entered(rt, run);
        let t = if prof { crate::instr::count() } else { 0 };
        m.ctx.steps = orig_steps;
        // The caches a `Simp.State` carries from one `mainCore` to the next: those of the state this run is handed, when
        // it is the one the last run returned.
        if rt.host.simp_state_caches.as_ref().is_some_and(|(s, _)| s.borrow().addr() == args.s.borrow().addr()) {
            let (_, caches) = rt.host.simp_state_caches.take().expect("the state's caches");
            m.ctx.set_caches(caches);
        }
        // What the native simp adds for Lean code (`mkAuxLemma`, realizations) uses the caller's environment and generator.
        let outer_core = rt.host.replace_core_state(Some(refs.csref.to_owned()));
        let ngen_in = boundary::decl_ngen_from_core(&mut rt.host, refs.csref);
        // In the caller's options (`diagnostics` decides what the run counts).
        let r = ngen_in.and_then(|()| {
            let r = lean_rt::calls::core_options(rt, refs.cctx)
                .and_then(|opts| super::options::with_native(rt, opts, |rt| native_simp(rt, &mut m, &senv, args.e.borrow())));
            let ngen_out = boundary::decl_ngen_to_core(rt, refs.csref);
            ngen_out.and(r)
        });
        rt.host.replace_core_state(outer_core);
        let t_simp = if prof { crate::instr::count() } else { 0 };
        let rec = if matches!(&r, Ok(Ok(_))) {
            let st = &m.ctx.stats;
            if st.used.is_empty() && st.diag.used.is_empty() && st.diag.tried.is_empty() && st.diag.congr.is_empty() && st.diag.bad_keys.is_empty() {
                Some(RecordedKind::StepsOnly(m.ctx.steps))
            } else {
                Some(RecordedKind::Full(recorded(rt, &m)))
            }
        } else { None };
        let caches = rec.is_some().then(|| m.ctx.take_caches());
        drop(m);
        Ok(SimpRunOut::Ran { r, rec, caches, run, t, t_simp })
    });
    // Lean's metavariable context from the run's last callback's (else the entry one) and what the engine added
    // since: stock's callbacks run in the caller's `MetaM`.
    drop(senv);
    let (r, rec, caches, v0, t, t_simp) = match run_out {
        Ok(SimpRunOut::Fallback(why)) => {
            boundary::exit_config(rt, old)?;
            return main_ir(rt, args, why);
        }
        Ok(SimpRunOut::Ran { r, rec, caches, run, t, t_simp }) => (r, rec, caches, state::run_left(rt, run), t, t_simp),
        Err(err) => return boundary::abort(rt, old, err),
    };
    let r = match r {
        Ok(r) => r,
        Err(err) => {
            drop(v0);
            return boundary::abort(rt, old, err);
        }
    };
    let roots: Vec<Expr> = match &r {
        Ok(res) => std::iter::once(res.expr).chain(res.proof).collect(),
        Err(_) => Vec::new(),
    };
    let caller = boundary::leave_from(rt, old, &roots, v0)?;
    rt.host.simp_counts.native.0 += 1;
    let d = if prof { crate::instr::count() - t } else { 0 };
    rt.host.simp_counts.native.1 += d;
    if rt.trace_frames {
        eprintln!("[simp] native {}: {:.1} M ({:.1} M in the native simp)", if r.is_ok() { "ok" } else { "error" }, d as f64 / 1e6, (t_simp - t) as f64 / 1e6);
    }
    match r {
        Ok(res) => {
            let ro = lean_result(rt, res);
            // The state with what the run recorded (`recordSimpTheorem` and the diagnostic counters).
            let state = match rec.expect("a successful run's records") {
                RecordedKind::StepsOnly(steps) => {
                    if steps == orig_steps {
                        args.s.clone()
                    } else {
                        let mut st = args.s.clone().into_mut();
                        st.set_num_steps(Obj::<Nat>::small(steps as usize));
                        st.into_obj()
                    }
                }
                RecordedKind::Full(rec) => lean_rt::calls::simp_state_with(rt, args.s.clone(), rec.used.borrow(), rec.used_counts.borrow(), rec.tried_counts.borrow(),
                    rec.congr_counts.borrow(), rec.bad_keys.borrow(), rec.steps)?,
            };
            // `mainCore` records the accumulated state in the caller's environment. Its local and
            // checked updates must follow earlier writes even when the checked task is pending.
            // Inside a native `Elab::realize_const` (outside Lean's `realize_const_body`, which
            // restores `extraModUses` on exit), keep realization uses out of the caller's state.
            if rt.elab().realizing.is_empty() || !rt.host.realizing.is_empty() {
                let uses = lean_rt::calls::record_simp_uses(rt, state.borrow(), refs.ctx, refs.sref, refs.cctx, refs.csref, Erased)?;
                if let Err(ex) = uses.into_result() {
                    return Ok(MainOut::error(ex));
                }
            }
            // The run's caches are the returned state's, kept here under its identity (a reference-counted state's
            // address is its own while held): its Lean `cache`, `dsimpCache` and `congrCache` stay as the run was
            // handed them. Persistent values belong to their image and are not keys.
            if !state.borrow().is_scalar() && !state.borrow().is_persistent() {
                rt.host.simp_state_caches = Some((state.clone(), caches.expect("a successful run's caches")));
            }
            Ok(MainOut::ok(Obj::pair(ro, state)))
        }
        Err(e) => caller.ex_result(rt, e),
    }
}

/// A native origin as Lean's `Simp.Origin` (owned): a theorem term's origin as Lean gave it.
fn lean_origin<C: Core>(rt: &mut Rt<H<C>>, term_origins: &[(Name, Obj<lean::SimpOrigin>)], o: &crate::elab::simp_stats::Origin) -> Obj<lean::SimpOrigin> {
    use crate::elab::simp_stats::Origin;
    let name = |rt: &mut Rt<H<C>>, n| super::syntax::lean_name_owned(&mut rt.host, n);
    match *o {
        Origin::Decl { name: n, post, inv } => Obj::<lean::SimpOrigin>::decl(name(rt, n), post as u8, inv as u8),
        Origin::Fvar(x) => Obj::<lean::SimpOrigin>::fvar(super::handles::fvar_name(&mut rt.host, x)),
        Origin::Other(k) | Origin::Stx { id: k, .. } => match term_origins.iter().find(|(t, _)| *t == k) {
            Some((_, lo)) => lo.clone(),
            None => match *o {
                Origin::Stx { ref stx, .. } => Obj::<lean::SimpOrigin>::stx(name(rt, k), super::syntax::to_lean_owned(&mut rt.host, stx)),
                _ => Obj::<lean::SimpOrigin>::other(name(rt, k)),
            },
        },
    }
}

impl<C: Core> crate::elab::Elab<C> {
    /// `recordSimpUses` visits the persistent map of used origins. Only `.decl` origins enter the map so internal
    /// `FVarId` numbering (whose hash otherwise splits buckets and reorders declarations) does not affect the order.
    pub(in crate::elab) fn simp_use_decls(&mut self, origins: &[crate::elab::simp_stats::Origin]) -> crate::meta::R<Vec<Name>> {
        use crate::elab::simp_stats::Origin;
        let decls: Vec<Name> = origins.iter().filter_map(|o| match o {
            Origin::Decl { name, .. } => Some(*name),
            _ => None,
        }).collect();
        if decls.len() < 2 {
            return Ok(decls);
        }
        let Some(mut meta) = super::Meta::enter(self) else { return Ok(decls) };
        let rt = &mut meta.rt;
        let origins: Vec<_> = origins.iter()
            .filter(|o| matches!(o, Origin::Decl { .. }))
            .map(|o| lean_origin(rt, &[], o))
            .collect();
        let origins = Obj::array_of(origins.into_iter());
        let decls = lean_rt::calls::simp_use_decls(rt, origins.borrow())
            .map_err(|e| crate::meta::Ex::error(format!("meta layer: {}", e.0)))?;
        Ok(decls.borrow().iter().map(|n| super::syntax::native_name_ref(&mut rt.host, n)).collect())
    }
}

/// A theorem's origin with the keys it was indexed by and its proof.
pub(super) type BadKey = Prod<lean::SimpOrigin, Prod<Array<lean::DiscrKey>, lean::Expr>>;

pub(super) fn bad_key_entries<C: Core>(rt: &mut Rt<H<C>>, diag: &crate::elab::simp_stats::SimpDiag,
    origin: impl Fn(&mut Rt<H<C>>, &crate::elab::simp_stats::Origin) -> Obj<lean::SimpOrigin>) -> Obj<Array<BadKey>> {
    let entries: Vec<_> = diag.bad_keys.iter().map(|(o, keys, proof)| {
        let origin = origin(rt, o);
        let keys: Vec<_> = keys.iter().map(|&k| lean_discr_key(rt, k)).collect();
        let proof = boundary::lean_expr(&mut rt.host, *proof);
        Obj::pair(origin, Obj::pair(Obj::array_of(keys.into_iter()), proof))
    }).collect();
    Obj::array_of(entries.into_iter())
}

fn lean_discr_key<C: Core>(rt: &mut Rt<H<C>>, key: Key) -> Obj<lean::DiscrKey> {
    type K = Obj<lean::DiscrKey>;
    let name = |rt: &mut Rt<H<C>>, n| super::syntax::lean_name_owned(&mut rt.host, n);
    let nat = |k: u32| Obj::<Nat>::small(k as usize);
    match key {
        Key::Star => K::star(),
        Key::Other => K::other(),
        Key::Arrow => K::arrow(),
        Key::Const(n, a) => K::const_(name(rt, n), nat(a)),
        Key::FVar(x, a) => K::fvar(super::handles::fvar_name(&mut rt.host, x), nat(a)),
        Key::Proj(n, i, a) => K::proj(name(rt, n), nat(i), nat(a)),
        Key::Str(n) => {
            let text = rt.elab().m.st_ref().names.last_str(n).expect("a string key");
            K::lit(Obj::<lean::Literal>::str_val(Obj::string_of(text)))
        }
        Key::Lit(n) => K::lit(Obj::<lean::Literal>::nat_val(Obj::<Nat>::of_u64(n))),
        Key::BigLit(id) => {
            let (n, _) = rt.elab().m.info().big_lits.iter().find(|&(_, &v)| id == v).expect("a big literal key");
            K::lit(Obj::<lean::Literal>::nat_val(Obj::<Nat>::of_big(n.clone().into())))
        }
    }
}


enum RecordedKind {
    StepsOnly(u32),
    Full(Recorded),
}

/// What a native run recorded, as `Leap.simpStateWith`'s arguments after the state.
struct Recorded {
    used: Obj<Array<lean::SimpOrigin>>,
    used_counts: Obj<Array<Prod<lean::SimpOrigin, Nat>>>,
    tried_counts: Obj<Array<Prod<lean::SimpOrigin, Nat>>>,
    congr_counts: Obj<Array<Prod<lean::Name, Nat>>>,
    bad_keys: Obj<Array<BadKey>>,
    steps: Obj<Nat>,
}

/// What the native run `m` recorded: the theorems it used in order, and its used, tried and congruence counters.
fn recorded<C: Core>(rt: &mut Rt<H<C>>, m: &Mapped) -> Recorded {
    let st = &m.ctx.stats;
    let used: Vec<_> = st.used.to_array().iter().map(|o| lean_origin(rt, &m.term_origins.0, o)).collect();
    let counts = |rt: &mut Rt<H<C>>, c: &im::HashMap<crate::elab::simp_stats::OriginId, (crate::elab::simp_stats::Origin, u32)>| {
        let v: Vec<_> = c.values().map(|(o, n)| Obj::pair(lean_origin(rt, &m.term_origins.0, o), Obj::<Nat>::small(*n as usize))).collect();
        Obj::array_of(v.into_iter())
    };
    let used_counts = counts(rt, &st.diag.used);
    let tried_counts = counts(rt, &st.diag.tried);
    let congr: Vec<_> = st.diag.congr.iter().map(|(&n, &k)| Obj::pair(super::syntax::lean_name_owned(&mut rt.host, n), Obj::<Nat>::small(k as usize))).collect();
    Recorded {
        used: Obj::array_of(used.into_iter()), used_counts, tried_counts, congr_counts: Obj::array_of(congr.into_iter()),
        bad_keys: bad_key_entries(rt, &st.diag, |rt, o| lean_origin(rt, &m.term_origins.0, o)), steps: Obj::<Nat>::small(m.ctx.steps as usize),
    }
}

/// Reindex the theorems of the caller's already constructed simp context.
fn install_mapped_theorems<C: Core>(rt: &mut Rt<H<C>>, m: &mut Mapped) -> crate::meta::R<()> {
    let tr = |t: lean_rt::interp::Trap| crate::meta::Ex::error(format!("meta layer: {}", t.0));
    let mut decls = Vec::new();
    let mut aux = Vec::new();
    for entry in &m.added {
        match entry {
            MappedThm::Decl(decl) => decls.push(*decl),
            MappedThm::Aux(thm) => aux.push(thm.clone()),
            MappedThm::Stored { proof, levels, post, perm, rfl, backward_rfl, name, inv, keys, prio } => {
                if !decls.is_empty() {
                    rt.elab().add_local_thms(&mut m.ctx, &decls)?;
                    decls.clear();
                }
                let h = to_expr(&mut rt.host, proof.borrow().erase()).map_err(tr)?;
                let ps = {
                    let lv = &mut rt.elab().m.st().lv;
                    let levels: Vec<_> = levels.iter().map(|&n| lv.param(n)).collect();
                    lv.list(&levels)
                };
                let thm = crate::elab::simp::LocalThm {
                    proof: crate::elab::simp::LocalProof::Term(h, ps), post: *post, perm: *perm, rfl: *rfl,
                    backward_rfl: *backward_rfl,
                    origin: crate::elab::simp_stats::Origin::Decl { name: *name, post: *post, inv: *inv },
                    keys: keys.clone(), prio: *prio,
                };
                rt.elab().apply_simp_entry(&mut m.ctx, crate::elab::simp_args::SimpEntry::Thm(thm));
            }
            MappedThm::Term { proof, post, key, prio } => {
                if !decls.is_empty() {
                    rt.elab().add_local_thms(&mut m.ctx, &decls)?;
                    decls.clear();
                }
                let h = to_expr(&mut rt.host, proof.borrow().erase()).map_err(tr)?;
                let origin = crate::elab::simp_stats::Origin::Other(*key);
                rt.elab().add_hyp_thm_as(&mut m.ctx, h, false, !post, origin, *prio)?;
            }
        }
    }
    if !decls.is_empty() {
        rt.elab().add_local_thms(&mut m.ctx, &decls)?;
    }
    // Auxiliary constants are added after declarations, whose index can be cached for a context without locals.
    for thm in aux {
        rt.elab().apply_simp_entry(&mut m.ctx, crate::elab::simp_args::SimpEntry::Thm(thm));
    }
    m.ctx.erased.extend(m.erased.iter().copied());
    Ok(())
}

/// The native simp of `e` (borrowed) with the theorems `m` adds.
fn native_simp<C: Core>(rt: &mut Rt<H<C>>, m: &mut Mapped, senv: &Rc<SimpEnv>, e: Ref<'_, lean::Expr>) -> crate::meta::R<SRes> {
    // The linter checks theorem construction, which the caller has already done.
    let check_rfl = std::mem::replace(&mut rt.elab().m.opts_mut().simp_rfl_check_transparency, false);
    let tracking = (!m.ctx.index_zeta_set.is_empty()).then(|| rt.elab().m.enter_zeta_tracking());
    let installed = install_mapped_theorems(rt, m);
    if let Some(tracking) = tracking {
        m.ctx.init_used_zeta_delta.extend(rt.elab().m.exit_zeta_tracking(tracking));
    }
    rt.elab().m.opts_mut().simp_rfl_check_transparency = check_rfl;
    installed?;
    m.ctx.lean_env = Some(LeanEnv { run: senv.clone(), initial_locals: m.ctx.local.len() });
    let e = to_expr(&mut rt.host, e.erase())
        .map_err(|e| crate::meta::Ex::error(format!("meta layer: {}", e.0)))?;
    rt.elab().simp_catching_runtime(&mut m.ctx, e)
}

/// A `Simp.Result`.
fn lean_result<C: Core>(rt: &mut Rt<H<C>>, res: SRes) -> Obj<lean::MetaSimpResult> {
    let e = boundary::lean_expr(&mut rt.host, res.expr);
    let proof = lean_opt_expr(rt, res.proof);
    Obj::<lean::MetaSimpResult>::new(e, proof, res.cache)
}

/// An optional term.
fn lean_opt_expr<C: Core>(rt: &mut Rt<H<C>>, e: Option<Expr>) -> Obj<Opt<lean::Expr>> {
    match e {
        Some(e) => Obj::some(boundary::lean_expr(&mut rt.host, e)),
        None => Obj::none(),
    }
}

/// Call `h` on `arg` (borrowed) with its `SimpM` context, the engine's local context, metavariable context and
/// discharge depth: the value of its result.
/// `callback` for a simproc a native simp tactic uses: in a `SimpM` context made for the call (`Leap.simpCallbackEnv`)
/// over the engine's state, the run's own synchronized versions set aside meanwhile.
fn native_callback<C: Core, T>(rt: &mut Rt<H<C>>, f: &Obj, ctx: &mut SimpCtx, root: Expr) -> R<crate::meta::R<Obj<T>>> {
    let outer = rt.host.sync.suspend();
    let r = (|| -> R<crate::meta::R<Obj<T>>> {
        let mut roots = vec![root];
        let same_sets = |t: &LeanThms| t.base == ctx.base && t.sets == ctx.sets;
        let current = ctx.lean_thms.as_ref().filter(|t| same_sets(t) && t.version == ctx.overlay_version).map(|t| t.full.clone());
        let mk = match current {
            Some(_) => {
                callback_thms_roots(rt, ctx, 0, &mut roots);
                Obj::scalar(0)
            }
            None => {
                let inputs = callback_thms_inputs(rt, ctx, &mut roots)?;
                callback_thms_closure(rt, inputs)?
            }
        };
        let c = rt.elab().m.lctx();
        let epoch0 = rt.host.exts.newest_epoch();
        let spec = super::frame::callback_spec(rt, super::frame::FrameIn { lctx: c, roots: &roots, ref_stx: Obj::<lean_rt::views::Syntax>::missing(), command: false })?;
        let env0 = env::State::of(spec.borrow().env());
        let config = lean_config(&ctx.cfg);
        let user = match &ctx.user_config {
            Some(options) => options.0.clone(),
            None => lean_rt::calls::options_empty(rt)?,
        };
        let cached = match ctx.lean_thms.as_ref().filter(|t| same_sets(t)) {
            Some(t) => Obj::some(t.thms.clone()),
            None => Obj::none(),
        };
        let full = match &current {
            Some(t) => Obj::some(t.clone()),
            None => Obj::none(),
        };
        let initial_messages = super::messages::current_logs(rt)?;
        let ex = lean_rt::calls::simp_callback_env(rt, config, user, full.borrow(), cached, mk, spec, Erased)?;
        let result = super::io_value(rt, ex, "simp's callback environment")?;
        // `Except String (MethodsRef × Context × … × IO.Ref Core.State × SimpTheoremsArray × SimpTheoremsArray)`.
        let t = match result.borrow().view() {
            lean::ExceptView::Error(e) => return Ok(Err(crate::meta::Ex::error(e.field0().as_str().to_string()))),
            lean::ExceptView::Ok(t) => t.field0(),
        };
        let (methods, t) = (t.fst(), t.snd());
        let (sctx, t) = (t.fst(), t.snd());
        let (sref, t) = (t.fst(), t.snd());
        let (meta_ctx, t) = (t.fst(), t.snd());
        let (ms_ref, t) = (t.fst(), t.snd());
        let (core_ctx, t) = (t.fst(), t.snd());
        let (cs_ref, t) = (t.fst(), t.snd());
        let (sctx, meta_ctx) = with_zeta_delta_set(rt, ctx, sctx, meta_ctx)?;
        let env = SimpEnv {
            methods: methods.to_owned(), sctx,
            sref: sref.as_st_ref::<lean::MetaSimpState>().map_err(lean_rt::interp::Trap)?.to_owned(),
            meta_ctx,
            ms_ref: ms_ref.as_st_ref::<lean::MetaState>().map_err(lean_rt::interp::Trap)?.to_owned(),
            core_ctx: core_ctx.to_owned(),
            cs_ref: cs_ref.as_st_ref::<lean::CoreState>().map_err(lean_rt::interp::Trap)?.to_owned(),
            last_meta_ctx: std::cell::RefCell::new(None),
        };
        if current.is_none() {
            ctx.lean_thms = Some(LeanThms {
                sets: ctx.sets.clone(), base: ctx.base, thms: t.snd().to_owned(), version: ctx.overlay_version, full: t.fst().to_owned(),
            });
        }
        drop(result);
        let senv = Rc::new(env);
        state::run_entered(rt, senv.id());
        let outer_core = rt.host.replace_core_state(Some(senv.cs_ref.clone()));
        let result = callback_in(rt, f, &senv, ctx, root);
        rt.host.replace_core_state(outer_core);
        state::run_dropped(rt, senv.id());
        if result.is_ok() {
            let env = boundary::state_env(senv.cs_ref.borrow());
            if !env.borrow().same(env0.ref_handle()) || rt.host.exts.newest_epoch() != epoch0 {
                super::frame::finish_environment(rt, &env0, env.borrow(), epoch0)?;
            }
        }
        super::messages::finish_core(rt, initial_messages, senv.cs_ref.borrow())?;
        result
    })();
    state::stash_callback(rt, outer);
    r
}

/// The `Simp.Context` and Meta context of a callback of the run `ctx` with the run's let variables to unfold, as
/// `elabSimpArgs` gives them to the context (`setZetaDeltaSet`) and `SimpM.run`'s `withSimpContext` to the Meta
/// context (`withTrackingZetaDeltaSet`): Lean code the run calls back (a simproc's discharger simplifying a side goal)
/// unfolds them as the run does.
fn with_zeta_delta_set<C: Core>(
    rt: &mut Rt<H<C>>, ctx: &SimpCtx, sctx: Ref<'_, lean::MetaSimpContext>, meta_ctx: Ref<'_, lean::MetaContext>,
) -> R<(Obj<lean::MetaSimpContext>, Obj<lean::MetaContext>)> {
    if ctx.zeta_delta_args.is_empty() {
        return Ok((sctx.to_owned(), meta_ctx.to_owned()));
    }
    let mut set = Obj::<lean::TreeImpl<lean::FVarId, Any>>::leaf();
    for &x in &ctx.zeta_delta_args {
        set = super::terms::name_set_insert_obj(set, super::handles::fvar_name(&mut rt.host, x))?;
    }
    let mut used = Obj::<lean::TreeImpl<lean::FVarId, Any>>::leaf();
    for &x in ctx.zeta_delta_args.iter().filter(|x| ctx.init_used_zeta_delta.contains(x)) {
        used = super::terms::name_set_insert_obj(used, super::handles::fvar_name(&mut rt.host, x))?;
    }
    let mut s = sctx.to_owned().into_mut();
    s.set_zeta_delta_set(set.clone());
    s.set_init_used_zeta_delta(used);
    let mut m = meta_ctx.to_owned().into_mut();
    m.set_track_zeta_delta(true);
    m.set_zeta_delta_set(set);
    Ok((s.into_obj(), m.into_obj()))
}

/// The local theorem proofs with metavariables, which the callback's frame must have for the run's cached theorems.
fn callback_thms_roots<C: Core>(rt: &mut Rt<H<C>>, ctx: &SimpCtx, start: usize, roots: &mut Vec<Expr>) {
    let st = rt.elab().m.st_ref();
    for t in &ctx.local[start..] {
        if let crate::elab::simp::LocalProof::Term(proof, _) = t.proof && !ctx.erased.contains(&t.origin.id()) && st.ex.has_any_mvar(proof) {
            roots.push(proof);
        }
    }
}

/// The local theorem proofs and their discrimination keys, in insertion order.
fn callback_theorems<C: Core>(rt: &mut Rt<H<C>>, ctx: &SimpCtx, start: usize, roots: &mut Vec<Expr>) -> R<Vec<Obj<lean::MetaSimpTheorem>>> {
    use crate::elab::simp::LocalProof;
    use crate::level::LNode;

    let mut thms = Vec::new();
    for t in &ctx.local[start..] {
        if ctx.erased.contains(&t.origin.id()) {
            continue;
        }
        let (proof, params, backward) = match t.proof {
            LocalProof::Const(n) => {
                let e = rt.elab().m.st().cnst(n, &[]);
                (e, Vec::new(), rt.elab().m.info().backward_defeq.contains(&n))
            }
            other => {
                let e = rt.elab();
                let (proof, ps) = match other {
                    LocalProof::Term(proof, ps) => (proof, ps),
                    _ => {
                        let proof = e.local_proof(other).map_err(|e| lean_rt::interp::Trap(format!("{e:?}")))?;
                        let proof = e.m.instantiate_mvars(proof);
                        e.abstract_term_mvars(proof).map_err(|e| lean_rt::interp::Trap(format!("{e:?}")))?
                    }
                };
                let levels = &e.m.st_ref().lv;
                let params = levels.list_get(ps).iter().map(|&p| match levels.get(p) {
                    LNode::Param(n) => n,
                    _ => unreachable!("simp theorem universe parameter"),
                }).collect();
                (proof, params, t.backward_rfl)
            }
        };
        if rt.elab().m.st_ref().ex.has_any_mvar(proof) {
            roots.push(proof);
        }
        thms.push((t, proof, params, backward));
    }

    let thms: Vec<_> = thms.into_iter().map(|(t, proof, params, backward)| {
        let keys: Vec<_> = t.keys.iter().map(|&k| lean_discr_key(rt, k)).collect();
        let keys = Obj::<Array<lean::DiscrKey>>::array_of(keys.into_iter());
        let params = callback_names(rt, &params);
        let proof = super::handles::term(&mut rt.host, proof);
        let origin = lean_origin(rt, &[], &t.origin);
        Obj::<lean::MetaSimpTheorem>::new(keys, params, proof, Obj::<Nat>::small(t.prio as usize), t.post, t.perm, origin, t.rfl, backward)
    }).collect();
    Ok(thms)
}

fn callback_names<C: Core>(rt: &mut Rt<H<C>>, ns: &[Name]) -> Obj<Array<lean::Name>> {
    let ns: Vec<_> = ns.iter().map(|&n| super::syntax::lean_name_owned(&mut rt.host, n)).collect();
    Obj::array_of(ns.into_iter())
}

fn sort_callback_names(names: &mut [Obj<lean::Name>]) {
    names.sort_by(|a, b| lean_rt::name::quick_cmp(a.borrow(), b.borrow()));
}

fn sort_callback_erased<T>(entries: &mut [(u8, Option<Obj<lean::Name>>, u32, bool, T)]) {
    entries.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| match (&a.1, &b.1) {
                (Some(x), Some(y)) => lean_rt::name::quick_cmp(x.borrow(), y.borrow()),
                _ => std::cmp::Ordering::Equal,
            })
            .then_with(|| a.2.cmp(&b.2))
            .then_with(|| a.3.cmp(&b.3))
    });
}

/// Encode the run's theorem overlay, putting each proof's metavariables in the callback's frame.
fn callback_thms_inputs<C: Core>(rt: &mut Rt<H<C>>, ctx: &SimpCtx, roots: &mut Vec<Expr>) -> R<[Obj; 5]> {
    use crate::elab::simp_stats::{Origin, OriginId};
    let thms = callback_theorems(rt, ctx, 0, roots)?;
    let mut unfold_names: Vec<Obj<lean::Name>> = ctx.unfold.iter()
        .map(|&n| super::syntax::lean_name_owned(&mut rt.host, n))
        .collect();
    sort_callback_names(&mut unfold_names);
    let mut unfold_fvars: Vec<u32> = ctx.unfold_fvars.iter().copied().collect();
    unfold_fvars.sort_unstable();
    let mut unfold: Vec<Obj> = unfold_names.into_iter().map(Obj::erase).collect();
    unfold.extend(unfold_fvars.into_iter().map(|x| super::handles::fvar_name(&mut rt.host, x).erase()));
    let mut erased_entries: Vec<_> = ctx.erased.iter().map(|&id| match id {
        OriginId::Decl(name, inv) => (0u8, Some(super::syntax::lean_name_owned(&mut rt.host, name)), 0u32, inv, Origin::Decl { name, post: true, inv }),
        OriginId::Fvar(x) => (1u8, None, x, false, Origin::Fvar(x)),
        OriginId::Key(n) => (2u8, Some(super::syntax::lean_name_owned(&mut rt.host, n)), 0u32, false, Origin::Other(n)),
    }).collect();
    sort_callback_erased(&mut erased_entries);
    let erased: Vec<_> = erased_entries.into_iter().map(|(_, _, _, _, origin)| lean_origin(rt, &[], &origin)).collect();
    let has_base = ctx.base.is_some_and(|base| ctx.sets.first() == Some(&base));
    Ok([callback_names(rt, &ctx.sets).erase(), Obj::scalar(has_base as usize), Obj::<Array<lean::MetaSimpTheorem>>::array_of(thms.into_iter()).erase(),
        Obj::<Array<Any>>::array_of(unfold.into_iter()).erase(), Obj::<Array<lean::SimpOrigin>>::array_of(erased.into_iter()).erase()])
}

/// `Leap.callbackSimpTheorems` applied to the run's theorem overlay.
fn callback_thms_closure<C: Core>(rt: &mut Rt<H<C>>, fixed: [Obj; 5]) -> R<Obj> {
    let f = rt.find_str("Leap.callbackSimpTheorems").expect("Leap.callbackSimpTheorems");
    let f = super::boxed_function(rt, f)?;
    let arity = rt.arity(f).expect("IR of Leap.callbackSimpTheorems");
    Ok(lean_rt::obj::Obj::closure_of(f, arity, fixed.into()))
}

/// Lean's `withNewLemmas` extends the first theorem set in the reader context too:
/// a custom method can read it directly, even when it never calls the native simplifier.
fn contextual_theorems<C: Core>(rt: &mut Rt<H<C>>, ctx: &mut SimpCtx, e: &SimpEnv, start: usize, roots: &mut Vec<Expr>) -> R<Obj<Array<lean::MetaSimpTheorems>>> {
    if let Some(t) = &ctx.lean_thms && t.version == ctx.overlay_version {
        callback_thms_roots(rt, ctx, start, roots);
        return Ok(t.full.clone());
    }
    let base = e.sctx.borrow().simp_theorems().to_owned();
    let mut first = match base.borrow().get(0) {
        Some(t) => t.to_owned(),
        None => {
            let f = rt.find_str("Lean.Meta.instInhabitedSimpTheorems").expect("empty simp set");
            rt.call_fn(rt.typed_fn(f), ())?
        }
    };
    for thm in callback_theorems(rt, ctx, start, roots)? {
        first = trie::map::add_theorem_ref(rt, first, thm.borrow())?;
    }
    let mut full = base.clone();
    if full.borrow().is_empty() {
        full = Obj::array_of(std::iter::once(first));
    } else {
        full.replace(0, first);
    }
    ctx.lean_thms = Some(LeanThms { sets: ctx.sets.clone(), base: ctx.base, thms: base, version: ctx.overlay_version, full: full.clone() });
    Ok(full)
}

/// Call `h` on `root` with its `SimpM` context, a Lean function giving a `T`.
fn callback<C: Core, T>(rt: &mut Rt<H<C>>, h: &LeanFn, ctx: &mut SimpCtx, root: Expr) -> R<crate::meta::R<Obj<T>>> {
    match ctx.lean_env.clone() {
        Some(e) => {
            let initial = super::messages::resume_core(rt, e.run.cs_ref.borrow())?;
            let result = callback_in(rt, &h.f, &e.run, ctx, root);
            super::messages::finish_core(rt, initial, e.run.cs_ref.borrow())?;
            result
        }
        None => native_callback(rt, &h.f, ctx, root),
    }
}

/// Call `f` on `root` in the context `e`: the value of its result, a `T`.
fn callback_in<C: Core, T>(rt: &mut Rt<H<C>>, f: &Obj, e: &Rc<SimpEnv>, ctx: &mut SimpCtx, root: Expr) -> R<crate::meta::R<Obj<T>>> {
    let depth = ctx.discharge_depth;
    let prof = rt.profile.is_some() || rt.trace_frames;
    let t0 = if prof { crate::instr::count() } else { 0 };
    let root_only = [root];
    let mut roots = std::borrow::Cow::Borrowed(root_only.as_slice());
    super::postponed::extend_roots(&mut rt.elab().m, &mut roots);
    let contextual = match &ctx.lean_env {
        Some(lean) if ctx.local.len() > lean.initial_locals =>
            Some(contextual_theorems(rt, ctx, e, lean.initial_locals, roots.to_mut())?),
        _ => None,
    };
    let ms = e.ms_ref.borrow();
    let postponed_empty_before = rt.elab().m.postponed_levels().is_empty();
    let ms_postponed_before = ms.with_value(rt, |st| st.postponed().to_owned());
    let ms_postponed_empty = ms_postponed_before.borrow().size().small() == Some(0);
    if !(postponed_empty_before && ms_postponed_empty) {
        let postponed = rt.elab().m.postponed_levels().to_vec();
        super::postponed::write_state(rt, ms, &postponed, None, e.core_ctx.borrow(), e.meta_ctx.borrow())?;
    }
    let (mctx, checkpoint) = state::run_callback_context(rt, e.id(), &roots)?;
    let c = rt.elab().m.lctx();
    let result = (|| -> R<_> {
        state::publish_context(rt, ms, mctx)?;
        let meta_ctx_obj = {
            let cached = e.last_meta_ctx.borrow().as_ref().and_then(|(lc, mc)| (*lc == c).then(|| mc.clone()));
            match cached {
                Some(mc) => mc,
                None => {
                    let lctx = state::lean_lctx(rt, c)?;
                    let insts = state::lean_insts(rt, c)?;
                    let mut m = e.meta_ctx.clone().into_mut();
                    m.set_lctx(lctx);
                    m.set_local_instances(insts);
                    let mc = m.into_obj();
                    *e.last_meta_ctx.borrow_mut() = Some((c, mc.clone()));
                    mc
                }
            }
        };
        let sctx_obj = if contextual.is_none() && e.sctx.borrow().discharge_depth() == depth && e.sctx.borrow().in_d_simp() == ctx.in_dsimp {
            e.sctx.clone()
        } else {
            let mut s = e.sctx.clone().into_mut();
            if let Some(thms) = contextual {
                s.set_simp_theorems(thms);
            }
            s.set_discharge_depth(depth);
            s.set_in_d_simp(ctx.in_dsimp);
            s.into_obj()
        };
        let arg = boundary::lean_expr(&mut rt.host, root);
        let core_ctx = boundary::core_at_depth(e.core_ctx.borrow(), rt.elab().m.recursion_depth().current);
        let t1 = if prof { crate::instr::count() } else { 0 };
        let used_before = e.sref.borrow().with_value(rt, |s| s.used_theorems().to_owned());
        boundary::decl_ngen_to_core(rt, e.cs_ref.borrow())?;
        boundary::flush_refused_exponents(rt, core_ctx.borrow(), e.cs_ref.borrow())?;
        // The run's context goes with the callback, for the steps it continues the run with; it comes back after.
        rt.host.simp_runs.push(ActiveRun {
            methods: e.methods.borrow().addr(),
            sref: e.sref.borrow().addr(),
            simp_theorems: sctx_obj.borrow().simp_theorems().addr(),
            config: sctx_obj.borrow().config().addr(),
            lctx: c,
            ctx: std::mem::take(ctx),
        });
        let args = [arg.erase(), e.methods.clone(), sctx_obj.erase(), e.sref.clone().erase(), meta_ctx_obj.erase(), e.ms_ref.clone().erase(),
            core_ctx.erase(), e.cs_ref.clone().erase(), Obj::scalar(0)];
        let r: R<Obj<lean::EstOut<Any, Any, T>>> = rt.apply_obj(f.clone(), args);
        *ctx = rt.host.simp_runs.pop().expect("the callback's run").ctx;
        let ngen_back = boundary::decl_ngen_from_core(&mut rt.host, e.cs_ref.borrow());
        let r = ngen_back.and(r)?;
        // The callback shares the run's `Simp.State`: what Lean code recorded as used in it (a `simp` of its own, run
        // with other methods) is the run's.
        let used_changed = !e.sref.borrow().with_value(rt, |s| s.used_theorems().same(used_before.borrow()));
        if used_changed {
            let used0 = used_before.borrow().field(1).downcast::<Nat>().ok().and_then(|n| n.small()).unwrap_or(0);
            for o in simp_used_since(rt, e.sref.borrow(), used0)? {
                ctx.stats.used.insert(o);
            }
        }
        let t2 = if prof { crate::instr::count() } else { 0 };
        let mctx = ms.with_value(rt, |st| st.mctx().to_owned());
        state::sync(rt, mctx.borrow())?;
        Ok((r, t1, t2))
    })();
    rt.elab().m.set_lctx(c);
    state::run_callback_left(rt, e.id(), checkpoint, result.is_ok());
    let (r, t1, t2) = result?;
    let ms_postponed_same = ms.with_value(rt, |st| st.postponed().same(ms_postponed_before.borrow()));
    if !(postponed_empty_before && ms_postponed_empty && ms_postponed_same) {
        let (_, postponed) = super::postponed::read_state(rt, ms)?;
        rt.elab().m.replace_postponed_levels(postponed);
    }
    let cb = &mut rt.host.simp_counts.callbacks;
    cb.0 += 1;
    if prof {
        cb.1 += t1 - t0;
        cb.2 += t2 - t1;
        cb.3 += crate::instr::count() - t2;
    }
    match r.into_result() {
        Ok(v) => Ok(Ok(v)),
        Err(ex) => Ok(Err(super::frame::exception(rt, ex.borrow())?)),
    }
}

/// How many theorems the `Simp.State` in `sref` records as used.
fn simp_used_count<C: Core>(rt: &mut Rt<H<C>>, sref: Ref<'_, StRef<lean::MetaSimpState>>) -> R<usize> {
    let s = sref.get_owned();
    let n = lean_rt::calls::simp_used_count(rt, s.borrow())?;
    Ok(n.borrow().small().expect("a used theorem count"))
}

/// The theorems the `Simp.State` in `sref` records as used from the `n`th on, in order.
fn simp_used_since<C: Core>(rt: &mut Rt<H<C>>, sref: Ref<'_, StRef<lean::MetaSimpState>>, n: usize) -> R<Vec<crate::elab::simp_stats::Origin>> {
    let s = sref.get_owned();
    let os = lean_rt::calls::simp_used_since(rt, s.borrow(), Obj::<Nat>::small(n))?;
    os.borrow().iter().map(|o| native_origin(rt, o)).collect()
}

/// Lean's `Simp.Origin` (borrowed) as a native origin.
fn native_origin<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_, lean::SimpOrigin>) -> R<crate::elab::simp_stats::Origin> {
    use crate::elab::simp_stats::Origin;
    Ok(match o.view() {
        SimpOriginView::Decl(d) => Origin::Decl { name: native_name_ref(&mut rt.host, d.decl_name()), post: d.post() != 0, inv: d.inv() != 0 },
        SimpOriginView::Fvar(x) => match rt.host.hs.fvar_of.get(&NameRef(x.fvar_id())) {
            Some(&id) => Origin::Fvar(id),
            None => Origin::Other(native_name_ref(&mut rt.host, x.fvar_id())),
        },
        SimpOriginView::Stx(x) => Origin::Stx { id: native_name_ref(&mut rt.host, x.id_()), stx: super::syntax::of_lean(&mut rt.host, x.ref_().erase())? },
        SimpOriginView::Other(x) => Origin::Other(native_name_ref(&mut rt.host, x.name())),
    })
}

fn engine<C: Core, T>(r: R<crate::meta::R<T>>) -> crate::meta::R<T> {
    r.unwrap_or_else(|t| Err(crate::meta::Ex::error(format!("meta layer: {}", t.0))))
}

impl<C: Core> Elab<C> {
    pub(crate) fn lean_meta_discharge(&mut self, h: &LeanDisch, ctx: &mut SimpCtx, ty: Expr) -> crate::meta::R<Option<Expr>> {
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let r = engine::<C, _>(callback::<C, Opt<lean::Expr>>(rt, &h.0, ctx, ty))?;
        match r.borrow().get() {
            Some(p) => Ok(Some(engine::<C, _>(to_expr(&mut rt.host, p.erase()).map(Ok))?)),
            None => Ok(None),
        }
    }

    /// The Lean simprocs a native `simp` call uses, as Lean's `mkSimpContext` and `elabSimpArgs` compute them
    /// (`Elab/Tactic/Simp.lean:444–471`, `Simproc.lean:266–274, 423–444`): built in a single `simprocsArray`
    /// call (which resolves `getSimprocExtension?` aliases and runs Lean's `SimprocsArray.add` with in-place
    /// `DiscrTree` deduplication), then applying ordered per-table erasures from `actions`.
    pub(crate) fn lean_meta_simprocs(&mut self, ctx: &mut SimpCtx, only: bool, actions: &[crate::elab::simp_args::SimprocArg]) -> crate::meta::R<()> {
        use crate::elab::simp_args::SimprocArg;
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let r = (|| -> R<crate::meta::R<()>> {
            let module = rt.elab().module;
            let env_root = env::environment(rt, module)?;
            if ctx.user_congr {
                let state = lean_rt::calls::simp_congr_theorems_in(rt, env_root.ref_handle().to_owned())?;
                ctx.congr_view = Some(congr_view(rt, state)?);
            }
            let opts = super::options::caller(rt)?;
            let sets: Vec<Name> = actions.iter().filter_map(|a| match *a {
                SimprocArg::Ext(n) => Some(n),
                _ => None,
            }).collect();
            let listed: Vec<(Name, bool)> = actions.iter().filter_map(|a| match *a {
                SimprocArg::Add { name, post } => Some((name, post)),
                _ => None,
            }).collect();
            let (sets_n, listed_n) = (sets.len(), listed.len());
            let lean_sets: Vec<_> = sets.iter().map(|&n| super::syntax::lean_name_owned(&mut rt.host, n)).collect();
            let lean_listed: Vec<_> = listed.iter()
                .map(|&(n, post)| Obj::pair(super::syntax::lean_name_owned(&mut rt.host, n), Obj::scalar(post as usize)))
                .collect();
            let out = lean_rt::calls::simprocs_array(
                rt, !only, Obj::array_of(lean_sets.into_iter()), Obj::array_of(lean_listed.into_iter()),
                env_root.ref_handle().to_owned(), opts, Erased,
            )?;
            let ex = super::io_value(rt, out, "the simprocs array")?;
            let simprocs = match ex.borrow().view() {
                lean::ExceptView::Error(e) => return Ok(Err(crate::meta::Ex::error(e.field0().as_str().to_string()))),
                lean::ExceptView::Ok(v) => v.field0(),
            };
            let map = lean_rt::calls::simproc_extension_map_ref(rt)?;
            let (sp_bases, _) = bases(rt, map.clone(), env_root.ref_handle())?;
            let has_erase = actions.iter().any(|a| matches!(a, SimprocArg::Erase(_)));
            if !has_erase {
                ctx.simprocs = false;
                ctx.erased_simprocs.clear();
                ctx.listed_simprocs.clear();
                ctx.native_phases.clear();
                for sp in simprocs.iter() {
                    let s = match cached_simprocs_of(rt, sp, &sp_bases) {
                        Ok(s) => s,
                        Err(m) => return Ok(Err(crate::meta::Ex::error(m))),
                    };
                    add_simprocs(ctx, &s);
                }
                for &(name, post) in &listed {
                    ctx.listed_simprocs.insert(name);
                    ctx.native_phases.insert((name, post));
                }
            } else {
                let map_val = map.borrow().get_owned();
                let registered_exts: rustc_hash::FxHashSet<Name> = hashmap_entries(map_val.borrow())
                    .into_iter()
                    .map(|(k, _)| native_name_ref(&mut rt.host, k))
                    .collect();
                let ext_active: Vec<bool> = sets.iter()
                    .map(|&n| is_registered_simproc_ext(&mut rt.elab().m.st().names, &registered_exts, n))
                    .collect();
                let mut fetched = Vec::with_capacity(simprocs.len());
                for sp in simprocs.iter() {
                    let s = match cached_simprocs_of(rt, sp, &sp_bases) {
                        Ok(s) => s,
                        Err(m) => return Ok(Err(crate::meta::Ex::error(m))),
                    };
                    fetched.push(s);
                }
                let tables: Vec<_> = fetched.iter().map(|s| (s.default, s.natives.as_slice(), simproc_table_of(s))).collect();
                apply_simproc_action_erasures(ctx, tables, &ext_active, actions);
            }
            if rt.trace_frames {
                let names = &rt.elab().m.st_ref().names;
                let procs: Vec<String> = ctx.lean_simproc_tables.iter()
                    .flat_map(|t| t.procs.iter())
                    .map(|s| names.display(s.name).to_string())
                    .collect();
                eprintln!("[simp] simprocs (only {only}, sets {}, listed {}): {}", sets_n, listed_n, procs.join(" "));
            }
            Ok(Ok(()))
        })();
        drop(meta);
        engine::<C, _>(r)
    }

    /// Whether Lean registers a simp extension (`getSimpExtension?`) or a simproc extension
    /// (`Simp.getSimprocExtension?`) under the name `n`: a simp set `simp`'s arguments may name.
    pub(crate) fn lean_meta_simp_ext_registered(&mut self, n: Name) -> crate::meta::R<bool> {
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let r = (|| -> R<crate::meta::R<bool>> {
            let simp = lean_rt::calls::simp_extension_map_ref(rt)?.borrow().get_owned();
            let simprocs = lean_rt::calls::simproc_extension_map_ref(rt)?.borrow().get_owned();
            let mut names = hashmap_entries(simp.borrow()).into_iter().map(|(k, _)| k)
                .chain(hashmap_entries(simprocs.borrow()).into_iter().map(|(k, _)| k));
            Ok(Ok(names.any(|k| native_name_ref(&mut rt.host, k) == n)))
        })();
        drop(meta);
        engine::<C, _>(r)
    }

    /// The extension's name of simp set `n` (Lean's `getSimpExtension?`), when one is registered.
    pub(crate) fn lean_simp_extension_name(&mut self, n: Name) -> crate::meta::R<Option<Name>> {
        let Some(mut meta) = super::Meta::enter(self) else { return Ok(None) };
        let rt = &mut meta.rt;
        let r = (|| -> R<Option<Name>> {
            let ln = super::syntax::lean_name_owned(&mut rt.host, n);
            let out = lean_rt::calls::simp_extension_name(rt, ln.borrow(), Erased)?;
            let o = super::io_value(rt, out, "a simp set's extension")?;
            Ok(o.borrow().get().map(|n| native_name_ref(&mut rt.host, n)))
        })();
        drop(meta);
        r.map_err(|lean_rt::interp::Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))
    }

    /// Whether `n` is a simproc (Lean's `Simp.isSimproc`): a declaration with simproc keys, of the module or an
    /// imported one, or a builtin simproc.
    pub(crate) fn lean_meta_is_simproc(&mut self, n: Name) -> crate::meta::R<bool> {
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let r = (|| -> R<crate::meta::R<bool>> {
            let module = rt.elab().module;
            let env_root = env::environment(rt, module)?;
            let opts = super::options::caller(rt)?;
            let ln = super::syntax::lean_name_owned(&mut rt.host, n);
            let out = lean_rt::calls::is_simproc_decl(rt, ln, env_root.ref_handle().to_owned(), opts, Erased)?;
            let b = super::io_value(rt, out, "Simp.isSimproc")?;
            Ok(Ok(b.borrow().unbox() != 0))
        })();
        drop(meta);
        engine::<C, _>(r)
    }

    pub(crate) fn lean_meta_simproc(&mut self, h: &LeanSimproc, ctx: &mut SimpCtx, e: Expr) -> crate::meta::R<Step> {
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let result = (|| {
            if rt.trace_frames {
                eprintln!("[simp] simproc {}", rt.elab().m.st_ref().names.display(h.name));
            }
            if h.dsimp {
                let r = engine::<C, _>(callback::<C, lean::TransformStep>(rt, &h.h, ctx, e))?;
                return engine::<C, _>(transform_step(rt, r.borrow()).map(Ok));
            }
            let r = engine::<C, _>(callback::<C, lean::MetaSimpStep>(rt, &h.h, ctx, e))?;
            let s = (|| -> R<Step> {
                let res = |rt: &mut Rt<H<C>>, o: Ref<'_, lean::MetaSimpResult>| -> R<SRes> {
                    let ex = to_expr(&mut rt.host, o.expr().erase())?;
                    let proof = match o.proof().get() {
                        Some(p) => Some(to_expr(&mut rt.host, p.erase())?),
                        None => None,
                    };
                    // `SimprocEntry.try` applies `Result.addExtraArgs`, which makes a cacheable result.
                    Ok(SRes::new(ex, proof))
                };
                Ok(match r.borrow().view() {
                    lean::MetaSimpStepView::Done(d) => Step::Done(res(rt, d.r())?),
                    lean::MetaSimpStepView::Visit(v) => Step::Visit(res(rt, v.e())?),
                    lean::MetaSimpStepView::Continue(c) => Step::Continue(match c.e().get() {
                        Some(o) => Some(res(rt, o)?),
                        None => None,
                    }),
                })
            })();
            engine::<C, _>(s.map(Ok))
        })();
        drop(meta);
        result
    }

    pub(crate) fn lean_meta_dsimproc(&mut self, h: &LeanSimproc, ctx: &mut SimpCtx, e: Expr) -> crate::meta::R<Step> {
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let result = (|| {
            if rt.trace_frames {
                eprintln!("[simp] dsimproc {}", rt.elab().m.st_ref().names.display(h.name));
            }
            let r = engine::<C, _>(callback::<C, lean::TransformStep>(rt, &h.h, ctx, e))?;
            engine::<C, _>(transform_step(rt, r.borrow()).map(Ok))
        })();
        drop(meta);
        result
    }

    pub(crate) fn lean_meta_method(&mut self, h: &LeanFn, ctx: &mut SimpCtx, e: Expr, dsimp: bool) -> crate::meta::R<Step> {
        let mut meta = super::Meta::enter(self).expect("the meta layer runs the simp that calls back");
        let rt = &mut meta.rt;
        let result = (|| {
            if dsimp {
                let r = engine::<C, _>(callback::<C, lean::TransformStep>(rt, h, ctx, e))?;
                return engine::<C, _>(transform_step(rt, r.borrow()).map(Ok));
            }
            let r = engine::<C, _>(callback::<C, lean::MetaSimpStep>(rt, h, ctx, e))?;
            let s = (|| -> R<Step> {
                let res = |rt: &mut Rt<H<C>>, o: Ref<'_, lean::MetaSimpResult>| -> R<SRes> {
                    let ex = to_expr(&mut rt.host, o.expr().erase())?;
                    let proof = match o.proof().get() {
                        Some(p) => Some(to_expr(&mut rt.host, p.erase())?),
                        None => None,
                    };
                    let mut sr = SRes::new(ex, proof);
                    sr.cache = o.cache();
                    Ok(sr)
                };
                Ok(match r.borrow().view() {
                    lean::MetaSimpStepView::Done(d) => Step::Done(res(rt, d.r())?),
                    lean::MetaSimpStepView::Visit(v) => Step::Visit(res(rt, v.e())?),
                    lean::MetaSimpStepView::Continue(c) => Step::Continue(match c.e().get() {
                        Some(o) => Some(res(rt, o)?),
                        None => None,
                    }),
                })
            })();
            engine::<C, _>(s.map(Ok))
        })();
        drop(meta);
        result
    }
}

/// A `TransformStep` as a step without proofs.
fn transform_step<C: Core>(rt: &mut Rt<H<C>>, r: Ref<'_, lean::TransformStep>) -> R<Step> {
    let same = |rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>| -> R<SRes> { Ok(SRes::same(to_expr(&mut rt.host, e.erase())?)) };
    Ok(match r.view() {
        lean::TransformStepView::Done(d) => Step::Done(same(rt, d.e())?),
        lean::TransformStepView::Visit(v) => Step::Visit(same(rt, v.e())?),
        lean::TransformStepView::Continue(c) => Step::Continue(match c.e().get() {
            Some(e) => Some(same(rt, e)?),
            None => None,
        }),
    })
}

use crate::expr::Expr;

/// Release the bounded cache of native conversions and the source states it retains.
pub(super) fn clear_simprocs_cache<C: Core>(rt: &mut Rt<H<C>>) {
    rt.host.simprocs_cache.clear();
}

/// The native run a `SimpM` call with the methods `methods` continues: the innermost one whose callback received them.
fn active_run<C: Core, T>(rt: &Rt<H<C>>, methods: Ref<'_, T>) -> Option<usize> {
    rt.host.simp_runs.iter().rposition(|r| r.methods == methods.addr())
}

/// Run `f` on the native run `ctx` with the step's expression `e` and its `MetaM` references `m` (borrowed) as
/// `mainCore` runs the native simp: Lean's metavariable context synchronized in, and back with what the engine added
/// (`roots` of the value).
fn continue_run<'a, C: Core, T>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, m: boundary::MetaRefs<'a>, active: usize, roots: impl Fn(&T) -> Vec<Expr>,
    f: impl FnOnce(&mut Elab<C>, &mut SimpCtx, Expr) -> crate::meta::R<T>) -> R<(boundary::ExitedMeta<'a>, crate::meta::R<T>)> {
    let old = m.enter(rt)?;
    // The step's callbacks continue the caller's context: a run's callbacks through the run's callback context, a
    // native simp tactic's through its callback frames. The caller then goes on from what they left of it.
    enum Callers {
        Run(usize),
        Frames(usize, Obj<lean_rt::views::MetavarContext>, u64),
    }
    let mut ctx = std::mem::take(&mut rt.host.simp_runs[active].ctx);
    let callers = match ctx.lean_env.as_ref().map(|e| e.run.id()) {
        Some(run) => {
            state::run_entered(rt, run);
            Callers::Run(run)
        }
        None => {
            let n = rt.host.sync.versions.len();
            // The entry checkpoint, pinned while the step adds versions after it.
            let v0 = rt.host.sync.versions[n - 1].context().to_owned();
            Callers::Frames(n, v0, state::continue_caller_in_callbacks(rt))
        }
    };
    let outer_core = rt.host.replace_core_state(Some(m.csref.to_owned()));
    let r = super::overlay::with_core(rt, m.csref, |rt| {
        Ok(match boundary::decl_ngen_from_core(&mut rt.host, m.csref) {
            Ok(()) => {
                let r = match to_expr(&mut rt.host, e.erase()) {
                    Ok(e) => f(rt.elab(), &mut ctx, e),
                    Err(t) => Err(crate::meta::Ex::error(format!("meta layer: {}", t.0))),
                };
                if let Err(t) = boundary::decl_ngen_to_core(rt, m.csref) {
                    Err(crate::meta::Ex::error(format!("meta layer: {}", t.0)))
                } else {
                    r
                }
            }
            Err(t) => Err(crate::meta::Ex::error(format!("meta layer: {}", t.0))),
        })
    }).unwrap_or_else(|t| Err(crate::meta::Ex::error(format!("meta layer: {}", t.0))));
    rt.host.replace_core_state(outer_core);
    rt.host.simp_runs[active].ctx = ctx;
    let m = match callers {
        Callers::Run(run) => state::run_left(rt, run),
        Callers::Frames(n, v0, caller) => {
            state::truncate(rt, n);
            match state::callback_context_after(rt, caller) {
                Some(m) => { drop(v0); m }
                None => v0,
            }
        }
    };
    let rs = r.as_ref().map(&roots).unwrap_or_default();
    let caller = boundary::leave_from(rt, old, &rs, m)?;
    Ok((caller, r))
}

/// The `EIO` result of a native step: `ok` with `v`, or the error thrown.
fn step_out<C: Core, T, U: lean_rt::verified::Shape>(rt: &mut Rt<H<C>>, caller: boundary::ExitedMeta<'_>, r: crate::meta::R<T>, v: impl FnOnce(&mut Rt<H<C>>, T) -> Obj<U>) -> R<Obj<IoResult<U>>> {
    match r {
        Ok(x) => Ok(Obj::<IoResult<U>>::ok(v(rt, x))),
        Err(e) => caller.ex_result(rt, e),
    }
}

fn res_roots(r: &SRes) -> Vec<Expr> {
    std::iter::once(r.expr).chain(r.proof).collect()
}

/// A `Simp.Step`.
fn lean_step<C: Core>(rt: &mut Rt<H<C>>, s: Step) -> Obj<lean::MetaSimpStep> {
    match s {
        Step::Done(r) => Obj::<lean::MetaSimpStep>::done(lean_result(rt, r)),
        Step::Visit(r) => Obj::<lean::MetaSimpStep>::visit(lean_result(rt, r)),
        Step::Continue(r) => Obj::<lean::MetaSimpStep>::continue_(match r {
            Some(r) => Obj::some(lean_result(rt, r)),
            None => Obj::none(),
        }),
    }
}

fn step_roots(s: &Step) -> Vec<Expr> {
    match s {
        Step::Done(r) | Step::Visit(r) | Step::Continue(Some(r)) => res_roots(r),
        Step::Continue(None) => Vec::new(),
    }
}


/// Push `used` theorems from a nested `Simp.simp`/`Simp.dsimp` back into Lean's `Simp.State` ref so that
/// Lean-side `save`/`restore` (e.g. `Simp.discharge?'` discarding lemmas from an unsuccessful discharge)
/// rolls them back cleanly before the enclosing `callback_in` reads `sref.usedTheorems`.
fn record_used_in_sref<C: Core>(
    rt: &mut Rt<H<C>>,
    sref: Ref<'_, StRef<lean::MetaSimpState>>,
    used: crate::elab::simp_stats::UsedSimps,
) -> R<()> {
    if used.is_empty() {
        return Ok(());
    }
    let used_arr = Obj::<Array<lean::SimpOrigin>>::array_of(
        used.to_array().into_iter().map(|o| lean_origin(rt, &[], &o)),
    );
    let empty_used_counts = Obj::<Array<Prod<lean::SimpOrigin, Nat>>>::array_of(std::iter::empty());
    let empty_tried = Obj::<Array<Prod<lean::SimpOrigin, Nat>>>::array_of(std::iter::empty());
    let empty_congr = Obj::<Array<Prod<lean::Name, Nat>>>::array_of(std::iter::empty());
    let empty_bad = Obj::<Array<BadKey>>::array_of(std::iter::empty());
    let cur = sref.get_owned();
    let steps = cur.borrow().num_steps().to_owned();
    let updated = lean_rt::calls::simp_state_with(
        rt, cur, used_arr.borrow(), empty_used_counts.borrow(),
        empty_tried.borrow(), empty_congr.borrow(), empty_bad.borrow(), steps,
    )?;
    let _ = sref.swap(rt, updated)?;
    Ok(())
}

lean_rt::prim! {
    /// `Simp.simp e` (`simpImpl`) in `SimpM`: the native run's simp when the methods are a native run's, else Lean's.
    fn simp_impl[C: Core](rt: H<C>) for lean_rt::overrides::SimpImpl => (e, methods, ctx, sref, mctx, msref, cctx, csref, w) -> Obj<lean_rt::views::EstOut<Any, Any, lean::MetaSimpResult>> {
        let Some(run) = active_run(rt, methods.borrow()) else {
            return rt.fallback_fn((e, methods, ctx, sref, mctx, msref, cctx, csref, w));
        };
        let ar = &rt.host.simp_runs[run];
        if sref.borrow().addr() != ar.sref
            || ctx.borrow().simp_theorems().addr() != ar.simp_theorems
            || ctx.borrow().config().addr() != ar.config
        {
            return rt.fallback_fn((e, methods, ctx, sref, mctx, msref, cctx, csref, w));
        }
        let outer_lctx = ar.lctx;
        let call_depth = ctx.borrow().discharge_depth();
        let call_in_dsimp = ctx.borrow().in_d_simp();
        let mut delta_used = crate::elab::simp_stats::UsedSimps::default();
        let (caller, r) = continue_run(rt, e.borrow(), boundary::MetaRefs::of(&mctx, &msref, &cctx, &csref), run, res_roots, |m, rctx, e| {
            let outer_depth = std::mem::replace(&mut rctx.discharge_depth, call_depth);
            let outer_in_dsimp = std::mem::replace(&mut rctx.in_dsimp, call_in_dsimp);
            let saved_used = std::mem::take(&mut rctx.stats.used);
            let saved_cache = (call_depth > outer_depth || m.m.lctx() != outer_lctx).then(|| rctx.take_caches());
            let res = m.simp(rctx, e);
            if let Some(cache) = saved_cache {
                rctx.set_caches(cache);
            }
            delta_used = std::mem::replace(&mut rctx.stats.used, saved_used);
            rctx.discharge_depth = outer_depth;
            rctx.in_dsimp = outer_in_dsimp;
            res
        })?;
        if r.is_ok() {
            record_used_in_sref(rt, sref.borrow(), delta_used)?;
        }
        step_out(rt, caller, r, lean_result)
    }
}

lean_rt::prim! {
    /// `Simp.dsimp e` (`dsimpImpl`), as `simp_impl`.
    fn dsimp_impl[C: Core](rt: H<C>) for lean_rt::overrides::DsimpImpl => (e, methods, ctx, sref, mctx, msref, cctx, csref, w) -> Obj<lean_rt::views::EstOut<Any, Any, lean::Expr>> {
        let Some(run) = active_run(rt, methods.borrow()) else {
            return rt.fallback_fn((e, methods, ctx, sref, mctx, msref, cctx, csref, w));
        };
        let ar = &rt.host.simp_runs[run];
        if sref.borrow().addr() != ar.sref
            || ctx.borrow().simp_theorems().addr() != ar.simp_theorems
            || ctx.borrow().config().addr() != ar.config
        {
            return rt.fallback_fn((e, methods, ctx, sref, mctx, msref, cctx, csref, w));
        }
        let outer_lctx = ar.lctx;
        let call_depth = ctx.borrow().discharge_depth();
        let call_in_dsimp = ctx.borrow().in_d_simp();
        let mut delta_used = crate::elab::simp_stats::UsedSimps::default();
        let (caller, r) = continue_run(rt, e.borrow(), boundary::MetaRefs::of(&mctx, &msref, &cctx, &csref), run, |&e| vec![e], |m, rctx, e| {
            let outer_depth = std::mem::replace(&mut rctx.discharge_depth, call_depth);
            let outer_in_dsimp = std::mem::replace(&mut rctx.in_dsimp, call_in_dsimp);
            let saved_used = std::mem::take(&mut rctx.stats.used);
            let saved_dsimp = (m.m.lctx() != outer_lctx).then(|| std::mem::take(&mut rctx.dsimp_cache));
            let res = m.dsimp(rctx, e);
            if let Some(cache) = saved_dsimp {
                rctx.dsimp_cache = cache;
            }
            delta_used = std::mem::replace(&mut rctx.stats.used, saved_used);
            rctx.discharge_depth = outer_depth;
            rctx.in_dsimp = outer_in_dsimp;
            res
        })?;
        if r.is_ok() {
            record_used_in_sref(rt, sref.borrow(), delta_used)?;
        }
        step_out(rt, caller, r, |rt, e| boundary::lean_expr(&mut rt.host, e))
    }
}

lean_rt::prim! {
    /// `Leap.nativeSimpStep kind e`: the native run's `pre` (`kind` 0) or `post` step.
    fn native_simp_step[C: Core](rt: H<C>) for lean_rt::overrides::NativeSimpStep => (kind, e, methods, ctx, sref, mctx, msref, cctx, csref, w) -> Obj<lean_rt::views::EstOut<Any, Any, lean::MetaSimpStep>> {
        let Some(run) = active_run(rt, methods) else {
            return rt.fallback_fn((kind, e, methods, ctx, sref, mctx, msref, cctx, csref, w));
        };
        let post = kind.small() != Some(0);
        let m = boundary::MetaRefs { ctx: mctx, sref: msref, cctx, csref };
        let (caller, r) = continue_run(rt, e.borrow(), m, run, step_roots, |m, ctx, e| if post { m.simp_post(ctx, e) } else { m.simp_pre(ctx, e) })?;
        step_out(rt, caller, r, lean_step)
    }
}

lean_rt::prim! {
    /// `Leap.nativeDischarge e`: the native run's discharger.
    fn native_discharge[C: Core](rt: H<C>) for lean_rt::overrides::NativeDischarge => (e, methods, ctx, sref, mctx, msref, cctx, csref, w) -> Obj<lean_rt::views::EstOut<Any, Any, lean_rt::view::Opt<lean::Expr>>> {
        let Some(run) = active_run(rt, methods) else {
            return rt.fallback_fn((e, methods, ctx, sref, mctx, msref, cctx, csref, w));
        };
        let m = boundary::MetaRefs { ctx: mctx, sref: msref, cctx, csref };
        let (caller, r) = continue_run(rt, e.borrow(), m, run, |p: &Option<Expr>| p.iter().copied().collect(), |m, ctx, e| m.discharge_proof(ctx, e))?;
        step_out(rt, caller, r, lean_opt_expr)
    }
}

/// Walk a `PersistentHashMap Origin Nat` root node (`UsedSimps.map`), collecting `.decl` origins with their
/// first-use indices and noting whether any non-`.decl` origin (such as `.fvar`) is present.
fn collect_used_simp_decls(
    node: Ref<'_, PhmNode<lean::SimpOrigin, Nat>>,
    decls: &mut Vec<(usize, Obj<lean::SimpOrigin>)>,
    has_non_decl: &mut bool,
) {
    match node.view() {
        lean::PhmNodeView::Entries(es) => {
            for entry in es.es().iter() {
                match entry.view() {
                    lean::PhmEntryView::Null => {}
                    lean::PhmEntryView::Entry(e) => {
                        let origin = e.key();
                        if matches!(origin.view(), lean::SimpOriginView::Decl(_)) {
                            decls.push((e.val().small().unwrap_or(usize::MAX), origin.to_owned()));
                        } else {
                            *has_non_decl = true;
                        }
                    }
                    lean::PhmEntryView::Ref(r) => collect_used_simp_decls(r.node(), decls, has_non_decl),
                }
            }
        }
        lean::PhmNodeView::Collision(c) => {
            let ks = c.ks();
            let vs = c.vs();
            for i in 0..ks.len() {
                let origin = ks.get(i).expect("collision key");
                if matches!(origin.view(), lean::SimpOriginView::Decl(_)) {
                    let idx = vs.get(i).expect("collision value").small().unwrap_or(usize::MAX);
                    decls.push((idx, origin.to_owned()));
                } else {
                    *has_non_decl = true;
                }
            }
        }
    }
}

/// Rebuild `s` with a `UsedSimps` containing only its `.decl` origins (inserted in first-use order) when non-`.decl`
/// origins (such as `.fvar`) are present alongside at least two declarations, so internal `FVarId` numbering cannot
/// split hash-map buckets and reorder recorded extra module uses.
fn decl_only_simp_state<C: Core>(
    rt: &mut Rt<H<C>>,
    s: Ref<'_, lean::MetaSimpState>,
) -> R<Option<Obj<lean::MetaSimpState>>> {
    let used_theorems = s.used_theorems();
    if used_theorems.is_scalar() || used_theorems.num_objs() < 1 {
        return Ok(None);
    }
    let Ok(map) = used_theorems.field(0).downcast::<PhmNode<lean::SimpOrigin, Nat>>() else {
        return Ok(None);
    };
    let mut decls = Vec::new();
    let mut has_non_decl = false;
    collect_used_simp_decls(map, &mut decls, &mut has_non_decl);
    if !has_non_decl || decls.len() < 2 {
        return Ok(None);
    }
    decls.sort_unstable_by_key(|(idx, _)| *idx);
    let used_arr = Obj::<Array<lean::SimpOrigin>>::array_of(decls.into_iter().map(|(_, o)| o));
    let empty_map = Obj::<PhmNode<lean::SimpOrigin, Nat>>::entries(
        Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<lean::SimpOrigin, Nat, PhmNode<lean::SimpOrigin, Nat>>>::null())),
    );
    let empty_used = Obj::ctor::<2>(0, [empty_map.erase(), Obj::scalar(0)], 0);
    let num_steps = s.num_steps().to_owned();
    let empty_state = Obj::<lean::MetaSimpState>::new(
        s.cache().to_owned(),
        s.congr_cache().to_owned(),
        s.dsimp_cache().to_owned(),
        empty_used,
        num_steps.clone(),
        s.diag().to_owned(),
    );
    let empty_used_counts = Obj::<Array<Prod<lean::SimpOrigin, Nat>>>::empty();
    let empty_tried = Obj::<Array<Prod<lean::SimpOrigin, Nat>>>::empty();
    let empty_congr = Obj::<Array<Prod<lean::Name, Nat>>>::empty();
    let empty_bad = Obj::<Array<BadKey>>::empty();
    let rebuilt = lean_rt::calls::simp_state_with(
        rt, empty_state, used_arr.borrow(), empty_used_counts.borrow(),
        empty_tried.borrow(), empty_congr.borrow(), empty_bad.borrow(), num_steps,
    )?;
    Ok(Some(rebuilt))
}

lean_rt::prim! {
    /// `_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.recordSimpUses`: keep only `.decl` origins in
    /// `usedTheorems` when forwarding to Lean so `FVarId` numbering cannot reorder extra module uses.
    fn record_simp_uses_override[C: Core](rt: H<C>) for lean_rt::overrides::SimpRecordSimpUses => (s, mctx, msref, cctx, csref, w) -> Obj<lean_rt::views::EstOut<Any, Any, Any>> {
        if let Some(rebuilt) = decl_only_simp_state(rt, s)? {
            return rt.fallback_fn((rebuilt.borrow(), mctx, msref, cctx, csref, w));
        }
        rt.fallback_fn((s, mctx, msref, cctx, csref, w))
    }
}

/// Native mirror of `Lean.Meta.Symm.symmExt`'s active `DiscrTree Name`, cached by root identity.
pub(in crate::elab) struct SymmTrie {
    pub trie: crate::meta::discr::Trie,
    pub names: Vec<Name>,
}

/// Result of reading `Lean.Meta.Symm.symmExt` into a native `SymmTrie`.
#[derive(Clone)]
pub(in crate::elab) enum SymmLookup {
    /// Meta layer or `symmExt` is unavailable.
    Missing,
    /// Active `symmExt` contains a key `native_key` cannot represent; caller must fall back to Lean.
    Unsupported,
    /// Complete native mirror matching `symmExt`'s active state.
    Ready(Rc<SymmTrie>),
}

/// Decode `node` into `out`/`names`. Returns `Ok(false)` if any key cannot be represented natively.
fn decode_symm_trie<C: Core>(
    rt: &mut Rt<H<C>>,
    node: Ref<'_, DiscrTrie<lean::Name>>,
    path: &mut Vec<Key>,
    out: &mut crate::meta::discr::Trie,
    names: &mut Vec<Name>,
) -> R<bool> {
    let Some(concrete) = node.try_concrete() else {
        return trap("non-concrete symmExt trie node");
    };
    match concrete {
        lean_rt::containers::ConcreteDiscrTrie::Chain { key, child } => {
            let Ok(k) = native_key(rt, key) else { return Ok(false) };
            path.push(k);
            let ok = decode_symm_trie(rt, child, path, out, names)?;
            path.pop();
            if !ok {
                return Ok(false);
            }
        }
        lean_rt::containers::ConcreteDiscrTrie::Node { vs, children } => {
            for v in vs.iter() {
                let name = native_name_ref(&mut rt.host, v);
                let idx = names.len() as u32;
                names.push(name);
                out.insert(path, idx);
            }
            for c in children.iter() {
                let Ok(k) = native_key(rt, c.fst()) else { return Ok(false) };
                path.push(k);
                let ok = decode_symm_trie(rt, c.snd(), path, out, names)?;
                path.pop();
                if !ok {
                    return Ok(false);
                }
            }
        }
        lean_rt::containers::ConcreteDiscrTrie::Lazy { t } => {
            let forced = lean_rt::prims::sys::thunk_force(rt, t)?
                .downcast::<DiscrTrie<lean::Name>>()
                .map_err(lean_rt::interp::Trap)?;
            if !decode_symm_trie(rt, forced.borrow(), path, out, names)? {
                return Ok(false);
            }
        }
        lean_rt::containers::ConcreteDiscrTrie::Suffix { keys, i, v } => {
            let base = path.len();
            let start = i.to_machine::<usize>().unwrap_or(usize::MAX);
            for idx in start..keys.len() {
                let Ok(k) = native_key(rt, keys.get(idx).unwrap()) else {
                    path.truncate(base);
                    return Ok(false);
                };
                path.push(k);
            }
            let name = native_name_ref(&mut rt.host, v);
            let idx = names.len() as u32;
            names.push(name);
            out.insert(path, idx);
            path.truncate(base);
        }
    }
    Ok(true)
}

fn active_symm_trie<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<SymmLookup> {
    use lean_rt::interp::Trap;
    use lean_rt::views::{ScopedEnvExtension, ScopedStateStack};

    type Tree = DiscrTree<lean::Name>;
    let ext_ref = match rt.host.exts.symm_ext {
        Some(p) => p,
        None => {
            let Some(f) = rt.find_str("Lean.Meta.Symm.symmExt") else { return Ok(SymmLookup::Missing) };
            let p = rt.call_values(f, Vec::new())?.persist();
            rt.host.exts.symm_ext = Some(p);
            p
        }
    };
    let ext = ext_ref.downcast::<ScopedEnvExtension<Any, Any, Tree>>().map_err(Trap)?;
    let env = super::env::environment(rt, module)?;
    let stack = super::env::persistent_state_default_in(
        rt,
        ext.ext().erase(),
        super::env::Env::of(env.ref_handle())?,
    )?;
    let stack = stack.downcast::<ScopedStateStack<Any, Any, Tree>>().map_err(Trap)?;
    let Some((top, _)) = stack.borrow().state_stack().uncons() else { return Ok(SymmLookup::Missing) };
    let tree = top.state();
    if let Some((cached, val)) = &rt.host.exts.symm_trie_cache
        && cached.ref_handle().same(tree.erase())
    {
        return Ok(val.clone());
    }
    let mut roots = Vec::new();
    phm_all(tree, &mut roots);
    let mut trie = crate::meta::discr::Trie::new();
    let mut names = Vec::new();
    let mut path = Vec::new();
    let mut complete = true;
    for (k, subtrie) in roots {
        let Ok(nk) = native_key(rt, k) else {
            complete = false;
            break;
        };
        path.push(nk);
        let ok = decode_symm_trie(rt, subtrie, &mut path, &mut trie, &mut names)?;
        path.pop();
        if !ok {
            complete = false;
            break;
        }
    }
    let result = if complete {
        SymmLookup::Ready(Rc::new(SymmTrie { trie, names }))
    } else {
        SymmLookup::Unsupported
    };
    rt.host.exts.symm_trie_cache = Some((super::env::State::of(tree.erase()), result.clone()));
    Ok(result)
}

impl<C: Core> Elab<C> {
    /// Active `@[symm]` discrimination tree from `Lean.Meta.Symm.symmExt`, decoded into a native `Trie` and cached
    /// by persistent root identity.
    pub(in crate::elab) fn lean_meta_symm_trie(&mut self) -> crate::meta::R<SymmLookup> {
        let module = self.module;
        let Some(mut meta) = super::Meta::enter(self) else { return Ok(SymmLookup::Missing) };
        active_symm_trie(&mut meta.rt, module).map_err(crate::meta::Ex::trap)
    }
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    trie::register(rt);
    rt.over_sig(main_core::<C>());
    rt.over_sig(simp_impl::<C>());
    rt.over_sig(dsimp_impl::<C>());
    rt.over_sig(record_simp_uses_override::<C>());
    rt.over_sig(native_simp_step::<C>());
    rt.over_sig(native_discharge::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    type Simprocs = lean::MetaSimpSimprocs;

    /// A persistent map node of the names `k{key}` of `keys`.
    fn node(keys: &[usize]) -> Obj<PhmNode<lean::Name, Any>> {
        let names = keys.iter().map(|k| Obj::<lean::Name>::of_str(&format!("k{k}"))).collect::<Vec<_>>();
        Obj::collision(Obj::array_of(names.into_iter()), Obj::array_of(keys.iter().map(|&k| Obj::scalar(k + 10))))
    }

    /// A `Simprocs` whose names are `keys` and whose erased names are `erased`.
    fn erasing(keys: &[usize], erased: &[usize]) -> Obj<Simprocs> {
        let empty = || Obj::<DiscrTree<lean::MetaSimpSimprocEntry>>::collision(Obj::<Array<_>>::empty(), Obj::<Array<_>>::empty());
        Obj::<Simprocs>::new(empty(), empty(), node(keys), node(erased))
    }

    fn state(keys: &[usize]) -> Obj<Simprocs> { erasing(keys, &[]) }

    fn base(key: &str, s: &Obj<Simprocs>) -> (Obj<lean::Name>, Obj<Simprocs>) { (Obj::<lean::Name>::of_str(key), s.clone()) }

    #[test]
    fn shared_simp_state_takes_precedence_over_an_earlier_equal_map() {
        let (a, b, t) = (state(&[1]), state(&[1]), state(&[1]));
        let bases = [base("0", &a), base("1", &b)];
        assert_eq!(closest(&bases, b.borrow()), Some(1));
        assert_eq!(closest(&bases, t.borrow()), Some(0));
    }

    #[test]
    fn simp_base_requires_the_imports_under_the_local_overlay() {
        fn empty<K, V>() -> Obj<PhmNode<K, V>> {
            Obj::collision(Obj::empty(), Obj::empty())
        }
        let origin = || Obj::<lean::SimpOrigin>::decl(Obj::of_str("theorem"), 1, 0);
        let names = || Obj::collision(Obj::array_of([origin()].into_iter()), Obj::array_of([Obj::scalar(0)].into_iter()));
        let mk = |owned: Obj<Array<Array<lean::SimpOrigin>>>, foreign| {
            let tree = Obj::<lean::ImportedTree<_>>::merged(Obj::anonymous_impl(), Obj::none(), Obj::empty());
            let consts = Obj::<lean::ImportedConsts<_>>::new(Obj::none(), tree);
            let values = Obj::array_of(owned.borrow().iter().map(|_| Obj::empty()));
            let imports = Obj::<lean::ImportedDeclKeyedMap<_, _>>::new(consts, owned, values, foreign);
            let lemmas = Obj::<lean::SimpLemmaNames>::new(imports, empty(), empty());
            Obj::<lean::MetaSimpTheorems>::new(empty(), empty(), lemmas, empty(), empty(), empty())
        };
        let blank = mk(Obj::empty(), empty());
        assert!(empty_simp_base(blank.borrow()));
        let slots = mk(Obj::array_of([Obj::empty(), Obj::empty()].into_iter()), empty());
        assert!(empty_simp_base(slots.borrow()));
        assert_eq!(closest(&[(Obj::of_str("blank"), blank.clone())], slots.borrow()), None);
        // An extension can populate the lookup trees independently of the name table.
        let root = || {
            let t = Obj::<DiscrTrie<lean::MetaSimpTheorem>>::node(Obj::empty(), Obj::empty());
            Obj::collision(Obj::array_of([key("theorem")].into_iter()), Obj::array_of([t].into_iter()))
        };
        let mut pre = slots.clone().into_mut();
        pre.set_pre(root());
        assert!(!empty_simp_base(pre.get()));
        let mut post = slots.clone().into_mut();
        post.set_post(root());
        assert!(!empty_simp_base(post.get()));
        let mut local = slots.clone().into_mut();
        local.set_to_unfold(node(&[1]));
        assert!(!empty_simp_base(local.get()));
        let mut erased = slots.clone().into_mut();
        erased.set_erased(names());
        assert!(!empty_simp_base(erased.get()));
        let mut added = slots.into_mut();
        let mut lemmas = added.get().lemma_names().to_owned().into_mut();
        lemmas.set_added(names());
        added.set_lemma_names(lemmas.into_obj());
        assert!(!empty_simp_base(added.get()));
        for shared in [
            mk(Obj::array_of([Obj::empty(), Obj::array_of([origin()].into_iter())].into_iter()), empty()),
            mk(Obj::empty(), names()),
        ] {
            assert!(!empty_simp_base(shared.borrow()));
            let bases = [(Obj::of_str("blank"), blank.clone()), (Obj::of_str("imported"), shared.clone())];
            let mut target = shared.into_mut();
            target.set_to_unfold(node(&[1]));
            assert_eq!(closest(&bases, target.get()), Some(1));
            assert_eq!(closest(&bases[..1], target.get()), None);
        }
        let another_blank = mk(Obj::empty(), empty());
        assert_eq!(closest(&[(Obj::of_str("blank"), blank)], another_blank.borrow()), Some(0));
    }

    #[test]
    fn simp_base_may_lack_the_keys_the_set_erased() {
        // `erase` takes a name out of the set's names: the base it was erased from still qualifies.
        let (full, small) = (state(&[1, 2, 4, 6]), state(&[1]));
        let bases = [base("0", &small), base("1", &full)];
        let t = erasing(&[1, 4, 5, 6], &[2]);
        assert_eq!(closest(&bases, t.borrow()), Some(1));
        let kept = state(&[1, 4, 5, 6]);
        assert_eq!(closest(&bases, kept.borrow()), Some(0));
    }

    #[test]
    fn simp_base_minimizes_additions_and_rejects_removed_keys() {
        let (a, b, c, t) = (state(&[1]), state(&[1, 2]), state(&[9]), state(&[1, 2, 3]));
        let bases = [base("0", &a), base("1", &c), base("2", &b)];
        assert_eq!(closest(&bases, t.borrow()), Some(2));
        assert_eq!(closest(&[base("0", &c)], t.borrow()), None);
    }

    #[test]
    fn equal_simproc_tables_can_have_different_default_interpretations() {
        let default = state(&[1]);
        let alias = default.borrow().copy_ctor();
        let bases = [base("simprocAttr", &default), base("custom_proc", &alias)];
        assert!(default_simprocs(default.borrow(), &bases));
        assert!(!default_simprocs(alias.borrow(), &bases));
    }

    #[test]
    fn simproc_indexes_hold_every_entry_in_order_with_context_additions() {
        let make_proc = |i: u32| LeanSimproc {
            name: Name(i + 10), post: i % 2 == 0, dsimp: false, native: i % 7 == 0, forced: false, grind: None,
            keys: vec![Key::Const(Name(i % 5 + 100), 1), Key::Star],
            h: Rc::new(LeanFn { f: Obj::scalar(0) }),
        };
        let make_native = |id: u32, post: bool| LeanSimproc {
            name: Name(id), post, dsimp: false, native: true, forced: false, grind: None,
            keys: vec![Key::Const(Name(id + 200), 1), Key::Star],
            h: Rc::new(LeanFn { f: Obj::scalar(0) }),
        };
        let mut procs0: Vec<LeanSimproc> = (0..40).map(make_proc).collect();
        procs0.push(make_native(1, true));
        procs0.push(make_native(2, true));
        let s = SimprocsOf { default: true, erased: vec![Name(2), Name(12)], natives: vec![(Name(1), true), (Name(2), true)],
            procs: procs0, indexes: Default::default() };
        for erased in [None, Some(Name(13)), None] {
            let mut actual = SimpCtx::new(Vec::new(), SimpCfg::default());
            let mut expected = SimpCtx::new(Vec::new(), SimpCfg::default());
            if let Some(n) = erased { actual.erased_simprocs.insert(n); }
            add_simprocs(&mut actual, &s);
            for sp in &s.procs { expected.add_lean_simproc(sp.clone()); }
            assert_eq!(actual.lean_simproc_tables.len(), 1);
            assert_eq!(actual.lean_simproc_tables[0].procs.iter().map(|sp| (sp.name, sp.native)).collect::<Vec<_>>(),
                expected.lean_simproc_tables[0].procs.iter().map(|sp| (sp.name, sp.native)).collect::<Vec<_>>());
            assert_eq!(serde_json::to_value(&actual.lean_simproc_tables[0].pre).unwrap(),
                serde_json::to_value(&expected.lean_simproc_tables[0].pre).unwrap());
            assert_eq!(serde_json::to_value(&actual.lean_simproc_tables[0].post).unwrap(),
                serde_json::to_value(&expected.lean_simproc_tables[0].post).unwrap());
            assert!(actual.lean_simproc_tables[0].erased.contains(&Name(12)));
            assert!(!actual.erased_simprocs.contains(&Name(12)));
            assert!(actual.listed_simprocs.contains(&Name(1)));
            assert!(!actual.listed_simprocs.contains(&Name(2)));
            actual.add_lean_simproc(make_proc(50));
            // Appending a second Simprocs table keeps its procs and erased set separate from the first table.
            let mut procs2: Vec<LeanSimproc> = (0..40).map(make_proc).collect();
            procs2.push(make_native(2, false));
            let s2 = SimprocsOf { default: false, erased: vec![], natives: vec![(Name(2), false)],
                procs: procs2, indexes: Default::default() };
            add_simprocs(&mut actual, &s2);
            assert_eq!(actual.lean_simproc_tables.len(), 2);
            assert_eq!(actual.lean_simproc_tables[0].procs.len(), 43);
            assert_eq!(actual.lean_simproc_tables[1].procs.len(), 41);
            assert!(actual.lean_simproc_tables[0].erased.contains(&Name(2)));
            assert!(!actual.lean_simproc_tables[1].erased.contains(&Name(2)));
            assert!(actual.listed_simprocs.contains(&Name(2)));
            assert!(actual.native_phases.contains(&(Name(2), false)));
            assert!(!actual.native_phases.contains(&(Name(2), true)));
        }
        assert!(s.indexes.get().is_some());
    }

    #[test]
    fn ordered_simproc_actions_scope_erasures_to_existing_tables() {
        use crate::elab::simp_args::SimprocArg;
        let mut names = crate::name::Names::new();
        let reduce_ite = names.of("reduceIte");
        let simp_attr = names.of("simp");
        let simproc_attr = names.of("simprocAttr");
        let seval_attr = names.of("seval");
        let sevalproc_attr = names.of("sevalprocAttr");
        let foo_attr = names.of("MyNs.foo");
        let foo_proc = names.of("MyNs.foo_proc");
        let plain_simp_set = names.of("plainOnly");
        let registered: rustc_hash::FxHashSet<Name> = [simproc_attr, sevalproc_attr, foo_proc].into_iter().collect();
        assert!(is_registered_simproc_ext(&mut names, &registered, simp_attr));
        assert!(is_registered_simproc_ext(&mut names, &registered, simproc_attr));
        assert!(is_registered_simproc_ext(&mut names, &registered, seval_attr));
        assert!(is_registered_simproc_ext(&mut names, &registered, foo_attr));
        assert!(!is_registered_simproc_ext(&mut names, &registered, plain_simp_set));

        let mk_ite = || LeanSimproc {
            name: reduce_ite, post: false, dsimp: false, native: true, forced: false, grind: None,
            keys: vec![Key::Const(Name(30), 1), Key::Star],
            h: Rc::new(LeanFn { f: Obj::scalar(0) }),
        };
        let empty_table = || crate::elab::simp::SimprocTable {
            procs: Default::default(),
            pre: crate::meta::discr::Trie::new(),
            post: crate::meta::discr::Trie::new(),
            erased: Default::default(),
        };
        let ext_natives = [(reduce_ite, false)];
        let ext_table = || {
            let s = SimprocsOf {
                default: true,
                erased: vec![],
                natives: ext_natives.to_vec(),
                procs: vec![mk_ite()],
                indexes: Default::default(),
            };
            (true, ext_natives.as_slice(), simproc_table_of(&s))
        };

        // `[-reduceIte, simp]`: erase hits only table 0, so later `simp` (`simprocAttr`) table stays active.
        let mut ctx1 = SimpCtx::new(Vec::new(), SimpCfg::default());
        apply_simproc_action_erasures(
            &mut ctx1,
            vec![(false, &[], empty_table()), ext_table()],
            &[true],
            &[SimprocArg::Erase(reduce_ite), SimprocArg::Ext(simp_attr)],
        );
        assert_eq!(ctx1.lean_simproc_tables.len(), 1);
        assert!(!ctx1.lean_simproc_tables[0].erased.contains(&reduce_ite));
        assert!(ctx1.listed_simprocs.contains(&reduce_ite));
        assert!(ctx1.erased_simprocs.is_empty());

        // `[simp, -reduceIte]`: erase hits `simp` (`simprocAttr`) too.
        let mut ctx2 = SimpCtx::new(Vec::new(), SimpCfg::default());
        apply_simproc_action_erasures(
            &mut ctx2,
            vec![(false, &[], empty_table()), ext_table()],
            &[true],
            &[SimprocArg::Ext(simp_attr), SimprocArg::Erase(reduce_ite)],
        );
        assert_eq!(ctx2.lean_simproc_tables.len(), 1);
        assert!(ctx2.lean_simproc_tables[0].erased.contains(&reduce_ite));
        assert!(!ctx2.listed_simprocs.contains(&reduce_ite));

        // `[simprocAttr, -reduceIte, reduceIte]`: `tables[0]` already has `reduceIte` from Lean's `simprocsArray`,
        // and replaying restores `reduceIte` on table 0 only.
        let base_with_ite = (false, ext_natives.as_slice(), simproc_table_of(&SimprocsOf {
            default: false, erased: vec![], natives: ext_natives.to_vec(), procs: vec![mk_ite()], indexes: Default::default(),
        }));
        let mut ctx3 = SimpCtx::new(Vec::new(), SimpCfg::default());
        apply_simproc_action_erasures(
            &mut ctx3,
            vec![base_with_ite, ext_table()],
            &[true],
            &[SimprocArg::Ext(simproc_attr), SimprocArg::Erase(reduce_ite), SimprocArg::Add { name: reduce_ite, post: false }],
        );
        assert_eq!(ctx3.lean_simproc_tables.len(), 2);
        assert!(!ctx3.lean_simproc_tables[0].erased.contains(&reduce_ite));
        assert!(ctx3.lean_simproc_tables[1].erased.contains(&reduce_ite));
        assert!(ctx3.listed_simprocs.contains(&reduce_ite));

        // Explicit non-`sp.native` `Add` (`reduceBEq`) survives in `listed_simprocs` unless erased after.
        let reduce_beq = names.of("reduceBEq");
        let mk_beq = LeanSimproc {
            name: reduce_beq, post: true, dsimp: false, native: false, forced: false, grind: None,
            keys: vec![Key::Const(Name(31), 1), Key::Star],
            h: Rc::new(LeanFn { f: Obj::scalar(0) }),
        };
        let base_with_beq = || (false, [].as_slice(), simproc_table_of(&SimprocsOf {
            default: false, erased: vec![], natives: vec![], procs: vec![mk_beq.clone()], indexes: Default::default(),
        }));
        let mut ctx4 = SimpCtx::new(Vec::new(), SimpCfg::default());
        apply_simproc_action_erasures(
            &mut ctx4,
            vec![base_with_beq()],
            &[],
            &[SimprocArg::Erase(reduce_beq), SimprocArg::Add { name: reduce_beq, post: true }],
        );
        assert!(ctx4.listed_simprocs.contains(&reduce_beq));
        assert!(ctx4.native_phases.contains(&(reduce_beq, true)));

        let mut ctx5 = SimpCtx::new(Vec::new(), SimpCfg::default());
        apply_simproc_action_erasures(
            &mut ctx5,
            vec![base_with_beq()],
            &[],
            &[SimprocArg::Add { name: reduce_beq, post: true }, SimprocArg::Erase(reduce_beq)],
        );
        assert!(!ctx5.listed_simprocs.contains(&reduce_beq));
    }

    #[test]
    fn simproc_suffix_matching_preserves_forced_and_per_table_semantics() {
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
        let mut el = crate::elab::Elab::new(crate::meta::Meta::new(st, env, Default::default()));
        let nat_ty = el.m.st.cnst(nat_n, &[]);
        let f_c = el.m.st.cnst(f_n, &[]);
        let g_c = el.m.st.cnst(g_n, &[]);
        let h_c = el.m.st.cnst(h_n, &[]);
        let s_n = el.m.st.names.of("s");
        let s_e = el.m.push_local(s_n, nat_ty, Some(h_c), crate::expr::BI::Default, false);
        let s_id = el.m.fvar_id(s_e);
        let term = el.m.st.apps(f_c, &[s_e, g_c]);

        let mk_proc = |id: u32, forced: bool| LeanSimproc {
            name: Name(id), post: false, dsimp: false, native: false, forced, grind: None,
            keys: vec![Key::Const(f_n, 2), Key::Star, Key::Star],
            h: Rc::new(LeanFn { f: Obj::scalar(0) }),
        };
        let mk_table = |procs: Vec<LeanSimproc>| SimprocsOf {
            default: false, erased: Vec::new(), natives: Vec::new(), procs, indexes: Default::default(),
        };
        let run = |el: &mut crate::elab::Elab<crate::meta::Meta>, ctx: &mut SimpCtx| -> (usize, bool) {
            let mut zset = rustc_hash::FxHashSet::default();
            zset.insert(s_id);
            let saved_z = el.m.enter_zeta_delta(false, zset);
            let saved_t = el.m.enter_zeta_tracking();
            let mut count = 0usize;
            for ti in 0..ctx.lean_simproc_tables.len() {
                let table = &ctx.lean_simproc_tables[ti];
                count += el.m.dt_get_match_with_extra(&table.pre, term).unwrap().len();
            }
            let used = el.m.exit_zeta_tracking(saved_t);
            el.m.exit_zeta_delta(saved_z);
            (count, used.contains(&s_id))
        };

        // 1. Single unforced simproc (e.g. `simp only [↓reduceIte]`): `.suffix` skips reducing `s`.
        let mut ctx_single = SimpCtx::new(Vec::new(), SimpCfg::default());
        add_simprocs(&mut ctx_single, &mk_table(vec![mk_proc(1, false)]));
        assert_eq!(run(&mut el, &mut ctx_single), (1, false));

        // 2. Single forced simproc (e.g. `simp only [↓reduceIte, ↓reduceIte]`): `.node` reduces `s`.
        let mut ctx_forced = SimpCtx::new(Vec::new(), SimpCfg::default());
        add_simprocs(&mut ctx_forced, &mk_table(vec![mk_proc(1, true)]));
        assert_eq!(run(&mut el, &mut ctx_forced), (1, true));

        // 3. Two separate tables each with a single unforced simproc: matched independently, skips reducing `s`.
        let mut ctx_two_tables = SimpCtx::new(Vec::new(), SimpCfg::default());
        add_simprocs(&mut ctx_two_tables, &mk_table(vec![mk_proc(1, false)]));
        add_simprocs(&mut ctx_two_tables, &mk_table(vec![mk_proc(2, false)]));
        assert_eq!(ctx_two_tables.lean_simproc_tables.len(), 2);
        assert_eq!(run(&mut el, &mut ctx_two_tables), (2, false));

        // 4. One table containing two simprocs at the same path: `.chain` reduces `s`.
        let mut ctx_one_table_two = SimpCtx::new(Vec::new(), SimpCfg::default());
        add_simprocs(&mut ctx_one_table_two, &mk_table(vec![mk_proc(1, false), mk_proc(2, false)]));
        assert_eq!(run(&mut el, &mut ctx_one_table_two), (2, true));
    }

    #[test]
    fn run_simproc_tables_short_circuits_later_multi_entry_table_on_visit() {
        let mut st = crate::env::Store::empty();
        let u0 = crate::level::LevelStore::ZERO;
        let u1 = st.lv.succ(u0);
        let prop = st.sort(u0);
        let type0 = st.sort(u1);
        let nat_n = st.names.of("Nat");
        let false_n = st.names.of("False");
        let ite_n = st.names.of("ite");
        let dec_n = st.names.of("Decidable");
        let dec_false_n = st.names.of("instDecidableFalse");
        let eq_n = st.names.of("Eq");
        let eq_refl_n = st.names.of("Eq.refl");
        let ite_false_n = st.names.of("ite_eq_right_of_eq_false");
        let reduce_ite_n = st.names.of("reduceIte");
        let dreduce_ite_n = st.names.of("dreduceIte");
        let h_n = st.names.of("h");
        let n_n = st.names.of("n");
        let s_n = st.names.of("s");
        let nat_ty = st.cnst(nat_n, &[]);
        let false_e = st.cnst(false_n, &[]);
        let dec_false_e = st.cnst(dec_false_n, &[]);
        let h_c = st.cnst(h_n, &[]);
        let n_c = st.cnst(n_n, &[]);
        let axiom = |name, ty| crate::env::Const { name, lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false };
        let env = crate::env::Env::new(vec![
            axiom(nat_n, type0),
            axiom(false_n, prop),
            axiom(dec_n, type0),
            axiom(dec_false_n, type0),
            axiom(ite_n, type0),
            axiom(eq_n, type0),
            axiom(eq_refl_n, type0),
            axiom(ite_false_n, type0),
            axiom(h_n, nat_ty),
            axiom(n_n, nat_ty),
        ]);
        let mut el = crate::elab::Elab::new(crate::meta::Meta::new(st, env, Default::default()));
        let nat_ty = el.m.st.cnst(nat_n, &[]);
        let s_e = el.m.push_local(s_n, nat_ty, Some(h_c), crate::expr::BI::Default, false);
        let s_id = el.m.fvar_id(s_e);
        let ite_c = el.m.st.cnst(ite_n, &[u1]);
        let ite_term = el.m.st.apps(ite_c, &[nat_ty, false_e, dec_false_e, s_e, n_c]);

        let ite_keys = vec![Key::Const(ite_n, 5), Key::Star, Key::Star, Key::Star, Key::Star, Key::Star];
        let mk_ite = |name: Name, native: bool| LeanSimproc {
            name, post: false, dsimp: false, native, forced: false, grind: None,
            keys: ite_keys.clone(), h: Rc::new(LeanFn { f: Obj::scalar(0) }),
        };
        let table0 = SimprocsOf {
            default: false, erased: Vec::new(), natives: vec![(reduce_ite_n, false)],
            procs: vec![mk_ite(reduce_ite_n, true)], indexes: Default::default(),
        };
        let table1 = SimprocsOf {
            default: true, erased: Vec::new(), natives: vec![(reduce_ite_n, false)],
            procs: vec![mk_ite(reduce_ite_n, true), mk_ite(dreduce_ite_n, false)], indexes: Default::default(),
        };
        let mut ctx = SimpCtx::new(Vec::new(), SimpCfg::default());
        add_simprocs(&mut ctx, &table0);
        add_simprocs(&mut ctx, &table1);

        let mut zset = rustc_hash::FxHashSet::default();
        zset.insert(s_id);
        let saved_z = el.m.enter_zeta_delta(false, zset);
        let saved_t = el.m.enter_zeta_tracking();
        let step = el.run_simproc_tables(&mut ctx, ite_term, false).unwrap();
        let used = el.m.exit_zeta_tracking(saved_t);
        el.m.exit_zeta_delta(saved_z);
        assert!(matches!(step, Some(crate::elab::simp::Step::Visit(r)) if r.expr == n_c));
        assert!(!used.contains(&s_id), "table 0 `.visit` must short-circuit table 1's multi-entry ite trie");
    }

    fn key(name: &str) -> Obj<lean::DiscrKey> {
        Obj::<lean::DiscrKey>::const_(Obj::of_str(name), Obj::small(0))
    }
    fn trie(values: &[usize], children: Vec<Obj<lean_rt::view::Prod<lean::DiscrKey, DiscrTrie<Nat>>>>) -> Obj<DiscrTrie<Nat>> {
        Obj::<DiscrTrie<Nat>>::node(Obj::array_of(values.iter().map(|&v| Obj::small(v))), Obj::array_of(children.into_iter()))
    }
    fn child(key: Obj<lean::DiscrKey>, trie: Obj<DiscrTrie<Nat>>) -> Obj<lean_rt::view::Prod<lean::DiscrKey, DiscrTrie<Nat>>> {
        Obj::pair(key, trie)
    }

    #[test]
    fn trie_diff_matches_structural_keys_and_keeps_the_first_match() {
        let old = trie(&[], vec![
            child(key("Example.a"), trie(&[10], vec![])),
            child(key("Example.b"), trie(&[20], vec![])),
            child(key("Example.a"), trie(&[30], vec![])),
        ]);
        let shared = trie(&[30], vec![]);
        let new = trie(&[], vec![
            child(key("Example.b"), trie(&[20, 21], vec![])),
            child(key("Example.a"), shared),
            child(key("Example.c"), trie(&[40], vec![])),
        ]);
        let mut added = Vec::new();
        trie_added::<crate::meta::Meta, _>(None, Some(old), new, &mut added).unwrap();
        assert_eq!(added.iter().map(|v| v.borrow().small()).collect::<Vec<_>>(), [Some(21), Some(30), Some(40)]);
    }

    #[test]
    fn same_simproc_callback_distinguishes_custom_closures_and_tags() {
        let fixed_a = Obj::small(3).erase();
        let fixed_b = Obj::small(4).erase();
        let c1 = Obj::closure_of(42, 9, vec![]);
        let c1_fresh = Obj::closure_of(42, 9, vec![]);
        let c_other = Obj::closure_of(99, 9, vec![]);
        let c_norm_a = Obj::closure_of(77, 10, vec![fixed_a.clone()]);
        let c_norm_a_fresh = Obj::closure_of(77, 10, vec![fixed_a]);
        let c_norm_b = Obj::closure_of(77, 10, vec![fixed_b]);

        let inl = |f: Obj| Obj::ctor(0, [f], 0);
        let inr = |f: Obj| Obj::ctor(1, [f], 0);

        let b1 = inl(c1);
        assert!(same_simproc_callback(b1.borrow(), b1.borrow()));
        assert!(same_simproc_callback(inl(c1_fresh.clone()).borrow(), b1.borrow()),
            "fresh closure with same fun_id/arity/fixed matches builtin");
        assert!(!same_simproc_callback(inl(c_other).borrow(), b1.borrow()),
            "custom closure under same declaration name must not match builtin");
        assert!(!same_simproc_callback(inr(c1_fresh).borrow(), b1.borrow()),
            "DSimproc tag must not match Simproc builtin");
        assert!(same_simproc_callback(inr(c_norm_a_fresh).borrow(), inr(c_norm_a.clone()).borrow()),
            "partially applied builtin with identical fixed args matches");
        assert!(!same_simproc_callback(inr(c_norm_b).borrow(), inr(c_norm_a).borrow()),
            "partially applied closure with different fixed args must not match");
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn cbv_simproc_keys_round_trip_by_constructor() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            type K = Obj<lean::DiscrKey>;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default(),
            ));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let name = Obj::<lean::Name>::str(Obj::<lean::Name>::of_str("Root"), Obj::string_of("q.α"));
                let n = Obj::<Nat>::small;
                let big = num_bigint::BigUint::from(1u8) << 100usize;
                let lit = |x| K::lit(Obj::<lean::Literal>::nat_val(x));
                let var = Obj::<lean::Name>::of_str("x");
                let keys = [
                    K::star(), K::other(), K::arrow(),
                    K::const_(name.clone(), n(3)), K::proj(name, n(2), n(4)),
                    K::fvar(var, n(1)), lit(n(0)), lit(Obj::<Nat>::of_u64(u64::MAX)),
                    lit(Obj::<Nat>::of_big(big.clone().into())),
                    K::lit(Obj::<lean::Literal>::str_val(Obj::string_of(""))),
                    K::lit(Obj::<lean::Literal>::str_val(Obj::string_of(" s:β\n"))),
                ];
                for key in &keys {
                    let decoded = cbv_key(rt, key.borrow()).unwrap();
                    assert_eq!(cbv_key(rt, key.borrow()).unwrap(), decoded);
                    let roundtrip = lean_discr_key(rt, decoded);
                    assert!(key_eq(roundtrip.borrow(), key.borrow()), "{decoded:?}");
                }
                assert!(rt.elab().m.info().big_lits.contains_key(&big));
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn simprocs_of_verifies_grind_builtin_callback_identity() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default(),
            ));
            layer.rt.with_test_elab(&mut elab, |rt| {
                // Every single one of the 26 natively-ported grind simprocs must be present in
                // `builtinSimprocDeclsRef.procs` and match both itself and a freshly boxed closure.
                let all_kinds = [
                    crate::elab::simp_grind::GrindSimproc::UnfoldReducible,
                    crate::elab::simp_grind::GrindSimproc::ReducePreMatchCond,
                    crate::elab::simp_grind::GrindSimproc::ReduceSimpMatchDiscrsOnly,
                    crate::elab::simp_grind::GrindSimproc::PushNot,
                    crate::elab::simp_grind::GrindSimproc::SimpEq,
                    crate::elab::simp_grind::GrindSimproc::SimpOr,
                    crate::elab::simp_grind::GrindSimproc::SimpDIte,
                    crate::elab::simp_grind::GrindSimproc::ReduceCtorEqCheap,
                    crate::elab::simp_grind::GrindSimproc::SimpForall,
                    crate::elab::simp_grind::GrindSimproc::SimpExists,
                    crate::elab::simp_grind::GrindSimproc::NormNatOfNatInst,
                    crate::elab::simp_grind::GrindSimproc::NormIntOfNatInst,
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::NatAdd),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::NatMul),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::NatSub),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::NatDiv),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::NatMod),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::NatPow),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::IntNeg),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::IntAdd),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::IntMul),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::IntSub),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::IntDiv),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::IntMod),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::IntPow),
                    crate::elab::simp_grind::GrindSimproc::NormInst(crate::elab::simp_grind::GrindArithInst::NatCast),
                ];
                for g in all_kinds {
                    assert!(
                        builtin_grind_simproc_callback(rt, g).is_some(),
                        "missing builtinSimprocDeclsRef entry for {g:?}"
                    );
                }

                // Construct two `Simprocs` tables containing an entry named `Lean.Meta.Grind.simpEq`:
                // one with the genuine builtin callback, one with a custom callback (as via `Simprocs.addCore`).
                let builtin_simp_eq = builtin_grind_simproc_callback(
                    rt,
                    crate::elab::simp_grind::GrindSimproc::SimpEq,
                ).unwrap();
                let custom_simp_eq = Obj::ctor(0, [Obj::closure_of(0, 9, vec![])], 0);
                let decl_name = Obj::<lean::Name>::of_str("Lean.Meta.Grind.simpEq");
                let empty_keys = Obj::<Array<lean::DiscrKey>>::empty();
                let olean = Obj::<lean::MetaSimpSimprocOLeanEntry>::new(decl_name, true, empty_keys);

                let mk_table = |proc_obj: Obj| -> Obj<lean::MetaSimpSimprocs> {
                    let entry = Obj::<lean::MetaSimpSimprocEntry>::new(olean.clone(), proc_obj);
                    let empty_tree = Obj::<DiscrTree<lean::MetaSimpSimprocEntry>>::collision(
                        Obj::<Array<_>>::empty(),
                        Obj::<Array<_>>::empty(),
                    );
                    let leaf_trie = Obj::<DiscrTrie<lean::MetaSimpSimprocEntry>>::node(
                        Obj::array_of(std::iter::once(entry)),
                        Obj::<Array<_>>::empty(),
                    );
                    let post_tree = Obj::<DiscrTree<lean::MetaSimpSimprocEntry>>::collision(
                        Obj::array_of(std::iter::once(Obj::<lean::DiscrKey>::other())),
                        Obj::array_of(std::iter::once(leaf_trie)),
                    );
                    let phm_empty = Obj::<lean::PersistentHashMap<lean::Name, Any>>::collision(
                        Obj::<Array<_>>::empty(),
                        Obj::<Array<_>>::empty(),
                    );
                    Obj::<lean::MetaSimpSimprocs>::new(empty_tree, post_tree, phm_empty.clone(), phm_empty)
                };

                let genuine_sp = mk_table(builtin_simp_eq);
                let genuine_of = simprocs_of(rt, genuine_sp.borrow(), false).unwrap();
                assert_eq!(genuine_of.procs.len(), 1);
                assert_eq!(genuine_of.procs[0].grind, Some(crate::elab::simp_grind::GrindSimproc::SimpEq));

                let custom_sp = mk_table(custom_simp_eq);
                let custom_of = simprocs_of(rt, custom_sp.borrow(), false).unwrap();
                assert_eq!(custom_of.procs.len(), 1);
                assert_eq!(custom_of.procs[0].grind, None,
                    "custom callback registered via Simprocs.addCore under Lean.Meta.Grind.simpEq must not be replaced by builtin");
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn collect_used_simp_decls_strips_non_decls_and_keeps_indices() {
        let mk_decl = |s: &str| Obj::<lean::SimpOrigin>::decl(Obj::<lean::Name>::of_str(s), 1, 0);
        let mk_fvar = |id: usize| {
            let root = Obj::<lean::Name>::of_str("_fvar");
            let n = Obj::<lean::Name>::num(root, Obj::<Nat>::small(id));
            Obj::<lean::SimpOrigin>::fvar(n)
        };
        let collision = Obj::<PhmNode<lean::SimpOrigin, Nat>>::collision(
            Obj::array_of([mk_fvar(7), mk_decl("B"), mk_decl("A")].into_iter()),
            Obj::array_of([Obj::<Nat>::small(0), Obj::<Nat>::small(2), Obj::<Nat>::small(1)].into_iter()),
        );
        let mut entries: Vec<Obj<lean::PhmEntry<lean::SimpOrigin, Nat, PhmNode<lean::SimpOrigin, Nat>>>> =
            (0..32).map(|_| Obj::<lean::PhmEntry<lean::SimpOrigin, Nat, PhmNode<lean::SimpOrigin, Nat>>>::null()).collect();
        entries[3] = Obj::entry(mk_decl("C"), Obj::<Nat>::small(3));
        entries[17] = Obj::ref_(collision);
        let root = Obj::<PhmNode<lean::SimpOrigin, Nat>>::entries(Obj::array_of(entries.into_iter()));
        let mut decls = Vec::new();
        let mut has_non_decl = false;
        collect_used_simp_decls(root.borrow(), &mut decls, &mut has_non_decl);
        assert!(has_non_decl);
        decls.sort_unstable_by_key(|(idx, _)| *idx);
        let got: Vec<(usize, String)> = decls.into_iter().map(|(i, o)| match o.borrow().view() {
            lean::SimpOriginView::Decl(d) => (i, d.decl_name().to_string()),
            _ => unreachable!(),
        }).collect();
        assert_eq!(got, vec![(1, "A".to_owned()), (2, "B".to_owned()), (3, "C".to_owned())]);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn simp_use_decls_and_record_simp_uses_ignore_fvar_numbering() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default(),
            ));
            layer.rt.with_test_elab(&mut elab, |rt| {
                // Enough declarations to put multiple pairs into the same 32-way root bucket so that fvars falling
                // into those buckets push a `Collision` leaf past `maxCollisions` (4) and split/reorder declarations.
                let decl_names: Vec<String> = (0..32).map(|i| format!("Test.Mod{i}.thm_{i}")).collect();
                let mk_decl = |s: &str| Obj::<lean::SimpOrigin>::decl(Obj::<lean::Name>::of_str(s), 1, 0);
                let mk_fvar = |id: usize| {
                    let root = Obj::<lean::Name>::of_str("_fvar");
                    let n = Obj::<lean::Name>::num(root, Obj::<Nat>::small(id));
                    Obj::<lean::SimpOrigin>::fvar(n)
                };

                let decls_only = Obj::<Array<lean::SimpOrigin>>::array_of(decl_names.iter().map(|s| mk_decl(s)));
                let expected: Vec<String> = lean_rt::calls::simp_use_decls(rt, decls_only.borrow())
                    .unwrap()
                    .borrow()
                    .iter()
                    .map(|n| n.to_string())
                    .collect();

                // Verify that including fvars in the raw PHashMap really does depend on fvar numbering.
                let mut raw_orders = std::collections::BTreeSet::from([expected.clone()]);
                for base in [0usize, 100, 1000, 5000] {
                    let mut mixed: Vec<Obj<lean::SimpOrigin>> = (base..base + 96).map(mk_fvar).collect();
                    mixed.extend(decl_names.iter().map(|s| mk_decl(s)));
                    let arr = Obj::<Array<lean::SimpOrigin>>::array_of(mixed.into_iter());
                    let order: Vec<String> = lean_rt::calls::simp_use_decls(rt, arr.borrow())
                        .unwrap()
                        .borrow()
                        .iter()
                        .map(|n| n.to_string())
                        .collect();
                    raw_orders.insert(order);
                }
                assert!(raw_orders.len() > 1, "expected raw PHashMap order to vary with fvar numbering");

                // Verify `decl_only_simp_state`: rebuilding a Simp.State whose UsedSimps mixes fvars and decls
                // produces a UsedSimps whose PHashMap iteration order matches `expected` regardless of fvar IDs.
                let empty_map = || Obj::<PhmNode<lean::SimpOrigin, Nat>>::entries(
                    Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<lean::SimpOrigin, Nat, PhmNode<lean::SimpOrigin, Nat>>>::null())),
                );
                let empty_used = || Obj::ctor::<2>(0, [empty_map().erase(), Obj::scalar(0)], 0);
                let empty_smap = Obj::<lean::SMap<lean::Expr, lean::MetaSimpResult>>::new(
                    true,
                    Obj::<lean::HashMapRaw<lean::Expr, lean::MetaSimpResult>>::new(Obj::<Nat>::small(0), Obj::empty()),
                    Obj::collision(Obj::empty(), Obj::empty()),
                );
                let empty_hm = Obj::<lean::HashMapRaw<lean::Expr, Opt<Any>>>::new(Obj::<Nat>::small(0), Obj::empty());
                let empty_dhm = Obj::<lean::HashMapRaw<lean::Expr, lean::Expr>>::new(Obj::<Nat>::small(0), Obj::empty());
                let empty_diag_phm = || Obj::<PhmNode<Any, Any>>::entries(
                    Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<Any, Any, PhmNode<Any, Any>>>::null())),
                );
                let empty_diag = Obj::ctor::<4>(0, [
                    empty_diag_phm().erase(),
                    empty_diag_phm().erase(),
                    empty_diag_phm().erase(),
                    Obj::<Array<Any>>::empty().erase(),
                ], 0);
                let empty_uc = Obj::<Array<Prod<lean::SimpOrigin, Nat>>>::empty();
                let empty_tc = Obj::<Array<Prod<lean::SimpOrigin, Nat>>>::empty();
                let empty_cc = Obj::<Array<Prod<lean::Name, Nat>>>::empty();
                let empty_bk = Obj::<Array<BadKey>>::empty();

                for base in [0usize, 100, 1000, 5000] {
                    let mut mixed: Vec<Obj<lean::SimpOrigin>> = (base..base + 96).map(mk_fvar).collect();
                    mixed.extend(decl_names.iter().map(|s| mk_decl(s)));
                    let arr = Obj::<Array<lean::SimpOrigin>>::array_of(mixed.into_iter());
                    let s0 = Obj::<lean::MetaSimpState>::new(
                        empty_smap.clone(),
                        empty_hm.clone(),
                        empty_dhm.clone(),
                        empty_used(),
                        Obj::<Nat>::small(0),
                        empty_diag.clone(),
                    );
                    let with_fvars = lean_rt::calls::simp_state_with(
                        rt, s0, arr.borrow(), empty_uc.borrow(), empty_tc.borrow(), empty_cc.borrow(), empty_bk.borrow(), Obj::<Nat>::small(0),
                    ).unwrap();
                    let rebuilt = decl_only_simp_state(rt, with_fvars.borrow()).unwrap().expect("should strip fvars");
                    let map = rebuilt.borrow().used_theorems().field(0).downcast::<PhmNode<lean::SimpOrigin, Nat>>().unwrap();
                    let mut got = Vec::new();
                    let mut has_non_decl = false;
                    collect_used_simp_decls(map, &mut got, &mut has_non_decl);
                    assert!(!has_non_decl);
                    let names: Vec<String> = got.into_iter().map(|(_, o)| match o.borrow().view() {
                        lean::SimpOriginView::Decl(d) => d.decl_name().to_string(),
                        _ => unreachable!(),
                    }).collect();
                    assert_eq!(names, expected, "decl_only_simp_state order drifted for fvar base {base}");
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn callback_overlay_order_is_independent_of_input_order() {
        let mk = |parts: &[&str]| parts.iter().fold(Obj::<lean::Name>::anonymous_impl(), |p, s| lean_rt::name::mk_str(p, s));
        let mut a = vec![mk(&["Auto", "List", "ofFun"]), mk(&["Nat", "add"]), mk(&["Bool", "and"])];
        let mut b = vec![mk(&["Bool", "and"]), mk(&["Auto", "List", "ofFun"]), mk(&["Nat", "add"])];
        sort_callback_names(&mut a);
        sort_callback_names(&mut b);
        assert_eq!(a.iter().map(|n| n.borrow().to_string()).collect::<Vec<_>>(),
            b.iter().map(|n| n.borrow().to_string()).collect::<Vec<_>>());

        let mut ea = vec![
            (2u8, Some(mk(&["Key", "b"])), 0u32, false, 1),
            (1u8, None, 9u32, false, 2),
            (0u8, Some(mk(&["A", "x"])), 0u32, true, 3),
            (0u8, Some(mk(&["A", "x"])), 0u32, false, 4),
            (1u8, None, 2u32, false, 5),
        ];
        let mut eb = vec![
            (1u8, None, 2u32, false, 5),
            (0u8, Some(mk(&["A", "x"])), 0u32, false, 4),
            (2u8, Some(mk(&["Key", "b"])), 0u32, false, 1),
            (0u8, Some(mk(&["A", "x"])), 0u32, true, 3),
            (1u8, None, 9u32, false, 2),
        ];
        sort_callback_erased(&mut ea);
        sort_callback_erased(&mut eb);
        assert_eq!(ea.iter().map(|e| e.4).collect::<Vec<_>>(), eb.iter().map(|e| e.4).collect::<Vec<_>>());
    }
}
