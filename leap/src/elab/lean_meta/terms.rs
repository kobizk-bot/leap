//! Lean's C++ term primitives on Lean objects (`kernel/instantiate.cpp`, `abstract.cpp`), for terms that
//! mention free variables or metavariables Lean code made and the engine does not know yet. Nodes are rebuilt
//! with Lean's constructors (`Lean.Expr.app._override`, ...), so their `data` is Lean's; subterms may be
//! handles, read through the same views as the interpreter's `case` and `proj`.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::MetaHost;
use super::handles::{inspect_level_id, term as expr};
use crate::core::Core;
use lean_rt::interp::{Host, R, Rt, Trap};
use lean_rt::obj::*;
use lean_rt::calls;
use lean_rt::typed::Fun;
use lean_rt::view::{List, Nat, Opt};
use lean_rt::views::{self as lean, DataValueView, ExprView, LevelView, LiteralView};
use rustc_hash::{FxHashMap, FxHashSet};

pub(super) mod levels;
pub(super) mod constructors;
pub(super) mod queries;
pub(super) mod sharing;
mod normalize;
pub(super) mod transform;
mod classify;
mod mark;
mod apps;
pub(super) mod debug;

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(super::lazy_value::fold_result::<C>());
    rt.over_sig(super::lazy_value::used_constants::<C>());
    rt.over_sig(super::lazy_value::used_constants_as_set::<C>());
    levels::register(rt);
    constructors::register(rt);
    queries::register(rt);
    sharing::register(rt);
    normalize::register(rt);
    transform::register(rt);
    classify::register(rt);
    mark::register(rt);
    apps::register(rt);
}

type H<C> = MetaHost<C>;
/// A Lean term, borrowed.
type E<'a> = Ref<'a, lean::Expr>;

/// A Lean name, compared structurally and borrowed from the term or scope that owns it.
#[derive(Clone, Copy)]
struct NameKey<'a>(Ref<'a, lean::Name>);

impl std::hash::Hash for NameKey<'_> {
    fn hash<S: std::hash::Hasher>(&self, state: &mut S) { state.write_u64(self.0.hash()); }
}

impl PartialEq for NameKey<'_> {
    fn eq(&self, other: &Self) -> bool { self.0.eq(other.0) }
}

impl Eq for NameKey<'_> {}

const BVAR: usize = 0;
const FVAR: usize = 1;
const MVAR: usize = 2;
const SORT: usize = 3;
const CONST: usize = 4;
const APP: usize = 5;
const LAM: usize = 6;
pub(super) const FORALL: usize = 7;
const LET: usize = 8;
const MDATA: usize = 10;
const PROJ: usize = 11;

/// Standard Lean core predicates passed to `Expr.findImpl?`, matched by closure function ID.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(super) enum FindPred {
    IsMData = 0,
    IsProj = 1,
    IsLet = 2,
    IsDepLet = 3,
    IsPreMatchCond = 4,
    IsSimpMatchDiscrsOnly = 5,
    IsBinderNameHint = 6,
    IsEtaReducible = 7,
    IsUnnormalizedLevel = 8,
}

/// The Lean functions the term primitives call, resolved and checked against their declarations at load.
pub(super) struct Fns {
    transform_visit: transform::Visit,
    sharing: sharing::Functions,
    mark: mark::Constants,
    classify: classify::Functions,
    find_preds: FxHashMap<u32, FindPred>,
}

impl Fns {
    pub(super) fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Fns {
        let mut find_preds = FxHashMap::default();
        let mut reg = |names: &[&str], pred: FindPred, check_unary: bool| {
            for &name in names {
                if let Some(id) = rt.find_str(name) {
                    let _ = check_unary;
                if true {
                        find_preds.insert(id, pred);
                    }
                }
            }
        };
        reg(&[
            "Lean.Expr.isMData", "Lean.Expr.isMData._boxed",
        ], FindPred::IsMData, false);
        reg(&[
            "Lean.Meta.Grind.eraseIrrelevantMData._lam_0", "Lean.Meta.Grind.eraseIrrelevantMData._lam_0._boxed",
            "Lean.Meta.Grind.eraseIrrelevantMData._lam_1", "Lean.Meta.Grind.eraseIrrelevantMData._lam_1._boxed",
        ], FindPred::IsMData, true);
        reg(&[
            "Lean.Expr.isProj", "Lean.Expr.isProj._boxed",
        ], FindPred::IsProj, false);
        reg(&[
            "Lean.Meta.Sym.foldProjs._lam_0", "Lean.Meta.Sym.foldProjs._lam_0._boxed",
            "Lean.Meta.Sym.foldProjs._lam_1", "Lean.Meta.Sym.foldProjs._lam_1._boxed",
        ], FindPred::IsProj, true);
        reg(&["Lean.Expr.isLet", "Lean.Expr.isLet._boxed"], FindPred::IsLet, false);
        reg(&[
            "_private.Lean.Meta.LetToHave.0.Lean.Meta.LetToHave.hasDepLet._lam_0",
            "_private.Lean.Meta.LetToHave.0.Lean.Meta.LetToHave.hasDepLet._lam_0._boxed",
        ], FindPred::IsDepLet, true);
        reg(&["Lean.Meta.Grind.isPreMatchCond", "Lean.Meta.Grind.isPreMatchCond._boxed"], FindPred::IsPreMatchCond, false);
        reg(&["Lean.Meta.Grind.isSimpMatchDiscrsOnly", "Lean.Meta.Grind.isSimpMatchDiscrsOnly._boxed"], FindPred::IsSimpMatchDiscrsOnly, false);
        reg(&[
            "Lean.Expr.hasBinderNameHint._lam_0", "Lean.Expr.hasBinderNameHint._lam_0._boxed",
        ], FindPred::IsBinderNameHint, true);
        reg(&["Lean.Meta.Sym.isEtaReducible", "Lean.Meta.Sym.isEtaReducible._boxed"], FindPred::IsEtaReducible, false);
        reg(&[
            "_private.Lean.Meta.Sym.Util.0.Lean.Meta.Sym.levelsAlreadyNormalized._lam_0",
            "_private.Lean.Meta.Sym.Util.0.Lean.Meta.Sym.levelsAlreadyNormalized._lam_0._boxed",
        ], FindPred::IsUnnormalizedLevel, true);
        Fns {
            transform_visit: transform::Visit::resolve(rt),
            sharing: sharing::Functions::resolve(rt),
            mark: mark::Constants::resolve(rt),
            classify: classify::Functions::resolve(rt),
            find_preds,
        }
    }
}

pub(super) fn match_find_pred<C: Core>(rt: &Rt<H<C>>, p: Ref<'_>) -> Option<FindPred> {
    let cl = p.closure()?;
    if cl.fixed() != 0 || cl.arity() != 1 {
        return None;
    }
    rt.host.term_fns.as_ref()?.find_preds.get(&cl.fun_id()).copied()
}

/// The term primitives' Lean functions (resolved when the layer loads).
fn fns<C: Core>(rt: &Rt<H<C>>) -> &Fns {
    rt.host.term_fns.as_ref().expect("the meta layer's term functions are resolved at load")
}

/// Lean's `Expr.data` of a term, a handle or one of Lean's objects.
fn expr_data<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<u64> {
    super::handles::expr_data(rt, e.erase())
}
/// The term's variable flags and loose bound variable range, in `Expr.data`'s layout without its hash.
#[inline(always)]
fn expr_flags<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<u64> {
    super::handles::expr_flags(rt, e.erase())
}
/// The engine's term for `e`, when it has a variable for each `e` mentions.
fn known_expr<C: Core>(h: &mut MetaHost<C>, e: E) -> R<Option<crate::expr::Expr>> {
    super::handles::known_expr(h, e.erase())
}
#[inline(always)]
pub(super) fn has_fvar<C: Core>(rt: &mut Rt<H<C>>, o: E) -> R<bool> {
    Ok((expr_flags(rt, o)? >> 40) & 1 == 1)
}
pub(super) fn has_mvar<C: Core>(rt: &mut Rt<H<C>>, o: E) -> R<bool> {
    Ok((expr_flags(rt, o)? >> 41) & 1 == 1)
}

/// `Expr.bvar i`.
pub fn mk_bvar<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<Obj<lean::Expr>> {
    if i < (1 << 20) - 1 {
        let data = (lean_rt::name::mix_hash(7, i as u64) as u32 as u64) | (((i as u64) + 1) << 44);
        return Ok(Obj::<lean::Expr>::bvar_impl(data, Obj::small(i)));
    }
    calls::expr_bvar(rt, Obj::small(i))
}
/// `Expr.mdata d e`.
pub(super) fn mk_mdata<C: Core>(rt: &mut Rt<H<C>>, d: Obj<lean::KVMap>, e: Obj<lean::Expr>) -> R<Obj<lean::Expr>> {
    let ed = expr_data(rt, e.borrow())?;
    let depth = ((ed >> 32) & 255) + 1;
    let hash = lean_rt::name::mix_hash32(19, ed as u32) as u64;
    let data = hash | (depth.min(255) << 32) | (ed & !((255u64 << 32) | 0xffff_ffff));
    Ok(Obj::<lean::Expr>::mdata_impl(data, d, e))
}
/// `Expr.proj s i e`.
pub(super) fn mk_proj<C: Core>(rt: &mut Rt<H<C>>, s: Obj<lean::Name>, i: Obj<Nat>, e: Obj<lean::Expr>) -> R<Obj<lean::Expr>> {
    if let Some(idx) = i.borrow().to_machine::<u64>() {
        let ed = expr_data(rt, e.borrow())?;
        let depth = ((ed >> 32) & 255) + 1;
        let hash = lean_rt::name::mix_hash32(lean_rt::name::mix_hash(23, lean_rt::name::mix_hash(s.borrow().hash(), idx)) as u32, ed as u32) as u64;
        let data = hash | (depth.min(255) << 32) | (ed & !((255u64 << 32) | 0xffff_ffff));
        return Ok(Obj::<lean::Expr>::proj_impl(data, s, i, e));
    }
    calls::expr_proj(rt, s, i, e)
}
pub(super) use constructors::{mk_app, mk_binding, mk_const, mk_fvar};
use constructors::{mk_let, mk_mvar};
pub(super) use queries::{core_type_cache, expr_eq, name_tree_insert, fvar_hash_index, fvar_hashmap_find, fvar_hashmap_find_hashed, name_set_insert_obj, name_tree_value};

/// `EST.Out.ok v`.
fn io_ok<T>(v: Obj<T>) -> Obj<lean_rt::view::IoResult<T>> {
    Obj::<lean_rt::view::IoResult<T>>::ok(v)
}

/// Decision returned by a replacement callback: `Keep` prunes in O(1) without caching, `Replace` returns a
/// replacement term, and `Recurse` visits the node's children.
enum Step {
    Keep,
    Replace(Obj<lean::Expr>),
    Recurse,
}

/// `replace`: the term with `f`'s replacements, `f` seeing each subterm and its binder depth.
fn replace<C: Core, F: FnMut(&mut Rt<H<C>>, E, u32) -> R<Step>>(rt: &mut Rt<H<C>>, e: E, f: &mut F) -> R<Obj<lean::Expr>> {
    let mut cache: FxHashMap<(usize, u32), Obj<lean::Expr>> = FxHashMap::default();
    go::<C, true, _, _>(rt, e, 0, &|_, _, _| Ok(false), f, &mut cache, true)
}

/// `replace` with an O(1) pruning predicate checked BEFORE touching the memo table, so shared pruned subterms never
/// hash or probe the cache.
fn replace_pruned<C: Core, P: Fn(&mut Rt<H<C>>, E, u32) -> R<bool>, F: FnMut(&mut Rt<H<C>>, E, u32) -> R<Step>>(
    rt: &mut Rt<H<C>>, e: E, prune: P, f: &mut F,
) -> R<Obj<lean::Expr>> {
    let mut cache: FxHashMap<(usize, u32), Obj<lean::Expr>> = FxHashMap::default();
    go::<C, true, _, _>(rt, e, 0, &prune, f, &mut cache, true)
}

/// [`replace`] for an `f` whose replacements do not depend on the binder depth: a shared subterm is visited once
/// wherever it occurs, as Lean's `instantiateMVars` caches by the term alone.
fn replace_at_any_depth<C: Core, F: FnMut(&mut Rt<H<C>>, E, u32) -> R<Step>>(rt: &mut Rt<H<C>>, e: E, f: &mut F) -> R<Obj<lean::Expr>> {
    let mut cache: FxHashMap<(usize, u32), Obj<lean::Expr>> = FxHashMap::default();
    go::<C, false, _, _>(rt, e, 0, &|_, _, _| Ok(false), f, &mut cache, true)
}

fn go<C: Core, const BY_DEPTH: bool, P: Fn(&mut Rt<H<C>>, E, u32) -> R<bool>, F: FnMut(&mut Rt<H<C>>, E, u32) -> R<Step>>(
    rt: &mut Rt<H<C>>, e: E, off: u32, prune: &P, f: &mut F,
    cache: &mut FxHashMap<(usize, u32), Obj<lean::Expr>>, root: bool,
) -> R<Obj<lean::Expr>> {
    if prune(rt, e, off)? {
        return Ok(e.to_owned());
    }
    let shared = !root && e.is_shared();
    let key = (e.addr(), if BY_DEPTH { off } else { 0 });
    if shared && !cache.is_empty() && let Some(r) = cache.get(&key) {
        return Ok(r.clone());
    }
    let r = match f(rt, e, off)? {
        Step::Keep => return Ok(e.to_owned()),
        Step::Replace(r) => r,
        Step::Recurse => {
            match e.view(rt)? {
                    ExprView::App(v) => {
                        let (x, y) = (v.fn_(rt)?, v.arg(rt)?);
                        let a = go::<C, BY_DEPTH, P, F>(rt, x, off, prune, f, cache, false)?;
                        let b = go::<C, BY_DEPTH, P, F>(rt, y, off, prune, f, cache, false)?;
                        if a.borrow().same(x) && b.borrow().same(y) { drop((a, b)); e.to_owned() }
                        else { mk_app(rt, a, b)? }
                    }
                    ExprView::Lam(v) => {
                        let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                        let ty = go::<C, BY_DEPTH, P, F>(rt, x, off, prune, f, cache, false)?;
                        let b = go::<C, BY_DEPTH, P, F>(rt, y, off + 1, prune, f, cache, false)?;
                        if ty.borrow().same(x) && b.borrow().same(y) { drop((ty, b)); e.to_owned() }
                        else {
                            let n = v.binder_name(rt)?.to_owned();
                            let bi = v.binder_info(rt)?;
                            mk_binding(rt, LAM, n, ty, b, bi)?
                        }
                    }
                    ExprView::ForallE(v) => {
                        let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                        let ty = go::<C, BY_DEPTH, P, F>(rt, x, off, prune, f, cache, false)?;
                        let b = go::<C, BY_DEPTH, P, F>(rt, y, off + 1, prune, f, cache, false)?;
                        if ty.borrow().same(x) && b.borrow().same(y) { drop((ty, b)); e.to_owned() }
                        else {
                            let n = v.binder_name(rt)?.to_owned();
                            let bi = v.binder_info(rt)?;
                            mk_binding(rt, FORALL, n, ty, b, bi)?
                        }
                    }
                    ExprView::LetE(v) => {
                        let (x, y, z) = (v.type_(rt)?, v.value(rt)?, v.body(rt)?);
                        let ty = go::<C, BY_DEPTH, P, F>(rt, x, off, prune, f, cache, false)?;
                        let val = go::<C, BY_DEPTH, P, F>(rt, y, off, prune, f, cache, false)?;
                        let b = go::<C, BY_DEPTH, P, F>(rt, z, off + 1, prune, f, cache, false)?;
                        if ty.borrow().same(x) && val.borrow().same(y) && b.borrow().same(z) { drop((ty, val, b)); e.to_owned() }
                        else {
                            let n = v.decl_name(rt)?.to_owned();
                            let nd = v.nondep(rt)?;
                            mk_let(rt, n, ty, val, b, nd)?
                        }
                    }
                    ExprView::Mdata(v) => {
                        let old = v.expr(rt)?;
                        let x = go::<C, BY_DEPTH, P, F>(rt, old, off, prune, f, cache, false)?;
                        if x.borrow().same(old) { drop(x); e.to_owned() }
                        else { let d = v.data(rt)?.to_owned(); mk_mdata(rt, d, x)? }
                    }
                    ExprView::Proj(v) => {
                        let old = v.struct_(rt)?;
                        let x = go::<C, BY_DEPTH, P, F>(rt, old, off, prune, f, cache, false)?;
                        if x.borrow().same(old) { drop(x); e.to_owned() }
                        else { let s = v.type_name(rt)?.to_owned(); let i = v.idx(rt)?.to_owned(); mk_proj(rt, s, i, x)? }
                    }
                    _ => return Ok(e.to_owned()),
                }
        }
    };
    if shared {
        cache.insert(key, r.clone());
    }
    Ok(r)
}

#[inline(always)]
fn keep(_e: E) -> R<Step> {
    Ok(Step::Keep)
}


/// `f a₁ … aₙ`.
fn apply<C: Core>(rt: &mut Rt<H<C>>, mut f: Obj<lean::Expr>, args: &[E]) -> R<Obj<lean::Expr>> {
    for &a in args {
        f = mk_app(rt, f, a.to_owned())?;
    }
    Ok(f)
}

/// The identity of a free variable or metavariable: its kind and id.
fn variable<'a, C: Core>(rt: &mut Rt<H<C>>, e: E<'a>) -> R<Option<(usize, Ref<'a, lean::Name>)>> {
    Ok(match e.view(rt)? {
        ExprView::Fvar(v) => Some((FVAR, v.fvar_id(rt)?)),
        ExprView::Mvar(v) => Some((MVAR, v.mvar_id(rt)?)),
        _ => None,
    })
}

struct AbstractKeys<'a> {
    single: Option<(usize, u64, Ref<'a, lean::Name>)>,
    keys: smallvec::SmallVec<[Option<(usize, u64, Ref<'a, lean::Name>)>; 8]>,
    index: Option<FxHashMap<(usize, u64), smallvec::SmallVec<[usize; 2]>>>,
}

impl<'a> AbstractKeys<'a> {
    #[inline(always)]
    fn find(&self, kind: usize, id: Ref<'_, lean::Name>) -> Option<usize> {
        let h = id.hash();
        if let Some((k, kh, kn)) = self.single {
            return if k == kind && kh == h && lean_rt::name::eq(kn, id) { Some(0) } else { None };
        }
        self.find_multi(kind, h, id)
    }

    #[inline]
    fn find_multi(&self, kind: usize, h: u64, id: Ref<'_, lean::Name>) -> Option<usize> {
        let n = self.keys.len();
        if let Some(index) = &self.index {
            let bucket = index.get(&(kind, h))?;
            for &i in bucket.iter().rev() {
                if let Some((_, _, kn)) = self.keys[i] && lean_rt::name::eq(kn, id) {
                    return Some(n - i - 1);
                }
            }
            return None;
        }
        for i in (0..n).rev() {
            if let Some((k, kh, kn)) = self.keys[i] && k == kind && kh == h && lean_rt::name::eq(kn, id) {
                return Some(n - i - 1);
            }
        }
        None
    }
}

struct AbstractCtx<'a, 'b> {
    need_mask: u64,
    /// When true, `known_fvars` is empty and `native_lower_bound == u32::MAX`;
    /// all uses of both sit behind `!ctx.any_fvar_alt`.
    any_fvar_alt: bool,
    keys: &'b AbstractKeys<'a>,
    known_fvars: &'b [u32],
    native_lower_bound: u32,
    cache: FxHashMap<(usize, u32), Option<Obj<lean::Expr>>>,
    native_cache: Option<Box<crate::env::TCache>>,
}

/// `abstract e xs`: occurrences of the free variables or metavariables `xs[i]` become loose bound variables,
/// `xs[n - 1]` the innermost.
pub fn abstract_<C: Core>(rt: &mut Rt<H<C>>, e: E, xs: &[E]) -> R<Obj<lean::Expr>> {
    if xs.is_empty() {
        return Ok(e.to_owned());
    }
    let mut keys: smallvec::SmallVec<[Option<(usize, u64, Ref<'_, lean::Name>)>; 8]> = smallvec::SmallVec::new();
    let mut single = None;
    let mut need_mask: u64 = 0;
    let has_alts = !rt.host.hs.fvar_alts().is_empty();
    let mut any_fvar_alt = false;
    if xs.len() == 1 {
        if let Some((k, id)) = variable(rt, xs[0])? {
            if k == FVAR {
                need_mask |= 1 << 40;
                if has_alts && rt.host.hs.fvar_alts_of(id).is_some() {
                    any_fvar_alt = true;
                }
            } else {
                need_mask |= 1 << 41;
            }
            single = Some((k, id.hash(), id));
        }
    } else {
        keys.reserve(xs.len());
        for &x in xs {
            match variable(rt, x)? {
                Some((k, id)) => {
                    if k == FVAR {
                        need_mask |= 1 << 40;
                        if has_alts && !any_fvar_alt && rt.host.hs.fvar_alts_of(id).is_some() {
                            any_fvar_alt = true;
                        }
                    } else {
                        need_mask |= 1 << 41;
                    }
                    keys.push(Some((k, id.hash(), id)));
                }
                None => {
                    keys.push(None);
                }
            }
        }
    }
    if need_mask == 0 || expr_flags(rt, e)? & need_mask == 0 {
        return Ok(e.to_owned());
    }
    // Pre-resolve native FVar IDs (using `u32::MAX` for non-engine entries) and their lower bound once,
    // so `K_EXPR` handle subtrees without abstracted MVars (or aliased `fvar_alts`) prune in O(1) or share one `TCache`.
    let mut known_fvars: smallvec::SmallVec<[u32; 8]> = smallvec::SmallVec::new();
    let native_lower_bound = if any_fvar_alt {
        u32::MAX
    } else {
        known_fvars.reserve(xs.len());
        for &x in xs {
            let id = match known_expr(&mut rt.host, x)? {
                Some(ex) => match rt.elab().m.st_ref().get(ex) {
                    crate::expr::E::FVar(i) => i,
                    _ => u32::MAX,
                },
                None => u32::MAX,
            };
            known_fvars.push(id);
        }
        let st = rt.elab().m.st_ref();
        known_fvars.iter().map(|&x| st.fvar_lower_bound(x)).min().unwrap_or(u32::MAX)
    };
    let index = (keys.len() > 8).then(|| {
        let mut map: FxHashMap<(usize, u64), smallvec::SmallVec<[usize; 2]>> = FxHashMap::default();
        map.reserve(keys.len());
        for (i, entry) in keys.iter().enumerate() {
            if let Some((k, kh, _)) = *entry {
                map.entry((k, kh)).or_default().push(i);
            }
        }
        map
    });
    let lookup = AbstractKeys { single, keys, index };
    let mut ctx = AbstractCtx {
        need_mask,
        any_fvar_alt,
        keys: &lookup,
        known_fvars: &known_fvars,
        native_lower_bound,
        cache: FxHashMap::default(),
        native_cache: None,
    };
    let res = abstract_go(rt, &mut ctx, e, 0, true);
    if let Some(c) = ctx.native_cache {
        rt.elab().m.st().pool.give(c);
    }
    Ok(res?.unwrap_or_else(|| e.to_owned()))
}

fn abstract_go<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: &mut AbstractCtx<'_, '_>,
    e: E,
    off: u32,
    root: bool,
) -> R<Option<Obj<lean::Expr>>> {
    let er = e.erase();
    if !er.is_external() {
        let data = er.scalar_field::<u64>(er.num_objs(), 0);
        if data & ctx.need_mask == 0 {
            return Ok(None);
        }
        let tag = er.tag();
        if tag == 5 {
            let shared = !root && e.is_shared();
            let key = (e.addr(), off);
            if shared && !ctx.cache.is_empty() && let Some(r) = ctx.cache.get(&key) {
                return Ok(r.clone());
            }
            let mut spine: smallvec::SmallVec<[(E<'_>, E<'_>); 16]> = smallvec::SmallVec::new();
            let mut cur = e;
            let mut head_pruned = false;
            loop {
                let ExprView::App(v) = cur.view(rt)? else { unreachable!() };
                let (f, a) = (v.fn_(rt)?, v.arg(rt)?);
                spine.push((f, a));
                let fer = f.erase();
                if !fer.is_external() && fer.tag() == 5 && !f.is_shared() {
                    let fdata = fer.scalar_field::<u64>(fer.num_objs(), 0);
                    if fdata & ctx.need_mask == 0 {
                        head_pruned = true;
                        break;
                    }
                    cur = f;
                } else {
                    cur = f;
                    break;
                }
            }
            let mut acc = if head_pruned { None } else { abstract_go(rt, ctx, cur, off, false)? };
            for (f, a) in spine.into_iter().rev() {
                let b = abstract_go(rt, ctx, a, off, false)?;
                acc = match (acc, b) {
                    (None, None) => None,
                    (f_r, a_r) => Some(mk_app(rt, f_r.unwrap_or_else(|| f.to_owned()), a_r.unwrap_or_else(|| a.to_owned()))?),
                };
            }
            if shared {
                ctx.cache.insert(key, acc.clone());
            }
            return Ok(acc);
        }
        if tag == 1 {
            let ExprView::Fvar(v) = e.view(rt)? else { unreachable!() };
            let id = v.fvar_id(rt)?;
            if let Some(rel) = ctx.keys.find(FVAR, id) {
                return Ok(Some(mk_bvar(rt, off as usize + rel)?));
            }
            return Ok(None);
        }
        if tag == 2 {
            let ExprView::Mvar(v) = e.view(rt)? else { unreachable!() };
            let id = v.mvar_id(rt)?;
            if let Some(rel) = ctx.keys.find(MVAR, id) {
                return Ok(Some(mk_bvar(rt, off as usize + rel)?));
            }
            return Ok(None);
        }
        return abstract_go_plain_other(rt, ctx, e, off, root);
    }
    if !ctx.any_fvar_alt
        && let Some((k, _)) = er.external_word()
        && k & 0xff == super::handles::K_EXPR
        && !rt.host.hs.has_rebound_names()
    {
        let native = crate::expr::Expr((k >> 32) as u32);
        if ctx.need_mask & (1 << 41) == 0 || !rt.elab().m.st_ref().ex.has_mvar(native) {
            if native.0 < ctx.native_lower_bound {
                return Ok(None);
            }
            let r = rt.elab().m.abstract_fvars_with_cache(
                native, off, ctx.known_fvars, ctx.native_lower_bound, &mut ctx.native_cache,
            );
            return Ok(if r == native { None } else { Some(expr(&mut rt.host, r)) });
        }
    }
    abstract_go_ext(rt, ctx, e, off, root)
}

#[inline(never)]
fn abstract_go_plain_other<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: &mut AbstractCtx<'_, '_>,
    e: E,
    off: u32,
    root: bool,
) -> R<Option<Obj<lean::Expr>>> {
    let shared = !root && e.is_shared();
    let key = (e.addr(), off);
    if shared && !ctx.cache.is_empty() && let Some(r) = ctx.cache.get(&key) {
        return Ok(r.clone());
    }
    let r = match e.view(rt)? {
        ExprView::Lam(v) => {
            let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
            let ty = abstract_go(rt, ctx, x, off, false)?;
            let b = abstract_go(rt, ctx, y, off + 1, false)?;
            match (ty, b) {
                (None, None) => None,
                (ty, b) => {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    Some(mk_binding(rt, LAM, n, ty.unwrap_or_else(|| x.to_owned()), b.unwrap_or_else(|| y.to_owned()), bi)?)
                }
            }
        }
        ExprView::ForallE(v) => {
            let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
            let ty = abstract_go(rt, ctx, x, off, false)?;
            let b = abstract_go(rt, ctx, y, off + 1, false)?;
            match (ty, b) {
                (None, None) => None,
                (ty, b) => {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    Some(mk_binding(rt, FORALL, n, ty.unwrap_or_else(|| x.to_owned()), b.unwrap_or_else(|| y.to_owned()), bi)?)
                }
            }
        }
        ExprView::LetE(v) => {
            let (x, y, z) = (v.type_(rt)?, v.value(rt)?, v.body(rt)?);
            let ty = abstract_go(rt, ctx, x, off, false)?;
            let val = abstract_go(rt, ctx, y, off, false)?;
            let b = abstract_go(rt, ctx, z, off + 1, false)?;
            match (ty, val, b) {
                (None, None, None) => None,
                (ty, val, b) => {
                    let n = v.decl_name(rt)?.to_owned();
                    let nd = v.nondep(rt)?;
                    Some(mk_let(rt, n, ty.unwrap_or_else(|| x.to_owned()), val.unwrap_or_else(|| y.to_owned()), b.unwrap_or_else(|| z.to_owned()), nd)?)
                }
            }
        }
        ExprView::Mdata(v) => {
            let old = v.expr(rt)?;
            match abstract_go(rt, ctx, old, off, false)? {
                None => None,
                Some(x) => {
                    let d = v.data(rt)?.to_owned();
                    Some(mk_mdata(rt, d, x)?)
                }
            }
        }
        ExprView::Proj(v) => {
            let old = v.struct_(rt)?;
            match abstract_go(rt, ctx, old, off, false)? {
                None => None,
                Some(x) => {
                    let sn = v.type_name(rt)?.to_owned();
                    let i = v.idx(rt)?.to_owned();
                    Some(mk_proj(rt, sn, i, x)?)
                }
            }
        }
        _ => return Ok(None),
    };
    if shared {
        ctx.cache.insert(key, r.clone());
    }
    Ok(r)
}

#[cold]
#[inline(never)]
fn abstract_go_ext<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: &mut AbstractCtx<'_, '_>,
    e: E,
    off: u32,
    root: bool,
) -> R<Option<Obj<lean::Expr>>> {
    let er = e.erase();
    if expr_flags(rt, e)? & ctx.need_mask == 0 {
        return Ok(None);
    }
    let shared = !root && e.is_shared();
    let key = (e.addr(), off);
    if shared && !ctx.cache.is_empty() && let Some(r) = ctx.cache.get(&key) {
        return Ok(r.clone());
    }
    if !ctx.any_fvar_alt
        && let Some(native) = super::handles::expr_handle(&mut rt.host, er)?
        && (ctx.need_mask & (1 << 41) == 0 || !rt.elab().m.st_ref().ex.has_mvar(native))
    {
        let r = rt.elab().m.abstract_fvars_with_cache(
            native, off, ctx.known_fvars, ctx.native_lower_bound, &mut ctx.native_cache,
        );
        let out = if r == native { None } else { Some(expr(&mut rt.host, r)) };
        if shared {
            ctx.cache.insert(key, out.clone());
        }
        return Ok(out);
    }
    let r = match e.view(rt)? {
        ExprView::Fvar(v) => {
            let id = v.fvar_id(rt)?;
            match ctx.keys.find(FVAR, id) {
                Some(rel) => Some(mk_bvar(rt, off as usize + rel)?),
                None => return Ok(None),
            }
        }
        ExprView::Mvar(v) => {
            let id = v.mvar_id(rt)?;
            match ctx.keys.find(MVAR, id) {
                Some(rel) => Some(mk_bvar(rt, off as usize + rel)?),
                None => return Ok(None),
            }
        }
        ExprView::App(v) => {
            let (x, y) = (v.fn_(rt)?, v.arg(rt)?);
            let a = abstract_go(rt, ctx, x, off, false)?;
            let b = abstract_go(rt, ctx, y, off, false)?;
            match (a, b) {
                (None, None) => None,
                (a, b) => Some(mk_app(rt, a.unwrap_or_else(|| x.to_owned()), b.unwrap_or_else(|| y.to_owned()))?),
            }
        }
        ExprView::Lam(v) => {
            let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
            let ty = abstract_go(rt, ctx, x, off, false)?;
            let b = abstract_go(rt, ctx, y, off + 1, false)?;
            match (ty, b) {
                (None, None) => None,
                (ty, b) => {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    Some(mk_binding(rt, LAM, n, ty.unwrap_or_else(|| x.to_owned()), b.unwrap_or_else(|| y.to_owned()), bi)?)
                }
            }
        }
        ExprView::ForallE(v) => {
            let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
            let ty = abstract_go(rt, ctx, x, off, false)?;
            let b = abstract_go(rt, ctx, y, off + 1, false)?;
            match (ty, b) {
                (None, None) => None,
                (ty, b) => {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    Some(mk_binding(rt, FORALL, n, ty.unwrap_or_else(|| x.to_owned()), b.unwrap_or_else(|| y.to_owned()), bi)?)
                }
            }
        }
        ExprView::LetE(v) => {
            let (x, y, z) = (v.type_(rt)?, v.value(rt)?, v.body(rt)?);
            let ty = abstract_go(rt, ctx, x, off, false)?;
            let val = abstract_go(rt, ctx, y, off, false)?;
            let b = abstract_go(rt, ctx, z, off + 1, false)?;
            match (ty, val, b) {
                (None, None, None) => None,
                (ty, val, b) => {
                    let n = v.decl_name(rt)?.to_owned();
                    let nd = v.nondep(rt)?;
                    Some(mk_let(rt, n, ty.unwrap_or_else(|| x.to_owned()), val.unwrap_or_else(|| y.to_owned()), b.unwrap_or_else(|| z.to_owned()), nd)?)
                }
            }
        }
        ExprView::Mdata(v) => {
            let old = v.expr(rt)?;
            match abstract_go(rt, ctx, old, off, false)? {
                None => None,
                Some(x) => {
                    let d = v.data(rt)?.to_owned();
                    Some(mk_mdata(rt, d, x)?)
                }
            }
        }
        ExprView::Proj(v) => {
            let old = v.struct_(rt)?;
            match abstract_go(rt, ctx, old, off, false)? {
                None => None,
                Some(x) => {
                    let s = v.type_name(rt)?.to_owned();
                    let i = v.idx(rt)?.to_owned();
                    Some(mk_proj(rt, s, i, x)?)
                }
            }
        }
        _ => return Ok(None),
    };
    if shared {
        ctx.cache.insert(key, r.clone());
    }
    Ok(r)
}


/// A level's constructor index.
fn level_kind(v: LevelView) -> usize {
    match v {
        LevelView::Zero => 0,
        LevelView::Succ(_) => 1,
        LevelView::Max(_) => 2,
        LevelView::Imax(_) => 3,
        LevelView::Param(_) => 4,
        LevelView::Mvar(_) => 5,
    }
}

/// Fields of a pair of levels are only needed once their constructors agree.
enum LevelFields<'a> {
    Levels(smallvec::SmallVec<[Ref<'a, lean::Level>; 2]>),
    Name(Ref<'a, lean::Name>),
}

fn level_fields<'a, C: Core>(rt: &mut Rt<H<C>>, l: LevelView<'a>) -> R<LevelFields<'a>> {
    Ok(match l {
        LevelView::Zero => LevelFields::Levels(smallvec::SmallVec::new()),
        LevelView::Succ(v) => LevelFields::Levels([v.field0(rt)?].into_iter().collect()),
        LevelView::Max(v) => LevelFields::Levels([v.field0(rt)?, v.field1(rt)?].into_iter().collect()),
        LevelView::Imax(v) => LevelFields::Levels([v.field0(rt)?, v.field1(rt)?].into_iter().collect()),
        LevelView::Param(v) => LevelFields::Name(v.field0(rt)?),
        LevelView::Mvar(v) => LevelFields::Name(inspect_level_id(rt, v)?),
    })
}

pub fn level_eq<C: Core>(rt: &mut Rt<H<C>>, a: Ref<lean::Level>, b: Ref<lean::Level>) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    let (va, vb) = (a.view(rt)?, b.view(rt)?);
    let (ta, tb) = (level_kind(va), level_kind(vb));
    if ta != tb {
        return Ok(false);
    }
    match (level_fields(rt, va)?, level_fields(rt, vb)?) {
        (LevelFields::Name(x), LevelFields::Name(y)) => Ok(lean_rt::name::eq(x, y)),
        (LevelFields::Levels(xs), LevelFields::Levels(ys)) => {
            for (x, y) in xs.into_iter().zip(ys) {
                if !level_eq(rt, x, y)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => unreachable!("levels of one constructor"),
    }
}
pub(super) fn levels_eq<C: Core>(rt: &mut Rt<H<C>>, mut a: Ref<List<lean::Level>>, mut b: Ref<List<lean::Level>>) -> R<bool> {
    loop {
        match (a.uncons(), b.uncons()) {
            (None, None) => return Ok(true),
            (Some((x, xs)), Some((y, ys))) => {
                if !level_eq(rt, x, y)? {
                    return Ok(false);
                }
                (a, b) = (xs, ys);
            }
            _ => return Ok(false),
        }
    }
}

fn name_eq(x: Ref<lean::Name>, y: Ref<lean::Name>) -> bool {
    lean_rt::name::eq(x, y)
}

/// Stock's `mdata_data(a) == mdata_data(b)` on Lean's metadata maps, as the store compares its own
/// ([`crate::env::Store::mdata_eqv`]).
fn kvmap_eq<C: Core>(rt: &mut Rt<H<C>>, a: Ref<lean::KVMap>, b: Ref<lean::KVMap>) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    let ka = super::handles::kv_of(&mut rt.host, a.erase())?;
    let kb = super::handles::kv_of(&mut rt.host, b.erase())?;
    Ok(rt.elab().m.st_ref().mdata_eqv(ka, kb))
}

/// Structural equality of terms on Lean objects: `Expr.equal` with `binders`, `Expr.eqv` (binder names and
/// infos ignored) without.
pub fn eq<'a, 'b, C: Core>(rt: &mut Rt<H<C>>, a: E<'a>, b: E<'b>, binders: bool) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    let (ra0, rb0) = (a.erase(), b.erase());
    let (ae0, be0) = (ra0.is_external(), rb0.is_external());
    if !ae0 && !be0 {
        if ra0.obj_tag() != rb0.obj_tag()
            || ra0.scalar_field::<u64>(ra0.num_objs(), 0) as u32 != rb0.scalar_field::<u64>(rb0.num_objs(), 0) as u32
        {
            return Ok(false);
        }
    } else if ae0 && be0 {
        if let (Some((ka, _)), Some((kb, _))) = (ra0.external_word(), rb0.external_word())
            && ka & 0xff == super::handles::K_EXPR
            && kb & 0xff == super::handles::K_EXPR
        {
            let (ea, eb) = (crate::expr::Expr((ka >> 32) as u32), crate::expr::Expr((kb >> 32) as u32));
            if ea == eb {
                return Ok(true);
            }
            if rt.host.hs.fvar_alts().is_empty() {
                return Ok(rt.elab().m.st_ref().expr_equal(ea, eb, binders));
            }
        }
    } else {
        let (h_side, p_side) = if ae0 { (ra0, rb0) } else { (rb0, ra0) };
        if let Some((kh, dh)) = h_side.external_word()
            && kh & 0xff == super::handles::K_EXPR
        {
            if super::handles::handle_tag(kh) != p_side.obj_tag() {
                return Ok(false);
            }
            if let Some(hd) = rt.host.hs.slot_data(dh)
                && hd as u32 != p_side.scalar_field::<u64>(p_side.num_objs(), 0) as u32
            {
                return Ok(false);
            }
            let ea = crate::expr::Expr((kh >> 32) as u32);
            return if ae0 { eq_native_lean(rt, ea, b, binders) } else { eq_native_lean(rt, ea, a, binders) };
        }
    }
    thread_local! {
        static SEEN: std::cell::RefCell<Option<FxHashSet<(usize, usize)>>> = const { std::cell::RefCell::new(None) };
    }
    struct SeenGuard(Option<FxHashSet<(usize, usize)>>);
    impl SeenGuard {
        #[inline]
        fn insert(&mut self, pair: (usize, usize)) -> bool {
            let set = self.0.get_or_insert_with(|| {
                SEEN.with(|cell| cell.borrow_mut().take()).unwrap_or_default()
            });
            set.insert(pair)
        }
    }
    impl Drop for SeenGuard {
        fn drop(&mut self) {
            if let Some(mut s) = self.0.take()
                && s.capacity() <= 1024
            {
                s.clear();
                SEEN.with(|cell| {
                    let mut slot = cell.borrow_mut();
                    if slot.is_none() {
                        *slot = Some(s);
                    }
                });
            }
        }
    }
    let mut todo: smallvec::SmallVec<[(Ref<'a>, Ref<'b>); 16]> = smallvec::smallvec![(ra0, rb0)];
    let mut seen = SeenGuard(None);
    // Inference compares growing applications against another sharing of the same
    // term. An exact match on the preceding pair discharges only that subproblem.
    // Metavariable projections depend on the active context, so omit them.
    let deep = |r: Ref| {
        if r.is_external() || r.obj_tag() != APP { return false; }
        let data = r.scalar_field::<u64>(r.num_objs(), 0);
        (data >> 32) as u8 == u8::MAX && data & (3 << 41) == 0
    };
    let remember = binders && deep(ra0) && deep(rb0);
    let mut reused = false;
    let mut steps: usize = 0;
    while let Some((ra, rb)) = todo.pop() {
        if ra.same(rb) {
            continue;
        }
        let (ae, be) = (ra.is_external(), rb.is_external());
        if !ae && !be {
            let tag = ra.obj_tag();
            if tag != rb.obj_tag() {
                return Ok(false);
            }
            let ha = ra.scalar_field::<u64>(ra.num_objs(), 0) as u32;
            let hb = rb.scalar_field::<u64>(rb.num_objs(), 0) as u32;
            if ha != hb {
                return Ok(false);
            }
            let (Some(fa), Some(fb)) = (ra.ctor_fields(), rb.ctor_fields()) else {
                return Ok(false);
            };
            match (tag, fa, fb) {
                (0, [ix], [iy]) => {
                    if !ix.same(*iy)
                        && (ix.is_scalar()
                            || iy.is_scalar()
                            || !ix.downcast::<Nat>().map_err(Trap)?.eq(iy.downcast::<Nat>().map_err(Trap)?))
                    {
                        return Ok(false);
                    }
                }
                (1 | 2, [nx], [ny]) => {
                    if !lean_rt::name::eq_any(*nx, *ny) {
                        return Ok(false);
                    }
                }
                (3, [lx], [ly]) => {
                    if !lx.same(*ly)
                        && !level_eq(rt, lx.downcast().map_err(Trap)?, ly.downcast().map_err(Trap)?)?
                    {
                        return Ok(false);
                    }
                }
                (4, [nx, ux], [ny, uy]) => {
                    if !lean_rt::name::eq_any(*nx, *ny) {
                        return Ok(false);
                    }
                    if !ux.same(*uy)
                        && !levels_eq(rt, ux.downcast().map_err(Trap)?, uy.downcast().map_err(Trap)?)?
                    {
                        return Ok(false);
                    }
                }
                (5, [fa0, aa], [fb0, ab]) => {
                    if remember && let Some((x, y)) = &rt.host.hs.equal_apps
                        && ((ra.same(x.borrow().erase()) && rb.same(y.borrow().erase()))
                            || (ra.same(y.borrow().erase()) && rb.same(x.borrow().erase())))
                    {
                        reused = true;
                        continue;
                    }
                    steps += 1;
                    if steps >= 16 && !seen.insert((ra.addr(), rb.addr())) {
                        continue;
                    }
                    if !fa0.same(*fb0) { todo.push((*fa0, *fb0)); }
                    if !aa.same(*ab) { todo.push((*aa, *ab)); }
                }
                (6 | 7, [na, ta, ba], [nb, tb, bb]) => {
                    if binders
                        && (ra.scalar_field::<u8>(3, 8) != rb.scalar_field::<u8>(3, 8)
                            || !lean_rt::name::eq_any(*na, *nb))
                    {
                        return Ok(false);
                    }
                    steps += 1;
                    if steps >= 16 && !seen.insert((ra.addr(), rb.addr())) {
                        continue;
                    }
                    if !ta.same(*tb) { todo.push((*ta, *tb)); }
                    if !ba.same(*bb) { todo.push((*ba, *bb)); }
                }
                (8, [na, ta, va, ba], [nb, tb, vb, bb]) => {
                    if ra.scalar_field::<u8>(4, 8) != rb.scalar_field::<u8>(4, 8)
                        || (binders && !lean_rt::name::eq_any(*na, *nb))
                    {
                        return Ok(false);
                    }
                    steps += 1;
                    if steps >= 16 && !seen.insert((ra.addr(), rb.addr())) {
                        continue;
                    }
                    if !ta.same(*tb) { todo.push((*ta, *tb)); }
                    if !va.same(*vb) { todo.push((*va, *vb)); }
                    if !ba.same(*bb) { todo.push((*ba, *bb)); }
                }
                (9, [lx], [ly]) => {
                    if !lx.same(*ly)
                        && !lit_eq(lx.downcast().map_err(Trap)?, ly.downcast().map_err(Trap)?)
                    {
                        return Ok(false);
                    }
                }
                (10, [da, ba], [db, bb]) => {
                    if !da.same(*db)
                        && !kvmap_eq(rt, da.downcast().map_err(Trap)?, db.downcast().map_err(Trap)?)?
                    {
                        return Ok(false);
                    }
                    steps += 1;
                    if steps >= 16 && !seen.insert((ra.addr(), rb.addr())) {
                        continue;
                    }
                    if !ba.same(*bb) { todo.push((*ba, *bb)); }
                }
                (11, [na, ia, ba], [nb, ib, bb]) => {
                    if !lean_rt::name::eq_any(*na, *nb)
                        || (!ia.same(*ib)
                            && (ia.is_scalar()
                                || ib.is_scalar()
                                || !ia.downcast::<Nat>().map_err(Trap)?.eq(ib.downcast::<Nat>().map_err(Trap)?)))
                    {
                        return Ok(false);
                    }
                    steps += 1;
                    if steps >= 16 && !seen.insert((ra.addr(), rb.addr())) {
                        continue;
                    }
                    if !ba.same(*bb) { todo.push((*ba, *bb)); }
                }
                _ => return Ok(false),
            }
            continue;
        }
        if ae && be {
            if let (Some((ka, _)), Some((kb, _))) = (ra.external_word(), rb.external_word())
                && ka & 0xff == super::handles::K_EXPR
                && kb & 0xff == super::handles::K_EXPR
            {
                let (ea, eb) = (crate::expr::Expr((ka >> 32) as u32), crate::expr::Expr((kb >> 32) as u32));
                if ea == eb {
                    continue;
                }
                if rt.host.hs.fvar_alts().is_empty() {
                    if !rt.elab().m.st_ref().expr_equal(ea, eb, binders) {
                        return Ok(false);
                    }
                    continue;
                }
            }
        } else if ae != be {
            let (h_side, p_side) = if ae { (ra, rb) } else { (rb, ra) };
            if let Some((kh, dh)) = h_side.external_word()
                && kh & 0xff == super::handles::K_EXPR
            {
                if super::handles::handle_tag(kh) != p_side.obj_tag() {
                    return Ok(false);
                }
                if let Some(hd) = rt.host.hs.slot_data(dh)
                    && hd as u32 != p_side.scalar_field::<u64>(p_side.num_objs(), 0) as u32
                {
                    return Ok(false);
                }
                let ea = crate::expr::Expr((kh >> 32) as u32);
                let ok = if ae {
                    eq_native_lean(rt, ea, rb.downcast().map_err(Trap)?, binders)?
                } else {
                    eq_native_lean(rt, ea, ra.downcast().map_err(Trap)?, binders)?
                };
                if !ok {
                    return Ok(false);
                }
                continue;
            }
        }
        let a: E<'a> = ra.downcast().map_err(Trap)?;
        let b: E<'b> = rb.downcast().map_err(Trap)?;
        if expr_data(rt, a)? as u32 != expr_data(rt, b)? as u32 {
            return Ok(false);
        }
        crate::units::unit(crate::units::Path::Eqv);
        steps += 1;
        if steps >= 16 && !seen.insert((ra.addr(), rb.addr())) {
            continue;
        }
        match (a.view(rt)?, b.view(rt)?) {
            (ExprView::Bvar(x), ExprView::Bvar(y)) => {
                if !x.de_bruijn_index(rt)?.same(y.de_bruijn_index(rt)?) {
                    return Ok(false);
                }
            }
            (ExprView::Lit(x), ExprView::Lit(y)) => {
                if !lit_eq(x.field0(rt)?, y.field0(rt)?) {
                    return Ok(false);
                }
            }
            (ExprView::Fvar(x), ExprView::Fvar(y)) => {
                if !name_eq(x.fvar_id(rt)?, y.fvar_id(rt)?) {
                    return Ok(false);
                }
            }
            (ExprView::Mvar(x), ExprView::Mvar(y)) => {
                if !name_eq(x.mvar_id(rt)?, y.mvar_id(rt)?) {
                    return Ok(false);
                }
            }
            (ExprView::Sort(x), ExprView::Sort(y)) => {
                let (x, y) = (x.u(rt)?, y.u(rt)?);
                if !level_eq(rt, x, y)? {
                    return Ok(false);
                }
            }
            (ExprView::Const(x), ExprView::Const(y)) => {
                if !name_eq(x.decl_name(rt)?, y.decl_name(rt)?) {
                    return Ok(false);
                }
                let (us, vs) = (x.us(rt)?, y.us(rt)?);
                if !levels_eq(rt, us, vs)? {
                    return Ok(false);
                }
            }
            (ExprView::App(x), ExprView::App(y)) => todo.extend([(x.fn_(rt)?.erase(), y.fn_(rt)?.erase()), (x.arg(rt)?.erase(), y.arg(rt)?.erase())]),
            (ExprView::Lam(x), ExprView::Lam(y)) => {
                if binders && (!name_eq(x.binder_name(rt)?, y.binder_name(rt)?) || x.binder_info(rt)? != y.binder_info(rt)?) {
                    return Ok(false);
                }
                todo.extend([(x.binder_type(rt)?.erase(), y.binder_type(rt)?.erase()), (x.body(rt)?.erase(), y.body(rt)?.erase())]);
            }
            (ExprView::ForallE(x), ExprView::ForallE(y)) => {
                if binders && (!name_eq(x.binder_name(rt)?, y.binder_name(rt)?) || x.binder_info(rt)? != y.binder_info(rt)?) {
                    return Ok(false);
                }
                todo.extend([(x.binder_type(rt)?.erase(), y.binder_type(rt)?.erase()), (x.body(rt)?.erase(), y.body(rt)?.erase())]);
            }
            (ExprView::LetE(x), ExprView::LetE(y)) => {
                if x.nondep(rt)? != y.nondep(rt)? || (binders && !name_eq(x.decl_name(rt)?, y.decl_name(rt)?)) {
                    return Ok(false);
                }
                todo.extend([(x.type_(rt)?.erase(), y.type_(rt)?.erase()), (x.value(rt)?.erase(), y.value(rt)?.erase()), (x.body(rt)?.erase(), y.body(rt)?.erase())]);
            }
            (ExprView::Mdata(x), ExprView::Mdata(y)) => {
                let (da, db) = (x.data(rt)?, y.data(rt)?);
                if !kvmap_eq(rt, da, db)? {
                    return Ok(false);
                }
                todo.push((x.expr(rt)?.erase(), y.expr(rt)?.erase()));
            }
            (ExprView::Proj(x), ExprView::Proj(y)) => {
                if !name_eq(x.type_name(rt)?, y.type_name(rt)?) || !x.idx(rt)?.eq(y.idx(rt)?) {
                    return Ok(false);
                }
                todo.push((x.struct_(rt)?.erase(), y.struct_(rt)?.erase()));
            }
            _ => return Ok(false),
        }
    }
    // Keep a pair only when it saved a walk or the walk needed a visited set.
    if remember && (reused || seen.0.is_some()) {
        rt.host.hs.equal_apps = Some((a.to_owned(), b.to_owned()));
    }
    Ok(true)
}

/// Budgeted structural equality of terms (`Expr.eqvBudgeted` / `Expr.equalBudgeted`).
/// Returns `Lean.LBool` tag: `0` = false, `1` = true, `2` = undef (budget exhausted).
pub(super) fn eq_budgeted<'a, 'b, C: Core>(
    rt: &mut Rt<H<C>>,
    a: E<'a>,
    b: E<'b>,
    binders: bool,
    mut remaining: usize,
) -> R<u8> {
    enum Work<'a, 'b> {
        Pair(E<'a>, E<'b>, bool),
        AppSpine(E<'a>, E<'b>),
        Fields(E<'a>, E<'b>),
        MData(Ref<'a, lean::KVMap>, Ref<'b, lean::KVMap>),
    }
    // A non-application shared head is free. An application in the function
    // spine still consumes a step, even when both pointers are identical.
    #[inline]
    fn push_spine<'a, 'b, C: Core>(
        rt: &mut Rt<H<C>>,
        todo: &mut smallvec::SmallVec<[Work<'a, 'b>; 16]>,
        a: E<'a>,
        b: E<'b>,
    ) -> R<()> {
        if !a.same(b) || a.is_external() || matches!(a.view(rt)?, ExprView::App(_)) {
            todo.push(Work::AppSpine(a, b));
        }
        Ok(())
    }
    let mut todo: smallvec::SmallVec<[Work<'a, 'b>; 16]> = smallvec::smallvec![Work::Pair(a, b, true)];
    let mut seen: Option<FxHashSet<(usize, usize)>> = None;
    let consume_n = |rem: &mut usize, n: usize| -> bool {
        if *rem < n {
            *rem = 0;
            false
        } else {
            *rem -= n;
            true
        }
    };
    let charge_payload = |root: Ref<'_>, rem: &mut usize| -> bool {
        let mut stack: smallvec::SmallVec<[Ref<'_>; 16]> = smallvec::smallvec![root];
        while let Some(o) = stack.pop() {
            if o.is_scalar() {
                continue;
            }
            match o.obj_tag() as u8 {
                0..=lean_rt::obj::MAX_CTOR_TAG => {
                    let n = o.num_objs();
                    if !consume_n(rem, n) {
                        return false;
                    }
                    for i in (0..n).rev() {
                        stack.push(o.field(i));
                    }
                }
                lean_rt::obj::ARRAY => {
                    let n = o.array_size();
                    if !consume_n(rem, n) {
                        return false;
                    }
                    for i in (0..n).rev() {
                        stack.push(o.array_get(i));
                    }
                }
                lean_rt::obj::STRING => {
                    if !consume_n(rem, o.bytes().len() + 1) {
                        return false;
                    }
                }
                lean_rt::obj::MPZ => {
                    let bytes = o.big_number().map_or(1, |n| (n.bits() as usize).div_ceil(8).max(1));
                    if !consume_n(rem, bytes) {
                        return false;
                    }
                }
                _ => {
                    *rem = 0;
                    return false;
                }
            }
        }
        true
    };
    while let Some(item) = todo.pop() {
        let (a, b, root) = match item {
            Work::Pair(a, b, root) => (a, b, root),
            Work::AppSpine(ca, cb) => {
                if let ExprView::App(xa) = ca.view(rt)? {
                    let ExprView::App(xb) = cb.view(rt)? else {
                        return Ok(0);
                    };
                    if !consume_n(&mut remaining, 1) {
                        return Ok(2);
                    }
                    let (fa, fb) = (xa.fn_(rt)?, xb.fn_(rt)?);
                    push_spine(rt, &mut todo, fa, fb)?;
                    todo.push(Work::Pair(xa.arg(rt)?, xb.arg(rt)?, false));
                } else {
                    todo.push(Work::Pair(ca, cb, false));
                }
                continue;
            }
            // Lean checks these fields after the children. An exhausted
            // comparison of a child must win over a mismatch here.
            Work::Fields(a, b) => {
                let equal = match (a.view(rt)?, b.view(rt)?) {
                    (ExprView::Lam(x), ExprView::Lam(y)) =>
                        name_eq(x.binder_name(rt)?, y.binder_name(rt)?) && x.binder_info(rt)? == y.binder_info(rt)?,
                    (ExprView::ForallE(x), ExprView::ForallE(y)) =>
                        name_eq(x.binder_name(rt)?, y.binder_name(rt)?) && x.binder_info(rt)? == y.binder_info(rt)?,
                    (ExprView::LetE(x), ExprView::LetE(y)) =>
                        x.nondep(rt)? == y.nondep(rt)? && (!binders || name_eq(x.decl_name(rt)?, y.decl_name(rt)?)),
                    (ExprView::Proj(x), ExprView::Proj(y)) =>
                        name_eq(x.type_name(rt)?, y.type_name(rt)?) && x.idx(rt)?.eq(y.idx(rt)?),
                    _ => unreachable!("fields scheduled for matching expression constructors"),
                };
                if !equal { return Ok(0); }
                continue;
            }
            Work::MData(mut ia, mut ib) => {
                while let (Some((pa, ta)), Some((pb, tb))) = (ia.uncons(), ib.uncons()) {
                    if ia.same(ib) {
                        break;
                    }
                    if !consume_n(&mut remaining, 1) {
                        return Ok(2);
                    }
                    if !name_eq(pa.fst(), pb.fst()) {
                        return Ok(0);
                    }
                    let (da, db) = (pa.snd().erase(), pb.snd().erase());
                    if !da.same(db) {
                        if da.obj_tag() != db.obj_tag() {
                            return Ok(0);
                        }
                        match da.obj_tag() {
                            0 => {
                                let (sa, sb) = (da.field(0), db.field(0));
                                if !sa.same(sb) {
                                    let (bx, by) = (sa.bytes(), sb.bytes());
                                    if bx.len() != by.len() {
                                        return Ok(0);
                                    }
                                    if !consume_n(&mut remaining, bx.len()) {
                                        return Ok(2);
                                    }
                                    if bx != by {
                                        return Ok(0);
                                    }
                                }
                            }
                            5 => {
                                if !charge_payload(da, &mut remaining) || !charge_payload(db, &mut remaining) {
                                    return Ok(2);
                                }
                                let ka = Obj::<lean::KVMap>::list_of(std::iter::once(pa.to_owned()));
                                let kb = Obj::<lean::KVMap>::list_of(std::iter::once(pb.to_owned()));
                                if !kvmap_eq(rt, ka.borrow(), kb.borrow())? {
                                    return Ok(0);
                                }
                            }
                            _ => {
                                let ka = Obj::<lean::KVMap>::list_of(std::iter::once(pa.to_owned()));
                                let kb = Obj::<lean::KVMap>::list_of(std::iter::once(pb.to_owned()));
                                if !kvmap_eq(rt, ka.borrow(), kb.borrow())? {
                                    return Ok(0);
                                }
                            }
                        }
                    }
                    ia = ta;
                    ib = tb;
                }
                if ia.is_scalar() != ib.is_scalar() {
                    return Ok(0);
                }
                continue;
            }
        };
        if a.same(b) {
            continue;
        }
        let (ra, rb) = (a.erase(), b.erase());
        if let (Some((ka, _)), Some((kb, _))) = (ra.external_word(), rb.external_word())
            && ka & 0xff == super::handles::K_EXPR
            && kb & 0xff == super::handles::K_EXPR
            && (ka >> 32) == (kb >> 32)
        {
            continue;
        }
        if expr_data(rt, a)? as u32 != expr_data(rt, b)? as u32 {
            return Ok(0);
        }
        let (va, vb) = (a.view(rt)?, b.view(rt)?);
        match (va, vb) {
            (ExprView::Bvar(x), ExprView::Bvar(y)) => {
                let (ix, iy) = (x.de_bruijn_index(rt)?, y.de_bruijn_index(rt)?);
                if !ix.same(iy) && !ix.eq(iy) {
                    return Ok(0);
                }
                continue;
            }
            (ExprView::Lit(x), ExprView::Lit(y)) => {
                match (x.field0(rt)?.view(), y.field0(rt)?.view()) {
                    (lean::LiteralView::NatVal(nx), lean::LiteralView::NatVal(ny)) => {
                        if !nx.val().eq(ny.val()) {
                            return Ok(0);
                        }
                    }
                    (lean::LiteralView::StrVal(sx), lean::LiteralView::StrVal(sy)) => {
                        let (sa, sb) = (sx.val(), sy.val());
                        if !sa.same(sb) {
                            let (bx, by) = (sa.bytes(), sb.bytes());
                            if bx.len() != by.len() {
                                return Ok(0);
                            }
                            if !consume_n(&mut remaining, bx.len()) {
                                return Ok(2);
                            }
                            if bx != by {
                                return Ok(0);
                            }
                        }
                    }
                    _ => return Ok(0),
                }
                continue;
            }
            (ExprView::Fvar(x), ExprView::Fvar(y)) => {
                if !name_eq(x.fvar_id(rt)?, y.fvar_id(rt)?) {
                    return Ok(0);
                }
                continue;
            }
            (ExprView::Mvar(x), ExprView::Mvar(y)) => {
                if !name_eq(x.mvar_id(rt)?, y.mvar_id(rt)?) {
                    return Ok(0);
                }
                continue;
            }
            (ExprView::Sort(x), ExprView::Sort(y)) => {
                let (lx, ly) = (x.u(rt)?, y.u(rt)?);
                if !level_eq(rt, lx, ly)? {
                    return Ok(0);
                }
                continue;
            }
            _ => {}
        }
        if std::mem::discriminant(&va) != std::mem::discriminant(&vb) { return Ok(0); }
        // A descendant cannot revisit its ancestor in the expression DAG.
        // Without any pending siblings or previous pairs, no cache is needed.
        if !root && (!todo.is_empty() || seen.is_some()) && ra.is_shared() && rb.is_shared() {
            let set = seen.get_or_insert_with(FxHashSet::default);
            if !set.insert((ra.addr(), rb.addr())) {
                continue;
            }
        }
        if !consume_n(&mut remaining, 1) {
            return Ok(2);
        }
        match (va, vb) {
            (ExprView::Const(x), ExprView::Const(y)) => {
                if !name_eq(x.decl_name(rt)?, y.decl_name(rt)?) {
                    return Ok(0);
                }
                let (ux, uy) = (x.us(rt)?, y.us(rt)?);
                if !ux.same(uy) && !levels_eq(rt, ux, uy)? {
                    return Ok(0);
                }
            }
            (ExprView::App(x), ExprView::App(y)) => {
                let (fa, fb) = (x.fn_(rt)?, y.fn_(rt)?);
                push_spine(rt, &mut todo, fa, fb)?;
                todo.push(Work::Pair(x.arg(rt)?, y.arg(rt)?, false));
            }
            (ExprView::Lam(x), ExprView::Lam(y)) => {
                if binders { todo.push(Work::Fields(a, b)); }
                let (ta, tb) = (x.binder_type(rt)?, y.binder_type(rt)?);
                let (ba, bb) = (x.body(rt)?, y.body(rt)?);
                if !ba.same(bb) { todo.push(Work::Pair(ba, bb, false)); }
                if !ta.same(tb) { todo.push(Work::Pair(ta, tb, false)); }
            }
            (ExprView::ForallE(x), ExprView::ForallE(y)) => {
                if binders { todo.push(Work::Fields(a, b)); }
                let (ta, tb) = (x.binder_type(rt)?, y.binder_type(rt)?);
                let (ba, bb) = (x.body(rt)?, y.body(rt)?);
                if !ba.same(bb) { todo.push(Work::Pair(ba, bb, false)); }
                if !ta.same(tb) { todo.push(Work::Pair(ta, tb, false)); }
            }
            (ExprView::LetE(x), ExprView::LetE(y)) => {
                todo.push(Work::Fields(a, b));
                let (ta, tb) = (x.type_(rt)?, y.type_(rt)?);
                let (va, vb) = (x.value(rt)?, y.value(rt)?);
                let (ba, bb) = (x.body(rt)?, y.body(rt)?);
                if !ba.same(bb) { todo.push(Work::Pair(ba, bb, false)); }
                if !va.same(vb) { todo.push(Work::Pair(va, vb, false)); }
                if !ta.same(tb) { todo.push(Work::Pair(ta, tb, false)); }
            }
            (ExprView::Mdata(x), ExprView::Mdata(y)) => {
                todo.push(Work::MData(x.data(rt)?, y.data(rt)?));
                let (ba, bb) = (x.expr(rt)?, y.expr(rt)?);
                if !ba.same(bb) { todo.push(Work::Pair(ba, bb, false)); }
            }
            (ExprView::Proj(x), ExprView::Proj(y)) => {
                todo.push(Work::Fields(a, b));
                let (ba, bb) = (x.struct_(rt)?, y.struct_(rt)?);
                if !ba.same(bb) { todo.push(Work::Pair(ba, bb, false)); }
            }
            _ => return Ok(0),
        }
    }
    Ok(1)
}

/// Structural comparison of a native `Level` against a Lean `Level` without allocating handles.
fn level_eq_native_lean<C: Core>(rt: &mut Rt<H<C>>, la: crate::level::Level, lb: Ref<'_, lean::Level>) -> R<bool> {
    use crate::level::LNode;
    let br = lb.erase();
    if br.is_external() {
        if let Some((kb, _)) = br.external_word()
            && kb & 0xff == super::handles::K_LEVEL
            && la == crate::level::Level((kb >> 32) as u32)
        {
            return Ok(true);
        }
        let a_obj = super::handles::level(&mut rt.host, la);
        return level_eq(rt, a_obj.borrow(), lb);
    }
    let node = rt.elab().m.st_ref().lv.get(la);
    match (node, lb.view(rt)?) {
        (LNode::Zero, LevelView::Zero) => Ok(true),
        (LNode::Succ(x), LevelView::Succ(v)) => {
            let sub = v.field0(rt)?;
            level_eq_native_lean(rt, x, sub)
        }
        (LNode::Max(x, y), LevelView::Max(v)) => {
            let (l1, l2) = (v.field0(rt)?, v.field1(rt)?);
            Ok(level_eq_native_lean(rt, x, l1)? && level_eq_native_lean(rt, y, l2)?)
        }
        (LNode::IMax(x, y), LevelView::Imax(v)) => {
            let (l1, l2) = (v.field0(rt)?, v.field1(rt)?);
            Ok(level_eq_native_lean(rt, x, l1)? && level_eq_native_lean(rt, y, l2)?)
        }
        (LNode::Param(n), LevelView::Param(v)) => {
            if rt.host.hs.is_retained_lmvar(n) {
                return Ok(false);
            }
            let vn = v.field0(rt)?.erase();
            Ok(super::syntax::same_name(&rt.elab().m.st_ref().names, n, vn))
        }
        (LNode::Param(n), LevelView::Mvar(v)) => {
            if !rt.host.hs.is_retained_lmvar(n) {
                return Ok(false);
            }
            let vn = inspect_level_id(rt, v)?.erase();
            Ok(super::syntax::same_name(&rt.elab().m.st_ref().names, n, vn))
        }
        (LNode::MVar(i), LevelView::Mvar(v)) => {
            let vn = inspect_level_id(rt, v)?;
            let n = super::handles::level_name(&mut rt.host, i);
            Ok(name_eq(n.borrow(), vn))
        }
        _ => Ok(false),
    }
}

fn levels_eq_native_lean<C: Core>(rt: &mut Rt<H<C>>, us: crate::level::Levels, mut b: Ref<'_, List<lean::Level>>) -> R<bool> {
    if us == crate::level::Levels(0) {
        return Ok(b.is_scalar());
    }
    let len = rt.elab().m.st_ref().lv.list_get(us).len();
    for i in 0..len {
        let Some((head, tail)) = b.uncons() else {
            return Ok(false);
        };
        let l = rt.elab().m.st_ref().lv.list_get(us)[i];
        if !level_eq_native_lean(rt, l, head)? {
            return Ok(false);
        }
        b = tail;
    }
    Ok(b.is_scalar())
}

/// Zero-handle structural comparison of a native store `Expr` against a Lean `Expr`,
/// avoiding temporary `K_EXPR` child handle projections on mixed `K_EXPR` vs plain Lean `Expr` trees.
pub(super) fn eq_native_lean<'b, C: Core>(rt: &mut Rt<H<C>>, ea: crate::expr::Expr, b0: E<'b>, binders: bool) -> R<bool> {
    use crate::expr::{E as NE, ProjIndex};
    thread_local! {
        static SEEN: std::cell::RefCell<Option<FxHashSet<(u32, usize)>>> = const { std::cell::RefCell::new(None) };
    }
    struct SeenGuard(Option<FxHashSet<(u32, usize)>>);
    impl SeenGuard {
        #[inline]
        fn insert(&mut self, pair: (u32, usize)) -> bool {
            let set = self.0.get_or_insert_with(|| {
                SEEN.with(|cell| cell.borrow_mut().take()).unwrap_or_default()
            });
            set.insert(pair)
        }
    }
    impl Drop for SeenGuard {
        fn drop(&mut self) {
            if let Some(mut s) = self.0.take()
                && s.capacity() <= 1024
            {
                s.clear();
                SEEN.with(|cell| {
                    let mut slot = cell.borrow_mut();
                    if slot.is_none() {
                        *slot = Some(s);
                    }
                });
            }
        }
    }
    let mut todo: smallvec::SmallVec<[(crate::expr::Expr, E<'b>); 8]> = smallvec::smallvec![(ea, b0)];
    let mut seen = SeenGuard(None);
    let mut steps = 0usize;
    while let Some((ea, b)) = todo.pop() {
        let br = b.erase();
        if br.is_external() {
            if let Some((kb, _)) = br.external_word()
                && kb & 0xff == super::handles::K_EXPR
            {
                let eb = crate::expr::Expr((kb >> 32) as u32);
                if ea == eb {
                    continue;
                }
                if rt.host.hs.fvar_alts().is_empty() {
                    if !rt.elab().m.st_ref().expr_equal(ea, eb, binders) {
                        return Ok(false);
                    }
                    continue;
                }
            }
            let a_obj = super::handles::term(&mut rt.host, ea);
            if !eq(rt, a_obj.borrow(), b, binders)? {
                return Ok(false);
            }
            continue;
        }
        let node = rt.elab().m.st_ref().get(ea);
        match (node, b.view(rt)?) {
            (NE::BVar(i), ExprView::Bvar(v)) => {
                if v.de_bruijn_index(rt)?.to_machine::<u32>() != Some(i) { return Ok(false); }
            }
            (NE::FVar(i), ExprView::Fvar(v)) => {
                let vn = v.fvar_id(rt)?;
                let n = super::handles::fvar_name(&mut rt.host, i);
                if !name_eq(n.borrow(), vn) { return Ok(false); }
            }
            (NE::MVar(i), ExprView::Mvar(v)) => {
                let vn = v.mvar_id(rt)?;
                let n = super::handles::mvar_name(&mut rt.host, i);
                if !name_eq(n.borrow(), vn) { return Ok(false); }
            }
            (NE::Sort(l), ExprView::Sort(v)) => {
                let lv = v.u(rt)?;
                if !level_eq_native_lean(rt, l, lv)? { return Ok(false); }
            }
            (NE::Const(c, us), ExprView::Const(v)) => {
                let cn = v.decl_name(rt)?.erase();
                if !super::syntax::same_name(&rt.elab().m.st_ref().names, c, cn) { return Ok(false); }
                let lv = v.us(rt)?;
                if !levels_eq_native_lean(rt, us, lv)? { return Ok(false); }
            }
            (NE::App(f, a), ExprView::App(v)) => {
                steps += 1;
                if steps >= 16 && !seen.insert((ea.0, br.addr())) {
                    continue;
                }
                todo.push((f, v.fn_(rt)?));
                todo.push((a, v.arg(rt)?));
            }
            (NE::Lam(n, bi, t, body), ExprView::Lam(v)) => {
                if binders {
                    let vbi = v.binder_info(rt)?;
                    let vn = v.binder_name(rt)?.erase();
                    if bi.code() != vbi || !super::syntax::same_name(&rt.elab().m.st_ref().names, n, vn) {
                        return Ok(false);
                    }
                }
                steps += 1;
                if steps >= 16 && !seen.insert((ea.0, br.addr())) {
                    continue;
                }
                todo.push((t, v.binder_type(rt)?));
                todo.push((body, v.body(rt)?));
            }
            (NE::Pi(n, bi, t, body), ExprView::ForallE(v)) => {
                if binders {
                    let vbi = v.binder_info(rt)?;
                    let vn = v.binder_name(rt)?.erase();
                    if bi.code() != vbi || !super::syntax::same_name(&rt.elab().m.st_ref().names, n, vn) {
                        return Ok(false);
                    }
                }
                steps += 1;
                if steps >= 16 && !seen.insert((ea.0, br.addr())) {
                    continue;
                }
                todo.push((t, v.binder_type(rt)?));
                todo.push((body, v.body(rt)?));
            }
            (NE::Let(n, t, val, body, nd), ExprView::LetE(v)) => {
                if nd != v.nondep(rt)? { return Ok(false); }
                if binders {
                    let vn = v.decl_name(rt)?.erase();
                    if !super::syntax::same_name(&rt.elab().m.st_ref().names, n, vn) {
                        return Ok(false);
                    }
                }
                steps += 1;
                if steps >= 16 && !seen.insert((ea.0, br.addr())) {
                    continue;
                }
                todo.push((t, v.type_(rt)?));
                todo.push((val, v.value(rt)?));
                todo.push((body, v.body(rt)?));
            }
            (NE::Nat(k), ExprView::Lit(v)) => {
                let ok = match v.field0(rt)?.view() {
                    LiteralView::NatVal(nv) => nv.val().to_machine::<u64>() == Some(k),
                    _ => false,
                };
                if !ok { return Ok(false); }
            }
            (NE::BigNat(idx), ExprView::Lit(v)) => {
                let ok = match v.field0(rt)?.view() {
                    LiteralView::NatVal(nv) => {
                        let st = rt.elab().m.st_ref();
                        nv.val().big() == num_bigint::BigInt::from(st.ex.bignats[idx as usize].clone())
                    }
                    _ => false,
                };
                if !ok { return Ok(false); }
            }
            (NE::Str(idx), ExprView::Lit(v)) => {
                let ok = match v.field0(rt)?.view() {
                    LiteralView::StrVal(sv) => sv.val().bytes() == rt.elab().m.st_ref().ex.strs[idx as usize].as_bytes(),
                    _ => false,
                };
                if !ok { return Ok(false); }
            }
            (NE::MData(kv, body), ExprView::Mdata(v)) => {
                let data = v.data(rt)?;
                let lean_kv = super::handles::kv_of(&mut rt.host, data.erase())?;
                if !rt.elab().m.st_ref().mdata_eqv(kv, lean_kv) {
                    return Ok(false);
                }
                steps += 1;
                if steps >= 16 && !seen.insert((ea.0, br.addr())) {
                    continue;
                }
                todo.push((body, v.expr(rt)?));
            }
            (NE::Proj(s, idx, body), ExprView::Proj(v)) => {
                let sn = v.type_name(rt)?.erase();
                if !super::syntax::same_name(&rt.elab().m.st_ref().names, s, sn) { return Ok(false); }
                let idx_ref = v.idx(rt)?;
                let ok = match idx {
                    ProjIndex::Small(i) => idx_ref.to_machine::<u32>() == Some(i),
                    ProjIndex::Big(bi) => idx_ref.big() == num_bigint::BigInt::from(rt.elab().m.st_ref().ex.bignats[bi as usize].clone()),
                };
                if !ok { return Ok(false); }
                steps += 1;
                if steps >= 16 && !seen.insert((ea.0, br.addr())) {
                    continue;
                }
                todo.push((body, v.struct_(rt)?));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// Equality of `Literal`s: `natVal` (small or big) or `strVal`.
fn lit_eq(x: Ref<lean::Literal>, y: Ref<lean::Literal>) -> bool {
    match (x.view(), y.view()) {
        (LiteralView::NatVal(a), LiteralView::NatVal(b)) => a.val().big() == b.val().big(),
        (LiteralView::StrVal(a), LiteralView::StrVal(b)) => a.val().bytes() == b.val().bytes(),
        _ => false,
    }
}


/// `findImpl?` and `findExtImpl?` on Lean objects, including variables outside the engine's context.
/// The extended predicate returns `FindStep` and skips partial applications, as Lean's `for_each_fn<false>`.
pub fn find<H: Host>(rt: &mut Rt<H>, e: E, p: Ref, extended: bool) -> R<Obj<Opt<lean::Expr>>> {
    let mut seen = FxHashSet::default();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        let v = x.view(rt)?;
        if !matches!(v, ExprView::Const(_) | ExprView::Bvar(_) | ExprView::Sort(_)) && x.is_shared() && !seen.insert(x.addr()) {
            continue;
        }
        let step = rt.apply_obj::<Obj>(p.to_owned(), [x.to_owned().erase()])?.borrow().obj_tag();
        if if extended { step == 0 } else { step != 0 } {
            return Ok(Obj::some(x.to_owned()));
        }
        if extended && step == 2 {
            continue;
        }
        match v {
            ExprView::App(a) => {
                todo.push(a.arg(rt)?);
                let mut f = a.fn_(rt)?;
                if extended {
                    while let ExprView::App(g) = f.view(rt)? {
                        todo.push(g.arg(rt)?);
                        f = g.fn_(rt)?;
                    }
                }
                todo.push(f);
            }
            ExprView::Lam(b) => todo.extend([b.body(rt)?, b.binder_type(rt)?]),
            ExprView::ForallE(b) => todo.extend([b.body(rt)?, b.binder_type(rt)?]),
            ExprView::LetE(l) => todo.extend([l.body(rt)?, l.value(rt)?, l.type_(rt)?]),
            ExprView::Proj(p) => todo.push(p.struct_(rt)?),
            ExprView::Mdata(m) => todo.push(m.expr(rt)?),
            _ => {}
        }
    }
    Ok(Obj::none())
}

fn is_lean_grind_const(name: Ref<lean::Name>, leaf_bytes: &[u8]) -> bool {
    use lean_rt::views::NameView;
    let NameView::Str(leaf) = name.view() else { return false };
    if leaf.str().bytes() != leaf_bytes { return false; }
    let NameView::Str(grind) = leaf.pre().view() else { return false };
    if grind.str().bytes() != b"Grind" { return false; }
    let NameView::Str(lean) = grind.pre().view() else { return false };
    lean.str().bytes() == b"Lean" && matches!(lean.pre().view(), NameView::Anonymous)
}

fn is_binder_name_hint_const(name: Ref<lean::Name>) -> bool {
    use lean_rt::views::NameView;
    let NameView::Str(leaf) = name.view() else { return false };
    leaf.str().bytes() == b"binderNameHint" && matches!(leaf.pre().view(), NameView::Anonymous)
}

/// Native port of `Lean.Level.isAlreadyNormalizedCheap` (`Lean/Level.lean`).
pub(super) fn native_level_already_normalized_cheap(lv: &crate::level::LevelStore, mut u: crate::level::Level) -> bool {
    loop {
        match lv.get(u) {
            crate::level::LNode::Zero | crate::level::LNode::Param(_) | crate::level::LNode::MVar(_) => return true,
            crate::level::LNode::Succ(inner) => u = inner,
            crate::level::LNode::Max(_, _) | crate::level::LNode::IMax(_, _) => return false,
        }
    }
}

fn lean_level_already_normalized_cheap<C: Core>(rt: &mut Rt<H<C>>, mut u: Ref<'_, lean::Level>) -> R<bool> {
    loop {
        let r = u.erase();
        if let Some((k, _)) = r.external_word() && k & 0xff == super::handles::K_LEVEL {
            let l = crate::level::Level((k >> 32) as u32);
            return Ok(native_level_already_normalized_cheap(&rt.elab().m.st_ref().lv, l));
        }
        match u.view(rt)? {
            lean::LevelView::Zero | lean::LevelView::Param(_) | lean::LevelView::Mvar(_) => return Ok(true),
            lean::LevelView::Succ(s) => u = s.field0(rt)?,
            lean::LevelView::Max(_) | lean::LevelView::Imax(_) => return Ok(false),
        }
    }
}

fn lean_levels_has_unnormalized<C: Core>(rt: &mut Rt<H<C>>, us: Ref<'_, List<lean::Level>>) -> R<bool> {
    for u in us.iter() {
        if !lean_level_already_normalized_cheap(rt, u)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Native port of `Lean.Meta.Sym.isEtaReducible` (`Lean/Meta/Sym/Eta.lean`) on native store expressions.
pub(super) fn is_eta_reducible_native(st: &crate::env::Store, e: crate::expr::Expr) -> bool {
    use crate::expr::E as NE;
    let mut cur = e;
    let mut n = 0u32;
    while let NE::Lam(_, _, _, b) = st.get(cur) {
        cur = b;
        n = match n.checked_add(1) {
            Some(next) => next,
            None => return false,
        };
    }
    if n == 0 { return false; }
    for i in 0..n {
        let NE::App(f, a) = st.get(cur) else { return false; };
        if !matches!(st.get(a), NE::BVar(j) if j == i) { return false; }
        cur = f;
    }
    !st.has_loose_bvar_below(cur, n)
}

/// Native port of `Lean.Meta.Sym.isEtaReducible` (`Lean/Meta/Sym/Eta.lean`) on Lean `Expr` objects.
fn is_eta_reducible_lean<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<bool> {
    let mut cur = e;
    let mut n = 0u32;
    while let ExprView::Lam(b) = cur.view(rt)? {
        cur = b.body(rt)?;
        n = match n.checked_add(1) {
            Some(next) => next,
            None => return Ok(false),
        };
    }
    if n == 0 { return Ok(false); }
    for i in 0..n {
        let ExprView::App(a) = cur.view(rt)? else { return Ok(false); };
        let arg = a.arg(rt)?;
        let ExprView::Bvar(bv) = arg.view(rt)? else { return Ok(false); };
        if bv.de_bruijn_index(rt)?.to_machine::<u32>() != Some(i) {
            return Ok(false);
        }
        cur = a.fn_(rt)?;
    }
    let range = super::handles::expr_range(rt, cur.erase())?;
    if range == 0 { return Ok(true); }
    for i in 0..n {
        if range < 0xFFFFF && i >= range { break; }
        let hit = match super::handles::expr_handle(&mut rt.host, cur.erase())? {
            Some(ek) => rt.elab().m.st_ref().has_loose_bvar(ek, i),
            None => has_loose_bvar(rt, cur, i)?,
        };
        if hit { return Ok(false); }
    }
    Ok(true)
}

pub(super) const FIND_NEG_CACHE_CAP: usize = 16_384;

/// Fast native `Expr.findImpl?` for recognized zero-capture Lean core predicates on Lean `Expr` objects.
pub(super) fn find_fast_lean<C: Core>(rt: &mut Rt<H<C>>, e: E, pred: FindPred) -> R<Obj<Opt<lean::Expr>>> {
    let bit = 1u16 << (pred as u8);
    if e.is_shared() && !rt.host.find_neg_cache.is_empty() && rt.host.find_neg_cache.get(&e.addr()).is_some_and(|(_, m)| m & bit != 0) {
        return Ok(Obj::none());
    }
    let req_flag: u32 = match pred {
        FindPred::IsMData => crate::expr::F_MDATA,
        FindPred::IsProj => crate::expr::F_PROJ,
        FindPred::IsLet | FindPred::IsDepLet => crate::expr::F_LET,
        _ => 0,
    };
    let mut seen: Option<FxHashSet<usize>> = None;
    let mut steps: usize = 0;
    let mut todo: smallvec::SmallVec<[E<'_>; 32]> = smallvec::smallvec![e];
    while let Some(x) = todo.pop() {
        let rx = x.erase();
        if !rx.is_external() {
            match x.view(rt)? {
                ExprView::Bvar(_) | ExprView::Fvar(_) | ExprView::Mvar(_) | ExprView::Lit(_) => continue,
                ExprView::Sort(s) => {
                    if pred == FindPred::IsUnnormalizedLevel {
                        let u = s.u(rt)?;
                        if !lean_level_already_normalized_cheap(rt, u)? {
                            return Ok(Obj::some(x.to_owned()));
                        }
                    }
                    continue;
                }
                ExprView::Const(c) => {
                    if pred == FindPred::IsBinderNameHint && is_binder_name_hint_const(c.decl_name(rt)?) {
                        return Ok(Obj::some(x.to_owned()));
                    }
                    if pred == FindPred::IsUnnormalizedLevel {
                        let us = c.us(rt)?;
                        if lean_levels_has_unnormalized(rt, us)? {
                            return Ok(Obj::some(x.to_owned()));
                        }
                    }
                    continue;
                }
                ExprView::App(a) => {
                    if rx.is_shared() {
                        if !rt.host.find_neg_cache.is_empty() && rt.host.find_neg_cache.get(&rx.addr()).is_some_and(|(_, m)| m & bit != 0) {
                            continue;
                        }
                        steps += 1;
                        if steps >= 16 && !seen.get_or_insert_with(FxHashSet::default).insert(rx.addr()) {
                            continue;
                        }
                    }
                    let f = a.fn_(rt)?;
                    match pred {
                        FindPred::IsPreMatchCond => {
                            let fr = f.erase();
                            let hit = if !fr.is_external() {
                                matches!(f.view(rt)?, ExprView::Const(c) if is_lean_grind_const(c.decl_name(rt)?, b"PreMatchCond"))
                            } else if let Some((kf, _)) = fr.external_word() && kf & 0xff == super::handles::K_EXPR {
                                let ef = crate::expr::Expr((kf >> 32) as u32);
                                let tn = rt.elab().m.st().names.of("Lean.Grind.PreMatchCond");
                                matches!(rt.elab().m.st_ref().get(ef), crate::expr::E::Const(c, _) if c == tn)
                            } else {
                                matches!(f.view(rt)?, ExprView::Const(c) if is_lean_grind_const(c.decl_name(rt)?, b"PreMatchCond"))
                            };
                            if hit {
                                return Ok(Obj::some(x.to_owned()));
                            }
                        }
                        FindPred::IsSimpMatchDiscrsOnly => {
                            let fr = f.erase();
                            let hit = if !fr.is_external() {
                                if let ExprView::App(b) = f.view(rt)? {
                                    let g = b.fn_(rt)?;
                                    matches!(g.view(rt)?, ExprView::Const(c) if is_lean_grind_const(c.decl_name(rt)?, b"simpMatchDiscrsOnly"))
                                } else { false }
                            } else if let Some((kf, _)) = fr.external_word() && kf & 0xff == super::handles::K_EXPR {
                                let ef = crate::expr::Expr((kf >> 32) as u32);
                                let tn = rt.elab().m.st().names.of("Lean.Grind.simpMatchDiscrsOnly");
                                let st = rt.elab().m.st_ref();
                                matches!(st.get(ef), crate::expr::E::App(g, _) if matches!(st.get(g), crate::expr::E::Const(c, _) if c == tn))
                            } else if let ExprView::App(b) = f.view(rt)? {
                                let g = b.fn_(rt)?;
                                matches!(g.view(rt)?, ExprView::Const(c) if is_lean_grind_const(c.decl_name(rt)?, b"simpMatchDiscrsOnly"))
                            } else { false };
                            if hit {
                                return Ok(Obj::some(x.to_owned()));
                            }
                        }
                        _ => {}
                    }
                    todo.push(a.arg(rt)?);
                    todo.push(f);
                    continue;
                }
                ExprView::Lam(b) => {
                    if rx.is_shared() {
                        if !rt.host.find_neg_cache.is_empty() && rt.host.find_neg_cache.get(&rx.addr()).is_some_and(|(_, m)| m & bit != 0) {
                            continue;
                        }
                        steps += 1;
                        if steps >= 16 && !seen.get_or_insert_with(FxHashSet::default).insert(rx.addr()) {
                            continue;
                        }
                    }
                    if pred == FindPred::IsEtaReducible && is_eta_reducible_lean(rt, x)? {
                        return Ok(Obj::some(x.to_owned()));
                    }
                    todo.push(b.body(rt)?);
                    todo.push(b.binder_type(rt)?);
                    continue;
                }
                ExprView::ForallE(b) => {
                    if rx.is_shared() {
                        if !rt.host.find_neg_cache.is_empty() && rt.host.find_neg_cache.get(&rx.addr()).is_some_and(|(_, m)| m & bit != 0) {
                            continue;
                        }
                        steps += 1;
                        if steps >= 16 && !seen.get_or_insert_with(FxHashSet::default).insert(rx.addr()) {
                            continue;
                        }
                    }
                    todo.push(b.body(rt)?);
                    todo.push(b.binder_type(rt)?);
                    continue;
                }
                ExprView::LetE(l) => {
                    if rx.is_shared() {
                        if !rt.host.find_neg_cache.is_empty() && rt.host.find_neg_cache.get(&rx.addr()).is_some_and(|(_, m)| m & bit != 0) {
                            continue;
                        }
                        steps += 1;
                        if steps >= 16 && !seen.get_or_insert_with(FxHashSet::default).insert(rx.addr()) {
                            continue;
                        }
                    }
                    if pred == FindPred::IsLet || (pred == FindPred::IsDepLet && !l.nondep(rt)?) {
                        return Ok(Obj::some(x.to_owned()));
                    }
                    todo.push(l.body(rt)?);
                    todo.push(l.value(rt)?);
                    todo.push(l.type_(rt)?);
                    continue;
                }
                ExprView::Mdata(m) => {
                    if rx.is_shared() {
                        if !rt.host.find_neg_cache.is_empty() && rt.host.find_neg_cache.get(&rx.addr()).is_some_and(|(_, m)| m & bit != 0) {
                            continue;
                        }
                        steps += 1;
                        if steps >= 16 && !seen.get_or_insert_with(FxHashSet::default).insert(rx.addr()) {
                            continue;
                        }
                    }
                    if pred == FindPred::IsMData {
                        return Ok(Obj::some(x.to_owned()));
                    }
                    todo.push(m.expr(rt)?);
                    continue;
                }
                ExprView::Proj(pr) => {
                    if rx.is_shared() {
                        if !rt.host.find_neg_cache.is_empty() && rt.host.find_neg_cache.get(&rx.addr()).is_some_and(|(_, m)| m & bit != 0) {
                            continue;
                        }
                        steps += 1;
                        if steps >= 16 && !seen.get_or_insert_with(FxHashSet::default).insert(rx.addr()) {
                            continue;
                        }
                    }
                    if pred == FindPred::IsProj {
                        return Ok(Obj::some(x.to_owned()));
                    }
                    todo.push(pr.struct_(rt)?);
                    continue;
                }
            }
        }
        if let Some((k, _)) = rx.external_word() && k & 0xff == super::handles::K_EXPR {
            if rx.is_shared() {
                if !rt.host.find_neg_cache.is_empty() && rt.host.find_neg_cache.get(&rx.addr()).is_some_and(|(_, m)| m & bit != 0) {
                    continue;
                }
                steps += 1;
                if steps >= 16 && !seen.get_or_insert_with(FxHashSet::default).insert(rx.addr()) {
                    continue;
                }
            }
            let ek = crate::expr::Expr((k >> 32) as u32);
            if req_flag != 0 && (rt.elab().m.st_ref().ex.flags(ek) & req_flag) == 0 {
                continue;
            }
            let res = super::boundary::find_fast_kexpr(rt, ek, pred)?;
            if res.borrow().obj_tag() != 0 {
                return Ok(res);
            }
            continue;
        }
        let v = x.view(rt)?;
        if !matches!(v, ExprView::Const(_) | ExprView::Bvar(_) | ExprView::Sort(_)) && x.is_shared() {
            if !rt.host.find_neg_cache.is_empty() && rt.host.find_neg_cache.get(&x.addr()).is_some_and(|(_, m)| m & bit != 0) {
                continue;
            }
            steps += 1;
            if steps >= 16 && !seen.get_or_insert_with(FxHashSet::default).insert(x.addr()) {
                continue;
            }
        }
        let matched = match pred {
            FindPred::IsMData => matches!(v, ExprView::Mdata(_)),
            FindPred::IsProj => matches!(v, ExprView::Proj(_)),
            FindPred::IsLet => matches!(v, ExprView::LetE(_)),
            FindPred::IsDepLet => matches!(v, ExprView::LetE(l) if !l.nondep(rt)?),
            FindPred::IsPreMatchCond => {
                if let ExprView::App(a) = v {
                    let f = a.fn_(rt)?;
                    matches!(f.view(rt)?, ExprView::Const(c) if is_lean_grind_const(c.decl_name(rt)?, b"PreMatchCond"))
                } else { false }
            }
            FindPred::IsSimpMatchDiscrsOnly => {
                if let ExprView::App(a) = v {
                    let f = a.fn_(rt)?;
                    if let ExprView::App(b) = f.view(rt)? {
                        let g = b.fn_(rt)?;
                        matches!(g.view(rt)?, ExprView::Const(c) if is_lean_grind_const(c.decl_name(rt)?, b"simpMatchDiscrsOnly"))
                    } else { false }
                } else { false }
            }
            FindPred::IsBinderNameHint => {
                matches!(v, ExprView::Const(c) if is_binder_name_hint_const(c.decl_name(rt)?))
            }
            FindPred::IsEtaReducible => matches!(v, ExprView::Lam(_)) && is_eta_reducible_lean(rt, x)?,
            FindPred::IsUnnormalizedLevel => match v {
                ExprView::Sort(s) => {
                    let u = s.u(rt)?;
                    !lean_level_already_normalized_cheap(rt, u)?
                }
                ExprView::Const(c) => {
                    let us = c.us(rt)?;
                    lean_levels_has_unnormalized(rt, us)?
                }
                _ => false,
            },
        };
        if matched {
            return Ok(Obj::some(x.to_owned()));
        }
        match v {
            ExprView::App(a) => {
                todo.push(a.arg(rt)?);
                todo.push(a.fn_(rt)?);
            }
            ExprView::Lam(b) => todo.extend([b.body(rt)?, b.binder_type(rt)?]),
            ExprView::ForallE(b) => todo.extend([b.body(rt)?, b.binder_type(rt)?]),
            ExprView::LetE(l) => todo.extend([l.body(rt)?, l.value(rt)?, l.type_(rt)?]),
            ExprView::Proj(p) => todo.push(p.struct_(rt)?),
            ExprView::Mdata(m) => todo.push(m.expr(rt)?),
            _ => {}
        }
    }
    if e.is_shared() && steps > 0 {
        let addr = e.addr();
        if let Some((_, m)) = rt.host.find_neg_cache.get_mut(&addr) {
            *m |= bit;
        } else if rt.host.find_neg_cache.len() < FIND_NEG_CACHE_CAP {
            rt.host.find_neg_cache.insert(addr, (e.to_owned(), bit));
        }
    }
    Ok(Obj::none())
}

/// `Expr.lt` (`hash` false) and `Expr.quickLt` (`hash` true): `is_lt` of Lean's `library/expr_lt.cpp`, a total
/// order on terms by kind, then (with `hash`) hash, then structure; names by `name::cmp`.
pub fn lt<C: Core>(rt: &mut Rt<H<C>>, a: E, b: E, hash: bool) -> R<bool> {
    if a.same(b) {
        return Ok(false);
    }
    let (va, vb) = (a.view(rt)?, b.view(rt)?);
    let (ta, tb) = (expr_kind(va), expr_kind(vb));
    if ta != tb {
        return Ok(ta < tb);
    }
    if hash {
        let (ha, hb) = (expr_data(rt, a)? as u32, expr_data(rt, b)? as u32);
        if ha != hb {
            return Ok(ha < hb);
        }
    }
    if eq(rt, a, b, false)? {
        return Ok(false);
    }
    // The first of the fields on which the terms differ decides.
    macro_rules! first_diff {
        ($(($x:expr, $y:expr)),*) => {{
            $(
                let (x, y) = ($x, $y);
                if !eq(rt, x, y, false)? {
                    return lt(rt, x, y, hash);
                }
            )*
            Ok(false)
        }};
    }
    match (va, vb) {
        (ExprView::Bvar(x), ExprView::Bvar(y)) => Ok(x.de_bruijn_index(rt)?.lt(y.de_bruijn_index(rt)?)),
        (ExprView::Fvar(x), ExprView::Fvar(y)) => Ok(name_cmp(x.fvar_id(rt)?, y.fvar_id(rt)?).is_lt()),
        (ExprView::Mvar(x), ExprView::Mvar(y)) => Ok(name_cmp(x.mvar_id(rt)?, y.mvar_id(rt)?).is_lt()),
        (ExprView::Sort(x), ExprView::Sort(y)) => {
            let (x, y) = (x.u(rt)?, y.u(rt)?);
            level_lt(rt, x, y, hash)
        }
        (ExprView::Const(x), ExprView::Const(y)) => {
            let c = name_cmp(x.decl_name(rt)?, y.decl_name(rt)?);
            if c.is_ne() {
                return Ok(c.is_lt());
            }
            let (x, y) = (x.us(rt)?, y.us(rt)?);
            levels_lt(rt, x, y, hash)
        }
        (ExprView::App(x), ExprView::App(y)) => first_diff!((x.fn_(rt)?, y.fn_(rt)?), (x.arg(rt)?, y.arg(rt)?)),
        (ExprView::Lam(x), ExprView::Lam(y)) => first_diff!((x.binder_type(rt)?, y.binder_type(rt)?), (x.body(rt)?, y.body(rt)?)),
        (ExprView::ForallE(x), ExprView::ForallE(y)) => first_diff!((x.binder_type(rt)?, y.binder_type(rt)?), (x.body(rt)?, y.body(rt)?)),
        (ExprView::LetE(x), ExprView::LetE(y)) => {
            let (p, q) = (x.nondep(rt)?, y.nondep(rt)?);
            if p != q {
                return Ok(p < q);
            }
            first_diff!((x.type_(rt)?, y.type_(rt)?), (x.value(rt)?, y.value(rt)?), (x.body(rt)?, y.body(rt)?))
        }
        (ExprView::Mdata(x), ExprView::Mdata(y)) => {
            let (p, q) = (x.expr(rt)?, y.expr(rt)?);
            if !eq(rt, p, q, false)? {
                return lt(rt, p, q, hash);
            }
            Ok(kvmap_lt(x.data(rt)?, y.data(rt)?))
        }
        (ExprView::Proj(x), ExprView::Proj(y)) => {
            let (p, q) = (x.struct_(rt)?, y.struct_(rt)?);
            if !eq(rt, p, q, false)? {
                return lt(rt, p, q, hash);
            }
            let c = name_cmp(x.type_name(rt)?, y.type_name(rt)?);
            if c.is_ne() {
                return Ok(c.is_lt());
            }
            Ok(x.idx(rt)?.lt(y.idx(rt)?))
        }
        // Literals: `natVal` before `strVal`, then by value.
        (ExprView::Lit(x), ExprView::Lit(y)) => {
            Ok(match (x.field0(rt)?.view(), y.field0(rt)?.view()) {
                (LiteralView::NatVal(m), LiteralView::NatVal(n)) => m.val().lt(n.val()),
                (LiteralView::StrVal(s), LiteralView::StrVal(t)) => s.val().bytes() < t.val().bytes(),
                (LiteralView::NatVal(_), LiteralView::StrVal(_)) => true,
                (LiteralView::StrVal(_), LiteralView::NatVal(_)) => false,
            })
        }
        _ => unreachable!("terms of one constructor"),
    }
}
/// A term's constructor index.
fn expr_kind(v: ExprView) -> usize {
    match v {
        ExprView::Bvar(_) => BVAR,
        ExprView::Fvar(_) => FVAR,
        ExprView::Mvar(_) => MVAR,
        ExprView::Sort(_) => SORT,
        ExprView::Const(_) => CONST,
        ExprView::App(_) => APP,
        ExprView::Lam(_) => LAM,
        ExprView::ForallE(_) => FORALL,
        ExprView::LetE(_) => LET,
        ExprView::Lit(_) => 9,
        ExprView::Mdata(_) => MDATA,
        ExprView::Proj(_) => PROJ,
    }
}
/// `name::cmp`: component-wise from the root, a numeral before a string, a prefix first.
fn name_cmp(a: Ref<lean::Name>, b: Ref<lean::Name>) -> std::cmp::Ordering {
    use lean_rt::views::NameView;
    use std::cmp::Ordering;

    fn components(mut name: Ref<lean::Name>) -> smallvec::SmallVec<[NameView<'_>; 8]> {
        let mut components = smallvec::SmallVec::new();
        loop {
            let view = name.view();
            name = match view {
                NameView::Anonymous => return components,
                NameView::Str(s) => s.pre(),
                NameView::Num(n) => n.pre(),
            };
            components.push(view);
        }
    }

    let (x, y) = (components(a), components(b));
    for (p, q) in x.iter().rev().zip(y.iter().rev()) {
        let order = match (*p, *q) {
            (NameView::Num(m), NameView::Num(n)) => {
                let (m, n) = (m.i(), n.i());
                match (m.small(), n.small()) {
                    (Some(m), Some(n)) => m.cmp(&n),
                    _ => m.big().cmp(&n.big()),
                }
            }
            (NameView::Str(s), NameView::Str(t)) => s.str().bytes().cmp(t.str().bytes()),
            (NameView::Num(_), NameView::Str(_)) => Ordering::Less,
            (NameView::Str(_), NameView::Num(_)) => Ordering::Greater,
            _ => unreachable!("components of a non-anonymous name"),
        };
        if order.is_ne() { return order; }
    }
    x.len().cmp(&y.len())
}
/// A level's data word (`Level.data`): hash in the low 32 bits, depth from bit 40.
fn level_data_of<C: Core>(rt: &mut Rt<H<C>>, l: Ref<lean::Level>) -> R<u64> {
    Ok(match l.view(rt)? {
        LevelView::Zero => {
            calls::level_data(rt, l)?
        }
        LevelView::Succ(v) => v.data(rt)?,
        LevelView::Max(v) => v.data(rt)?,
        LevelView::Imax(v) => v.data(rt)?,
        LevelView::Param(v) => v.data(rt)?,
        LevelView::Mvar(v) => v.data(rt)?,
    })
}
/// `is_lt` on levels (`kernel/level.cpp`): by depth, kind, (with `hash`) hash, then structure.
fn level_lt<C: Core>(rt: &mut Rt<H<C>>, a: Ref<lean::Level>, b: Ref<lean::Level>, hash: bool) -> R<bool> {
    if a.same(b) {
        return Ok(false);
    }
    let (da, db) = (level_data_of(rt, a)?, level_data_of(rt, b)?);
    if da >> 40 != db >> 40 {
        return Ok(da >> 40 < db >> 40);
    }
    let (va, vb) = (a.view(rt)?, b.view(rt)?);
    let (ta, tb) = (level_kind(va), level_kind(vb));
    if ta != tb {
        return Ok(ta < tb);
    }
    if hash && da as u32 != db as u32 {
        return Ok((da as u32) < db as u32);
    }
    if level_eq(rt, a, b)? {
        return Ok(false);
    }
    match (level_fields(rt, va)?, level_fields(rt, vb)?) {
        (LevelFields::Name(x), LevelFields::Name(y)) => Ok(name_cmp(x, y).is_lt()),
        (LevelFields::Levels(xs), LevelFields::Levels(ys)) => {
            for (x, y) in xs.into_iter().zip(ys) {
                if !level_eq(rt, x, y)? {
                    return level_lt(rt, x, y, hash);
                }
            }
            Ok(false)
        }
        _ => unreachable!("levels of one constructor"),
    }
}
fn levels_lt<C: Core>(rt: &mut Rt<H<C>>, mut a: Ref<List<lean::Level>>, mut b: Ref<List<lean::Level>>, hash: bool) -> R<bool> {
    loop {
        let Some((x, xs)) = a.uncons() else { return Ok(b.uncons().is_some()) };
        let Some((y, ys)) = b.uncons() else { return Ok(false) };
        if !level_eq(rt, x, y)? {
            return level_lt(rt, x, y, hash);
        }
        (a, b) = (xs, ys);
    }
}
/// `kvmap`'s `<`: entries in order, each by key, then value (`data_value`'s `<`: by kind, then string, `Bool`,
/// name or `Nat` value; `Int` and `Syntax` values compare equal).
fn kvmap_lt(mut a: Ref<lean::KVMap>, mut b: Ref<lean::KVMap>) -> bool {
    loop {
        let (Some((p, ps)), Some((q, qs))) = (a.uncons(), b.uncons()) else { break };
        if a.same(b) {
            return false;
        }
        let c = name_cmp(p.fst(), q.fst());
        if c.is_ne() {
            return c.is_lt();
        }
        let (v, w) = (p.snd(), q.snd());
        let (lt, gt) = match (v.view(), w.view()) {
            (DataValueView::OfString(x), DataValueView::OfString(y)) => (x.v().bytes() < y.v().bytes(), x.v().bytes() > y.v().bytes()),
            (DataValueView::OfBool(x), DataValueView::OfBool(y)) => (x.v() < y.v(), x.v() > y.v()),
            (DataValueView::OfName(x), DataValueView::OfName(y)) => {
                let c = name_cmp(x.v(), y.v());
                (c.is_lt(), c.is_gt())
            }
            (DataValueView::OfNat(x), DataValueView::OfNat(y)) => (x.v().lt(y.v()), y.v().lt(x.v())),
            _ if v.obj_tag() != w.obj_tag() => (v.obj_tag() < w.obj_tag(), v.obj_tag() > w.obj_tag()),
            _ => (false, false),
        };
        if lt || gt {
            return lt;
        }
        (a, b) = (ps, qs);
    }
    a.uncons().is_none() && b.uncons().is_some()
}


fn range<C: Core>(rt: &mut Rt<H<C>>, o: E) -> R<u32> {
    super::handles::expr_range(rt, o.erase())
}

/// The application spine of `e`: its head and arguments, in order.
fn spine<'a, C: Core>(rt: &mut Rt<H<C>>, e: E<'a>) -> R<(E<'a>, smallvec::SmallVec<[E<'a>; 8]>)> {
    let mut args = smallvec::SmallVec::new();
    let mut h = e;
    while let ExprView::App(a) = h.view(rt)? {
        args.push(a.arg(rt)?);
        h = a.fn_(rt)?;
    }
    args.reverse();
    Ok((h, args))
}

/// The head metavariable of `e` if `e` is `mvar` or an application spine headed by an `mvar`, without allocating.
fn head_mvar<'a, C: Core>(rt: &mut Rt<H<C>>, mut h: E<'a>) -> R<Option<E<'a>>> {
    loop {
        if !h.is_external() {
            let raw = h.erase();
            let tag = raw.obj_tag();
            if tag == MVAR {
                return Ok(Some(h));
            }
            if tag != APP {
                return Ok(None);
            }
            let fn_raw = raw.field(0);
            if !fn_raw.is_external() && ((fn_raw.scalar_field::<u64>(fn_raw.num_objs(), 0) >> 41) & 1) == 0 {
                return Ok(None);
            }
            h = match h.view(rt)? {
                ExprView::App(a) => a.fn_(rt)?,
                _ => unreachable!("checked APP tag"),
            };
        } else {
            match h.view(rt)? {
                ExprView::Mvar(_) => return Ok(Some(h)),
                ExprView::App(a) => {
                    let f = a.fn_(rt)?;
                    if (expr_flags(rt, f)? >> 41) & 1 == 0 {
                        return Ok(None);
                    }
                    h = f;
                }
                _ => return Ok(None),
            }
        }
    }
}

/// The application spine arguments of `e`, in order (called only when the head is a known/assigned mvar).
fn spine_args<'a, C: Core>(rt: &mut Rt<H<C>>, mut h: E<'a>) -> R<smallvec::SmallVec<[E<'a>; 8]>> {
    let mut args = smallvec::SmallVec::new();
    while let ExprView::App(a) = h.view(rt)? {
        args.push(a.arg(rt)?);
        h = a.fn_(rt)?;
    }
    args.reverse();
    Ok(args)
}

/// The Lean term of the engine's term `e`: each largest subterm the engine has a Lean object converted to is that
/// object, as Lean's own operations return the very objects they were given (an assignment's value, a subterm of the
/// body `mkLambdaFVars` closes); the nodes above them are Lean's, and every other subterm is a handle.
pub(super) fn lean_term<C: Core>(rt: &mut Rt<H<C>>, e: crate::expr::Expr) -> R<Obj<lean::Expr>> {
    let mut memo = FxHashMap::default();
    Ok(match lean_term_go(rt, e, &mut memo)? {
        Some(o) => o,
        None => expr(&mut rt.host, e),
    })
}

/// `lean_term` of `e` when it differs from `e`'s handle.
fn lean_term_go<C: Core>(
    rt: &mut Rt<H<C>>, e: crate::expr::Expr, memo: &mut FxHashMap<crate::expr::Expr, Option<Obj<lean::Expr>>>,
) -> R<Option<Obj<lean::Expr>>> {
    use crate::expr::E;
    if let Some(r) = memo.get(&e) {
        return Ok(r.clone());
    }
    if let Some(o) = rt.host.hs.conv_rev_expr(e) {
        memo.insert(e, Some(o.clone()));
        return Ok(Some(o));
    }
    let node = rt.elab().m.st_ref().get(e);
    macro_rules! sub {
        ($x:expr, $r:expr) => {
            match $r { Some(o) => o, None => expr(&mut rt.host, $x) }
        };
    }
    let r = match node {
        E::App(f, a) => {
            let (rf, ra) = (lean_term_go(rt, f, memo)?, lean_term_go(rt, a, memo)?);
            if rf.is_none() && ra.is_none() { None } else { { let (f, a) = (sub!(f, rf), sub!(a, ra)); Some(mk_app(rt, f, a)?) } }
        }
        E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
            let (rt_, rb) = (lean_term_go(rt, t, memo)?, lean_term_go(rt, b, memo)?);
            if rt_.is_none() && rb.is_none() {
                None
            } else {
                let h = expr(&mut rt.host, e);
                let (kind, name, bi) = match h.borrow().view(rt)? {
                    ExprView::Lam(v) => (LAM, v.binder_name(rt)?.to_owned(), v.binder_info(rt)?),
                    ExprView::ForallE(v) => (FORALL, v.binder_name(rt)?.to_owned(), v.binder_info(rt)?),
                    _ => unreachable!("the handle of a binder"),
                };
                let (t, b) = (sub!(t, rt_), sub!(b, rb));
                Some(mk_binding(rt, kind, name, t, b, bi)?)
            }
        }
        E::Let(_, t, v, b, _) => {
            let (rt_, rv, rb) = (lean_term_go(rt, t, memo)?, lean_term_go(rt, v, memo)?, lean_term_go(rt, b, memo)?);
            if rt_.is_none() && rv.is_none() && rb.is_none() {
                None
            } else {
                let h = expr(&mut rt.host, e);
                let ExprView::LetE(view) = h.borrow().view(rt)? else { unreachable!("the handle of a let") };
                let (name, nondep) = (view.decl_name(rt)?.to_owned(), view.nondep(rt)?);
                let (t, v, b) = (sub!(t, rt_), sub!(v, rv), sub!(b, rb));
                Some(mk_let(rt, name, t, v, b, nondep)?)
            }
        }
        E::MData(_, y) => match lean_term_go(rt, y, memo)? {
            None => None,
            Some(ry) => {
                let h = expr(&mut rt.host, e);
                let ExprView::Mdata(view) = h.borrow().view(rt)? else { unreachable!("the handle of an mdata") };
                let data = view.data(rt)?.to_owned();
                Some(mk_mdata(rt, data, ry)?)
            }
        },
        E::Proj(_, _, y) => match lean_term_go(rt, y, memo)? {
            None => None,
            Some(ry) => {
                let h = expr(&mut rt.host, e);
                let ExprView::Proj(view) = h.borrow().view(rt)? else { unreachable!("the handle of a projection") };
                let (type_name, idx) = (view.type_name(rt)?.to_owned(), view.idx(rt)?.to_owned());
                Some(mk_proj(rt, type_name, idx, ry)?)
            }
        },
        _ => None,
    };
    memo.insert(e, r.clone());
    Ok(r)
}

#[derive(Default)]
struct CoverageMemo {
    /// Store expressions whose entire reachable subgraph is verified covered by native `m`.
    covered_exprs: rustc_hash::FxHashSet<crate::expr::Expr>,
    /// Smallest `assign_epoch` upper bound for which `e`'s reachable subgraph was verified covered
    /// with all reachable assignments having `assigned_at <= bound`.
    covered_bound: FxHashMap<crate::expr::Expr, u64>,
    /// Root expressions already known not to be covered by native `m`.
    uncovered_exprs: rustc_hash::FxHashSet<crate::expr::Expr>,
    /// Per-mvar agreement check keyed by `mid` and validated against the current native `v`:
    /// `None` = mismatch, `Some(None)` = exact match,
    /// `Some(Some((e_lean, ep_as)))` = path-compressed from `e_lean` at `assign_epoch == ep_as`.
    mvar_same: FxHashMap<u32, (crate::expr::Expr, Option<Option<(crate::expr::Expr, u64)>>)>,
}

impl CoverageMemo {
    fn clear(&mut self) {
        self.covered_exprs.clear();
        self.covered_bound.clear();
        self.uncovered_exprs.clear();
        self.mvar_same.clear();
    }
}

/// Per-call Pass-1 state: direct and universe-level instantiation only (delayed metavariables
/// are left unexpanded and flagged via `has_del`, while their pending goals are pre-normalized).
struct Pass1Ctx<'a> {
    mctx: Option<Ref<'a, lean::MetavarContext>>,
    e_assign_empty: bool,
    d_assign_empty: bool,
    l_assign_empty: bool,
    lean_only: bool,
    needs_sync: bool,
    lean_first: bool,
    require_pointer_identity: bool,
    cache: &'a mut FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>, bool)>,
    coverage: Option<&'a mut CoverageMemo>,
    has_unbound_lean_mvar: Option<&'a mut bool>,
    visiting_lean: rustc_hash::FxHashSet<crate::name::Name>,
    compressed: Option<&'a mut Compressed>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum FVarKey {
    Native(u32),
    Name(crate::name::Name),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum MVarKey {
    Native(u32),
    Name(crate::name::Name),
}

struct DelayedEntry {
    fvars: smallvec::SmallVec<[FVarKey; 8]>,
    pending_key: MVarKey,
    pending_lean_name: Option<Obj<lean::Name>>,
}

/// `instantiateMVars e` using engine assignments alone (two-pass: direct/level then delayed).
pub fn instantiate_mvars<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<Obj<lean::Expr>> {
    if (expr_flags(rt, e)? >> 41) & 3 == 0 {
        return Ok(e.to_owned());
    }
    let mut cache = FxHashMap::default();
    let mut p1 = Pass1Ctx {
        mctx: None,
        e_assign_empty: true,
        d_assign_empty: true,
        l_assign_empty: true,
        lean_only: false,
        needs_sync: false,
        lean_first: false,
        require_pointer_identity: false,
        cache: &mut cache,
        coverage: None,
        has_unbound_lean_mvar: None,
        visiting_lean: Default::default(),
        compressed: None,
    };
    let (e1, has_del) = pass1_direct(rt, e, &mut p1, false, true)?;
    if !has_del {
        return Ok(e1);
    }
    let mut p2 = LeanDelayedPass2::new(&mut p1);
    p2.visit(rt, e1.borrow(), false)
}

/// `f args` with leading lambdas (and intervening metadata / zeta-reduced lets) applied (`Expr.betaRev (useZeta := true)`).
fn beta_zeta_lean<C: Core>(rt: &mut Rt<H<C>>, f: E, args: &[E]) -> R<Obj<lean::Expr>> {
    let mut body = f.to_owned();
    let mut k = 0;
    while k < args.len() {
        let next = match body.borrow().view(rt)? {
            ExprView::Lam(v) => {
                k += 1;
                v.body(rt)?.to_owned()
            }
            ExprView::Mdata(v) => v.expr(rt)?.to_owned(),
            ExprView::LetE(v) => {
                let (val, b) = (v.value(rt)?, v.body(rt)?);
                instantiate(rt, b, 0, &[val], false)?
            }
            _ => break,
        };
        body = next;
    }
    let r = if k == 0 { body } else { instantiate(rt, body.borrow(), 0, &args[..k], true)? };
    apply(rt, r, &args[k..])
}

fn leap_mvar_prefix_hash() -> u64 {
    static H: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *H.get_or_init(|| super::phm::generated_prefix_hash("_leap_mvar"))
}

fn leap_lmvar_prefix_hash() -> u64 {
    static H: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *H.get_or_init(|| super::phm::generated_prefix_hash("_leap_lmvar"))
}

/// Look up engine metavariable `mid` in a Lean `PersistentHashMap` keyed by `MVarId`,
/// falling back to zero-allocation lookup of its generated `_leap_mvar.<mid>` name when
/// `hs.mvar_name` has no entry for `mid` (a live or saved `MetavarContext` can carry
/// `_leap_mvar.<mid>` even when the current handle table lacks `mid`).
#[inline]
fn phm_mvar_value<'a, V>(
    hs: &super::handles::Handles,
    map: Ref<'a, lean_rt::views::PhmNode<lean::Name, V>>,
    mid: u32,
) -> Option<Ref<'a, V>> {
    if let Some(key) = hs.mvar_name.get(&mid) {
        super::phm::id_value(map, key.name())
    } else {
        super::phm::id_value_generated(map, "_leap_mvar", leap_mvar_prefix_hash(), mid)
    }
}

/// Look up engine universe metavariable `u` in a Lean `PersistentHashMap` keyed by `LMVarId`,
/// falling back to zero-allocation lookup of `_leap_lmvar.<u>` when `hs.lmvar_name` lacks `u`.
#[inline]
fn phm_lmvar_value<'a, V>(
    hs: &super::handles::Handles,
    map: Ref<'a, lean_rt::views::PhmNode<lean::Name, V>>,
    u: u32,
) -> Option<Ref<'a, V>> {
    if let Some(key) = hs.lmvar_name.get(&u) {
        super::phm::id_value(map, key.name())
    } else {
        super::phm::id_value_generated(map, "_leap_lmvar", leap_lmvar_prefix_hash(), u)
    }
}

/// Returns true iff `mid` has a Pass-2 delayed write-back in `rt.elab().m`, `v_lean` is one of
/// the pre-write-back expressions replaced for `mid`, and `mctx` agrees with the engine on every
/// metavariable reachable from that pre-write-back expression (so `v_lean` is stale solely from
/// this branch's in-place write-back, not a diverging saved context from another branch).
fn is_stale_delayed_wb_lean_val<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: &mut Pass1Ctx<'_>,
    mid: u32,
    v_lean: E,
) -> R<bool> {
    if !rt.elab().m.is_delayed_written_back(mid) || rt.elab().m.assignment(mid).is_none() {
        return Ok(false);
    }
    let Some(mctx) = ctx.mctx else { return Ok(false) };
    if !v_lean.is_external() && !rt.host.hs.fvar_alts().is_empty() {
        return Ok(false);
    }
    let Some(old_nat) = known_expr(&mut rt.host, v_lean)? else {
        return Ok(false);
    };
    let Some(bound) = rt.elab().m.delayed_wb_ancestor(mid, old_nat) else {
        return Ok(false);
    };
    // Only share `ctx.coverage` when it was built for `require_pointer_identity = false`.
    let cov = if ctx.require_pointer_identity { None } else { ctx.coverage.as_deref_mut() };
    Ok(native_covers_mctx_bounded(
        rt,
        mctx,
        old_nat,
        bound,
        ctx.e_assign_empty,
        ctx.d_assign_empty,
        ctx.l_assign_empty,
        true,
        false,
        cov,
    ))
}

/// Expand a directly-assigned metavariable in Pass 1 (respecting `lean_first` for Lean-assigned object identity),
/// without expanding any delayed-assigned metavariables.
fn direct_mvar_val<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: &mut Pass1Ctx<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<(Obj<lean::Expr>, bool)>> {
    if ctx.lean_only {
        if let Some(mctx) = ctx.mctx {
            if !ctx.e_assign_empty
                && let Some(val) = super::phm::id_value(mctx.e_assignment(), name)
            {
                let key = super::syntax::native_name_ref(&mut rt.host, name);
                if ctx.visiting_lean.insert(key) {
                    let res = pass1_direct(rt, val, ctx, false, false);
                    ctx.visiting_lean.remove(&key);
                    let (out, has_del) = res?;
                    if !out.borrow().same(val)
                        && let Some(comp) = ctx.compressed.as_deref_mut()
                    {
                        comp.exprs.push((name.to_owned(), out.clone()));
                    }
                    return Ok(Some((out, has_del)));
                }
            } else if (ctx.d_assign_empty || super::phm::id_value(mctx.d_assignment(), name).is_none())
                && super::phm::id_value(mctx.decls(), name).is_none()
            {
                // An mvar not declared in `mctx.decls` may be an unexported outer native mvar
                // whose assignment lives only in `rt.elab().m`; fall back to `state::sync`.
                ctx.needs_sync = true;
            }
        }
        return Ok(None);
    }
    let mid_opt = rt.host.hs.mvar_bindings().get(&lean_rt::name::NameRef(name)).copied();
    if mid_opt.is_none()
        && let Some(flag) = ctx.has_unbound_lean_mvar.as_deref_mut()
    {
        *flag = true;
    }
    if ctx.lean_first
        && !ctx.e_assign_empty
        && let Some(mctx) = ctx.mctx
        && let Some(val) = super::phm::id_value(mctx.e_assignment(), name)
    {
        let skip_stale_wb = rt.elab().m.has_delayed_writebacks()
            && match mid_opt {
                Some(mid) => is_stale_delayed_wb_lean_val(rt, ctx, mid, val)?,
                None => false,
            };
        if !skip_stale_wb {
            let key = super::syntax::native_name_ref(&mut rt.host, name);
            if ctx.visiting_lean.insert(key) {
                let res = pass1_direct(rt, val, ctx, false, false);
                ctx.visiting_lean.remove(&key);
                let (out, has_del) = res?;
                if !out.borrow().same(val)
                    && let Some(comp) = ctx.compressed.as_deref_mut()
                {
                    comp.exprs.push((name.to_owned(), out.clone()));
                }
                return Ok(Some((out, has_del)));
            }
        }
    }
    if let Some(mid) = mid_opt
        && let Some(raw_val) = rt.elab().m.assignment(mid)
    {
        let use_native = !(ctx.lean_first
            && !ctx.e_assign_empty
            && ctx.mctx.is_some_and(|mctx| {
                !native_covers_mctx(
                    rt, mctx, raw_val,
                    ctx.e_assign_empty, ctx.d_assign_empty, ctx.l_assign_empty,
                    true, ctx.require_pointer_identity,
                    ctx.coverage.as_deref_mut(),
                )
            }));
        if use_native {
            let mvar_expr = rt.elab().m.st().mvar(mid);
            let (val_native, mut has_del) = rt.elab().m.instantiate_direct_pass1(mvar_expr);
            let mut head = lean_term(rt, val_native)?;
            let mut changed = val_native != raw_val;
            if (!ctx.e_assign_empty || !ctx.l_assign_empty || !ctx.d_assign_empty)
                && (expr_flags(rt, head.borrow())? >> 41) & 3 != 0
            {
                let (h2, d2) = pass1_direct(rt, head.borrow(), ctx, false, false)?;
                if !h2.borrow().same(head.borrow()) {
                    changed = true;
                }
                head = h2;
                has_del |= d2;
            }
            if changed && let Some(comp) = ctx.compressed.as_deref_mut() {
                comp.exprs.push((name.to_owned(), head.clone()));
            }
            return Ok(Some((head, has_del)));
        }
        let key = super::syntax::native_name_ref(&mut rt.host, name);
        if ctx.visiting_lean.insert(key) {
            let raw_obj = lean_term(rt, raw_val)?;
            let res = pass1_direct(rt, raw_obj.borrow(), ctx, false, false);
            ctx.visiting_lean.remove(&key);
            let (out, has_del) = res?;
            if !out.borrow().same(raw_obj.borrow())
                && let Some(comp) = ctx.compressed.as_deref_mut()
            {
                comp.exprs.push((name.to_owned(), out.clone()));
            }
            return Ok(Some((out, has_del)));
        }
    }
    if !ctx.lean_first
        && !ctx.e_assign_empty
        && let Some(mctx) = ctx.mctx
        && let Some(val) = super::phm::id_value(mctx.e_assignment(), name)
    {
        let key = super::syntax::native_name_ref(&mut rt.host, name);
        if ctx.visiting_lean.insert(key) {
            let res = pass1_direct(rt, val, ctx, false, false);
            ctx.visiting_lean.remove(&key);
            let (out, has_del) = res?;
            if !out.borrow().same(val)
                && let Some(comp) = ctx.compressed.as_deref_mut()
            {
                comp.exprs.push((name.to_owned(), out.clone()));
            }
            return Ok(Some((out, has_del)));
        }
    }
    Ok(None)
}

/// Check whether `name` is delayed-assigned (in the engine or in `mctx.d_assignment`) with an assigned
/// pending goal, pre-normalizing its pending goal via Pass 1 (matching stock's `instantiate_direct_fn`
/// `get_assignment(mid_pending)`). Using `direct_mvar_val(..).is_some()` intentionally treats a
/// `visiting_lean` cycle on the pending goal as non-resolvable.
fn check_delayed_mvar_pass1<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: &mut Pass1Ctx<'_>,
    name: Ref<'_, lean::Name>,
) -> R<bool> {
    if ctx.lean_only {
        let Some(mctx) = ctx.mctx else { return Ok(false) };
        if !ctx.d_assign_empty
            && let Some(a) = super::phm::id_value(mctx.d_assignment(), name)
        {
            let pname = a.mvar_id_pending();
            if direct_mvar_val(rt, ctx, pname)?.is_some() {
                return Ok(true);
            }
            if super::phm::id_value(mctx.decls(), pname).is_none() {
                ctx.needs_sync = true;
            }
            return Ok(false);
        }
        if (ctx.e_assign_empty || super::phm::id_value(mctx.e_assignment(), name).is_none())
            && super::phm::id_value(mctx.decls(), name).is_none()
        {
            ctx.needs_sync = true;
        }
        return Ok(false);
    }
    let mut has_del = false;
    let mid_opt = rt.host.hs.mvar_bindings().get(&lean_rt::name::NameRef(name)).copied();
    if mid_opt.is_none()
        && let Some(flag) = ctx.has_unbound_lean_mvar.as_deref_mut()
    {
        *flag = true;
    }
    if let Some(mid) = mid_opt
        && let Some(pending) = rt.elab().m.delayed(mid).map(|d| d.pending)
    {
        if let Some(_pv) = rt.elab().m.assignment(pending) {
            // Avoid mutating native `pending` with Pass-1 write-back when `mctx` overrides
            // `pending` itself or any assignment reachable from it under `lean_first`.
            let pending_expr = rt.elab().m.st().mvar(pending);
            let skip_prenorm = ctx.lean_first
                && !ctx.e_assign_empty
                && ctx.mctx.is_some_and(|mctx| {
                    !native_covers_mctx(
                        rt, mctx, pending_expr,
                        ctx.e_assign_empty, ctx.d_assign_empty, ctx.l_assign_empty,
                        true, ctx.require_pointer_identity,
                        ctx.coverage.as_deref_mut(),
                    )
                });
            if !skip_prenorm {
                let _ = rt.elab().m.prenorm_delayed_pending(mid);
            } else {
                let pname = super::handles::mvar_name(&mut rt.host, pending);
                let _ = direct_mvar_val(rt, ctx, pname.borrow())?;
            }
            has_del = true;
        } else if !ctx.e_assign_empty && ctx.mctx.is_some() {
            let pname = super::handles::mvar_name(&mut rt.host, pending);
            if direct_mvar_val(rt, ctx, pname.borrow())?.is_some() {
                has_del = true;
            }
        }
    }
    if !has_del
        && !ctx.d_assign_empty
        && let Some(mctx) = ctx.mctx
        && let Some(a) = super::phm::id_value(mctx.d_assignment(), name)
    {
        let pname = a.mvar_id_pending();
        if direct_mvar_val(rt, ctx, pname)?.is_some() {
            has_del = true;
        }
    }
    Ok(has_del)
}

/// Instantiate a universe level in Pass 1 (native `instantiate_level`, then `mctx.l_assignment` if non-empty).
fn pass1_level<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: &mut Pass1Ctx<'_>,
    old: Ref<'_, lean::Level>,
) -> R<Obj<lean::Level>> {
    if ctx.lean_only {
        if let Some(mctx) = ctx.mctx
            && constructors::level_bits(rt, old)? & (1 << 32) != 0
        {
            let comp = ctx.compressed.as_deref_mut().map(|c| &mut c.levels);
            return levels::instantiate_unsynced_level_compress(rt, mctx, old, comp, &mut ctx.needs_sync);
        }
        return Ok(old.to_owned());
    }
    let mut cur = if constructors::level_bits(rt, old)? & (1 << 32) != 0 {
        if let Some(lu) = super::handles::known_level(&mut rt.host, old.erase())? {
            let l2 = rt.elab().m.instantiate_level(lu);
            if l2 == lu { old.to_owned() } else { super::handles::level(&mut rt.host, l2) }
        } else {
            if let Some(flag) = ctx.has_unbound_lean_mvar.as_deref_mut() {
                *flag = true;
            }
            old.to_owned()
        }
    } else {
        old.to_owned()
    };
    if !ctx.l_assign_empty
        && let Some(mctx) = ctx.mctx
        && constructors::level_bits(rt, cur.borrow())? & (1 << 32) != 0
    {
        let comp = ctx.compressed.as_deref_mut().map(|c| &mut c.levels);
        let next = instantiate_frozen_level_compress(rt, mctx, cur.borrow(), comp)?;
        if !next.borrow().same(cur.borrow()) {
            cur = next;
        }
    }
    Ok(cur)
}

/// Check whether Lean's `mctx` adds or overrides any expression or universe metavariable
/// reachable from `root` (including transitively through native direct and delayed assignments).
/// When this returns `true`, native `rt.elab().m.instantiate_direct_pass1` / `instantiate_mvars`
/// produces the exact same result, pointer identity, and write-backs as the Lean-object walk
/// without projecting handles or exploding delayed DAGs.
fn native_covers_mctx<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<'_, lean::MetavarContext>,
    root: crate::expr::Expr,
    e_assign_empty: bool,
    d_assign_empty: bool,
    l_assign_empty: bool,
    lean_first: bool,
    require_pointer_identity: bool,
    memo: Option<&mut CoverageMemo>,
) -> bool {
    native_covers_mctx_bounded(
        rt,
        mctx,
        root,
        u64::MAX,
        e_assign_empty,
        d_assign_empty,
        l_assign_empty,
        lean_first,
        require_pointer_identity,
        memo,
    )
}

fn native_covers_mctx_bounded<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<'_, lean::MetavarContext>,
    root: crate::expr::Expr,
    root_bound: u64,
    e_assign_empty: bool,
    d_assign_empty: bool,
    l_assign_empty: bool,
    lean_first: bool,
    require_pointer_identity: bool,
    mut memo: Option<&mut CoverageMemo>,
) -> bool {
    use crate::expr::E as EN;
    if root_bound == u64::MAX && e_assign_empty && d_assign_empty && l_assign_empty {
        return true;
    }
    if rt.host.hs.has_rebound_names() {
        return false;
    }
    if let Some(mc) = memo.as_deref() {
        let covered = if root_bound == u64::MAX {
            mc.covered_exprs.contains(&root)
        } else {
            mc.covered_bound.get(&root).is_some_and(|&b| b <= root_bound)
        };
        if covered {
            return true;
        }
        if mc.uncovered_exprs.contains(&root) {
            return false;
        }
    }
    let mut check_same: smallvec::SmallVec<[(u32, crate::expr::Expr, u64); 8]> = smallvec::SmallVec::new();
    let mut check_e_only: smallvec::SmallVec<[u32; 8]> = smallvec::SmallVec::new();
    let mut check_both: smallvec::SmallVec<[u32; 8]> = smallvec::SmallVec::new();
    let mut check_l: smallvec::SmallVec<[u32; 8]> = smallvec::SmallVec::new();
    let mut seen_e: FxHashMap<crate::expr::Expr, u64> = FxHashMap::default();
    let mut seen_m: FxHashMap<u32, u64> = FxHashMap::default();
    let mut seen_l: FxHashMap<crate::level::Level, u64> = FxHashMap::default();
    let mut seen_lm: FxHashMap<u32, u64> = FxHashMap::default();
    let mut todo_e: smallvec::SmallVec<[(crate::expr::Expr, u64); 32]> = smallvec::smallvec![(root, root_bound)];
    let mut todo_m: smallvec::SmallVec<[(u32, u64); 16]> = smallvec::SmallVec::new();
    let mut todo_l: smallvec::SmallVec<[(crate::level::Level, u64); 16]> = smallvec::SmallVec::new();
    if !rt.elab().m.st_ref().ex.has_any_mvar(root) {
        return true;
    }
    seen_e.insert(root, root_bound);
    let mark_uncovered = |memo: &mut Option<&mut CoverageMemo>| {
        if root_bound == u64::MAX
            && let Some(mc) = memo.as_deref_mut()
        {
            if mc.uncovered_exprs.len() >= LIVE_INST_CACHE_CAP {
                mc.uncovered_exprs.clear();
            }
            mc.uncovered_exprs.insert(root);
        }
    };
    loop {
        let mut rejected_epoch = false;
        {
            let m = &rt.elab().m;
            let st = m.st_ref();
            let already_covered = |mc: &Option<&mut CoverageMemo>, e: crate::expr::Expr, bound: u64| -> bool {
                mc.as_deref().is_some_and(|c| {
                    if bound == u64::MAX {
                        c.covered_exprs.contains(&e)
                    } else {
                        c.covered_bound.get(&e).is_some_and(|&b| b <= bound)
                    }
                })
            };
            let push_e = |e: crate::expr::Expr,
                          bound: u64,
                          memo: &Option<&mut CoverageMemo>,
                          seen_e: &mut FxHashMap<crate::expr::Expr, u64>,
                          todo_e: &mut smallvec::SmallVec<[(crate::expr::Expr, u64); 32]>| {
                if !st.ex.has_any_mvar(e) || already_covered(memo, e, bound) {
                    return;
                }
                if seen_e.get(&e).is_some_and(|&prev| prev <= bound) {
                    return;
                }
                seen_e.insert(e, bound);
                todo_e.push((e, bound));
            };
            let push_m = |mid: u32,
                          bound: u64,
                          seen_m: &mut FxHashMap<u32, u64>,
                          todo_m: &mut smallvec::SmallVec<[(u32, u64); 16]>| {
                if seen_m.get(&mid).is_some_and(|&prev| prev <= bound) {
                    return;
                }
                seen_m.insert(mid, bound);
                todo_m.push((mid, bound));
            };
            let push_l = |l: crate::level::Level,
                          bound: u64,
                          seen_l: &mut FxHashMap<crate::level::Level, u64>,
                          todo_l: &mut smallvec::SmallVec<[(crate::level::Level, u64); 16]>| {
                if !st.lv.has_mvar(l) || seen_l.get(&l).is_some_and(|&prev| prev <= bound) {
                    return;
                }
                seen_l.insert(l, bound);
                todo_l.push((l, bound));
            };
            while !todo_e.is_empty() || !todo_m.is_empty() {
                while let Some((e, bound)) = todo_e.pop() {
                    match st.get(e) {
                        EN::MVar(mid) => {
                            push_m(mid, bound, &mut seen_m, &mut todo_m);
                        }
                        EN::Sort(l) => {
                            if !l_assign_empty || bound < u64::MAX {
                                push_l(l, bound, &mut seen_l, &mut todo_l);
                            }
                        }
                        EN::Const(_, us) => {
                            if !l_assign_empty || bound < u64::MAX {
                                for &l in st.lv.list_get(us) {
                                    push_l(l, bound, &mut seen_l, &mut todo_l);
                                }
                            }
                        }
                        EN::App(f, a) => {
                            push_e(f, bound, &memo, &mut seen_e, &mut todo_e);
                            push_e(a, bound, &memo, &mut seen_e, &mut todo_e);
                        }
                        EN::Lam(_, _, t, b) | EN::Pi(_, _, t, b) => {
                            push_e(t, bound, &memo, &mut seen_e, &mut todo_e);
                            push_e(b, bound, &memo, &mut seen_e, &mut todo_e);
                        }
                        EN::Let(_, t, v, b, _) => {
                            push_e(t, bound, &memo, &mut seen_e, &mut todo_e);
                            push_e(v, bound, &memo, &mut seen_e, &mut todo_e);
                            push_e(b, bound, &memo, &mut seen_e, &mut todo_e);
                        }
                        EN::MData(_, x) | EN::Proj(_, _, x) => {
                            push_e(x, bound, &memo, &mut seen_e, &mut todo_e);
                        }
                        EN::BVar(_) | EN::FVar(_) | EN::Nat(_) | EN::BigNat(_) | EN::Str(_) => {}
                    }
                }
                while let Some((mid, bound)) = todo_m.pop() {
                    if bound < u64::MAX && m.assigned_at(mid) > bound {
                        rejected_epoch = true;
                        break;
                    }
                    if let Some(v) = m.assignment(mid) {
                        if lean_first && !e_assign_empty {
                            check_same.push((mid, v, bound));
                        }
                        push_e(v, bound, &memo, &mut seen_e, &mut todo_e);
                    } else if let Some(d) = m.delayed(mid) {
                        // Direct `mctx.e_assignment` still overrides a native delayed assignment in Pass 1.
                        if !e_assign_empty {
                            check_e_only.push(mid);
                        }
                        push_m(d.pending, bound, &mut seen_m, &mut todo_m);
                    } else if !e_assign_empty || !d_assign_empty {
                        check_both.push(mid);
                    }
                }
                if rejected_epoch {
                    break;
                }
            }
            if !rejected_epoch {
                while let Some((l, bound)) = todo_l.pop() {
                    match st.lv.get(l) {
                        crate::level::LNode::MVar(u) => {
                            if seen_lm.get(&u).is_some_and(|&prev| prev <= bound) {
                                continue;
                            }
                            seen_lm.insert(u, bound);
                            if bound < u64::MAX && m.lassigned_at(u) > bound {
                                rejected_epoch = true;
                                break;
                            }
                            if let Some(v) = m.lassignment(u) {
                                push_l(v, bound, &mut seen_l, &mut todo_l);
                            } else if !l_assign_empty {
                                check_l.push(u);
                            }
                        }
                        crate::level::LNode::Succ(x) => {
                            push_l(x, bound, &mut seen_l, &mut todo_l);
                        }
                        crate::level::LNode::Max(a, b) | crate::level::LNode::IMax(a, b) => {
                            push_l(a, bound, &mut seen_l, &mut todo_l);
                            push_l(b, bound, &mut seen_l, &mut todo_l);
                        }
                        crate::level::LNode::Zero | crate::level::LNode::Param(_) => {}
                    }
                }
            }
        }
        if rejected_epoch {
            mark_uncovered(&mut memo);
            return false;
        }
        for mid in check_e_only.drain(..) {
            if phm_mvar_value(&rt.host.hs, mctx.e_assignment(), mid).is_some() {
                mark_uncovered(&mut memo);
                return false;
            }
        }
        for mid in check_both.drain(..) {
            if (!e_assign_empty && phm_mvar_value(&rt.host.hs, mctx.e_assignment(), mid).is_some())
                || (!d_assign_empty && phm_mvar_value(&rt.host.hs, mctx.d_assignment(), mid).is_some())
            {
                mark_uncovered(&mut memo);
                return false;
            }
        }
        for u in check_l.drain(..) {
            if phm_lmvar_value(&rt.host.hs, mctx.l_assignment(), u).is_some() {
                mark_uncovered(&mut memo);
                return false;
            }
        }
        for (mid, v, bound) in check_same.drain(..) {
            let outcome = if let Some(&(cached_v, cached_res)) =
                memo.as_deref().and_then(|mc| mc.mvar_same.get(&mid))
                && cached_v == v
            {
                cached_res
            } else {
                let lean_val = phm_mvar_value(&rt.host.hs, mctx.e_assignment(), mid).map(Ref::to_owned);
                let is_wb = rt.elab().m.is_delayed_written_back(mid);
                let classify_ancestor = |m: &C, e_lean: crate::expr::Expr| {
                    // When `mid` was normalized in place by Pass-2 delayed write-back, accept
                    // `e_lean` only if it is an actual pre-write-back ancestor of `mid` (not an
                    // unrelated saved assignment from another branch), and enqueue `e_lean` below
                    // so every metavariable inside `e_lean` is verified against `mctx` too.
                    if is_wb
                        && let Some(ep_as) = m.delayed_wb_ancestor(mid, e_lean)
                    {
                        return Some(Some((e_lean, ep_as)));
                    }
                    if !require_pointer_identity {
                        return m.compressed_from_epoch(mid, e_lean).map(|ep_as| Some((e_lean, ep_as)));
                    }
                    None
                };
                let res = match lean_val {
                    None => Some(None),
                    Some(lv) => {
                        let fvars_clean = rt.host.hs.fvar_alts().is_empty();
                        let allow_non_ptr = !require_pointer_identity && fvars_clean;
                        if lv.borrow().is_external() {
                            match super::handles::handle_id(lv.borrow().erase()).ok() {
                                Some((super::handles::K_EXPR, id)) if id == v.0 => Some(None),
                                Some((super::handles::K_EXPR, id)) if !require_pointer_identity || is_wb => {
                                    classify_ancestor(&rt.elab().m, crate::expr::Expr(id))
                                }
                                _ if allow_non_ptr => {
                                    match known_expr(&mut rt.host, lv.borrow()).ok().flatten() {
                                        Some(e_lean) if e_lean == v && !require_pointer_identity => Some(None),
                                        Some(e_lean) => classify_ancestor(&rt.elab().m, e_lean),
                                        None => None,
                                    }
                                }
                                _ => None,
                            }
                        } else if allow_non_ptr {
                            match known_expr(&mut rt.host, lv.borrow()).ok().flatten() {
                                Some(e_lean) if e_lean == v && !require_pointer_identity => Some(None),
                                Some(e_lean) => classify_ancestor(&rt.elab().m, e_lean),
                                None => None,
                            }
                        } else {
                            None
                        }
                    }
                };
                if let Some(mc) = memo.as_deref_mut() {
                    if mc.mvar_same.len() >= LIVE_INST_CACHE_CAP {
                        mc.mvar_same.clear();
                    }
                    mc.mvar_same.insert(mid, (v, res));
                }
                res
            };
            match outcome {
                None => {
                    mark_uncovered(&mut memo);
                    return false;
                }
                Some(None) => {}
                Some(Some((e_lean, ep_as))) => {
                    // `v` is a path-compressed form of `e_lean` computed at `ep_as`; verify
                    // `e_lean` is covered and no reachable expr/delayed/level mvar was assigned
                    // after `ep_as` (so `e_lean`'s Pass-1 evaluation is unchanged since `ep_as`).
                    let req_bound = bound.min(ep_as);
                    let already = memo.as_deref().is_some_and(|c| {
                        c.covered_bound.get(&e_lean).is_some_and(|&b| b <= req_bound)
                    });
                    if !already
                        && rt.elab().m.st_ref().ex.has_any_mvar(e_lean)
                        && !seen_e.get(&e_lean).is_some_and(|&prev| prev <= req_bound)
                    {
                        seen_e.insert(e_lean, req_bound);
                        todo_e.push((e_lean, req_bound));
                    }
                }
            }
        }
        if todo_e.is_empty() && todo_m.is_empty() {
            break;
        }
    }
    if let Some(mc) = memo.as_deref_mut() {
        if mc.covered_exprs.len() + seen_e.len() > LIVE_INST_CACHE_CAP * 4 {
            mc.covered_exprs.clear();
        }
        if mc.covered_bound.len() + seen_e.len() > LIVE_INST_CACHE_CAP * 4 {
            mc.covered_bound.clear();
        }
        for (e, b) in seen_e {
            mc.covered_exprs.insert(e);
            if b < u64::MAX {
                mc.covered_bound
                    .entry(e)
                    .and_modify(|prev| {
                        if b < *prev {
                            *prev = b;
                        }
                    })
                    .or_insert(b);
            }
        }
    }
    true
}

fn store_head_is_mvar<C: Core>(rt: &mut Rt<H<C>>, x: crate::expr::Expr) -> bool {
    let st = rt.elab().m.st_ref();
    let mut cur = x;
    while let crate::expr::E::App(f, _) = st.get(cur) {
        cur = f;
    }
    matches!(st.get(cur), crate::expr::E::MVar(_))
}

/// Pass 1 (`instantiate_direct_fn`): expand direct expression and universe-level assignments with
/// `beta_zeta_lean`, leaving all delayed assignments unexpanded while reporting `has_del`.
fn pass1_direct<C: Core>(
    rt: &mut Rt<H<C>>,
    m: E,
    ctx: &mut Pass1Ctx<'_>,
    in_app_head: bool,
    root: bool,
) -> R<(Obj<lean::Expr>, bool)> {
    let er = m.erase();
    let flags = if !er.is_external() {
        er.scalar_field::<u64>(er.num_objs(), 0)
    } else {
        expr_flags(rt, m)?
    };
    let expr_mvars = flags & (1 << 41) != 0;
    let level_mvars = flags & (1 << 42) != 0;
    if !expr_mvars && !level_mvars {
        return Ok((m.to_owned(), false));
    }
    let cacheable = root || m.is_shared();
    if cacheable && !ctx.cache.is_empty() && let Some((_, r, has_del)) = ctx.cache.get(&m.addr()) {
        return Ok((r.clone(), *has_del));
    }
    let maybe_known = !ctx.lean_only
        && (er.is_external() || (!ctx.require_pointer_identity && rt.host.hs.has_conv_expr(er.addr())));
    if maybe_known && let Some(x) = known_expr(&mut rt.host, m)? {
        let head_is_mvar = in_app_head && store_head_is_mvar(rt, x);
        if !head_is_mvar {
            let mctx_empty = ctx.e_assign_empty && ctx.d_assign_empty && ctx.l_assign_empty;
            let native_ok = mctx_empty
                || ctx.mctx.is_some_and(|mctx| {
                    native_covers_mctx(
                        rt, mctx, x,
                        ctx.e_assign_empty, ctx.d_assign_empty, ctx.l_assign_empty,
                        ctx.lean_first, ctx.require_pointer_identity,
                        ctx.coverage.as_deref_mut(),
                    )
                });
            if native_ok {
                // Pass 1 ONLY: keep delayed assignments unexpanded so outer direct beta reductions
                // run before Pass 2 resolves delayed applications.
                let (r, has_del) = rt.elab().m.instantiate_direct_pass1(x);
                let out = if r == x { m.to_owned() } else { lean_term(rt, r)? };
                if cacheable {
                    ctx.cache.insert(m.addr(), (m.to_owned(), out.clone(), has_del));
                }
                return Ok((out, has_del));
            }
        }
    }
    let (r, has_del) = match m.view(rt)? {
        ExprView::Sort(v) if level_mvars => {
            let old = v.u(rt)?;
            let next = pass1_level(rt, ctx, old)?;
            let out = if next.borrow().same(old) { m.to_owned() } else { constructors::mk_sort(rt, next)? };
            (out, false)
        }
        ExprView::Const(v) if level_mvars => {
            let mut changed = false;
            let mut levels = smallvec::SmallVec::<[Obj<lean::Level>; 4]>::new();
            for old in v.us(rt)?.iter() {
                let next = pass1_level(rt, ctx, old)?;
                changed |= !next.borrow().same(old);
                levels.push(next);
            }
            let out = if changed {
                let name = v.decl_name(rt)?.to_owned();
                constructors::mk_const(rt, name, Obj::list_of(levels.into_iter()))?
            } else {
                m.to_owned()
            };
            (out, false)
        }
        ExprView::Mvar(v) if expr_mvars => {
            let name = v.mvar_id(rt)?;
            if !in_app_head && let Some((val, d)) = direct_mvar_val(rt, ctx, name)? {
                (val, d)
            } else {
                let d = check_delayed_mvar_pass1(rt, ctx, name)?;
                (m.to_owned(), d)
            }
        }
        ExprView::App(v) => {
            let (x, y) = (v.fn_(rt)?, v.arg(rt)?);
            let fn_has_emvar = if !x.is_external() {
                let xr = x.erase();
                xr.scalar_field::<u64>(xr.num_objs(), 0) & (1 << 41) != 0
            } else {
                expr_flags(rt, x)? & (1 << 41) != 0
            };
            let mut substituted = None;
            if expr_mvars && !in_app_head && fn_has_emvar && let Some(h) = head_mvar(rt, m)? {
                let ExprView::Mvar(mv) = h.view(rt)? else { unreachable!("head_mvar returns Mvar") };
                let name = mv.mvar_id(rt)?;
                if let Some((head, dh)) = direct_mvar_val(rt, ctx, name)? {
                    let args = spine_args(rt, m)?;
                    let mut d_args = false;
                    let mut inst_args = smallvec::SmallVec::<[Obj<lean::Expr>; 8]>::with_capacity(args.len());
                    for &a in &args {
                        let (ia, da) = pass1_direct(rt, a, ctx, false, false)?;
                        d_args |= da;
                        inst_args.push(ia);
                    }
                    let inst_refs: smallvec::SmallVec<[E; 8]> = inst_args.iter().map(Obj::borrow).collect();
                    let res = beta_zeta_lean(rt, head.borrow(), &inst_refs)?;
                    drop(inst_refs);
                    drop(inst_args);
                    let mut d_tot = dh | d_args;
                    let res = if !res.borrow().same(m) && (expr_flags(rt, res.borrow())? >> 41) & 3 != 0 {
                        let (r2, dr) = pass1_direct(rt, res.borrow(), ctx, false, false)?;
                        d_tot |= dr;
                        r2
                    } else {
                        res
                    };
                    substituted = Some((res, d_tot));
                }
            }
            if let Some(sub) = substituted {
                sub
            } else {
                let (a, da) = pass1_direct(rt, x, ctx, true, false)?;
                let (b, db) = pass1_direct(rt, y, ctx, false, false)?;
                let out = if a.borrow().same(x) && b.borrow().same(y) {
                    drop((a, b));
                    m.to_owned()
                } else {
                    mk_app(rt, a, b)?
                };
                (out, da | db)
            }
        }
        ExprView::Lam(v) => {
            let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
            let (ty, dt) = pass1_direct(rt, x, ctx, false, false)?;
            let (b, db) = pass1_direct(rt, y, ctx, false, false)?;
            let out = if ty.borrow().same(x) && b.borrow().same(y) {
                drop((ty, b));
                m.to_owned()
            } else {
                let n = v.binder_name(rt)?.to_owned();
                let bi = v.binder_info(rt)?;
                mk_binding(rt, LAM, n, ty, b, bi)?
            };
            (out, dt | db)
        }
        ExprView::ForallE(v) => {
            let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
            let (ty, dt) = pass1_direct(rt, x, ctx, false, false)?;
            let (b, db) = pass1_direct(rt, y, ctx, false, false)?;
            let out = if ty.borrow().same(x) && b.borrow().same(y) {
                drop((ty, b));
                m.to_owned()
            } else {
                let n = v.binder_name(rt)?.to_owned();
                let bi = v.binder_info(rt)?;
                mk_binding(rt, FORALL, n, ty, b, bi)?
            };
            (out, dt | db)
        }
        ExprView::LetE(v) => {
            let (x, y, z) = (v.type_(rt)?, v.value(rt)?, v.body(rt)?);
            let (ty, dt) = pass1_direct(rt, x, ctx, false, false)?;
            let (val, dv) = pass1_direct(rt, y, ctx, false, false)?;
            let (b, db) = pass1_direct(rt, z, ctx, false, false)?;
            let out = if ty.borrow().same(x) && val.borrow().same(y) && b.borrow().same(z) {
                drop((ty, val, b));
                m.to_owned()
            } else {
                let n = v.decl_name(rt)?.to_owned();
                let nd = v.nondep(rt)?;
                mk_let(rt, n, ty, val, b, nd)?
            };
            (out, dt | dv | db)
        }
        ExprView::Mdata(v) => {
            let old = v.expr(rt)?;
            let (x, dx) = pass1_direct(rt, old, ctx, false, false)?;
            let out = if x.borrow().same(old) {
                drop(x);
                m.to_owned()
            } else {
                let d = v.data(rt)?.to_owned();
                mk_mdata(rt, d, x)?
            };
            (out, dx)
        }
        ExprView::Proj(v) => {
            let old = v.struct_(rt)?;
            let (x, dx) = pass1_direct(rt, old, ctx, false, false)?;
            let out = if x.borrow().same(old) {
                drop(x);
                m.to_owned()
            } else {
                let s = v.type_name(rt)?.to_owned();
                let i = v.idx(rt)?.to_owned();
                mk_proj(rt, s, i, x)?
            };
            (out, dx)
        }
        _ => (m.to_owned(), false),
    };
    if cacheable {
        ctx.cache.insert(m.addr(), (m.to_owned(), r.clone(), has_del));
    }
    Ok((r, has_del))
}

fn fvar_key_of<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_, lean::Name>) -> FVarKey {
    if let Some(&fid) = rt.host.hs.fvar_of.get(&lean_rt::name::NameRef(name)) {
        FVarKey::Native(rt.elab().m.st_ref().fvar_root(fid))
    } else {
        FVarKey::Name(super::syntax::native_name_ref(&mut rt.host, name))
    }
}

fn mvar_key_of<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_, lean::Name>) -> MVarKey {
    if let Some(&mid) = rt.host.hs.mvar_bindings().get(&lean_rt::name::NameRef(name)) {
        MVarKey::Native(mid)
    } else {
        MVarKey::Name(super::syntax::native_name_ref(&mut rt.host, name))
    }
}

/// Scope-aware cache for `LeanDelayedPass2` (`src/library/scope_cache.h`): caches
/// `(expr_addr, depth) -> Obj<Expr>` across nested delayed-assignment scopes with lazy staleness
/// rewinding and cross-scope pointer sharing when `result_scope` matches an existing valid entry.
#[derive(Clone)]
struct LeanScopeEntry {
    result: Obj<lean::Expr>,
    scope_level: u32,
    gen_idx: u32,
    result_scope: u32,
}

struct LeanScopeCache {
    /// Active (top-of-stack) entry per `(expr_addr, depth)`.
    map: FxHashMap<(usize, u32), LeanScopeEntry>,
    /// Lower stack entries for keys visited across multiple nested scopes simultaneously.
    overflow: FxHashMap<(usize, u32), Vec<LeanScopeEntry>>,
    /// Retained input expressions so raw `usize` keys cannot be freed and reused mid-pass.
    saved: Vec<Obj<lean::Expr>>,
    /// Persistent parent-linked generation nodes: `(gen, parent_idx)` with `u32::MAX` for root.
    gen_arena: Vec<(u32, u32)>,
    /// Active generation index at each scope level `0..=scope`, for O(1) ancestor checks.
    active_gens: Vec<u32>,
    cur_gen_idx: u32,
    gen_counter: u32,
    scope: u32,
}

impl LeanScopeCache {
    fn new() -> Self {
        Self {
            map: FxHashMap::default(),
            overflow: FxHashMap::default(),
            saved: Vec::new(),
            gen_arena: vec![(0, u32::MAX)],
            active_gens: vec![0],
            cur_gen_idx: 0,
            gen_counter: 0,
            scope: 0,
        }
    }

    #[inline(always)]
    fn scope(&self) -> u32 {
        self.scope
    }

    fn push(&mut self) {
        self.scope += 1;
        self.gen_counter += 1;
        let idx = self.gen_arena.len() as u32;
        self.gen_arena.push((self.gen_counter, self.cur_gen_idx));
        self.active_gens.push(idx);
        self.cur_gen_idx = idx;
    }

    fn pop(&mut self) {
        self.scope -= 1;
        self.active_gens.pop();
        self.cur_gen_idx = self.gen_arena[self.cur_gen_idx as usize].1;
    }

    /// Rewind a single entry to the current scope lineage; returns `false` if the entry is stale.
    fn rewind_entry(
        gen_arena: &[(u32, u32)],
        active_gens: &[u32],
        scope: u32,
        top: &mut LeanScopeEntry,
    ) -> bool {
        if top.result_scope > scope {
            return false;
        }
        while top.scope_level > scope {
            top.gen_idx = gen_arena[top.gen_idx as usize].1;
            top.scope_level -= 1;
        }
        if top.gen_idx == active_gens[top.scope_level as usize] {
            return true;
        }
        let mut entry_node = top.gen_idx;
        let mut level = top.scope_level;
        while level > top.result_scope {
            entry_node = gen_arena[entry_node as usize].1;
            level -= 1;
            if entry_node == active_gens[level as usize] {
                top.scope_level = level;
                top.gen_idx = entry_node;
                return true;
            }
        }
        false
    }

    #[inline]
    fn lookup(&mut self, key: (usize, u32), result_scope: &mut u32) -> Option<Obj<lean::Expr>> {
        let top = self.map.get_mut(&key)?;
        if top.gen_idx == self.cur_gen_idx {
            *result_scope = (*result_scope).max(top.result_scope);
            return Some(top.result.clone());
        }
        if top.scope_level < self.scope {
            return None;
        }
        if Self::rewind_entry(&self.gen_arena, &self.active_gens, self.scope, top) {
            return (top.scope_level == self.scope).then(|| {
                *result_scope = (*result_scope).max(top.result_scope);
                top.result.clone()
            });
        }
        self.lookup_pop_overflow(key, result_scope)
    }

    #[cold]
    fn lookup_pop_overflow(
        &mut self,
        key: (usize, u32),
        result_scope: &mut u32,
    ) -> Option<Obj<lean::Expr>> {
        if let Some(rest) = self.overflow.get_mut(&key) {
            while let Some(mut cand) = rest.pop() {
                if Self::rewind_entry(&self.gen_arena, &self.active_gens, self.scope, &mut cand) {
                    if rest.is_empty() {
                        self.overflow.remove(&key);
                    }
                    let hit = (cand.scope_level == self.scope).then(|| {
                        *result_scope = (*result_scope).max(cand.result_scope);
                        cand.result.clone()
                    });
                    self.map.insert(key, cand);
                    return hit;
                }
            }
            self.overflow.remove(&key);
        }
        self.map.remove(&key);
        None
    }

    #[inline]
    fn insert(
        &mut self,
        key_obj: E,
        depth: u32,
        result: Obj<lean::Expr>,
        result_scope: u32,
    ) -> Obj<lean::Expr> {
        use std::collections::hash_map::Entry;
        let key = (key_obj.addr(), depth);
        match self.map.entry(key) {
            Entry::Vacant(v) => {
                self.saved.push(key_obj.to_owned());
                v.insert(LeanScopeEntry {
                    result: result.clone(),
                    scope_level: self.scope,
                    gen_idx: self.cur_gen_idx,
                    result_scope,
                });
                result
            }
            Entry::Occupied(mut o) => Self::insert_occupied(
                &self.gen_arena,
                &self.active_gens,
                self.cur_gen_idx,
                self.scope,
                &mut self.overflow,
                key,
                o.get_mut(),
                result,
                result_scope,
            ),
        }
    }

    #[cold]
    #[allow(clippy::too_many_arguments)]
    fn insert_occupied(
        gen_arena: &[(u32, u32)],
        active_gens: &[u32],
        cur_gen_idx: u32,
        scope: u32,
        overflow: &mut FxHashMap<(usize, u32), Vec<LeanScopeEntry>>,
        key: (usize, u32),
        top: &mut LeanScopeEntry,
        result: Obj<lean::Expr>,
        result_scope: u32,
    ) -> Obj<lean::Expr> {
        let mut alive = top.gen_idx == cur_gen_idx
            || Self::rewind_entry(gen_arena, active_gens, scope, top);
        if !alive
            && let Some(rest) = overflow.get_mut(&key)
        {
            while let Some(mut cand) = rest.pop() {
                if Self::rewind_entry(gen_arena, active_gens, scope, &mut cand) {
                    *top = cand;
                    alive = true;
                    break;
                }
            }
            if rest.is_empty() {
                overflow.remove(&key);
            }
        }
        let shared = if alive && top.result_scope == result_scope {
            top.result.clone()
        } else {
            result
        };
        let new_entry = LeanScopeEntry {
            result: shared.clone(),
            scope_level: scope,
            gen_idx: cur_gen_idx,
            result_scope,
        };
        if !alive || top.scope_level >= result_scope {
            if let Some(rest) = overflow.get_mut(&key) {
                while rest.last().is_some_and(|e| e.scope_level >= result_scope) {
                    rest.pop();
                }
                if rest.is_empty() {
                    overflow.remove(&key);
                }
            }
            *top = new_entry;
        } else {
            let prev = std::mem::replace(top, new_entry);
            overflow.entry(key).or_default().push(prev);
        }
        shared
    }
}

/// Pass-lifetime lift cache with origin redirect (`lift_fn` in `src/library/instantiate_mvars.cpp`).
#[derive(Default)]
struct LeanLiftCache {
    cache: FxHashMap<(usize, u32, u32), Obj<lean::Expr>>,
    origin: FxHashMap<usize, (Obj<lean::Expr>, u32)>,
    saved: Vec<Obj<lean::Expr>>,
}

impl LeanLiftCache {
    fn lift<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: E, amount: u32) -> R<Obj<lean::Expr>> {
        if amount == 0 {
            return Ok(e.to_owned());
        }
        self.apply(rt, e, 0, amount)
    }

    fn apply<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        e: E,
        cutoff: u32,
        amount: u32,
    ) -> R<Obj<lean::Expr>> {
        if cutoff >= range(rt, e)? {
            return Ok(e.to_owned());
        }
        if let Some(i) = bvar_index(rt, e)? {
            let index = i
                .checked_add(amount)
                .ok_or_else(|| Trap("too many bound variables".into()))?;
            return mk_bvar(rt, index as usize);
        }
        if e.is_shared()
            && let Some((orig, s)) = self.origin.get(&e.addr()).cloned()
            && cutoff <= s
        {
            let total = s
                .checked_add(amount)
                .ok_or_else(|| Trap("too many bound variables".into()))?;
            return self.apply(rt, orig.borrow(), 0, total);
        }
        let cache_it = cutoff == 0 || e.is_shared();
        let key = (e.addr(), cutoff, amount);
        if cache_it && let Some(r) = self.cache.get(&key) {
            return Ok(r.clone());
        }
        let r = match e.view(rt)? {
            ExprView::Mdata(v) => {
                let old = v.expr(rt)?;
                let x = self.apply(rt, old, cutoff, amount)?;
                if x.borrow().same(old) {
                    drop(x);
                    e.to_owned()
                } else {
                    let d = v.data(rt)?.to_owned();
                    mk_mdata(rt, d, x)?
                }
            }
            ExprView::Proj(v) => {
                let old = v.struct_(rt)?;
                let x = self.apply(rt, old, cutoff, amount)?;
                if x.borrow().same(old) {
                    drop(x);
                    e.to_owned()
                } else {
                    let s = v.type_name(rt)?.to_owned();
                    let i = v.idx(rt)?.to_owned();
                    mk_proj(rt, s, i, x)?
                }
            }
            ExprView::App(v) => {
                let (x, y) = (v.fn_(rt)?, v.arg(rt)?);
                let a = self.apply(rt, x, cutoff, amount)?;
                let b = self.apply(rt, y, cutoff, amount)?;
                if a.borrow().same(x) && b.borrow().same(y) {
                    drop((a, b));
                    e.to_owned()
                } else {
                    mk_app(rt, a, b)?
                }
            }
            ExprView::Lam(v) => {
                let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                let ty = self.apply(rt, x, cutoff, amount)?;
                let next_cutoff = cutoff
                    .checked_add(1)
                    .ok_or_else(|| Trap("too many bound variables".into()))?;
                let b = self.apply(rt, y, next_cutoff, amount)?;
                if ty.borrow().same(x) && b.borrow().same(y) {
                    drop((ty, b));
                    e.to_owned()
                } else {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    mk_binding(rt, LAM, n, ty, b, bi)?
                }
            }
            ExprView::ForallE(v) => {
                let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                let ty = self.apply(rt, x, cutoff, amount)?;
                let next_cutoff = cutoff
                    .checked_add(1)
                    .ok_or_else(|| Trap("too many bound variables".into()))?;
                let b = self.apply(rt, y, next_cutoff, amount)?;
                if ty.borrow().same(x) && b.borrow().same(y) {
                    drop((ty, b));
                    e.to_owned()
                } else {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    mk_binding(rt, FORALL, n, ty, b, bi)?
                }
            }
            ExprView::LetE(v) => {
                let (x, y, z) = (v.type_(rt)?, v.value(rt)?, v.body(rt)?);
                let ty = self.apply(rt, x, cutoff, amount)?;
                let val = self.apply(rt, y, cutoff, amount)?;
                let next_cutoff = cutoff
                    .checked_add(1)
                    .ok_or_else(|| Trap("too many bound variables".into()))?;
                let b = self.apply(rt, z, next_cutoff, amount)?;
                if ty.borrow().same(x) && val.borrow().same(y) && b.borrow().same(z) {
                    drop((ty, val, b));
                    e.to_owned()
                } else {
                    let n = v.decl_name(rt)?.to_owned();
                    let nd = v.nondep(rt)?;
                    mk_let(rt, n, ty, val, b, nd)?
                }
            }
            _ => e.to_owned(),
        };
        if cache_it {
            self.saved.push(e.to_owned());
            self.cache.insert(key, r.clone());
        }
        if cutoff == 0 {
            self.origin
                .entry(r.borrow().addr())
                .or_insert_with(|| (e.to_owned(), amount));
        }
        Ok(r)
    }
}

/// Pass 2 (`instantiate_delayed_fn`) over Lean `Expr` objects, mirroring `meta/inst.rs::DelayedPass2`
/// and stock Lean's `instantiate_mvars.cpp` for both engine and Lean-context delayed assignments
/// with exact resolvability checks, fused fvar substitution, scope-aware sharing cache,
/// origin-redirected lift cache, inner-mode write-back suppression, and outer-mode write-back.
struct LeanDelayedPass2<'a, 'b> {
    p1: &'a mut Pass1Ctx<'b>,
    /// `fvar -> (binder_depth, scope_level, substituted_value)`.
    fvar_subst: FxHashMap<FVarKey, (u32, u32, Obj<lean::Expr>)>,
    /// `0` = in-progress (cycle guard), `1` = resolvable, `2` = not resolvable.
    resolvable_pending: FxHashMap<MVarKey, u8>,
    resolvable_expr: FxHashMap<usize, (Obj<lean::Expr>, bool)>,
    cache: LeanScopeCache,
    lift: LeanLiftCache,
    already_normalized: rustc_hash::FxHashSet<MVarKey>,
    depth: u32,
    result_scope: u32,
}

impl<'a, 'b> LeanDelayedPass2<'a, 'b> {
    fn new(p1: &'a mut Pass1Ctx<'b>) -> Self {
        Self {
            p1,
            fvar_subst: FxHashMap::default(),
            resolvable_pending: FxHashMap::default(),
            resolvable_expr: FxHashMap::default(),
            cache: LeanScopeCache::new(),
            lift: LeanLiftCache::default(),
            already_normalized: Default::default(),
            depth: 0,
            result_scope: 0,
        }
    }

    #[inline]
    fn in_outer_mode(&self) -> bool {
        self.cache.scope() == 0
    }

    fn lookup_delayed<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        name: Ref<'_, lean::Name>,
    ) -> R<Option<DelayedEntry>> {
        if !self.p1.lean_only {
            let mid_opt = rt.host.hs.mvar_bindings().get(&lean_rt::name::NameRef(name)).copied();
            if mid_opt.is_none()
                && let Some(flag) = self.p1.has_unbound_lean_mvar.as_deref_mut()
            {
                *flag = true;
            }
            if let Some(mid) = mid_opt
                && let Some(d) = rt.elab().m.delayed(mid).cloned()
            {
                let fvars = d
                    .fvars
                    .iter()
                    .map(|&fv| FVarKey::Native(rt.elab().m.st_ref().fvar_root(fv)))
                    .collect();
                let pending_lean_name = (!self.p1.e_assign_empty)
                    .then(|| super::handles::mvar_name(&mut rt.host, d.pending));
                return Ok(Some(DelayedEntry {
                    fvars,
                    pending_key: MVarKey::Native(d.pending),
                    pending_lean_name,
                }));
            }
        }
        if !self.p1.d_assign_empty
            && let Some(mctx) = self.p1.mctx
            && let Some(a) = super::phm::id_value(mctx.d_assignment(), name)
        {
            let mut fvars = smallvec::SmallVec::with_capacity(a.fvars().len());
            for fv_e in a.fvars().iter() {
                let ExprView::Fvar(fv) = fv_e.view(rt)? else { return Ok(None) };
                let fv_name = fv.fvar_id(rt)?;
                let key = if self.p1.lean_only {
                    FVarKey::Name(super::syntax::native_name_ref(&mut rt.host, fv_name))
                } else {
                    fvar_key_of(rt, fv_name)
                };
                fvars.push(key);
            }
            let pname = a.mvar_id_pending();
            let pending_key = if self.p1.lean_only {
                MVarKey::Name(super::syntax::native_name_ref(&mut rt.host, pname))
            } else {
                mvar_key_of(rt, pname)
            };
            if !self.p1.lean_only
                && matches!(pending_key, MVarKey::Name(_))
                && let Some(flag) = self.p1.has_unbound_lean_mvar.as_deref_mut()
            {
                *flag = true;
            }
            return Ok(Some(DelayedEntry {
                fvars,
                pending_key,
                pending_lean_name: Some(pname.to_owned()),
            }));
        }
        Ok(None)
    }

    fn pending_assignment<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        pending_key: MVarKey,
        pending_lean_name: Option<Ref<'_, lean::Name>>,
    ) -> R<Option<Obj<lean::Expr>>> {
        if self.p1.lean_only {
            if let Some(mctx) = self.p1.mctx
                && let Some(pname) = pending_lean_name
            {
                if !self.p1.e_assign_empty
                    && let Some(v_lean) = super::phm::id_value(mctx.e_assignment(), pname)
                {
                    let (v_p1, _) = pass1_direct(rt, v_lean, self.p1, false, false)?;
                    if !v_p1.borrow().same(v_lean)
                        && let Some(comp) = self.p1.compressed.as_deref_mut()
                    {
                        comp.exprs.push((pname.to_owned(), v_p1.clone()));
                    }
                    return Ok(Some(v_p1));
                }
                if super::phm::id_value(mctx.decls(), pname).is_none() {
                    self.p1.needs_sync = true;
                }
            }
            return Ok(None);
        }
        if self.p1.lean_first
            && !self.p1.e_assign_empty
            && let Some(mctx) = self.p1.mctx
            && let Some(pname) = pending_lean_name
            && let Some(v_lean) = super::phm::id_value(mctx.e_assignment(), pname)
        {
            let skip_stale_wb = rt.elab().m.has_delayed_writebacks()
                && match pending_key {
                    MVarKey::Native(p_mid) => is_stale_delayed_wb_lean_val(rt, self.p1, p_mid, v_lean)?,
                    MVarKey::Name(_) => false,
                };
            if !skip_stale_wb {
                let (v_p1, _) = pass1_direct(rt, v_lean, self.p1, false, false)?;
                if !v_p1.borrow().same(v_lean)
                    && let Some(comp) = self.p1.compressed.as_deref_mut()
                {
                    comp.exprs.push((pname.to_owned(), v_p1.clone()));
                }
                return Ok(Some(v_p1));
            }
        }
        if let MVarKey::Native(p_mid) = pending_key
            && let Some(v_nat) = rt.elab().m.assignment(p_mid)
        {
            let v_obj = lean_term(rt, v_nat)?;
            if (!self.p1.e_assign_empty || !self.p1.l_assign_empty || !self.p1.d_assign_empty)
                && rt.elab().m.st_ref().ex.has_any_mvar(v_nat)
            {
                let (v_p1, _) = pass1_direct(rt, v_obj.borrow(), self.p1, false, false)?;
                if !v_p1.borrow().same(v_obj.borrow())
                    && let Some(pname) = pending_lean_name
                    && let Some(comp) = self.p1.compressed.as_deref_mut()
                {
                    comp.exprs.push((pname.to_owned(), v_p1.clone()));
                }
                return Ok(Some(v_p1));
            }
            return Ok(Some(v_obj));
        }
        if !self.p1.lean_first
            && !self.p1.e_assign_empty
            && let Some(mctx) = self.p1.mctx
            && let Some(pname) = pending_lean_name
            && let Some(v_lean) = super::phm::id_value(mctx.e_assignment(), pname)
        {
            let (v_p1, _) = pass1_direct(rt, v_lean, self.p1, false, false)?;
            if !v_p1.borrow().same(v_lean)
                && let Some(comp) = self.p1.compressed.as_deref_mut()
            {
                comp.exprs.push((pname.to_owned(), v_p1.clone()));
            }
            return Ok(Some(v_p1));
        }
        Ok(None)
    }

    fn is_resolvable_pending<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        pending_key: MVarKey,
        pending_lean_name: Option<Ref<'_, lean::Name>>,
    ) -> R<bool> {
        if let Some(&st) = self.resolvable_pending.get(&pending_key) {
            return Ok(st == 1);
        }
        self.resolvable_pending.insert(pending_key, 0);
        let Some(v) = self.pending_assignment(rt, pending_key, pending_lean_name)? else {
            self.resolvable_pending.insert(pending_key, 2);
            return Ok(false);
        };
        let ok = self.is_resolvable_expr(rt, v.borrow())?;
        self.resolvable_pending.insert(pending_key, if ok { 1 } else { 2 });
        Ok(ok)
    }

    fn is_resolvable_expr<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: E) -> R<bool> {
        let er = e.erase();
        let flags = if !er.is_external() {
            er.scalar_field::<u64>(er.num_objs(), 0)
        } else {
            expr_flags(rt, e)?
        };
        if flags & (1 << 41) == 0 {
            return Ok(true);
        }
        if let Some(&(_, r)) = self.resolvable_expr.get(&e.addr()) {
            return Ok(r);
        }
        let r = self.is_resolvable_expr_core(rt, e)?;
        self.resolvable_expr.insert(e.addr(), (e.to_owned(), r));
        Ok(r)
    }

    fn is_resolvable_expr_core<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: E) -> R<bool> {
        match e.view(rt)? {
            ExprView::Mvar(_) => Ok(false),
            ExprView::App(v) => {
                if let Some(h) = head_mvar(rt, e)? {
                    let ExprView::Mvar(mv) = h.view(rt)? else { unreachable!("head_mvar returns Mvar") };
                    let name = mv.mvar_id(rt)?;
                    let Some(entry) = self.lookup_delayed(rt, name)? else {
                        return Ok(false);
                    };
                    let args = spine_args(rt, e)?;
                    if entry.fvars.len() > args.len() {
                        return Ok(false);
                    }
                    let pname = entry.pending_lean_name.as_ref().map(Obj::borrow);
                    if !self.is_resolvable_pending(rt, entry.pending_key, pname)? {
                        return Ok(false);
                    }
                    for &arg in &args {
                        if !self.is_resolvable_expr(rt, arg)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                let (f, a) = (v.fn_(rt)?, v.arg(rt)?);
                Ok(self.is_resolvable_expr(rt, f)? && self.is_resolvable_expr(rt, a)?)
            }
            ExprView::Lam(v) => {
                let (t, b) = (v.binder_type(rt)?, v.body(rt)?);
                Ok(self.is_resolvable_expr(rt, t)? && self.is_resolvable_expr(rt, b)?)
            }
            ExprView::ForallE(v) => {
                let (t, b) = (v.binder_type(rt)?, v.body(rt)?);
                Ok(self.is_resolvable_expr(rt, t)? && self.is_resolvable_expr(rt, b)?)
            }
            ExprView::LetE(v) => {
                let (t, val, b) = (v.type_(rt)?, v.value(rt)?, v.body(rt)?);
                Ok(self.is_resolvable_expr(rt, t)?
                    && self.is_resolvable_expr(rt, val)?
                    && self.is_resolvable_expr(rt, b)?)
            }
            ExprView::Mdata(v) => {
                let inner = v.expr(rt)?;
                self.is_resolvable_expr(rt, inner)
            }
            ExprView::Proj(v) => {
                let inner = v.struct_(rt)?;
                self.is_resolvable_expr(rt, inner)
            }
            _ => Ok(true),
        }
    }

    fn normalize_unresolvable_pending<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        pending_key: MVarKey,
        pending_lean_name: Option<Ref<'_, lean::Name>>,
    ) -> R<()> {
        debug_assert!(self.in_outer_mode());
        if !self.already_normalized.insert(pending_key) {
            return Ok(());
        }
        if self.p1.lean_only {
            if !self.p1.e_assign_empty
                && let Some(mctx) = self.p1.mctx
                && let Some(pname) = pending_lean_name
                && let Some(v_lean) = super::phm::id_value(mctx.e_assignment(), pname)
            {
                let (v_p1, _) = pass1_direct(rt, v_lean, self.p1, false, false)?;
                let v_new = self.visit(rt, v_p1.borrow(), false)?;
                if !v_new.borrow().same(v_lean)
                    && let Some(comp) = self.p1.compressed.as_deref_mut()
                {
                    comp.exprs.push((pname.to_owned(), v_new));
                }
            }
            return Ok(());
        }
        if let MVarKey::Native(p_mid) = pending_key
            && let Some(a_nat) = rt.elab().m.assignment(p_mid)
        {
            // If `mctx.e_assignment` holds a diverging saved assignment for `p_mid` itself
            // under `lean_first`, do not write back or mark `p_mid` in `rt.elab().m`.
            if self.p1.lean_first
                && !self.p1.e_assign_empty
                && let Some(mctx) = self.p1.mctx
                && let Some(saved_p) = phm_mvar_value(&rt.host.hs, mctx.e_assignment(), p_mid).map(Ref::to_owned)
            {
                let same_as_native = known_expr(&mut rt.host, saved_p.borrow())?
                    .is_some_and(|e| e == a_nat)
                    || is_stale_delayed_wb_lean_val(rt, self.p1, p_mid, saved_p.borrow())?;
                if !same_as_native {
                    return Ok(());
                }
            }
            let a_lean = lean_term(rt, a_nat)?;
            let (a_p1, _) = pass1_direct(rt, a_lean.borrow(), self.p1, false, false)?;
            let a_new = self.visit(rt, a_p1.borrow(), false)?;
            if !a_new.borrow().same(a_lean.borrow()) {
                if let Some(pname) = pending_lean_name
                    && let Some(comp) = self.p1.compressed.as_deref_mut()
                {
                    comp.exprs.push((pname.to_owned(), a_new.clone()));
                }
                if let Some(a_new_nat) = known_expr(&mut rt.host, a_new.borrow())? {
                    // Keep saved-context normalization isolated from native write-back whenever
                    // `mctx` diverges from the engine's own normalization of `a_nat`. Check
                    // `native_covers_mctx` first so the normal agreeing case never calls `save`/`restore`
                    // (which would bump `undo_epoch` and drop `imv_memo` / `LiveInstCache`).
                    let allow_wb = if self.p1.lean_first
                        && !self.p1.e_assign_empty
                        && let Some(mctx) = self.p1.mctx
                    {
                        let cov = if self.p1.require_pointer_identity {
                            None
                        } else {
                            self.p1.coverage.as_deref_mut()
                        };
                        if native_covers_mctx(
                            rt,
                            mctx,
                            a_nat,
                            self.p1.e_assign_empty,
                            self.p1.d_assign_empty,
                            self.p1.l_assign_empty,
                            true,
                            false,
                            cov,
                        ) {
                            true
                        } else {
                            let snap = rt.elab().m.save();
                            let a_nat_norm = rt.elab().m.instantiate_mvars(a_nat);
                            rt.elab().m.restore(snap);
                            a_nat_norm == a_new_nat
                        }
                    } else {
                        true
                    };
                    if allow_wb && rt.elab().m.normalize_pending_assignment(p_mid, a_new_nat) {
                        self.p1.cache.clear();
                        if let Some(mc) = self.p1.coverage.as_deref_mut() {
                            mc.clear();
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn visit_delayed<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        entry: &DelayedEntry,
        args: &[E],
    ) -> R<Obj<lean::Expr>> {
        let mut visited_args = smallvec::SmallVec::<[Obj<lean::Expr>; 8]>::with_capacity(args.len());
        for &a in args {
            visited_args.push(self.visit(rt, a, false)?);
        }
        let pname = entry.pending_lean_name.as_ref().map(Obj::borrow);
        let pending_val = self
            .pending_assignment(rt, entry.pending_key, pname)?
            .expect("resolvable pending mvar must be assigned");
        let fvar_count = entry.fvars.len();
        self.cache.push();
        let cur_scope = self.cache.scope();
        let mut saved_entries = smallvec::SmallVec::<[(FVarKey, Option<(u32, u32, Obj<lean::Expr>)>); 8]>::with_capacity(fvar_count);
        for (i, &key) in entry.fvars.iter().enumerate() {
            let old = self
                .fvar_subst
                .insert(key, (self.depth, cur_scope, visited_args[i].clone()));
            saved_entries.push((key, old));
        }
        let val_new = self.visit(rt, pending_val.borrow(), false);
        self.cache.pop();
        self.result_scope = self.result_scope.min(self.cache.scope());
        for (key, old) in saved_entries.into_iter().rev() {
            match old {
                Some(prev) => { self.fvar_subst.insert(key, prev); }
                None => { self.fvar_subst.remove(&key); }
            }
        }
        let val_new = val_new?;
        if visited_args.len() > fvar_count {
            let extra: smallvec::SmallVec<[E; 8]> = visited_args[fvar_count..].iter().map(Obj::borrow).collect();
            beta_zeta_lean(rt, val_new.borrow(), &extra)
        } else {
            Ok(val_new)
        }
    }

    fn visit_app<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        e: E,
        x: E,
        y: E,
        expr_mvars: bool,
        in_app_head: bool,
    ) -> R<Obj<lean::Expr>> {
        if expr_mvars && !in_app_head && let Some(h) = head_mvar(rt, e)? {
            let ExprView::Mvar(mv) = h.view(rt)? else { unreachable!("head_mvar returns Mvar") };
            let name = mv.mvar_id(rt)?;
            if let Some(entry) = self.lookup_delayed(rt, name)? {
                let args = spine_args(rt, e)?;
                if entry.fvars.len() <= args.len() {
                    let pname = entry.pending_lean_name.as_ref().map(Obj::borrow);
                    if self.is_resolvable_pending(rt, entry.pending_key, pname)? {
                        return self.visit_delayed(rt, &entry, &args);
                    }
                    self.normalize_unresolvable_pending(rt, entry.pending_key, pname)?;
                }
            }
        }
        let a = self.visit(rt, x, true)?;
        let b = self.visit(rt, y, false)?;
        if a.borrow().same(x) && b.borrow().same(y) {
            drop((a, b));
            Ok(e.to_owned())
        } else {
            mk_app(rt, a, b)
        }
    }

    fn visit<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: E, in_app_head: bool) -> R<Obj<lean::Expr>> {
        let er = e.erase();
        let flags = if !er.is_external() {
            er.scalar_field::<u64>(er.num_objs(), 0)
        } else {
            expr_flags(rt, e)?
        };
        let expr_mvars = flags & (1 << 41) != 0;
        let has_fvars = flags & (1 << 40) != 0;
        if !expr_mvars && (self.fvar_subst.is_empty() || !has_fvars) {
            return Ok(e.to_owned());
        }
        let shared = e.is_shared();
        if shared && let Some(r) = self.cache.lookup((e.addr(), self.depth), &mut self.result_scope) {
            return Ok(r);
        }
        let saved_result_scope = self.result_scope;
        self.result_scope = 0;
        let r = match e.view(rt)? {
            ExprView::Fvar(v) => {
                let fv_name = v.fvar_id(rt)?;
                let key = if self.p1.lean_only {
                    FVarKey::Name(super::syntax::native_name_ref(&mut rt.host, fv_name))
                } else {
                    fvar_key_of(rt, fv_name)
                };
                let out = if let Some(&(entry_depth, entry_scope, ref val)) = self.fvar_subst.get(&key) {
                    self.result_scope = self.result_scope.max(entry_scope);
                    let d = self.depth - entry_depth;
                    if d == 0 {
                        val.clone()
                    } else {
                        let val = val.clone();
                        self.lift.lift(rt, val.borrow(), d)?
                    }
                } else {
                    e.to_owned()
                };
                self.result_scope = saved_result_scope.max(self.result_scope);
                return Ok(out);
            }
            ExprView::Mvar(_) => {
                self.result_scope = saved_result_scope.max(self.result_scope);
                return Ok(e.to_owned());
            }
            ExprView::App(v) => {
                let (x, y) = (v.fn_(rt)?, v.arg(rt)?);
                self.visit_app(rt, e, x, y, expr_mvars, in_app_head)?
            }
            ExprView::Lam(v) => {
                let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                let ty = self.visit(rt, x, false)?;
                self.depth += 1;
                let b = self.visit(rt, y, false);
                self.depth -= 1;
                let b = b?;
                if ty.borrow().same(x) && b.borrow().same(y) {
                    drop((ty, b));
                    e.to_owned()
                } else {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    mk_binding(rt, LAM, n, ty, b, bi)?
                }
            }
            ExprView::ForallE(v) => {
                let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                let ty = self.visit(rt, x, false)?;
                self.depth += 1;
                let b = self.visit(rt, y, false);
                self.depth -= 1;
                let b = b?;
                if ty.borrow().same(x) && b.borrow().same(y) {
                    drop((ty, b));
                    e.to_owned()
                } else {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    mk_binding(rt, FORALL, n, ty, b, bi)?
                }
            }
            ExprView::LetE(v) => {
                let (x, y, z) = (v.type_(rt)?, v.value(rt)?, v.body(rt)?);
                let ty = self.visit(rt, x, false)?;
                let val = self.visit(rt, y, false)?;
                self.depth += 1;
                let b = self.visit(rt, z, false);
                self.depth -= 1;
                let b = b?;
                if ty.borrow().same(x) && val.borrow().same(y) && b.borrow().same(z) {
                    drop((ty, val, b));
                    e.to_owned()
                } else {
                    let n = v.decl_name(rt)?.to_owned();
                    let nd = v.nondep(rt)?;
                    mk_let(rt, n, ty, val, b, nd)?
                }
            }
            ExprView::Mdata(v) => {
                let old = v.expr(rt)?;
                let x = self.visit(rt, old, false)?;
                if x.borrow().same(old) {
                    drop(x);
                    e.to_owned()
                } else {
                    let d = v.data(rt)?.to_owned();
                    mk_mdata(rt, d, x)?
                }
            }
            ExprView::Proj(v) => {
                let old = v.struct_(rt)?;
                let x = self.visit(rt, old, false)?;
                if x.borrow().same(old) {
                    drop(x);
                    e.to_owned()
                } else {
                    let s = v.type_name(rt)?.to_owned();
                    let i = v.idx(rt)?.to_owned();
                    mk_proj(rt, s, i, x)?
                }
            }
            _ => e.to_owned(),
        };
        let r = if shared {
            self.cache.insert(e, self.depth, r, self.result_scope)
        } else {
            r
        };
        self.result_scope = saved_result_scope.max(self.result_scope);
        Ok(r)
    }
}


/// The index of a loose bound variable, `None` for another term or an index beyond `u32`.
fn bvar_index<C: Core>(rt: &mut Rt<H<C>>, m: E) -> R<Option<u32>> {
    Ok(match m.view(rt)? {
        ExprView::Bvar(v) => v.de_bruijn_index(rt)?.to_machine(),
        _ => None,
    })
}

/// `liftLooseBVars e s d`: loose bound variables `≥ s` raised by `d`.
pub fn lift<C: Core>(rt: &mut Rt<H<C>>, e: E, s: u32, d: u32) -> R<Obj<lean::Expr>> {
    if d == 0 || s >= range(rt, e)? {
        return Ok(e.to_owned());
    }
    replace_pruned(rt, e, |rt, m, off| Ok(match s.checked_add(off) { Some(s1) => s1 >= range(rt, m)?, None => true }), &mut |rt, m, _off| {
        if let Some(i) = bvar_index(rt, m)? {
            let index = i.checked_add(d).ok_or_else(|| Trap("too many bound variables".into()))?;
            return Ok(Step::Replace(mk_bvar(rt, index as usize)?));
        }
        Ok(Step::Recurse)
    })
}

/// `lowerLooseBVars e s d`: loose bound variables `≥ s` lowered by `d`.
pub fn lower<C: Core>(rt: &mut Rt<H<C>>, e: E, s: u32, d: u32) -> R<Obj<lean::Expr>> {
    if d == 0 || d > s || s >= range(rt, e)? {
        return Ok(e.to_owned());
    }
    replace_pruned(rt, e, |rt, m, off| Ok(match s.checked_add(off) { Some(s1) => s1 >= range(rt, m)?, None => true }), &mut |rt, m, _off| {
        if let Some(i) = bvar_index(rt, m)? {
            return Ok(Step::Replace(mk_bvar(rt, (i - d) as usize)?));
        }
        Ok(Step::Recurse)
    })
}

#[inline(always)]
fn expr_lbr<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<u32> {
    if !e.is_external() {
        let raw = e.erase();
        Ok((raw.scalar_field::<u64>(raw.num_objs(), 0) >> 44) as u32)
    } else {
        range(rt, e)
    }
}

/// Instantiate index `i` at or above the first substituted variable `s1`,
/// lifting the argument over the `off` binders crossed during traversal.
#[inline]
pub(super) fn instantiate_bvar<C: Core>(rt: &mut Rt<H<C>>, i: u32, s1: u32, off: u32, subst: &[E], rev: bool) -> R<Obj<lean::Expr>> {
    let k = (i - s1) as usize;
    let n = subst.len();
    if k >= n {
        return mk_bvar(rt, i as usize - n);
    }
    let v = subst[if rev { n - 1 - k } else { k }];
    if off == 0 { Ok(v.to_owned()) } else { lift(rt, v, 0, off) }
}

/// `instantiate e s subst`: a loose bound variable `s + i` becomes `subst[i]` (or `subst[n - 1 - i]` when
/// `rev`), lifted under binders; those beyond are lowered by `n`.
pub fn instantiate<C: Core>(rt: &mut Rt<H<C>>, e: E, s: u32, subst: &[E], rev: bool) -> R<Obj<lean::Expr>> {
    let n = subst.len();
    if n == 0 || s >= expr_lbr(rt, e)? {
        return Ok(e.to_owned());
    }
    let mut cache: FxHashMap<(usize, u32), Option<Obj<lean::Expr>>> = FxHashMap::default();
    Ok(instantiate_go(rt, e, s, 0, subst, rev, &mut cache, true)?.unwrap_or_else(|| e.to_owned()))
}

fn instantiate_go<C: Core>(
    rt: &mut Rt<H<C>>, e: E, s: u32, off: u32, subst: &[E], rev: bool,
    cache: &mut FxHashMap<(usize, u32), Option<Obj<lean::Expr>>>, root: bool,
) -> R<Option<Obj<lean::Expr>>> {
    let Some(s1) = s.checked_add(off) else { return Ok(None) };
    let er = e.erase();
    if !er.is_external() {
        let lbr = (er.scalar_field::<u64>(er.num_objs(), 0) >> 44) as u32;
        if s1 >= lbr {
            return Ok(None);
        }
        match e.view(rt)? {
            ExprView::Bvar(v) => {
                if let Some(i) = v.de_bruijn_index(rt)?.to_machine::<u32>() && i >= s1 {
                    return Ok(Some(instantiate_bvar(rt, i, s1, off, subst, rev)?));
                }
                return Ok(None);
            }
            view => {
                let shared = !root && e.is_shared();
                let key = (e.addr(), off);
                if shared && !cache.is_empty() && let Some(r) = cache.get(&key) {
                    return Ok(r.clone());
                }
                let r = match view {
                    ExprView::App(v) => {
                        let (x, y) = (v.fn_(rt)?, v.arg(rt)?);
                        let a = instantiate_go(rt, x, s, off, subst, rev, cache, false)?;
                        let b = instantiate_go(rt, y, s, off, subst, rev, cache, false)?;
                        match (a, b) {
                            (None, None) => None,
                            (a, b) => Some(mk_app(rt, a.unwrap_or_else(|| x.to_owned()), b.unwrap_or_else(|| y.to_owned()))?),
                        }
                    }
                    ExprView::Lam(v) => {
                        let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                        let ty = instantiate_go(rt, x, s, off, subst, rev, cache, false)?;
                        let b = instantiate_go(rt, y, s, off + 1, subst, rev, cache, false)?;
                        match (ty, b) {
                            (None, None) => None,
                            (ty, b) => {
                                let n = v.binder_name(rt)?.to_owned();
                                let bi = v.binder_info(rt)?;
                                Some(mk_binding(rt, LAM, n, ty.unwrap_or_else(|| x.to_owned()), b.unwrap_or_else(|| y.to_owned()), bi)?)
                            }
                        }
                    }
                    ExprView::ForallE(v) => {
                        let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                        let ty = instantiate_go(rt, x, s, off, subst, rev, cache, false)?;
                        let b = instantiate_go(rt, y, s, off + 1, subst, rev, cache, false)?;
                        match (ty, b) {
                            (None, None) => None,
                            (ty, b) => {
                                let n = v.binder_name(rt)?.to_owned();
                                let bi = v.binder_info(rt)?;
                                Some(mk_binding(rt, FORALL, n, ty.unwrap_or_else(|| x.to_owned()), b.unwrap_or_else(|| y.to_owned()), bi)?)
                            }
                        }
                    }
                    ExprView::LetE(v) => {
                        let (x, y, z) = (v.type_(rt)?, v.value(rt)?, v.body(rt)?);
                        let ty = instantiate_go(rt, x, s, off, subst, rev, cache, false)?;
                        let val = instantiate_go(rt, y, s, off, subst, rev, cache, false)?;
                        let b = instantiate_go(rt, z, s, off + 1, subst, rev, cache, false)?;
                        match (ty, val, b) {
                            (None, None, None) => None,
                            (ty, val, b) => {
                                let n = v.decl_name(rt)?.to_owned();
                                let nd = v.nondep(rt)?;
                                Some(mk_let(rt, n, ty.unwrap_or_else(|| x.to_owned()), val.unwrap_or_else(|| y.to_owned()), b.unwrap_or_else(|| z.to_owned()), nd)?)
                            }
                        }
                    }
                    ExprView::Mdata(v) => {
                        let old = v.expr(rt)?;
                        match instantiate_go(rt, old, s, off, subst, rev, cache, false)? {
                            None => None,
                            Some(x) => {
                                let d = v.data(rt)?.to_owned();
                                Some(mk_mdata(rt, d, x)?)
                            }
                        }
                    }
                    ExprView::Proj(v) => {
                        let old = v.struct_(rt)?;
                        match instantiate_go(rt, old, s, off, subst, rev, cache, false)? {
                            None => None,
                            Some(x) => {
                                let sn = v.type_name(rt)?.to_owned();
                                let i = v.idx(rt)?.to_owned();
                                Some(mk_proj(rt, sn, i, x)?)
                            }
                        }
                    }
                    _ => return Ok(None),
                };
                if shared {
                    cache.insert(key, r.clone());
                }
                return Ok(r);
            }
        }
    }
    if s1 >= range(rt, e)? {
        return Ok(None);
    }
    let shared = !root && e.is_shared();
    let key = (e.addr(), off);
    if shared && !cache.is_empty() && let Some(r) = cache.get(&key) {
        return Ok(r.clone());
    }
    let r = match e.view(rt)? {
        ExprView::Bvar(v) => {
            if let Some(i) = v.de_bruijn_index(rt)?.to_machine::<u32>() && i >= s1 {
                Some(instantiate_bvar(rt, i, s1, off, subst, rev)?)
            } else {
                return Ok(None);
            }
        }
        ExprView::App(v) => {
            let (x, y) = (v.fn_(rt)?, v.arg(rt)?);
            let a = instantiate_go(rt, x, s, off, subst, rev, cache, false)?;
            let b = instantiate_go(rt, y, s, off, subst, rev, cache, false)?;
            match (a, b) {
                (None, None) => None,
                (a, b) => Some(mk_app(rt, a.unwrap_or_else(|| x.to_owned()), b.unwrap_or_else(|| y.to_owned()))?),
            }
        }
        ExprView::Lam(v) => {
            let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
            let ty = instantiate_go(rt, x, s, off, subst, rev, cache, false)?;
            let b = instantiate_go(rt, y, s, off + 1, subst, rev, cache, false)?;
            match (ty, b) {
                (None, None) => None,
                (ty, b) => {
                    let name = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    Some(mk_binding(rt, LAM, name, ty.unwrap_or_else(|| x.to_owned()), b.unwrap_or_else(|| y.to_owned()), bi)?)
                }
            }
        }
        ExprView::ForallE(v) => {
            let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
            let ty = instantiate_go(rt, x, s, off, subst, rev, cache, false)?;
            let b = instantiate_go(rt, y, s, off + 1, subst, rev, cache, false)?;
            match (ty, b) {
                (None, None) => None,
                (ty, b) => {
                    let name = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    Some(mk_binding(rt, FORALL, name, ty.unwrap_or_else(|| x.to_owned()), b.unwrap_or_else(|| y.to_owned()), bi)?)
                }
            }
        }
        ExprView::LetE(v) => {
            let (x, y, z) = (v.type_(rt)?, v.value(rt)?, v.body(rt)?);
            let ty = instantiate_go(rt, x, s, off, subst, rev, cache, false)?;
            let val = instantiate_go(rt, y, s, off, subst, rev, cache, false)?;
            let b = instantiate_go(rt, z, s, off + 1, subst, rev, cache, false)?;
            match (ty, val, b) {
                (None, None, None) => None,
                (ty, val, b) => {
                    let name = v.decl_name(rt)?.to_owned();
                    let nd = v.nondep(rt)?;
                    Some(mk_let(rt, name, ty.unwrap_or_else(|| x.to_owned()), val.unwrap_or_else(|| y.to_owned()), b.unwrap_or_else(|| z.to_owned()), nd)?)
                }
            }
        }
        ExprView::Mdata(v) => {
            let old = v.expr(rt)?;
            match instantiate_go(rt, old, s, off, subst, rev, cache, false)? {
                None => None,
                Some(x) => {
                    let d = v.data(rt)?.to_owned();
                    Some(mk_mdata(rt, d, x)?)
                }
            }
        }
        ExprView::Proj(v) => {
            let old = v.struct_(rt)?;
            match instantiate_go(rt, old, s, off, subst, rev, cache, false)? {
                None => None,
                Some(x) => {
                    let sn = v.type_name(rt)?.to_owned();
                    let i = v.idx(rt)?.to_owned();
                    Some(mk_proj(rt, sn, i, x)?)
                }
            }
        }
        _ => return Ok(None),
    };
    if shared {
        cache.insert(key, r.clone());
    }
    Ok(r)
}

/// `hasLooseBVar e i`.
pub fn has_loose_bvar<C: Core>(rt: &mut Rt<H<C>>, e: E, i: u32) -> R<bool> {
    if i >= range(rt, e)? { return Ok(false); }
    let mut seen = rustc_hash::FxHashSet::default();
    let mut todo = vec![(e, 0u32)];
    while let Some((m, off)) = todo.pop() {
        let Some(target) = i.checked_add(off) else { continue };
        if !seen.insert((m.addr(), off)) || target >= range(rt, m)? {
            continue;
        }
        match m.view(rt)? {
            ExprView::Bvar(v) => if v.de_bruijn_index(rt)?.to_machine() == Some(target) { return Ok(true); },
            ExprView::App(v) => { let x = v.fn_(rt)?; let y = v.arg(rt)?; todo.extend([(x, off), (y, off)]) },
            ExprView::Lam(v) => { let x = v.binder_type(rt)?; let y = v.body(rt)?; todo.extend([(x, off), (y, off + 1)]) },
            ExprView::ForallE(v) => { let x = v.binder_type(rt)?; let y = v.body(rt)?; todo.extend([(x, off), (y, off + 1)]) },
            ExprView::LetE(v) => { let x = v.type_(rt)?; let y = v.value(rt)?; let z = v.body(rt)?; todo.extend([(x, off), (y, off), (z, off + 1)]) },
            ExprView::Mdata(v) => { let x = v.expr(rt)?; todo.push((x, off)) },
            ExprView::Proj(v) => { let x = v.struct_(rt)?; todo.push((x, off)) },
            _ => {}
        }
    }
    Ok(false)
}

/// `replaceImpl f? e` on Lean objects: `f?` (a Lean closure) gives replacements, top-down.
pub fn replace_with<C: Core>(rt: &mut Rt<H<C>>, e: E, f: Ref) -> R<Obj<lean::Expr>> {
    replace(rt, e, &mut |rt, m, _| {
        let r = rt.apply_obj::<Obj<Opt<lean::Expr>>>(f.to_owned(), [m.to_owned().erase()])?;
        Ok(match r.borrow().get() {
            Some(v) => Step::Replace(v.to_owned()),
            None => Step::Recurse,
        })
    })
}

/// Compressed assignments collected while instantiating metavariables against a Lean `MetavarContext`.
#[derive(Default)]
pub(super) struct Compressed {
    pub(super) exprs: Vec<(Obj<lean::Name>, Obj<lean::Expr>)>,
    pub(super) levels: Vec<(Obj<lean::Name>, Obj<lean::Level>)>,
    /// Engine expression metavariables whose pre-call native compression needs syncing into `mctx`
    /// (values are read from `rt.elab().m.assignment(j)` after instantiation so same-call
    /// compressions are never overwritten or rolled back).
    pub(super) prior_expr_mvars: Vec<u32>,
    /// Engine universe metavariables whose pre-call native compression needs syncing into `mctx`.
    pub(super) prior_level_mvars: Vec<u32>,
}

impl Compressed {
    pub(super) fn is_empty(&self) -> bool {
        self.exprs.is_empty()
            && self.levels.is_empty()
            && self.prior_expr_mvars.is_empty()
            && self.prior_level_mvars.is_empty()
    }
}

/// `instantiateMVars e` under Lean's metavariable context `mctx`, which assigns metavariables the engine leaves
/// unassigned (values with locals it does not know): the engine's instantiation, then each application of a
/// metavariable `mctx` assigns replaced by its value applied to the arguments (beta-reduced), and of a delayed-assigned
/// one whose pending metavariable is assigned by that value with its locals the arguments, as Lean's
/// `instantiateMVars` does.
pub fn instantiate_mvars_in<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, e: E) -> R<Obj<lean::Expr>> {
    let lean_first = rt.host.hs.lean_assigned_values;
    instantiate_live_mvars_mode(rt, mctx, e, lean_first, false, None)
}

/// Read a materialized context directly. Its names and bindings describe the saved state even if
/// a later engine operation has translated some of the same names into native metavariables.
pub(super) fn instantiate_frozen_mvars<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, e: E) -> R<Obj<lean::Expr>> {
    let flags = expr_flags(rt, e)?;
    if (flags >> 41) & 3 == 0 {
        return Ok(e.to_owned());
    }
    if let Some(mut done) = rt.host.frozen_mctxs.take_inst_cache(mctx) {
        if let Some((_, r)) = done.terms.get(&e.addr()) {
            let r = r.clone();
            rt.host.frozen_mctxs.put_inst_cache(mctx, done);
            return Ok(r);
        }
        let res = inst_assign_go(rt, mctx, e, &mut done, false, true);
        rt.host.frozen_mctxs.put_inst_cache(mctx, done);
        return res;
    }
    let mut done = Instantiated::default();
    inst_assign_go(rt, mctx, e, &mut done, false, true)
}

pub(super) use levels::{instantiate_frozen_level, instantiate_frozen_level_compress};

/// What one instantiation has made of the terms it instantiated (Lean's `instantiateMVars` cache): by each term's
/// address, the term itself (held, so that the address stays its own) and its instantiation; and of each delayed
/// assignment's pending metavariable, by the assignment's (plus its abstracted body once computed). An assigned
/// metavariable's value, the arguments it is applied to and a delayed assignment's pending value are instantiated
/// once however often they occur.
#[derive(Default)]
pub(super) struct Instantiated {
    terms: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>)>,
    pending: FxHashMap<usize, (Obj<lean::DelayedMetavarAssignment>, Obj<lean::Expr>, Option<Obj<lean::Expr>>)>,
}

impl Instantiated {
    pub(super) fn len(&self) -> usize {
        self.terms.len() + self.pending.len()
    }
}

/// Cross-call instantiation cache for the active non-frozen `MetavarContext`.
const LIVE_INST_CACHE_CAP: usize = 4_096;

#[derive(Clone, PartialEq, Eq)]
struct LiveFullKey {
    state_id: u64,
    assign_rev: u64,
    delayed_wb_epoch: u64,
    undo_epoch: u64,
    num_mvars: usize,
    num_lmvars: usize,
    fvar_map_gen: u64,
    alts_generation: u64,
    fvar_of_len: usize,
    lean_first: bool,
    require_pointer_identity: bool,
    record_compress: bool,
    context_swap_gen: u64,
}

pub(super) struct LiveInstCache {
    e_assign: Obj,
    d_assign: Obj,
    l_assign: Obj,
    e_assign_empty: bool,
    d_assign_empty: bool,
    l_assign_empty: bool,
    full_key: LiveFullKey,
    full_renames: super::handles::Renames,
    generated_mvar_gen: u64,
    has_unbound_lean_mvar: bool,
    pass1: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>, bool)>,
    root_results: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>)>,
    coverage: CoverageMemo,
}

impl LiveInstCache {
    fn new(
        mctx: Ref<lean::MetavarContext>,
        renames: super::handles::Renames,
        full_key: LiveFullKey,
        generated_mvar_gen: u64,
    ) -> Self {
        let e_assign_empty = super::phm::phm_empty(mctx.e_assignment());
        let d_assign_empty = super::phm::phm_empty(mctx.d_assignment());
        let l_assign_empty = super::phm::phm_empty(mctx.l_assignment());
        Self {
            e_assign: mctx.e_assignment().erase().to_owned(),
            d_assign: mctx.d_assignment().erase().to_owned(),
            l_assign: mctx.l_assignment().erase().to_owned(),
            e_assign_empty,
            d_assign_empty,
            l_assign_empty,
            full_key,
            full_renames: renames,
            generated_mvar_gen,
            has_unbound_lean_mvar: false,
            pass1: FxHashMap::default(),
            root_results: FxHashMap::default(),
            coverage: CoverageMemo::default(),
        }
    }

    fn clear_entries(&mut self) {
        self.pass1.clear();
        self.root_results.clear();
        self.coverage.clear();
        self.has_unbound_lean_mvar = false;
    }

    fn refresh(
        &mut self,
        mctx: Ref<lean::MetavarContext>,
        renames: super::handles::Renames,
        full_key: LiveFullKey,
        generated_mvar_gen: u64,
    ) {
        let ea = mctx.e_assignment().erase();
        let da = mctx.d_assignment().erase();
        let la = mctx.l_assignment().erase();
        let lean_same = self.e_assign.borrow().same(ea)
            && self.d_assign.borrow().same(da)
            && self.l_assign.borrow().same(la);
        let mut cleared = false;
        if !lean_same {
            self.e_assign = ea.to_owned();
            self.d_assign = da.to_owned();
            self.l_assign = la.to_owned();
            self.e_assign_empty = super::phm::phm_empty(mctx.e_assignment());
            self.d_assign_empty = super::phm::phm_empty(mctx.d_assignment());
            self.l_assign_empty = super::phm::phm_empty(mctx.l_assignment());
            self.clear_entries();
            cleared = true;
        }
        if self.full_key != full_key || !self.full_renames.same(&renames) {
            self.full_key = full_key;
            self.full_renames = renames;
            if !cleared {
                self.clear_entries();
                cleared = true;
            }
        }
        if self.generated_mvar_gen != generated_mvar_gen {
            // `native_covers_mctx` probes generated `_leap_mvar.<id>` / `_leap_lmvar.<id>` names in
            // `mctx` even before `mvar_name`/`lmvar_name` mints them, and colliding overwrites bump
            // `context_swap_gen`. So minting a new generated name can only change cached entries
            // when a cached Lean-walked expression referenced an unbound Lean mvar name.
            if !cleared && self.has_unbound_lean_mvar {
                self.clear_entries();
            }
            self.generated_mvar_gen = generated_mvar_gen;
        }
        if self.pass1.len() >= LIVE_INST_CACHE_CAP {
            self.pass1.clear();
        }
        if self.root_results.len() >= LIVE_INST_CACHE_CAP {
            self.root_results.clear();
        }
    }
}

fn live_full_key<C: Core>(
    rt: &mut Rt<H<C>>,
    lean_first: bool,
    require_pointer_identity: bool,
    record_compress: bool,
) -> LiveFullKey {
    let fvar_map_gen = rt.host.hs.fvar_map_gen();
    let alts_generation = rt.host.hs.alts_generation();
    let fvar_of_len = rt.host.hs.fvar_of.len();
    let context_swap_gen = rt.host.hs.context_swap_gen();
    let m = &rt.elab().m;
    LiveFullKey {
        state_id: m.state_id(),
        assign_rev: m.assignment_revision(),
        delayed_wb_epoch: m.delayed_wb_epoch(),
        undo_epoch: m.undo_epoch(),
        num_mvars: m.num_mvars(),
        num_lmvars: m.num_lmvars(),
        fvar_map_gen,
        alts_generation,
        fvar_of_len,
        lean_first,
        require_pointer_identity,
        record_compress,
        context_swap_gen,
    }
}

/// Small LRU instantiation cache for unsynced `MetavarContext` queries (`instantiateExprMVarsImp`).
const DIRECT_INST_SLOTS: usize = 8;
const DIRECT_INST_SLOT_CAP: usize = 2_048;

struct DirectInstSlot {
    decls: Obj,
    l_decls: Obj,
    e_assign: Obj,
    d_assign: Obj,
    l_assign: Obj,
    e_assign_empty: bool,
    d_assign_empty: bool,
    l_assign_empty: bool,
    pass1: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>, bool)>,
    root_results: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>, Option<Obj<lean::MetavarContext>>)>,
}

impl DirectInstSlot {
    fn new(mctx: Ref<lean::MetavarContext>) -> Self {
        Self {
            decls: mctx.decls().erase().to_owned(),
            l_decls: mctx.l_decls().erase().to_owned(),
            e_assign: mctx.e_assignment().erase().to_owned(),
            d_assign: mctx.d_assignment().erase().to_owned(),
            l_assign: mctx.l_assignment().erase().to_owned(),
            e_assign_empty: super::phm::phm_empty(mctx.e_assignment()),
            d_assign_empty: super::phm::phm_empty(mctx.d_assignment()),
            l_assign_empty: super::phm::phm_empty(mctx.l_assignment()),
            pass1: FxHashMap::default(),
            root_results: FxHashMap::default(),
        }
    }

    #[inline]
    fn matches(&self, mctx: Ref<lean::MetavarContext>) -> bool {
        self.decls.borrow().same(mctx.decls().erase())
            && self.l_decls.borrow().same(mctx.l_decls().erase())
            && self.e_assign.borrow().same(mctx.e_assignment().erase())
            && self.d_assign.borrow().same(mctx.d_assignment().erase())
            && self.l_assign.borrow().same(mctx.l_assignment().erase())
    }
}

#[derive(Default)]
pub(super) struct DirectInstCache {
    slots: Vec<DirectInstSlot>,
}

impl DirectInstCache {
    pub(super) fn clear(&mut self) {
        self.slots.clear();
    }

    fn take_slot(&mut self, mctx: Ref<lean::MetavarContext>) -> DirectInstSlot {
        if let Some(pos) = self.slots.iter().position(|s| s.matches(mctx)) {
            self.slots.remove(pos)
        } else {
            if self.slots.len() >= DIRECT_INST_SLOTS {
                self.slots.remove(0);
            }
            DirectInstSlot::new(mctx)
        }
    }

    fn put_slot(&mut self, mut slot: DirectInstSlot) {
        if slot.pass1.len() >= DIRECT_INST_SLOT_CAP {
            slot.pass1.clear();
        }
        if slot.root_results.len() >= DIRECT_INST_SLOT_CAP {
            slot.root_results.clear();
        }
        if self.slots.len() >= DIRECT_INST_SLOTS {
            self.slots.remove(0);
        }
        self.slots.push(slot);
    }
}

/// Pure Lean-side two-pass `instantiateExprMVarsImp` against an unsynced `MetavarContext` `mctx`.
///
/// Soundness invariant (maintained by `state::write_back_go`): every metavariable declared in a
/// `MetavarContext` Lean holds (`mctx.decls` / `mctx.l_decls`) has its assignment exported into
/// `mctx`'s assignment maps (`e_assignment`, `d_assignment`, `l_assignment`); only undeclared
/// native metavariables can hold unexported assignments in `rt.elab().m`. If any reachable
/// unassigned metavariable (or delayed pending metavariable) is absent from `mctx.decls` /
/// `mctx.l_decls`, `needs_sync` triggers fallback to `state::sync`.
///
/// Path-compressed assignments discovered while walking `e` are written back into the returned
/// `MetavarContext` via `state::compress_unsynced` (matching stock `instantiateExprMVarsImp`).
/// When `mctx` is tracked in `rt.host.sync`, `compress_unsynced` records a `CompressedAlias` so
/// a subsequent `state::sync` on the returned context restores the tracked version (including any
/// unexported native state) and replays the compressed reassignments without rolling back now.
pub(super) fn instantiate_unsynced_mvars<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    e: E,
) -> R<Option<(Obj<lean::MetavarContext>, Obj<lean::Expr>)>> {
    if (expr_flags(rt, e)? >> 41) & 3 == 0 {
        return Ok(Some((mctx.to_owned(), e.to_owned())));
    }
    let mut slot = rt.host.direct_inst_cache.take_slot(mctx);
    if let Some((_, r, cached_mctx)) = slot.root_results.get(&e.addr()) {
        let alias_ok = match cached_mctx {
            None => true,
            Some(om) => !rt.host.sync.tracks_or_aliased(mctx.addr())
                || rt.host.sync.tracks_or_aliased(om.borrow().addr()),
        };
        if alias_ok {
            let r = r.clone();
            let out_mctx = cached_mctx.as_ref().map_or_else(|| mctx.to_owned(), Clone::clone);
            rt.host.direct_inst_cache.put_slot(slot);
            return Ok(Some((out_mctx, r)));
        }
    }
    let mut needs_sync = false;
    let mut comp = Compressed::default();
    let res = (|| -> R<Obj<lean::Expr>> {
        let mut p1 = Pass1Ctx {
            mctx: Some(mctx),
            e_assign_empty: slot.e_assign_empty,
            d_assign_empty: slot.d_assign_empty,
            l_assign_empty: slot.l_assign_empty,
            lean_only: true,
            needs_sync: false,
            lean_first: true,
            require_pointer_identity: false,
            cache: &mut slot.pass1,
            coverage: None,
            has_unbound_lean_mvar: None,
            visiting_lean: Default::default(),
            compressed: Some(&mut comp),
        };
        let (e1, has_del) = pass1_direct(rt, e, &mut p1, false, true)?;
        let out = if !has_del || p1.needs_sync {
            e1
        } else {
            let mut p2 = LeanDelayedPass2::new(&mut p1);
            p2.visit(rt, e1.borrow(), false)?
        };
        needs_sync = p1.needs_sync;
        Ok(out)
    })();
    let out = match res {
        Ok(out) => out,
        Err(err) => {
            slot.pass1.clear();
            rt.host.direct_inst_cache.put_slot(slot);
            return Err(err);
        }
    };
    if needs_sync {
        // Partial pass1 entries may have skipped an unexported native assignment; discard them.
        slot.pass1.clear();
        rt.host.direct_inst_cache.put_slot(slot);
        return Ok(None);
    }
    if !comp.is_empty() {
        // Subterms cached in `slot.pass1` during a compressing walk would skip re-recording
        // compressions if reused by a different root on the original uncompressed `mctx`.
        slot.pass1.clear();
        let out_mctx = super::state::compress_unsynced(rt, mctx, comp);
        slot.root_results.insert(e.addr(), (e.to_owned(), out.clone(), Some(out_mctx.clone())));
        rt.host.direct_inst_cache.put_slot(slot);
        return Ok(Some((out_mctx, out)));
    }
    slot.root_results.insert(e.addr(), (e.to_owned(), out.clone(), None));
    rt.host.direct_inst_cache.put_slot(slot);
    Ok(Some((mctx.to_owned(), out)))
}

/// Drain `todo_levels` and `todo_lean_levels`, collecting any universe metavariables already
/// path-compressed natively (`is_reassigned_lmvar`) whose `mctx.l_assignment` entry still holds
/// an older uncompressed level, instantiating any engine-bound metavariables found along those
/// stale chains (so the trail carries their compressions too), and recording prior IDs in `out`.
fn drain_prior_level_compressions<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<'_, lean::MetavarContext>,
    todo_levels: &mut smallvec::SmallVec<[(crate::level::Level, bool); 8]>,
    todo_lean_levels: &mut smallvec::SmallVec<[(Obj<lean::Level>, bool); 8]>,
    seen_native: &mut FxHashMap<crate::level::Level, bool>,
    seen_lean: &mut FxHashMap<usize, bool>,
    seen_lmvar: &mut FxHashMap<u32, bool>,
    out: &mut Vec<u32>,
) -> R<()> {
    use crate::level::LNode;
    loop {
        if let Some((u, on_stale)) = todo_levels.pop() {
            if !rt.elab().m.st_ref().lv.has_mvar(u)
                || seen_native.get(&u).is_some_and(|&was_stale| was_stale || !on_stale)
            {
                continue;
            }
            seen_native.insert(u, on_stale);
            match rt.elab().m.st_ref().lv.get(u) {
                LNode::MVar(mid) => {
                    if seen_lmvar.get(&mid).is_some_and(|&was_stale| was_stale || !on_stale) {
                        continue;
                    }
                    seen_lmvar.insert(mid, on_stale);
                    if let Some(mut lv_nat) = rt.elab().m.lassignment(mid) {
                        if on_stale && rt.elab().m.st_ref().lv.has_mvar(lv_nat) {
                            let u_mv = rt.elab().m.st().lv.mvar(mid);
                            let _ = rt.elab().m.instantiate_level(u_mv);
                            lv_nat = rt.elab().m.lassignment(mid).unwrap();
                        }
                        if rt.elab().m.is_reassigned_lmvar(mid)
                            && let Some(v_mctx) = phm_lmvar_value(&rt.host.hs, mctx.l_assignment(), mid).map(Ref::to_owned)
                            && constructors::level_bits(rt, v_mctx.borrow())? & (1 << 32) != 0
                            && super::handles::known_level(&mut rt.host, v_mctx.borrow().erase())? != Some(lv_nat)
                            && super::handles::to_level(&mut rt.host, v_mctx.borrow().erase())? != lv_nat
                        {
                            todo_lean_levels.push((v_mctx, true));
                            out.push(mid);
                        }
                        if rt.elab().m.st_ref().lv.has_mvar(lv_nat) {
                            todo_levels.push((lv_nat, on_stale));
                        }
                    }
                }
                LNode::Succ(a) => todo_levels.push((a, on_stale)),
                LNode::Max(a, b) | LNode::IMax(a, b) => {
                    todo_levels.push((b, on_stale));
                    todo_levels.push((a, on_stale));
                }
                LNode::Zero | LNode::Param(_) => {}
            }
            continue;
        }
        let Some((ul, on_stale)) = todo_lean_levels.pop() else { break };
        let er = ul.borrow().erase();
        if let Some((kf, _)) = er.external_word() && kf & 0xff == super::handles::K_LEVEL {
            todo_levels.push((crate::level::Level((kf >> 32) as u32), on_stale));
            continue;
        }
        if constructors::level_bits(rt, ul.borrow())? & (1 << 32) == 0
            || seen_lean.get(&er.addr()).is_some_and(|&was_stale| was_stale || !on_stale)
        {
            continue;
        }
        seen_lean.insert(er.addr(), on_stale);
        match ul.borrow().view(rt)? {
            lean::LevelView::Mvar(v) => {
                let id = v.field0(rt)?;
                if let Some(&mid) = rt.host.hs.lmvar_bindings().get(&lean_rt::name::NameRef(id)) {
                    let lv = rt.elab().m.st().lv.mvar(mid);
                    todo_levels.push((lv, on_stale));
                } else if let Some(v_mctx) = super::phm::id_value(mctx.l_assignment(), id) {
                    todo_lean_levels.push((v_mctx.to_owned(), on_stale));
                }
            }
            lean::LevelView::Succ(v) => todo_lean_levels.push((v.field0(rt)?.to_owned(), on_stale)),
            lean::LevelView::Max(v) => {
                todo_lean_levels.push((v.field1(rt)?.to_owned(), on_stale));
                todo_lean_levels.push((v.field0(rt)?.to_owned(), on_stale));
            }
            lean::LevelView::Imax(v) => {
                todo_lean_levels.push((v.field1(rt)?.to_owned(), on_stale));
                todo_lean_levels.push((v.field0(rt)?.to_owned(), on_stale));
            }
            lean::LevelView::Zero | lean::LevelView::Param(_) => {}
        }
    }
    Ok(())
}

/// Collect universe metavariables reachable from `root` that the engine already path-compressed
/// before this `instantiateLevelMVarsImp` call, while `mctx.l_assignment` still holds an older
/// uncompressed level (instantiating any stale-chain members the main call skipped).
pub(super) fn collect_prior_level_compressions<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<'_, lean::MetavarContext>,
    root: Ref<'_, lean::Level>,
    out: &mut Vec<u32>,
) -> R<()> {
    if super::phm::phm_empty(mctx.l_assignment()) {
        return Ok(());
    }
    let er = root.erase();
    if let Some((kf, _)) = er.external_word() && kf & 0xff == super::handles::K_LEVEL {
        if !rt.elab().m.st_ref().lv.has_mvar(crate::level::Level((kf >> 32) as u32)) {
            return Ok(());
        }
    } else if constructors::level_bits(rt, root)? & (1 << 32) == 0 {
        return Ok(());
    }
    let mut todo_levels = smallvec::SmallVec::new();
    let mut todo_lean_levels = smallvec::smallvec![(root.to_owned(), false)];
    let mut seen_native = FxHashMap::default();
    let mut seen_lean = FxHashMap::default();
    let mut seen_lmvar = FxHashMap::default();
    drain_prior_level_compressions(
        rt, mctx, &mut todo_levels, &mut todo_lean_levels,
        &mut seen_native, &mut seen_lean, &mut seen_lmvar, out,
    )
}

/// Collect expression and universe metavariables reachable from `root` that the engine already
/// path-compressed before this `instantiateExprMVarsImp` call, while `mctx` still holds older
/// uncompressed entries (instantiating any engine-bound members along stale pre-compression chains
/// that the main call skipped, and recording prior IDs so `record_compression` reads post-call values).
pub(super) fn collect_prior_expr_compressions<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<'_, lean::MetavarContext>,
    root: E,
    had_prior_e: bool,
    had_prior_l: bool,
    comp: &mut Compressed,
) -> R<()> {
    let check_e = had_prior_e && !super::phm::phm_empty(mctx.e_assignment());
    let check_l = had_prior_l && !super::phm::phm_empty(mctx.l_assignment());
    if !check_e && !check_l {
        return Ok(());
    }
    let root_er = root.erase();
    if let Some((kf, _)) = root_er.external_word() && kf & 0xff == super::handles::K_EXPR {
        if !rt.elab().m.st_ref().ex.has_any_mvar(crate::expr::Expr((kf >> 32) as u32)) {
            return Ok(());
        }
    } else if (expr_flags(rt, root)? >> 41) & 3 == 0 {
        return Ok(());
    }
    let d_empty = super::phm::phm_empty(mctx.d_assignment());
    let l_nonempty = !super::phm::phm_empty(mctx.l_assignment());
    let mut seen_lean: FxHashMap<usize, bool> = FxHashMap::default();
    let mut seen_native: FxHashMap<crate::expr::Expr, bool> = FxHashMap::default();
    let mut seen_mvar: FxHashMap<u32, bool> = FxHashMap::default();
    let mut todo_lean: smallvec::SmallVec<[(Obj<lean::Expr>, bool); 16]> = smallvec::smallvec![(root.to_owned(), false)];
    let mut todo_native: smallvec::SmallVec<[(crate::expr::Expr, bool); 16]> = smallvec::SmallVec::new();
    let mut todo_levels: smallvec::SmallVec<[(crate::level::Level, bool); 8]> = smallvec::SmallVec::new();
    let mut todo_lean_levels: smallvec::SmallVec<[(Obj<lean::Level>, bool); 8]> = smallvec::SmallVec::new();

    let visit_native_mvar = |rt: &mut Rt<H<C>>,
                                 mid: u32,
                                 on_stale: bool,
                                 seen_mvar: &mut FxHashMap<u32, bool>,
                                 todo_lean: &mut smallvec::SmallVec<[(Obj<lean::Expr>, bool); 16]>,
                                 todo_native: &mut smallvec::SmallVec<[(crate::expr::Expr, bool); 16]>,
                                 comp: &mut Compressed|
     -> R<()> {
        if seen_mvar.get(&mid).is_some_and(|&was_stale| was_stale || !on_stale) {
            return Ok(());
        }
        seen_mvar.insert(mid, on_stale);
        if let Some(mut v_nat) = rt.elab().m.assignment(mid) {
            if on_stale && rt.elab().m.st_ref().ex.has_any_mvar(v_nat) {
                let mvar_expr = rt.elab().m.st().mvar(mid);
                let _ = rt.elab().m.instantiate_mvars(mvar_expr);
                v_nat = rt.elab().m.assignment(mid).unwrap();
            }
            if check_e
                && rt.elab().m.is_reassigned_mvar(mid)
                && let Some(v_mctx) = phm_mvar_value(&rt.host.hs, mctx.e_assignment(), mid).map(Ref::to_owned)
                && (expr_flags(rt, v_mctx.borrow())? >> 41) & 3 != 0
                && known_expr(&mut rt.host, v_mctx.borrow())? != Some(v_nat)
            {
                let v_lean = rt.host.hs.conv_rev_expr(v_nat)
                    .unwrap_or_else(|| super::boundary::lean_expr(&mut rt.host, v_nat));
                if !eq(rt, v_mctx.borrow(), v_lean.borrow(), false)? {
                    todo_lean.push((v_mctx, true));
                    comp.prior_expr_mvars.push(mid);
                }
            }
            if rt.elab().m.st_ref().ex.has_any_mvar(v_nat) {
                todo_native.push((v_nat, on_stale));
            }
        }
        if let Some(pending) = rt.elab().m.delayed(mid).map(|d| d.pending) {
            let p_expr = rt.elab().m.st().mvar(pending);
            todo_native.push((p_expr, on_stale));
        } else if !d_empty
            && let Some(da) = phm_mvar_value(&rt.host.hs, mctx.d_assignment(), mid)
        {
            todo_lean.push((mk_mvar(da.mvar_id_pending().to_owned()), on_stale));
        }
        Ok(())
    };

    loop {
        if let Some((x, on_stale)) = todo_native.pop() {
            if !rt.elab().m.st_ref().ex.has_any_mvar(x)
                || seen_native.get(&x).is_some_and(|&was_stale| was_stale || !on_stale)
            {
                continue;
            }
            seen_native.insert(x, on_stale);
            use crate::expr::E as NE;
            match rt.elab().m.st_ref().get(x) {
                NE::MVar(mid) => {
                    visit_native_mvar(rt, mid, on_stale, &mut seen_mvar, &mut todo_lean, &mut todo_native, comp)?;
                }
                NE::Sort(u) => {
                    if (check_l || (on_stale && l_nonempty)) && rt.elab().m.st_ref().lv.has_mvar(u) {
                        todo_levels.push((u, on_stale));
                    }
                }
                NE::Const(_, us) => {
                    if (check_l || (on_stale && l_nonempty))
                        && rt.elab().m.st_ref().lv.list_flags(us) & crate::level::HAS_MVAR != 0
                    {
                        let lv = &rt.elab().m.st_ref().lv;
                        for &u in lv.list_get(us) {
                            if lv.has_mvar(u) {
                                todo_levels.push((u, on_stale));
                            }
                        }
                    }
                }
                NE::App(f, a) => {
                    todo_native.push((a, on_stale));
                    todo_native.push((f, on_stale));
                }
                NE::Lam(_, _, t, b) | NE::Pi(_, _, t, b) => {
                    todo_native.push((b, on_stale));
                    todo_native.push((t, on_stale));
                }
                NE::Let(_, t, v, b, _) => {
                    todo_native.push((b, on_stale));
                    todo_native.push((v, on_stale));
                    todo_native.push((t, on_stale));
                }
                NE::MData(_, b) | NE::Proj(_, _, b) => {
                    todo_native.push((b, on_stale));
                }
                NE::BVar(_) | NE::FVar(_) | NE::Nat(_) | NE::BigNat(_) | NE::Str(_) => {}
            }
            continue;
        }
        let Some((e, on_stale)) = todo_lean.pop() else { break };
        let er = e.borrow().erase();
        if let Some((kf, _)) = er.external_word() && kf & 0xff == super::handles::K_EXPR {
            todo_native.push((crate::expr::Expr((kf >> 32) as u32), on_stale));
            continue;
        }
        if (expr_flags(rt, e.borrow())? >> 41) & 3 == 0
            || seen_lean.get(&er.addr()).is_some_and(|&was_stale| was_stale || !on_stale)
        {
            continue;
        }
        seen_lean.insert(er.addr(), on_stale);
        match e.borrow().view(rt)? {
            ExprView::Mvar(v) => {
                let name = v.mvar_id(rt)?;
                if let Some(&mid) = rt.host.hs.mvar_bindings().get(&lean_rt::name::NameRef(name)) {
                    visit_native_mvar(rt, mid, on_stale, &mut seen_mvar, &mut todo_lean, &mut todo_native, comp)?;
                } else {
                    if let Some(val) = super::phm::id_value(mctx.e_assignment(), name) {
                        todo_lean.push((val.to_owned(), on_stale));
                    }
                    if !d_empty
                        && let Some(da) = super::phm::id_value(mctx.d_assignment(), name)
                    {
                        todo_lean.push((mk_mvar(da.mvar_id_pending().to_owned()), on_stale));
                    }
                }
            }
            ExprView::Sort(v) => {
                if check_l || (on_stale && l_nonempty) {
                    todo_lean_levels.push((v.u(rt)?.to_owned(), on_stale));
                }
            }
            ExprView::Const(v) => {
                if check_l || (on_stale && l_nonempty) {
                    for u in v.us(rt)?.iter() {
                        todo_lean_levels.push((u.to_owned(), on_stale));
                    }
                }
            }
            ExprView::App(v) => {
                todo_lean.push((v.arg(rt)?.to_owned(), on_stale));
                todo_lean.push((v.fn_(rt)?.to_owned(), on_stale));
            }
            ExprView::Lam(v) => {
                todo_lean.push((v.body(rt)?.to_owned(), on_stale));
                todo_lean.push((v.binder_type(rt)?.to_owned(), on_stale));
            }
            ExprView::ForallE(v) => {
                todo_lean.push((v.body(rt)?.to_owned(), on_stale));
                todo_lean.push((v.binder_type(rt)?.to_owned(), on_stale));
            }
            ExprView::LetE(v) => {
                todo_lean.push((v.body(rt)?.to_owned(), on_stale));
                todo_lean.push((v.value(rt)?.to_owned(), on_stale));
                todo_lean.push((v.type_(rt)?.to_owned(), on_stale));
            }
            ExprView::Mdata(v) => todo_lean.push((v.expr(rt)?.to_owned(), on_stale)),
            ExprView::Proj(v) => todo_lean.push((v.struct_(rt)?.to_owned(), on_stale)),
            ExprView::Bvar(_) | ExprView::Fvar(_) | ExprView::Lit(_) => {}
        }
    }
    if !todo_levels.is_empty() || !todo_lean_levels.is_empty() {
        let mut seen_lv_nat = FxHashMap::default();
        let mut seen_lv_lean = FxHashMap::default();
        let mut seen_lmvar = FxHashMap::default();
        drain_prior_level_compressions(
            rt, mctx, &mut todo_levels, &mut todo_lean_levels,
            &mut seen_lv_nat, &mut seen_lv_lean, &mut seen_lmvar, &mut comp.prior_level_mvars,
        )?;
    }
    Ok(())
}

/// Cached two-pass `instantiateExprMVarsImp` for Lean terms under a live (non-frozen) `MetavarContext`.
/// Pass 1 expands direct and level assignments (preserving Lean-assigned object identity when
/// `lean_assigned_values` is set) without expanding delayed assignments; Pass 2 runs only when
/// Pass 1 encounters a delayed assignment, using `DelayedPass2`'s resolvability, fused fvar
/// substitution, and write-back rules across both engine and Lean-context assignments.
pub(super) fn instantiate_live_mvars<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    e: E,
) -> R<Obj<lean::Expr>> {
    let lean_first = rt.host.hs.lean_assigned_values;
    instantiate_live_mvars_mode(rt, mctx, e, lean_first, true, None)
}

pub(super) fn instantiate_live_mvars_compress<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    e: E,
    out: &mut Compressed,
) -> R<Obj<lean::Expr>> {
    let lean_first = rt.host.hs.lean_assigned_values;
    instantiate_live_mvars_mode(rt, mctx, e, lean_first, true, Some(out))
}

fn instantiate_live_mvars_mode<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    e: E,
    lean_first: bool,
    require_pointer_identity: bool,
    out: Option<&mut Compressed>,
) -> R<Obj<lean::Expr>> {
    if (expr_flags(rt, e)? >> 41) & 3 == 0 {
        return Ok(e.to_owned());
    }
    let record_compress = out.is_some();
    let renames = rt.host.hs.renames();
    let full_key = live_full_key(rt, lean_first, require_pointer_identity, record_compress);
    let mut cache = match rt.host.live_inst_cache.take() {
        Some(mut c) => {
            c.refresh(mctx, renames, full_key, rt.host.hs.generated_mvar_gen());
            c
        }
        None => LiveInstCache::new(mctx, renames, full_key, rt.host.hs.generated_mvar_gen()),
    };
    let res = instantiate_live_mvars_with(rt, mctx, e, lean_first, require_pointer_identity, &mut cache, out);
    if res.is_ok() {
        rt.host.live_inst_cache = Some(cache);
    }
    res
}

fn instantiate_live_mvars_with<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    e: E,
    lean_first: bool,
    require_pointer_identity: bool,
    cache: &mut LiveInstCache,
    mut compressed: Option<&mut Compressed>,
) -> R<Obj<lean::Expr>> {
    if let Some((_, r)) = cache.root_results.get(&e.addr()) {
        return Ok(r.clone());
    }
    let record_compress = compressed.is_some();
    // Complete-root native fast path: when `e` is a known native expression and `mctx` neither
    // adds nor overrides any reachable assignment, run full Pass 1 + Pass 2 natively in `Store`
    // and store the final result only in `root_results` (never in the Pass-1 cache).
    // When `require_pointer_identity` is false (`instantiate_mvars_in` for info-tree freezing),
    // non-external Lean wrappers around native terms are also converted at the root so nested
    // delayed proofs stay in `Store`.
    // When `record_compress` is true and `mctx` carries Lean-side assignments, keep the Pass 1/2
    // walk so Lean-side path compressions are recorded into `compressed`.
    let er = e.erase();
    let allow_native_root = !record_compress || (cache.e_assign_empty && cache.l_assign_empty);
    let try_native_root = allow_native_root
        && (er.is_external()
            || (!require_pointer_identity
                && (rt.host.hs.fvar_alts().is_empty() || rt.host.hs.has_conv_expr(er.addr()))));
    if try_native_root
        && let Some(x) = known_expr(&mut rt.host, e)?
        && native_covers_mctx(
            rt, mctx, x,
            cache.e_assign_empty, cache.d_assign_empty, cache.l_assign_empty,
            lean_first, require_pointer_identity,
            Some(&mut cache.coverage),
        )
    {
        let trail_before = rt.elab().m.trail_len();
        let wb_before = rt.elab().m.delayed_wb_epoch();
        let r = rt.elab().m.instantiate_mvars(x);
        let did_compress = record_compress && rt.elab().m.trail_len() > trail_before;
        if rt.elab().m.delayed_wb_epoch() != wb_before || did_compress {
            cache.clear_entries();
        }
        let out = if r == x { e.to_owned() } else { lean_term(rt, r)? };
        if !did_compress {
            cache.root_results.insert(e.addr(), (e.to_owned(), out.clone()));
        }
        return Ok(out);
    }
    let trail_before = rt.elab().m.trail_len();
    let wb_before = rt.elab().m.delayed_wb_epoch();
    let comp_before = compressed.as_deref().map_or(0, |c| c.exprs.len() + c.levels.len());
    let mut p1 = Pass1Ctx {
        mctx: Some(mctx),
        e_assign_empty: cache.e_assign_empty,
        d_assign_empty: cache.d_assign_empty,
        l_assign_empty: cache.l_assign_empty,
        lean_only: false,
        needs_sync: false,
        lean_first,
        require_pointer_identity,
        cache: &mut cache.pass1,
        coverage: Some(&mut cache.coverage),
        has_unbound_lean_mvar: Some(&mut cache.has_unbound_lean_mvar),
        visiting_lean: Default::default(),
        compressed: compressed.as_deref_mut(),
    };
    let (e1, has_del) = pass1_direct(rt, e, &mut p1, false, true)?;
    let out = if !has_del {
        e1
    } else {
        let mut p2 = LeanDelayedPass2::new(&mut p1);
        p2.visit(rt, e1.borrow(), false)?
    };
    let did_compress = record_compress
        && (rt.elab().m.trail_len() > trail_before
            || compressed.as_deref().map_or(0, |c| c.exprs.len() + c.levels.len()) > comp_before);
    if did_compress {
        // Drop cached entries computed against the pre-compression `mctx` so reusing an older
        // uncompressed `mctx` will not falsely skip recording compression.
        cache.clear_entries();
    } else {
        if rt.elab().m.delayed_wb_epoch() != wb_before {
            cache.root_results.clear();
        }
        cache.root_results.insert(e.addr(), (e.to_owned(), out.clone()));
    }
    Ok(out)
}

fn instantiate_frozen_in<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    e: E,
    done: &mut Instantiated,
) -> R<Obj<lean::Expr>> {
    if let Some((_, r)) = done.terms.get(&e.addr()) {
        return Ok(r.clone());
    }
    let flags = expr_flags(rt, e)?;
    if (flags >> 41) & 3 == 0 {
        let out = e.to_owned();
        done.terms.insert(e.addr(), (e.to_owned(), out.clone()));
        return Ok(out);
    }
    let r = inst_assign_go(rt, mctx, e, done, false, false)?;
    done.terms.insert(e.addr(), (e.to_owned(), r.clone()));
    Ok(r)
}

/// Try substituting `m` in a frozen `MetavarContext` when it is an assigned or delayed-assigned `MVar`
/// or an application spine headed by one.
fn try_subst_mvar_head<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    m: E,
    done: &mut Instantiated,
) -> R<Option<Obj<lean::Expr>>> {
    let Some(h) = head_mvar(rt, m)? else { return Ok(None) };
    let ExprView::Mvar(v) = h.view(rt)? else { unreachable!("head_mvar returns Mvar") };
    let name = v.mvar_id(rt)?;
    if let Some(value) = super::phm::id_value(mctx.e_assignment(), name) {
        let value = instantiate_frozen_in(rt, mctx, value, done)?;
        if h.same(m) {
            return Ok(Some(value));
        }
        let args = spine_args(rt, m)?;
        let args = args
            .iter()
            .map(|&a| instantiate_frozen_in(rt, mctx, a, done))
            .collect::<R<smallvec::SmallVec<[Obj<lean::Expr>; 8]>>>()?;
        let args: smallvec::SmallVec<[E; 8]> = args.iter().map(Obj::borrow).collect();
        return beta(rt, value.borrow(), &args).map(Some);
    }
    let Some(a) = super::phm::id_value(mctx.d_assignment(), name) else { return Ok(None) };
    let (fvars, pending) = (a.fvars(), a.mvar_id_pending());
    let n = fvars.len();
    let args = spine_args(rt, m)?;
    if args.len() < n {
        return Ok(None);
    }
    let (value, cached_body) = match done.pending.get(&a.addr()) {
        Some((_, value, body)) => (value.clone(), body.clone()),
        None => {
            let pending = mk_mvar(pending.to_owned());
            let value = instantiate_frozen_in(rt, mctx, pending.borrow(), done);
            drop(pending);
            let value = value?;
            done.pending.insert(a.addr(), (a.to_owned(), value.clone(), None));
            (value, None)
        }
    };
    if has_mvar(rt, value.borrow())? {
        return Ok(None);
    }
    let body = match cached_body {
        Some(b) => b,
        None => {
            let xs: smallvec::SmallVec<[E; 8]> = fvars.iter().collect();
            let b = abstract_(rt, value.borrow(), &xs);
            drop(xs);
            let b = b?;
            if let Some(entry) = done.pending.get_mut(&a.addr()) {
                entry.2 = Some(b.clone());
            }
            b
        }
    };
    drop(value);
    let args = args
        .iter()
        .map(|&a| instantiate_frozen_in(rt, mctx, a, done))
        .collect::<R<smallvec::SmallVec<[Obj<lean::Expr>; 8]>>>()?;
    let args: smallvec::SmallVec<[E; 8]> = args.iter().map(Obj::borrow).collect();
    let r = instantiate(rt, body.borrow(), 0, &args[..n], true)?;
    apply(rt, r, &args[n..]).map(Some)
}

fn inst_assign_go<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    m: E,
    done: &mut Instantiated,
    in_app_head: bool,
    root: bool,
) -> R<Obj<lean::Expr>> {
    let er = m.erase();
    let flags = if !er.is_external() {
        er.scalar_field::<u64>(er.num_objs(), 0)
    } else {
        expr_flags(rt, m)?
    };
    let expr_mvars = flags & (1 << 41) != 0;
    let level_mvars = flags & (1 << 42) != 0;
    if !expr_mvars && !level_mvars {
        return Ok(m.to_owned());
    }
    // Cache shared subterms (plus frozen roots so repeated linter calls hit in O(1)) without bloating the map with unshared nodes.
    let cacheable = root || m.is_shared();
    if cacheable && !done.terms.is_empty() && let Some((_, r)) = done.terms.get(&m.addr()) {
        return Ok(r.clone());
    }
    let r = match m.view(rt)? {
            ExprView::Sort(v) if level_mvars => {
                let old = v.u(rt)?;
                let level = instantiate_frozen_level(rt, mctx, old)?;
                if level.borrow().same(old) { m.to_owned() } else { constructors::mk_sort(rt, level)? }
            }
            ExprView::Const(v) if level_mvars => {
                let mut changed = false;
                let mut levels = Vec::new();
                for old in v.us(rt)?.iter() {
                    let level = instantiate_frozen_level(rt, mctx, old)?;
                    changed |= !level.borrow().same(old);
                    levels.push(level);
                }
                if changed {
                    let name = v.decl_name(rt)?.to_owned();
                    constructors::mk_const(rt, name, Obj::list_of(levels.into_iter()))?
                } else { m.to_owned() }
            }
            ExprView::Mvar(_) if expr_mvars => {
                if let Some(sub) = try_subst_mvar_head(rt, mctx, m, done)? { sub } else { m.to_owned() }
            }
            ExprView::App(v) => {
                if expr_mvars && !in_app_head
                    && let Some(sub) = try_subst_mvar_head(rt, mctx, m, done)?
                {
                    sub
                } else {
                    let (x, y) = (v.fn_(rt)?, v.arg(rt)?);
                    let a = inst_assign_go(rt, mctx, x, done, true, false)?;
                    let b = inst_assign_go(rt, mctx, y, done, false, false)?;
                    if a.borrow().same(x) && b.borrow().same(y) { drop((a, b)); m.to_owned() }
                    else { mk_app(rt, a, b)? }
                }
            }
            ExprView::Lam(v) => {
                let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                let ty = inst_assign_go(rt, mctx, x, done, false, false)?;
                let b = inst_assign_go(rt, mctx, y, done, false, false)?;
                if ty.borrow().same(x) && b.borrow().same(y) { drop((ty, b)); m.to_owned() }
                else {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    mk_binding(rt, LAM, n, ty, b, bi)?
                }
            }
            ExprView::ForallE(v) => {
                let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                let ty = inst_assign_go(rt, mctx, x, done, false, false)?;
                let b = inst_assign_go(rt, mctx, y, done, false, false)?;
                if ty.borrow().same(x) && b.borrow().same(y) { drop((ty, b)); m.to_owned() }
                else {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    mk_binding(rt, FORALL, n, ty, b, bi)?
                }
            }
            ExprView::LetE(v) => {
                let (x, y, z) = (v.type_(rt)?, v.value(rt)?, v.body(rt)?);
                let ty = inst_assign_go(rt, mctx, x, done, false, false)?;
                let val = inst_assign_go(rt, mctx, y, done, false, false)?;
                let b = inst_assign_go(rt, mctx, z, done, false, false)?;
                if ty.borrow().same(x) && val.borrow().same(y) && b.borrow().same(z) { drop((ty, val, b)); m.to_owned() }
                else {
                    let n = v.decl_name(rt)?.to_owned();
                    let nd = v.nondep(rt)?;
                    mk_let(rt, n, ty, val, b, nd)?
                }
            }
            ExprView::Mdata(v) => {
                let old = v.expr(rt)?;
                let x = inst_assign_go(rt, mctx, old, done, false, false)?;
                if x.borrow().same(old) { drop(x); m.to_owned() }
                else { let d = v.data(rt)?.to_owned(); mk_mdata(rt, d, x)? }
            }
            ExprView::Proj(v) => {
                let old = v.struct_(rt)?;
                let x = inst_assign_go(rt, mctx, old, done, false, false)?;
                if x.borrow().same(old) { drop(x); m.to_owned() }
                else { let s = v.type_name(rt)?.to_owned(); let i = v.idx(rt)?.to_owned(); mk_proj(rt, s, i, x)? }
            }
            _ => m.to_owned(),
        };
    if cacheable {
        done.terms.insert(m.addr(), (m.to_owned(), r.clone()));
    }
    Ok(r)
}

/// `f args` with the leading lambdas of `f` applied (Lean's `betaRev`).
fn beta<C: Core>(rt: &mut Rt<H<C>>, f: E, args: &[E]) -> R<Obj<lean::Expr>> {
    let mut body = f;
    let mut k = 0;
    while k < args.len() && let ExprView::Lam(v) = body.view(rt)? {
        body = v.body(rt)?;
        k += 1;
    }
    let r = instantiate(rt, body, 0, &args[..k], true)?;
    apply(rt, r, &args[k..])
}

/// Lean's `Expr.headBeta`: peel leading `App`s and beta-reduce leading `Lam`s iteratively.
pub(super) fn head_beta<C: Core>(rt: &mut Rt<H<C>>, mut e: Obj<lean::Expr>) -> R<Obj<lean::Expr>> {
    loop {
        let mut cur = e.borrow();
        let mut rev_args: smallvec::SmallVec<[Obj<lean::Expr>; 4]> = smallvec::SmallVec::new();
        while let ExprView::App(a) = cur.view(rt)? {
            rev_args.push(a.arg(rt)?.to_owned());
            cur = a.fn_(rt)?;
        }
        if rev_args.is_empty() || !matches!(cur.view(rt)?, ExprView::Lam(_)) {
            return Ok(e);
        }
        rev_args.reverse();
        let refs: smallvec::SmallVec<[E; 4]> = rev_args.iter().map(Obj::borrow).collect();
        let reduced = beta(rt, cur, &refs)?;
        drop(refs);
        e = reduced;
    }
}

/// Running a host replacement and the Lean code it replaces on the same arguments.
#[cfg(test)]
pub(super) mod testing {
    use lean_rt::interp::{Kind, R, Rt};
    use lean_rt::typed::{Args, Fun, Param};

    /// `f` on `args` by Lean's code, with `f` and the functions `ir` running their IR rather than the host's
    /// replacements.
    pub(crate) fn lean<H: lean_rt::interp::Host, A: Args, T: Param>(rt: &mut Rt<H>, f: Fun<A, T>, ir: &[u32], args: A) -> R<T> {
        let mut saved = Vec::new();
        for &g in std::iter::once(&f.id()).chain(ir) {
            let kind = std::mem::replace(&mut rt.fns[g as usize].kind, Kind::Ir);
            let host = std::mem::replace(&mut rt.fns[g as usize].host, false);
            rt.reset_entry(g);
            saved.push((g, kind, host));
        }
        let r = rt.call_fn(f, args);
        for (g, kind, host) in saved {
            rt.fns[g as usize].kind = kind;
            rt.fns[g as usize].host = host;
            rt.reset_entry(g);
        }
        r
    }

    /// [`lean`]'s result, then the host's on the same arguments.
    pub(crate) fn lean_and_host<H: lean_rt::interp::Host, A: Args + Clone, T: Param>(rt: &mut Rt<H>, f: Fun<A, T>, ir: &[u32], args: A) -> R<(T, T)> {
        let expected = lean(rt, f, ir, args.clone())?;
        Ok((expected, rt.call_fn(f, args)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::interp::{Kind, Own};

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn deep_equality_reuses_only_strictly_equal_subterms() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let ty = constructors::mk_sort(rt, Obj::<lean::Level>::zero_impl()).unwrap();
            let var = mk_bvar(rt, 0).unwrap();
            let x = mk_binding(rt, LAM, Obj::<lean::Name>::of_str("x"), ty.clone(), var.clone(), 0).unwrap();
            let y = mk_binding(rt, LAM, Obj::<lean::Name>::of_str("y"), ty.clone(), var, 0).unwrap();
            let mut a = ty.clone();
            let mut b = ty.clone();
            for _ in 0..300 {
                a = mk_app(rt, a, ty.clone()).unwrap();
                b = mk_app(rt, b, ty.clone()).unwrap();
            }
            assert!(eq(rt, a.borrow(), b.borrow(), true).unwrap());
            let left = mk_app(rt, x.clone(), a).unwrap();
            let right = mk_app(rt, y, b.clone()).unwrap();
            // The equal arguments are visited before the different binder names.
            assert!(eq(rt, left.borrow(), right.borrow(), false).unwrap());
            assert!(!eq(rt, left.borrow(), right.borrow(), true).unwrap());
            let same = mk_app(rt, x, b).unwrap();
            assert!(eq(rt, same.borrow(), left.borrow(), true).unwrap());
            let (cached, _) = rt.host.hs.equal_apps.as_ref().unwrap();
            assert!(cached.borrow().same(same.borrow()));
            let mut other = super::super::handles::Handles::default();
            rt.host.hs.swap_metavariable_context(&mut other);
            assert!(rt.host.hs.equal_apps.is_none() && other.equal_apps.is_none());
            rt.host.hs.swap_metavariable_context(&mut other);
            assert!(eq(rt, left.borrow(), same.borrow(), true).unwrap());
            assert!(rt.host.hs.equal_apps.is_some());
            rt.host.hs.release_conversions();
            assert!(rt.host.hs.equal_apps.is_none());
            let m = mk_mvar(Obj::<lean::Name>::of_str("m"));
            let u = mk_app(rt, left, m.clone()).unwrap();
            let v = mk_app(rt, same, m).unwrap();
            assert!(eq(rt, u.borrow(), v.borrow(), true).unwrap());
            assert!(rt.host.hs.equal_apps.is_none());
        }).unwrap().join().unwrap();
    }

    #[test]
    fn name_order_compares_large_numerals() {
        let prefix = Obj::<lean::Name>::of_str("A.B");
        let big = Obj::<Nat>::of_big(u64::MAX.into());
        let bigger = Obj::<Nat>::of_big(big.borrow().big() + 1);
        let left = Obj::<lean::Name>::num(prefix.clone(), big);
        let right = Obj::<lean::Name>::num(prefix, bigger);
        assert!(name_cmp(left.borrow(), right.borrow()).is_lt());
        assert!(name_cmp(right.borrow(), left.borrow()).is_gt());
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn replacement_preserves_unchanged_expression_nodes() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let name = Obj::<lean::Name>::of_str("replace.unassigned");
            let var = mk_mvar(name);
            let ty = constructors::mk_sort(rt, Obj::<lean::Level>::zero_impl()).unwrap();
            let mut nodes = vec![var.clone(), ty.clone()];
            let anonymous = Obj::<lean::Name>::anonymous_impl;
            nodes.push(mk_app(rt, var.clone(), var.clone()).unwrap());
            nodes.push(mk_binding(rt, LAM, anonymous(), ty.clone(), var.clone(), 1).unwrap());
            nodes.push(mk_binding(rt, FORALL, anonymous(), ty.clone(), var.clone(), 2).unwrap());
            nodes.push(mk_let(rt, anonymous(), ty.clone(), var.clone(), var.clone(), false).unwrap());
            nodes.push(mk_mdata(rt, Obj::list_of(std::iter::empty()), var.clone()).unwrap());
            nodes.push(mk_proj(rt, anonymous(), Obj::small(1), var.clone()).unwrap());
            for node in &nodes {
                for shared in [false, true] {
                    let extra = shared.then(|| node.clone());
                    let replaced = replace(rt, node.borrow(), &mut |_, _, _| Ok(Step::Recurse)).unwrap();
                    assert!(replaced.borrow().same(node.borrow()));
                    drop((replaced, extra));
                }
            }
        }).unwrap().join().unwrap();
    }

    /// A host whose predicate closure finds `target` and prunes below `skip`, recording the terms it visits.
    struct FindHost {
        target: usize,
        skip: usize,
        extended: bool,
        visited: Vec<usize>,
    }

    impl Host for FindHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
        fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    lean_rt::prim! {
        fn predicate[](rt: FindHost, x: Obj) -> Obj<Nat> {
            let x = x.borrow().addr();
            rt.host.visited.push(x);
            let step = if rt.host.extended {
                if x == rt.host.target { 0 } else if x == rt.host.skip { 2 } else { 1 }
            } else {
                usize::from(x == rt.host.target)
            };
            Ok(Obj::small(step))
        }
    }

    fn setup(target: Ref<lean::Expr>) -> (Rt<FindHost>, Obj) {
        let mut rt = Rt::new(FindHost { target: target.addr(), skip: 0, extended: false, visited: Vec::new() });
        let f = rt.fun_id_of(Obj::<lean::Name>::of_str("findPredicate").borrow());
        let typed = predicate();
        rt.fns[f as usize].kind = Kind::prim(typed.imp, Own::Decl);
        let p = Obj::closure(f, 1);
        (rt, p)
    }

    // Expression constructors with owned fields; find only reads their tag and object fields.
    fn var(s: &str) -> Obj<lean::Expr> {
        Obj::<lean::Expr>::fvar_impl(0, Obj::<lean::Name>::of_str(s))
    }

    fn app(f: Obj<lean::Expr>, a: Obj<lean::Expr>) -> Obj<lean::Expr> {
        Obj::<lean::Expr>::app_impl(0, f, a)
    }

    #[test]
    fn find_keeps_unregistered_variable_result_alive() {
        let x = var("unregistered");
        let (mut rt, p) = setup(x.borrow());
        let e = app(var("f"), x);
        let result = find(&mut rt, e.borrow(), p.borrow(), false).unwrap();
        drop(e);
        let found = result.borrow().get().expect("a found term");
        let ExprView::Fvar(v) = found.view(&mut rt).unwrap() else { panic!("a free variable") };
        assert_eq!(v.fvar_id(&mut rt).unwrap().to_string(), "unregistered");
    }

    #[test]
    fn find_ext_skips_partial_applications_and_prunes() {
        let (f, a, b) = (var("f"), var("a"), var("b"));
        let (fa, aa, ba) = (f.borrow().addr(), a.borrow().addr(), b.borrow().addr());
        let partial = app(f, a);
        let pa = partial.borrow().addr();
        let (mut rt, p) = setup(partial.borrow());
        let e = app(partial.clone(), b);
        let result = find(&mut rt, e.borrow(), p.borrow(), false).unwrap();
        assert!(result.borrow().get().is_some());
        drop(result);
        rt.host.extended = true;
        rt.host.visited.clear();
        assert!(find(&mut rt, e.borrow(), p.borrow(), true).unwrap().borrow().get().is_none());
        assert_eq!(rt.host.visited, [e.borrow().addr(), fa, aa, ba]);
        // The same application in argument position is visited and can prune its children.
        let g = var("g");
        let ga = g.borrow().addr();
        let outer = app(g, partial);
        rt.host.target = aa;
        rt.host.skip = pa;
        rt.host.visited.clear();
        assert!(find(&mut rt, outer.borrow(), p.borrow(), true).unwrap().borrow().get().is_none());
        assert_eq!(rt.host.visited, [outer.borrow().addr(), ga, pa]);
        rt.host.skip = 0;
        let result = find(&mut rt, outer.borrow(), p.borrow(), true).unwrap();
        assert_eq!(result.borrow().get().expect("a found term").addr(), aa);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn instantiate_live_mvars_caches_and_invalidates_across_assignments() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default(),
            ));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let mctx = super::super::info::empty_mctx_obj(rt).unwrap();
                let prop_l = Obj::<lean::Level>::zero_impl();
                let prop = constructors::mk_sort(rt, prop_l.clone()).unwrap();

                // 1. Native mvar: unassigned -> cached -> assigned to `let y := Prop in fun _ => y` -> beta_zeta on App.
                let prop_nat = rt.elab().m.st().prop();
                let fn_ty = rt.elab().m.st().pi(crate::name::Name::ANON, crate::expr::BI::Default, prop_nat, prop_nat);
                let mvar_e = rt.elab().m.new_mvar(fn_ty, crate::meta::MKind::Natural);
                let crate::expr::E::MVar(mid) = rt.elab().m.st_ref().get(mvar_e) else { unreachable!() };
                let mname = super::super::handles::mvar_name(&mut rt.host, mid);
                let mvar_obj = mk_mvar(mname);
                let unknown_fv = constructors::mk_fvar(Obj::<lean::Name>::of_str("live.unknown.fv"));
                let app_obj = mk_app(rt, mvar_obj.clone(), unknown_fv.clone()).unwrap();

                let r1 = instantiate_live_mvars_compress(rt, mctx.borrow(), app_obj.borrow(), &mut Compressed::default()).unwrap();
                assert!(r1.borrow().same(app_obj.borrow()), "unassigned mvar leaves app unchanged");
                assert!(rt.host.live_inst_cache.as_ref().is_some_and(|c| c.root_results.contains_key(&app_obj.borrow().addr())));

                // Assign `?mid := let y := Prop in fun _ => y` (exercises beta_zeta_lean with unknown fvar arg).
                let b1 = rt.elab().m.st().bvar(1);
                let lam = rt.elab().m.st().lam(crate::name::Name::ANON, crate::expr::BI::Default, prop_nat, b1);
                let let_val = rt.elab().m.st().mk(crate::expr::E::Let(
                    crate::name::Name::ANON, prop_nat, prop_nat, lam, false,
                ));
                rt.elab().m.assign(mid, let_val);
                let r2 = instantiate_live_mvars_compress(rt, mctx.borrow(), app_obj.borrow(), &mut Compressed::default()).unwrap();
                assert!(eq(rt, r2.borrow(), prop.borrow(), false).unwrap(), "beta_zeta should reduce to Prop");

                // Second call under same state hits root_results cache with identical pointer.
                let r2_again = instantiate_live_mvars_compress(rt, mctx.borrow(), app_obj.borrow(), &mut Compressed::default()).unwrap();
                assert!(r2_again.borrow().same(r2.borrow()), "repeated live call should hit root cache");

                // 2. Native delayed assignment with unknown fvar arg, AND direct mvar assigned to delayed mvar
                // (`?m_to_d := ?delayed_m`, `?delayed_m #[x] := ?pending`, `?pending := x`, instantiating `?m_to_d unknown_fv`).
                let xn = rt.elab().m.n("x");
                let fx = rt.elab().m.push_local(xn, prop_nat, None, crate::expr::BI::Default, false);
                let fx_id = rt.elab().m.fvar_id(fx);
                let pending_e = rt.elab().m.new_mvar(prop_nat, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(pending) = rt.elab().m.st_ref().get(pending_e) else { unreachable!() };
                let delayed_e = rt.elab().m.new_mvar(fn_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(delayed_m) = rt.elab().m.st_ref().get(delayed_e) else { unreachable!() };
                rt.elab().m.assign_delayed(delayed_m, vec![fx_id], pending);
                rt.elab().m.assign(pending, fx);
                let dname = super::super::handles::mvar_name(&mut rt.host, delayed_m);
                let dmvar_obj = mk_mvar(dname);
                let dapp = mk_app(rt, dmvar_obj, unknown_fv.clone()).unwrap();
                let r3 = instantiate_live_mvars_compress(rt, mctx.borrow(), dapp.borrow(), &mut Compressed::default()).unwrap();
                assert!(r3.borrow().same(unknown_fv.borrow()), "delayed assignment should substitute unknown fvar arg");

                let m_to_d_e = rt.elab().m.new_mvar(fn_ty, crate::meta::MKind::Natural);
                let crate::expr::E::MVar(m_to_d) = rt.elab().m.st_ref().get(m_to_d_e) else { unreachable!() };
                rt.elab().m.assign(m_to_d, delayed_e);
                let m_to_d_name = super::super::handles::mvar_name(&mut rt.host, m_to_d);
                let m_to_d_app = mk_app(rt, mk_mvar(m_to_d_name), unknown_fv.clone()).unwrap();
                let r3b = instantiate_live_mvars_compress(rt, mctx.borrow(), m_to_d_app.borrow(), &mut Compressed::default()).unwrap();
                assert!(r3b.borrow().same(unknown_fv.borrow()), "direct assignment to delayed mvar must resolve applied result");

                // 3. Level metavariable instantiation inside Sort.
                let lm_nat = rt.elab().m.new_lmvar();
                let crate::level::LNode::MVar(lmid) = rt.elab().m.st_ref().lv.get(lm_nat) else { unreachable!() };
                let lm_obj = super::super::handles::level(&mut rt.host, lm_nat);
                let sort_lm = constructors::mk_sort(rt, lm_obj).unwrap();
                let r4a = instantiate_live_mvars_compress(rt, mctx.borrow(), sort_lm.borrow(), &mut Compressed::default()).unwrap();
                assert!(r4a.borrow().same(sort_lm.borrow()));
                let one_lv = rt.elab().m.st().lv.one();
                rt.elab().m.lassign_set(lmid, one_lv);
                let r4b = instantiate_live_mvars_compress(rt, mctx.borrow(), sort_lm.borrow(), &mut Compressed::default()).unwrap();
                let lv_one = constructors::mk_level_succ(rt, prop_l).unwrap();
                let sort_one = constructors::mk_sort(rt, lv_one).unwrap();
                assert!(eq(rt, r4b.borrow(), sort_one.borrow(), false).unwrap(), "level mvar should instantiate to 1");

                // 4. Lean-assigned value in non-empty mctx: preserves exact Lean object identity AND exercises
                // the `lean_pass_ran && e2.same(lean)` skip when another mvar remains unassigned.
                struct NameKeys;
                impl super::super::phm::Keys<lean::Name> for NameKeys {
                    type Error = std::convert::Infallible;
                    fn hash(&mut self, key: Ref<lean::Name>) -> Result<u64, Self::Error> {
                        Ok(lean_rt::name::mix_hash(0, key.hash()))
                    }
                    fn equal(&mut self, key: Ref<lean::Name>, other: Ref<lean::Name>) -> Result<bool, Self::Error> {
                        Ok(key.eq(other))
                    }
                }
                let lean_key = Obj::<lean::Name>::of_str("live.lean.assigned");
                let lean_val = constructors::mk_fvar(Obj::<lean::Name>::of_str("live.lean.identity"));
                let mut mctx_mut = mctx.clone().into_mut();
                mctx_mut.update_e_assignment(|node| {
                    let h = lean_rt::name::mix_hash(0, lean_key.borrow().hash());
                    super::super::phm::phm_insert(&mut NameKeys, node, h, 1, lean_key.clone(), lean_val.clone()).unwrap()
                });
                let mctx_assigned = mctx_mut.into_obj();
                rt.host.hs.lean_assigned_values = true;

                let lean_mvar_obj = mk_mvar(lean_key);
                let r5a = instantiate_live_mvars_compress(rt, mctx_assigned.borrow(), lean_mvar_obj.borrow(), &mut Compressed::default()).unwrap();
                assert!(r5a.borrow().same(lean_val.borrow()), "Lean-first pass must preserve assigned Lean object identity");

                // Unassigned mvar under non-empty mctx: Pass 1 leaves unchanged, Pass 2a leaves unchanged, Pass 2b skipped.
                let unass_mvar = mk_mvar(Obj::<lean::Name>::of_str("live.unassigned.other"));
                let pair_app = mk_app(rt, unass_mvar.clone(), lean_mvar_obj).unwrap();
                let r5b = instantiate_live_mvars_compress(rt, mctx_assigned.borrow(), pair_app.borrow(), &mut Compressed::default()).unwrap();
                let ExprView::App(r5b_app) = r5b.borrow().view(rt).unwrap() else { panic!("expected App") };
                assert!(r5b_app.fn_(rt).unwrap().same(unass_mvar.borrow()));
                assert!(r5b_app.arg(rt).unwrap().same(lean_val.borrow()));
                // Bare unassigned mvar exercises the exact `lean_pass_ran && e2.same(lean)` path.
                let r5c = instantiate_live_mvars_compress(rt, mctx_assigned.borrow(), unass_mvar.borrow(), &mut Compressed::default()).unwrap();
                assert!(r5c.borrow().same(unass_mvar.borrow()));

                // 5. Differential delayed-assignment tests against `Meta::instantiate_mvars` under BOTH an empty
                // Lean `mctx` and a populated Lean `mctx` (`e_assignment` + `d_assignment` + `lean_assigned_values`).
                let add_e = |mc: Obj<lean::MetavarContext>, k: Obj<lean::Name>, v: Obj<lean::Expr>| -> Obj<lean::MetavarContext> {
                    let mut mm = mc.into_mut();
                    mm.update_e_assignment(|node| {
                        let h = lean_rt::name::mix_hash(0, k.borrow().hash());
                        super::super::phm::phm_insert(&mut NameKeys, node, h, 1, k, v).unwrap()
                    });
                    mm.into_obj()
                };
                let add_d = |mc: Obj<lean::MetavarContext>, k: Obj<lean::Name>, fvs: Vec<Obj<lean::Expr>>, p: Obj<lean::Name>| -> Obj<lean::MetavarContext> {
                    let da = Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(fvs.into_iter()), p);
                    let mut mm = mc.into_mut();
                    mm.update_d_assignment(|node| {
                        let h = lean_rt::name::mix_hash(0, k.borrow().hash());
                        super::super::phm::phm_insert(&mut NameKeys, node, h, 1, k, da).unwrap()
                    });
                    mm.into_obj()
                };

                let un_ty = rt.elab().m.st().pi(crate::name::Name::ANON, crate::expr::BI::Default, prop_nat, prop_nat);
                let bin_ty = rt.elab().m.st().pi(crate::name::Name::ANON, crate::expr::BI::Default, prop_nat, un_ty);
                let pair_n = rt.elab().m.n("pair");
                let pair_fv = rt.elab().m.push_local(pair_n, bin_ty, None, crate::expr::BI::Default, false);
                let g_n = rt.elab().m.n("g");
                let g_fv = rt.elab().m.push_local(g_n, un_ty, None, crate::expr::BI::Default, false);
                let a_n = rt.elab().m.n("a");
                let a_fv = rt.elab().m.push_local(a_n, prop_nat, None, crate::expr::BI::Default, false);
                let b_n = rt.elab().m.n("b");
                let b_fv = rt.elab().m.push_local(b_n, prop_nat, None, crate::expr::BI::Default, false);
                let c_n = rt.elab().m.n("c");
                let c_fv = rt.elab().m.push_local(c_n, prop_nat, None, crate::expr::BI::Default, false);
                let y_n = rt.elab().m.n("y");
                let y_fv = rt.elab().m.push_local(y_n, prop_nat, None, crate::expr::BI::Default, false);
                let y_id = rt.elab().m.fvar_id(y_fv);

                let pair_id = rt.elab().m.fvar_id(pair_fv);
                let g_id = rt.elab().m.fvar_id(g_fv);
                let a_id = rt.elab().m.fvar_id(a_fv);
                let b_id = rt.elab().m.fvar_id(b_fv);
                let c_id = rt.elab().m.fvar_id(c_fv);
                let fx_obj = constructors::mk_fvar(super::super::handles::fvar_name(&mut rt.host, fx_id));
                let y_obj = constructors::mk_fvar(super::super::handles::fvar_name(&mut rt.host, y_id));
                let pair_obj = constructors::mk_fvar(super::super::handles::fvar_name(&mut rt.host, pair_id));
                let g_obj = constructors::mk_fvar(super::super::handles::fvar_name(&mut rt.host, g_id));
                let a_obj = constructors::mk_fvar(super::super::handles::fvar_name(&mut rt.host, a_id));
                let b_obj = constructors::mk_fvar(super::super::handles::fvar_name(&mut rt.host, b_id));
                let c_obj = constructors::mk_fvar(super::super::handles::fvar_name(&mut rt.host, c_id));

                // 5a. Non-resolvable outer: `?outer #[x] := ?p`, `?p := ?inner ?u`, `?inner #[y] := ?q`, `?q := Prop`,
                // `?u` unassigned. First call keeps `pair (?outer a) (?outer b)` AND writes back `?p := Prop`,
                // even when all assignments are ALSO present in Lean's `mctx` with `lean_assigned_values = true`.
                let u_mvar = rt.elab().m.new_mvar(prop_nat, crate::meta::MKind::Natural);
                let crate::expr::E::MVar(u_id) = rt.elab().m.st_ref().get(u_mvar) else { unreachable!() };
                let inner_e = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(inner_id) = rt.elab().m.st_ref().get(inner_e) else { unreachable!() };
                let q_e = rt.elab().m.new_mvar(prop_nat, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(q_id) = rt.elab().m.st_ref().get(q_e) else { unreachable!() };
                rt.elab().m.assign_delayed(inner_id, vec![y_id], q_id);
                rt.elab().m.assign(q_id, prop_nat);

                let outer_e = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(outer_id) = rt.elab().m.st_ref().get(outer_e) else { unreachable!() };
                let p_e = rt.elab().m.new_mvar(prop_nat, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(p_id) = rt.elab().m.st_ref().get(p_e) else { unreachable!() };
                rt.elab().m.assign_delayed(outer_id, vec![fx_id], p_id);
                let inner_u = rt.elab().m.st().app(inner_e, u_mvar);
                rt.elab().m.assign(p_id, inner_u);

                let outer_a_nat = rt.elab().m.st().app(outer_e, a_fv);
                let outer_b_nat = rt.elab().m.st().app(outer_e, b_fv);
                let pair_outer_nat = rt.elab().m.st().apps(pair_fv, &[outer_a_nat, outer_b_nat]);
                let outer_c_nat = rt.elab().m.st().app(outer_e, c_fv);

                let saved = rt.elab().m.save();
                let ref_first = rt.elab().m.instantiate_mvars(pair_outer_nat);
                let ref_p_after_first = rt.elab().m.assignment(p_id);
                let ref_followup = rt.elab().m.instantiate_mvars(outer_c_nat);
                rt.elab().m.restore(saved);
                assert_eq!(ref_first, pair_outer_nat);
                assert_eq!(ref_p_after_first, Some(prop_nat));
                assert_eq!(ref_followup, prop_nat);

                let outer_name = super::super::handles::mvar_name(&mut rt.host, outer_id);
                let inner_name = super::super::handles::mvar_name(&mut rt.host, inner_id);
                let p_name = super::super::handles::mvar_name(&mut rt.host, p_id);
                let q_name = super::super::handles::mvar_name(&mut rt.host, q_id);
                let u_name = super::super::handles::mvar_name(&mut rt.host, u_id);
                let outer_obj = mk_mvar(outer_name.clone());
                let inner_obj = mk_mvar(inner_name.clone());
                let u_obj = mk_mvar(u_name);
                let inner_u_obj = mk_app(rt, inner_obj, u_obj.clone()).unwrap();
                let mctx_5a = add_e(
                    add_e(
                        add_d(
                            add_d(mctx_assigned.clone(), inner_name, vec![y_obj.clone()], q_name.clone()),
                            outer_name,
                            vec![fx_obj.clone()],
                            p_name.clone(),
                        ),
                        q_name,
                        prop.clone(),
                    ),
                    p_name,
                    inner_u_obj,
                );

                let outer_a_obj = mk_app(rt, outer_obj.clone(), a_obj.clone()).unwrap();
                let outer_b_obj = mk_app(rt, outer_obj.clone(), b_obj.clone()).unwrap();
                let outer_c_obj = mk_app(rt, outer_obj, c_obj).unwrap();
                let pair_outer_a = mk_app(rt, pair_obj.clone(), outer_a_obj).unwrap();
                let pair_outer_obj = mk_app(rt, pair_outer_a, outer_b_obj).unwrap();
                let exp_followup = lean_term(rt, ref_followup).unwrap();

                for (label, mc) in [("empty mctx", mctx.borrow()), ("populated mctx", mctx_5a.borrow())] {
                    let snap = rt.elab().m.save();
                    let live_first = instantiate_live_mvars_compress(rt, mc, pair_outer_obj.borrow(), &mut Compressed::default()).unwrap();
                    assert!(eq(rt, live_first.borrow(), pair_outer_obj.borrow(), false).unwrap(),
                        "5a ({label}): first live call must keep unresolvable nested outer delayed applications");
                    assert_eq!(rt.elab().m.assignment(p_id), ref_p_after_first,
                        "5a ({label}): first live call must write back normalized pending assignment");
                    let live_followup = instantiate_live_mvars_compress(rt, mc, outer_c_obj.borrow(), &mut Compressed::default()).unwrap();
                    assert!(eq(rt, live_followup.borrow(), exp_followup.borrow(), false).unwrap(),
                        "5a ({label}): follow-up live call must observe written-back pending assignment");
                    rt.elab().m.restore(snap);
                }

                // 5b. Resolvable outer: `?res #[x] := ?p_res`, `?p_res := pair (?inner2 x) x`,
                // `?inner2 #[y] := ?q2`, `?q2 := g y`. Must resolve AND suppress write-back on `?p_res` and `?q2`.
                let inner2_e = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(inner2_id) = rt.elab().m.st_ref().get(inner2_e) else { unreachable!() };
                let q2_e = rt.elab().m.new_mvar(prop_nat, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(q2_id) = rt.elab().m.st_ref().get(q2_e) else { unreachable!() };
                rt.elab().m.assign_delayed(inner2_id, vec![y_id], q2_id);
                let gy = rt.elab().m.st().app(g_fv, y_fv);
                rt.elab().m.assign(q2_id, gy);

                let res_e = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(res_id) = rt.elab().m.st_ref().get(res_e) else { unreachable!() };
                let p_res_e = rt.elab().m.new_mvar(prop_nat, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(p_res_id) = rt.elab().m.st_ref().get(p_res_e) else { unreachable!() };
                rt.elab().m.assign_delayed(res_id, vec![fx_id], p_res_id);
                let inner2_x = rt.elab().m.st().app(inner2_e, fx);
                let p_res_orig = rt.elab().m.st().apps(pair_fv, &[inner2_x, fx]);
                rt.elab().m.assign(p_res_id, p_res_orig);

                let res_a_nat = rt.elab().m.st().app(res_e, a_fv);
                let saved2 = rt.elab().m.save();
                let ref_res = rt.elab().m.instantiate_mvars(res_a_nat);
                let ref_p_res = rt.elab().m.assignment(p_res_id);
                let ref_q2 = rt.elab().m.assignment(q2_id);
                rt.elab().m.restore(saved2);

                let res_name = super::super::handles::mvar_name(&mut rt.host, res_id);
                let inner2_name = super::super::handles::mvar_name(&mut rt.host, inner2_id);
                let p_res_name = super::super::handles::mvar_name(&mut rt.host, p_res_id);
                let q2_name = super::super::handles::mvar_name(&mut rt.host, q2_id);
                let gy_obj = mk_app(rt, g_obj, y_obj.clone()).unwrap();
                let inner2_x_obj = mk_app(rt, mk_mvar(inner2_name.clone()), fx_obj.clone()).unwrap();
                let pair_i2_x = mk_app(rt, pair_obj, inner2_x_obj).unwrap();
                let p_res_obj = mk_app(rt, pair_i2_x, fx_obj.clone()).unwrap();
                let mctx_5b = add_e(
                    add_e(
                        add_d(
                            add_d(mctx_assigned.clone(), inner2_name, vec![y_obj.clone()], q2_name.clone()),
                            res_name.clone(),
                            vec![fx_obj.clone()],
                            p_res_name.clone(),
                        ),
                        q2_name,
                        gy_obj,
                    ),
                    p_res_name,
                    p_res_obj,
                );
                let res_a_obj = mk_app(rt, mk_mvar(res_name), a_obj.clone()).unwrap();
                let exp_res = lean_term(rt, ref_res).unwrap();

                for (label, mc) in [("empty mctx", mctx.borrow()), ("populated mctx", mctx_5b.borrow())] {
                    let live_res = instantiate_live_mvars_compress(rt, mc, res_a_obj.borrow(), &mut Compressed::default()).unwrap();
                    assert!(eq(rt, live_res.borrow(), exp_res.borrow(), false).unwrap(),
                        "5b ({label}): resolvable nested delayed assignment must match native engine");
                    assert_eq!(rt.elab().m.assignment(p_res_id), ref_p_res,
                        "5b ({label}): must not write back into outer pending goal");
                    assert_eq!(rt.elab().m.assignment(q2_id), ref_q2,
                        "5b ({label}): must not write back into inner pending goal");
                }

                // 5c. Delayed argument before direct beta reduction:
                // `?m_dir := fun f => f a`, `?d_id #[x] := ?p_id`, `?p_id := fun z => z`, input `?m_dir (?d_id b)`.
                // Pass 1 yields `?d_id b a`, then Pass 2 reduces `(fun z => z) a -> a`.
                let id_lam_nat = {
                    let b0 = rt.elab().m.st().bvar(0);
                    rt.elab().m.st().lam(crate::name::Name::ANON, crate::expr::BI::Default, prop_nat, b0)
                };
                let app_f_a_lam_nat = {
                    let b0 = rt.elab().m.st().bvar(0);
                    let f_a = rt.elab().m.st().app(b0, a_fv);
                    rt.elab().m.st().lam(crate::name::Name::ANON, crate::expr::BI::Default, un_ty, f_a)
                };
                let ho_ty = rt.elab().m.st().pi(crate::name::Name::ANON, crate::expr::BI::Default, un_ty, prop_nat);
                let m_dir_e = rt.elab().m.new_mvar(ho_ty, crate::meta::MKind::Natural);
                let crate::expr::E::MVar(m_dir_id) = rt.elab().m.st_ref().get(m_dir_e) else { unreachable!() };
                rt.elab().m.assign(m_dir_id, app_f_a_lam_nat);
                let d_id_e = rt.elab().m.new_mvar(bin_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(d_id) = rt.elab().m.st_ref().get(d_id_e) else { unreachable!() };
                let p_id_e = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(p_id_m) = rt.elab().m.st_ref().get(p_id_e) else { unreachable!() };
                rt.elab().m.assign_delayed(d_id, vec![fx_id], p_id_m);
                rt.elab().m.assign(p_id_m, id_lam_nat);

                let d_b_nat = rt.elab().m.st().app(d_id_e, b_fv);
                let m_dir_d_b_nat = rt.elab().m.st().app(m_dir_e, d_b_nat);
                let ref_5c = rt.elab().m.instantiate_mvars(m_dir_d_b_nat);
                assert_eq!(ref_5c, a_fv, "native two-pass engine reduces ?m (?d b) to a");

                let m_dir_name = super::super::handles::mvar_name(&mut rt.host, m_dir_id);
                let d_id_name = super::super::handles::mvar_name(&mut rt.host, d_id);
                let p_id_name = super::super::handles::mvar_name(&mut rt.host, p_id_m);
                let id_lam_obj = lean_term(rt, id_lam_nat).unwrap();
                let app_f_a_lam_obj = lean_term(rt, app_f_a_lam_nat).unwrap();
                let mctx_5c = add_e(
                    add_e(
                        add_d(mctx_assigned.clone(), d_id_name.clone(), vec![fx_obj.clone()], p_id_name.clone()),
                        p_id_name,
                        id_lam_obj.clone(),
                    ),
                    m_dir_name.clone(),
                    app_f_a_lam_obj.clone(),
                );
                let d_b_obj = mk_app(rt, mk_mvar(d_id_name), b_obj.clone()).unwrap();
                let m_dir_d_b_obj = mk_app(rt, mk_mvar(m_dir_name.clone()), d_b_obj).unwrap();

                for (label, mc) in [("empty mctx", mctx.borrow()), ("populated mctx", mctx_5c.borrow())] {
                    let live_5c = instantiate_live_mvars_compress(rt, mc, m_dir_d_b_obj.borrow(), &mut Compressed::default()).unwrap();
                    assert!(eq(rt, live_5c.borrow(), a_obj.borrow(), false).unwrap(),
                        "5c ({label}): delayed argument must resolve after direct beta reduction to a");
                }

                // 5d. Nested delayed application with extra-arg beta reduction:
                // `?outer_b #[f] := ?p_b`, `?p_b := ?inner_b f a`, `?inner_b #[h] := ?q_b`, `?q_b := h`,
                // input `?outer_b (fun z => z)` -> `a` (not `(fun z => z) a`).
                let f_n = rt.elab().m.n("f_fn");
                let f_fv = rt.elab().m.push_local(f_n, un_ty, None, crate::expr::BI::Default, false);
                let f_id = rt.elab().m.fvar_id(f_fv);
                let h_n = rt.elab().m.n("h_fn");
                let h_fv = rt.elab().m.push_local(h_n, un_ty, None, crate::expr::BI::Default, false);
                let h_id = rt.elab().m.fvar_id(h_fv);
                let f_obj = constructors::mk_fvar(super::super::handles::fvar_name(&mut rt.host, f_id));
                let h_obj = constructors::mk_fvar(super::super::handles::fvar_name(&mut rt.host, h_id));

                let inner_b_e = rt.elab().m.new_mvar(ho_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(inner_b_id) = rt.elab().m.st_ref().get(inner_b_e) else { unreachable!() };
                let q_b_e = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(q_b_id) = rt.elab().m.st_ref().get(q_b_e) else { unreachable!() };
                rt.elab().m.assign_delayed(inner_b_id, vec![h_id], q_b_id);
                rt.elab().m.assign(q_b_id, h_fv);

                let outer_b_e = rt.elab().m.new_mvar(ho_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(outer_b_id) = rt.elab().m.st_ref().get(outer_b_e) else { unreachable!() };
                let p_b_e = rt.elab().m.new_mvar(prop_nat, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(p_b_id) = rt.elab().m.st_ref().get(p_b_e) else { unreachable!() };
                rt.elab().m.assign_delayed(outer_b_id, vec![f_id], p_b_id);
                let inner_b_f_a_nat = rt.elab().m.st().apps(inner_b_e, &[f_fv, a_fv]);
                rt.elab().m.assign(p_b_id, inner_b_f_a_nat);

                let outer_b_id_nat = rt.elab().m.st().app(outer_b_e, id_lam_nat);
                let ref_5d = rt.elab().m.instantiate_mvars(outer_b_id_nat);
                assert_eq!(ref_5d, a_fv, "native engine reduces nested delayed extra-arg beta to a");

                let outer_b_name = super::super::handles::mvar_name(&mut rt.host, outer_b_id);
                let inner_b_name = super::super::handles::mvar_name(&mut rt.host, inner_b_id);
                let p_b_name = super::super::handles::mvar_name(&mut rt.host, p_b_id);
                let q_b_name = super::super::handles::mvar_name(&mut rt.host, q_b_id);
                let inner_b_f = mk_app(rt, mk_mvar(inner_b_name.clone()), f_obj.clone()).unwrap();
                let inner_b_f_a_obj = mk_app(rt, inner_b_f, a_obj.clone()).unwrap();
                let mctx_5d = add_e(
                    add_e(
                        add_d(
                            add_d(mctx_assigned.clone(), inner_b_name, vec![h_obj.clone()], q_b_name.clone()),
                            outer_b_name.clone(),
                            vec![f_obj],
                            p_b_name.clone(),
                        ),
                        q_b_name,
                        h_obj,
                    ),
                    p_b_name,
                    inner_b_f_a_obj,
                );
                let outer_b_id_obj = mk_app(rt, mk_mvar(outer_b_name), id_lam_obj.clone()).unwrap();

                for (label, mc) in [("empty mctx", mctx.borrow()), ("populated mctx", mctx_5d.borrow())] {
                    let live_5d = instantiate_live_mvars_compress(rt, mc, outer_b_id_obj.borrow(), &mut Compressed::default()).unwrap();
                    assert!(eq(rt, live_5d.borrow(), a_obj.borrow(), false).unwrap(),
                        "5d ({label}): nested delayed application must substitute outer fvars before inner extra-arg beta");
                }

                // 5e. Pending write-back must invalidate Pass-1 cache and override stale Lean-context
                // direct assignments for the written-back pending mvar:
                // `?outer_e #[x] := ?p_e`, `?p_e := ?inner_e ?u`, `?inner_e #[y] := ?q_e`, `?q_e := fun z => z`,
                // `?m_dir := fun f => f a`. After `?outer_e b` writes back `?p_e := fun z => z`,
                // instantiating `?m_dir ?p_e` must retain `(fun z => z) a` (NOT reduce via stale `?p_e := ?inner_e ?u` to `a`).
                let inner_e_e = rt.elab().m.new_mvar(bin_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(inner_e_id) = rt.elab().m.st_ref().get(inner_e_e) else { unreachable!() };
                let q_e_e = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(q_e_id) = rt.elab().m.st_ref().get(q_e_e) else { unreachable!() };
                rt.elab().m.assign_delayed(inner_e_id, vec![y_id], q_e_id);
                rt.elab().m.assign(q_e_id, id_lam_nat);

                let outer_e_e = rt.elab().m.new_mvar(bin_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(outer_e_id) = rt.elab().m.st_ref().get(outer_e_e) else { unreachable!() };
                let p_e_e = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let crate::expr::E::MVar(p_e_id) = rt.elab().m.st_ref().get(p_e_e) else { unreachable!() };
                rt.elab().m.assign_delayed(outer_e_id, vec![fx_id], p_e_id);
                let inner_e_u_nat = rt.elab().m.st().app(inner_e_e, u_mvar);
                rt.elab().m.assign(p_e_id, inner_e_u_nat);

                let outer_e_b_nat = rt.elab().m.st().app(outer_e_e, b_fv);
                let m_dir_p_e_nat = rt.elab().m.st().app(m_dir_e, p_e_e);
                let snap_5e = rt.elab().m.save();
                let _ = rt.elab().m.instantiate_mvars(outer_e_b_nat);
                assert_eq!(rt.elab().m.assignment(p_e_id), Some(id_lam_nat),
                    "native engine writes back ?p_e := fun z => z");
                assert!(rt.elab().m.is_delayed_written_back(p_e_id),
                    "native engine write-back marks ?p_e");
                let ref_5e = rt.elab().m.instantiate_mvars(m_dir_p_e_nat);
                let exp_5e_nat = rt.elab().m.st().app(id_lam_nat, a_fv);
                assert_eq!(ref_5e, exp_5e_nat,
                    "native engine retains (fun z => z) a for ?m ?p after write-back");
                rt.elab().m.restore(snap_5e);
                assert!(!rt.elab().m.is_delayed_written_back(p_e_id),
                    "restore must clear ?p_e delayed write-back marker");

                let outer_e_name = super::super::handles::mvar_name(&mut rt.host, outer_e_id);
                let inner_e_name = super::super::handles::mvar_name(&mut rt.host, inner_e_id);
                let p_e_name = super::super::handles::mvar_name(&mut rt.host, p_e_id);
                let q_e_name = super::super::handles::mvar_name(&mut rt.host, q_e_id);
                let inner_e_u_obj = mk_app(rt, mk_mvar(inner_e_name.clone()), u_obj).unwrap();
                let mctx_5e = add_e(
                    add_e(
                        add_e(
                            add_d(
                                add_d(mctx_assigned.clone(), inner_e_name, vec![y_obj], q_e_name.clone()),
                                outer_e_name.clone(),
                                vec![fx_obj],
                                p_e_name.clone(),
                            ),
                            q_e_name,
                            id_lam_obj.clone(),
                        ),
                        p_e_name.clone(),
                        inner_e_u_obj,
                    ),
                    m_dir_name.clone(),
                    app_f_a_lam_obj,
                );
                let p_e_obj = mk_mvar(p_e_name.clone());
                let outer_e_b_obj = mk_app(rt, mk_mvar(outer_e_name), b_obj).unwrap();
                let m_dir_p_e_obj = mk_app(rt, mk_mvar(m_dir_name), p_e_obj.clone()).unwrap();
                let exp_5e_obj = mk_app(rt, id_lam_obj, a_obj).unwrap();

                for (label, mc) in [("empty mctx", mctx.borrow()), ("populated mctx", mctx_5e.borrow())] {
                    let snap = rt.elab().m.save();
                    assert!(!rt.elab().m.is_delayed_written_back(p_e_id));
                    // Pre-warm Pass-1 cache with `?p_e` before `?outer_e b` writes it back.
                    let _ = instantiate_live_mvars_compress(rt, mc, p_e_obj.borrow(), &mut Compressed::default()).unwrap();
                    let _ = instantiate_live_mvars_compress(rt, mc, outer_e_b_obj.borrow(), &mut Compressed::default()).unwrap();
                    assert_eq!(rt.elab().m.assignment(p_e_id), Some(id_lam_nat),
                        "5e ({label}): ?outer_e b must write back ?p_e := fun z => z");
                    assert!(rt.elab().m.is_delayed_written_back(p_e_id),
                        "5e ({label}): live write-back must mark ?p_e");
                    let live_5e = instantiate_live_mvars_compress(rt, mc, m_dir_p_e_obj.borrow(), &mut Compressed::default()).unwrap();
                    assert!(eq(rt, live_5e.borrow(), exp_5e_obj.borrow(), false).unwrap(),
                        "5e ({label}): ?m ?p after pending write-back must retain (fun z => z) a");
                    rt.elab().m.restore(snap);
                    assert!(!rt.elab().m.is_delayed_written_back(p_e_id),
                        "5e ({label}): restore must clear ?p_e write-back marker");
                }

                // 5f. Write-back marker rollback, snapshot replay, and `set_assignment` clearing
                // must preserve exact Lean pointer identity on restored or newly assigned values.
                let bvar0 = mk_bvar(rt, 0).unwrap();
                let fresh_lean_same = mk_binding(
                    rt, LAM, Obj::<lean::Name>::of_str("z"), prop.clone(), bvar0, 0,
                ).unwrap();
                let fresh_lean_new = constructors::mk_fvar(Obj::<lean::Name>::of_str("live.reassigned.ptr"));
                let mctx_5f_same = add_e(mctx_assigned.clone(), p_e_name.clone(), fresh_lean_same.clone());
                let mctx_5f_new = add_e(mctx_assigned, p_e_name, fresh_lean_new.clone());

                let snap_5f = rt.elab().m.save();
                let pt_before = rt.elab().m.point();
                let _ = instantiate_live_mvars_compress(rt, mctx_5e.borrow(), outer_e_b_obj.borrow(), &mut Compressed::default()).unwrap();
                assert!(rt.elab().m.is_delayed_written_back(p_e_id));
                let pt_after_wb = rt.elab().m.point();

                // Branch switch back to `pt_before`: marker cleared, Lean value retains exact pointer.
                rt.elab().m.goto_point(&pt_before);
                assert!(!rt.elab().m.is_delayed_written_back(p_e_id),
                    "5f: goto_point before write-back must clear marker");
                let r_before = instantiate_live_mvars_compress(rt, mctx_5f_same.borrow(), p_e_obj.borrow(), &mut Compressed::default()).unwrap();
                assert!(r_before.borrow().same(fresh_lean_same.borrow()),
                    "5f: restored state must retain exact Lean pointer");

                // Branch switch forward to `pt_after_wb`: marker replayed, `?m ?p` retains `(fun z => z) a`.
                rt.elab().m.goto_point(&pt_after_wb);
                assert!(rt.elab().m.is_delayed_written_back(p_e_id),
                    "5f: goto_point replay must restore write-back marker");
                let r_replayed = instantiate_live_mvars_compress(rt, mctx_5e.borrow(), m_dir_p_e_obj.borrow(), &mut Compressed::default()).unwrap();
                assert!(eq(rt, r_replayed.borrow(), exp_5e_obj.borrow(), false).unwrap(),
                    "5f: replayed write-back must still retain (fun z => z) a");

                // Reassignment with same native value clears marker and preserves exact Lean pointer;
                // rolling back restores the write-back marker.
                let snap_same = rt.elab().m.save();
                rt.elab().m.set_assignment(p_e_id, id_lam_nat);
                assert!(!rt.elab().m.is_delayed_written_back(p_e_id),
                    "5f: set_assignment(same) must clear write-back marker");
                let r_same = instantiate_live_mvars_compress(rt, mctx_5f_same.borrow(), p_e_obj.borrow(), &mut Compressed::default()).unwrap();
                assert!(r_same.borrow().same(fresh_lean_same.borrow()),
                    "5f: set_assignment(same) must preserve exact Lean pointer");
                rt.elab().m.restore(snap_same);
                assert!(rt.elab().m.is_delayed_written_back(p_e_id),
                    "5f: restoring set_assignment(same) must restore write-back marker");

                // Reassignment with distinct native value clears marker and preserves exact Lean pointer.
                rt.elab().m.set_assignment(p_e_id, b_fv);
                assert!(!rt.elab().m.is_delayed_written_back(p_e_id),
                    "5f: set_assignment(new) must clear write-back marker");
                let r_new = instantiate_live_mvars_compress(rt, mctx_5f_new.borrow(), p_e_obj.borrow(), &mut Compressed::default()).unwrap();
                assert!(r_new.borrow().same(fresh_lean_new.borrow()),
                    "5f: set_assignment(new) must preserve exact Lean pointer");
                rt.elab().m.restore(snap_5f);
                assert!(!rt.elab().m.is_delayed_written_back(p_e_id));

                // 5g. `native_covers_mctx` + root/outer-Pass-2 native fast path:
                // - Resolves native delayed K_EXPR handles natively even when `lean_assigned_values = true`
                //   and `mctx` has unrelated assignments.
                // - Bails to Lean Pass 1/2 whenever `mctx` assigns a reachable unassigned expr/level mvar,
                //   directly overrides a native delayed mvar, or differs from the engine's assignment.
                // - Preserves two-pass beta ordering on mixed Lean + native K_EXPR applications.
                let snap_5g = rt.elab().m.save();
                rt.host.hs.lean_assigned_values = true;
                let prop_nat_g = rt.elab().m.st().sort(crate::level::LevelStore::ZERO);
                let fv_g = rt.elab().m.push_local(
                    crate::name::Name::ANON, prop_nat_g, None, crate::expr::BI::Default, false,
                );
                let crate::expr::E::FVar(fv_g_id) = rt.elab().m.st_ref().get(fv_g) else { unreachable!() };
                let d_g = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::Natural);
                let p_g = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let u_g = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let d_g_id = match rt.elab().m.st_ref().get(d_g) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let p_g_id = match rt.elab().m.st_ref().get(p_g) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let u_g_id = match rt.elab().m.st_ref().get(u_g) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign_delayed(d_g_id, vec![fv_g_id], p_g_id);
                rt.elab().m.assign(p_g_id, fv_g);
                let d_g_b_nat = rt.elab().m.st().app(d_g, b_fv);
                let d_g_b_handle = super::super::boundary::lean_expr(&mut rt.host, d_g_b_nat);
                let b_obj_g = lean_term(rt, b_fv).unwrap();
                let a_obj_g = lean_term(rt, a_fv).unwrap();
                let r_5g_native = instantiate_mvars_in(rt, mctx_5e.borrow(), d_g_b_handle.borrow()).unwrap();
                assert!(eq(rt, r_5g_native.borrow(), b_obj_g.borrow(), false).unwrap(),
                    "5g.1: native delayed K_EXPR resolves natively under non-empty mctx");

                // 5g.2: pending goal mentions `?u_g`, unassigned natively but assigned in `mctx.e_assignment`.
                rt.elab().m.set_assignment(p_g_id, u_g);
                let u_g_name = super::super::handles::mvar_name(&mut rt.host, u_g_id);
                let mctx_5g_u = add_e(mctx.clone(), u_g_name, b_obj_g.clone());
                let d_g_a_nat = rt.elab().m.st().app(d_g, a_fv);
                let d_g_a_handle = super::super::boundary::lean_expr(&mut rt.host, d_g_a_nat);
                let r_5g_u = instantiate_mvars_in(rt, mctx_5g_u.borrow(), d_g_a_handle.borrow()).unwrap();
                assert!(eq(rt, r_5g_u.borrow(), b_obj_g.borrow(), false).unwrap(),
                    "5g.2: reachable unassigned mvar in mctx.e_assignment must be resolved");

                // 5g.3: `mctx.e_assignment` directly overrides a native delayed mvar.
                let d_g_name = super::super::handles::mvar_name(&mut rt.host, d_g_id);
                let const_b_lam = mk_binding(rt, LAM, Obj::<lean::Name>::of_str("_"), prop.clone(), b_obj_g.clone(), 0).unwrap();
                let mctx_5g_override = add_e(mctx.clone(), d_g_name, const_b_lam);
                let r_5g_ov = instantiate_mvars_in(rt, mctx_5g_override.borrow(), d_g_a_handle.borrow()).unwrap();
                assert!(eq(rt, r_5g_ov.borrow(), b_obj_g.borrow(), false).unwrap(),
                    "5g.3: direct mctx.e_assignment overriding native delayed mvar must apply");

                // 5g.4: unassigned native level mvar assigned in `mctx.l_assignment`.
                let ul_g = rt.elab().m.new_lmvar();
                let crate::level::LNode::MVar(ul_g_id) = rt.elab().m.st_ref().lv.get(ul_g) else { unreachable!() };
                let sort_ul_nat = rt.elab().m.st().sort(ul_g);
                let sort_ul_handle = super::super::boundary::lean_expr(&mut rt.host, sort_ul_nat);
                let ul_g_name = super::super::handles::level_name(&mut rt.host, ul_g_id);
                let l_one_g = constructors::mk_level_succ(rt, Obj::<lean::Level>::zero_impl()).unwrap();
                let sort_one_g = constructors::mk_sort(rt, l_one_g.clone()).unwrap();
                let mctx_5g_l = super::super::state::assign_level(mctx.clone(), ul_g_name.borrow(), l_one_g);
                let r_5g_l = instantiate_mvars_in(rt, mctx_5g_l.borrow(), sort_ul_handle.borrow()).unwrap();
                assert!(eq(rt, r_5g_l.borrow(), sort_one_g.borrow(), false).unwrap(),
                    "5g.4: unassigned native lmvar assigned in mctx.l_assignment must resolve");

                // 5g.5: mixed representation — Lean-owned `?m_mix := fun f => f a` applied to a
                // native `K_EXPR` handle `?d_mix b` (`?d_mix #[x] := ?p_mix`, `?p_mix := fun z => z`).
                // Pass 1 must leave `?d_mix b` unexpanded so beta-reduction forms `?d_mix b a` and
                // Pass 2 reduces to `a` (not `(fun z => z) a`).
                let d_mix = rt.elab().m.new_mvar(bin_ty, crate::meta::MKind::SyntheticOpaque);
                let p_mix = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let d_mix_id = match rt.elab().m.st_ref().get(d_mix) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let p_mix_id = match rt.elab().m.st_ref().get(p_mix) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign_delayed(d_mix_id, vec![fv_g_id], p_mix_id);
                rt.elab().m.assign(p_mix_id, id_lam_nat);
                let d_mix_b_nat = rt.elab().m.st().app(d_mix, b_fv);
                let d_mix_b_handle = super::super::boundary::lean_expr(&mut rt.host, d_mix_b_nat);
                let m_mix_name = Obj::<lean::Name>::of_str("_lean_only_mix_m");
                let b0_mix = mk_bvar(rt, 0).unwrap();
                let f_a_mix = mk_app(rt, b0_mix, a_obj_g.clone()).unwrap();
                let lam_f_a_mix = mk_binding(rt, LAM, Obj::<lean::Name>::of_str("f"), prop.clone(), f_a_mix, 0).unwrap();
                let mctx_mix = add_e(mctx.clone(), m_mix_name.clone(), lam_f_a_mix);
                let mix_app = mk_app(rt, mk_mvar(m_mix_name), d_mix_b_handle).unwrap();
                for lf in [false, true] {
                    rt.host.hs.lean_assigned_values = lf;
                    let r_mix = instantiate_live_mvars_compress(rt, mctx_mix.borrow(), mix_app.borrow(), &mut Compressed::default()).unwrap();
                    assert!(eq(rt, r_mix.borrow(), a_obj_g.borrow(), false).unwrap(),
                        "5g.5 (lean_first={lf}): mixed Lean ?m (K_EXPR ?d b) must reduce to a");
                }
                rt.host.hs.lean_assigned_values = true;

                // 5g.6: saved context assigns `?m_diff := A` while current engine assigns `?m_diff := B`.
                // `instantiate_mvars_in` with `lean_assigned_values = true` must preserve saved `A`.
                let m_diff = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let m_diff_id = match rt.elab().m.st_ref().get(m_diff) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign(m_diff_id, b_fv);
                let m_diff_name = super::super::handles::mvar_name(&mut rt.host, m_diff_id);
                let m_diff_handle = super::super::boundary::lean_expr(&mut rt.host, m_diff);
                let mctx_saved_a = add_e(mctx.clone(), m_diff_name, a_obj_g.clone());
                let r_diff = instantiate_mvars_in(rt, mctx_saved_a.borrow(), m_diff_handle.borrow()).unwrap();
                assert!(eq(rt, r_diff.borrow(), a_obj_g.borrow(), false).unwrap(),
                    "5g.6: saved context assignment A must override differing engine assignment B");

                // 5g.7: unassigned pending goal `?p_ch` that itself has a delayed assignment `?p_ch #[y] := ?q_ch`
                // whose pending `?q_ch` is assigned only in `mctx.e_assignment`, with `?p_ch` also occurring
                // independently in the root.
                let d_ch = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::Natural);
                let p_ch = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::Natural);
                let q_ch = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let d_ch_id = match rt.elab().m.st_ref().get(d_ch) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let p_ch_id = match rt.elab().m.st_ref().get(p_ch) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let q_ch_id = match rt.elab().m.st_ref().get(q_ch) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign_delayed(d_ch_id, vec![fv_g_id], p_ch_id);
                rt.elab().m.assign_delayed(p_ch_id, vec![fv_g_id], q_ch_id);
                let q_ch_name = super::super::handles::mvar_name(&mut rt.host, q_ch_id);
                let mctx_ch = add_e(mctx.clone(), q_ch_name, b_obj_g.clone());
                let p_ch_a = rt.elab().m.st().app(p_ch, a_fv);
                let d_ch_a = rt.elab().m.st().app(d_ch, a_fv);
                let pair_ch = rt.elab().m.st().app(d_ch_a, p_ch_a);
                let pair_ch_handle = super::super::boundary::lean_expr(&mut rt.host, pair_ch);
                let d_ch_a_handle = super::super::boundary::lean_expr(&mut rt.host, d_ch_a);
                let exp_pair_ch = mk_app(rt, d_ch_a_handle, b_obj_g.clone()).unwrap();
                let r_ch = instantiate_mvars_in(rt, mctx_ch.borrow(), pair_ch_handle.borrow()).unwrap();
                assert!(eq(rt, r_ch.borrow(), exp_pair_ch.borrow(), false).unwrap(),
                    "5g.7: chained delayed pending goal must traverse into ?q_ch assigned in mctx");

                // 5g.8: shared Pass-2 resolvability across mixed Lean outer `pair` with native
                // `K_EXPR` delayed subtrees (`?outer a`, `?outer b`): neither subtree may resolve
                // during the first call, even though the first writes back `?p_e := fun z => z`.
                let snap_5g8 = rt.elab().m.save();
                let outer_a_nat = rt.elab().m.st().app(outer_e_e, a_fv);
                let outer_a_handle = super::super::boundary::lean_expr(&mut rt.host, outer_a_nat);
                let outer_b_handle = super::super::boundary::lean_expr(&mut rt.host, outer_e_b_nat);
                let pair_head = constructors::mk_const(rt, Obj::<lean::Name>::of_str("Pair"), Obj::list_of(std::iter::empty())).unwrap();
                let pair_ab_1 = mk_app(rt, pair_head, outer_a_handle.clone()).unwrap();
                let pair_ab_mixed = mk_app(rt, pair_ab_1, outer_b_handle.clone()).unwrap();
                let r_5g8 = instantiate_live_mvars_compress(rt, mctx.borrow(), pair_ab_mixed.borrow(), &mut Compressed::default()).unwrap();
                assert!(eq(rt, r_5g8.borrow(), pair_ab_mixed.borrow(), false).unwrap(),
                    "5g.8: both K_EXPR subtrees must stay unresolved during the write-back call");
                assert_eq!(rt.elab().m.assignment(p_e_id), Some(id_lam_nat),
                    "5g.8: write-back of ?p_e must still occur");
                rt.elab().m.restore(snap_5g8);

                // 5g.9: saved pending assignment takes precedence over a differing engine pending
                // assignment when `lean_assigned_values = true`.
                let d_sp = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::Natural);
                let p_sp = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let d_sp_id = match rt.elab().m.st_ref().get(d_sp) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let p_sp_id = match rt.elab().m.st_ref().get(p_sp) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign_delayed(d_sp_id, vec![fv_g_id], p_sp_id);
                rt.elab().m.assign(p_sp_id, b_fv);
                let p_sp_name = super::super::handles::mvar_name(&mut rt.host, p_sp_id);
                let mctx_saved_pend = add_e(mctx.clone(), p_sp_name, a_obj_g.clone());
                let d_sp_a_nat = rt.elab().m.st().app(d_sp, b_fv);
                let d_sp_a_handle = super::super::boundary::lean_expr(&mut rt.host, d_sp_a_nat);
                rt.host.hs.lean_assigned_values = true;
                let r_5g9 = instantiate_mvars_in(rt, mctx_saved_pend.borrow(), d_sp_a_handle.borrow()).unwrap();
                assert!(eq(rt, r_5g9.borrow(), a_obj_g.borrow(), false).unwrap(),
                    "5g.9: saved pending assignment A must take precedence over engine B");

                // 5g.10: diverging saved assignment during unresolvable pending normalization must
                // not write back into native `rt.elab().m` (subsequent empty-context calls still
                // observe native B, and saved-context calls still observe saved A).
                let snap_5g10 = rt.elab().m.save();
                let inner_10 = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let q_10 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                let outer_10 = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let p_10 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                let inner_10_id = match rt.elab().m.st_ref().get(inner_10) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let q_10_id = match rt.elab().m.st_ref().get(q_10) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let outer_10_id = match rt.elab().m.st_ref().get(outer_10) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let p_10_id = match rt.elab().m.st_ref().get(p_10) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign_delayed(inner_10_id, vec![fv_g_id], q_10_id);
                rt.elab().m.assign(q_10_id, b_fv);
                rt.elab().m.assign_delayed(outer_10_id, vec![fv_g_id], p_10_id);
                let inner_10_u = rt.elab().m.st().app(inner_10, u_mvar);
                rt.elab().m.assign(p_10_id, inner_10_u);
                let q_10_name = super::super::handles::mvar_name(&mut rt.host, q_10_id);
                let mctx_10_saved = add_e(mctx.clone(), q_10_name, a_obj_g.clone());
                let outer_10_b_nat = rt.elab().m.st().app(outer_10, b_fv);
                let outer_10_b_handle = super::super::boundary::lean_expr(&mut rt.host, outer_10_b_nat);
                rt.host.hs.lean_assigned_values = true;
                let r_10_first = instantiate_live_mvars_compress(rt, mctx_10_saved.borrow(), outer_10_b_handle.borrow(), &mut Compressed::default()).unwrap();
                assert!(eq(rt, r_10_first.borrow(), outer_10_b_handle.borrow(), false).unwrap(),
                    "5g.10: unresolvable ?outer_10 b must remain unchanged on first call");
                assert_eq!(rt.elab().m.assignment(p_10_id), Some(inner_10_u),
                    "5g.10: diverging saved ?q := A must not corrupt native ?p_10");
                let r_10_empty_1 = instantiate_live_mvars_compress(rt, mctx.borrow(), outer_10_b_handle.borrow(), &mut Compressed::default()).unwrap();
                assert!(eq(rt, r_10_empty_1.borrow(), outer_10_b_handle.borrow(), false).unwrap());
                assert_eq!(rt.elab().m.assignment(p_10_id), Some(b_fv),
                    "5g.10: empty-context call normalizes native ?p_10 to native B");
                let r_10_empty_2 = instantiate_live_mvars_compress(rt, mctx.borrow(), outer_10_b_handle.borrow(), &mut Compressed::default()).unwrap();
                assert!(eq(rt, r_10_empty_2.borrow(), b_obj_g.borrow(), false).unwrap(),
                    "5g.10: subsequent empty-context call must observe native B, not saved A");
                rt.elab().m.restore(snap_5g10);

                // 5g.11: transitive saved precedence across Pass 1 (2 hops deep):
                // `?d_11 #[x] := ?p_11`, native `?p_11 := ?r_11`, `?r_11 := ?q_11`, `?q_11 := B`,
                // saved `?q_11 := A` (no saved `?p_11` or `?r_11`).
                // Neither `check_delayed_mvar_pass1` nor `direct_mvar_val(?r_11)` may collapse `?q_11` to `B`.
                let d_11 = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::Natural);
                let p_11 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let r_11 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let q_11 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let d_11_id = match rt.elab().m.st_ref().get(d_11) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let p_11_id = match rt.elab().m.st_ref().get(p_11) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let r_11_id = match rt.elab().m.st_ref().get(r_11) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let q_11_id = match rt.elab().m.st_ref().get(q_11) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign_delayed(d_11_id, vec![fv_g_id], p_11_id);
                rt.elab().m.assign(p_11_id, r_11);
                rt.elab().m.assign(r_11_id, q_11);
                rt.elab().m.assign(q_11_id, b_fv);
                let q_11_name = super::super::handles::mvar_name(&mut rt.host, q_11_id);
                let mctx_11_saved = add_e(mctx.clone(), q_11_name, a_obj_g.clone());
                let d_11_b_nat = rt.elab().m.st().app(d_11, b_fv);
                let d_11_b_handle = super::super::boundary::lean_expr(&mut rt.host, d_11_b_nat);
                rt.host.hs.lean_assigned_values = true;
                let r_5g11 = instantiate_mvars_in(rt, mctx_11_saved.borrow(), d_11_b_handle.borrow()).unwrap();
                assert!(eq(rt, r_5g11.borrow(), a_obj_g.borrow(), false).unwrap(),
                    "5g.11: transitive saved ?q_11 := A must take precedence over native B");
                assert_eq!(rt.elab().m.assignment(p_11_id), Some(r_11),
                    "5g.11: Pass 1 must not rewrite native ?p_11 to B under diverging saved context");

                // 5g.12: saved override on the pending goal itself (`?p_12 := ?z_12`, unassigned)
                // must not be masked by write-back of native `?p_12 := ?inner_12 ?u`.
                let snap_5g12 = rt.elab().m.save();
                let inner_12 = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let q_12 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                let outer_12 = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let p_12 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                let z_12 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let inner_12_id = match rt.elab().m.st_ref().get(inner_12) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let q_12_id = match rt.elab().m.st_ref().get(q_12) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let outer_12_id = match rt.elab().m.st_ref().get(outer_12) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let p_12_id = match rt.elab().m.st_ref().get(p_12) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let z_12_id = match rt.elab().m.st_ref().get(z_12) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign_delayed(inner_12_id, vec![fv_g_id], q_12_id);
                rt.elab().m.assign(q_12_id, b_fv);
                rt.elab().m.assign_delayed(outer_12_id, vec![fv_g_id], p_12_id);
                let inner_12_u = rt.elab().m.st().app(inner_12, u_mvar);
                rt.elab().m.assign(p_12_id, inner_12_u);
                let p_12_name = super::super::handles::mvar_name(&mut rt.host, p_12_id);
                let z_12_name = super::super::handles::mvar_name(&mut rt.host, z_12_id);
                let z_12_obj = mk_mvar(z_12_name);
                let p_12_obj = mk_mvar(p_12_name.clone());
                let mctx_12_saved = add_e(mctx.clone(), p_12_name, z_12_obj.clone());
                let outer_12_b_nat = rt.elab().m.st().app(outer_12, b_fv);
                let outer_12_b_handle = super::super::boundary::lean_expr(&mut rt.host, outer_12_b_nat);
                rt.host.hs.lean_assigned_values = true;
                let _ = instantiate_live_mvars_compress(rt, mctx_12_saved.borrow(), outer_12_b_handle.borrow(), &mut Compressed::default()).unwrap();
                assert!(!rt.elab().m.is_delayed_written_back(p_12_id),
                    "5g.12: saved ?p_12 := ?z_12 must prevent write-back marking on ?p_12");
                let r_12_p = instantiate_live_mvars_compress(rt, mctx_12_saved.borrow(), p_12_obj.borrow(), &mut Compressed::default()).unwrap();
                assert!(eq(rt, r_12_p.borrow(), z_12_obj.borrow(), false).unwrap(),
                    "5g.12: subsequent lookup of ?p_12 under saved context must still observe ?z_12");
                rt.elab().m.restore(snap_5g12);

                // 5g.13: Synced non-external Lean assignments match native coverage in
                // `instantiate_mvars_in` (`require_pointer_identity = false`), while
                // `instantiate_live_mvars` (`require_pointer_identity = true`) still preserves
                // the exact Lean pointer identity. Also verify `check_delayed_mvar_pass1` does
                // not write back a native pending goal whose own saved assignment overrides it.
                let snap_5g13 = rt.elab().m.save();
                let sync_m = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let sync_m_id = match rt.elab().m.st_ref().get(sync_m) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign(sync_m_id, a_fv);
                let sync_m_name = super::super::handles::mvar_name(&mut rt.host, sync_m_id);
                let crate::expr::E::FVar(a_fv_id) = rt.elab().m.st_ref().get(a_fv) else { unreachable!() };
                let a_fv_name = super::super::handles::fvar_name(&mut rt.host, a_fv_id);
                let a_plain = mk_fvar(a_fv_name);
                let mctx_13_sync = add_e(mctx.clone(), sync_m_name.clone(), a_plain.clone());
                let sync_m_obj = mk_mvar(sync_m_name);
                rt.host.hs.lean_assigned_values = true;
                // `instantiate_live_mvars` must preserve `a_plain`'s exact pointer identity.
                let r_13_live = instantiate_live_mvars_compress(rt, mctx_13_sync.borrow(), sync_m_obj.borrow(), &mut Compressed::default()).unwrap();
                assert!(r_13_live.borrow().same(a_plain.borrow()),
                    "5g.13: instantiate_live_mvars must preserve exact Lean pointer identity");
                // `instantiate_mvars_in` must treat synced non-external `a_plain` as covered
                // (returning an expression equal to `a_plain`) and also resolve non-external
                // wrappers around native delayed applications.
                let r_13_in = instantiate_mvars_in(rt, mctx_13_sync.borrow(), sync_m_obj.borrow()).unwrap();
                assert!(eq(rt, r_13_in.borrow(), a_plain.borrow(), false).unwrap(),
                    "5g.13: instantiate_mvars_in must match synced non-external assignment");
                let del_13 = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let pend_13 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                let q_13 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let del_13_id = match rt.elab().m.st_ref().get(del_13) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let pend_13_id = match rt.elab().m.st_ref().get(pend_13) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let q_13_id = match rt.elab().m.st_ref().get(q_13) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign_delayed(del_13_id, vec![fv_g_id], pend_13_id);
                rt.elab().m.assign(pend_13_id, q_13);
                rt.elab().m.assign(q_13_id, b_fv);
                let pend_13_name = super::super::handles::mvar_name(&mut rt.host, pend_13_id);
                let mctx_13_ov = add_e(mctx.clone(), pend_13_name, a_plain.clone());
                let del_13_name = super::super::handles::mvar_name(&mut rt.host, del_13_id);
                let del_13_app = mk_app(rt, mk_mvar(del_13_name), a_plain.clone()).unwrap();
                let r_13_ov = instantiate_mvars_in(rt, mctx_13_ov.borrow(), del_13_app.borrow()).unwrap();
                assert!(eq(rt, r_13_ov.borrow(), a_plain.borrow(), false).unwrap(),
                    "5g.13: saved pending override must win without prenorm write-back");
                assert!(!rt.elab().m.is_delayed_written_back(pend_13_id),
                    "5g.13: check_delayed_mvar_pass1 must not mark overridden pending goal written back");
                rt.elab().m.restore(snap_5g13);

                // 5g.14: Path-compressed native assignments (`reassign_compressed`):
                // Native `?p_14 := ?q_14`, `?q_14 := b`; native `instantiate_mvars(?p_14)` compresses
                // `?p_14` to `b` while saved `mctx` still holds `?p_14 := K_EXPR(?q_14)`.
                // (a) Without overriding `?q_14`, `native_covers_mctx` covers `?p_14` and returns `b`.
                // (b) When `mctx` overrides `?q_14 := a`, traversing `e_lean = ?q_14` catches the
                //     override and `instantiate_mvars_in` returns `a` (not compressed `b`).
                // (c) When native `set_assignment(?q_14, a)` overwrites `?q_14`, `compressed_from`
                //     is cleared and `instantiate_mvars_in` returns `a`.
                let snap_5g14 = rt.elab().m.save();
                let p_14 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let q_14 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let p_14_id = match rt.elab().m.st_ref().get(p_14) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let q_14_id = match rt.elab().m.st_ref().get(q_14) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign(p_14_id, q_14);
                rt.elab().m.assign(q_14_id, b_fv);
                let p_14_name = super::super::handles::mvar_name(&mut rt.host, p_14_id);
                let q_14_name = super::super::handles::mvar_name(&mut rt.host, q_14_id);
                let q_14_handle = super::super::boundary::lean_expr(&mut rt.host, q_14);
                let p_14_handle = super::super::boundary::lean_expr(&mut rt.host, p_14);
                let mctx_14_pre = add_e(mctx.clone(), p_14_name.clone(), q_14_handle.clone());
                let mctx_14_ov = add_e(mctx_14_pre.clone(), q_14_name, a_obj_g.clone());
                let snap_14_pre_comp = rt.elab().m.save();
                // Path-compress `?p_14` from `?q_14` to `b_fv` inside native `m`.
                let comp_14 = rt.elab().m.instantiate_mvars(p_14);
                assert_eq!(comp_14, b_fv);
                assert!(
                    rt.elab().m.compressed_from_epoch(p_14_id, q_14).is_some(),
                    "5g.14: path-compression must record ?q_14 as predecessor of ?p_14"
                );
                // (f) Snapshot replay preserves compression history across restore + goto.
                let snap_14_obj = rt.elab().m.snapshot(&snap_14_pre_comp);
                rt.elab().m.restore(snap_14_pre_comp.clone());
                assert_eq!(rt.elab().m.compressed_from_epoch(p_14_id, q_14), None,
                    "5g.14f: restore before compression must clear compressed_from");
                rt.elab().m.goto(&snap_14_pre_comp, &snap_14_obj);
                assert!(
                    rt.elab().m.compressed_from_epoch(p_14_id, q_14).is_some(),
                    "5g.14f: snapshot replay must restore compressed_from"
                );
                // Fresh unrelated assignment after compression must NOT block coverage of `?p_14`
                // (even if `?p_14`'s assignment still had mvars or delayed mvars).
                let unrel_14 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let unrel_14_id = match rt.elab().m.st_ref().get(unrel_14) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign(unrel_14_id, a_fv);
                rt.host.hs.lean_assigned_values = true;
                // (a) Saved `?p_14 := ?q_14` with no override on `?q_14` is covered natively.
                assert!(native_covers_mctx(
                    rt, mctx_14_pre.borrow(), p_14, false, true, true, true, false, None,
                ), "5g.14a: path-compressed ?p_14 with matching ?q_14 must be covered across unrelated assigns");
                let r_14a = instantiate_mvars_in(rt, mctx_14_pre.borrow(), p_14_handle.borrow()).unwrap();
                assert!(eq(rt, r_14a.borrow(), b_obj_g.borrow(), false).unwrap(),
                    "5g.14a: path-compressed ?p_14 must instantiate to b");
                // (b) Saved `?p_14 := ?q_14` plus saved `?q_14 := a` must NOT be covered and must return `a`.
                assert!(!native_covers_mctx(
                    rt, mctx_14_ov.borrow(), p_14, false, true, true, true, false, None,
                ), "5g.14b: saved override on ?q_14 inside e_lean must block coverage");
                let r_14b = instantiate_mvars_in(rt, mctx_14_ov.borrow(), p_14_handle.borrow()).unwrap();
                assert!(eq(rt, r_14b.borrow(), a_obj_g.borrow(), false).unwrap(),
                    "5g.14b: saved override on ?q_14 must produce a, not compressed b");
                // (c) Overwriting native `?q_14 := a` invalidates the prior path-compression.
                rt.elab().m.set_assignment(q_14_id, a_fv);
                assert_eq!(rt.elab().m.compressed_from_epoch(p_14_id, q_14), None,
                    "5g.14c: set_assignment overwrite must invalidate compressed_from");
                let r_14c = instantiate_mvars_in(rt, mctx_14_pre.borrow(), p_14_handle.borrow()).unwrap();
                assert!(eq(rt, r_14c.borrow(), a_obj_g.borrow(), false).unwrap(),
                    "5g.14c: after overwriting ?q_14 := a, saved ?p_14 := ?q_14 must produce a");
                rt.elab().m.restore(snap_5g14);

                // 5g.14d: Fresh assignment to a mvar reachable from `e_lean` after compression
                // changes beta reduction; `assigned_at(?u) > ep_as` must reject coverage both
                // before and after ground recompression.
                let snap_5g14d = rt.elab().m.save();
                let p_14d = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let m_14d = rt.elab().m.new_mvar(bin_ty, crate::meta::MKind::Natural);
                let u_14d = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::Natural);
                let p_14d_id = match rt.elab().m.st_ref().get(p_14d) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let m_14d_id = match rt.elab().m.st_ref().get(m_14d) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let u_14d_id = match rt.elab().m.st_ref().get(u_14d) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let b0_nat = rt.elab().m.st().bvar(0);
                let f_a_nat = rt.elab().m.st().app(b0_nat, a_fv);
                let lam_f_a_nat = rt.elab().m.st().lam(crate::name::Name::ANON, crate::expr::BI::Default, un_ty, f_a_nat);
                let m_u_nat = rt.elab().m.st().app(m_14d, u_14d);
                rt.elab().m.assign(m_14d_id, lam_f_a_nat);
                rt.elab().m.assign(p_14d_id, m_u_nat);
                let p_14d_name = super::super::handles::mvar_name(&mut rt.host, p_14d_id);
                let m_u_handle = super::super::boundary::lean_expr(&mut rt.host, m_u_nat);
                let p_14d_handle = super::super::boundary::lean_expr(&mut rt.host, p_14d);
                let mctx_14d = add_e(mctx.clone(), p_14d_name, m_u_handle);
                // Compress `?p_14d` to `?u_14d a` while `?u_14d` is unassigned.
                let comp_14d = rt.elab().m.instantiate_mvars(p_14d);
                let u_a_nat = rt.elab().m.st().app(u_14d, a_fv);
                assert_eq!(comp_14d, u_a_nat);
                // Now freshly assign `?u_14d := fun z => z`.
                rt.elab().m.assign(u_14d_id, id_lam_nat);
                rt.host.hs.lean_assigned_values = true;
                assert!(!native_covers_mctx(
                    rt, mctx_14d.borrow(), p_14d, false, true, true, true, false, None,
                ), "5g.14d: fresh assignment to reachable ?u_14d must block coverage");
                let r_14d = instantiate_mvars_in(rt, mctx_14d.borrow(), p_14d_handle.borrow()).unwrap();
                let id_a_nat = rt.elab().m.st().app(id_lam_nat, a_fv);
                let id_a_obj = lean_term(rt, id_a_nat).unwrap();
                assert!(eq(rt, r_14d.borrow(), id_a_obj.borrow(), false).unwrap(),
                    "5g.14d: saved ?p := ?m ?u must yield (fun z => z) a, not reduced a");
                // Recompressing `?p_14d` to ground `a` must NOT bypass `assigned_at(?u) > ep_as`.
                let recomp_14d = rt.elab().m.instantiate_mvars(p_14d);
                assert_eq!(recomp_14d, a_fv);
                assert!(!native_covers_mctx(
                    rt, mctx_14d.borrow(), p_14d, false, true, true, true, false, None,
                ), "5g.14d: recompressed ?p must still not cover saved ?m ?u");
                let r_14d_recomp = instantiate_mvars_in(rt, mctx_14d.borrow(), p_14d_handle.borrow()).unwrap();
                assert!(eq(rt, r_14d_recomp.borrow(), id_a_obj.borrow(), false).unwrap(),
                    "5g.14d: after ground recompression, saved ?p := ?m ?u must still yield (fun z => z) a");
                rt.elab().m.restore(snap_5g14d);

                // 5g.14e: Dropped mvar inside `e_lean` that is later delayed-assigned has
                // `assigned_at(?u) > ep_as`, rejecting coverage.
                let snap_5g14e = rt.elab().m.save();
                let p_14e = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let k_14e = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::Natural);
                let u_14e = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let q_14e = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                let p_14e_id = match rt.elab().m.st_ref().get(p_14e) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let k_14e_id = match rt.elab().m.st_ref().get(k_14e) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let u_14e_id = match rt.elab().m.st_ref().get(u_14e) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let q_14e_id = match rt.elab().m.st_ref().get(q_14e) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let lam_drop_b = rt.elab().m.st().lam(crate::name::Name::ANON, crate::expr::BI::Default, un_ty, b_fv);
                let k_u_nat = rt.elab().m.st().app(k_14e, u_14e);
                rt.elab().m.assign(k_14e_id, lam_drop_b);
                rt.elab().m.assign(p_14e_id, k_u_nat);
                let p_14e_name = super::super::handles::mvar_name(&mut rt.host, p_14e_id);
                let k_u_handle = super::super::boundary::lean_expr(&mut rt.host, k_u_nat);
                let mctx_14e = add_e(mctx.clone(), p_14e_name, k_u_handle);
                assert_eq!(rt.elab().m.instantiate_mvars(p_14e), b_fv);
                rt.elab().m.assign_delayed(u_14e_id, vec![fv_g_id], q_14e_id);
                rt.elab().m.assign(q_14e_id, a_fv);
                rt.host.hs.lean_assigned_values = true;
                assert!(!native_covers_mctx(
                    rt, mctx_14e.borrow(), p_14e, false, true, true, true, false, None,
                ), "5g.14e: later delayed assignment on dropped ?u_14e must block coverage");
                rt.elab().m.restore(snap_5g14e);

                // 5g.14g: Nested metavariable recompressed after outer compression epoch `E`.
                // `?f := fun y => y a`, `?a := ?b b`, `?p := ?f ?a`; `mctx` holds `?p := ?f ?a`.
                // Compressing `?p` at epoch `E` gives `?b b a`. Assigning `?b := fun _ w => w` at
                // `E+1` and then compressing `?a := fun w => w` MUST stamp `massign_epoch[?a] = E+1`
                // so `native_covers_mctx(?p)` still rejects and repeated `instantiate_mvars_in`
                // calls both yield `(fun w => w) a` (not reduced `a`).
                let snap_5g14g = rt.elab().m.save();
                let bin_prop_ty = rt.elab().m.st().pi(crate::name::Name::ANON, crate::expr::BI::Default, prop_nat_g, un_ty);
                let f_14g = rt.elab().m.new_mvar(bin_ty, crate::meta::MKind::Natural);
                let b_14g = rt.elab().m.new_mvar(bin_prop_ty, crate::meta::MKind::Natural);
                let a_14g = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::Natural);
                let p_14g = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let f_14g_id = match rt.elab().m.st_ref().get(f_14g) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let b_14g_id = match rt.elab().m.st_ref().get(b_14g) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let a_14g_id = match rt.elab().m.st_ref().get(a_14g) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let p_14g_id = match rt.elab().m.st_ref().get(p_14g) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let b0_14g = rt.elab().m.st().bvar(0);
                let y_a_14g = rt.elab().m.st().app(b0_14g, a_fv);
                let lam_y_a = rt.elab().m.st().lam(crate::name::Name::ANON, crate::expr::BI::Default, un_ty, y_a_14g);
                let b_b_14g = rt.elab().m.st().app(b_14g, b_fv);
                let f_a_14g = rt.elab().m.st().app(f_14g, a_14g);
                rt.elab().m.assign(f_14g_id, lam_y_a);
                rt.elab().m.assign(a_14g_id, b_b_14g);
                rt.elab().m.assign(p_14g_id, f_a_14g);
                let p_14g_name = super::super::handles::mvar_name(&mut rt.host, p_14g_id);
                let f_a_14g_handle = super::super::boundary::lean_expr(&mut rt.host, f_a_14g);
                let p_14g_handle = super::super::boundary::lean_expr(&mut rt.host, p_14g);
                let mctx_14g = add_e(mctx.clone(), p_14g_name, f_a_14g_handle);
                // Compress `?p_14g` at epoch `E`: `?p_14g := ?b_14g b a`.
                let comp_p_14g = rt.elab().m.instantiate_mvars(p_14g);
                let b_b_a_14g = rt.elab().m.st().app(b_b_14g, a_fv);
                assert_eq!(comp_p_14g, b_b_a_14g);
                // Assign `?b_14g := fun _ w => w` at epoch `E+1`.
                let lam_snd_14g = rt.elab().m.st().lam(crate::name::Name::ANON, crate::expr::BI::Default, prop_nat_g, id_lam_nat);
                rt.elab().m.assign(b_14g_id, lam_snd_14g);
                let snap_before_a_comp = rt.elab().m.save();
                // Recompress `?a_14g := fun w => w`; must stamp `massign_epoch[?a_14g] = E+1`.
                let comp_a_14g = rt.elab().m.instantiate_mvars(a_14g);
                assert_eq!(comp_a_14g, id_lam_nat);
                rt.host.hs.lean_assigned_values = true;
                assert!(!native_covers_mctx(
                    rt, mctx_14g.borrow(), p_14g, false, true, true, true, false, None,
                ), "5g.14g: recompressed nested ?a_14g must keep ?p_14g uncovered");
                let r_14g_1 = instantiate_mvars_in(rt, mctx_14g.borrow(), p_14g_handle.borrow()).unwrap();
                let id_a_14g = rt.elab().m.st().app(id_lam_nat, a_fv);
                let id_a_14g_obj = lean_term(rt, id_a_14g).unwrap();
                assert!(eq(rt, r_14g_1.borrow(), id_a_14g_obj.borrow(), false).unwrap(),
                    "5g.14g: first call must yield (fun w => w) a, not reduced a");
                // A second call must NOT flip to the fast path after the slow path ran.
                let r_14g_2 = instantiate_mvars_in(rt, mctx_14g.borrow(), p_14g_handle.borrow()).unwrap();
                assert!(eq(rt, r_14g_2.borrow(), id_a_14g_obj.borrow(), false).unwrap(),
                    "5g.14g: second call must still yield (fun w => w) a");
                // Restoring past `Undo::Reassign(?a_14g)` bumps `assign_epoch` and stamps
                // `massign_epoch[?a_14g]`, keeping `?p_14g` conservatively uncovered.
                rt.elab().m.restore(snap_before_a_comp);
                assert!(!native_covers_mctx(
                    rt, mctx_14g.borrow(), p_14g, false, true, true, true, false, None,
                ), "5g.14g: after Undo::Reassign restore, ?p_14g must remain uncovered");
                let r_14g_3 = instantiate_mvars_in(rt, mctx_14g.borrow(), p_14g_handle.borrow()).unwrap();
                assert!(eq(rt, r_14g_3.borrow(), id_a_14g_obj.borrow(), false).unwrap(),
                    "5g.14g: after restore, saved ?p := ?f ?a must still yield (fun w => w) a");
                rt.elab().m.restore(snap_5g14g);

                // 5g.15: Shared Lean DAG with constant delayed pending assignments must not clear
                // Pass-1 cache on no-op `prenorm_delayed_pending` (linear time for depth 25).
                let snap_5g15 = rt.elab().m.save();
                let pair_fn_15 = mk_const(rt, Obj::<lean::Name>::of_str("_pair_15"), Obj::list_of(std::iter::empty())).unwrap();
                let mut cur_dag = a_obj_g.clone();
                for _ in 0..25 {
                    let dn = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                    let pn = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                    let dn_id = match rt.elab().m.st_ref().get(dn) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let pn_id = match rt.elab().m.st_ref().get(pn) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    rt.elab().m.assign_delayed(dn_id, vec![fv_g_id], pn_id);
                    rt.elab().m.assign(pn_id, b_fv);
                    let dn_name = super::super::handles::mvar_name(&mut rt.host, dn_id);
                    let dn_a = mk_app(rt, mk_mvar(dn_name), a_obj_g.clone()).unwrap();
                    let p_dn = mk_app(rt, pair_fn_15.clone(), dn_a).unwrap();
                    let rhs_pair = mk_app(rt, p_dn, cur_dag.clone()).unwrap();
                    let p_lhs = mk_app(rt, pair_fn_15.clone(), cur_dag).unwrap();
                    cur_dag = mk_app(rt, p_lhs, rhs_pair).unwrap();
                }
                rt.host.hs.lean_assigned_values = true;
                let r_15 = instantiate_live_mvars_compress(rt, mctx_5e.borrow(), cur_dag.borrow(), &mut Compressed::default()).unwrap();
                assert!((expr_flags(rt, r_15.borrow()).unwrap() >> 41) & 3 == 0,
                    "5g.15: depth-25 shared delayed DAG must resolve linearly without mvars");
                rt.elab().m.restore(snap_5g15);

                // 5g.16: Generated metavariable bindings (`mvar_name`) must invalidate
                // `LiveInstCache` when (a) a cached unresolved Lean expression mentions that
                // synthetic `_leap_mvar.<id>` name, or (b) `mctx` already binds that synthetic name.
                let snap_5g16 = rt.elab().m.save();
                let g_16a = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let g_16a_id = match rt.elab().m.st_ref().get(g_16a) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign(g_16a_id, b_fv);
                let synth_prefix = Obj::<lean::Name>::of_str("_leap_mvar");
                let synth_16a_name = lean_rt::name::mk_num(synth_prefix.clone(), g_16a_id as u64);
                let synth_16a_expr = mk_mvar(synth_16a_name);
                // Cache unresolved synthetic name BEFORE `mvar_name(g_16a_id)` runs.
                let r_16a_before = instantiate_mvars_in(rt, mctx.borrow(), synth_16a_expr.borrow()).unwrap();
                assert!(eq(rt, r_16a_before.borrow(), synth_16a_expr.borrow(), false).unwrap(),
                    "5g.16a: before mvar_name runs, synthetic name is unbound");
                let _ = super::super::handles::mvar_name(&mut rt.host, g_16a_id);
                let r_16a_after = instantiate_mvars_in(rt, mctx.borrow(), synth_16a_expr.borrow()).unwrap();
                assert!(eq(rt, r_16a_after.borrow(), b_obj_g.borrow(), false).unwrap(),
                    "5g.16a: after mvar_name binds g_16a_id, cache must invalidate and resolve to b");

                // (b) `mctx` already overrides `_leap_mvar.<id> := a` while native has `b` AND
                // `hs.mvar_name` has NOT minted `g_16b_id` yet: the VERY FIRST call must already
                // see the `mctx` entry via `id_value_generated` and return `a` (matching Lean's walk),
                // and must continue returning `a` after `mvar_name(g_16b_id)` runs.
                let g_16b = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let g_16b_id = match rt.elab().m.st_ref().get(g_16b) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign(g_16b_id, b_fv);
                let synth_16b_name = lean_rt::name::mk_num(synth_prefix, g_16b_id as u64);
                let mctx_16b = add_e(mctx.clone(), synth_16b_name, a_obj_g.clone());
                let g_16b_handle = super::super::boundary::lean_expr(&mut rt.host, g_16b);
                rt.host.hs.lean_assigned_values = true;
                assert!(!rt.host.hs.mvar_name.contains_key(&g_16b_id));
                let r_16b_before = instantiate_mvars_in(rt, mctx_16b.borrow(), g_16b_handle.borrow()).unwrap();
                assert!(eq(rt, r_16b_before.borrow(), a_obj_g.borrow(), false).unwrap(),
                    "5g.16b: even before mvar_name runs, mctx override on _leap_mvar.<id> must return a");
                let _ = super::super::handles::mvar_name(&mut rt.host, g_16b_id);
                let r_16b_after = instantiate_mvars_in(rt, mctx_16b.borrow(), g_16b_handle.borrow()).unwrap();
                assert!(eq(rt, r_16b_after.borrow(), a_obj_g.borrow(), false).unwrap(),
                    "5g.16b: after mvar_name runs, mctx override must continue returning a");

                // (c) Unassigned native level mvar whose `_leap_lmvar.<id>` is already assigned in
                // `mctx.l_assignment` before `hs.lmvar_name` has an entry for it.
                let ul_16c = rt.elab().m.new_lmvar();
                let crate::level::LNode::MVar(ul_16c_id) = rt.elab().m.st_ref().lv.get(ul_16c) else { unreachable!() };
                let sort_16c_nat = rt.elab().m.st().sort(ul_16c);
                let sort_16c_handle = super::super::boundary::lean_expr(&mut rt.host, sort_16c_nat);
                let synth_lmvar_prefix = Obj::<lean::Name>::of_str("_leap_lmvar");
                let synth_16c_name = lean_rt::name::mk_num(synth_lmvar_prefix, ul_16c_id as u64);
                let l_one_16c = constructors::mk_level_succ(rt, Obj::<lean::Level>::zero_impl()).unwrap();
                let sort_one_16c = constructors::mk_sort(rt, l_one_16c.clone()).unwrap();
                let mctx_16c = super::super::state::assign_level(mctx.clone(), synth_16c_name.borrow(), l_one_16c);
                assert!(!rt.host.hs.lmvar_name.contains_key(&ul_16c_id));
                let r_16c = instantiate_mvars_in(rt, mctx_16c.borrow(), sort_16c_handle.borrow()).unwrap();
                assert!(eq(rt, r_16c.borrow(), sort_one_16c.borrow(), false).unwrap(),
                    "5g.16c: before lmvar_name runs, mctx.l_assignment on _leap_lmvar.<id> must resolve");
                rt.elab().m.restore(snap_5g16);

                // 5g.17: Cross-branch saved context after Pass-2 delayed write-back.
                // On Branch A, capture a saved `mctx` where `?p_17` has an unrelated assignment (`a`)
                // or shares the pre-write-back body `?inner_17 ?u_17` with a diverging `?q_17 := a`.
                // Roll back to before the branch, then on Branch B trigger Pass-2 delayed write-back
                // normalizing `?p_17 := ?inner_17 ?u_17` -> `b` (with `?q_17 := b`).
                // Calling `instantiate_mvars_in` with Branch A's saved contexts must honor Branch A
                // (`a`) rather than blindly skipping `mctx` because `is_delayed_written_back(p_17)`.
                let snap_5g17 = rt.elab().m.save();
                let outer_17 = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let inner_17 = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                let p_17 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                let q_17 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                let u_17 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let outer_17_id = match rt.elab().m.st_ref().get(outer_17) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let inner_17_id = match rt.elab().m.st_ref().get(inner_17) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let p_17_id = match rt.elab().m.st_ref().get(p_17) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let q_17_id = match rt.elab().m.st_ref().get(q_17) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let p_17_name = super::super::handles::mvar_name(&mut rt.host, p_17_id);
                let q_17_name = super::super::handles::mvar_name(&mut rt.host, q_17_id);
                let inner_u_17_nat = rt.elab().m.st().app(inner_17, u_17);
                let inner_u_17_handle = super::super::boundary::lean_expr(&mut rt.host, inner_u_17_nat);
                let p_17_handle = super::super::boundary::lean_expr(&mut rt.host, p_17);
                let outer_17_a = rt.elab().m.st().app(outer_17, a_fv);

                // Branch A saved contexts (captured before rollback):
                // (a) `mctx_17a` assigns `?p_17 := a` directly.
                let mctx_17a = add_e(mctx.clone(), p_17_name.clone(), a_obj_g.clone());
                // (b) `mctx_17b` assigns `?p_17 := ?inner_17 ?u_17` AND `?q_17 := a`.
                let mctx_17b = add_e(
                    add_e(mctx.clone(), p_17_name.clone(), inner_u_17_handle.clone()),
                    q_17_name.clone(),
                    a_obj_g.clone(),
                );

                // Branch B: trigger Pass-2 delayed write-back `?p_17: ?inner_17 ?u_17 -> b` with `?q_17 := b`.
                rt.elab().m.assign_delayed(outer_17_id, vec![fv_g_id], p_17_id);
                rt.elab().m.assign_delayed(inner_17_id, vec![fv_g_id], q_17_id);
                rt.elab().m.assign(p_17_id, inner_u_17_nat);
                rt.elab().m.assign(q_17_id, b_fv);
                let _ = rt.elab().m.instantiate_mvars(outer_17_a);
                assert!(rt.elab().m.is_delayed_written_back(p_17_id));
                assert_eq!(rt.elab().m.assignment(p_17_id), Some(b_fv));

                rt.host.hs.lean_assigned_values = true;
                // (a) Direct cross-branch override `?p_17 := a` must return `a` (both via K_EXPR handle and Lean MVar).
                let r_17a = instantiate_mvars_in(rt, mctx_17a.borrow(), p_17_handle.borrow()).unwrap();
                assert!(eq(rt, r_17a.borrow(), a_obj_g.borrow(), false).unwrap(),
                    "5g.17a: cross-branch saved ?p := a must not be bypassed by Branch B delayed write-back");
                let p_17_lean = mk_mvar(p_17_name.clone());
                let r_17a_lean = instantiate_mvars_in(rt, mctx_17a.borrow(), p_17_lean.borrow()).unwrap();
                assert!(eq(rt, r_17a_lean.borrow(), a_obj_g.borrow(), false).unwrap(),
                    "5g.17a: Lean-owned ?p under cross-branch saved ?p := a must return a");

                // (b) Same pre-write-back body `?p_17 := ?inner_17 ?u_17` with diverging `?q_17 := a`
                // must NOT reuse Branch B's written-back `b`; it must evaluate with `?q_17 := a` -> `a`.
                let r_17b = instantiate_mvars_in(rt, mctx_17b.borrow(), p_17_handle.borrow()).unwrap();
                assert!(eq(rt, r_17b.borrow(), a_obj_g.borrow(), false).unwrap(),
                    "5g.17b: cross-branch saved ?q := a inside ?p := ?inner ?u must resolve to a, not b");
                let r_17b_lean = instantiate_mvars_in(rt, mctx_17b.borrow(), p_17_lean.borrow()).unwrap();
                assert!(eq(rt, r_17b_lean.borrow(), a_obj_g.borrow(), false).unwrap(),
                    "5g.17b: Lean-owned ?p with diverging ?q := a must resolve to a, not b");

                // (c) Same-branch context `?p_17 := ?inner_17 ?u_17, ?q_17 := b` agrees with Branch B
                // and still reuses the written-back `b`.
                let mctx_17c = add_e(
                    add_e(mctx.clone(), p_17_name, inner_u_17_handle),
                    q_17_name,
                    b_obj_g.clone(),
                );
                let r_17c = instantiate_mvars_in(rt, mctx_17c.borrow(), p_17_handle.borrow()).unwrap();
                assert!(eq(rt, r_17c.borrow(), b_obj_g.borrow(), false).unwrap(),
                    "5g.17c: same-branch saved context must still resolve to written-back b");
                rt.elab().m.restore(snap_5g17);

                // 5g.18: Written-back assignment invalidated when an assignment it was computed from
                // is later overwritten, assigned, or unassigned.
                // (a) Overwriting `?q_18a` after Pass-2 delayed write-back `?p_18a: ?inner ?u -> a`
                // must reject coverage for saved `?p_18a := ?inner ?u, ?q_18a := b` and resolve to `b`.
                let snap_5g18 = rt.elab().m.save();
                {
                    let outer_18 = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                    let inner_18 = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                    let p_18 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                    let q_18 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                    let u_18 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                    let outer_18_id = match rt.elab().m.st_ref().get(outer_18) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let inner_18_id = match rt.elab().m.st_ref().get(inner_18) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let p_18_id = match rt.elab().m.st_ref().get(p_18) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let q_18_id = match rt.elab().m.st_ref().get(q_18) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let inner_u_18 = rt.elab().m.st().app(inner_18, u_18);
                    let outer_18_a = rt.elab().m.st().app(outer_18, a_fv);
                    rt.elab().m.assign_delayed(outer_18_id, vec![fv_g_id], p_18_id);
                    rt.elab().m.assign_delayed(inner_18_id, vec![fv_g_id], q_18_id);
                    rt.elab().m.assign(p_18_id, inner_u_18);
                    rt.elab().m.assign(q_18_id, a_fv);
                    let _ = rt.elab().m.instantiate_mvars(outer_18_a);
                    assert!(rt.elab().m.is_delayed_written_back(p_18_id));
                    assert_eq!(rt.elab().m.assignment(p_18_id), Some(a_fv));

                    // Overwrite `?q_18 := b` in native and in Lean `mctx` while `mctx` still holds
                    // `?p_18 := ?inner_18 ?u_18`.
                    rt.elab().m.set_assignment(q_18_id, b_fv);
                    let p_18_name = super::super::handles::mvar_name(&mut rt.host, p_18_id);
                    let q_18_name = super::super::handles::mvar_name(&mut rt.host, q_18_id);
                    let inner_u_18_handle = super::super::boundary::lean_expr(&mut rt.host, inner_u_18);
                    let p_18_handle = super::super::boundary::lean_expr(&mut rt.host, p_18);
                    let outer_18_a_handle = super::super::boundary::lean_expr(&mut rt.host, outer_18_a);
                    let mctx_18a = add_e(
                        add_e(mctx.clone(), p_18_name.clone(), inner_u_18_handle),
                        q_18_name,
                        b_obj_g.clone(),
                    );
                    rt.host.hs.lean_assigned_values = true;
                    assert!(!native_covers_mctx(
                        rt, mctx_18a.borrow(), p_18, false, true, true, true, false, None,
                    ), "5g.18a: overwriting ?q_18 must reject coverage of written-back ?p_18");
                    let r_18a_in = instantiate_mvars_in(rt, mctx_18a.borrow(), p_18_handle.borrow()).unwrap();
                    assert!(eq(rt, r_18a_in.borrow(), b_obj_g.borrow(), false).unwrap(),
                        "5g.18a: instantiate_mvars_in(?p_18) must return b, not stale written-back a");
                    let r_18a_live = instantiate_live_mvars_compress(rt, mctx_18a.borrow(), p_18_handle.borrow(), &mut Compressed::default()).unwrap();
                    assert!(eq(rt, r_18a_live.borrow(), b_obj_g.borrow(), false).unwrap(),
                        "5g.18a: instantiate_live_mvars_compress(?p_18, &mut Compressed::default()) must return b, not stale written-back a");
                    let p_18_lean = mk_mvar(p_18_name);
                    let r_18a_lean = instantiate_mvars_in(rt, mctx_18a.borrow(), p_18_lean.borrow()).unwrap();
                    assert!(eq(rt, r_18a_lean.borrow(), b_obj_g.borrow(), false).unwrap(),
                        "5g.18a: Lean-owned ?p_18 must return b, not stale written-back a");
                    // With `?u_18` still unassigned, `?outer_18 a` is unresolvable under `mctx_18a`
                    // (saved `?p_18 := ?inner_18 ?u_18`), so it must remain `?outer_18 a` rather
                    // than falsely resolving to stale written-back `a` (and `normalize_unresolvable_pending`
                    // must leave native `?p_18` untouched).
                    let r_18a_outer = instantiate_mvars_in(rt, mctx_18a.borrow(), outer_18_a_handle.borrow()).unwrap();
                    assert!(eq(rt, r_18a_outer.borrow(), outer_18_a_handle.borrow(), false).unwrap(),
                        "5g.18a: unresolvable ?outer_18 a must stay ?outer_18 a, not stale written-back a");
                    assert_eq!(rt.elab().m.assignment(p_18_id), Some(a_fv),
                        "5g.18a: normalize_unresolvable_pending must not overwrite native ?p_18 under stale write-back");
                }
                rt.elab().m.restore(snap_5g18);

                // (b) Fresh assignment changing beta-reduction after Pass-2 delayed write-back:
                // `?outer #[x] := ?p`, `?inner #[y] := ?q`, `?q := y a`, `?p := ?inner ?u`, `?u` unassigned.
                // Write-back normalizes `?p` -> `?u a`; then fresh-assigning `?u := fun z => z`
                // must reject coverage so saved `?p := ?inner ?u` substitutes `y := fun z => z`
                // into `y a` without beta-reducing (yielding `(fun z => z) a`, not `a`).
                let snap_5g18b = rt.elab().m.save();
                {
                    let fv_y_n = rt.elab().m.n("y_18b");
                    let fv_y = rt.elab().m.push_local(fv_y_n, un_ty, None, crate::expr::BI::Default, false);
                    let fv_y_id = rt.elab().m.fvar_id(fv_y);
                    let outer_18b = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                    let inner_18b_ty = rt.elab().m.st().pi(crate::name::Name::ANON, crate::expr::BI::Default, un_ty, prop_nat_g);
                    let inner_18b = rt.elab().m.new_mvar(inner_18b_ty, crate::meta::MKind::SyntheticOpaque);
                    let p_18b = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                    let q_18b = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                    let u_18b = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::Natural);
                    let outer_18b_id = match rt.elab().m.st_ref().get(outer_18b) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let inner_18b_id = match rt.elab().m.st_ref().get(inner_18b) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let p_18b_id = match rt.elab().m.st_ref().get(p_18b) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let q_18b_id = match rt.elab().m.st_ref().get(q_18b) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let u_18b_id = match rt.elab().m.st_ref().get(u_18b) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let y_a_18b = rt.elab().m.st().app(fv_y, a_fv);
                    let inner_u_18b = rt.elab().m.st().app(inner_18b, u_18b);
                    let u_a_18b = rt.elab().m.st().app(u_18b, a_fv);
                    let outer_18b_b = rt.elab().m.st().app(outer_18b, b_fv);
                    rt.elab().m.assign_delayed(outer_18b_id, vec![fv_g_id], p_18b_id);
                    rt.elab().m.assign_delayed(inner_18b_id, vec![fv_y_id], q_18b_id);
                    rt.elab().m.assign(q_18b_id, y_a_18b);
                    rt.elab().m.assign(p_18b_id, inner_u_18b);
                    let _ = rt.elab().m.instantiate_mvars(outer_18b_b);
                    assert!(rt.elab().m.is_delayed_written_back(p_18b_id));
                    assert_eq!(rt.elab().m.assignment(p_18b_id), Some(u_a_18b));

                    rt.elab().m.assign(u_18b_id, id_lam_nat);
                    let p_18b_name = super::super::handles::mvar_name(&mut rt.host, p_18b_id);
                    let inner_u_18b_handle = super::super::boundary::lean_expr(&mut rt.host, inner_u_18b);
                    let p_18b_handle = super::super::boundary::lean_expr(&mut rt.host, p_18b);
                    let mctx_18b = add_e(mctx.clone(), p_18b_name, inner_u_18b_handle);
                    rt.host.hs.lean_assigned_values = true;
                    assert!(!native_covers_mctx(
                        rt, mctx_18b.borrow(), p_18b, false, true, true, true, false, None,
                    ), "5g.18b: fresh ?u_18b assignment must reject coverage of written-back ?p_18b");
                    let r_18b = instantiate_mvars_in(rt, mctx_18b.borrow(), p_18b_handle.borrow()).unwrap();
                    let id_a_18b = rt.elab().m.st().app(id_lam_nat, a_fv);
                    let id_a_18b_obj = lean_term(rt, id_a_18b).unwrap();
                    assert!(eq(rt, r_18b.borrow(), id_a_18b_obj.borrow(), false).unwrap(),
                        "5g.18b: saved ?p := ?inner ?u must yield (fun z => z) a, not reduced a");
                }
                rt.elab().m.restore(snap_5g18b);

                // (c) Overwriting OR unassigning a universe-level mvar `?ul_18c` that a write-back
                // depended on must reject coverage and yield the updated `Sort`.
                let snap_5g18c = rt.elab().m.save();
                {
                    let ul_18c = rt.elab().m.new_lmvar();
                    let crate::level::LNode::MVar(ul_18c_id) = rt.elab().m.st_ref().lv.get(ul_18c) else { unreachable!() };
                    let l_zero_nat = rt.elab().m.st().lv.mk(crate::level::LNode::Zero);
                    let l_one_nat = rt.elab().m.st().lv.succ(l_zero_nat);
                    let l_two_nat = rt.elab().m.st().lv.succ(l_one_nat);
                    let sort_ul_18c = rt.elab().m.st().sort(ul_18c);
                    let sort_one_18c = rt.elab().m.st().sort(l_one_nat);
                    let sort_two_18c = rt.elab().m.st().sort(l_two_nat);
                    let outer_18c = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                    let inner_18c = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                    let p_18c = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                    let q_18c = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                    let u_18c = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                    let outer_18c_id = match rt.elab().m.st_ref().get(outer_18c) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let inner_18c_id = match rt.elab().m.st_ref().get(inner_18c) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let p_18c_id = match rt.elab().m.st_ref().get(p_18c) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let q_18c_id = match rt.elab().m.st_ref().get(q_18c) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let inner_u_18c = rt.elab().m.st().app(inner_18c, u_18c);
                    let p_body_18c = rt.elab().m.st().apps(pair_fv, &[inner_u_18c, sort_ul_18c]);
                    let p_wb_one = rt.elab().m.st().apps(pair_fv, &[a_fv, sort_one_18c]);
                    let p_wb_two = rt.elab().m.st().apps(pair_fv, &[a_fv, sort_two_18c]);
                    let p_wb_ul = rt.elab().m.st().apps(pair_fv, &[a_fv, sort_ul_18c]);
                    let outer_18c_a = rt.elab().m.st().app(outer_18c, a_fv);
                    rt.elab().m.set_level_assignment(ul_18c_id, Some(l_one_nat));
                    rt.elab().m.assign_delayed(outer_18c_id, vec![fv_g_id], p_18c_id);
                    rt.elab().m.assign_delayed(inner_18c_id, vec![fv_g_id], q_18c_id);
                    rt.elab().m.assign(p_18c_id, p_body_18c);
                    rt.elab().m.assign(q_18c_id, a_fv);
                    let _ = rt.elab().m.instantiate_mvars(outer_18c_a);
                    assert!(rt.elab().m.is_delayed_written_back(p_18c_id));
                    assert_eq!(rt.elab().m.assignment(p_18c_id), Some(p_wb_one));

                    let p_18c_name = super::super::handles::mvar_name(&mut rt.host, p_18c_id);
                    let ul_18c_name = super::super::handles::level_name(&mut rt.host, ul_18c_id);
                    let p_body_18c_handle = super::super::boundary::lean_expr(&mut rt.host, p_body_18c);
                    let p_18c_handle = super::super::boundary::lean_expr(&mut rt.host, p_18c);
                    let mctx_18c_base = add_e(mctx.clone(), p_18c_name, p_body_18c_handle);

                    // Overwrite `?ul_18c := 2`:
                    rt.elab().m.set_level_assignment(ul_18c_id, Some(l_two_nat));
                    let l_one_obj = constructors::mk_level_succ(rt, Obj::<lean::Level>::zero_impl()).unwrap();
                    let l_two_obj = constructors::mk_level_succ(rt, l_one_obj).unwrap();
                    let mctx_18c_two = super::super::state::assign_level(mctx_18c_base.clone(), ul_18c_name.borrow(), l_two_obj);
                    rt.host.hs.lean_assigned_values = true;
                    assert!(!native_covers_mctx(
                        rt, mctx_18c_two.borrow(), p_18c, false, true, false, true, false, None,
                    ), "5g.18c: overwriting ?ul_18c must reject coverage of written-back ?p_18c");
                    let r_18c_two = instantiate_mvars_in(rt, mctx_18c_two.borrow(), p_18c_handle.borrow()).unwrap();
                    let p_wb_two_obj = lean_term(rt, p_wb_two).unwrap();
                    assert!(eq(rt, r_18c_two.borrow(), p_wb_two_obj.borrow(), false).unwrap(),
                        "5g.18c: overwriting ?ul_18c := 2 must yield pair a (Sort 2), not stale Sort 1");

                    // Unassign `?ul_18c := None`:
                    rt.elab().m.set_level_assignment(ul_18c_id, None);
                    assert!(!native_covers_mctx(
                        rt, mctx_18c_base.borrow(), p_18c, false, true, true, true, false, None,
                    ), "5g.18c: unassigning ?ul_18c must reject coverage of written-back ?p_18c");
                    let r_18c_none = instantiate_mvars_in(rt, mctx_18c_base.borrow(), p_18c_handle.borrow()).unwrap();
                    let p_wb_ul_obj = lean_term(rt, p_wb_ul).unwrap();
                    assert!(eq(rt, r_18c_none.borrow(), p_wb_ul_obj.borrow(), false).unwrap(),
                        "5g.18c: unassigning ?ul_18c must yield pair a (Sort ?ul_18c), not stale Sort 1");
                }
                rt.elab().m.restore(snap_5g18c);

                // (d) Overwriting a delayed assignment `?inner_18d` via `assign_delayed` after
                // write-back must reject coverage and yield the new pending value.
                let snap_5g18d = rt.elab().m.save();
                {
                    let outer_18d = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                    let inner_18d = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                    let p_18d = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                    let q1_18d = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                    let q2_18d = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                    let u_18d = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                    let outer_18d_id = match rt.elab().m.st_ref().get(outer_18d) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let inner_18d_id = match rt.elab().m.st_ref().get(inner_18d) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let p_18d_id = match rt.elab().m.st_ref().get(p_18d) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let q1_18d_id = match rt.elab().m.st_ref().get(q1_18d) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let q2_18d_id = match rt.elab().m.st_ref().get(q2_18d) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let inner_u_18d = rt.elab().m.st().app(inner_18d, u_18d);
                    let outer_18d_a = rt.elab().m.st().app(outer_18d, a_fv);
                    rt.elab().m.assign_delayed(outer_18d_id, vec![fv_g_id], p_18d_id);
                    rt.elab().m.assign_delayed(inner_18d_id, vec![fv_g_id], q1_18d_id);
                    rt.elab().m.assign(p_18d_id, inner_u_18d);
                    rt.elab().m.assign(q1_18d_id, a_fv);
                    rt.elab().m.assign(q2_18d_id, b_fv);
                    let _ = rt.elab().m.instantiate_mvars(outer_18d_a);
                    assert!(rt.elab().m.is_delayed_written_back(p_18d_id));
                    assert_eq!(rt.elab().m.assignment(p_18d_id), Some(a_fv));

                    rt.elab().m.assign_delayed(inner_18d_id, vec![fv_g_id], q2_18d_id);
                    let p_18d_name = super::super::handles::mvar_name(&mut rt.host, p_18d_id);
                    let inner_18d_name = super::super::handles::mvar_name(&mut rt.host, inner_18d_id);
                    let q2_18d_name = super::super::handles::mvar_name(&mut rt.host, q2_18d_id);
                    let fv_g_obj = super::super::boundary::lean_expr(&mut rt.host, fv_g);
                    let inner_u_18d_handle = super::super::boundary::lean_expr(&mut rt.host, inner_u_18d);
                    let p_18d_handle = super::super::boundary::lean_expr(&mut rt.host, p_18d);
                    let mctx_18d = add_d(
                        add_e(mctx.clone(), p_18d_name, inner_u_18d_handle),
                        inner_18d_name,
                        vec![fv_g_obj],
                        q2_18d_name,
                    );
                    rt.host.hs.lean_assigned_values = true;
                    assert!(!native_covers_mctx(
                        rt, mctx_18d.borrow(), p_18d, false, false, true, true, false, None,
                    ), "5g.18d: overwriting delayed ?inner_18d must reject coverage of written-back ?p_18d");
                    let r_18d = instantiate_mvars_in(rt, mctx_18d.borrow(), p_18d_handle.borrow()).unwrap();
                    assert!(eq(rt, r_18d.borrow(), b_obj_g.borrow(), false).unwrap(),
                        "5g.18d: overwriting delayed ?inner_18d must yield b, not stale a");
                }
                rt.elab().m.restore(snap_5g18d);

                // (e) Unassigning `?q_18e` (`set_assignment_opt(None)`) or clearing delayed
                // `?inner_18e` (`clear_delayed`) after Pass-2 delayed write-back must stamp
                // `massign_epoch`, reject coverage of written-back `?p_18e`, and leave `?inner_18e ?u_18e`
                // unresolved rather than returning stale written-back `a`.
                let snap_5g18e = rt.elab().m.save();
                {
                    let outer_18e = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                    let inner_18e = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::SyntheticOpaque);
                    let p_18e = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                    let q_18e = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::SyntheticOpaque);
                    let u_18e = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                    let outer_18e_id = match rt.elab().m.st_ref().get(outer_18e) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let inner_18e_id = match rt.elab().m.st_ref().get(inner_18e) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let p_18e_id = match rt.elab().m.st_ref().get(p_18e) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let q_18e_id = match rt.elab().m.st_ref().get(q_18e) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                    let inner_u_18e = rt.elab().m.st().app(inner_18e, u_18e);
                    let outer_18e_a = rt.elab().m.st().app(outer_18e, a_fv);
                    rt.elab().m.assign_delayed(outer_18e_id, vec![fv_g_id], p_18e_id);
                    rt.elab().m.assign_delayed(inner_18e_id, vec![fv_g_id], q_18e_id);
                    rt.elab().m.assign(p_18e_id, inner_u_18e);
                    rt.elab().m.assign(q_18e_id, a_fv);
                    let _ = rt.elab().m.instantiate_mvars(outer_18e_a);
                    assert!(rt.elab().m.is_delayed_written_back(p_18e_id));
                    assert_eq!(rt.elab().m.assignment(p_18e_id), Some(a_fv));

                    let p_18e_name = super::super::handles::mvar_name(&mut rt.host, p_18e_id);
                    let inner_u_18e_handle = super::super::boundary::lean_expr(&mut rt.host, inner_u_18e);
                    let p_18e_handle = super::super::boundary::lean_expr(&mut rt.host, p_18e);
                    let mctx_18e = add_e(mctx.clone(), p_18e_name, inner_u_18e_handle.clone());
                    rt.host.hs.lean_assigned_values = true;

                    // Unassign `?q_18e`:
                    let snap_q = rt.elab().m.save();
                    rt.elab().m.set_assignment_opt(q_18e_id, None);
                    assert!(!native_covers_mctx(
                        rt, mctx_18e.borrow(), p_18e, false, true, true, true, false, None,
                    ), "5g.18e: set_assignment_opt(None) on ?q_18e must reject coverage of written-back ?p_18e");
                    let r_18e_q = instantiate_mvars_in(rt, mctx_18e.borrow(), p_18e_handle.borrow()).unwrap();
                    assert!(eq(rt, r_18e_q.borrow(), inner_u_18e_handle.borrow(), false).unwrap(),
                        "5g.18e: unassigning ?q_18e must leave ?inner_18e ?u_18e unresolved, not stale a");
                    rt.elab().m.restore(snap_q);

                    // Clear delayed `?inner_18e`:
                    rt.elab().m.clear_delayed(inner_18e_id);
                    assert!(!native_covers_mctx(
                        rt, mctx_18e.borrow(), p_18e, false, true, true, true, false, None,
                    ), "5g.18e: clear_delayed on ?inner_18e must reject coverage of written-back ?p_18e");
                    let r_18e_d = instantiate_mvars_in(rt, mctx_18e.borrow(), p_18e_handle.borrow()).unwrap();
                    assert!(eq(rt, r_18e_d.borrow(), inner_u_18e_handle.borrow(), false).unwrap(),
                        "5g.18e: clearing delayed ?inner_18e must leave ?inner_18e ?u_18e unresolved, not stale a");
                }
                rt.elab().m.restore(snap_5g18e);

                // 5h. A non-recording `instantiate_mvars_in` call on an uncompressed assignment chain
                // (both Lean-only and natively-compressed via `compressed_from`) must not cache an
                // entry or bypass Pass 1/2 in a way that hides Lean-side compression from a
                // subsequent recording `instantiate_live_mvars_compress` call on the same context.
                let c1_name = Obj::<lean::Name>::of_str("_live_comp_c1");
                let c2_name = Obj::<lean::Name>::of_str("_live_comp_c2");
                let c1_obj = mk_mvar(c1_name.clone());
                let c2_obj = mk_mvar(c2_name.clone());
                let leaf_val = constructors::mk_const(
                    rt,
                    Obj::<lean::Name>::of_str("_live_comp_leaf"),
                    Obj::list_of(std::iter::empty::<Obj<lean::Level>>()),
                )
                .unwrap();
                let mctx_5h = add_e(add_e(mctx.clone(), c2_name, leaf_val.clone()), c1_name.clone(), c2_obj);
                let r_norec = instantiate_mvars_in(rt, mctx_5h.borrow(), c1_obj.borrow()).unwrap();
                assert!(r_norec.borrow().same(leaf_val.borrow()));
                let mut comp_5h = Compressed::default();
                let r_rec = instantiate_live_mvars_compress(rt, mctx_5h.borrow(), c1_obj.borrow(), &mut comp_5h).unwrap();
                assert!(r_rec.borrow().same(leaf_val.borrow()));
                assert!(
                    comp_5h.exprs.iter().any(|(n, v)| n.borrow().same(c1_name.borrow()) && v.borrow().same(leaf_val.borrow())),
                    "5h: non-recording call must not hide Lean-side compression from a later recording call"
                );

                // 5h.2: Under `lean_assigned_values = true`, when native `compressed_from` covers
                // a pre-compression saved `mctx` during non-recording `instantiate_mvars_in`, a
                // subsequent recording `instantiate_live_mvars_compress` call on that same `mctx`
                // must still record the Lean-side compression.
                let snap_5h2 = rt.elab().m.save();
                let prev_lav = rt.host.hs.lean_assigned_values;
                rt.host.hs.lean_assigned_values = true;
                let nc1 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let nc2 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let nc1_id = match rt.elab().m.st_ref().get(nc1) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let nc2_id = match rt.elab().m.st_ref().get(nc2) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign(nc1_id, nc2);
                rt.elab().m.assign(nc2_id, b_fv);
                let nc1_name = super::super::handles::mvar_name(&mut rt.host, nc1_id);
                let nc2_name = super::super::handles::mvar_name(&mut rt.host, nc2_id);
                let nc1_handle = super::super::boundary::lean_expr(&mut rt.host, nc1);
                let nc2_handle = super::super::boundary::lean_expr(&mut rt.host, nc2);
                let mctx_5h2 = add_e(add_e(mctx.clone(), nc2_name, b_obj_g.clone()), nc1_name.clone(), nc2_handle);
                assert_eq!(rt.elab().m.instantiate_mvars(nc1), b_fv);
                let r_5h2_norec = instantiate_mvars_in(rt, mctx_5h2.borrow(), nc1_handle.borrow()).unwrap();
                assert!(eq(rt, r_5h2_norec.borrow(), b_obj_g.borrow(), false).unwrap());
                let mut comp_5h2 = Compressed::default();
                let r_5h2_rec = instantiate_live_mvars_compress(rt, mctx_5h2.borrow(), nc1_handle.borrow(), &mut comp_5h2).unwrap();
                assert!(eq(rt, r_5h2_rec.borrow(), b_obj_g.borrow(), false).unwrap());
                assert!(
                    comp_5h2.exprs.iter().any(|(n, v)| n.borrow().same(nc1_name.borrow()) && eq(rt, v.borrow(), b_obj_g.borrow(), false).unwrap()),
                    "5h.2: recording call must still emit Lean-side compression after native-covered non-recording call"
                );
                rt.host.hs.lean_assigned_values = prev_lav;
                rt.elab().m.restore(snap_5h2);

                // 5h.3: Under `lean_assigned_values = true`, `LeanDelayedPass2::pending_assignment`
                // must record Lean-side compression when a delayed mvar's pending value in
                // `mctx.e_assignment` shortens during Pass 2.
                let snap_5h3 = rt.elab().m.save();
                let prev_lav3 = rt.host.hs.lean_assigned_values;
                rt.host.hs.lean_assigned_values = true;
                let d_5h3 = rt.elab().m.new_mvar(un_ty, crate::meta::MKind::Natural);
                let p_5h3 = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let d_5h3_id = match rt.elab().m.st_ref().get(d_5h3) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                let p_5h3_id = match rt.elab().m.st_ref().get(p_5h3) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign_delayed(d_5h3_id, vec![fv_g_id], p_5h3_id);
                let p_5h3_name = super::super::handles::mvar_name(&mut rt.host, p_5h3_id);
                let q_5h3_name = Obj::<lean::Name>::of_str("_live_comp_pend_q");
                let q_5h3_obj = mk_mvar(q_5h3_name.clone());
                let mctx_5h3 = add_e(
                    add_e(mctx.clone(), q_5h3_name, leaf_val.clone()),
                    p_5h3_name.clone(),
                    q_5h3_obj,
                );
                let d_5h3_handle = super::super::boundary::lean_expr(&mut rt.host, d_5h3);
                let d_5h3_app = mk_app(rt, d_5h3_handle, a_obj_g.clone()).unwrap();
                let mut comp_5h3 = Compressed::default();
                let r_5h3 = instantiate_live_mvars_compress(rt, mctx_5h3.borrow(), d_5h3_app.borrow(), &mut comp_5h3).unwrap();
                assert!(r_5h3.borrow().same(leaf_val.borrow()));
                assert!(
                    comp_5h3.exprs.iter().any(|(n, v)| n.borrow().same(p_5h3_name.borrow()) && v.borrow().same(leaf_val.borrow())),
                    "5h.3: lean_first pending_assignment must record shortened pending value into Compressed"
                );
                rt.host.hs.lean_assigned_values = prev_lav3;
                rt.elab().m.restore(snap_5h3);

                // 5h: Cross-scope sharing, depth-2 sharing, shadowing, late-binding, and lift sharing
                // in `LeanDelayedPass2` (`instantiateMVarsCrossScope`, `instantiateMVarsSharing`,
                // `instantiateMVarsShadow`).
                {
                    rt.host.hs.lean_assigned_values = true;
                    let empty_us = Obj::list_of(std::iter::empty());
                    let nat_c = constructors::mk_const(rt, Obj::<lean::Name>::of_str("Nat"), empty_us.clone()).unwrap();
                    let succ_c = constructors::mk_const(rt, Obj::<lean::Name>::of_str("Nat.succ"), empty_us.clone()).unwrap();
                    let pair_c = constructors::mk_const(rt, Obj::<lean::Name>::of_str("Pair"), empty_us.clone()).unwrap();
                    let eq_c = constructors::mk_const(rt, Obj::<lean::Name>::of_str("MyEq"), empty_us).unwrap();
                    let b0 = mk_bvar(rt, 0).unwrap();
                    let b1 = mk_bvar(rt, 1).unwrap();
                    let an = Obj::<lean::Name>::of_str("a");
                    let hn = Obj::<lean::Name>::of_str("h");

                    // 5h.1: Cross-scope sharing (`succ_x` visited at scope 1 as d2's arg and at scope 2 in inner).
                    let x_fv = constructors::mk_fvar(Obj::<lean::Name>::of_str("fv.5h1.x"));
                    let z_fv = constructors::mk_fvar(Obj::<lean::Name>::of_str("fv.5h1.z"));
                    let succ_x = mk_app(rt, succ_c.clone(), x_fv.clone()).unwrap();
                    let inner_n = Obj::<lean::Name>::of_str("mv.5h1.inner");
                    let d2_n = Obj::<lean::Name>::of_str("mv.5h1.d2");
                    let body_n = Obj::<lean::Name>::of_str("mv.5h1.body");
                    let d1_n = Obj::<lean::Name>::of_str("mv.5h1.d1");
                    let root_n = Obj::<lean::Name>::of_str("mv.5h1.root");

                    let pair_z = mk_app(rt, pair_c.clone(), z_fv.clone()).unwrap();
                    let inner_val = mk_app(rt, pair_z, succ_x.clone()).unwrap();
                    let body_val = mk_app(rt, mk_mvar(d2_n.clone()), succ_x.clone()).unwrap();
                    let d1_b0 = mk_app(rt, mk_mvar(d1_n.clone()), b0.clone()).unwrap();
                    let root_val = mk_binding(rt, LAM, an.clone(), nat_c.clone(), d1_b0, 0).unwrap();

                    let mut mc = mctx.clone();
                    mc = add_e(mc, inner_n.clone(), inner_val);
                    mc = add_d(mc, d2_n, vec![z_fv], inner_n);
                    mc = add_e(mc, body_n.clone(), body_val);
                    mc = add_d(mc, d1_n, vec![x_fv], body_n);
                    mc = add_e(mc, root_n.clone(), root_val);

                    let root_e = mk_mvar(root_n);
                    let res_5h1 = instantiate_live_mvars_compress(rt, mc.borrow(), root_e.borrow(), &mut Compressed::default()).unwrap();
                    let succ_b0 = mk_app(rt, succ_c.clone(), b0.clone()).unwrap();
                    let pair_succ_b0 = mk_app(rt, pair_c.clone(), succ_b0.clone()).unwrap();
                    let exp_body_5h1 = mk_app(rt, pair_succ_b0, succ_b0.clone()).unwrap();
                    let exp_5h1 = mk_binding(rt, LAM, an.clone(), nat_c.clone(), exp_body_5h1, 0).unwrap();
                    assert!(eq(rt, res_5h1.borrow(), exp_5h1.borrow(), false).unwrap(),
                        "5h.1: cross-scope result mismatch");
                    let ExprView::Lam(lv) = res_5h1.borrow().view(rt).unwrap() else { panic!("5h.1: expected Lam") };
                    let lam_body = lv.body(rt).unwrap().to_owned();
                    let ExprView::App(outer_app) = lam_body.borrow().view(rt).unwrap() else { panic!("5h.1: expected outer App") };
                    let snd = outer_app.arg(rt).unwrap().to_owned();
                    let fn_part = outer_app.fn_(rt).unwrap().to_owned();
                    let ExprView::App(inner_app) = fn_part.borrow().view(rt).unwrap() else { panic!("5h.1: expected inner App") };
                    let fst = inner_app.arg(rt).unwrap().to_owned();
                    assert!(fst.borrow().same(snd.borrow()),
                        "5h.1: cross-scope fst and snd must be ptrEq");

                    // 5h.2: Depth-2 cross-scope sharing (`eq_ss` at depth 1 and depth 2 across scope 1 and scope 2).
                    let s_fv = constructors::mk_fvar(Obj::<lean::Name>::of_str("fv.5h2.s"));
                    let h_fv = constructors::mk_fvar(Obj::<lean::Name>::of_str("fv.5h2.h"));
                    let eq_s = mk_app(rt, eq_c.clone(), s_fv.clone()).unwrap();
                    let eq_ss = mk_app(rt, eq_s, s_fv.clone()).unwrap();
                    let pair_eq_ss_1 = mk_app(rt, pair_c.clone(), eq_ss.clone()).unwrap();
                    let pair_eq_ss = mk_app(rt, pair_eq_ss_1, eq_ss.clone()).unwrap();
                    let left_ty = mk_binding(rt, FORALL, an.clone(), eq_ss.clone(), pair_eq_ss, 0).unwrap();

                    let inner2_n = Obj::<lean::Name>::of_str("mv.5h2.inner");
                    let left_aux_n = Obj::<lean::Name>::of_str("mv.5h2.leftAux");
                    let left_n = Obj::<lean::Name>::of_str("mv.5h2.left");
                    let body2_n = Obj::<lean::Name>::of_str("mv.5h2.body");
                    let root_aux_n = Obj::<lean::Name>::of_str("mv.5h2.rootAux");
                    let root2_n = Obj::<lean::Name>::of_str("mv.5h2.root");

                    let inner2_fn = mk_app(rt, pair_c.clone(), eq_ss.clone()).unwrap();
                    let inner2_val = mk_app(rt, inner2_fn, eq_ss.clone()).unwrap();
                    let laux_b0 = mk_app(rt, mk_mvar(left_aux_n.clone()), b0.clone()).unwrap();
                    let left_val = mk_binding(rt, LAM, hn.clone(), eq_ss.clone(), laux_b0, 0).unwrap();
                    // `Pair (Pair left_ty right_ty) left`
                    let pair_lt = mk_app(rt, pair_c.clone(), left_ty).unwrap();
                    let pair_lt_rt = mk_app(rt, pair_lt, eq_ss.clone()).unwrap();
                    let pair_b2 = mk_app(rt, pair_c.clone(), pair_lt_rt).unwrap();
                    let body2_val = mk_app(rt, pair_b2, mk_mvar(left_n.clone())).unwrap();
                    let raux_b0 = mk_app(rt, mk_mvar(root_aux_n.clone()), b0.clone()).unwrap();
                    let root2_val = mk_binding(rt, LAM, an.clone(), nat_c.clone(), raux_b0, 0).unwrap();

                    let mut mc2 = mctx.clone();
                    mc2 = add_e(mc2, inner2_n.clone(), inner2_val);
                    mc2 = add_d(mc2, left_aux_n, vec![h_fv], inner2_n);
                    mc2 = add_e(mc2, left_n, left_val);
                    mc2 = add_e(mc2, body2_n.clone(), body2_val);
                    mc2 = add_d(mc2, root_aux_n, vec![s_fv], body2_n);
                    mc2 = add_e(mc2, root2_n.clone(), root2_val);

                    let res_5h2 = instantiate_live_mvars_compress(rt, mc2.borrow(), mk_mvar(root2_n).borrow(), &mut Compressed::default()).unwrap();
                    let ExprView::Lam(rl) = res_5h2.borrow().view(rt).unwrap() else { panic!("5h.2: expected Lam") };
                    let ob = rl.body(rt).unwrap().to_owned();
                    let ExprView::App(oa) = ob.borrow().view(rt).unwrap() else { panic!("5h.2: expected outer Pair") };
                    let res_left = oa.arg(rt).unwrap().to_owned();
                    let ofn = oa.fn_(rt).unwrap().to_owned();
                    let ExprView::App(oa2) = ofn.borrow().view(rt).unwrap() else { panic!("5h.2: expected outer Pair fn") };
                    let lt_rt = oa2.arg(rt).unwrap().to_owned();
                    let ExprView::App(lta) = lt_rt.borrow().view(rt).unwrap() else { panic!("5h.2: expected lt_rt") };
                    let res_right_ty = lta.arg(rt).unwrap().to_owned();
                    let lt_fn = lta.fn_(rt).unwrap().to_owned();
                    let ExprView::App(lta2) = lt_fn.borrow().view(rt).unwrap() else { panic!("5h.2: expected lt_rt fn") };
                    let res_left_ty = lta2.arg(rt).unwrap().to_owned();

                    let ExprView::ForallE(ltv) = res_left_ty.borrow().view(rt).unwrap() else { panic!("5h.2: expected ForallE") };
                    let lt_dom = ltv.binder_type(rt).unwrap().to_owned();
                    let lt_body = ltv.body(rt).unwrap().to_owned();
                    let ExprView::Lam(leftv) = res_left.borrow().view(rt).unwrap() else { panic!("5h.2: expected left Lam") };
                    let left_dom = leftv.binder_type(rt).unwrap().to_owned();
                    let inner_body = leftv.body(rt).unwrap().to_owned();

                    assert!(res_right_ty.borrow().same(lt_dom.borrow()), "5h.2: depth-1 rightTy vs leftTy.domain ptrEq");
                    assert!(res_right_ty.borrow().same(left_dom.borrow()), "5h.2: depth-1 rightTy vs left.domain ptrEq");

                    let ExprView::App(ltba) = lt_body.borrow().view(rt).unwrap() else { panic!("5h.2: expected lt_body App") };
                    let lt_arg2 = ltba.arg(rt).unwrap().to_owned();
                    let lt_fn2 = ltba.fn_(rt).unwrap().to_owned();
                    let ExprView::App(ltba2) = lt_fn2.borrow().view(rt).unwrap() else { panic!("5h.2: expected lt_body fn App") };
                    let lt_arg1 = ltba2.arg(rt).unwrap().to_owned();
                    assert!(lt_arg1.borrow().same(lt_arg2.borrow()), "5h.2: depth-2 leftTy body args ptrEq");

                    let ExprView::App(iba) = inner_body.borrow().view(rt).unwrap() else { panic!("5h.2: expected inner App") };
                    let ib_arg2 = iba.arg(rt).unwrap().to_owned();
                    let ib_fn2 = iba.fn_(rt).unwrap().to_owned();
                    let ExprView::App(iba2) = ib_fn2.borrow().view(rt).unwrap() else { panic!("5h.2: expected inner fn App") };
                    let ib_arg1 = iba2.arg(rt).unwrap().to_owned();
                    assert!(ib_arg1.borrow().same(ib_arg2.borrow()), "5h.2: depth-2 inner args ptrEq");
                    assert!(lt_arg2.borrow().same(ib_arg1.borrow()), "5h.2: depth-2 eq_ss must be shared across leftTy and inner");

                    // 5h.3: Shadowing (`x` rebound at scope 2) and late-binding (`y` unbound at scope 1, bound at scope 2).
                    let sx_fv = constructors::mk_fvar(Obj::<lean::Name>::of_str("fv.5h3.x"));
                    let succ_sx = mk_app(rt, succ_c.clone(), sx_fv.clone()).unwrap();
                    let sh_inner = Obj::<lean::Name>::of_str("mv.5h3.inner");
                    let sh_d2 = Obj::<lean::Name>::of_str("mv.5h3.d2");
                    let sh_body = Obj::<lean::Name>::of_str("mv.5h3.body");
                    let sh_d1 = Obj::<lean::Name>::of_str("mv.5h3.d1");
                    let sh_root = Obj::<lean::Name>::of_str("mv.5h3.root");
                    let sh_d2_app = mk_app(rt, mk_mvar(sh_d2.clone()), succ_sx.clone()).unwrap();
                    let sh_pair_1 = mk_app(rt, pair_c.clone(), succ_sx.clone()).unwrap();
                    let sh_body_val = mk_app(rt, sh_pair_1, sh_d2_app).unwrap();
                    let sh_d1_b0 = mk_app(rt, mk_mvar(sh_d1.clone()), b0.clone()).unwrap();
                    let sh_root_val = mk_binding(rt, LAM, an.clone(), nat_c.clone(), sh_d1_b0, 0).unwrap();
                    let mut mc3 = mctx.clone();
                    mc3 = add_e(mc3, sh_inner.clone(), succ_sx);
                    mc3 = add_d(mc3, sh_d2, vec![sx_fv.clone()], sh_inner);
                    mc3 = add_e(mc3, sh_body.clone(), sh_body_val);
                    mc3 = add_d(mc3, sh_d1, vec![sx_fv], sh_body);
                    mc3 = add_e(mc3, sh_root.clone(), sh_root_val);
                    let res_sh = instantiate_live_mvars_compress(rt, mc3.borrow(), mk_mvar(sh_root).borrow(), &mut Compressed::default()).unwrap();
                    let succ_succ_b0 = mk_app(rt, succ_c.clone(), succ_b0.clone()).unwrap();
                    let exp_sh_pair = mk_app(rt, pair_c.clone(), succ_b0).unwrap();
                    let exp_sh_body = mk_app(rt, exp_sh_pair, succ_succ_b0).unwrap();
                    let exp_sh = mk_binding(rt, LAM, an.clone(), nat_c.clone(), exp_sh_body, 0).unwrap();
                    assert!(eq(rt, res_sh.borrow(), exp_sh.borrow(), false).unwrap(),
                        "5h.3a: shadowed fvar at scope 2 must not reuse scope 1 result");

                    let lx_fv = constructors::mk_fvar(Obj::<lean::Name>::of_str("fv.5h3b.x"));
                    let ly_fv = constructors::mk_fvar(Obj::<lean::Name>::of_str("fv.5h3b.y"));
                    let succ_ly = mk_app(rt, succ_c.clone(), ly_fv.clone()).unwrap();
                    let lb_inner = Obj::<lean::Name>::of_str("mv.5h3b.inner");
                    let lb_d2 = Obj::<lean::Name>::of_str("mv.5h3b.d2");
                    let lb_body = Obj::<lean::Name>::of_str("mv.5h3b.body");
                    let lb_d1 = Obj::<lean::Name>::of_str("mv.5h3b.d1");
                    let lb_root = Obj::<lean::Name>::of_str("mv.5h3b.root");
                    let lb_d2_app = mk_app(rt, mk_mvar(lb_d2.clone()), succ_ly.clone()).unwrap();
                    let lb_pair_1 = mk_app(rt, pair_c.clone(), succ_ly.clone()).unwrap();
                    let lb_body_val = mk_app(rt, lb_pair_1, lb_d2_app).unwrap();
                    let lb_d1_b0 = mk_app(rt, mk_mvar(lb_d1.clone()), b0.clone()).unwrap();
                    let lb_root_val = mk_binding(rt, LAM, an.clone(), nat_c.clone(), lb_d1_b0, 0).unwrap();
                    let mut mc3b = mctx.clone();
                    mc3b = add_e(mc3b, lb_inner.clone(), succ_ly.clone());
                    mc3b = add_d(mc3b, lb_d2, vec![ly_fv], lb_inner);
                    mc3b = add_e(mc3b, lb_body.clone(), lb_body_val);
                    mc3b = add_d(mc3b, lb_d1, vec![lx_fv], lb_body);
                    mc3b = add_e(mc3b, lb_root.clone(), lb_root_val);
                    let res_lb = instantiate_live_mvars_compress(rt, mc3b.borrow(), mk_mvar(lb_root).borrow(), &mut Compressed::default()).unwrap();
                    let succ_succ_ly = mk_app(rt, succ_c.clone(), succ_ly.clone()).unwrap();
                    let exp_lb_pair = mk_app(rt, pair_c.clone(), succ_ly).unwrap();
                    let exp_lb_body = mk_app(rt, exp_lb_pair, succ_succ_ly).unwrap();
                    let exp_lb = mk_binding(rt, LAM, an.clone(), nat_c.clone(), exp_lb_body, 0).unwrap();
                    assert!(eq(rt, res_lb.borrow(), exp_lb.borrow(), false).unwrap(),
                        "5h.3b: late-bound fvar at scope 2 must not reuse unsubstituted scope 1 result");

                    // 5h.4: Lift cache shares repeated lifts of a compound substituted value across sibling occurrences.
                    let lf_fv = constructors::mk_fvar(Obj::<lean::Name>::of_str("fv.5h4.x"));
                    let lf_pending = Obj::<lean::Name>::of_str("mv.5h4.p");
                    let lf_d = Obj::<lean::Name>::of_str("mv.5h4.d");
                    let lf_root = Obj::<lean::Name>::of_str("mv.5h4.root");
                    let lf_pair_1 = mk_app(rt, pair_c.clone(), lf_fv.clone()).unwrap();
                    let lf_pair_inner = mk_app(rt, lf_pair_1, lf_fv.clone()).unwrap();
                    let lf_inner_lam = mk_binding(rt, LAM, hn, nat_c.clone(), lf_pair_inner, 0).unwrap();
                    let arg_succ_b0 = mk_app(rt, succ_c.clone(), b0).unwrap();
                    let lf_d_app = mk_app(rt, mk_mvar(lf_d.clone()), arg_succ_b0).unwrap();
                    let lf_root_val = mk_binding(rt, LAM, an.clone(), nat_c.clone(), lf_d_app, 0).unwrap();
                    let mut mc4 = mctx.clone();
                    mc4 = add_e(mc4, lf_pending.clone(), lf_inner_lam);
                    mc4 = add_d(mc4, lf_d, vec![lf_fv], lf_pending);
                    mc4 = add_e(mc4, lf_root.clone(), lf_root_val);
                    let res_lf = instantiate_live_mvars_compress(rt, mc4.borrow(), mk_mvar(lf_root).borrow(), &mut Compressed::default()).unwrap();
                    let succ_b1 = mk_app(rt, succ_c, b1).unwrap();
                    let exp_lf_pair_1 = mk_app(rt, pair_c, succ_b1.clone()).unwrap();
                    let exp_lf_pair = mk_app(rt, exp_lf_pair_1, succ_b1).unwrap();
                    let exp_lf_in = mk_binding(rt, LAM, Obj::<lean::Name>::of_str("h"), nat_c.clone(), exp_lf_pair, 0).unwrap();
                    let exp_lf = mk_binding(rt, LAM, an, nat_c, exp_lf_in, 0).unwrap();
                    assert!(eq(rt, res_lf.borrow(), exp_lf.borrow(), false).unwrap(),
                        "5h.4: lifted compound value mismatch");
                    let ExprView::Lam(l1) = res_lf.borrow().view(rt).unwrap() else { panic!("5h.4: expected outer Lam") };
                    let b1_lam = l1.body(rt).unwrap().to_owned();
                    let ExprView::Lam(l2) = b1_lam.borrow().view(rt).unwrap() else { panic!("5h.4: expected inner Lam") };
                    let pair_res = l2.body(rt).unwrap().to_owned();
                    let ExprView::App(pa) = pair_res.borrow().view(rt).unwrap() else { panic!("5h.4: expected Pair App") };
                    let rhs = pa.arg(rt).unwrap().to_owned();
                    let pfn = pa.fn_(rt).unwrap().to_owned();
                    let ExprView::App(pa2) = pfn.borrow().view(rt).unwrap() else { panic!("5h.4: expected Pair fn App") };
                    let lhs = pa2.arg(rt).unwrap().to_owned();
                    assert!(lhs.borrow().same(rhs.borrow()),
                        "5h.4: repeated lift of compound substituted value must be ptrEq");

                    // 5h.5: normalize_unresolvable_pending must run pass1_direct before pass2 visit
                    // so direct-assigned mvars inside an unresolvable pending value are instantiated
                    // alongside nested delayed assignments before native write-back.
                    // Place d1's delayed assignment in the Lean context (leaving e_assignment empty)
                    // so pass 1 takes the d_assignment branch without native pre-normalization and
                    // LeanDelayedPass2::normalize_unresolvable_pending sees the raw native pending value.
                    let prop_nat = rt.elab().m.st.prop();
                    let one_lvl = rt.elab().m.st.lv.succ(crate::level::Level(0));
                    let ty0 = rt.elab().m.st.sort(one_lvl);
                    let p_e = rt.elab().m.new_mvar(ty0, crate::meta::MKind::Natural);
                    let d2_e = rt.elab().m.new_mvar(ty0, crate::meta::MKind::Natural);
                    let p2_e = rt.elab().m.new_mvar(ty0, crate::meta::MKind::Natural);
                    let q_e = rt.elab().m.new_mvar(ty0, crate::meta::MKind::Natural);
                    let u_e = rt.elab().m.new_mvar(ty0, crate::meta::MKind::Natural);
                    let mvid = |e: crate::expr::Expr, rt: &Rt<H<Native>>| match rt.host.elab_ref().m.st.get(e) {
                        crate::expr::E::MVar(id) => id,
                        _ => unreachable!(),
                    };
                    let (p_id, d2_id, p2_id, q_id) = (
                        mvid(p_e, rt), mvid(d2_e, rt), mvid(p2_e, rt), mvid(q_e, rt),
                    );
                    let fv_y = rt.elab().m.st.fvar(202);
                    rt.elab().m.assign(q_id, prop_nat);
                    rt.elab().m.assign(p2_id, fv_y);
                    rt.elab().m.assign_delayed(d2_id, vec![202], p2_id);
                    let d2_prop = rt.elab().m.st.app(d2_e, prop_nat);
                    let q_u = rt.elab().m.st.app(q_e, u_e);
                    let p_val = rt.elab().m.st.app(d2_prop, q_u);
                    rt.elab().m.assign(p_id, p_val);
                    let p_lean = lean_term(rt, p_e).unwrap();
                    let ExprView::Mvar(pv) = p_lean.borrow().view(rt).unwrap() else { unreachable!() };
                    let p_name = pv.mvar_id(rt).unwrap().to_owned();
                    let d1_name = Obj::<lean::Name>::of_str("mv.5h5.d1");
                    let fv_x_lean = constructors::mk_fvar(Obj::<lean::Name>::of_str("fv.5h5.x"));
                    let mc5 = add_d(mctx.clone(), d1_name.clone(), vec![fv_x_lean], p_name.clone());
                    let prop_lean = lean_term(rt, prop_nat).unwrap();
                    let d1_app_lean = mk_app(rt, mk_mvar(d1_name), prop_lean.clone()).unwrap();
                    let mut comp5 = Compressed::default();
                    let _ = instantiate_live_mvars_compress(rt, mc5.borrow(), d1_app_lean.borrow(), &mut comp5).unwrap();
                    let prop_u = rt.elab().m.st.app(prop_nat, u_e);
                    let expected_p = rt.elab().m.st.app(prop_nat, prop_u);
                    assert_eq!(
                        rt.elab().m.assignment(p_id),
                        Some(expected_p),
                        "5h.5: normalize_unresolvable_pending must instantiate both direct and delayed mvars"
                    );
                    let expected_p_lean = lean_term(rt, expected_p).unwrap();
                    assert!(
                        comp5.exprs.last().is_some_and(|(n, v)| n.borrow().eq(p_name.borrow())
                            && eq(rt, v.borrow(), expected_p_lean.borrow(), false).unwrap()),
                        "5h.5: normalized pending assignment must be recorded in Compressed::exprs"
                    );

                    // 5h.6: pending_assignment must run pass1_direct on a native pending value when
                    // d_assignment is non-empty (even with empty e_assignment/l_assignment), so a
                    // Lean-context delayed assignment whose native pending value chains through an
                    // assigned native mvar (?p := ?q, ?q := Prop) is recognized as resolvable and
                    // records its pass-1 compression in `Compressed::exprs`.
                    let p6_e = rt.elab().m.new_mvar(ty0, crate::meta::MKind::Natural);
                    let q6_e = rt.elab().m.new_mvar(ty0, crate::meta::MKind::Natural);
                    let (p6_id, q6_id) = (mvid(p6_e, rt), mvid(q6_e, rt));
                    rt.elab().m.assign(q6_id, prop_nat);
                    rt.elab().m.assign(p6_id, q6_e);
                    let p6_lean = lean_term(rt, p6_e).unwrap();
                    let ExprView::Mvar(p6v) = p6_lean.borrow().view(rt).unwrap() else { unreachable!() };
                    let p6_name = p6v.mvar_id(rt).unwrap().to_owned();
                    let d6_name = Obj::<lean::Name>::of_str("mv.5h6.d");
                    let fv6_x = constructors::mk_fvar(Obj::<lean::Name>::of_str("fv.5h6.x"));
                    let mc6 = add_d(mctx.clone(), d6_name.clone(), vec![fv6_x], p6_name.clone());
                    let d6_app = mk_app(rt, mk_mvar(d6_name), prop_lean.clone()).unwrap();
                    let mut comp6 = Compressed::default();
                    let res6 = instantiate_live_mvars_compress(rt, mc6.borrow(), d6_app.borrow(), &mut comp6).unwrap();
                    assert!(
                        eq(rt, res6.borrow(), prop_lean.borrow(), false).unwrap(),
                        "5h.6: Lean delayed assignment over native ?p := ?q (?q := Prop) must resolve to Prop"
                    );
                    assert!(
                        comp6.exprs.iter().any(|(n, v)| n.borrow().eq(p6_name.borrow())
                            && eq(rt, v.borrow(), prop_lean.borrow(), false).unwrap()),
                        "5h.6: pending_assignment native branch must record pass-1 compression of ?p6"
                    );

                    // 5h.7: `instantiate_live_mvars_compress` must preserve pointer identity of
                    // unchanged non-external Lean subterms both when `lean_assigned_values == false`
                    // and after the enclosing non-external Lean `App` has crossed to native (`hs.conv`).
                    let m7_e = rt.elab().m.new_mvar(ty0, crate::meta::MKind::Natural);
                    let m7_id = mvid(m7_e, rt);
                    rt.elab().m.assign(m7_id, prop_nat);
                    let m7_lean = lean_term(rt, m7_e).unwrap();
                    let f7_lean = constructors::mk_const(rt, Obj::<lean::Name>::of_str("Nat.succ"), Obj::list_of(std::iter::empty())).unwrap();
                    let sub7_lean = mk_app(rt, f7_lean.clone(), prop_lean.clone()).unwrap();
                    let app7_lean = mk_app(rt, sub7_lean.clone(), m7_lean.clone()).unwrap();
                    // Convert shared `app7_lean` to native so `hs.has_conv_expr(app7_lean.addr())` is true.
                    let _pin7 = app7_lean.clone();
                    let _ = super::super::handles::to_expr(&mut rt.host, app7_lean.borrow().erase()).unwrap();
                    assert!(rt.host.hs.has_conv_expr(app7_lean.borrow().addr()));
                    let outer7_lean = mk_app(rt, f7_lean, app7_lean.clone()).unwrap();
                    for &lean_vals in &[false, true] {
                        rt.host.hs.lean_assigned_values = lean_vals;
                        let mut comp7 = Compressed::default();
                        let r7c = instantiate_live_mvars_compress(rt, mctx.borrow(), app7_lean.borrow(), &mut comp7).unwrap();
                        let ExprView::App(r7ca) = r7c.borrow().view(rt).unwrap() else { unreachable!() };
                        assert!(
                            r7ca.fn_(rt).unwrap().same(sub7_lean.borrow()),
                            "5h.7 compress (lean_assigned_values={lean_vals}): non-external Lean subterm must keep pointer identity"
                        );
                        let mut comp7o = Compressed::default();
                        let r7o = instantiate_live_mvars_compress(rt, mctx.borrow(), outer7_lean.borrow(), &mut comp7o).unwrap();
                        let ExprView::App(r7oa) = r7o.borrow().view(rt).unwrap() else { unreachable!() };
                        let ExprView::App(r7ia) = r7oa.arg(rt).unwrap().view(rt).unwrap() else { unreachable!() };
                        assert!(
                            r7ia.fn_(rt).unwrap().same(sub7_lean.borrow()),
                            "5h.7 compress interior (lean_assigned_values={lean_vals}): converted interior Lean subterm must keep pointer identity"
                        );
                    }
                }

                // 5h.5: `instantiate_live_mvars` and `instantiate_live_mvars_compress` must
                // preserve pointer identity of unchanged non-external Lean subterms both when
                // `lean_assigned_values == false` and after the enclosing non-external Lean `App`
                // has crossed to native (`hs.conv`).
                let snap_5h4 = rt.elab().m.save();
                let prev_lav4 = rt.host.hs.lean_assigned_values;
                let m4_e = rt.elab().m.new_mvar(prop_nat_g, crate::meta::MKind::Natural);
                let m4_id = match rt.elab().m.st_ref().get(m4_e) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
                rt.elab().m.assign(m4_id, b_fv);
                let m4_lean = super::super::boundary::lean_expr(&mut rt.host, m4_e);
                let f4_lean = constructors::mk_const(rt, Obj::<lean::Name>::of_str("Nat.succ"), Obj::list_of(std::iter::empty())).unwrap();
                let sub4_lean = mk_app(rt, f4_lean.clone(), a_obj_g.clone()).unwrap();
                let app4_lean = mk_app(rt, sub4_lean.clone(), m4_lean.clone()).unwrap();
                // Convert shared `app4_lean` to native so `hs.has_conv_expr(app4_lean.addr())` is true.
                let _pin4 = app4_lean.clone();
                let _ = super::super::handles::to_expr(&mut rt.host, app4_lean.borrow().erase()).unwrap();
                assert!(rt.host.hs.has_conv_expr(app4_lean.borrow().addr()));
                let outer4_lean = mk_app(rt, f4_lean, app4_lean.clone()).unwrap();
                for &lean_vals in &[false, true] {
                    rt.host.hs.lean_assigned_values = lean_vals;
                    let r4 = instantiate_live_mvars(rt, mctx.borrow(), app4_lean.borrow()).unwrap();
                    let ExprView::App(r4a) = r4.borrow().view(rt).unwrap() else { unreachable!() };
                    assert!(
                        r4a.fn_(rt).unwrap().same(sub4_lean.borrow()),
                        "5h.5 (lean_assigned_values={lean_vals}): non-external Lean subterm must keep pointer identity"
                    );
                    let mut comp4 = Compressed::default();
                    let r4c = instantiate_live_mvars_compress(rt, mctx.borrow(), outer4_lean.borrow(), &mut comp4).unwrap();
                    let ExprView::App(r4oa) = r4c.borrow().view(rt).unwrap() else { unreachable!() };
                    let ExprView::App(r4ia) = r4oa.arg(rt).unwrap().view(rt).unwrap() else { unreachable!() };
                    assert!(
                        r4ia.fn_(rt).unwrap().same(sub4_lean.borrow()),
                        "5h.5 compress interior (lean_assigned_values={lean_vals}): converted interior Lean subterm must keep pointer identity"
                    );
                }
                rt.host.hs.lean_assigned_values = prev_lav4;
                rt.elab().m.restore(snap_5h4);

                rt.elab().m.restore(snap_5g);
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn native_eta_reducible_and_level_normalized_cases() {
        use crate::expr::BI;
        let mut st = crate::env::Store::empty();
        let x = st.names.of("x");
        let y = st.names.of("y");
        let f_name = st.names.of("f");
        let g_name = st.names.of("g");
        let u_name = st.names.of("u");

        let l_zero = st.lv.mk(crate::level::LNode::Zero);
        let l_param = st.lv.param(u_name);
        let l_mvar = st.lv.mvar(1);
        let l_succ_p = st.lv.succ(l_param);
        let l_succ_m = st.lv.succ(l_mvar);
        let l_max = st.lv.max_raw(l_zero, l_param);
        let l_imax = st.lv.imax_raw(l_param, l_zero);
        let l_succ_max = st.lv.succ(l_max);

        assert!(native_level_already_normalized_cheap(&st.lv, l_zero));
        assert!(native_level_already_normalized_cheap(&st.lv, l_param));
        assert!(native_level_already_normalized_cheap(&st.lv, l_mvar));
        assert!(native_level_already_normalized_cheap(&st.lv, l_succ_p));
        assert!(native_level_already_normalized_cheap(&st.lv, l_succ_m));
        assert!(!native_level_already_normalized_cheap(&st.lv, l_max));
        assert!(!native_level_already_normalized_cheap(&st.lv, l_imax));
        assert!(!native_level_already_normalized_cheap(&st.lv, l_succ_max));

        let prop = st.sort(l_zero);
        let f = st.cnst(f_name, &[]);
        let g = st.cnst(g_name, &[]);
        let b0 = st.bvar(0);
        let b1 = st.bvar(1);
        let b2 = st.bvar(2);

        // Non-lambda
        assert!(!is_eta_reducible_native(&st, f));
        // `fun x => f x` -> reducible
        let f_b0 = st.app(f, b0);
        let lam1 = st.lam(x, BI::Default, prop, f_b0);
        assert!(is_eta_reducible_native(&st, lam1));
        // `fun x y => f x y` (`App(App(f, #1), #0)`) -> reducible
        let f_b1 = st.app(f, b1);
        let f_b1_b0 = st.app(f_b1, b0);
        let lam2_inner = st.lam(y, BI::Default, prop, f_b1_b0);
        let lam2 = st.lam(x, BI::Default, prop, lam2_inner);
        assert!(is_eta_reducible_native(&st, lam2));
        // `fun x y => f y x` (swapped indices) -> NOT reducible
        let f_b0_b1 = st.app(f_b0, b1);
        let lam2_swap_in = st.lam(y, BI::Default, prop, f_b0_b1);
        let lam2_swap = st.lam(x, BI::Default, prop, lam2_swap_in);
        assert!(!is_eta_reducible_native(&st, lam2_swap));
        // `fun x y => (g x) x y` (head uses #1 in [0, 2)) -> NOT reducible
        let g_b1 = st.app(g, b1);
        let g_b1_b1 = st.app(g_b1, b1);
        let g_b1_b1_b0 = st.app(g_b1_b1, b0);
        let lam2_used_in = st.lam(y, BI::Default, prop, g_b1_b1_b0);
        let lam2_used = st.lam(x, BI::Default, prop, lam2_used_in);
        assert!(!is_eta_reducible_native(&st, lam2_used));
        // `fun x => #0 #0` (head uses #0) -> NOT reducible
        let b0_b0 = st.app(b0, b0);
        let lam_self = st.lam(x, BI::Default, prop, b0_b0);
        assert!(!is_eta_reducible_native(&st, lam_self));
        // `fun x => #1 #0` (head uses outer #1 >= 1) -> reducible
        let b1_b0 = st.app(b1, b0);
        let lam_outer_bv = st.lam(x, BI::Default, prop, b1_b0);
        assert!(is_eta_reducible_native(&st, lam_outer_bv));
        // `fun x y => #2 #1 #0` (head uses outer #2 >= 2) -> reducible
        let b2_b1 = st.app(b2, b1);
        let b2_b1_b0 = st.app(b2_b1, b0);
        let lam2_outer_in = st.lam(y, BI::Default, prop, b2_b1_b0);
        let lam2_outer = st.lam(x, BI::Default, prop, lam2_outer_in);
        assert!(is_eta_reducible_native(&st, lam2_outer));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn find_fast_eta_and_unnormalized_levels_match_lean_ir() {
        use crate::elab::lean_meta::lend::Lend as _;
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let eta_id = rt.find_str("Lean.Meta.Sym.isEtaReducible._boxed").expect("isEtaReducible._boxed");
                let lvl_id = rt.find_str("_private.Lean.Meta.Sym.Util.0.Lean.Meta.Sym.levelsAlreadyNormalized._lam_0._boxed")
                    .expect("levelsAlreadyNormalized._lam_0._boxed");
                let eta_cl = Obj::closure(eta_id, 1);
                let lvl_cl = Obj::closure(lvl_id, 1);
                assert!(matches!(match_find_pred(rt, eta_cl.borrow()), Some(FindPred::IsEtaReducible)));
                assert!(matches!(match_find_pred(rt, lvl_cl.borrow()), Some(FindPred::IsUnnormalizedLevel)));

                let find_id = super::super::fun(rt, "Lean.Expr.findImpl?");
                let find_fn: Fun<(Ref<'static, Any>, Ref<'static, lean::Expr>), Obj<Opt<lean::Expr>>> = rt.typed_fn(find_id);

                let xn = Obj::<lean::Name>::of_str("x");
                let yn = Obj::<lean::Name>::of_str("y");
                let fn_ = Obj::<lean::Name>::of_str("f");
                let gn = Obj::<lean::Name>::of_str("g");
                let un = Obj::<lean::Name>::of_str("u");
                let mn = Obj::<lean::Name>::of_str("m");

                let l_zero = Obj::<lean::Level>::zero_impl();
                let l_param = constructors::mk_level_param(un);
                let l_mvar = constructors::mk_level_mvar(mn);
                let l_succ_p = constructors::mk_level_succ(rt, l_param.clone()).unwrap();
                let l_succ_m = constructors::mk_level_succ(rt, l_mvar).unwrap();
                let l_max = constructors::mk_level_max(rt, false, l_zero.clone(), l_param.clone()).unwrap();
                let l_imax = constructors::mk_level_max(rt, true, l_param, l_zero.clone()).unwrap();
                let l_succ_max = constructors::mk_level_succ(rt, l_max.clone()).unwrap();

                let prop = constructors::mk_sort(rt, l_zero.clone()).unwrap();
                let sort_ok = constructors::mk_sort(rt, l_succ_p.clone()).unwrap();
                let sort_bad = constructors::mk_sort(rt, l_succ_max).unwrap();
                let const_ok = constructors::mk_const(
                    rt, fn_.clone(), Obj::list_of([l_zero.clone(), l_succ_m].into_iter()),
                ).unwrap();
                let const_bad = constructors::mk_const(
                    rt, gn.clone(), Obj::list_of([l_succ_p, l_imax].into_iter()),
                ).unwrap();
                let f = constructors::mk_const(rt, fn_, Obj::list_of(std::iter::empty())).unwrap();
                let g = constructors::mk_const(rt, gn, Obj::list_of(std::iter::empty())).unwrap();
                let b0 = mk_bvar(rt, 0).unwrap();
                let b1 = mk_bvar(rt, 1).unwrap();

                let f_b0 = mk_app(rt, f.clone(), b0.clone()).unwrap();
                let lam_eta1 = mk_binding(rt, LAM, xn.clone(), prop.clone(), f_b0.clone(), 0).unwrap();

                let f_b1 = mk_app(rt, f.clone(), b1.clone()).unwrap();
                let f_b1_b0 = mk_app(rt, f_b1, b0.clone()).unwrap();
                let lam_eta2_in = mk_binding(rt, LAM, yn.clone(), prop.clone(), f_b1_b0, 0).unwrap();
                let lam_eta2 = mk_binding(rt, LAM, xn.clone(), prop.clone(), lam_eta2_in, 0).unwrap();

                let f_b0_b1 = mk_app(rt, f_b0, b1.clone()).unwrap();
                let lam_swap_in = mk_binding(rt, LAM, yn.clone(), prop.clone(), f_b0_b1, 0).unwrap();
                let lam_swap = mk_binding(rt, LAM, xn.clone(), prop.clone(), lam_swap_in, 0).unwrap();

                let g_b0 = mk_app(rt, g.clone(), b0.clone()).unwrap();
                let g_b0_eta = mk_app(rt, g_b0, lam_eta1.clone()).unwrap();
                let lam_nested_eta = mk_binding(rt, LAM, xn.clone(), prop.clone(), g_b0_eta, 0).unwrap();

                let b1_b0 = mk_app(rt, b1.clone(), b0.clone()).unwrap();
                let lam_outer_bv = mk_binding(rt, LAM, xn.clone(), prop.clone(), b1_b0, 0).unwrap();

                let b0_b0 = mk_app(rt, b0.clone(), b0).unwrap();
                let lam_self = mk_binding(rt, LAM, xn, prop, b0_b0, 0).unwrap();

                let neg_app = mk_app(rt, lam_swap.clone(), const_ok.clone()).unwrap();
                let app_with_bad_lvl = mk_app(rt, neg_app.clone(), const_bad).unwrap();
                let app_with_sort_bad = mk_app(rt, neg_app.clone(), sort_bad).unwrap();
                let app_with_eta = mk_app(rt, neg_app.clone(), lam_eta1.clone()).unwrap();
                let app_all_clean = mk_app(rt, neg_app.clone(), sort_ok).unwrap();

                let lean_cases = vec![
                    lam_eta1, lam_eta2, lam_swap, lam_nested_eta, lam_outer_bv, lam_self,
                    neg_app.clone(), app_with_bad_lvl, app_with_sort_bad, app_with_eta, app_all_clean.clone(),
                ];

                // Build matching K_EXPR handles for every case as well.
                let mut all_cases = Vec::with_capacity(lean_cases.len() * 2);
                for e in &lean_cases {
                    all_cases.push(("lean", e.clone()));
                    let native = super::super::boundary::to_expr_here(rt, e.borrow()).unwrap();
                    let handle = super::super::boundary::lean_expr(&mut rt.host, native);
                    all_cases.push(("kexpr", handle));
                }

                for (pred_name, pred_cl, pred) in [
                    ("isEtaReducible", eta_cl.borrow(), FindPred::IsEtaReducible),
                    ("levelsAlreadyNormalized", lvl_cl.borrow(), FindPred::IsUnnormalizedLevel),
                ] {
                    rt.host.find_neg_cache.clear();
                    for (kind, e) in &all_cases {
                        let expected = find(rt, e.borrow(), pred_cl, false).unwrap();
                        let actual_cold = rt.call_fn(find_fn, (pred_cl, e.borrow())).unwrap();
                        let actual_warm = rt.call_fn(find_fn, (pred_cl, e.borrow())).unwrap();
                        for (pass, actual) in [("cold", actual_cold), ("warm", actual_warm)] {
                            match (expected.borrow().get(), actual.borrow().get()) {
                                (None, None) => {}
                                (Some(x), Some(y)) => {
                                    assert!(
                                        eq(rt, x, y, true).unwrap(),
                                        "{pred_name} ({kind}, {pass}): matched subterm differs"
                                    );
                                }
                                _ => panic!("{pred_name} ({kind}, {pass}): Some/None mismatch"),
                            }
                        }
                    }
                    // Verify shared negative composite was cached with the predicate bit.
                    let bit = 1u16 << (pred as u8);
                    let cached = rt.host.find_neg_cache.get(&app_all_clean.borrow().addr()).map(|(_, m)| *m);
                    assert!(
                        cached.is_some_and(|m| m & bit != 0),
                        "{pred_name}: expected shared negative root in find_neg_cache"
                    );
                }
            });
        }).unwrap().join().unwrap();
    }
}
