//! Lean's C++ term primitives on Lean objects (`kernel/instantiate.cpp`, `abstract.cpp`), for terms that
//! mention free variables or metavariables Lean code made and the engine does not know yet. Nodes are rebuilt
//! with Lean's constructors (`Lean.Expr.app._override`, ...), so their `data` is Lean's; subterms may be
//! handles, read through the same views as the interpreter's `case` and `proj`.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::MetaHost;
use super::handles::term as expr;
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
mod sharing;
mod normalize;
pub(super) mod transform;
mod classify;
mod mark;
mod apps;
pub(super) mod debug;

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(super::lazy_value::fold_result::<C>());
    rt.over_sig(super::lazy_value::used_constants::<C>());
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
pub(super) enum FindPred {
    IsMData,
    IsProj,
    IsLet,
    IsDepLet,
    IsPreMatchCond,
    IsSimpMatchDiscrsOnly,
    IsBinderNameHint,
    IsEtaReducible,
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
#[inline]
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
    if xs.len() == 1 {
        if let Some((k, id)) = variable(rt, xs[0])? {
            if k == FVAR { need_mask |= 1 << 40; } else { need_mask |= 1 << 41; }
            single = Some((k, id.hash(), id));
        }
    } else {
        keys.reserve(xs.len());
        for &x in xs {
            match variable(rt, x)? {
                Some((k, id)) => {
                    if k == FVAR { need_mask |= 1 << 40; } else { need_mask |= 1 << 41; }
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
    // so `K_EXPR` handle subtrees without abstracted MVars prune in O(1) or share one `TCache`.
    let mut known_fvars: smallvec::SmallVec<[u32; 8]> = smallvec::SmallVec::with_capacity(xs.len());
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
    let native_lower_bound = {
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
    if let Some((k, _)) = er.external_word()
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
    if let Some(native) = super::handles::expr_handle(&mut rt.host, er)?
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


/// The constructor index and fields of a level (scalar `zero`, handle or Lean's object): its level fields, or the
/// name of a parameter or metavariable.
enum LevelFields<'a> {
    Levels(smallvec::SmallVec<[Ref<'a, lean::Level>; 2]>),
    Name(Ref<'a, lean::Name>),
}

fn level_view<'a, C: Core>(rt: &mut Rt<H<C>>, l: Ref<'a, lean::Level>) -> R<(usize, LevelFields<'a>)> {
    Ok(match l.view(rt)? {
        LevelView::Zero => (0, LevelFields::Levels(smallvec::SmallVec::new())),
        LevelView::Succ(v) => (1, LevelFields::Levels([v.field0(rt)?].into_iter().collect())),
        LevelView::Max(v) => (2, LevelFields::Levels([v.field0(rt)?, v.field1(rt)?].into_iter().collect())),
        LevelView::Imax(v) => (3, LevelFields::Levels([v.field0(rt)?, v.field1(rt)?].into_iter().collect())),
        LevelView::Param(v) => (4, LevelFields::Name(v.field0(rt)?)),
        LevelView::Mvar(v) => (5, LevelFields::Name(v.field0(rt)?)),
    })
}
pub fn level_eq<C: Core>(rt: &mut Rt<H<C>>, a: Ref<lean::Level>, b: Ref<lean::Level>) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    let (ta, fa) = level_view(rt, a)?;
    let (tb, fb) = level_view(rt, b)?;
    if ta != tb {
        return Ok(false);
    }
    match (fa, fb) {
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
        let (h_side, p_side) = if ae0 { (ra0, b.erase()) } else { (rb0, a.erase()) };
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
    let mut todo: smallvec::SmallVec<[(E<'a>, E<'b>); 16]> = smallvec::smallvec![(a, b)];
    let mut seen: Option<FxHashSet<(usize, usize)>> = None;
    let mut steps: usize = 0;
    while let Some((a, b)) = todo.pop() {
        if a.same(b) {
            continue;
        }
        let (ra, rb) = (a.erase(), b.erase());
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
            steps += 1;
            if steps >= 16 {
                let set = seen.get_or_insert_with(FxHashSet::default);
                if !set.insert((ra.addr(), rb.addr())) {
                    continue;
                }
            }
            match (a.view(rt)?, b.view(rt)?) {
                (ExprView::Bvar(x), ExprView::Bvar(y)) => {
                    let (ix, iy) = (x.de_bruijn_index(rt)?, y.de_bruijn_index(rt)?);
                    if !ix.same(iy) && !ix.eq(iy) {
                        return Ok(false);
                    }
                    continue;
                }
                (ExprView::Fvar(x), ExprView::Fvar(y)) => {
                    if !name_eq(x.fvar_id(rt)?, y.fvar_id(rt)?) {
                        return Ok(false);
                    }
                    continue;
                }
                (ExprView::Mvar(x), ExprView::Mvar(y)) => {
                    if !name_eq(x.mvar_id(rt)?, y.mvar_id(rt)?) {
                        return Ok(false);
                    }
                    continue;
                }
                (ExprView::Sort(x), ExprView::Sort(y)) => {
                    let (lx, ly) = (x.u(rt)?, y.u(rt)?);
                    if !level_eq(rt, lx, ly)? {
                        return Ok(false);
                    }
                    continue;
                }
                (ExprView::Const(x), ExprView::Const(y)) => {
                    if !name_eq(x.decl_name(rt)?, y.decl_name(rt)?) {
                        return Ok(false);
                    }
                    let (ux, uy) = (x.us(rt)?, y.us(rt)?);
                    if !ux.same(uy) && !levels_eq(rt, ux, uy)? {
                        return Ok(false);
                    }
                    continue;
                }
                (ExprView::App(x), ExprView::App(y)) => {
                    let (fa, fb) = (x.fn_(rt)?, y.fn_(rt)?);
                    let (aa, ab) = (x.arg(rt)?, y.arg(rt)?);
                    if !fa.same(fb) { todo.push((fa, fb)); }
                    if !aa.same(ab) { todo.push((aa, ab)); }
                    continue;
                }
                (ExprView::Lam(x), ExprView::Lam(y)) => {
                    if binders && (x.binder_info(rt)? != y.binder_info(rt)?
                        || !name_eq(x.binder_name(rt)?, y.binder_name(rt)?))
                    {
                        return Ok(false);
                    }
                    let (ta, tb) = (x.binder_type(rt)?, y.binder_type(rt)?);
                    let (ba, bb) = (x.body(rt)?, y.body(rt)?);
                    if !ta.same(tb) { todo.push((ta, tb)); }
                    if !ba.same(bb) { todo.push((ba, bb)); }
                    continue;
                }
                (ExprView::ForallE(x), ExprView::ForallE(y)) => {
                    if binders && (x.binder_info(rt)? != y.binder_info(rt)?
                        || !name_eq(x.binder_name(rt)?, y.binder_name(rt)?))
                    {
                        return Ok(false);
                    }
                    let (ta, tb) = (x.binder_type(rt)?, y.binder_type(rt)?);
                    let (ba, bb) = (x.body(rt)?, y.body(rt)?);
                    if !ta.same(tb) { todo.push((ta, tb)); }
                    if !ba.same(bb) { todo.push((ba, bb)); }
                    continue;
                }
                (ExprView::LetE(x), ExprView::LetE(y)) => {
                    if x.nondep(rt)? != y.nondep(rt)?
                        || (binders && !name_eq(x.decl_name(rt)?, y.decl_name(rt)?))
                    {
                        return Ok(false);
                    }
                    let (ta, tb) = (x.type_(rt)?, y.type_(rt)?);
                    let (va, vb) = (x.value(rt)?, y.value(rt)?);
                    let (ba, bb) = (x.body(rt)?, y.body(rt)?);
                    if !ta.same(tb) { todo.push((ta, tb)); }
                    if !va.same(vb) { todo.push((va, vb)); }
                    if !ba.same(bb) { todo.push((ba, bb)); }
                    continue;
                }
                (ExprView::Lit(x), ExprView::Lit(y)) => {
                    if !lit_eq(x.field0(rt)?, y.field0(rt)?) {
                        return Ok(false);
                    }
                    continue;
                }
                (ExprView::Mdata(x), ExprView::Mdata(y)) => {
                    let (da, db) = (x.data(rt)?, y.data(rt)?);
                    if !kvmap_eq(rt, da, db)? {
                        return Ok(false);
                    }
                    let (ba, bb) = (x.expr(rt)?, y.expr(rt)?);
                    if !ba.same(bb) { todo.push((ba, bb)); }
                    continue;
                }
                (ExprView::Proj(x), ExprView::Proj(y)) => {
                    if !name_eq(x.type_name(rt)?, y.type_name(rt)?)
                        || !x.idx(rt)?.eq(y.idx(rt)?)
                    {
                        return Ok(false);
                    }
                    let (ba, bb) = (x.struct_(rt)?, y.struct_(rt)?);
                    if !ba.same(bb) { todo.push((ba, bb)); }
                    continue;
                }
                _ => return Ok(false),
            }
        } else {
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
                    let ok = if ae { eq_native_lean(rt, ea, b, binders)? } else { eq_native_lean(rt, ea, a, binders)? };
                    if !ok {
                        return Ok(false);
                    }
                    continue;
                }
            }
            if expr_data(rt, a)? as u32 != expr_data(rt, b)? as u32 {
                return Ok(false);
            }
        }
        crate::units::unit(crate::units::Path::Eqv);
        steps += 1;
        if steps >= 16 {
            let set = seen.get_or_insert_with(FxHashSet::default);
            if !set.insert((ra.addr(), rb.addr())) {
                continue;
            }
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
            (ExprView::App(x), ExprView::App(y)) => todo.extend([(x.fn_(rt)?, y.fn_(rt)?), (x.arg(rt)?, y.arg(rt)?)]),
            (ExprView::Lam(x), ExprView::Lam(y)) => {
                if binders && (!name_eq(x.binder_name(rt)?, y.binder_name(rt)?) || x.binder_info(rt)? != y.binder_info(rt)?) {
                    return Ok(false);
                }
                todo.extend([(x.binder_type(rt)?, y.binder_type(rt)?), (x.body(rt)?, y.body(rt)?)]);
            }
            (ExprView::ForallE(x), ExprView::ForallE(y)) => {
                if binders && (!name_eq(x.binder_name(rt)?, y.binder_name(rt)?) || x.binder_info(rt)? != y.binder_info(rt)?) {
                    return Ok(false);
                }
                todo.extend([(x.binder_type(rt)?, y.binder_type(rt)?), (x.body(rt)?, y.body(rt)?)]);
            }
            (ExprView::LetE(x), ExprView::LetE(y)) => {
                if x.nondep(rt)? != y.nondep(rt)? || (binders && !name_eq(x.decl_name(rt)?, y.decl_name(rt)?)) {
                    return Ok(false);
                }
                todo.extend([(x.type_(rt)?, y.type_(rt)?), (x.value(rt)?, y.value(rt)?), (x.body(rt)?, y.body(rt)?)]);
            }
            (ExprView::Mdata(x), ExprView::Mdata(y)) => {
                let (da, db) = (x.data(rt)?, y.data(rt)?);
                if !kvmap_eq(rt, da, db)? {
                    return Ok(false);
                }
                todo.push((x.expr(rt)?, y.expr(rt)?));
            }
            (ExprView::Proj(x), ExprView::Proj(y)) => {
                if !name_eq(x.type_name(rt)?, y.type_name(rt)?) || !x.idx(rt)?.eq(y.idx(rt)?) {
                    return Ok(false);
                }
                todo.push((x.struct_(rt)?, y.struct_(rt)?));
            }
            _ => return Ok(false),
        }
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
        MData(Ref<'a, lean::KVMap>, Ref<'b, lean::KVMap>),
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
                    todo.push(Work::AppSpine(xa.fn_(rt)?, xb.fn_(rt)?));
                    todo.push(Work::Pair(xa.arg(rt)?, xb.arg(rt)?, false));
                } else {
                    todo.push(Work::Pair(ca, cb, false));
                }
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
        if !root && ra.is_shared() && rb.is_shared() {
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
                todo.push(Work::AppSpine(x.fn_(rt)?, y.fn_(rt)?));
                todo.push(Work::Pair(x.arg(rt)?, y.arg(rt)?, false));
            }
            (ExprView::Lam(x), ExprView::Lam(y)) => {
                if binders && (x.binder_info(rt)? != y.binder_info(rt)?
                    || !name_eq(x.binder_name(rt)?, y.binder_name(rt)?))
                {
                    return Ok(0);
                }
                let (ta, tb) = (x.binder_type(rt)?, y.binder_type(rt)?);
                let (ba, bb) = (x.body(rt)?, y.body(rt)?);
                if !ba.same(bb) { todo.push(Work::Pair(ba, bb, false)); }
                if !ta.same(tb) { todo.push(Work::Pair(ta, tb, false)); }
            }
            (ExprView::ForallE(x), ExprView::ForallE(y)) => {
                if binders && (x.binder_info(rt)? != y.binder_info(rt)?
                    || !name_eq(x.binder_name(rt)?, y.binder_name(rt)?))
                {
                    return Ok(0);
                }
                let (ta, tb) = (x.binder_type(rt)?, y.binder_type(rt)?);
                let (ba, bb) = (x.body(rt)?, y.body(rt)?);
                if !ba.same(bb) { todo.push(Work::Pair(ba, bb, false)); }
                if !ta.same(tb) { todo.push(Work::Pair(ta, tb, false)); }
            }
            (ExprView::LetE(x), ExprView::LetE(y)) => {
                if x.nondep(rt)? != y.nondep(rt)?
                    || (binders && !name_eq(x.decl_name(rt)?, y.decl_name(rt)?))
                {
                    return Ok(0);
                }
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
                if !name_eq(x.type_name(rt)?, y.type_name(rt)?) || !x.idx(rt)?.eq(y.idx(rt)?) {
                    return Ok(0);
                }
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
            let vn = v.field0(rt)?.erase();
            Ok(super::syntax::same_name(&rt.elab().m.st_ref().names, n, vn))
        }
        (LNode::MVar(i), LevelView::Mvar(v)) => {
            let vn = v.field0(rt)?;
            let n = super::handles::lmvar_name(&mut rt.host, i);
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
    let mut todo: smallvec::SmallVec<[(crate::expr::Expr, E<'b>); 8]> = smallvec::smallvec![(ea, b0)];
    let mut seen: Option<FxHashSet<(u32, usize)>> = None;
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
        steps += 1;
        if steps >= 16 {
            let set = seen.get_or_insert_with(FxHashSet::default);
            if !set.insert((ea.0, br.addr())) {
                continue;
            }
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

/// Fast native `Expr.findImpl?` for recognized zero-capture Lean core predicates on Lean `Expr` objects.
pub(super) fn find_fast_lean<C: Core>(rt: &mut Rt<H<C>>, e: E, p: Ref, pred: FindPred) -> R<Obj<Opt<lean::Expr>>> {
    let req_flag: u32 = match pred {
        FindPred::IsMData => crate::expr::F_MDATA,
        FindPred::IsProj => crate::expr::F_PROJ,
        FindPred::IsLet | FindPred::IsDepLet => crate::expr::F_LET,
        _ => 0,
    };
    let mut seen = FxHashSet::default();
    let mut todo: smallvec::SmallVec<[E<'_>; 32]> = smallvec::smallvec![e];
    while let Some(x) = todo.pop() {
        let rx = x.erase();
        if !rx.is_external() {
            match x.view(rt)? {
                ExprView::Bvar(_) | ExprView::Fvar(_) | ExprView::Mvar(_) | ExprView::Sort(_) | ExprView::Lit(_) => continue,
                ExprView::Const(c) => {
                    if pred == FindPred::IsBinderNameHint && is_binder_name_hint_const(c.decl_name(rt)?) {
                        return Ok(Obj::some(x.to_owned()));
                    }
                    continue;
                }
                ExprView::App(a) => {
                    if rx.is_shared() && !seen.insert(rx.addr()) {
                        continue;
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
                    if rx.is_shared() && !seen.insert(rx.addr()) {
                        continue;
                    }
                    if pred == FindPred::IsEtaReducible {
                        let step = rt.apply_obj::<Obj>(p.to_owned(), [rx.to_owned()])?.borrow().obj_tag();
                        if step != 0 {
                            return Ok(Obj::some(x.to_owned()));
                        }
                    }
                    todo.push(b.body(rt)?);
                    todo.push(b.binder_type(rt)?);
                    continue;
                }
                ExprView::ForallE(b) => {
                    if rx.is_shared() && !seen.insert(rx.addr()) {
                        continue;
                    }
                    todo.push(b.body(rt)?);
                    todo.push(b.binder_type(rt)?);
                    continue;
                }
                ExprView::LetE(l) => {
                    if rx.is_shared() && !seen.insert(rx.addr()) {
                        continue;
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
                    if rx.is_shared() && !seen.insert(rx.addr()) {
                        continue;
                    }
                    if pred == FindPred::IsMData {
                        return Ok(Obj::some(x.to_owned()));
                    }
                    todo.push(m.expr(rt)?);
                    continue;
                }
                ExprView::Proj(pr) => {
                    if rx.is_shared() && !seen.insert(rx.addr()) {
                        continue;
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
            if rx.is_shared() && !seen.insert(rx.addr()) {
                continue;
            }
            let ek = crate::expr::Expr((k >> 32) as u32);
            if req_flag != 0 && (rt.elab().m.st_ref().ex.flags(ek) & req_flag) == 0 {
                continue;
            }
            let res = super::boundary::find_fast_kexpr(rt, p, ek, pred)?;
            if res.borrow().obj_tag() != 0 {
                return Ok(res);
            }
            continue;
        }
        let v = x.view(rt)?;
        if !matches!(v, ExprView::Const(_) | ExprView::Bvar(_) | ExprView::Sort(_)) && x.is_shared() && !seen.insert(x.addr()) {
            continue;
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
            FindPred::IsEtaReducible => {
                if matches!(v, ExprView::Lam(_)) {
                    let step = rt.apply_obj::<Obj>(p.to_owned(), [x.to_owned().erase()])?.borrow().obj_tag();
                    step != 0
                } else { false }
            }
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
    let (ta, fa) = level_view(rt, a)?;
    let (tb, fb) = level_view(rt, b)?;
    if ta != tb {
        return Ok(ta < tb);
    }
    if hash && da as u32 != db as u32 {
        return Ok((da as u32) < db as u32);
    }
    if level_eq(rt, a, b)? {
        return Ok(false);
    }
    match (fa, fb) {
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

/// `instantiateMVars e`: each largest subterm with metavariables that the engine knows instantiated by the engine.
pub fn instantiate_mvars<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<Obj<lean::Expr>> {
    if (expr_flags(rt, e)? >> 41) & 3 == 0 {
        return Ok(e.to_owned());
    }
    if let Some(x) = known_expr(&mut rt.host, e)? {
        let r = rt.elab().m.instantiate_mvars(x);
        if r == x {
            return Ok(e.to_owned());
        }
        return Ok(rt.host.hs.conv_rev_expr(r).unwrap_or_else(|| expr(&mut rt.host, r)));
    }
    replace_at_any_depth(rt, e, &mut |rt, m, _| {
        if (expr_flags(rt, m)? >> 41) & 3 == 0 {
            return keep(m);
        }
        if let Some(x) = known_expr(&mut rt.host, m)? {
            let r = rt.elab().m.instantiate_mvars(x);
            if r == x {
                return keep(m);
            }
            return Ok(Step::Replace(rt.host.hs.conv_rev_expr(r).unwrap_or_else(|| expr(&mut rt.host, r))));
        }
        // An application of a metavariable the engine assigned, over terms of Lean code's own: the value applied to
        // the instantiated arguments, beta-reduced (`instantiateMVars`' `betaRev`).
        if !matches!(m.view(rt)?, ExprView::App(_)) {
            return Ok(Step::Recurse);
        }
        let Some(h) = head_mvar(rt, m)? else { return Ok(Step::Recurse) };
        let Some(x) = known_expr(&mut rt.host, h)? else { return Ok(Step::Recurse) };
        let r = rt.elab().m.instantiate_mvars(x);
        if r == x {
            return Ok(Step::Recurse);
        }
        let args = spine_args(rt, m)?;
        let head = expr(&mut rt.host, r);
        let args = args.iter().map(|&a| instantiate_mvars(rt, a)).collect::<R<smallvec::SmallVec<[Obj<lean::Expr>; 8]>>>()?;
        let args: smallvec::SmallVec<[E; 8]> = args.iter().map(Obj::borrow).collect();
        beta(rt, head.borrow(), &args).map(Step::Replace)
    })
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
                    let n = subst.len();
                    let k = (i - s1) as usize;
                    return Ok(Some(if k < n {
                        let sv = if rev { subst[n - 1 - k] } else { subst[k] };
                        if off == 0 { sv.to_owned() } else { lift(rt, sv, 0, off)? }
                    } else {
                        mk_bvar(rt, i as usize - n)?
                    }));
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
                let n = subst.len();
                let k = (i - s1) as usize;
                Some(if k < n {
                    let sv = if rev { subst[n - 1 - k] } else { subst[k] };
                    if off == 0 { sv.to_owned() } else { lift(rt, sv, 0, off)? }
                } else {
                    mk_bvar(rt, i as usize - n)?
                })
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

/// `instantiateMVars e` under Lean's metavariable context `mctx`, which assigns metavariables the engine leaves
/// unassigned (values with locals it does not know): the engine's instantiation, then each application of a
/// metavariable `mctx` assigns replaced by its value applied to the arguments (beta-reduced), and of a delayed-assigned
/// one whose pending metavariable is assigned by that value with its locals the arguments, as Lean's
/// `instantiateMVars` does.
pub fn instantiate_mvars_in<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, e: E) -> R<Obj<lean::Expr>> {
    instantiate_assignments::<C, false>(rt, mctx, e)
}

/// Read a materialized context directly. Its names and bindings describe the saved state even if
/// a later engine operation has translated some of the same names into native metavariables.
pub(super) fn instantiate_frozen_mvars<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, e: E) -> R<Obj<lean::Expr>> {
    instantiate_assignments::<C, true>(rt, mctx, e)
}

/// Substitute only direct metavariable assignments whose values Lean code itself supplied as plain Lean objects
/// (`rt.host.hs.lean_assigned_names`, `!v.is_external()`), preserving their exact object identity for pointer-keyed
/// tables (e.g. `grind`) while leaving engine `K_EXPR` assignments and delayed assignments to the native engine.
pub(super) fn instantiate_lean_assigned<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, e: E) -> R<Obj<lean::Expr>> {
    if rt.host.hs.lean_assigned_names.is_empty() {
        return Ok(e.to_owned());
    }
    if expr_flags(rt, e)? & (1 << 41) == 0 {
        return Ok(e.to_owned());
    }
    let mut done: FxHashMap<usize, (Obj<lean::Expr>, Option<Obj<lean::Expr>>)> = FxHashMap::default();
    Ok(inst_lean_assigned_go(rt, mctx, e, &mut done, false, true)?.unwrap_or_else(|| e.to_owned()))
}

fn try_subst_lean_assigned_head<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    m: E,
    done: &mut FxHashMap<usize, (Obj<lean::Expr>, Option<Obj<lean::Expr>>)>,
) -> R<Option<Obj<lean::Expr>>> {
    let Some(h) = head_mvar(rt, m)? else { return Ok(None) };
    let ExprView::Mvar(v) = h.view(rt)? else { unreachable!("head_mvar returns Mvar") };
    let name = v.mvar_id(rt)?;
    if !rt.host.hs.lean_assigned_names.contains(&lean_rt::name::NameRef(name)) {
        return Ok(None);
    }
    let Some(value) = super::phm::id_value(mctx.e_assignment(), name) else {
        return Ok(None);
    };
    if value.erase().is_external() {
        return Ok(None);
    }
    let value = inst_lean_assigned_go(rt, mctx, value, done, false, false)?.unwrap_or_else(|| value.to_owned());
    if h.same(m) {
        return Ok(Some(value));
    }
    let args = spine_args(rt, m)?;
    let args = args.iter()
        .map(|&a| Ok(inst_lean_assigned_go(rt, mctx, a, done, false, false)?.unwrap_or_else(|| a.to_owned())))
        .collect::<R<smallvec::SmallVec<[Obj<lean::Expr>; 8]>>>()?;
    let args: smallvec::SmallVec<[E; 8]> = args.iter().map(Obj::borrow).collect();
    beta(rt, value.borrow(), &args).map(Some)
}

fn inst_lean_assigned_go<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    m: E,
    done: &mut FxHashMap<usize, (Obj<lean::Expr>, Option<Obj<lean::Expr>>)>,
    in_app_head: bool,
    root: bool,
) -> R<Option<Obj<lean::Expr>>> {
    let er = m.erase();
    let flags = if !er.is_external() {
        er.scalar_field::<u64>(er.num_objs(), 0)
    } else {
        expr_flags(rt, m)?
    };
    if flags & (1 << 41) == 0 {
        return Ok(None);
    }
    let cacheable = !root && m.is_shared();
    if cacheable && !done.is_empty() && let Some((_, r)) = done.get(&m.addr()) {
        return Ok(r.clone());
    }
    let r = match m.view(rt)? {
        ExprView::Mvar(_) => try_subst_lean_assigned_head(rt, mctx, m, done)?,
        ExprView::App(v) => {
            if !in_app_head
                && let Some(sub) = try_subst_lean_assigned_head(rt, mctx, m, done)?
            {
                Some(sub)
            } else {
                let (x, y) = (v.fn_(rt)?, v.arg(rt)?);
                let a = inst_lean_assigned_go(rt, mctx, x, done, true, false)?;
                let b = inst_lean_assigned_go(rt, mctx, y, done, false, false)?;
                match (a, b) {
                    (None, None) => None,
                    (a, b) => Some(mk_app(rt, a.unwrap_or_else(|| x.to_owned()), b.unwrap_or_else(|| y.to_owned()))?),
                }
            }
        }
        ExprView::Lam(v) => {
            let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
            let ty = inst_lean_assigned_go(rt, mctx, x, done, false, false)?;
            let b = inst_lean_assigned_go(rt, mctx, y, done, false, false)?;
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
            let ty = inst_lean_assigned_go(rt, mctx, x, done, false, false)?;
            let b = inst_lean_assigned_go(rt, mctx, y, done, false, false)?;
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
            let ty = inst_lean_assigned_go(rt, mctx, x, done, false, false)?;
            let val = inst_lean_assigned_go(rt, mctx, y, done, false, false)?;
            let b = inst_lean_assigned_go(rt, mctx, z, done, false, false)?;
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
            match inst_lean_assigned_go(rt, mctx, old, done, false, false)? {
                None => None,
                Some(x) => {
                    let d = v.data(rt)?.to_owned();
                    Some(mk_mdata(rt, d, x)?)
                }
            }
        }
        ExprView::Proj(v) => {
            let old = v.struct_(rt)?;
            match inst_lean_assigned_go(rt, mctx, old, done, false, false)? {
                None => None,
                Some(x) => {
                    let s = v.type_name(rt)?.to_owned();
                    let i = v.idx(rt)?.to_owned();
                    Some(mk_proj(rt, s, i, x)?)
                }
            }
        }
        _ => None,
    };
    if cacheable {
        done.insert(m.addr(), (m.to_owned(), r.clone()));
    }
    Ok(r)
}

pub(super) use levels::instantiate_frozen_level;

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

fn instantiate_assignments<C: Core, const FROZEN: bool>(rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, e: E) -> R<Obj<lean::Expr>> {
    let flags = expr_flags(rt, e)?;
    if (flags >> 41) & 3 == 0 {
        return Ok(e.to_owned());
    }
    if !FROZEN {
        let e2 = instantiate_mvars(rt, e)?;
        if expr_flags(rt, e2.borrow())? & (1 << 41) == 0 {
            return Ok(e2);
        }
        let mut done = Instantiated::default();
        return inst_assign_go::<C, false>(rt, mctx, e2.borrow(), &mut done, false, true);
    }
    if let Some(mut done) = rt.host.frozen_mctxs.take_inst_cache(mctx) {
        if let Some((_, r)) = done.terms.get(&e.addr()) {
            let r = r.clone();
            rt.host.frozen_mctxs.put_inst_cache(mctx, done);
            return Ok(r);
        }
        let res = inst_assign_go::<C, true>(rt, mctx, e, &mut done, false, true);
        rt.host.frozen_mctxs.put_inst_cache(mctx, done);
        return res;
    }
    let mut done = Instantiated::default();
    inst_assign_go::<C, true>(rt, mctx, e, &mut done, false, true)
}

fn instantiate_assignments_in<C: Core, const FROZEN: bool>(rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, e: E, done: &mut Instantiated) -> R<Obj<lean::Expr>> {
    if let Some((_, r)) = done.terms.get(&e.addr()) {
        return Ok(r.clone());
    }
    let instantiated;
    let given = e;
    let e = if FROZEN { e } else {
        instantiated = instantiate_mvars(rt, e)?;
        instantiated.borrow()
    };
    let flags = expr_flags(rt, e)?;
    if flags & (1 << 41) == 0 && !(FROZEN && flags & (1 << 42) != 0) {
        let out = e.to_owned();
        done.terms.insert(given.addr(), (given.to_owned(), out.clone()));
        return Ok(out);
    }
    let r = inst_assign_go::<C, FROZEN>(rt, mctx, e, done, false, false)?;
    done.terms.insert(given.addr(), (given.to_owned(), r.clone()));
    Ok(r)
}

/// Try substituting `m` when it is an assigned or delayed-assigned `MVar` or an application spine headed by one.
/// Called at `MVar` nodes and at outermost `App` nodes (`!in_app_head`), avoiding O(arity^2) `head_mvar` scans.
fn try_subst_mvar_head<C: Core, const FROZEN: bool>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    m: E,
    done: &mut Instantiated,
) -> R<Option<Obj<lean::Expr>>> {
    let Some(h) = head_mvar(rt, m)? else { return Ok(None) };
    let ExprView::Mvar(v) = h.view(rt)? else { unreachable!("head_mvar returns Mvar") };
    let name = v.mvar_id(rt)?;
    if let Some(value) = super::phm::id_value(mctx.e_assignment(), name) {
        let value = instantiate_assignments_in::<C, FROZEN>(rt, mctx, value, done)?;
        if h.same(m) {
            return Ok(Some(value));
        }
        let args = spine_args(rt, m)?;
        let args = args.iter().map(|&a| instantiate_assignments_in::<C, FROZEN>(rt, mctx, a, done)).collect::<R<smallvec::SmallVec<[Obj<lean::Expr>; 8]>>>()?;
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
            let value = instantiate_assignments_in::<C, FROZEN>(rt, mctx, pending.borrow(), done);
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
    let args = args.iter().map(|&a| instantiate_assignments_in::<C, FROZEN>(rt, mctx, a, done)).collect::<R<smallvec::SmallVec<[Obj<lean::Expr>; 8]>>>()?;
    let args: smallvec::SmallVec<[E; 8]> = args.iter().map(Obj::borrow).collect();
    let r = instantiate(rt, body.borrow(), 0, &args[..n], true)?;
    apply(rt, r, &args[n..]).map(Some)
}

fn inst_assign_go<C: Core, const FROZEN: bool>(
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
    let level_mvars = FROZEN && flags & (1 << 42) != 0;
    if !expr_mvars && !level_mvars {
        return Ok(m.to_owned());
    }
    // Cache shared subterms (plus frozen roots so repeated linter calls hit in O(1)) without bloating the map with unshared nodes.
    let cacheable = (FROZEN && root) || (!root && m.is_shared());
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
                if let Some(sub) = try_subst_mvar_head::<C, FROZEN>(rt, mctx, m, done)? { sub } else { m.to_owned() }
            }
            ExprView::App(v) => {
                if expr_mvars && !in_app_head
                    && let Some(sub) = try_subst_mvar_head::<C, FROZEN>(rt, mctx, m, done)?
                {
                    sub
                } else {
                    let (x, y) = (v.fn_(rt)?, v.arg(rt)?);
                    let a = inst_assign_go::<C, FROZEN>(rt, mctx, x, done, true, false)?;
                    let b = inst_assign_go::<C, FROZEN>(rt, mctx, y, done, false, false)?;
                    if a.borrow().same(x) && b.borrow().same(y) { drop((a, b)); m.to_owned() }
                    else { mk_app(rt, a, b)? }
                }
            }
            ExprView::Lam(v) => {
                let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                let ty = inst_assign_go::<C, FROZEN>(rt, mctx, x, done, false, false)?;
                let b = inst_assign_go::<C, FROZEN>(rt, mctx, y, done, false, false)?;
                if ty.borrow().same(x) && b.borrow().same(y) { drop((ty, b)); m.to_owned() }
                else {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    mk_binding(rt, LAM, n, ty, b, bi)?
                }
            }
            ExprView::ForallE(v) => {
                let (x, y) = (v.binder_type(rt)?, v.body(rt)?);
                let ty = inst_assign_go::<C, FROZEN>(rt, mctx, x, done, false, false)?;
                let b = inst_assign_go::<C, FROZEN>(rt, mctx, y, done, false, false)?;
                if ty.borrow().same(x) && b.borrow().same(y) { drop((ty, b)); m.to_owned() }
                else {
                    let n = v.binder_name(rt)?.to_owned();
                    let bi = v.binder_info(rt)?;
                    mk_binding(rt, FORALL, n, ty, b, bi)?
                }
            }
            ExprView::LetE(v) => {
                let (x, y, z) = (v.type_(rt)?, v.value(rt)?, v.body(rt)?);
                let ty = inst_assign_go::<C, FROZEN>(rt, mctx, x, done, false, false)?;
                let val = inst_assign_go::<C, FROZEN>(rt, mctx, y, done, false, false)?;
                let b = inst_assign_go::<C, FROZEN>(rt, mctx, z, done, false, false)?;
                if ty.borrow().same(x) && val.borrow().same(y) && b.borrow().same(z) { drop((ty, val, b)); m.to_owned() }
                else {
                    let n = v.decl_name(rt)?.to_owned();
                    let nd = v.nondep(rt)?;
                    mk_let(rt, n, ty, val, b, nd)?
                }
            }
            ExprView::Mdata(v) => {
                let old = v.expr(rt)?;
                let x = inst_assign_go::<C, FROZEN>(rt, mctx, old, done, false, false)?;
                if x.borrow().same(old) { drop(x); m.to_owned() }
                else { let d = v.data(rt)?.to_owned(); mk_mdata(rt, d, x)? }
            }
            ExprView::Proj(v) => {
                let old = v.struct_(rt)?;
                let x = inst_assign_go::<C, FROZEN>(rt, mctx, old, done, false, false)?;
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
            saved.push((g, kind, std::mem::replace(&mut rt.fns[g as usize].host, false)));
        }
        let r = rt.call_fn(f, args);
        for (g, kind, host) in saved {
            rt.fns[g as usize].kind = kind;
            rt.fns[g as usize].host = host;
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
}
