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
    let hash = lean_rt::name::mix_hash(depth, ed as u32 as u64) as u32 as u64;
    let data = hash | (depth.min(255) << 32) | (ed & !((255u64 << 32) | 0xffff_ffff));
    Ok(Obj::<lean::Expr>::mdata_impl(data, d, e))
}
/// `Expr.proj s i e`.
pub(super) fn mk_proj<C: Core>(rt: &mut Rt<H<C>>, s: Obj<lean::Name>, i: Obj<Nat>, e: Obj<lean::Expr>) -> R<Obj<lean::Expr>> {
    if let Some(idx) = i.borrow().to_machine::<u64>() {
        let ed = expr_data(rt, e.borrow())?;
        let depth = ((ed >> 32) & 255) + 1;
        let hash = lean_rt::name::mix_hash(depth, lean_rt::name::mix_hash(s.borrow().hash(), lean_rt::name::mix_hash(idx, ed as u32 as u64))) as u32 as u64;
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

/// Per-call Pass-1 state: direct and universe-level instantiation only (delayed metavariables
/// are left unexpanded and flagged via `has_del`, while their pending goals are pre-normalized).
struct Pass1Ctx<'a> {
    mctx: Option<Ref<'a, lean::MetavarContext>>,
    e_assign_empty: bool,
    d_assign_empty: bool,
    l_assign_empty: bool,
    lean_first: bool,
    cache: &'a mut FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>, bool)>,
    visiting_lean: rustc_hash::FxHashSet<crate::name::Name>,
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
        lean_first: false,
        cache: &mut cache,
        visiting_lean: Default::default(),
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

/// Expand a directly-assigned metavariable in Pass 1 (respecting `lean_first` for Lean-assigned object identity),
/// without expanding any delayed-assigned metavariables.
fn direct_mvar_val<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: &mut Pass1Ctx<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<(Obj<lean::Expr>, bool)>> {
    let skip_lean_first = if ctx.lean_first && rt.elab().m.has_delayed_writebacks() {
        let mid = rt.host.hs.mvar_bindings().get(&lean_rt::name::NameRef(name)).copied();
        mid.is_some_and(|mid| {
            rt.elab().m.is_delayed_written_back(mid) && rt.elab().m.assignment(mid).is_some()
        })
    } else {
        false
    };
    if ctx.lean_first
        && !skip_lean_first
        && !ctx.e_assign_empty
        && let Some(mctx) = ctx.mctx
        && let Some(val) = super::phm::id_value(mctx.e_assignment(), name)
    {
        let key = super::syntax::native_name_ref(&mut rt.host, name);
        if ctx.visiting_lean.insert(key) {
            let res = pass1_direct(rt, val, ctx, false, false);
            ctx.visiting_lean.remove(&key);
            return res.map(Some);
        }
    }
    if let Some(&mid) = rt.host.hs.mvar_bindings().get(&lean_rt::name::NameRef(name))
        && rt.elab().m.assignment(mid).is_some()
    {
        let mvar_expr = rt.elab().m.st().mvar(mid);
        let (val_native, mut has_del) = rt.elab().m.instantiate_direct_pass1(mvar_expr);
        let mut head = lean_term(rt, val_native)?;
        if (!ctx.e_assign_empty || !ctx.l_assign_empty || !ctx.d_assign_empty)
            && (expr_flags(rt, head.borrow())? >> 41) & 3 != 0
        {
            let (h2, d2) = pass1_direct(rt, head.borrow(), ctx, false, false)?;
            head = h2;
            has_del |= d2;
        }
        return Ok(Some((head, has_del)));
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
            return res.map(Some);
        }
    }
    Ok(None)
}

/// Check whether `name` is delayed-assigned (in the engine or in `mctx.d_assignment`) with an assigned
/// pending goal, pre-normalizing its native pending goal with Pass-1 write-back if present.
fn check_delayed_mvar_pass1<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: &Pass1Ctx<'_>,
    name: Ref<'_, lean::Name>,
) -> bool {
    let mut has_del = false;
    if let Some(&mid) = rt.host.hs.mvar_bindings().get(&lean_rt::name::NameRef(name)) {
        if rt.elab().m.prenorm_delayed_pending(mid) {
            has_del = true;
        } else if !ctx.e_assign_empty
            && let Some(mctx) = ctx.mctx
            && let Some(pending) = rt.elab().m.delayed(mid).map(|d| d.pending)
        {
            let pname = super::handles::mvar_name(&mut rt.host, pending);
            if super::phm::id_value(mctx.e_assignment(), pname.borrow()).is_some() {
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
        let pmid = rt
            .host
            .hs
            .mvar_bindings()
            .get(&lean_rt::name::NameRef(pname))
            .copied();
        let pending_assigned = pmid.is_some_and(|pmid| rt.elab().m.assignment(pmid).is_some())
            || (!ctx.e_assign_empty && super::phm::id_value(mctx.e_assignment(), pname).is_some());
        if pending_assigned {
            has_del = true;
        }
    }
    has_del
}

/// Instantiate a universe level in Pass 1 (native `instantiate_level`, then `mctx.l_assignment` if non-empty).
fn pass1_level<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: &Pass1Ctx<'_>,
    old: Ref<'_, lean::Level>,
) -> R<Obj<lean::Level>> {
    let mut cur = if constructors::level_bits(rt, old)? & (1 << 32) != 0
        && let Some(lu) = super::handles::known_level(&mut rt.host, old.erase())?
    {
        let l2 = rt.elab().m.instantiate_level(lu);
        if l2 == lu { old.to_owned() } else { super::handles::level(&mut rt.host, l2) }
    } else {
        old.to_owned()
    };
    if !ctx.l_assign_empty
        && let Some(mctx) = ctx.mctx
        && constructors::level_bits(rt, cur.borrow())? & (1 << 32) != 0
    {
        let next = instantiate_frozen_level(rt, mctx, cur.borrow())?;
        if !next.borrow().same(cur.borrow()) {
            cur = next;
        }
    }
    Ok(cur)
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
    if er.is_external() && !ctx.lean_first && let Some(x) = known_expr(&mut rt.host, m)? {
        let (r, has_del) = rt.elab().m.instantiate_direct_pass1(x);
        let mctx_empty = ctx.e_assign_empty && ctx.d_assign_empty && ctx.l_assign_empty;
        if mctx_empty || !rt.elab().m.st_ref().ex.has_any_mvar(r) {
            let out = if r == x { m.to_owned() } else { lean_term(rt, r)? };
            if cacheable {
                ctx.cache.insert(m.addr(), (m.to_owned(), out.clone(), has_del));
            }
            return Ok((out, has_del));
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
                let d = check_delayed_mvar_pass1(rt, ctx, name);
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

/// Pass 2 (`instantiate_delayed_fn`) over Lean `Expr` objects, mirroring `meta/inst.rs::DelayedPass2`
/// for both engine and Lean-context delayed assignments with exact resolvability checks, fused
/// fvar substitution, inner-mode write-back suppression, and outer-mode write-back.
struct LeanDelayedPass2<'a, 'b> {
    p1: &'a mut Pass1Ctx<'b>,
    fvar_subst: FxHashMap<FVarKey, (u32, Obj<lean::Expr>)>,
    /// `0` = in-progress (cycle guard), `1` = resolvable, `2` = not resolvable.
    resolvable_pending: FxHashMap<MVarKey, u8>,
    resolvable_expr: FxHashMap<usize, (Obj<lean::Expr>, bool)>,
    outer_cache: FxHashMap<(usize, bool), (Obj<lean::Expr>, Obj<lean::Expr>)>,
    /// Per-`visit_delayed` scope DAG cache keyed by `(addr, in_app_head, depth)`.
    inner_cache: FxHashMap<(usize, bool, u32), (Obj<lean::Expr>, Obj<lean::Expr>)>,
    already_normalized: rustc_hash::FxHashSet<MVarKey>,
    depth: u32,
    force_inner: bool,
}

impl<'a, 'b> LeanDelayedPass2<'a, 'b> {
    fn new(p1: &'a mut Pass1Ctx<'b>) -> Self {
        Self {
            p1,
            fvar_subst: FxHashMap::default(),
            resolvable_pending: FxHashMap::default(),
            resolvable_expr: FxHashMap::default(),
            outer_cache: FxHashMap::default(),
            inner_cache: FxHashMap::default(),
            already_normalized: Default::default(),
            depth: 0,
            force_inner: false,
        }
    }

    #[inline]
    fn in_outer_mode(&self) -> bool {
        !self.force_inner && self.fvar_subst.is_empty()
    }

    fn lookup_delayed<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        name: Ref<'_, lean::Name>,
    ) -> R<Option<DelayedEntry>> {
        if let Some(&mid) = rt.host.hs.mvar_bindings().get(&lean_rt::name::NameRef(name))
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
        if !self.p1.d_assign_empty
            && let Some(mctx) = self.p1.mctx
            && let Some(a) = super::phm::id_value(mctx.d_assignment(), name)
        {
            let mut fvars = smallvec::SmallVec::with_capacity(a.fvars().len());
            for fv_e in a.fvars().iter() {
                let ExprView::Fvar(fv) = fv_e.view(rt)? else { return Ok(None) };
                let fv_name = fv.fvar_id(rt)?;
                fvars.push(fvar_key_of(rt, fv_name));
            }
            let pname = a.mvar_id_pending();
            let pending_key = mvar_key_of(rt, pname);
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
        if let MVarKey::Native(p_mid) = pending_key
            && let Some(v_nat) = rt.elab().m.assignment(p_mid)
        {
            let v_obj = lean_term(rt, v_nat)?;
            if (!self.p1.e_assign_empty || !self.p1.l_assign_empty)
                && rt.elab().m.st_ref().ex.has_any_mvar(v_nat)
            {
                let (v_p1, _) = pass1_direct(rt, v_obj.borrow(), self.p1, false, false)?;
                return Ok(Some(v_p1));
            }
            return Ok(Some(v_obj));
        }
        if !self.p1.e_assign_empty
            && let Some(mctx) = self.p1.mctx
            && let Some(pname) = pending_lean_name
            && let Some(v_lean) = super::phm::id_value(mctx.e_assignment(), pname)
        {
            let (v_p1, _) = pass1_direct(rt, v_lean, self.p1, false, false)?;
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
    ) -> R<()> {
        debug_assert!(self.in_outer_mode());
        if !self.already_normalized.insert(pending_key) {
            return Ok(());
        }
        if let MVarKey::Native(p_mid) = pending_key
            && let Some(a_nat) = rt.elab().m.assignment(p_mid)
        {
            let a_lean = lean_term(rt, a_nat)?;
            let a_new = self.visit(rt, a_lean.borrow(), false)?;
            if !a_new.borrow().same(a_lean.borrow())
                && let Some(a_new_nat) = known_expr(&mut rt.host, a_new.borrow())?
                && rt.elab().m.normalize_pending_assignment(p_mid, a_new_nat)
            {
                self.p1.cache.clear();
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
        let fvar_count = entry.fvars.len();
        let saved_force_inner = self.force_inner;
        self.force_inner = true;
        let saved_inner_cache = std::mem::take(&mut self.inner_cache);
        let mut saved_entries = smallvec::SmallVec::<[(FVarKey, Option<(u32, Obj<lean::Expr>)>); 8]>::with_capacity(fvar_count);
        for (i, &key) in entry.fvars.iter().enumerate() {
            let old = self.fvar_subst.insert(key, (self.depth, visited_args[i].clone()));
            saved_entries.push((key, old));
        }
        let pname = entry.pending_lean_name.as_ref().map(Obj::borrow);
        let pending_val = self
            .pending_assignment(rt, entry.pending_key, pname)?
            .expect("resolvable pending mvar must be assigned");
        let val_new = self.visit(rt, pending_val.borrow(), false);
        self.force_inner = saved_force_inner;
        self.inner_cache = saved_inner_cache;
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
        let outer = self.in_outer_mode();
        if outer {
            if let Some((_, r)) = self.outer_cache.get(&(e.addr(), in_app_head)) {
                return Ok(r.clone());
            }
        } else if let Some((_, r)) = self.inner_cache.get(&(e.addr(), in_app_head, self.depth)) {
            return Ok(r.clone());
        }
        let r = match e.view(rt)? {
            ExprView::Fvar(v) => {
                let fv_name = v.fvar_id(rt)?;
                let key = fvar_key_of(rt, fv_name);
                if let Some(&(entry_depth, ref val)) = self.fvar_subst.get(&key) {
                    let d = self.depth - entry_depth;
                    if d == 0 {
                        return Ok(val.clone());
                    } else {
                        return lift(rt, val.borrow(), 0, d);
                    }
                }
                return Ok(e.to_owned());
            }
            ExprView::Mvar(_) => return Ok(e.to_owned()),
            ExprView::App(v) => {
                if expr_mvars && !in_app_head && let Some(h) = head_mvar(rt, e)? {
                    let ExprView::Mvar(mv) = h.view(rt)? else { unreachable!("head_mvar returns Mvar") };
                    let name = mv.mvar_id(rt)?;
                    if let Some(entry) = self.lookup_delayed(rt, name)? {
                        let args = spine_args(rt, e)?;
                        if entry.fvars.len() <= args.len() {
                            let pname = entry.pending_lean_name.as_ref().map(Obj::borrow);
                            if self.is_resolvable_pending(rt, entry.pending_key, pname)? {
                                let res = self.visit_delayed(rt, &entry, &args)?;
                                if outer {
                                    self.outer_cache.insert((e.addr(), in_app_head), (e.to_owned(), res.clone()));
                                } else {
                                    self.inner_cache.insert((e.addr(), in_app_head, self.depth), (e.to_owned(), res.clone()));
                                }
                                return Ok(res);
                            }
                            self.normalize_unresolvable_pending(rt, entry.pending_key)?;
                        }
                    }
                }
                let (x, y) = (v.fn_(rt)?, v.arg(rt)?);
                let a = self.visit(rt, x, true)?;
                let b = self.visit(rt, y, false)?;
                if a.borrow().same(x) && b.borrow().same(y) {
                    drop((a, b));
                    e.to_owned()
                } else {
                    mk_app(rt, a, b)?
                }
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
        if outer {
            self.outer_cache.insert((e.addr(), in_app_head), (e.to_owned(), r.clone()));
        } else {
            self.inner_cache.insert((e.addr(), in_app_head, self.depth), (e.to_owned(), r.clone()));
        }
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
    instantiate_live_mvars(rt, mctx, e)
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

/// Cross-call instantiation cache for the active non-frozen `MetavarContext`.
const LIVE_INST_CACHE_CAP: usize = 32_768;

#[derive(Clone, PartialEq, Eq)]
struct LiveFullKey {
    state_id: u64,
    assign_rev: u64,
    delayed_wb_epoch: u64,
    undo_epoch: u64,
    num_mvars: usize,
    num_lmvars: usize,
    mvar_bindings_len: usize,
    lmvar_bindings_len: usize,
    fvar_map_gen: u64,
    fvar_of_len: usize,
    lean_assigned_values: bool,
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
    pass1: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>, bool)>,
    root_results: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>)>,
}

impl LiveInstCache {
    fn new(
        mctx: Ref<lean::MetavarContext>,
        renames: super::handles::Renames,
        full_key: LiveFullKey,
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
            pass1: FxHashMap::default(),
            root_results: FxHashMap::default(),
        }
    }

    fn refresh(
        &mut self,
        mctx: Ref<lean::MetavarContext>,
        renames: super::handles::Renames,
        full_key: LiveFullKey,
    ) {
        let ea = mctx.e_assignment().erase();
        let da = mctx.d_assignment().erase();
        let la = mctx.l_assignment().erase();
        let lean_same = self.e_assign.borrow().same(ea)
            && self.d_assign.borrow().same(da)
            && self.l_assign.borrow().same(la);
        if !lean_same {
            self.e_assign = ea.to_owned();
            self.d_assign = da.to_owned();
            self.l_assign = la.to_owned();
            self.e_assign_empty = super::phm::phm_empty(mctx.e_assignment());
            self.d_assign_empty = super::phm::phm_empty(mctx.d_assignment());
            self.l_assign_empty = super::phm::phm_empty(mctx.l_assignment());
            self.pass1.clear();
            self.root_results.clear();
        }
        if self.full_key != full_key || !self.full_renames.same(&renames) {
            self.full_key = full_key;
            self.full_renames = renames;
            self.pass1.clear();
            self.root_results.clear();
        }
        if self.pass1.len() >= LIVE_INST_CACHE_CAP {
            self.pass1.clear();
        }
        if self.root_results.len() >= LIVE_INST_CACHE_CAP {
            self.root_results.clear();
        }
    }
}

fn live_full_key<C: Core>(rt: &mut Rt<H<C>>) -> LiveFullKey {
    let mvar_bindings_len = rt.host.hs.mvar_bindings().len();
    let lmvar_bindings_len = rt.host.hs.lmvar_bindings().len();
    let fvar_map_gen = rt.host.hs.fvar_map_gen();
    let fvar_of_len = rt.host.hs.fvar_of.len();
    let lean_assigned_values = rt.host.hs.lean_assigned_values;
    let context_swap_gen = rt.host.hs.context_swap_gen();
    let m = &rt.elab().m;
    LiveFullKey {
        state_id: m.state_id(),
        assign_rev: m.assignment_revision(),
        delayed_wb_epoch: m.delayed_wb_epoch(),
        undo_epoch: m.undo_epoch(),
        num_mvars: m.num_mvars(),
        num_lmvars: m.num_lmvars(),
        mvar_bindings_len,
        lmvar_bindings_len,
        fvar_map_gen,
        fvar_of_len,
        lean_assigned_values,
        context_swap_gen,
    }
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
    let renames = rt.host.hs.renames();
    let full_key = live_full_key(rt);
    let mut cache = match rt.host.live_inst_cache.take() {
        Some(mut c) => {
            c.refresh(mctx, renames, full_key);
            c
        }
        None => LiveInstCache::new(mctx, renames, full_key),
    };
    let res = instantiate_live_mvars_with(rt, mctx, e, &mut cache);
    if res.is_ok() {
        rt.host.live_inst_cache = Some(cache);
    }
    res
}

fn instantiate_live_mvars_with<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    e: E,
    cache: &mut LiveInstCache,
) -> R<Obj<lean::Expr>> {
    if let Some((_, r)) = cache.root_results.get(&e.addr()) {
        return Ok(r.clone());
    }
    let mut p1 = Pass1Ctx {
        mctx: Some(mctx),
        e_assign_empty: cache.e_assign_empty,
        d_assign_empty: cache.d_assign_empty,
        l_assign_empty: cache.l_assign_empty,
        lean_first: rt.host.hs.lean_assigned_values,
        cache: &mut cache.pass1,
        visiting_lean: Default::default(),
    };
    let (e1, has_del) = pass1_direct(rt, e, &mut p1, false, true)?;
    let out = if !has_del {
        e1
    } else {
        let mut p2 = LeanDelayedPass2::new(&mut p1);
        p2.visit(rt, e1.borrow(), false)?
    };
    cache.root_results.insert(e.addr(), (e.to_owned(), out.clone()));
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

                let r1 = instantiate_live_mvars(rt, mctx.borrow(), app_obj.borrow()).unwrap();
                assert!(r1.borrow().same(app_obj.borrow()), "unassigned mvar leaves app unchanged");
                assert!(rt.host.live_inst_cache.as_ref().is_some_and(|c| c.root_results.contains_key(&app_obj.borrow().addr())));

                // Assign `?mid := let y := Prop in fun _ => y` (exercises beta_zeta_lean with unknown fvar arg).
                let b1 = rt.elab().m.st().bvar(1);
                let lam = rt.elab().m.st().lam(crate::name::Name::ANON, crate::expr::BI::Default, prop_nat, b1);
                let let_val = rt.elab().m.st().mk(crate::expr::E::Let(
                    crate::name::Name::ANON, prop_nat, prop_nat, lam, false,
                ));
                rt.elab().m.assign(mid, let_val);
                let r2 = instantiate_live_mvars(rt, mctx.borrow(), app_obj.borrow()).unwrap();
                assert!(eq(rt, r2.borrow(), prop.borrow(), false).unwrap(), "beta_zeta should reduce to Prop");

                // Second call under same state hits root_results cache with identical pointer.
                let r2_again = instantiate_live_mvars(rt, mctx.borrow(), app_obj.borrow()).unwrap();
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
                let r3 = instantiate_live_mvars(rt, mctx.borrow(), dapp.borrow()).unwrap();
                assert!(r3.borrow().same(unknown_fv.borrow()), "delayed assignment should substitute unknown fvar arg");

                let m_to_d_e = rt.elab().m.new_mvar(fn_ty, crate::meta::MKind::Natural);
                let crate::expr::E::MVar(m_to_d) = rt.elab().m.st_ref().get(m_to_d_e) else { unreachable!() };
                rt.elab().m.assign(m_to_d, delayed_e);
                let m_to_d_name = super::super::handles::mvar_name(&mut rt.host, m_to_d);
                let m_to_d_app = mk_app(rt, mk_mvar(m_to_d_name), unknown_fv.clone()).unwrap();
                let r3b = instantiate_live_mvars(rt, mctx.borrow(), m_to_d_app.borrow()).unwrap();
                assert!(r3b.borrow().same(unknown_fv.borrow()), "direct assignment to delayed mvar must resolve applied result");

                // 3. Level metavariable instantiation inside Sort.
                let lm_nat = rt.elab().m.new_lmvar();
                let crate::level::LNode::MVar(lmid) = rt.elab().m.st_ref().lv.get(lm_nat) else { unreachable!() };
                let lm_obj = super::super::handles::level(&mut rt.host, lm_nat);
                let sort_lm = constructors::mk_sort(rt, lm_obj).unwrap();
                let r4a = instantiate_live_mvars(rt, mctx.borrow(), sort_lm.borrow()).unwrap();
                assert!(r4a.borrow().same(sort_lm.borrow()));
                let one_lv = rt.elab().m.st().lv.one();
                rt.elab().m.lassign_set(lmid, one_lv);
                let r4b = instantiate_live_mvars(rt, mctx.borrow(), sort_lm.borrow()).unwrap();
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
                let r5a = instantiate_live_mvars(rt, mctx_assigned.borrow(), lean_mvar_obj.borrow()).unwrap();
                assert!(r5a.borrow().same(lean_val.borrow()), "Lean-first pass must preserve assigned Lean object identity");

                // Unassigned mvar under non-empty mctx: Pass 1 leaves unchanged, Pass 2a leaves unchanged, Pass 2b skipped.
                let unass_mvar = mk_mvar(Obj::<lean::Name>::of_str("live.unassigned.other"));
                let pair_app = mk_app(rt, unass_mvar.clone(), lean_mvar_obj).unwrap();
                let r5b = instantiate_live_mvars(rt, mctx_assigned.borrow(), pair_app.borrow()).unwrap();
                let ExprView::App(r5b_app) = r5b.borrow().view(rt).unwrap() else { panic!("expected App") };
                assert!(r5b_app.fn_(rt).unwrap().same(unass_mvar.borrow()));
                assert!(r5b_app.arg(rt).unwrap().same(lean_val.borrow()));
                // Bare unassigned mvar exercises the exact `lean_pass_ran && e2.same(lean)` path.
                let r5c = instantiate_live_mvars(rt, mctx_assigned.borrow(), unass_mvar.borrow()).unwrap();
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
                    let live_first = instantiate_live_mvars(rt, mc, pair_outer_obj.borrow()).unwrap();
                    assert!(eq(rt, live_first.borrow(), pair_outer_obj.borrow(), false).unwrap(),
                        "5a ({label}): first live call must keep unresolvable nested outer delayed applications");
                    assert_eq!(rt.elab().m.assignment(p_id), ref_p_after_first,
                        "5a ({label}): first live call must write back normalized pending assignment");
                    let live_followup = instantiate_live_mvars(rt, mc, outer_c_obj.borrow()).unwrap();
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
                    let live_res = instantiate_live_mvars(rt, mc, res_a_obj.borrow()).unwrap();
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
                    let live_5c = instantiate_live_mvars(rt, mc, m_dir_d_b_obj.borrow()).unwrap();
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
                    let live_5d = instantiate_live_mvars(rt, mc, outer_b_id_obj.borrow()).unwrap();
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
                    let _ = instantiate_live_mvars(rt, mc, p_e_obj.borrow()).unwrap();
                    let _ = instantiate_live_mvars(rt, mc, outer_e_b_obj.borrow()).unwrap();
                    assert_eq!(rt.elab().m.assignment(p_e_id), Some(id_lam_nat),
                        "5e ({label}): ?outer_e b must write back ?p_e := fun z => z");
                    assert!(rt.elab().m.is_delayed_written_back(p_e_id),
                        "5e ({label}): live write-back must mark ?p_e");
                    let live_5e = instantiate_live_mvars(rt, mc, m_dir_p_e_obj.borrow()).unwrap();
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
                let _ = instantiate_live_mvars(rt, mctx_5e.borrow(), outer_e_b_obj.borrow()).unwrap();
                assert!(rt.elab().m.is_delayed_written_back(p_e_id));
                let pt_after_wb = rt.elab().m.point();

                // Branch switch back to `pt_before`: marker cleared, Lean value retains exact pointer.
                rt.elab().m.goto_point(&pt_before);
                assert!(!rt.elab().m.is_delayed_written_back(p_e_id),
                    "5f: goto_point before write-back must clear marker");
                let r_before = instantiate_live_mvars(rt, mctx_5f_same.borrow(), p_e_obj.borrow()).unwrap();
                assert!(r_before.borrow().same(fresh_lean_same.borrow()),
                    "5f: restored state must retain exact Lean pointer");

                // Branch switch forward to `pt_after_wb`: marker replayed, `?m ?p` retains `(fun z => z) a`.
                rt.elab().m.goto_point(&pt_after_wb);
                assert!(rt.elab().m.is_delayed_written_back(p_e_id),
                    "5f: goto_point replay must restore write-back marker");
                let r_replayed = instantiate_live_mvars(rt, mctx_5e.borrow(), m_dir_p_e_obj.borrow()).unwrap();
                assert!(eq(rt, r_replayed.borrow(), exp_5e_obj.borrow(), false).unwrap(),
                    "5f: replayed write-back must still retain (fun z => z) a");

                // Reassignment with same native value clears marker and preserves exact Lean pointer;
                // rolling back restores the write-back marker.
                let snap_same = rt.elab().m.save();
                rt.elab().m.set_assignment(p_e_id, id_lam_nat);
                assert!(!rt.elab().m.is_delayed_written_back(p_e_id),
                    "5f: set_assignment(same) must clear write-back marker");
                let r_same = instantiate_live_mvars(rt, mctx_5f_same.borrow(), p_e_obj.borrow()).unwrap();
                assert!(r_same.borrow().same(fresh_lean_same.borrow()),
                    "5f: set_assignment(same) must preserve exact Lean pointer");
                rt.elab().m.restore(snap_same);
                assert!(rt.elab().m.is_delayed_written_back(p_e_id),
                    "5f: restoring set_assignment(same) must restore write-back marker");

                // Reassignment with distinct native value clears marker and preserves exact Lean pointer.
                rt.elab().m.set_assignment(p_e_id, b_fv);
                assert!(!rt.elab().m.is_delayed_written_back(p_e_id),
                    "5f: set_assignment(new) must clear write-back marker");
                let r_new = instantiate_live_mvars(rt, mctx_5f_new.borrow(), p_e_obj.borrow()).unwrap();
                assert!(r_new.borrow().same(fresh_lean_new.borrow()),
                    "5f: set_assignment(new) must preserve exact Lean pointer");
                rt.elab().m.restore(snap_5f);
                assert!(!rt.elab().m.is_delayed_written_back(p_e_id));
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
