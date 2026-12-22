//! Faster equivalents of the compiler's own (LCNF) helpers: each computes what its Lean code computes, by the same
//! algorithm, and runs the Lean code itself for the work it does not replace.
#![forbid(unsafe_code)]
use super::handles::tags::{FORALL, LAM};
use super::terms::{self, fvar_hash_index, fvar_hashmap_find, fvar_hashmap_find_hashed, has_fvar, name_set_insert_obj, name_tree_value};
use super::{MetaHost, Rt};
use crate::core::Core;
use hashbrown::HashTable;
use lean_rt::interp::R;
use lean_rt::obj::{Any, Obj, ObjId, ObjKind, Ref};
use lean_rt::view::{Array, List, Nat, Opt, Prod, StRef};
use lean_rt::views::{
    AssocList, AssocListMut, AssocListView, CompilerMState, CoreState, EstOut, Expr, ExprView, FVarId, HashMapRaw,
    IrAlt, IrAltView, IrArg, IrArgView, IrDecl, IrDeclView, IrExpr, IrExprView, IrFnBody, IrFnBodyView, IrLitValView,
    IrParam, IrType, IrTypeView, LcnfAlt, LcnfAltView, LcnfArg, LcnfArgView, LcnfCases, LcnfCode, LcnfCodeDecl,
    LcnfCodeDeclView, LcnfCodeView, LcnfDecl, LcnfDeclValue, LcnfDeclValueView, LcnfDiscrContext, LcnfFunDecl,
    LcnfCtorInfo, LcnfFunDeclInfoView, LcnfInlineAttributeKindView, LcnfInlineCandidateInfo, LcnfLCtx, LcnfLetDecl,
    LcnfLetValue, LcnfLetValueView, LcnfParam, LcnfSimpCtorInfo, LcnfToPull, Level, Name,
    NameView, PersistentHashMap, PhmNodeView, StateResult, StateResultView, TreeImpl, TreeImplView,
};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::cell::RefCell;

/// The positions of an array of declarations by their names' hashes. It holds a reference to the array, which is
/// therefore never updated in place nor freed while indexed: the same address is the same declarations.
struct Index {
    decls: Obj<Array<LcnfDecl>>,
    by_hash: FxHashMap<u64, SmallVec<[u32; 1]>>,
}

thread_local! {
    /// The declarations last indexed: one analysis reads the same array for every call it evaluates.
    static INDEX: RefCell<Option<Index>> = const { RefCell::new(None) };
}

/// The positions `k` in `start..size` of `decls` whose declaration is named `name`, in order, or `None` when a
/// declaration has a field the index cannot read.
fn matching(index: &mut Option<Index>, decls: Ref<'_, Array<LcnfDecl>>, name: Ref<'_, Name>, start: usize, size: usize) -> Option<SmallVec<[u32; 1]>> {
    if index.as_ref().is_none_or(|i| !i.decls.borrow().same(decls)) {
        let mut by_hash: FxHashMap<u64, SmallVec<[u32; 1]>> = FxHashMap::default();
        for (k, d) in decls.iter().enumerate() {
            by_hash.entry(lean_rt::name::hash(d.to_signature().name())).or_default().push(k as u32);
        }
        *index = Some(Index { decls: decls.to_owned(), by_hash });
    }
    let index = index.as_ref().unwrap();
    let candidates = index.by_hash.get(&lean_rt::name::hash(name)).map_or(&[][..], |c| &c[..]);
    Some(candidates.iter().copied().filter(|&k| {
        (start..size).contains(&(k as usize)) && decls.get(k as usize).is_some_and(|d| lean_rt::name::eq(name, d.to_signature().name()))
    }).collect())
}

lean_rt::prim! {
    /// `FixedParams.evalApp`'s loop over the analyzed declarations, `for decl in (← read).decls do if declName ==
    /// decl.name then …`, as the compiler specializes it, through the declarations named `declName` alone: each runs
    /// the loop's own body (its IR, from that position to the next), and the others leave the state as the body would.
    fn eval_app_loop[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfFixedParamsEvalAppLoop => (name, args, decls, size, start, b, ctx, state) -> Obj<StateResult<Any, Any, Any>> {
        // Without an index, each position runs the body, which compares the names itself.
        let found = INDEX.with(|i| matching(&mut i.borrow_mut(), decls, name.borrow(), start, size))
            .unwrap_or_else(|| (start as u32..size.max(start) as u32).collect());
        let mut state = state;
        for k in found {
            // The body at `k`, whose loop ends at `k + 1`.
            let k = k as usize;
            let r: Obj<StateResult<Any, Any, Any>> = rt.fallback_fn((name.clone(), args, decls, k + 1, k, Obj::scalar(0), ctx, state))?;
            // `EStateM.Result.ok a s` or `.error e s`.
            match r.borrow().view() {
                StateResultView::Ok(ok) => state = ok.field1().to_owned(),
                StateResultView::Error(_) => return Ok(r),
            }
        }
        // Each visited position yields `PUnit.unit`; none leaves `b`.
        let b = if start < size { Obj::scalar(0) } else { b };
        Ok(Obj::<StateResult<Any, Any, Any>>::ok(b, state))
    }
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.DependsOn
// ---------------------------------------------------------------------------

type FVarSet = TreeImpl<Name, Any>;

#[inline(always)]
fn fvar_in_set(fv: Ref<'_, FVarId>, s: Ref<'_, FVarSet>) -> bool {
    name_tree_value(s, fv).is_some()
}

fn expr_dep_on<C: Core>(rt: &mut Rt<MetaHost<C>>, root: Ref<'_, Expr>, s: Ref<'_, FVarSet>) -> R<bool> {
    if matches!(s.view(), TreeImplView::Leaf) || !has_fvar(rt, root)? {
        return Ok(false);
    }
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut todo: SmallVec<[Ref<'_, Expr>; 16]> = SmallVec::new();
    todo.push(root);
    while let Some(e) = todo.pop() {
        if !seen.insert(e.addr()) || !has_fvar(rt, e)? {
            continue;
        }
        match e.view(rt)? {
            ExprView::Fvar(x) => {
                if fvar_in_set(x.fvar_id(rt)?, s) {
                    return Ok(true);
                }
            }
            ExprView::App(a) => {
                todo.push(a.arg(rt)?);
                todo.push(a.fn_(rt)?);
            }
            ExprView::Lam(b) => {
                todo.push(b.body(rt)?);
                todo.push(b.binder_type(rt)?);
            }
            ExprView::ForallE(b) => {
                todo.push(b.body(rt)?);
                todo.push(b.binder_type(rt)?);
            }
            ExprView::LetE(l) => {
                todo.push(l.body(rt)?);
                todo.push(l.value(rt)?);
                todo.push(l.type_(rt)?);
            }
            ExprView::Mdata(m) => {
                todo.push(m.expr(rt)?);
            }
            ExprView::Proj(p) => {
                todo.push(p.struct_(rt)?);
            }
            _ => {}
        }
    }
    Ok(false)
}

#[inline]
fn arg_dep_on<C: Core>(rt: &mut Rt<MetaHost<C>>, a: Ref<'_, LcnfArg>, s: Ref<'_, FVarSet>) -> R<bool> {
    match a.view() {
        LcnfArgView::Erased => Ok(false),
        LcnfArgView::Fvar(v) => Ok(fvar_in_set(v.fvar_id(), s)),
        LcnfArgView::Type(v) => expr_dep_on(rt, v.expr(), s),
    }
}

#[inline]
fn args_dep_on<C: Core>(rt: &mut Rt<MetaHost<C>>, args: Ref<'_, Array<LcnfArg>>, s: Ref<'_, FVarSet>) -> R<bool> {
    if matches!(s.view(), TreeImplView::Leaf) {
        return Ok(false);
    }
    for a in args.iter() {
        if arg_dep_on(rt, a, s)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn let_value_dep_on<C: Core>(rt: &mut Rt<MetaHost<C>>, e: Ref<'_, LcnfLetValue>, s: Ref<'_, FVarSet>) -> R<bool> {
    if matches!(s.view(), TreeImplView::Leaf) {
        return Ok(false);
    }
    match e.view() {
        LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => Ok(false),
        LcnfLetValueView::Proj(x) => Ok(fvar_in_set(x.struct_(), s)),
        LcnfLetValueView::Oproj(x) => Ok(fvar_in_set(x.var(), s)),
        LcnfLetValueView::Uproj(x) => Ok(fvar_in_set(x.var(), s)),
        LcnfLetValueView::Sproj(x) => Ok(fvar_in_set(x.var(), s)),
        LcnfLetValueView::Reset(x) => Ok(fvar_in_set(x.var(), s)),
        LcnfLetValueView::Box(x) => Ok(fvar_in_set(x.fvar_id(), s)),
        LcnfLetValueView::Unbox(x) => Ok(fvar_in_set(x.fvar_id(), s)),
        LcnfLetValueView::IsShared(x) => Ok(fvar_in_set(x.fvar_id(), s)),
        LcnfLetValueView::Fvar(x) => Ok(fvar_in_set(x.fvar_id(), s) || args_dep_on(rt, x.args(), s)?),
        LcnfLetValueView::Reuse(x) => Ok(fvar_in_set(x.var(), s) || args_dep_on(rt, x.args(), s)?),
        LcnfLetValueView::Const(x) => args_dep_on(rt, x.args(), s),
        LcnfLetValueView::Ctor(x) => args_dep_on(rt, x.args(), s),
        LcnfLetValueView::Fap(x) => args_dep_on(rt, x.args(), s),
        LcnfLetValueView::Pap(x) => args_dep_on(rt, x.args(), s),
    }
}

fn code_dep_on<C: Core>(rt: &mut Rt<MetaHost<C>>, root: Ref<'_, LcnfCode>, s: Ref<'_, FVarSet>) -> R<bool> {
    if matches!(s.view(), TreeImplView::Leaf) {
        return Ok(false);
    }
    let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
    let mut cur = root;
    loop {
        match cur.view() {
            LcnfCodeView::Let(x) => {
                let d = x.decl();
                if expr_dep_on(rt, d.type_(), s)? || let_value_dep_on(rt, d.value(), s)? {
                    return Ok(true);
                }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Jp(x) => {
                let d = x.decl();
                if expr_dep_on(rt, d.type_(), s)? {
                    return Ok(true);
                }
                stack.push(x.k());
                cur = d.value();
                continue;
            }
            LcnfCodeView::Fun(x) => {
                let d = x.decl();
                if expr_dep_on(rt, d.type_(), s)? {
                    return Ok(true);
                }
                stack.push(x.k());
                cur = d.value();
                continue;
            }
            LcnfCodeView::Cases(x) => {
                let c = x.cases();
                if expr_dep_on(rt, c.result_type(), s)? || fvar_in_set(c.discr(), s) {
                    return Ok(true);
                }
                for alt in c.alts().iter().rev() {
                    let k = match alt.view() {
                        LcnfAltView::Alt(a) => a.code(),
                        LcnfAltView::CtorAlt(a) => a.code(),
                        LcnfAltView::Default(a) => a.code(),
                    };
                    stack.push(k);
                }
            }
            LcnfCodeView::Jmp(x) => {
                if fvar_in_set(x.fvar_id(), s) || args_dep_on(rt, x.args(), s)? {
                    return Ok(true);
                }
            }
            LcnfCodeView::Return(x) => {
                if fvar_in_set(x.fvar_id(), s) {
                    return Ok(true);
                }
            }
            LcnfCodeView::Unreach(_) => {}
            LcnfCodeView::Oset(x) => {
                if fvar_in_set(x.fvar_id(), s) || arg_dep_on(rt, x.y(), s)? {
                    return Ok(true);
                }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Uset(x) => {
                if fvar_in_set(x.fvar_id(), s) || fvar_in_set(x.y(), s) {
                    return Ok(true);
                }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Sset(x) => {
                if fvar_in_set(x.fvar_id(), s) || fvar_in_set(x.y(), s) {
                    return Ok(true);
                }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Inc(x) => {
                if fvar_in_set(x.fvar_id(), s) { return Ok(true); }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Dec(x) => {
                if fvar_in_set(x.fvar_id(), s) { return Ok(true); }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Del(x) => {
                if fvar_in_set(x.fvar_id(), s) { return Ok(true); }
                cur = x.k();
                continue;
            }
            LcnfCodeView::SetTag(x) => {
                if fvar_in_set(x.fvar_id(), s) { return Ok(true); }
                cur = x.k();
                continue;
            }
        }
        let Some(next) = stack.pop() else {
            return Ok(false);
        };
        cur = next;
    }
}

fn code_decl_dep_on<C: Core>(rt: &mut Rt<MetaHost<C>>, decl: Ref<'_, LcnfCodeDecl>, s: Ref<'_, FVarSet>) -> R<bool> {
    if matches!(s.view(), TreeImplView::Leaf) {
        return Ok(false);
    }
    match decl.view() {
        LcnfCodeDeclView::Let(x) => {
            let d = x.decl();
            Ok(expr_dep_on(rt, d.type_(), s)? || let_value_dep_on(rt, d.value(), s)?)
        }
        LcnfCodeDeclView::Jp(x) => {
            let d = x.decl();
            Ok(expr_dep_on(rt, d.type_(), s)? || code_dep_on(rt, d.value(), s)?)
        }
        LcnfCodeDeclView::Fun(x) => {
            let d = x.decl();
            Ok(expr_dep_on(rt, d.type_(), s)? || code_dep_on(rt, d.value(), s)?)
        }
        LcnfCodeDeclView::Oset(x) => Ok(fvar_in_set(x.fvar_id(), s) || arg_dep_on(rt, x.y(), s)?),
        LcnfCodeDeclView::Uset(x) => Ok(fvar_in_set(x.fvar_id(), s) || fvar_in_set(x.y(), s)),
        LcnfCodeDeclView::Sset(x) => Ok(fvar_in_set(x.fvar_id(), s) || fvar_in_set(x.y(), s)),
        LcnfCodeDeclView::Inc(x) => Ok(fvar_in_set(x.fvar_id(), s)),
        LcnfCodeDeclView::Dec(x) => Ok(fvar_in_set(x.fvar_id(), s)),
        LcnfCodeDeclView::Del(x) => Ok(fvar_in_set(x.fvar_id(), s)),
        LcnfCodeDeclView::SetTag(x) => Ok(fvar_in_set(x.fvar_id(), s)),
    }
}

lean_rt::prim! {
    fn lcnf_code_depends_on[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCodeDependsOn => (_pu, c, s) -> bool {
        code_dep_on(rt, c, s)
    }
}
lean_rt::prim! {
    fn lcnf_code_decl_depends_on[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCodeDeclDependsOn => (_pu, d, s) -> bool {
        code_decl_dep_on(rt, d, s)
    }
}
lean_rt::prim! {
    fn lcnf_dep_on[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfDepOn => (_pu, c, s) -> bool {
        code_dep_on(rt, c, s)
    }
}
lean_rt::prim! {
    fn lcnf_let_value_dep_on[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfLetValueDepOn => (_pu, e, s) -> bool {
        let_value_dep_on(rt, e, s)
    }
}
lean_rt::prim! {
    fn lcnf_arg_dep_on[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfArgDepOn => (_pu, a, s) -> bool {
        arg_dep_on(rt, a, s)
    }
}
lean_rt::prim! {
    fn lcnf_arg_dep_on_red_arg[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfArgDepOnRedArg => (a, s) -> bool {
        arg_dep_on(rt, a, s)
    }
}
lean_rt::prim! {
    fn lcnf_type_dep_on[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfTypeDepOn => (e, s) -> bool {
        expr_dep_on(rt, e, s)
    }
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.Code.isFVarLiveIn (LiveVars.lean)
// ---------------------------------------------------------------------------

#[inline(always)]
fn fvar_eq(fv: Ref<'_, FVarId>, target: Ref<'_, FVarId>, target_hash: u64) -> bool {
    fv.same(target) || (lean_rt::name::hash(fv) == target_hash && lean_rt::name::eq(fv, target))
}

fn expr_has_target<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    root: Ref<'_, Expr>,
    target: Ref<'_, FVarId>,
    target_hash: u64,
) -> R<bool> {
    if !has_fvar(rt, root)? {
        return Ok(false);
    }
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut todo: SmallVec<[Ref<'_, Expr>; 16]> = SmallVec::new();
    todo.push(root);
    while let Some(e) = todo.pop() {
        if !seen.insert(e.addr()) || !has_fvar(rt, e)? {
            continue;
        }
        match e.view(rt)? {
            ExprView::Fvar(x) => {
                if fvar_eq(x.fvar_id(rt)?, target, target_hash) {
                    return Ok(true);
                }
            }
            ExprView::App(a) => {
                todo.push(a.arg(rt)?);
                todo.push(a.fn_(rt)?);
            }
            ExprView::Lam(b) => {
                todo.push(b.body(rt)?);
                todo.push(b.binder_type(rt)?);
            }
            ExprView::ForallE(b) => {
                todo.push(b.body(rt)?);
                todo.push(b.binder_type(rt)?);
            }
            ExprView::LetE(l) => {
                todo.push(l.body(rt)?);
                todo.push(l.value(rt)?);
                todo.push(l.type_(rt)?);
            }
            ExprView::Mdata(m) => {
                todo.push(m.expr(rt)?);
            }
            ExprView::Proj(p) => {
                todo.push(p.struct_(rt)?);
            }
            _ => {}
        }
    }
    Ok(false)
}

#[inline(always)]
fn arg_has_target<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    a: Ref<'_, LcnfArg>,
    target: Ref<'_, FVarId>,
    target_hash: u64,
) -> R<bool> {
    match a.view() {
        LcnfArgView::Erased => Ok(false),
        LcnfArgView::Fvar(v) => Ok(fvar_eq(v.fvar_id(), target, target_hash)),
        LcnfArgView::Type(v) => expr_has_target(rt, v.expr(), target, target_hash),
    }
}

#[inline(always)]
fn args_has_target<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    args: Ref<'_, Array<LcnfArg>>,
    target: Ref<'_, FVarId>,
    target_hash: u64,
) -> R<bool> {
    for a in args.iter() {
        match a.view() {
            LcnfArgView::Erased => {}
            LcnfArgView::Fvar(v) => {
                if fvar_eq(v.fvar_id(), target, target_hash) {
                    return Ok(true);
                }
            }
            LcnfArgView::Type(v) => {
                if expr_has_target(rt, v.expr(), target, target_hash)? {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

#[inline(always)]
fn let_value_has_target<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    e: Ref<'_, LcnfLetValue>,
    target: Ref<'_, FVarId>,
    target_hash: u64,
) -> R<bool> {
    match e.view() {
        LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => Ok(false),
        LcnfLetValueView::Proj(x) => Ok(fvar_eq(x.struct_(), target, target_hash)),
        LcnfLetValueView::Oproj(x) => Ok(fvar_eq(x.var(), target, target_hash)),
        LcnfLetValueView::Uproj(x) => Ok(fvar_eq(x.var(), target, target_hash)),
        LcnfLetValueView::Sproj(x) => Ok(fvar_eq(x.var(), target, target_hash)),
        LcnfLetValueView::Reset(x) => Ok(fvar_eq(x.var(), target, target_hash)),
        LcnfLetValueView::Box(x) => Ok(fvar_eq(x.fvar_id(), target, target_hash)),
        LcnfLetValueView::Unbox(x) => Ok(fvar_eq(x.fvar_id(), target, target_hash)),
        LcnfLetValueView::IsShared(x) => Ok(fvar_eq(x.fvar_id(), target, target_hash)),
        LcnfLetValueView::Fvar(x) => Ok(fvar_eq(x.fvar_id(), target, target_hash) || args_has_target(rt, x.args(), target, target_hash)?),
        LcnfLetValueView::Reuse(x) => Ok(fvar_eq(x.var(), target, target_hash) || args_has_target(rt, x.args(), target, target_hash)?),
        LcnfLetValueView::Const(x) => args_has_target(rt, x.args(), target, target_hash),
        LcnfLetValueView::Ctor(x) => args_has_target(rt, x.args(), target, target_hash),
        LcnfLetValueView::Fap(x) => args_has_target(rt, x.args(), target, target_hash),
        LcnfLetValueView::Pap(x) => args_has_target(rt, x.args(), target, target_hash),
    }
}

enum LiveWork<'a> {
    Code(Ref<'a, LcnfCode>),
    MarkJp(Ref<'a, FVarId>),
}

/// Returns `Ok(Some(live))`, or `Ok(None)` if a missing join point or pure `.fun` requires falling back to Lean.
fn is_fvar_live_in_impl<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    root: Ref<'_, LcnfCode>,
    target: Ref<'_, FVarId>,
    fun_decls: Ref<'_, HashMapRaw<FVarId, LcnfFunDecl>>,
) -> R<Option<bool>> {
    let target_hash = lean_rt::name::hash(target);
    let mut visited_jps: HashTable<Ref<'_, FVarId>> = HashTable::new();
    let mut stack: SmallVec<[LiveWork<'_>; 16]> = SmallVec::new();
    let mut cur = root;
    loop {
        match cur.view() {
            LcnfCodeView::Let(x) => {
                let d = x.decl();
                if let_value_has_target(rt, d.value(), target, target_hash)?
                    || expr_has_target(rt, d.type_(), target, target_hash)?
                {
                    return Ok(Some(true));
                }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Jp(x) => {
                let d = x.decl();
                stack.push(LiveWork::Code(x.k()));
                stack.push(LiveWork::MarkJp(d.fvar_id()));
                cur = d.value();
                continue;
            }
            LcnfCodeView::Fun(_) => return Ok(None),
            LcnfCodeView::Uset(x) => {
                if fvar_eq(x.fvar_id(), target, target_hash) || fvar_eq(x.y(), target, target_hash) {
                    return Ok(Some(true));
                }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Sset(x) => {
                if fvar_eq(x.fvar_id(), target, target_hash) || fvar_eq(x.y(), target, target_hash) {
                    return Ok(Some(true));
                }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Oset(x) => {
                if fvar_eq(x.fvar_id(), target, target_hash) || arg_has_target(rt, x.y(), target, target_hash)? {
                    return Ok(Some(true));
                }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Cases(x) => {
                let c = x.cases();
                if fvar_eq(c.discr(), target, target_hash) {
                    return Ok(Some(true));
                }
                for alt in c.alts().iter().rev() {
                    let k = match alt.view() {
                        LcnfAltView::Alt(a) => a.code(),
                        LcnfAltView::CtorAlt(a) => a.code(),
                        LcnfAltView::Default(a) => a.code(),
                    };
                    stack.push(LiveWork::Code(k));
                }
            }
            LcnfCodeView::Jmp(x) => {
                if args_has_target(rt, x.args(), target, target_hash)? {
                    return Ok(Some(true));
                }
                let jp = x.fvar_id();
                let h = lean_rt::name::hash(jp);
                if visited_jps.find(h, |&seen| seen.same(jp) || lean_rt::name::eq(seen, jp)).is_none() {
                    let Some(decl) = fvar_hashmap_find(fun_decls, jp) else {
                        return Ok(None);
                    };
                    visited_jps.insert_unique(h, jp, |&n| lean_rt::name::hash(n));
                    cur = decl.value();
                    continue;
                }
            }
            LcnfCodeView::Return(x) => {
                if fvar_eq(x.fvar_id(), target, target_hash) {
                    return Ok(Some(true));
                }
            }
            LcnfCodeView::Unreach(_) => {}
            LcnfCodeView::Inc(x) => {
                if fvar_eq(x.fvar_id(), target, target_hash) { return Ok(Some(true)); }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Dec(x) => {
                if fvar_eq(x.fvar_id(), target, target_hash) { return Ok(Some(true)); }
                cur = x.k();
                continue;
            }
            LcnfCodeView::SetTag(x) => {
                if fvar_eq(x.fvar_id(), target, target_hash) { return Ok(Some(true)); }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Del(x) => {
                if fvar_eq(x.fvar_id(), target, target_hash) { return Ok(Some(true)); }
                cur = x.k();
                continue;
            }
        }
        loop {
            match stack.pop() {
                None => return Ok(Some(false)),
                Some(LiveWork::MarkJp(jp)) => {
                    let h = lean_rt::name::hash(jp);
                    if visited_jps.find(h, |&seen| seen.same(jp) || lean_rt::name::eq(seen, jp)).is_none() {
                        visited_jps.insert_unique(h, jp, |&n| lean_rt::name::hash(n));
                    }
                }
                Some(LiveWork::Code(next)) => {
                    cur = next;
                    break;
                }
            }
        }
    }
}

lean_rt::prim! {
    /// `Lean.Compiler.LCNF.Code.isFVarLiveIn` without singleton `FVarIdSet` or `FVarIdHashSet` allocations.
    fn lcnf_code_is_fvar_live_in[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCodeIsFVarLiveIn => (code, target, ctx, state_ref, core_ctx, core_state_ref, world) -> Obj<EstOut<Any, Any, Any>> {
        let fun_decls = state_ref.with_value(rt, |st| st.lctx().fun_decls_impure().to_owned());
        match is_fvar_live_in_impl(rt, code.borrow(), target.borrow(), fun_decls.borrow())? {
            Some(live) => Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(usize::from(live)))),
            None => rt.fallback_fn((code, target, ctx, state_ref, core_ctx, core_state_ref, world)),
        }
    }
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.collectUsed (Basic.lean)
// ---------------------------------------------------------------------------

struct CollectorScratch {
    seen_exprs: FxHashSet<usize>,
    seen_new: HashTable<usize>,
}

thread_local! {
    static COLLECTOR_SCRATCH: RefCell<CollectorScratch> = RefCell::new(CollectorScratch {
        seen_exprs: FxHashSet::default(),
        seen_new: HashTable::new(),
    });
}

struct FVarCollector<'a> {
    old_map: Ref<'a, HashMapRaw<FVarId, Any>>,
    old_size: usize,
    seen_exprs: FxHashSet<usize>,
    /// Deduplicated newly discovered `FVarId`s as `(name_hash, bucket_idx_hash, fvar)`.
    new_keys: Vec<(u64, usize, Obj<FVarId>)>,
    /// Indices into `new_keys` keyed by `name_hash`.
    seen_new: HashTable<usize>,
}

impl<'a> FVarCollector<'a> {
    fn new(old_map: Ref<'a, HashMapRaw<FVarId, Any>>, old_size: usize) -> Self {
        let (seen_exprs, seen_new) = COLLECTOR_SCRATCH.with(|cell| {
            let mut sc = cell.borrow_mut();
            sc.seen_exprs.clear();
            sc.seen_new.clear();
            (std::mem::take(&mut sc.seen_exprs), std::mem::take(&mut sc.seen_new))
        });
        Self {
            old_map,
            old_size,
            seen_exprs,
            new_keys: Vec::new(),
            seen_new,
        }
    }

    fn recycle(mut self) -> Vec<(u64, usize, Obj<FVarId>)> {
        self.seen_exprs.clear();
        self.seen_new.clear();
        if self.seen_exprs.capacity() <= 4096 && self.seen_new.capacity() <= 4096 {
            COLLECTOR_SCRATCH.with(|cell| {
                let mut sc = cell.borrow_mut();
                sc.seen_exprs = self.seen_exprs;
                sc.seen_new = self.seen_new;
            });
        }
        self.new_keys
    }

    #[inline]
    fn insert(&mut self, fv: Ref<'_, FVarId>) {
        let name_h = lean_rt::name::hash(fv);
        if self.seen_new.find(name_h, |&i| {
            let k = self.new_keys[i].2.borrow();
            k.same(fv) || lean_rt::name::eq(k, fv)
        }).is_some() {
            return;
        }
        let mixed = lean_rt::name::mix_hash(0, name_h);
        let fold = mixed ^ (mixed >> 32);
        let idx_h = (fold ^ (fold >> 16)) as usize;
        if self.old_size > 0 && fvar_hashmap_find_hashed(self.old_map, fv, idx_h).is_some() {
            return;
        }
        let idx = self.new_keys.len();
        self.new_keys.push((name_h, idx_h, fv.to_owned()));
        let keys = &self.new_keys;
        self.seen_new.insert_unique(name_h, idx, |&i| keys[i].0);
    }

    /// Returns `Ok(false)` if `.proj`/`.letE` with `hasFVar` requires falling back to Lean's `unreachable!`.
    fn collect_type<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref<'_, Expr>) -> R<bool> {
        if !has_fvar(rt, root)? {
            return Ok(true);
        }
        let mut todo: SmallVec<[Ref<'_, Expr>; 16]> = SmallVec::new();
        todo.push(root);
        while let Some(e) = todo.pop() {
            if !self.seen_exprs.insert(e.addr()) || !has_fvar(rt, e)? {
                continue;
            }
            match e.view(rt)? {
                ExprView::ForallE(b) => {
                    todo.push(b.body(rt)?);
                    todo.push(b.binder_type(rt)?);
                }
                ExprView::Lam(b) => {
                    todo.push(b.body(rt)?);
                    todo.push(b.binder_type(rt)?);
                }
                ExprView::App(a) => {
                    todo.push(a.fn_(rt)?);
                    todo.push(a.arg(rt)?);
                }
                ExprView::Fvar(f) => {
                    self.insert(f.fvar_id(rt)?);
                }
                ExprView::Mdata(m) => {
                    todo.push(m.expr(rt)?);
                }
                ExprView::Proj(_) | ExprView::LetE(_) => return Ok(false),
                _ => {}
            }
        }
        Ok(true)
    }

    #[inline]
    fn collect_arg<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, arg: Ref<'_, LcnfArg>) -> R<bool> {
        match arg.view() {
            LcnfArgView::Erased => Ok(true),
            LcnfArgView::Fvar(v) => {
                self.insert(v.fvar_id());
                Ok(true)
            }
            LcnfArgView::Type(v) => self.collect_type(rt, v.expr()),
        }
    }

    #[inline]
    fn collect_args<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, args: Ref<'_, Array<LcnfArg>>) -> R<bool> {
        for arg in args.iter() {
            if !self.collect_arg(rt, arg)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn collect_let_value<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, LcnfLetValue>) -> R<bool> {
        match e.view() {
            LcnfLetValueView::Fvar(x) => {
                self.insert(x.fvar_id());
                self.collect_args(rt, x.args())
            }
            LcnfLetValueView::Const(x) => self.collect_args(rt, x.args()),
            LcnfLetValueView::Pap(x) => self.collect_args(rt, x.args()),
            LcnfLetValueView::Fap(x) => self.collect_args(rt, x.args()),
            LcnfLetValueView::Ctor(x) => self.collect_args(rt, x.args()),
            LcnfLetValueView::Proj(x) => { self.insert(x.struct_()); Ok(true) }
            LcnfLetValueView::Sproj(x) => { self.insert(x.var()); Ok(true) }
            LcnfLetValueView::Uproj(x) => { self.insert(x.var()); Ok(true) }
            LcnfLetValueView::Oproj(x) => { self.insert(x.var()); Ok(true) }
            LcnfLetValueView::Reset(x) => { self.insert(x.var()); Ok(true) }
            LcnfLetValueView::Box(x) => { self.insert(x.fvar_id()); Ok(true) }
            LcnfLetValueView::Unbox(x) => { self.insert(x.fvar_id()); Ok(true) }
            LcnfLetValueView::IsShared(x) => { self.insert(x.fvar_id()); Ok(true) }
            LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => Ok(true),
            LcnfLetValueView::Reuse(x) => {
                self.insert(x.var());
                self.collect_args(rt, x.args())
            }
        }
    }

    #[inline]
    fn collect_params<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, ps: Ref<'_, Array<LcnfParam>>) -> R<bool> {
        for p in ps.iter() {
            if !self.collect_type(rt, p.type_())? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn collect_code<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref<'_, LcnfCode>) -> R<bool> {
        let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
        let mut cur = root;
        loop {
            match cur.view() {
                LcnfCodeView::Let(x) => {
                    let d = x.decl();
                    if !self.collect_type(rt, d.type_())? || !self.collect_let_value(rt, d.value())? {
                        return Ok(false);
                    }
                    cur = x.k();
                    continue;
                }
                LcnfCodeView::Jp(x) => {
                    let d = x.decl();
                    if !self.collect_type(rt, d.type_())? || !self.collect_params(rt, d.params())? {
                        return Ok(false);
                    }
                    stack.push(x.k());
                    cur = d.value();
                    continue;
                }
                LcnfCodeView::Fun(x) => {
                    let d = x.decl();
                    if !self.collect_type(rt, d.type_())? || !self.collect_params(rt, d.params())? {
                        return Ok(false);
                    }
                    stack.push(x.k());
                    cur = d.value();
                    continue;
                }
                LcnfCodeView::Cases(x) => {
                    let c = x.cases();
                    self.insert(c.discr());
                    if !self.collect_type(rt, c.result_type())? {
                        return Ok(false);
                    }
                    for alt in c.alts().iter().rev() {
                        match alt.view() {
                            LcnfAltView::Alt(a) => {
                                if !self.collect_params(rt, a.params())? {
                                    return Ok(false);
                                }
                                stack.push(a.code());
                            }
                            LcnfAltView::CtorAlt(a) => stack.push(a.code()),
                            LcnfAltView::Default(a) => stack.push(a.code()),
                        }
                    }
                }
                LcnfCodeView::Return(x) => self.insert(x.fvar_id()),
                LcnfCodeView::Unreach(x) => {
                    if !self.collect_type(rt, x.type_())? {
                        return Ok(false);
                    }
                }
                LcnfCodeView::Jmp(x) => {
                    self.insert(x.fvar_id());
                    if !self.collect_args(rt, x.args())? {
                        return Ok(false);
                    }
                }
                LcnfCodeView::Sset(x) => {
                    self.insert(x.fvar_id());
                    self.insert(x.y());
                    cur = x.k();
                    continue;
                }
                LcnfCodeView::Uset(x) => {
                    self.insert(x.fvar_id());
                    self.insert(x.y());
                    cur = x.k();
                    continue;
                }
                LcnfCodeView::Oset(x) => {
                    self.insert(x.fvar_id());
                    if let LcnfArgView::Fvar(y) = x.y().view() {
                        self.insert(y.fvar_id());
                    }
                    cur = x.k();
                    continue;
                }
                LcnfCodeView::Inc(x) => { self.insert(x.fvar_id()); cur = x.k(); continue; }
                LcnfCodeView::Dec(x) => { self.insert(x.fvar_id()); cur = x.k(); continue; }
                LcnfCodeView::Del(x) => { self.insert(x.fvar_id()); cur = x.k(); continue; }
                LcnfCodeView::SetTag(x) => { self.insert(x.fvar_id()); cur = x.k(); continue; }
            }
            let Some(next) = stack.pop() else {
                return Ok(true);
            };
            cur = next;
        }
    }

    fn collect_fun_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, decl: Ref<'_, LcnfFunDecl>) -> R<bool> {
        if !self.collect_type(rt, decl.type_())? || !self.collect_params(rt, decl.params())? {
            return Ok(false);
        }
        self.collect_code(rt, decl.value())
    }

    fn collect_code_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, decl: Ref<'_, LcnfCodeDecl>) -> R<bool> {
        match decl.view() {
            LcnfCodeDeclView::Let(x) => {
                let d = x.decl();
                if !self.collect_type(rt, d.type_())? {
                    return Ok(false);
                }
                self.collect_let_value(rt, d.value())
            }
            LcnfCodeDeclView::Jp(x) => self.collect_fun_decl(rt, x.decl()),
            LcnfCodeDeclView::Fun(x) => self.collect_fun_decl(rt, x.decl()),
            LcnfCodeDeclView::Sset(x) => { self.insert(x.fvar_id()); self.insert(x.y()); Ok(true) }
            LcnfCodeDeclView::Uset(x) => { self.insert(x.fvar_id()); self.insert(x.y()); Ok(true) }
            LcnfCodeDeclView::Oset(x) => {
                self.insert(x.fvar_id());
                if let LcnfArgView::Fvar(y) = x.y().view() {
                    self.insert(y.fvar_id());
                }
                Ok(true)
            }
            LcnfCodeDeclView::Inc(x) => { self.insert(x.fvar_id()); Ok(true) }
            LcnfCodeDeclView::Dec(x) => { self.insert(x.fvar_id()); Ok(true) }
            LcnfCodeDeclView::SetTag(x) => { self.insert(x.fvar_id()); Ok(true) }
            LcnfCodeDeclView::Del(x) => { self.insert(x.fvar_id()); Ok(true) }
        }
    }
}

/// Apply collected unique new keys to `set` in one pre-sized pass (or in place when capacity suffices).
fn finish_fvar_set(
    set: Obj<HashMapRaw<FVarId, Any>>,
    old_size: usize,
    old_cap: usize,
    new_keys: Vec<(u64, usize, Obj<FVarId>)>,
) -> Obj<HashMapRaw<FVarId, Any>> {
    if new_keys.is_empty() {
        return set;
    }
    let new_size = old_size + new_keys.len();
    let needed = new_size * 4 / 3;
    let mut cap = old_cap.max(8);
    while needed > cap {
        cap *= 2;
    }
    if cap == old_cap {
        let mask = old_cap - 1;
        let mut m = set.into_mut();
        m.set_size(Obj::small(new_size));
        m.update_buckets(|mut buckets| {
            for (_, idx_h, key) in new_keys {
                buckets.update(idx_h & mask, |tail| Obj::<AssocList<FVarId, Any>>::cons(key, Obj::scalar(0), tail));
            }
            buckets
        });
        return m.into_obj();
    }
    let mask = cap - 1;
    let mut buckets: Vec<Obj<AssocList<FVarId, Any>>> = (0..cap).map(|_| Obj::<AssocList<FVarId, Any>>::nil()).collect();
    if old_size > 0 {
        for bkt in set.borrow().buckets().iter() {
            let mut list = bkt;
            while let AssocListView::Cons(c) = list.view() {
                let k = c.key();
                let idx = fvar_hash_index(k) & mask;
                let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, Any>>::nil());
                buckets[idx] = Obj::<AssocList<FVarId, Any>>::cons(k.to_owned(), c.value().to_owned(), tail);
                list = c.tail();
            }
        }
    }
    drop(set);
    for (_, idx_h, key) in new_keys {
        let idx = idx_h & mask;
        let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, Any>>::nil());
        buckets[idx] = Obj::<AssocList<FVarId, Any>>::cons(key, Obj::scalar(0), tail);
    }
    Obj::<HashMapRaw<FVarId, Any>>::new(Obj::small(new_size), Obj::array_of(buckets.into_iter()))
}

fn run_collect<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    set: Obj<HashMapRaw<FVarId, Any>>,
    walk: impl FnOnce(&mut FVarCollector<'_>, &mut Rt<MetaHost<C>>) -> R<bool>,
) -> R<Result<Obj<HashMapRaw<FVarId, Any>>, Obj<HashMapRaw<FVarId, Any>>>> {
    let Some(old_size) = set.borrow().size().to_machine::<usize>() else {
        return Ok(Err(set));
    };
    let old_cap = set.borrow().buckets().len();
    if old_cap == 0 || !old_cap.is_power_of_two() {
        return Ok(Err(set));
    }
    let (ok, new_keys) = {
        let mut c = FVarCollector::new(set.borrow(), old_size);
        let ok = walk(&mut c, rt)?;
        (ok, c.recycle())
    };
    if !ok {
        return Ok(Err(set));
    }
    Ok(Ok(finish_fvar_set(set, old_size, old_cap, new_keys)))
}

lean_rt::prim! {
    fn lcnf_code_collect_used[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCodeCollectUsed => (pu, code, set) -> Obj<HashMapRaw<FVarId, Any>> {
        match run_collect(rt, set, |c, rt| c.collect_code(rt, code.borrow()))? {
            Ok(out) => Ok(out),
            Err(set) => rt.fallback_fn((pu, code, set)),
        }
    }
}
lean_rt::prim! {
    fn lcnf_fun_decl_collect_used[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfFunDeclCollectUsed => (pu, decl, set) -> Obj<HashMapRaw<FVarId, Any>> {
        match run_collect(rt, set, |c, rt| c.collect_fun_decl(rt, decl.borrow()))? {
            Ok(out) => Ok(out),
            Err(set) => rt.fallback_fn((pu, decl, set)),
        }
    }
}
lean_rt::prim! {
    fn lcnf_code_decl_collect_used[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCodeDeclCollectUsed => (pu, decl, set) -> Obj<HashMapRaw<FVarId, Any>> {
        match run_collect(rt, set, |c, rt| c.collect_code_decl(rt, decl.borrow()))? {
            Ok(out) => Ok(out),
            Err(set) => rt.fallback_fn((pu, decl, set)),
        }
    }
}
lean_rt::prim! {
    fn lcnf_collect_type[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCollectType => (e, set) -> Obj<HashMapRaw<FVarId, Any>> {
        match run_collect(rt, set, |c, rt| c.collect_type(rt, e.borrow()))? {
            Ok(out) => Ok(out),
            Err(set) => rt.fallback_fn((e, set)),
        }
    }
}
lean_rt::prim! {
    fn lcnf_collect_let_value[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCollectLetValue => (pu, e, set) -> Obj<HashMapRaw<FVarId, Any>> {
        match run_collect(rt, set, |c, rt| c.collect_let_value(rt, e.borrow()))? {
            Ok(out) => Ok(out),
            Err(set) => rt.fallback_fn((pu, e, set)),
        }
    }
}
lean_rt::prim! {
    fn lcnf_collect_args[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCollectArgs => (pu, args, set) -> Obj<HashMapRaw<FVarId, Any>> {
        match run_collect(rt, set, |c, rt| c.collect_args(rt, args))? {
            Ok(out) => Ok(out),
            Err(set) => rt.fallback_fn((pu, args, set)),
        }
    }
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.PullFunDecls.findFVarDirectDeps
// ---------------------------------------------------------------------------

#[inline]
fn to_pull_any(fvar_id: Ref<'_, FVarId>, list: Ref<'_, List<LcnfToPull>>) -> bool {
    let idx_h = fvar_hash_index(fvar_id);
    for info in list.iter() {
        if fvar_hashmap_find_hashed(info.used(), fvar_id, idx_h).is_some() {
            return true;
        }
    }
    false
}

fn pull_find_fvar_direct_deps_impl<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    fvar_id: Ref<'_, FVarId>,
    state_ref: Ref<'_, lean_rt::view::StRef<List<LcnfToPull>>>,
) -> R<Obj<EstOut<Any, Any, List<LcnfToPull>>>> {
    let idx_h = fvar_hash_index(fvar_id);
    let has_any = state_ref.with_value(rt, |list| {
        for info in list.iter() {
            if fvar_hashmap_find_hashed(info.used(), fvar_id, idx_h).is_some() {
                return true;
            }
        }
        false
    });
    if !has_any {
        return Ok(Obj::<EstOut<Any, Any, List<LcnfToPull>>>::ok(Obj::list_of(std::iter::empty())));
    }
    // Match `PullFunDecls.findFVarDirectDeps.go`: single pass accumulating `keep` and `dep` in reverse order.
    let dep = state_ref.modify(rt, |list| {
        let mut keep: Obj<List<LcnfToPull>> = Obj::list_of(std::iter::empty());
        let mut dep: Obj<List<LcnfToPull>> = Obj::list_of(std::iter::empty());
        for info in list.borrow().iter() {
            if fvar_hashmap_find_hashed(info.used(), fvar_id, idx_h).is_some() {
                dep = Obj::<List<LcnfToPull>>::cons(info.to_owned(), dep);
            } else {
                keep = Obj::<List<LcnfToPull>>::cons(info.to_owned(), keep);
            }
        }
        (keep, dep)
    })?;
    Ok(Obj::<EstOut<Any, Any, List<LcnfToPull>>>::ok(dep))
}

lean_rt::prim! {
    fn lcnf_pull_find_fvar_direct_deps[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfPullFindFVarDirectDeps => (fvar_id, state_ref, _ctx, _st, _core_ctx, _core_st, _w) -> Obj<EstOut<Any, Any, List<LcnfToPull>>> {
        pull_find_fvar_direct_deps_impl(rt, fvar_id, state_ref)
    }
}
lean_rt::prim! {
    fn lcnf_pull_find_fvar_direct_deps_red_arg[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfPullFindFVarDirectDepsRedArg => (fvar_id, state_ref, _w) -> Obj<EstOut<Any, Any, List<LcnfToPull>>> {
        pull_find_fvar_direct_deps_impl(rt, fvar_id, state_ref)
    }
}
lean_rt::prim! {
    fn lcnf_pull_find_fvar_direct_deps_any[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::LcnfPullFindFVarDirectDepsAny => (fvar_id, list) -> bool {
        Ok(to_pull_any(fvar_id, list))
    }
}


// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.FloatLetIn (FVarUtil.forFVarM + in-place FloatState updates)
// ---------------------------------------------------------------------------

fn for_fvar_expr<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    root: Ref<'_, Expr>,
    f: &mut impl FnMut(Ref<'_, FVarId>),
) -> R<bool> {
    if !has_fvar(rt, root)? {
        return Ok(true);
    }
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut todo: SmallVec<[Ref<'_, Expr>; 16]> = SmallVec::new();
    todo.push(root);
    while let Some(e) = todo.pop() {
        if !seen.insert(e.addr()) || !has_fvar(rt, e)? {
            continue;
        }
        match e.view(rt)? {
            ExprView::App(a) => {
                todo.push(a.arg(rt)?);
                todo.push(a.fn_(rt)?);
            }
            ExprView::Fvar(x) => f(x.fvar_id(rt)?),
            ExprView::Lam(b) => {
                todo.push(b.body(rt)?);
                todo.push(b.binder_type(rt)?);
            }
            ExprView::ForallE(b) => {
                todo.push(b.body(rt)?);
                todo.push(b.binder_type(rt)?);
            }
            ExprView::Bvar(_) | ExprView::Sort(_) | ExprView::Mdata(_) | ExprView::Const(_) | ExprView::Lit(_) => {}
            ExprView::Mvar(_) | ExprView::LetE(_) | ExprView::Proj(_) => return Ok(false),
        }
    }
    Ok(true)
}

#[inline]
fn for_fvar_arg<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    arg: Ref<'_, LcnfArg>,
    f: &mut impl FnMut(Ref<'_, FVarId>),
) -> R<bool> {
    match arg.view() {
        LcnfArgView::Erased => Ok(true),
        LcnfArgView::Fvar(v) => { f(v.fvar_id()); Ok(true) }
        LcnfArgView::Type(v) => for_fvar_expr(rt, v.expr(), f),
    }
}

#[inline]
fn for_fvar_args<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    args: Ref<'_, Array<LcnfArg>>,
    f: &mut impl FnMut(Ref<'_, FVarId>),
) -> R<bool> {
    for a in args.iter() {
        if !for_fvar_arg(rt, a, f)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn for_fvar_let_value<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    e: Ref<'_, LcnfLetValue>,
    f: &mut impl FnMut(Ref<'_, FVarId>),
) -> R<bool> {
    match e.view() {
        LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => Ok(true),
        LcnfLetValueView::Proj(x) => { f(x.struct_()); Ok(true) }
        LcnfLetValueView::Oproj(x) => { f(x.var()); Ok(true) }
        LcnfLetValueView::Sproj(x) => { f(x.var()); Ok(true) }
        LcnfLetValueView::Uproj(x) => { f(x.var()); Ok(true) }
        LcnfLetValueView::Reset(x) => { f(x.var()); Ok(true) }
        LcnfLetValueView::Box(x) => { f(x.fvar_id()); Ok(true) }
        LcnfLetValueView::Unbox(x) => { f(x.fvar_id()); Ok(true) }
        LcnfLetValueView::IsShared(x) => { f(x.fvar_id()); Ok(true) }
        LcnfLetValueView::Const(x) => for_fvar_args(rt, x.args(), f),
        LcnfLetValueView::Pap(x) => for_fvar_args(rt, x.args(), f),
        LcnfLetValueView::Fap(x) => for_fvar_args(rt, x.args(), f),
        LcnfLetValueView::Ctor(x) => for_fvar_args(rt, x.args(), f),
        LcnfLetValueView::Fvar(x) => { f(x.fvar_id()); for_fvar_args(rt, x.args(), f) }
        LcnfLetValueView::Reuse(x) => { f(x.var()); for_fvar_args(rt, x.args(), f) }
    }
}

#[inline]
fn for_fvar_params<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    ps: Ref<'_, Array<LcnfParam>>,
    f: &mut impl FnMut(Ref<'_, FVarId>),
) -> R<bool> {
    for p in ps.iter() {
        if !for_fvar_expr(rt, p.type_(), f)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn for_fvar_code<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    root: Ref<'_, LcnfCode>,
    f: &mut impl FnMut(Ref<'_, FVarId>),
) -> R<bool> {
    let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
    let mut cur = root;
    loop {
        match cur.view() {
            LcnfCodeView::Let(x) => {
                let d = x.decl();
                if !for_fvar_expr(rt, d.type_(), f)? || !for_fvar_let_value(rt, d.value(), f)? {
                    return Ok(false);
                }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Fun(x) => {
                let d = x.decl();
                if !for_fvar_params(rt, d.params(), f)? || !for_fvar_expr(rt, d.type_(), f)? {
                    return Ok(false);
                }
                stack.push(x.k());
                cur = d.value();
                continue;
            }
            LcnfCodeView::Jp(x) => {
                let d = x.decl();
                if !for_fvar_params(rt, d.params(), f)? || !for_fvar_expr(rt, d.type_(), f)? {
                    return Ok(false);
                }
                stack.push(x.k());
                cur = d.value();
                continue;
            }
            LcnfCodeView::Cases(x) => {
                let c = x.cases();
                if !for_fvar_expr(rt, c.result_type(), f)? {
                    return Ok(false);
                }
                f(c.discr());
                for alt in c.alts().iter().rev() {
                    let k = match alt.view() {
                        LcnfAltView::Alt(a) => {
                            if !for_fvar_params(rt, a.params(), f)? {
                                return Ok(false);
                            }
                            a.code()
                        }
                        LcnfAltView::CtorAlt(a) => a.code(),
                        LcnfAltView::Default(a) => a.code(),
                    };
                    stack.push(k);
                }
            }
            LcnfCodeView::Jmp(x) => {
                f(x.fvar_id());
                if !for_fvar_args(rt, x.args(), f)? {
                    return Ok(false);
                }
            }
            LcnfCodeView::Return(x) => f(x.fvar_id()),
            LcnfCodeView::Unreach(x) => {
                if !for_fvar_expr(rt, x.type_(), f)? {
                    return Ok(false);
                }
            }
            LcnfCodeView::Sset(x) => {
                f(x.fvar_id());
                f(x.y());
                if !for_fvar_expr(rt, x.ty(), f)? {
                    return Ok(false);
                }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Uset(x) => { f(x.fvar_id()); f(x.y()); cur = x.k(); continue; }
            LcnfCodeView::Oset(x) => {
                f(x.fvar_id());
                if !for_fvar_arg(rt, x.y(), f)? {
                    return Ok(false);
                }
                cur = x.k();
                continue;
            }
            LcnfCodeView::Inc(x) => { f(x.fvar_id()); cur = x.k(); continue; }
            LcnfCodeView::Dec(x) => { f(x.fvar_id()); cur = x.k(); continue; }
            LcnfCodeView::Del(x) => { f(x.fvar_id()); cur = x.k(); continue; }
            LcnfCodeView::SetTag(x) => { f(x.fvar_id()); cur = x.k(); continue; }
        }
        let Some(next) = stack.pop() else {
            return Ok(true);
        };
        cur = next;
    }
}

fn for_fvar_code_decl<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    decl: Ref<'_, LcnfCodeDecl>,
    f: &mut impl FnMut(Ref<'_, FVarId>),
) -> R<bool> {
    match decl.view() {
        LcnfCodeDeclView::Fun(x) => {
            let d = x.decl();
            if !for_fvar_params(rt, d.params(), f)? || !for_fvar_expr(rt, d.type_(), f)? {
                return Ok(false);
            }
            for_fvar_code(rt, d.value(), f)
        }
        LcnfCodeDeclView::Jp(x) => {
            let d = x.decl();
            if !for_fvar_params(rt, d.params(), f)? || !for_fvar_expr(rt, d.type_(), f)? {
                return Ok(false);
            }
            for_fvar_code(rt, d.value(), f)
        }
        LcnfCodeDeclView::Let(x) => {
            let d = x.decl();
            if !for_fvar_expr(rt, d.type_(), f)? {
                return Ok(false);
            }
            for_fvar_let_value(rt, d.value(), f)
        }
        LcnfCodeDeclView::Uset(x) => { f(x.fvar_id()); f(x.y()); Ok(true) }
        LcnfCodeDeclView::Oset(x) => { f(x.fvar_id()); for_fvar_arg(rt, x.y(), f) }
        LcnfCodeDeclView::Sset(x) => { f(x.fvar_id()); f(x.y()); for_fvar_expr(rt, x.ty(), f) }
        LcnfCodeDeclView::Inc(x) => { f(x.fvar_id()); Ok(true) }
        LcnfCodeDeclView::Dec(x) => { f(x.fvar_id()); Ok(true) }
        LcnfCodeDeclView::Del(x) => { f(x.fvar_id()); Ok(true) }
        LcnfCodeDeclView::SetTag(x) => { f(x.fvar_id()); Ok(true) }
    }
}

fn for_fvar_alt<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    alt: Ref<'_, LcnfAlt>,
    f: &mut impl FnMut(Ref<'_, FVarId>),
) -> R<bool> {
    match alt.view() {
        LcnfAltView::Alt(a) => {
            if !for_fvar_params(rt, a.params(), f)? {
                return Ok(false);
            }
            for_fvar_code(rt, a.code(), f)
        }
        LcnfAltView::Default(a) => for_fvar_code(rt, a.code(), f),
        LcnfAltView::CtorAlt(a) => for_fvar_code(rt, a.code(), f),
    }
}

fn code_decl_fvar_id(decl: Ref<'_, LcnfCodeDecl>) -> Ref<'_, FVarId> {
    match decl.view() {
        LcnfCodeDeclView::Let(x) => x.decl().fvar_id(),
        LcnfCodeDeclView::Fun(x) => x.decl().fvar_id(),
        LcnfCodeDeclView::Jp(x) => x.decl().fvar_id(),
        LcnfCodeDeclView::Oset(x) => x.fvar_id(),
        LcnfCodeDeclView::Uset(x) => x.fvar_id(),
        LcnfCodeDeclView::Sset(x) => x.fvar_id(),
        LcnfCodeDeclView::SetTag(x) => x.fvar_id(),
        LcnfCodeDeclView::Inc(x) => x.fvar_id(),
        LcnfCodeDeclView::Dec(x) => x.fvar_id(),
        LcnfCodeDeclView::Del(x) => x.fvar_id(),
    }
}


// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.Simp.simpCtorDiscr?, Simp.findFunDecl'?, isArrowClass?
// ---------------------------------------------------------------------------

static EMPTY_PHM_ADDR: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

#[inline]
pub(super) fn is_phm_empty<K: lean_rt::obj::Erasable, V: lean_rt::obj::Erasable>(map: Ref<'_, PersistentHashMap<K, V>>) -> bool {
    let raw = map.erase();
    if !raw.is_scalar() {
        let addr = raw.addr();
        let cached = EMPTY_PHM_ADDR.load(std::sync::atomic::Ordering::Relaxed);
        if cached != 0 && addr == cached {
            return true;
        }
        let empty = match map.view() {
            PhmNodeView::Entries(e) => e.es().iter().all(|entry| entry.erase().is_scalar()),
            PhmNodeView::Collision(c) => c.ks().is_empty(),
        };
        if empty && cached == 0 && raw.is_persistent() {
            EMPTY_PHM_ADDR.store(addr, std::sync::atomic::Ordering::Relaxed);
        }
        return empty;
    }
    false
}

fn simp_ctor_discr_fast<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    e: Ref<'_, LcnfLetValue>,
    discr_ctx: Ref<'_, LcnfDiscrContext>,
    core_st: Ref<'_, StRef<CoreState>>,
) -> R<bool> {
    let LcnfLetValueView::Const(c) = e.view() else {
        return Ok(true);
    };
    if is_phm_empty(discr_ctx.ctor_discr_map()) {
        return Ok(true);
    }
    let env = core_st.with_value(rt, |st| st.env().to_owned());
    match super::env::is_ctor_in_env(rt, env.borrow().erase(), c.decl_name())? {
        Some(false) => Ok(true),
        _ => Ok(false),
    }
}

lean_rt::prim! {
    /// `Lean.Compiler.LCNF.Simp.simpCtorDiscr?`: fast-path exit for non-const, empty `ctorDiscrMap`, or non-ctor.
    fn lcnf_simp_ctor_discr[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfSimpCtorDiscr => (e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Opt<LcnfLetValue>>> {
        if simp_ctor_discr_fast(rt, e.borrow(), d_ctx, core_st)? {
            return Ok(Obj::<EstOut<Any, Any, Opt<LcnfLetValue>>>::ok(Obj::none()));
        }
        rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    /// `Lean.Compiler.LCNF.Simp.simpCtorDiscr?._redArg`.
    fn lcnf_simp_ctor_discr_red_arg[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfSimpCtorDiscrRedArg => (e, d_ctx, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Opt<LcnfLetValue>>> {
        if simp_ctor_discr_fast(rt, e.borrow(), d_ctx, core_st)? {
            return Ok(Obj::<EstOut<Any, Any, Opt<LcnfLetValue>>>::ok(Obj::none()));
        }
        rt.fallback_fn((e, d_ctx, c_ctx, c_st, core_ctx, core_st, w))
    }
}

fn find_fun_decl_prime<C: Core>(
    rt: &Rt<MetaHost<C>>,
    pu: u8,
    fvar_id: Ref<'_, FVarId>,
    state_ref: Ref<'_, StRef<lean_rt::views::CompilerMState>>,
) -> Obj<Opt<LcnfFunDecl>> {
    state_ref.with_value(rt, |st| {
        let lctx = st.lctx();
        let (fun_decls, let_decls) = if pu == 0 {
            (lctx.fun_decls_pure(), lctx.let_decls_pure())
        } else {
            (lctx.fun_decls_impure(), lctx.let_decls_impure())
        };
        let mut cur = fvar_id;
        loop {
            let idx_h = fvar_hash_index(cur);
            if let Some(decl) = fvar_hashmap_find_hashed(fun_decls, cur, idx_h) {
                return Obj::some(decl.to_owned());
            }
            if let Some(let_decl) = fvar_hashmap_find_hashed(let_decls, cur, idx_h)
                && let LcnfLetValueView::Fvar(fv) = let_decl.value().view()
                && fv.args().is_empty()
            {
                cur = fv.fvar_id();
                continue;
            }
            return Obj::none();
        }
    })
}

lean_rt::prim! {
    fn lcnf_simp_find_fun_decl[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfSimpFindFunDecl => (pu, fvar_id, _c_ctx, c_st, _core_ctx, _core_st, _w) -> Obj<EstOut<Any, Any, Opt<LcnfFunDecl>>> {
        let out = find_fun_decl_prime(rt, pu, fvar_id.borrow(), c_st);
        Ok(Obj::<EstOut<Any, Any, Opt<LcnfFunDecl>>>::ok(out))
    }
}

lean_rt::prim! {
    fn lcnf_simp_find_fun_decl_red_arg[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfSimpFindFunDeclRedArg => (pu, fvar_id, c_st, _w) -> Obj<EstOut<Any, Any, Opt<LcnfFunDecl>>> {
        let out = find_fun_decl_prime(rt, pu, fvar_id.borrow(), c_st);
        Ok(Obj::<EstOut<Any, Any, Opt<LcnfFunDecl>>>::ok(out))
    }
}

/// Fast path for `Lean.Compiler.LCNF.isArrowClass?` when no head-beta reduction is needed.
/// Returns `Ok(Some(opt_name))`, or `Ok(None)` if head-beta or non-engine env requires Lean fallback.
fn is_arrow_class_fast<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    root: Ref<'_, Expr>,
    core_st: Ref<'_, StRef<CoreState>>,
) -> R<Option<Obj<Opt<Name>>>> {
    let mut cur = root;
    loop {
        match cur.view(rt)? {
            ExprView::ForallE(b) => {
                cur = b.body(rt)?;
            }
            ExprView::App(a) => {
                let mut f = a.fn_(rt)?;
                loop {
                    match f.view(rt)? {
                        ExprView::App(a2) => f = a2.fn_(rt)?,
                        ExprView::Lam(_) => return Ok(None),
                        ExprView::Const(c) => {
                            let decl_name = c.decl_name(rt)?.to_owned();
                            let env = core_st.with_value(rt, |st| st.env().to_owned());
                            return match super::env::is_class_in_env(rt, env.borrow().erase(), decl_name.borrow())? {
                                Some(true) => Ok(Some(Obj::some(decl_name))),
                                Some(false) => Ok(Some(Obj::none())),
                                None => Ok(None),
                            };
                        }
                        _ => return Ok(Some(Obj::none())),
                    }
                }
            }
            ExprView::Const(c) => {
                let decl_name = c.decl_name(rt)?.to_owned();
                let env = core_st.with_value(rt, |st| st.env().to_owned());
                return match super::env::is_class_in_env(rt, env.borrow().erase(), decl_name.borrow())? {
                    Some(true) => Ok(Some(Obj::some(decl_name))),
                    Some(false) => Ok(Some(Obj::none())),
                    None => Ok(None),
                };
            }
            _ => return Ok(Some(Obj::none())),
        }
    }
}

lean_rt::prim! {
    fn lcnf_is_arrow_class[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfIsArrowClass => (ty, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Opt<Name>>> {
        if let Some(res) = is_arrow_class_fast(rt, ty.borrow(), core_st)? {
            return Ok(Obj::<EstOut<Any, Any, Opt<Name>>>::ok(res));
        }
        rt.fallback_fn((ty, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    fn lcnf_is_arrow_class_red_arg[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfIsArrowClassRedArg => (ty, core_st, w) -> Obj<EstOut<Any, Any, Opt<Name>>> {
        if let Some(res) = is_arrow_class_fast(rt, ty.borrow(), core_st)? {
            return Ok(Obj::<EstOut<Any, Any, Opt<Name>>>::ok(res));
        }
        rt.fallback_fn((ty, core_st, w))
    }
}


// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.FloatLetIn.ignore?, Simp.FunDeclInfoMap.update, Simp.markUsedFVar
// ---------------------------------------------------------------------------

fn float_ignore_fast<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    decl: Ref<'_, lean_rt::views::LcnfLetDecl>,
    c_st: Ref<'_, StRef<lean_rt::views::CompilerMState>>,
    core_st: Ref<'_, StRef<CoreState>>,
) -> R<Option<bool>> {
    match is_arrow_class_fast(rt, decl.type_(), core_st)? {
        Some(opt) => {
            if !opt.borrow().erase().is_scalar() {
                return Ok(Some(true));
            }
        }
        None => return Ok(None),
    }
    if let LcnfLetValueView::Proj(p) = decl.value().view() {
        let fv = p.struct_();
        let idx_h = fvar_hash_index(fv);
        let ty = c_st.with_value(rt, |st| {
            let lctx = st.lctx();
            if let Some(d) = fvar_hashmap_find_hashed(lctx.let_decls_pure(), fv, idx_h) {
                Some(d.type_().to_owned())
            } else if let Some(p) = fvar_hashmap_find_hashed(lctx.params_pure(), fv, idx_h) {
                Some(p.type_().to_owned())
            } else if let Some(d) = fvar_hashmap_find_hashed(lctx.fun_decls_pure(), fv, idx_h) {
                Some(d.type_().to_owned())
            } else {
                None
            }
        });
        let Some(ty) = ty else { return Ok(None); };
        return match is_arrow_class_fast(rt, ty.borrow(), core_st)? {
            Some(opt) => Ok(Some(!opt.borrow().erase().is_scalar())),
            None => Ok(None),
        };
    }
    Ok(Some(false))
}



fn find_pure_fun_decl_id<'a>(
    fun_decls: Ref<'a, HashMapRaw<FVarId, LcnfFunDecl>>,
    let_decls: Ref<'a, HashMapRaw<FVarId, lean_rt::views::LcnfLetDecl>>,
    mut cur: Ref<'a, FVarId>,
) -> Option<Ref<'a, FVarId>> {
    loop {
        let idx_h = fvar_hash_index(cur);
        if let Some(decl) = fvar_hashmap_find_hashed(fun_decls, cur, idx_h) {
            return Some(decl.fvar_id());
        }
        if let Some(let_decl) = fvar_hashmap_find_hashed(let_decls, cur, idx_h)
            && let LcnfLetValueView::Fvar(fv) = let_decl.value().view()
            && fv.args().is_empty()
        {
            cur = fv.fvar_id();
            continue;
        }
        return None;
    }
}

fn assoc_set_any_value(
    list: Obj<AssocList<FVarId, Any>>,
    key: Ref<'_, FVarId>,
    val: Obj<Any>,
) -> Obj<AssocList<FVarId, Any>> {
    match list.into_mut() {
        AssocListMut::Nil => Obj::<AssocList<FVarId, Any>>::nil(),
        AssocListMut::Cons(mut c) => {
            let matched = match c.get().view() {
                AssocListView::Cons(v) => lean_rt::name::eq(v.key(), key),
                AssocListView::Nil => false,
            };
            if matched {
                c.set_value(val);
            } else {
                c.update_tail(|t| assoc_set_any_value(t, key, val));
            }
            c.into_obj()
        }
    }
}

/// Update `FunDeclInfoMap` (`HashMapRaw<FVarId, FunDeclInfo>`) for `code` in one pass with pre-sized growth.
fn fun_decl_info_update_impl<C: Core>(
    rt: &Rt<MetaHost<C>>,
    map: Obj<HashMapRaw<FVarId, Any>>,
    code: Ref<'_, LcnfCode>,
    must_inline: bool,
    c_st: Ref<'_, StRef<lean_rt::views::CompilerMState>>,
) -> Result<Obj<HashMapRaw<FVarId, Any>>, Obj<HashMapRaw<FVarId, Any>>> {
    let Some(old_size) = map.borrow().size().to_machine::<usize>() else {
        return Err(map);
    };
    let old_cap = map.borrow().buckets().len();
    if old_cap == 0 || !old_cap.is_power_of_two() {
        return Err(map);
    }
    // `entries`: `(name_hash, idx_hash, fvar_id, new_tag, existed_in_old)`
    // FunDeclInfo tags: 0 = once, 1 = many, 2 = mustInline
    let mut entries: Vec<(u64, usize, Obj<FVarId>, u8, bool)> = Vec::new();
    let mut by_name: HashTable<usize> = HashTable::new();
    let ok = c_st.with_value(rt, |st| {
        let lctx = st.lctx();
        let fun_decls = lctx.fun_decls_pure();
        let let_decls = lctx.let_decls_pure();
        let old_map = map.borrow();

        let mut apply = |fv: Ref<'_, FVarId>, op: u8| {
            // op: 0 = add, 1 = addHo, 2 = addMustInline
            let name_h = lean_rt::name::hash(fv);
            if let Some(&idx) = by_name.find(name_h, |&i| {
                let k = entries[i].2.borrow();
                k.same(fv) || lean_rt::name::eq(k, fv)
            }) {
                let cur = &mut entries[idx].3;
                match op {
                    0 => if *cur == 0 { *cur = 1; },
                    1 => if *cur == 0 { *cur = 1; },
                    _ => *cur = 2,
                }
                return;
            }
            let mixed = lean_rt::name::mix_hash(0, name_h);
            let fold = mixed ^ (mixed >> 32);
            let idx_h = (fold ^ (fold >> 16)) as usize;
            let old_tag = if old_size > 0 {
                fvar_hashmap_find_hashed(old_map, fv, idx_h).map(|v| v.erase().unbox() as u8)
            } else {
                None
            };
            let new_tag = match (op, old_tag) {
                (0, None) => 0,
                (0, Some(0)) => 1,
                (0, Some(_)) => return,
                (1, None) | (1, Some(0)) => 1,
                (1, Some(_)) => return,
                (_, Some(2)) => return,
                (_, _) => 2,
            };
            let idx = entries.len();
            entries.push((name_h, idx_h, fv.to_owned(), new_tag, old_tag.is_some()));
            by_name.insert_unique(name_h, idx, |&i| entries[i].0);
        };

        let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
        let mut cur = code;
        loop {
            match cur.view() {
                LcnfCodeView::Let(x) => {
                    match x.decl().value().view() {
                        LcnfLetValueView::Const(c) => {
                            for arg in c.args().iter() {
                                if let LcnfArgView::Fvar(v) = arg.view()
                                    && let Some(fid) = find_pure_fun_decl_id(fun_decls, let_decls, v.fvar_id())
                                {
                                    apply(fid, 1);
                                }
                            }
                        }
                        LcnfLetValueView::Fvar(f) => {
                            if let Some(fid) = find_pure_fun_decl_id(fun_decls, let_decls, f.fvar_id()) {
                                apply(fid, 0);
                                for arg in f.args().iter() {
                                    if let LcnfArgView::Fvar(v) = arg.view()
                                        && let Some(afid) = find_pure_fun_decl_id(fun_decls, let_decls, v.fvar_id())
                                    {
                                        apply(afid, 1);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                    cur = x.k();
                    continue;
                }
                LcnfCodeView::Fun(x) => {
                    let d = x.decl();
                    if must_inline {
                        apply(d.fvar_id(), 2);
                    }
                    stack.push(x.k());
                    cur = d.value();
                    continue;
                }
                LcnfCodeView::Jp(x) => {
                    stack.push(x.k());
                    cur = x.decl().value();
                    continue;
                }
                LcnfCodeView::Cases(x) => {
                    for alt in x.cases().alts().iter().rev() {
                        let k = match alt.view() {
                            LcnfAltView::Alt(a) => a.code(),
                            LcnfAltView::CtorAlt(a) => a.code(),
                            LcnfAltView::Default(a) => a.code(),
                        };
                        stack.push(k);
                    }
                }
                LcnfCodeView::Jmp(x) => {
                    let jp = x.fvar_id();
                    let Some(decl) = fvar_hashmap_find(fun_decls, jp) else {
                        return false;
                    };
                    apply(decl.fvar_id(), 0);
                    for arg in x.args().iter() {
                        if let LcnfArgView::Fvar(v) = arg.view()
                            && let Some(fid) = find_pure_fun_decl_id(fun_decls, let_decls, v.fvar_id())
                        {
                            apply(fid, 1);
                        }
                    }
                }
                LcnfCodeView::Return(_) | LcnfCodeView::Unreach(_) => {}
                _ => return false,
            }
            let Some(next) = stack.pop() else {
                return true;
            };
            cur = next;
        }
    });
    if !ok {
        return Err(map);
    }
    if entries.is_empty() {
        return Ok(map);
    }
    let added = entries.iter().filter(|e| !e.4).count();
    let new_size = old_size + added;
    let needed = new_size * 4 / 3;
    let mut cap = old_cap.max(8);
    while needed > cap {
        cap *= 2;
    }
    if cap == old_cap {
        let mask = old_cap - 1;
        let mut m = map.into_mut();
        if added > 0 {
            m.set_size(Obj::small(new_size));
        }
        m.update_buckets(|mut buckets| {
            for (_, idx_h, key, tag, existed) in entries {
                let val = Obj::scalar(tag as usize);
                let b = idx_h & mask;
                if existed {
                    buckets.update(b, |bkt| assoc_set_any_value(bkt, key.borrow(), val));
                } else {
                    buckets.update(b, |tail| Obj::<AssocList<FVarId, Any>>::cons(key, val, tail));
                }
            }
            buckets
        });
        return Ok(m.into_obj());
    }
    // Single pre-sized rebuild.
    let mask = cap - 1;
    let mut buckets: Vec<Obj<AssocList<FVarId, Any>>> = (0..cap).map(|_| Obj::<AssocList<FVarId, Any>>::nil()).collect();
    if old_size > 0 {
        for bkt in map.borrow().buckets().iter() {
            let mut list = bkt;
            while let AssocListView::Cons(c) = list.view() {
                let k = c.key();
                let nh = lean_rt::name::hash(k);
                let val = if let Some(&i) = by_name.find(nh, |&i| {
                    let ek = entries[i].2.borrow();
                    ek.same(k) || lean_rt::name::eq(ek, k)
                }) {
                    Obj::scalar(entries[i].3 as usize)
                } else {
                    c.value().to_owned()
                };
                let idx = fvar_hash_index(k) & mask;
                let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, Any>>::nil());
                buckets[idx] = Obj::<AssocList<FVarId, Any>>::cons(k.to_owned(), val, tail);
                list = c.tail();
            }
        }
    }
    drop(map);
    for (_, idx_h, key, tag, existed) in entries {
        if existed {
            continue;
        }
        let idx = idx_h & mask;
        let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, Any>>::nil());
        buckets[idx] = Obj::<AssocList<FVarId, Any>>::cons(key, Obj::scalar(tag as usize), tail);
    }
    Ok(Obj::<HashMapRaw<FVarId, Any>>::new(Obj::small(new_size), Obj::array_of(buckets.into_iter())))
}

lean_rt::prim! {
    /// `Lean.Compiler.LCNF.Simp.FunDeclInfoMap.update` in one Rust pass over `code`.
    fn lcnf_fun_decl_info_update[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfFunDeclInfoUpdate => (map, code, must_inline, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, HashMapRaw<FVarId, Any>>> {
        match fun_decl_info_update_impl(rt, map, code.borrow(), must_inline, c_st) {
            Ok(out) => Ok(Obj::<EstOut<Any, Any, HashMapRaw<FVarId, Any>>>::ok(out)),
            Err(map) => rt.fallback_fn((map, code, must_inline, c_ctx, c_st, core_ctx, core_st, w)),
        }
    }
}




// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.Internalize (transactional single-pass bulk LCtx/FVarSubst)
// ---------------------------------------------------------------------------

/// Bulk-insert brand-new fresh `FVarId` keys (guaranteed absent from `map`) into a `HashMapRaw<FVarId, V>`
/// in one pre-sized pass (or in place when existing capacity suffices).
pub(super) fn bulk_insert_fresh_fvar_map<V>(
    map: Obj<HashMapRaw<FVarId, V>>,
    items: Vec<(usize, Obj<FVarId>, Obj<V>)>,
) -> Obj<HashMapRaw<FVarId, V>> {
    if items.is_empty() {
        return map;
    }
    let old_size = map.borrow().size().to_machine::<usize>().unwrap();
    let old_cap = map.borrow().buckets().len();
    let new_size = old_size + items.len();
    let needed = new_size * 4 / 3;
    let mut cap = old_cap.max(8);
    while needed > cap {
        cap *= 2;
    }
    if cap == old_cap && old_cap > 0 {
        let mask = old_cap - 1;
        let mut m = map.into_mut();
        m.set_size(Obj::small(new_size));
        m.update_buckets(|mut buckets| {
            for (idx_h, key, val) in items {
                buckets.update(idx_h & mask, |tail| Obj::<AssocList<FVarId, V>>::cons(key, val, tail));
            }
            buckets
        });
        return m.into_obj();
    }
    let mask = cap - 1;
    let mut buckets: Vec<Obj<AssocList<FVarId, V>>> = (0..cap).map(|_| Obj::<AssocList<FVarId, V>>::nil()).collect();
    if old_size > 0 {
        for bkt in map.borrow().buckets().iter() {
            let mut list = bkt;
            while let AssocListView::Cons(c) = list.view() {
                let k = c.key();
                let idx = fvar_hash_index(k) & mask;
                let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, V>>::nil());
                buckets[idx] = Obj::<AssocList<FVarId, V>>::cons(k.to_owned(), c.value().to_owned(), tail);
                list = c.tail();
            }
        }
    }
    drop(map);
    for (idx_h, key, val) in items {
        let idx = idx_h & mask;
        let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, V>>::nil());
        buckets[idx] = Obj::<AssocList<FVarId, V>>::cons(key, val, tail);
    }
    Obj::<HashMapRaw<FVarId, V>>::new(Obj::small(new_size), Obj::array_of(buckets.into_iter()))
}

fn assoc_set_arg_value(
    list: Obj<AssocList<FVarId, LcnfArg>>,
    key: Ref<'_, FVarId>,
    val: Obj<LcnfArg>,
) -> Obj<AssocList<FVarId, LcnfArg>> {
    match list.into_mut() {
        AssocListMut::Nil => Obj::<AssocList<FVarId, LcnfArg>>::nil(),
        AssocListMut::Cons(mut c) => {
            let matched = match c.get().view() {
                AssocListView::Cons(v) => lean_rt::name::eq(v.key(), key),
                AssocListView::Nil => false,
            };
            if matched {
                c.set_value(val);
            } else {
                c.update_tail(|t| assoc_set_arg_value(t, key, val));
            }
            c.into_obj()
        }
    }
}

/// Bulk-upsert `(name_h, idx_h, key, val)` entries (keys deduplicated) into `FVarSubst`.
fn bulk_upsert_subst(
    map: Obj<HashMapRaw<FVarId, LcnfArg>>,
    items: Vec<(u64, usize, Obj<FVarId>, Obj<LcnfArg>)>,
    by_name: &HashTable<usize>,
) -> Obj<HashMapRaw<FVarId, LcnfArg>> {
    if items.is_empty() {
        return map;
    }
    let old_size = map.borrow().size().to_machine::<usize>().unwrap();
    let old_cap = map.borrow().buckets().len();
    let mut existed: SmallVec<[bool; 32]> = SmallVec::with_capacity(items.len());
    let mut added = 0usize;
    if old_size > 0 {
        let old_ref = map.borrow();
        for (_, idx_h, k, _) in &items {
            let ex = fvar_hashmap_find_hashed(old_ref, k.borrow(), *idx_h).is_some();
            existed.push(ex);
            if !ex { added += 1; }
        }
    } else {
        existed.resize(items.len(), false);
        added = items.len();
    }
    let new_size = old_size + added;
    let needed = new_size * 4 / 3;
    let mut cap = old_cap.max(8);
    while needed > cap {
        cap *= 2;
    }
    if cap == old_cap && old_cap > 0 {
        let mask = old_cap - 1;
        let mut m = map.into_mut();
        if added > 0 {
            m.set_size(Obj::small(new_size));
        }
        m.update_buckets(|mut buckets| {
            for ((_, idx_h, key, val), ex) in items.into_iter().zip(existed.into_iter()) {
                let b = idx_h & mask;
                if ex {
                    buckets.update(b, |bkt| assoc_set_arg_value(bkt, key.borrow(), val));
                } else {
                    buckets.update(b, |tail| Obj::<AssocList<FVarId, LcnfArg>>::cons(key, val, tail));
                }
            }
            buckets
        });
        return m.into_obj();
    }
    let mask = cap - 1;
    let mut buckets: Vec<Obj<AssocList<FVarId, LcnfArg>>> = (0..cap).map(|_| Obj::<AssocList<FVarId, LcnfArg>>::nil()).collect();
    if old_size > 0 {
        for bkt in map.borrow().buckets().iter() {
            let mut list = bkt;
            while let AssocListView::Cons(c) = list.view() {
                let k = c.key();
                let nh = lean_rt::name::hash(k);
                let val = if let Some(&i) = by_name.find(nh, |&i| {
                    let ek = items[i].2.borrow();
                    ek.same(k) || lean_rt::name::eq(ek, k)
                }) {
                    items[i].3.clone()
                } else {
                    c.value().to_owned()
                };
                let idx = fvar_hash_index(k) & mask;
                let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, LcnfArg>>::nil());
                buckets[idx] = Obj::<AssocList<FVarId, LcnfArg>>::cons(k.to_owned(), val, tail);
                list = c.tail();
            }
        }
    }
    drop(map);
    for ((_, idx_h, key, val), ex) in items.into_iter().zip(existed.into_iter()) {
        if ex { continue; }
        let idx = idx_h & mask;
        let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, LcnfArg>>::nil());
        buckets[idx] = Obj::<AssocList<FVarId, LcnfArg>>::cons(key, val, tail);
    }
    Obj::<HashMapRaw<FVarId, LcnfArg>>::new(Obj::small(new_size), Obj::array_of(buckets.into_iter()))
}

struct Internalizer<'a> {
    pu: u8,
    unique_idents: bool,
    track_lctx: bool,
    ngen_prefix: Obj<Name>,
    ngen_idx: u64,
    next_idx: u64,
    old_subst: Option<Ref<'a, HashMapRaw<FVarId, LcnfArg>>>,
    old_subst_size: usize,
    old_params: Option<Ref<'a, HashMapRaw<FVarId, LcnfParam>>>,
    level_subst: Option<(Ref<'a, List<Name>>, Ref<'a, List<Level>>)>,
    new_subst: Vec<(u64, usize, Obj<FVarId>, Obj<LcnfArg>)>,
    subst_by_name: HashTable<usize>,
    new_params: Vec<(usize, Obj<FVarId>, Obj<LcnfParam>)>,
    new_param_by_name: HashTable<usize>,
    new_lets: Vec<(usize, Obj<FVarId>, Obj<LcnfLetDecl>)>,
    new_funs: Vec<(usize, Obj<FVarId>, Obj<LcnfFunDecl>)>,
    any_expr: Option<Obj<Expr>>,
    erased_expr: Option<Obj<Expr>>,
}

enum LinearPrefix {
    Let(Obj<LcnfLetDecl>),
    Fun(Obj<LcnfFunDecl>),
    Jp(Obj<LcnfFunDecl>),
    Oset(Obj<FVarId>, Obj<lean_rt::view::Nat>, Obj<LcnfArg>),
    Uset(Obj<FVarId>, Obj<lean_rt::view::Nat>, Obj<FVarId>),
    Sset(Obj<FVarId>, Obj<lean_rt::view::Nat>, Obj<lean_rt::view::Nat>, Obj<FVarId>, Obj<Expr>),
    SetTag(Obj<FVarId>, Obj<lean_rt::view::Nat>),
    Inc(Obj<FVarId>, Obj<lean_rt::view::Nat>, bool, bool),
    Dec(Obj<FVarId>, Obj<lean_rt::view::Nat>, bool, bool, Obj<Opt<lean_rt::view::Nat>>),
    Del(Obj<FVarId>),
}

impl<'a> Internalizer<'a> {
    #[inline]
    fn refresh_binder_name(&mut self, name: Ref<'_, Name>) -> Option<Obj<Name>> {
        match name.view() {
            NameView::Num(x) => {
                let i = self.next_idx;
                self.next_idx = i.checked_add(1)?;
                Some(lean_rt::name::mk_num(x.pre().to_owned(), i))
            }
            _ if self.unique_idents => {
                let i = self.next_idx;
                self.next_idx = i.checked_add(1)?;
                Some(lean_rt::name::mk_num(name.to_owned(), i))
            }
            _ => Some(name.to_owned()),
        }
    }

    #[inline]
    fn mk_new_fvar_id(&mut self, old_fv: Ref<'_, FVarId>) -> Option<(Obj<FVarId>, usize)> {
        let i = self.ngen_idx;
        self.ngen_idx = i.checked_add(1)?;
        let new_fv = lean_rt::name::mk_num(self.ngen_prefix.clone(), i);
        let new_idx_h = fvar_hash_index(new_fv.borrow());
        let old_h = lean_rt::name::hash(old_fv);
        let arg = Obj::<LcnfArg>::fvar(new_fv.clone());
        if let Some(&pos) = self.subst_by_name.find(old_h, |&j| {
            let k = self.new_subst[j].2.borrow();
            k.same(old_fv) || lean_rt::name::eq(k, old_fv)
        }) {
            self.new_subst[pos].3 = arg;
        } else {
            let mixed = lean_rt::name::mix_hash(0, old_h);
            let fold = mixed ^ (mixed >> 32);
            let old_idx_h = (fold ^ (fold >> 16)) as usize;
            let pos = self.new_subst.len();
            self.new_subst.push((old_h, old_idx_h, old_fv.to_owned(), arg));
            let ns = &self.new_subst;
            self.subst_by_name.insert_unique(old_h, pos, |&j| ns[j].0);
        }
        Some((new_fv, new_idx_h))
    }

    #[inline]
    fn lookup_subst(&self, fv: Ref<'_, FVarId>) -> Option<Ref<'_, LcnfArg>> {
        let h = lean_rt::name::hash(fv);
        if let Some(&pos) = self.subst_by_name.find(h, |&j| {
            let k = self.new_subst[j].2.borrow();
            k.same(fv) || lean_rt::name::eq(k, fv)
        }) {
            return Some(self.new_subst[pos].3.borrow());
        }
        if self.old_subst_size > 0 && let Some(old_subst) = self.old_subst {
            let mixed = lean_rt::name::mix_hash(0, h);
            let fold = mixed ^ (mixed >> 32);
            let idx_h = (fold ^ (fold >> 16)) as usize;
            return fvar_hashmap_find_hashed(old_subst, fv, idx_h);
        }
        None
    }

    #[inline]
    fn norm_fvar(&self, fv: Ref<'_, FVarId>) -> Option<Obj<FVarId>> {
        match self.lookup_subst(fv) {
            Some(arg) => match arg.view() {
                LcnfArgView::Fvar(v) => Some(v.fvar_id().to_owned()),
                LcnfArgView::Erased | LcnfArgView::Type(_) => None,
            },
            None => Some(fv.to_owned()),
        }
    }

    #[inline]
    fn has_param(&self, fv: Ref<'_, FVarId>) -> bool {
        let h = lean_rt::name::hash(fv);
        if self.new_param_by_name.find(h, |&j| {
            let k = self.new_params[j].1.borrow();
            k.same(fv) || lean_rt::name::eq(k, fv)
        }).is_some() {
            return true;
        }
        if let Some(old_params) = self.old_params {
            let mixed = lean_rt::name::mix_hash(0, h);
            let fold = mixed ^ (mixed >> 32);
            let idx_h = (fold ^ (fold >> 16)) as usize;
            return fvar_hashmap_find_hashed(old_params, fv, idx_h).is_some();
        }
        false
    }

    fn any_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Obj<Expr>> {
        if let Some(ref e) = self.any_expr {
            return Ok(e.clone());
        }
        let n = Obj::<Name>::of_str("lcAny");
        let e = terms::mk_const(rt, n, Obj::list_of(std::iter::empty::<Obj<Level>>()))?;
        self.any_expr = Some(e.clone());
        Ok(e)
    }

    fn erased_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Obj<Expr>> {
        if let Some(ref e) = self.erased_expr {
            return Ok(e.clone());
        }
        let n = Obj::<Name>::of_str("lcErased");
        let e = terms::mk_const(rt, n, Obj::list_of(std::iter::empty::<Obj<Level>>()))?;
        self.erased_expr = Some(e.clone());
        Ok(e)
    }

    fn mk_let_decl_erased<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Option<Obj<LcnfLetDecl>>> {
        let Some(next) = self.next_idx.checked_add(1) else { return Ok(None); };
        let b_idx = self.next_idx;
        self.next_idx = next;
        let Some(next_g) = self.ngen_idx.checked_add(1) else { return Ok(None); };
        let g_idx = self.ngen_idx;
        self.ngen_idx = next_g;
        let binder_name = lean_rt::name::mk_num(Obj::<Name>::of_str("_x"), b_idx);
        let fvar_id = lean_rt::name::mk_num(self.ngen_prefix.clone(), g_idx);
        let idx_h = fvar_hash_index(fvar_id.borrow());
        let ty = self.erased_expr(rt)?;
        let decl = Obj::<LcnfLetDecl>::new(fvar_id.clone(), binder_name, ty, Obj::<LcnfLetValue>::erased());
        self.new_lets.push((idx_h, fvar_id, decl.clone()));
        Ok(Some(decl))
    }

    fn mk_return_erased<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Option<Obj<LcnfCode>>> {
        let Some(decl) = self.mk_let_decl_erased(rt)? else { return Ok(None); };
        let fv = decl.borrow().fvar_id().to_owned();
        Ok(Some(Obj::<LcnfCode>::let_(decl, Obj::<LcnfCode>::return_(fv))))
    }

    fn is_head_lam<C: Core>(rt: &mut Rt<MetaHost<C>>, mut e: Ref<'_, Expr>) -> R<bool> {
        loop {
            match e.view(rt)? {
                ExprView::App(a) => e = a.fn_(rt)?,
                ExprView::Lam(_) => return Ok(true),
                _ => return Ok(false),
            }
        }
    }

    fn internalize_expr_go_app<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<Option<Obj<Expr>>> {
        if !has_fvar(rt, e)? {
            return Ok(Some(e.to_owned()));
        }
        if let ExprView::App(a) = e.view(rt)? {
            let f = a.fn_(rt)?;
            let arg = a.arg(rt)?;
            let Some(nf) = self.internalize_expr_go_app(rt, f)? else { return Ok(None); };
            let Some(na) = self.internalize_expr_go(rt, arg)? else { return Ok(None); };
            if nf.borrow().same(f) && na.borrow().same(arg) {
                return Ok(Some(e.to_owned()));
            }
            return Ok(Some(terms::mk_app(rt, nf, na)?));
        }
        self.internalize_expr_go(rt, e)
    }

    fn internalize_expr_go<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<Option<Obj<Expr>>> {
        if !has_fvar(rt, e)? {
            return Ok(Some(e.to_owned()));
        }
        match e.view(rt)? {
            ExprView::Fvar(x) => {
                let fv = x.fvar_id(rt)?;
                match self.lookup_subst(fv) {
                    Some(arg) => match arg.view() {
                        LcnfArgView::Fvar(v) => {
                            let fv2 = v.fvar_id().to_owned();
                            if self.has_param(fv2.borrow()) {
                                Ok(Some(terms::mk_fvar(fv2)))
                            } else {
                                Ok(Some(self.any_expr(rt)?))
                            }
                        }
                        LcnfArgView::Erased => Ok(Some(self.erased_expr(rt)?)),
                        LcnfArgView::Type(v) => Ok(Some(v.expr().to_owned())),
                    },
                    None => Ok(Some(e.to_owned())),
                }
            }
            ExprView::App(a) => {
                let f = a.fn_(rt)?;
                let arg = a.arg(rt)?;
                let Some(nf) = self.internalize_expr_go_app(rt, f)? else { return Ok(None); };
                let Some(na) = self.internalize_expr_go(rt, arg)? else { return Ok(None); };
                let updated = if nf.borrow().same(f) && na.borrow().same(arg) {
                    e.to_owned()
                } else {
                    terms::mk_app(rt, nf, na)?
                };
                if Self::is_head_lam(rt, updated.borrow())? {
                    return Ok(Some(terms::head_beta(rt, updated)?));
                }
                Ok(Some(updated))
            }
            ExprView::Mdata(m) => {
                let b = m.expr(rt)?;
                let Some(nb) = self.internalize_expr_go(rt, b)? else { return Ok(None); };
                if nb.borrow().same(b) {
                    Ok(Some(e.to_owned()))
                } else {
                    let d = m.data(rt)?.to_owned(); Ok(Some(terms::mk_mdata(rt, d, nb)?))
                }
            }
            ExprView::Proj(p) => {
                let b = p.struct_(rt)?;
                let Some(nb) = self.internalize_expr_go(rt, b)? else { return Ok(None); };
                if nb.borrow().same(b) {
                    Ok(Some(e.to_owned()))
                } else {
                    let tn = p.type_name(rt)?.to_owned(); let idx = p.idx(rt)?.to_owned(); Ok(Some(terms::mk_proj(rt, tn, idx, nb)?))
                }
            }
            ExprView::ForallE(b) => {
                let d = b.binder_type(rt)?;
                let body = b.body(rt)?;
                let Some(nd) = self.internalize_expr_go(rt, d)? else { return Ok(None); };
                let Some(nb) = self.internalize_expr_go(rt, body)? else { return Ok(None); };
                if nd.borrow().same(d) && nb.borrow().same(body) {
                    Ok(Some(e.to_owned()))
                } else {
                    let bn = b.binder_name(rt)?.to_owned(); let bi = b.binder_info(rt)?; Ok(Some(terms::mk_binding(rt, FORALL, bn, nd, nb, bi)?))
                }
            }
            ExprView::Lam(b) => {
                let d = b.binder_type(rt)?;
                let body = b.body(rt)?;
                let Some(nd) = self.internalize_expr_go(rt, d)? else { return Ok(None); };
                let Some(nb) = self.internalize_expr_go(rt, body)? else { return Ok(None); };
                if nd.borrow().same(d) && nb.borrow().same(body) {
                    Ok(Some(e.to_owned()))
                } else {
                    let bn = b.binder_name(rt)?.to_owned(); let bi = b.binder_info(rt)?; Ok(Some(terms::mk_binding(rt, LAM, bn, nd, nb, bi)?))
                }
            }
            ExprView::LetE(_) => Ok(None),
            _ => Ok(Some(e.to_owned())),
        }
    }

    #[inline]
    fn internalize_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<Option<Obj<Expr>>> {
        if self.pu != 0 {
            return Ok(Some(e.to_owned()));
        }
        let inst_obj = if let Some((ps, us)) = self.level_subst {
            Some(super::terms::levels::instantiate_list::<C, false>(rt, e, ps, us)?)
        } else {
            None
        };
        let cur = inst_obj.as_ref().map_or(e, Obj::borrow);
        if !has_fvar(rt, cur)? || (self.new_subst.is_empty() && self.old_subst_size == 0) {
            return Ok(Some(inst_obj.unwrap_or_else(|| e.to_owned())));
        }
        self.internalize_expr_go(rt, cur)
    }

    #[inline]
    fn internalize_arg<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, arg: Ref<'_, LcnfArg>) -> R<Option<Obj<LcnfArg>>> {
        match arg.view() {
            LcnfArgView::Erased => Ok(Some(Obj::<LcnfArg>::erased())),
            LcnfArgView::Fvar(v) => match self.lookup_subst(v.fvar_id()) {
                Some(a) => Ok(Some(a.to_owned())),
                None => Ok(Some(arg.to_owned())),
            },
            LcnfArgView::Type(v) => match self.internalize_expr(rt, v.expr())? {
                Some(e) => {
                    if e.borrow().same(v.expr()) {
                        Ok(Some(arg.to_owned()))
                    } else {
                        Ok(Some(Obj::<LcnfArg>::type_(e)))
                    }
                }
                None => Ok(None),
            },
        }
    }

    #[inline]
    fn internalize_args<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, args: Ref<'_, Array<LcnfArg>>) -> R<Option<Obj<Array<LcnfArg>>>> {
        let mut out = Vec::with_capacity(args.len());
        for a in args.iter() {
            let Some(na) = self.internalize_arg(rt, a)? else { return Ok(None); };
            out.push(na);
        }
        Ok(Some(Obj::array_of(out.into_iter())))
    }

    fn internalize_let_value<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, LcnfLetValue>) -> R<Option<Obj<LcnfLetValue>>> {
        Ok(Some(match e.view() {
            LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => e.to_owned(),
            LcnfLetValueView::Proj(x) => match self.norm_fvar(x.struct_()) {
                Some(fv) => Obj::<LcnfLetValue>::proj(x.type_name().to_owned(), x.idx().to_owned(), fv),
                None => Obj::<LcnfLetValue>::erased(),
            },
            LcnfLetValueView::Oproj(x) => match self.norm_fvar(x.var()) {
                Some(fv) => Obj::<LcnfLetValue>::oproj(x.i().to_owned(), fv),
                None => Obj::<LcnfLetValue>::erased(),
            },
            LcnfLetValueView::Uproj(x) => match self.norm_fvar(x.var()) {
                Some(fv) => Obj::<LcnfLetValue>::uproj(x.i().to_owned(), fv),
                None => Obj::<LcnfLetValue>::erased(),
            },
            LcnfLetValueView::Sproj(x) => match self.norm_fvar(x.var()) {
                Some(fv) => Obj::<LcnfLetValue>::sproj(x.n().to_owned(), x.offset().to_owned(), fv),
                None => Obj::<LcnfLetValue>::erased(),
            },
            LcnfLetValueView::Const(x) => {
                let us = if let Some((ps, us)) = self.level_subst {
                    super::terms::levels::instantiate_level_list(rt, x.us(), ps, us)?
                } else {
                    x.us().to_owned()
                };
                let Some(args) = self.internalize_args(rt, x.args())? else { return Ok(None); };
                Obj::<LcnfLetValue>::const_(x.decl_name().to_owned(), us, args)
            }
            LcnfLetValueView::Fap(x) => {
                let Some(args) = self.internalize_args(rt, x.args())? else { return Ok(None); };
                Obj::<LcnfLetValue>::fap(x.fn_().to_owned(), args)
            }
            LcnfLetValueView::Pap(x) => {
                let Some(args) = self.internalize_args(rt, x.args())? else { return Ok(None); };
                Obj::<LcnfLetValue>::pap(x.fn_().to_owned(), args)
            }
            LcnfLetValueView::Ctor(x) => {
                let Some(args) = self.internalize_args(rt, x.args())? else { return Ok(None); };
                Obj::<LcnfLetValue>::ctor_(x.i().to_owned(), args)
            }
            LcnfLetValueView::Fvar(x) => match self.norm_fvar(x.fvar_id()) {
                Some(fv) => {
                    let Some(args) = self.internalize_args(rt, x.args())? else { return Ok(None); };
                    Obj::<LcnfLetValue>::fvar(fv, args)
                }
                None => Obj::<LcnfLetValue>::erased(),
            },
            LcnfLetValueView::Reset(x) => match self.norm_fvar(x.var()) {
                Some(fv) => Obj::<LcnfLetValue>::reset(x.n().to_owned(), fv),
                None => Obj::<LcnfLetValue>::erased(),
            },
            LcnfLetValueView::Reuse(x) => match self.norm_fvar(x.var()) {
                Some(fv) => {
                    let Some(args) = self.internalize_args(rt, x.args())? else { return Ok(None); };
                    Obj::<LcnfLetValue>::reuse(fv, x.i().to_owned(), x.update_header(), args)
                }
                None => Obj::<LcnfLetValue>::erased(),
            },
            LcnfLetValueView::Unbox(x) => match self.norm_fvar(x.fvar_id()) {
                Some(fv) => Obj::<LcnfLetValue>::unbox_(fv),
                None => Obj::<LcnfLetValue>::erased(),
            },
            LcnfLetValueView::Box(x) => match self.norm_fvar(x.fvar_id()) {
                Some(fv) => Obj::<LcnfLetValue>::box_(x.ty().to_owned(), fv),
                None => Obj::<LcnfLetValue>::erased(),
            },
            LcnfLetValueView::IsShared(x) => match self.norm_fvar(x.fvar_id()) {
                Some(fv) => Obj::<LcnfLetValue>::is_shared_(fv),
                None => Obj::<LcnfLetValue>::erased(),
            },
        }))
    }

    fn internalize_param<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, p: Ref<'_, LcnfParam>) -> R<Option<Obj<LcnfParam>>> {
        let Some(binder_name) = self.refresh_binder_name(p.binder_name()) else { return Ok(None); };
        let Some(ty) = self.internalize_expr(rt, p.type_())? else { return Ok(None); };
        let Some((fvar_id, idx_h)) = self.mk_new_fvar_id(p.fvar_id()) else { return Ok(None); };
        let np = Obj::<LcnfParam>::new(fvar_id.clone(), binder_name, ty, p.borrow());
        if self.track_lctx || self.pu == 0 {
            let pos = self.new_params.len();
            let nh = lean_rt::name::hash(fvar_id.borrow());
            self.new_params.push((idx_h, fvar_id, np.clone()));
            let nps = &self.new_params;
            self.new_param_by_name.insert_unique(nh, pos, |&j| lean_rt::name::hash(nps[j].1.borrow()));
        }
        Ok(Some(np))
    }

    fn internalize_let_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, d: Ref<'_, LcnfLetDecl>) -> R<Option<Obj<LcnfLetDecl>>> {
        let Some(binder_name) = self.refresh_binder_name(d.binder_name()) else { return Ok(None); };
        let Some(ty) = self.internalize_expr(rt, d.type_())? else { return Ok(None); };
        let Some(val) = self.internalize_let_value(rt, d.value())? else { return Ok(None); };
        let Some((fvar_id, idx_h)) = self.mk_new_fvar_id(d.fvar_id()) else { return Ok(None); };
        let nd = Obj::<LcnfLetDecl>::new(fvar_id.clone(), binder_name, ty, val);
        if self.track_lctx { self.new_lets.push((idx_h, fvar_id, nd.clone())); }
        Ok(Some(nd))
    }

    fn internalize_fun_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, d: Ref<'_, LcnfFunDecl>) -> R<Option<Obj<LcnfFunDecl>>> {
        let Some(ty) = self.internalize_expr(rt, d.type_())? else { return Ok(None); };
        let Some(binder_name) = self.refresh_binder_name(d.binder_name()) else { return Ok(None); };
        let mut params = Vec::with_capacity(d.params().len());
        for p in d.params().iter() {
            let Some(np) = self.internalize_param(rt, p)? else { return Ok(None); };
            params.push(np);
        }
        let Some(value) = self.internalize_code(rt, d.value())? else { return Ok(None); };
        let Some((fvar_id, idx_h)) = self.mk_new_fvar_id(d.fvar_id()) else { return Ok(None); };
        let nd = Obj::<LcnfFunDecl>::new(fvar_id.clone(), binder_name, Obj::array_of(params.into_iter()), ty, value);
        if self.track_lctx { self.new_funs.push((idx_h, fvar_id, nd.clone())); }
        Ok(Some(nd))
    }

    fn internalize_code<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, mut cur: Ref<'_, LcnfCode>) -> R<Option<Obj<LcnfCode>>> {
        let mut prefix: Vec<LinearPrefix> = Vec::new();
        let mut tail = loop {
            match cur.view() {
                LcnfCodeView::Let(x) => {
                    let Some(nd) = self.internalize_let_decl(rt, x.decl())? else { return Ok(None); };
                    prefix.push(LinearPrefix::Let(nd));
                    cur = x.k();
                }
                LcnfCodeView::Fun(x) => {
                    let Some(nd) = self.internalize_fun_decl(rt, x.decl())? else { return Ok(None); };
                    prefix.push(LinearPrefix::Fun(nd));
                    cur = x.k();
                }
                LcnfCodeView::Jp(x) => {
                    let Some(nd) = self.internalize_fun_decl(rt, x.decl())? else { return Ok(None); };
                    prefix.push(LinearPrefix::Jp(nd));
                    cur = x.k();
                }
                LcnfCodeView::Return(x) => {
                    let Some(fv) = self.norm_fvar(x.fvar_id()) else {
                        let Some(erased) = self.mk_return_erased(rt)? else { return Ok(None); };
                        break erased;
                    };
                    break Obj::<LcnfCode>::return_(fv);
                }
                LcnfCodeView::Jmp(x) => {
                    let Some(fv) = self.norm_fvar(x.fvar_id()) else {
                        let Some(erased) = self.mk_return_erased(rt)? else { return Ok(None); };
                        break erased;
                    };
                    let Some(args) = self.internalize_args(rt, x.args())? else { return Ok(None); };
                    break Obj::<LcnfCode>::jmp(fv, args);
                }
                LcnfCodeView::Unreach(x) => {
                    let Some(ty) = self.internalize_expr(rt, x.type_())? else { return Ok(None); };
                    break Obj::<LcnfCode>::unreach(ty);
                }
                LcnfCodeView::Cases(x) => {
                    let c = x.cases();
                    let Some(discr) = self.norm_fvar(c.discr()) else {
                        let Some(erased) = self.mk_return_erased(rt)? else { return Ok(None); };
                        break erased;
                    };
                    let Some(result_ty) = self.internalize_expr(rt, c.result_type())? else { return Ok(None); };
                    let mut alts = Vec::with_capacity(c.alts().len());
                    for alt in c.alts().iter() {
                        let na = match alt.view() {
                            LcnfAltView::Alt(a) => {
                                let mut ps = Vec::with_capacity(a.params().len());
                                for p in a.params().iter() {
                                    let Some(np) = self.internalize_param(rt, p)? else { return Ok(None); };
                                    ps.push(np);
                                }
                                let Some(nk) = self.internalize_code(rt, a.code())? else { return Ok(None); };
                                Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), Obj::array_of(ps.into_iter()), nk)
                            }
                            LcnfAltView::Default(a) => {
                                let Some(nk) = self.internalize_code(rt, a.code())? else { return Ok(None); };
                                Obj::<LcnfAlt>::default(nk)
                            }
                            LcnfAltView::CtorAlt(a) => {
                                let Some(nk) = self.internalize_code(rt, a.code())? else { return Ok(None); };
                                Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk)
                            }
                        };
                        alts.push(na);
                    }
                    break Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        c.type_name().to_owned(),
                        result_ty,
                        discr,
                        Obj::array_of(alts.into_iter()),
                    ));
                }
                LcnfCodeView::Sset(x) => {
                    let Some(fv) = self.norm_fvar(x.fvar_id()) else {
                        let Some(erased) = self.mk_return_erased(rt)? else { return Ok(None); };
                        break erased;
                    };
                    let Some(y) = self.norm_fvar(x.y()) else {
                        let Some(erased) = self.mk_return_erased(rt)? else { return Ok(None); };
                        break erased;
                    };
                    let Some(ty) = self.internalize_expr(rt, x.ty())? else { return Ok(None); };
                    prefix.push(LinearPrefix::Sset(fv, x.i().to_owned(), x.offset().to_owned(), y, ty));
                    cur = x.k();
                }
                LcnfCodeView::Uset(x) => {
                    let Some(fv) = self.norm_fvar(x.fvar_id()) else {
                        let Some(erased) = self.mk_return_erased(rt)? else { return Ok(None); };
                        break erased;
                    };
                    let Some(y) = self.norm_fvar(x.y()) else {
                        let Some(erased) = self.mk_return_erased(rt)? else { return Ok(None); };
                        break erased;
                    };
                    prefix.push(LinearPrefix::Uset(fv, x.i().to_owned(), y));
                    cur = x.k();
                }
                LcnfCodeView::Oset(x) => {
                    let Some(fv) = self.norm_fvar(x.fvar_id()) else {
                        let Some(erased) = self.mk_return_erased(rt)? else { return Ok(None); };
                        break erased;
                    };
                    let Some(y) = self.internalize_arg(rt, x.y())? else { return Ok(None); };
                    prefix.push(LinearPrefix::Oset(fv, x.i().to_owned(), y));
                    cur = x.k();
                }
                LcnfCodeView::SetTag(x) => {
                    let Some(fv) = self.norm_fvar(x.fvar_id()) else {
                        let Some(erased) = self.mk_return_erased(rt)? else { return Ok(None); };
                        break erased;
                    };
                    prefix.push(LinearPrefix::SetTag(fv, x.cidx().to_owned()));
                    cur = x.k();
                }
                LcnfCodeView::Inc(x) => {
                    let Some(fv) = self.norm_fvar(x.fvar_id()) else {
                        let Some(erased) = self.mk_return_erased(rt)? else { return Ok(None); };
                        break erased;
                    };
                    prefix.push(LinearPrefix::Inc(fv, x.n().to_owned(), x.check(), x.persistent()));
                    cur = x.k();
                }
                LcnfCodeView::Dec(x) => {
                    let Some(fv) = self.norm_fvar(x.fvar_id()) else {
                        let Some(erased) = self.mk_return_erased(rt)? else { return Ok(None); };
                        break erased;
                    };
                    prefix.push(LinearPrefix::Dec(fv, x.n().to_owned(), x.check(), x.persistent(), x.objs().to_owned()));
                    cur = x.k();
                }
                LcnfCodeView::Del(x) => {
                    let Some(fv) = self.norm_fvar(x.fvar_id()) else {
                        let Some(erased) = self.mk_return_erased(rt)? else { return Ok(None); };
                        break erased;
                    };
                    prefix.push(LinearPrefix::Del(fv));
                    cur = x.k();
                }
            }
        };
        for item in prefix.into_iter().rev() {
            tail = match item {
                LinearPrefix::Let(d) => Obj::<LcnfCode>::let_(d, tail),
                LinearPrefix::Fun(d) => Obj::<LcnfCode>::fun(d, tail),
                LinearPrefix::Jp(d) => Obj::<LcnfCode>::jp(d, tail),
                LinearPrefix::Oset(fv, i, y) => Obj::<LcnfCode>::oset(fv, i, y, tail),
                LinearPrefix::Uset(fv, i, y) => Obj::<LcnfCode>::uset(fv, i, y, tail),
                LinearPrefix::Sset(fv, i, off, y, ty) => Obj::<LcnfCode>::sset(fv, i, off, y, ty, tail),
                LinearPrefix::SetTag(fv, cidx) => Obj::<LcnfCode>::set_tag(fv, cidx, tail),
                LinearPrefix::Inc(fv, n, chk, per) => (Obj::<LcnfCode>::inc)(fv, n, chk, per, tail),
                LinearPrefix::Dec(fv, n, chk, per, objs) => (Obj::<LcnfCode>::dec)(fv, n, chk, per, objs, tail),
                LinearPrefix::Del(fv) => Obj::<LcnfCode>::del(fv, tail),
            };
        }
        Ok(Some(tail))
    }

    fn internalize_code_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, decl: Ref<'_, LcnfCodeDecl>) -> R<Option<Obj<LcnfCodeDecl>>> {
        Ok(Some(match decl.view() {
            LcnfCodeDeclView::Let(x) => {
                let Some(nd) = self.internalize_let_decl(rt, x.decl())? else { return Ok(None); };
                Obj::<LcnfCodeDecl>::let_(nd)
            }
            LcnfCodeDeclView::Fun(x) => {
                let Some(nd) = self.internalize_fun_decl(rt, x.decl())? else { return Ok(None); };
                Obj::<LcnfCodeDecl>::fun(nd)
            }
            LcnfCodeDeclView::Jp(x) => {
                let Some(nd) = self.internalize_fun_decl(rt, x.decl())? else { return Ok(None); };
                Obj::<LcnfCodeDecl>::jp(nd)
            }
            LcnfCodeDeclView::Oset(x) => {
                let Some(fv) = self.norm_fvar(x.fvar_id()) else { return Ok(None); };
                let Some(y) = self.internalize_arg(rt, x.y())? else { return Ok(None); };
                Obj::<LcnfCodeDecl>::oset(fv, x.i().to_owned(), y)
            }
            LcnfCodeDeclView::Uset(x) => {
                let Some(fv) = self.norm_fvar(x.fvar_id()) else { return Ok(None); };
                let Some(y) = self.norm_fvar(x.y()) else { return Ok(None); };
                Obj::<LcnfCodeDecl>::uset(fv, x.i().to_owned(), y)
            }
            LcnfCodeDeclView::Sset(x) => {
                let Some(fv) = self.norm_fvar(x.fvar_id()) else { return Ok(None); };
                let Some(y) = self.norm_fvar(x.y()) else { return Ok(None); };
                let Some(ty) = self.internalize_expr(rt, x.ty())? else { return Ok(None); };
                Obj::<LcnfCodeDecl>::sset(fv, x.i().to_owned(), x.offset().to_owned(), y, ty)
            }
            LcnfCodeDeclView::SetTag(x) => {
                let Some(fv) = self.norm_fvar(x.fvar_id()) else { return Ok(None); };
                Obj::<LcnfCodeDecl>::set_tag(fv, x.cidx().to_owned())
            }
            LcnfCodeDeclView::Inc(x) => {
                let Some(fv) = self.norm_fvar(x.fvar_id()) else { return Ok(None); };
                (Obj::<LcnfCodeDecl>::inc)(fv, x.n().to_owned(), x.check(), x.persistent())
            }
            LcnfCodeDeclView::Dec(x) => {
                let Some(fv) = self.norm_fvar(x.fvar_id()) else { return Ok(None); };
                (Obj::<LcnfCodeDecl>::dec)(fv, x.n().to_owned(), x.check(), x.persistent(), x.objs().to_owned())
            }
            LcnfCodeDeclView::Del(x) => {
                let Some(fv) = self.norm_fvar(x.fvar_id()) else { return Ok(None); };
                Obj::<LcnfCodeDecl>::del(fv)
            }
        }))
    }
}

fn commit_internalize_states<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    pu: u8,
    ngen_idx: u64,
    next_idx: u64,
    new_params: Vec<(usize, Obj<FVarId>, Obj<LcnfParam>)>,
    new_lets: Vec<(usize, Obj<FVarId>, Obj<LcnfLetDecl>)>,
    new_funs: Vec<(usize, Obj<FVarId>, Obj<LcnfFunDecl>)>,
    c_st: Ref<'_, StRef<CompilerMState>>,
    core_st: Ref<'_, StRef<CoreState>>,
) -> R<()> {
    core_st.modify(rt, |st| {
        let mut sm = st.into_mut();
        sm.update_ngen(|ng| {
            let mut nm = ng.into_mut();
            nm.set_idx(Obj::of_u64(ngen_idx));
            nm.into_obj()
        });
        (sm.into_obj(), ())
    })?;
    c_st.modify(rt, |st| {
        let mut sm = st.into_mut();
        sm.set_next_idx(Obj::of_u64(next_idx));
        if !new_params.is_empty() || !new_lets.is_empty() || !new_funs.is_empty() {
            sm.update_lctx(|lctx| {
                let mut lm = lctx.into_mut();
                if pu == 0 {
                    if !new_params.is_empty() { lm.update_params_pure(|m| bulk_insert_fresh_fvar_map(m, new_params)); }
                    if !new_lets.is_empty() { lm.update_let_decls_pure(|m| bulk_insert_fresh_fvar_map(m, new_lets)); }
                    if !new_funs.is_empty() { lm.update_fun_decls_pure(|m| bulk_insert_fresh_fvar_map(m, new_funs)); }
                } else {
                    if !new_params.is_empty() { lm.update_params_impure(|m| bulk_insert_fresh_fvar_map(m, new_params)); }
                    if !new_lets.is_empty() { lm.update_let_decls_impure(|m| bulk_insert_fresh_fvar_map(m, new_lets)); }
                    if !new_funs.is_empty() { lm.update_fun_decls_impure(|m| bulk_insert_fresh_fvar_map(m, new_funs)); }
                }
                lm.into_obj()
            });
        }
        (sm.into_obj(), ())
    })?;
    Ok(())
}

fn run_internalize_with_ref<C: Core, T>(
    rt: &mut Rt<MetaHost<C>>,
    pu: u8,
    unique_idents: bool,
    subst_ref: Ref<'_, StRef<HashMapRaw<FVarId, LcnfArg>>>,
    c_st: Ref<'_, StRef<CompilerMState>>,
    core_st: Ref<'_, StRef<CoreState>>,
    walk: impl FnOnce(&mut Internalizer<'_>, &mut Rt<MetaHost<C>>) -> R<Option<T>>,
) -> R<Option<T>> {
    let Some((ngen_prefix, ngen_idx)) = core_st.with_value(rt, |st| {
        let ng = st.ngen();
        Some((ng.name_prefix().to_owned(), ng.idx().to_machine::<u64>()?))
    }) else {
        return Ok(None);
    };
    let Some(next_idx) = c_st.with_value(rt, |st| st.next_idx().to_machine::<u64>()) else {
        return Ok(None);
    };
    let old_subst_obj = subst_ref.get_owned();
    let Some(old_subst_size) = old_subst_obj.borrow().size().to_machine::<usize>() else {
        return Ok(None);
    };
    let old_cap = old_subst_obj.borrow().buckets().len();
    if old_cap == 0 || !old_cap.is_power_of_two() {
        return Ok(None);
    }
    let old_params_obj = (pu == 0).then(|| c_st.with_value(rt, |st| st.lctx().params_pure().to_owned()));
    let (res, ngen_idx, next_idx, new_subst, subst_by_name, new_params, new_lets, new_funs) = {
        let mut intr = Internalizer {
            pu,
            unique_idents,
            track_lctx: true,
            ngen_prefix,
            ngen_idx,
            next_idx,
            old_subst: Some(old_subst_obj.borrow()),
            old_subst_size,
            old_params: old_params_obj.as_ref().map(|o| o.borrow()),
            level_subst: None,
            new_subst: Vec::new(),
            subst_by_name: HashTable::new(),
            new_params: Vec::new(),
            new_param_by_name: HashTable::new(),
            new_lets: Vec::new(),
            new_funs: Vec::new(),
            any_expr: None,
            erased_expr: None,
        };
        let res = walk(&mut intr, rt)?;
        (res, intr.ngen_idx, intr.next_idx, intr.new_subst, intr.subst_by_name, intr.new_params, intr.new_lets, intr.new_funs)
    };
    drop(old_params_obj);
    drop(old_subst_obj);
    let Some(val) = res else {
        return Ok(None);
    };
    if !new_subst.is_empty() {
        subst_ref.modify(rt, |m| (bulk_upsert_subst(m, new_subst, &subst_by_name), ()))?;
    }
    commit_internalize_states(rt, pu, ngen_idx, next_idx, new_params, new_lets, new_funs, c_st, core_st)?;
    Ok(Some(val))
}

lean_rt::prim! {
    /// `Lean.Compiler.LCNF.Code.internalize`: discards the temporary `FVarSubst` after walking `code`.
    fn lcnf_code_internalize[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCodeInternalize => (pu, code, subst, unique_idents, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfCode>> {
        let subst_typed: Option<Obj<HashMapRaw<FVarId, LcnfArg>>> = subst.borrow().erase().downcast::<HashMapRaw<FVarId, LcnfArg>>().ok().map(|r| r.to_owned());
        if let Some(subst_obj) = subst_typed
            && let Some(old_subst_size) = subst_obj.borrow().size().to_machine::<usize>()
            && subst_obj.borrow().buckets().len().is_power_of_two()
            && subst_obj.borrow().buckets().len() > 0
            && let Some((ngen_prefix, ngen_idx)) = core_st.with_value(rt, |st| Some((st.ngen().name_prefix().to_owned(), st.ngen().idx().to_machine::<u64>()?)))
            && let Some(next_idx) = c_st.with_value(rt, |st| st.next_idx().to_machine::<u64>())
        {
            let old_params_obj = (pu == 0).then(|| c_st.with_value(rt, |st| st.lctx().params_pure().to_owned()));
            let (res, ngen_idx, next_idx, new_params, new_lets, new_funs) = {
                let mut intr = Internalizer {
                    pu,
                    unique_idents,
                    track_lctx: true,
                    ngen_prefix,
                    ngen_idx,
                    next_idx,
                    old_subst: Some(subst_obj.borrow()),
                    old_subst_size,
                    old_params: old_params_obj.as_ref().map(|o| o.borrow()),
                    level_subst: None,
                    new_subst: Vec::new(),
                    subst_by_name: HashTable::new(),
                    new_params: Vec::new(),
                    new_param_by_name: HashTable::new(),
                    new_lets: Vec::new(),
                    new_funs: Vec::new(),
                    any_expr: None,
                    erased_expr: None,
                };
                let res = intr.internalize_code(rt, code.borrow())?;
                (res, intr.ngen_idx, intr.next_idx, intr.new_params, intr.new_lets, intr.new_funs)
            };
            drop(old_params_obj);
            drop(subst_obj);
            if let Some(out) = res {
                commit_internalize_states(rt, pu, ngen_idx, next_idx, new_params, new_lets, new_funs, c_st, core_st)?;
                return Ok(Obj::<EstOut<Any, Any, LcnfCode>>::ok(out));
            }
        }
        rt.fallback_fn((pu, code, subst, unique_idents, c_ctx, c_st, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    /// `Lean.Compiler.LCNF.normalizeFVarIds`: rewrites all FVarIds from a fresh `NameGenerator` (`_uniq`, 1)
    /// without building or populating a throwaway `CompilerM.State` `LCtx` (`CompilerM.run` discards it).
    fn lcnf_normalize_fvar_ids[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfNormalizeFVarIds => (pu, decl, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        let mut intr = Internalizer {
            pu,
            unique_idents: false,
            track_lctx: false,
            ngen_prefix: Obj::<Name>::of_str("_uniq"),
            ngen_idx: 1,
            next_idx: 1,
            old_subst: None,
            old_subst_size: 0,
            old_params: None,
            level_subst: None,
            new_subst: Vec::new(),
            subst_by_name: HashTable::new(),
            new_params: Vec::new(),
            new_param_by_name: HashTable::new(),
            new_lets: Vec::new(),
            new_funs: Vec::new(),
            any_expr: None,
            erased_expr: None,
        };
        let res = (|| -> R<Option<(Obj<Expr>, SmallVec<[Obj<LcnfParam>; 8]>, Obj<LcnfDeclValue>)>> {
            let sig = decl.borrow().to_signature();
            let Some(new_ty) = intr.internalize_expr(rt, sig.type_())? else { return Ok(None); };
            let mut new_params: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(sig.params().len());
            for p in sig.params().iter() {
                let Some(np) = intr.internalize_param(rt, p)? else { return Ok(None); };
                new_params.push(np);
            }
            let new_val = match decl.borrow().value().view() {
                LcnfDeclValueView::Extern(_) => decl.borrow().value().to_owned(),
                LcnfDeclValueView::Code(c) => {
                    let Some(nc) = intr.internalize_code(rt, c.code())? else { return Ok(None); };
                    Obj::<LcnfDeclValue>::code(nc)
                }
            };
            Ok(Some((new_ty, new_params, new_val)))
        })()?;
        drop(intr);
        let Some((new_ty, new_params, new_val)) = res else {
            return rt.fallback_fn((pu, decl, core_ctx, core_st, w));
        };
        let mut dm = decl.into_mut();
        dm.update_to_signature(|s| {
            let mut sm = s.into_mut();
            sm.set_type(new_ty);
            sm.set_params(Obj::array_of(new_params.into_iter()));
            sm.into_obj()
        });
        dm.set_value(new_val);
        Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(dm.into_obj()))
    }
}


lean_rt::prim! {
    fn lcnf_internalize_code[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfInternalizeCode => (pu, code, unique_idents, subst_ref, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfCode>> {
        if let Some(out) = run_internalize_with_ref(rt, pu, unique_idents, subst_ref, c_st, core_st, |intr, rt| intr.internalize_code(rt, code.borrow()))? {
            return Ok(Obj::<EstOut<Any, Any, LcnfCode>>::ok(out));
        }
        rt.fallback_fn((pu, code, unique_idents, subst_ref, c_ctx, c_st, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    fn lcnf_internalize_fun_decl[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfInternalizeFunDecl => (pu, decl, unique_idents, subst_ref, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfFunDecl>> {
        if let Some(out) = run_internalize_with_ref(rt, pu, unique_idents, subst_ref, c_st, core_st, |intr, rt| intr.internalize_fun_decl(rt, decl.borrow()))? {
            return Ok(Obj::<EstOut<Any, Any, LcnfFunDecl>>::ok(out));
        }
        rt.fallback_fn((pu, decl, unique_idents, subst_ref, c_ctx, c_st, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    fn lcnf_internalize_code_decl[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfInternalizeCodeDecl => (pu, decl, unique_idents, subst_ref, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfCodeDecl>> {
        if let Some(out) = run_internalize_with_ref(rt, pu, unique_idents, subst_ref, c_st, core_st, |intr, rt| intr.internalize_code_decl(rt, decl.borrow()))? {
            return Ok(Obj::<EstOut<Any, Any, LcnfCodeDecl>>::ok(out));
        }
        rt.fallback_fn((pu, decl, unique_idents, subst_ref, c_ctx, c_st, core_ctx, core_st, w))
    }
}


// ---------------------------------------------------------------------------
// Shared LocalFVarSet, LeanOrderFVarMap, and bulk LCtx erase/upsert helpers
// ---------------------------------------------------------------------------

pub(super) struct LocalFVarSet {
    table: HashTable<(u64, Obj<FVarId>)>,
}

impl LocalFVarSet {
    #[inline]
    fn new() -> Self {
        Self { table: HashTable::new() }
    }

    #[inline]
    fn contains(&self, id: Ref<'_, FVarId>) -> bool {
        let h = lean_rt::name::hash(id);
        self.table.find(h, |e| e.0 == h && lean_rt::name::eq(e.1.borrow(), id)).is_some()
    }

    #[inline]
    fn insert(&mut self, id: Ref<'_, FVarId>) -> bool {
        let h = lean_rt::name::hash(id);
        if self.table.find(h, |e| e.0 == h && lean_rt::name::eq(e.1.borrow(), id)).is_some() {
            return false;
        }
        self.table.insert_unique(h, (h, id.to_owned()), |e| e.0);
        true
    }

    #[inline]
    fn remove(&mut self, id: Ref<'_, FVarId>) -> bool {
        let h = lean_rt::name::hash(id);
        if let Ok(entry) = self.table.find_entry(h, |e| e.0 == h && lean_rt::name::eq(e.1.borrow(), id)) {
            entry.remove();
            true
        } else {
            false
        }
    }
}

struct FVarTable<V> {
    table: HashTable<(u64, Obj<FVarId>, V)>,
}

impl<V> FVarTable<V> {
    #[inline]
    fn new() -> Self {
        Self { table: HashTable::new() }
    }

    #[inline]
    fn get(&self, id: Ref<'_, FVarId>) -> Option<&V> {
        let h = lean_rt::name::hash(id);
        self.table.find(h, |e| e.0 == h && (e.1.borrow().same(id) || lean_rt::name::eq(e.1.borrow(), id))).map(|e| &e.2)
    }

    #[inline]
    fn get_mut(&mut self, id: Ref<'_, FVarId>) -> Option<&mut V> {
        let h = lean_rt::name::hash(id);
        self.table.find_mut(h, |e| e.0 == h && (e.1.borrow().same(id) || lean_rt::name::eq(e.1.borrow(), id))).map(|e| &mut e.2)
    }

    #[inline]
    fn insert(&mut self, id: Obj<FVarId>, val: V) {
        let h = lean_rt::name::hash(id.borrow());
        if let Some(e) = self.table.find_mut(h, |e| e.0 == h && (e.1.borrow().same(id.borrow()) || lean_rt::name::eq(e.1.borrow(), id.borrow()))) {
            e.2 = val;
        } else {
            self.table.insert_unique(h, (h, id, val), |e| e.0);
        }
    }
}

/// Replicates Lean's `Std.HashMap FVarId V` exact bucket layout so `.toArray` produces the exact
/// same element order as stock Lean without allocating Lean `AssocList` / `Array` objects.
struct LeanOrderFVarMap<V> {
    size: usize,
    buckets: Vec<SmallVec<[(usize, Obj<FVarId>, V); 1]>>,
}

impl<V> LeanOrderFVarMap<V> {
    #[inline]
    fn new() -> Self {
        Self { size: 0, buckets: Vec::new() }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.size == 0
    }

    #[inline]
    fn get(&self, id: Ref<'_, FVarId>) -> Option<&V> {
        if self.size == 0 {
            return None;
        }
        let idx_h = fvar_hash_index(id);
        let mask = self.buckets.len() - 1;
        for (_, k, v) in self.buckets[idx_h & mask].iter().rev() {
            if lean_rt::name::eq(k.borrow(), id) {
                return Some(v);
            }
        }
        None
    }

    #[inline]
    fn contains(&self, id: Ref<'_, FVarId>) -> bool {
        self.get(id).is_some()
    }

    fn insert(&mut self, id: Obj<FVarId>, val: V) {
        if self.buckets.is_empty() {
            self.buckets = (0..16).map(|_| SmallVec::new()).collect();
        }
        let idx_h = fvar_hash_index(id.borrow());
        let mask = self.buckets.len() - 1;
        let b = &mut self.buckets[idx_h & mask];
        for (_, k, v) in b.iter_mut().rev() {
            if lean_rt::name::eq(k.borrow(), id.borrow()) {
                *v = val;
                return;
            }
        }
        b.push((idx_h, id, val));
        self.size += 1;
        if (self.size * 4) / 3 > self.buckets.len() {
            let new_cap = self.buckets.len() * 2;
            let new_mask = new_cap - 1;
            let mut new_buckets: Vec<SmallVec<[(usize, Obj<FVarId>, V); 1]>> =
                (0..new_cap).map(|_| SmallVec::new()).collect();
            let old = std::mem::replace(&mut self.buckets, Vec::new());
            for mut bucket in old {
                while let Some((h, k, v)) = bucket.pop() {
                    new_buckets[h & new_mask].push((h, k, v));
                }
            }
            self.buckets = new_buckets;
        }
    }

    fn iter_lean_order(&self) -> impl Iterator<Item = (&Obj<FVarId>, &V)> {
        self.buckets.iter().flat_map(|b| b.iter().rev().map(|(_, k, v)| (k, v)))
    }
}

fn assoc_erase_fvar<V>(
    list: Obj<AssocList<FVarId, V>>,
    key: Ref<'_, FVarId>,
    removed: &mut bool,
) -> Obj<AssocList<FVarId, V>> {
    match list.into_mut() {
        AssocListMut::Nil => Obj::<AssocList<FVarId, V>>::nil(),
        AssocListMut::Cons(mut c) => {
            let matched = match c.get().view() {
                AssocListView::Cons(v) => lean_rt::name::eq(v.key(), key),
                AssocListView::Nil => false,
            };
            if matched {
                *removed = true;
                c.replace_tail(Obj::<AssocList<FVarId, V>>::nil())
            } else {
                c.update_tail(|t| assoc_erase_fvar(t, key, removed));
                c.into_obj()
            }
        }
    }
}

fn bulk_erase_fvar_map<V>(
    map: Obj<HashMapRaw<FVarId, V>>,
    keys: &[Obj<FVarId>],
) -> Obj<HashMapRaw<FVarId, V>> {
    if keys.is_empty() {
        return map;
    }
    let old_size = map.borrow().size().to_machine::<usize>().unwrap();
    let old_cap = map.borrow().buckets().len();
    if old_size == 0 || old_cap == 0 {
        return map;
    }
    let mask = old_cap - 1;
    let mut m = map.into_mut();
    let mut removed_count = 0usize;
    m.update_buckets(|mut buckets| {
        let slice = buckets.make_mut();
        for key in keys {
            let idx = fvar_hash_index(key.borrow()) & mask;
            let mut removed = false;
            let slot = &mut slice[idx];
            let cur = std::mem::replace(slot, Obj::<AssocList<FVarId, V>>::nil());
            *slot = assoc_erase_fvar(cur, key.borrow(), &mut removed);
            if removed {
                removed_count += 1;
            }
        }
        buckets
    });
    if removed_count > 0 {
        m.set_size(Obj::small(old_size.saturating_sub(removed_count)));
    }
    m.into_obj()
}

fn assoc_set_value<V>(
    list: Obj<AssocList<FVarId, V>>,
    key: Ref<'_, FVarId>,
    val: Obj<V>,
) -> Obj<AssocList<FVarId, V>> {
    match list.into_mut() {
        AssocListMut::Nil => Obj::<AssocList<FVarId, V>>::nil(),
        AssocListMut::Cons(mut c) => {
            let matched = match c.get().view() {
                AssocListView::Cons(v) => lean_rt::name::eq(v.key(), key),
                AssocListView::Nil => false,
            };
            if matched {
                c.set_value(val);
            } else {
                c.update_tail(|t| assoc_set_value(t, key, val));
            }
            c.into_obj()
        }
    }
}

fn bulk_upsert_fvar_map<V>(
    map: Obj<HashMapRaw<FVarId, V>>,
    items: Vec<(usize, Obj<FVarId>, Obj<V>)>,
) -> Obj<HashMapRaw<FVarId, V>> {
    if items.is_empty() {
        return map;
    }
    let mut dedup: Vec<(u64, usize, Obj<FVarId>, Obj<V>)> = Vec::with_capacity(items.len());
    let mut by_name: HashTable<usize> = HashTable::with_capacity(items.len());
    for (idx_h, key, val) in items {
        let nh = lean_rt::name::hash(key.borrow());
        if let Some(&pos) = by_name.find(nh, |&p| dedup[p].0 == nh && lean_rt::name::eq(dedup[p].2.borrow(), key.borrow())) {
            dedup[pos].3 = val;
        } else {
            let pos = dedup.len();
            dedup.push((nh, idx_h, key, val));
            by_name.insert_unique(nh, pos, |&p| dedup[p].0);
        }
    }
    let old_size = map.borrow().size().to_machine::<usize>().unwrap();
    let old_cap = map.borrow().buckets().len();
    let mut existed: SmallVec<[bool; 32]> = SmallVec::with_capacity(dedup.len());
    let mut added = 0usize;
    if old_size > 0 {
        let old_ref = map.borrow();
        for (_, idx_h, k, _) in &dedup {
            let ex = fvar_hashmap_find_hashed(old_ref, k.borrow(), *idx_h).is_some();
            existed.push(ex);
            if !ex {
                added += 1;
            }
        }
    } else {
        existed.resize(dedup.len(), false);
        added = dedup.len();
    }
    let new_size = old_size + added;
    let needed = new_size * 4 / 3;
    let mut cap = old_cap.max(8);
    while needed > cap {
        cap *= 2;
    }
    if cap == old_cap && old_cap > 0 {
        let mask = old_cap - 1;
        let mut m = map.into_mut();
        m.set_size(Obj::small(new_size));
        m.update_buckets(|mut buckets| {
            let slice = buckets.make_mut();
            for ((_, idx_h, key, val), ex) in dedup.into_iter().zip(existed) {
                let slot = &mut slice[idx_h & mask];
                let cur = std::mem::replace(slot, Obj::<AssocList<FVarId, V>>::nil());
                *slot = if ex {
                    assoc_set_value(cur, key.borrow(), val)
                } else {
                    Obj::<AssocList<FVarId, V>>::cons(key, val, cur)
                };
            }
            buckets
        });
        return m.into_obj();
    }
    let mask = cap - 1;
    let mut buckets: Vec<Obj<AssocList<FVarId, V>>> = (0..cap).map(|_| Obj::<AssocList<FVarId, V>>::nil()).collect();
    if old_size > 0 {
        let old_ref = map.borrow();
        let old_buckets = old_ref.buckets();
        for i in 0..old_buckets.len() {
            let mut list = old_buckets.get(i).unwrap();
            while let AssocListView::Cons(c) = list.view() {
                let k = c.key();
                let nh = lean_rt::name::hash(k);
                let overridden = by_name
                    .find(nh, |&p| dedup[p].0 == nh && lean_rt::name::eq(dedup[p].2.borrow(), k))
                    .is_some();
                if !overridden {
                    let idx = fvar_hash_index(k) & mask;
                    let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, V>>::nil());
                    buckets[idx] = Obj::<AssocList<FVarId, V>>::cons(k.to_owned(), c.value().to_owned(), tail);
                }
                list = c.tail();
            }
        }
    }
    drop(map);
    for (_, idx_h, key, val) in dedup {
        let idx = idx_h & mask;
        let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, V>>::nil());
        buckets[idx] = Obj::<AssocList<FVarId, V>>::cons(key, val, tail);
    }
    Obj::<HashMapRaw<FVarId, V>>::new(Obj::small(new_size), Obj::array_of(buckets.into_iter()))
}

#[derive(Default)]
struct LCtxEraseBatch {
    params: Vec<Obj<FVarId>>,
    lets: Vec<Obj<FVarId>>,
    funs: Vec<Obj<FVarId>>,
}

impl LCtxEraseBatch {
    #[inline]
    fn is_empty(&self) -> bool {
        self.params.is_empty() && self.lets.is_empty() && self.funs.is_empty()
    }

    fn erase_fun_decl(&mut self, decl: Ref<'_, LcnfFunDecl>) {
        self.funs.push(decl.fvar_id().to_owned());
        let ps = decl.params();
        for i in 0..ps.len() {
            self.params.push(ps.get(i).unwrap().fvar_id().to_owned());
        }
        self.erase_code(decl.value());
    }

    fn erase_code(&mut self, root: Ref<'_, LcnfCode>) {
        let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
        stack.push(root);
        while let Some(code) = stack.pop() {
            match code.view() {
                LcnfCodeView::Let(c) => {
                    self.lets.push(c.decl().fvar_id().to_owned());
                    stack.push(c.k());
                }
                LcnfCodeView::Fun(c) => {
                    let fd = c.decl();
                    self.funs.push(fd.fvar_id().to_owned());
                    let ps = fd.params();
                    for i in 0..ps.len() {
                        self.params.push(ps.get(i).unwrap().fvar_id().to_owned());
                    }
                    stack.push(c.k());
                    stack.push(fd.value());
                }
                LcnfCodeView::Jp(c) => {
                    let fd = c.decl();
                    self.funs.push(fd.fvar_id().to_owned());
                    let ps = fd.params();
                    for i in 0..ps.len() {
                        self.params.push(ps.get(i).unwrap().fvar_id().to_owned());
                    }
                    stack.push(c.k());
                    stack.push(fd.value());
                }
                LcnfCodeView::Cases(c) => {
                    let alts = c.cases().alts();
                    for i in 0..alts.len() {
                        match alts.get(i).unwrap().view() {
                            LcnfAltView::Default(a) => stack.push(a.code()),
                            LcnfAltView::Alt(a) => {
                                let ps = a.params();
                                for j in 0..ps.len() {
                                    self.params.push(ps.get(j).unwrap().fvar_id().to_owned());
                                }
                                stack.push(a.code());
                            }
                            LcnfAltView::CtorAlt(a) => stack.push(a.code()),
                        }
                    }
                }
                LcnfCodeView::Oset(c) => stack.push(c.k()),
                LcnfCodeView::Uset(c) => stack.push(c.k()),
                LcnfCodeView::Sset(c) => stack.push(c.k()),
                LcnfCodeView::Inc(c) => stack.push(c.k()),
                LcnfCodeView::Dec(c) => stack.push(c.k()),
                LcnfCodeView::Del(c) => stack.push(c.k()),
                LcnfCodeView::SetTag(c) => stack.push(c.k()),
                LcnfCodeView::Return(_) | LcnfCodeView::Jmp(_) | LcnfCodeView::Unreach(_) => {}
            }
        }
    }
}

fn apply_lctx_erase_and_upsert<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    c_st: Ref<'_, StRef<CompilerMState>>,
    pu: u8,
    erase: LCtxEraseBatch,
    upsert_params: Vec<(usize, Obj<FVarId>, Obj<LcnfParam>)>,
    upsert_lets: Vec<(usize, Obj<FVarId>, Obj<LcnfLetDecl>)>,
    upsert_funs: Vec<(usize, Obj<FVarId>, Obj<LcnfFunDecl>)>,
) -> R<()> {
    if erase.is_empty() && upsert_params.is_empty() && upsert_lets.is_empty() && upsert_funs.is_empty() {
        return Ok(());
    }
    c_st.modify(rt, |st| {
        let mut stm = st.into_mut();
        stm.update_lctx(|lctx| {
            let mut lm = lctx.into_mut();
            if pu == 0 {
                if !erase.params.is_empty() {
                    lm.update_params_pure(|m| bulk_erase_fvar_map(m, &erase.params));
                }
                if !erase.lets.is_empty() {
                    lm.update_let_decls_pure(|m| bulk_erase_fvar_map(m, &erase.lets));
                }
                if !erase.funs.is_empty() {
                    lm.update_fun_decls_pure(|m| bulk_erase_fvar_map(m, &erase.funs));
                }
                if !upsert_params.is_empty() {
                    lm.update_params_pure(|m| bulk_upsert_fvar_map(m, upsert_params));
                }
                if !upsert_lets.is_empty() {
                    lm.update_let_decls_pure(|m| bulk_upsert_fvar_map(m, upsert_lets));
                }
                if !upsert_funs.is_empty() {
                    lm.update_fun_decls_pure(|m| bulk_upsert_fvar_map(m, upsert_funs));
                }
            } else {
                if !erase.params.is_empty() {
                    lm.update_params_impure(|m| bulk_erase_fvar_map(m, &erase.params));
                }
                if !erase.lets.is_empty() {
                    lm.update_let_decls_impure(|m| bulk_erase_fvar_map(m, &erase.lets));
                }
                if !erase.funs.is_empty() {
                    lm.update_fun_decls_impure(|m| bulk_erase_fvar_map(m, &erase.funs));
                }
                if !upsert_params.is_empty() {
                    lm.update_params_impure(|m| bulk_upsert_fvar_map(m, upsert_params));
                }
                if !upsert_lets.is_empty() {
                    lm.update_let_decls_impure(|m| bulk_upsert_fvar_map(m, upsert_lets));
                }
                if !upsert_funs.is_empty() {
                    lm.update_fun_decls_impure(|m| bulk_upsert_fvar_map(m, upsert_funs));
                }
            }
            lm.into_obj()
        });
        (stm.into_obj(), ())
    })?;
    Ok(())
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.Simp.Used (single-ST.Ref batch markUsed & attachCodeDecls)
// ---------------------------------------------------------------------------

#[inline]
pub(super) fn visit_used_args(args: Ref<'_, Array<LcnfArg>>, visit: &mut impl FnMut(Ref<'_, FVarId>)) {
    for i in 0..args.len() {
        if let LcnfArgView::Fvar(f) = args.get(i).unwrap().view() {
            visit(f.fvar_id());
        }
    }
}

#[inline]
pub(super) fn visit_used_let_value(val: Ref<'_, LcnfLetValue>, visit: &mut impl FnMut(Ref<'_, FVarId>)) {
    match val.view() {
        LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => {}
        LcnfLetValueView::Proj(p) => visit(p.struct_()),
        LcnfLetValueView::Const(c) => visit_used_args(c.args(), visit),
        LcnfLetValueView::Fvar(f) => {
            visit(f.fvar_id());
            visit_used_args(f.args(), visit);
        }
        _ => {}
    }
}

pub(super) fn visit_used_code(root: Ref<'_, LcnfCode>, visit: &mut impl FnMut(Ref<'_, FVarId>)) {
    let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
    stack.push(root);
    while let Some(code) = stack.pop() {
        match code.view() {
            LcnfCodeView::Let(c) => {
                visit_used_let_value(c.decl().value(), visit);
                stack.push(c.k());
            }
            LcnfCodeView::Fun(c) => {
                stack.push(c.k());
                stack.push(c.decl().value());
            }
            LcnfCodeView::Jp(c) => {
                stack.push(c.k());
                stack.push(c.decl().value());
            }
            LcnfCodeView::Return(r) => visit(r.fvar_id()),
            LcnfCodeView::Unreach(_) => {}
            LcnfCodeView::Jmp(j) => {
                visit(j.fvar_id());
                visit_used_args(j.args(), visit);
            }
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                visit(cs.discr());
                let alts = cs.alts();
                for i in 0..alts.len() {
                    match alts.get(i).unwrap().view() {
                        LcnfAltView::Alt(a) => stack.push(a.code()),
                        LcnfAltView::CtorAlt(a) => stack.push(a.code()),
                        LcnfAltView::Default(a) => stack.push(a.code()),
                    }
                }
            }
            _ => {}
        }
    }
}

#[inline]
fn name_set_contains(mut tree: Ref<'_, TreeImpl<FVarId, Any>>, k: Ref<'_, FVarId>) -> bool {
    let kh = lean_rt::name::hash(k);
    while let TreeImplView::Inner(n) = tree.view() {
        let nk = n.k();
        if k.same(nk) {
            return true;
        }
        let ord = kh.cmp(&lean_rt::name::hash(nk))
            .then_with(|| lean_rt::name::quick_cmp_same_hash(k, nk));
        match ord {
            std::cmp::Ordering::Equal => return true,
            std::cmp::Ordering::Less => tree = n.l(),
            std::cmp::Ordering::Greater => tree = n.r(),
        }
    }
    false
}

fn collect_missing_pure_let_value(val: Ref<'_, LcnfLetValue>, used: Ref<'_, TreeImpl<FVarId, Any>>, out: &mut SmallVec<[Obj<FVarId>; 8]>) {
    visit_used_let_value(val, &mut |id| {
        if !name_set_contains(used, id) { out.push(id.to_owned()); }
    });
}

fn collect_missing_pure_code(root: Ref<'_, LcnfCode>, used: Ref<'_, TreeImpl<FVarId, Any>>, out: &mut SmallVec<[Obj<FVarId>; 8]>) {
    visit_used_code(root, &mut |id| {
        if !name_set_contains(used, id) { out.push(id.to_owned()); }
    });
}

fn insert_fvars_into_used_tree(
    mut used: Obj<TreeImpl<FVarId, Any>>,
    fvars: SmallVec<[Obj<FVarId>; 8]>,
) -> R<Obj<TreeImpl<FVarId, Any>>> {
    if fvars.len() == 1 {
        let fv = fvars.into_iter().next().unwrap();
        if !name_set_contains(used.borrow(), fv.borrow()) {
            used = name_set_insert_obj(used, fv)?;
        }
    } else if fvars.len() <= 4 {
        for fv in fvars {
            if !name_set_contains(used.borrow(), fv.borrow()) {
                used = name_set_insert_obj(used, fv)?;
            }
        }
    } else {
        let mut seen: FxHashSet<usize> = FxHashSet::default();
        for fv in fvars {
            if seen.insert(fv.borrow().addr()) && !name_set_contains(used.borrow(), fv.borrow()) {
                used = name_set_insert_obj(used, fv)?;
            }
        }
    }
    Ok(used)
}

fn flush_used_fvars<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    s_st: Ref<'_, StRef<lean_rt::views::LcnfSimpState>>,
    fvars: SmallVec<[Obj<FVarId>; 8]>,
) -> R<Obj<EstOut<Any, Any, Any>>> {
    if fvars.is_empty() {
        return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)));
    }
    let mut err: Option<lean_rt::interp::Trap> = None;
    s_st.modify(rt, |st| {
        let mut sm = st.into_mut();
        let used = sm.replace_used(Obj::<TreeImpl<FVarId, Any>>::leaf());
        match insert_fvars_into_used_tree(used, fvars) {
            Ok(updated) => sm.set_used(updated),
            Err(e) => err = Some(e),
        }
        (sm.into_obj(), ())
    })?;
    if let Some(e) = err {
        return Err(e);
    }
    Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)))
}

lean_rt::prim! {
    fn lcnf_simp_mark_used_let_value[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfSimpMarkUsedLetValue => (val, _s_ctx, s_st, _d_ctx, _c_ctx, _c_st, _core_ctx, _core_st, _w) -> Obj<EstOut<Any, Any, Any>> {
        let mut missing: SmallVec<[Obj<FVarId>; 8]> = SmallVec::new();
        s_st.with_value(rt, |st| collect_missing_pure_let_value(val.borrow(), st.used(), &mut missing));
        flush_used_fvars(rt, s_st, missing)
    }
}

lean_rt::prim! {
    fn lcnf_simp_mark_used_let_decl[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfSimpMarkUsedLetDecl => (decl, _s_ctx, s_st, _d_ctx, _c_ctx, _c_st, _core_ctx, _core_st, _w) -> Obj<EstOut<Any, Any, Any>> {
        let mut missing: SmallVec<[Obj<FVarId>; 8]> = SmallVec::new();
        s_st.with_value(rt, |st| collect_missing_pure_let_value(decl.borrow().value(), st.used(), &mut missing));
        flush_used_fvars(rt, s_st, missing)
    }
}

lean_rt::prim! {
    fn lcnf_simp_mark_used_code[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfSimpMarkUsedCode => (code, _s_ctx, s_st, _d_ctx, _c_ctx, _c_st, _core_ctx, _core_st, _w) -> Obj<EstOut<Any, Any, Any>> {
        let mut missing: SmallVec<[Obj<FVarId>; 8]> = SmallVec::new();
        s_st.with_value(rt, |st| collect_missing_pure_code(code.borrow(), st.used(), &mut missing));
        flush_used_fvars(rt, s_st, missing)
    }
}

lean_rt::prim! {
    fn lcnf_simp_mark_used_fun_decl[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfSimpMarkUsedFunDecl => (decl, _s_ctx, s_st, _d_ctx, _c_ctx, _c_st, _core_ctx, _core_st, _w) -> Obj<EstOut<Any, Any, Any>> {
        let mut missing: SmallVec<[Obj<FVarId>; 8]> = SmallVec::new();
        s_st.with_value(rt, |st| collect_missing_pure_code(decl.borrow().value(), st.used(), &mut missing));
        flush_used_fvars(rt, s_st, missing)
    }
}

lean_rt::prim! {
    fn lcnf_simp_attach_code_decls[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfSimpAttachCodeDecls => (decls, code, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfCode>> {
        let n = decls.len();
        if n == 0 {
            return Ok(Obj::<EstOut<Any, Any, LcnfCode>>::ok(code));
        }
        for i in 0..n {
            match decls.get(i).unwrap().view() {
                LcnfCodeDeclView::Let(_) | LcnfCodeDeclView::Fun(_) | LcnfCodeDeclView::Jp(_) => {}
                _ => return rt.fallback_fn((decls, code, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w)),
            }
        }
        let mut erase = LCtxEraseBatch::default();
        let mut err: Option<lean_rt::interp::Trap> = None;
        let mut cur_code = code;
        let mut fvars: SmallVec<[Obj<FVarId>; 8]> = SmallVec::new();
        let cur_code = s_st.modify(rt, |st| {
            let mut sm = st.into_mut();
            let mut used = sm.replace_used(Obj::<TreeImpl<FVarId, Any>>::leaf());
            let mut seen_ptrs: FxHashSet<usize> = FxHashSet::default();
            for i in (0..n).rev() {
                let cd = decls.get(i).unwrap();
                match cd.view() {
                    LcnfCodeDeclView::Let(d) => {
                        let ld = d.decl();
                        if name_tree_value(used.borrow(), ld.fvar_id()).is_some() {
                            fvars.clear();
                            visit_used_let_value(ld.value(), &mut |id| fvars.push(id.to_owned()));
                            for fv in fvars.drain(..) {
                                if seen_ptrs.insert(fv.borrow().addr()) {
                                    match name_set_insert_obj(used, fv) {
                                        Ok(u) => used = u,
                                        Err(e) => {
                                            err = Some(e);
                                            used = Obj::<TreeImpl<FVarId, Any>>::leaf();
                                            break;
                                        }
                                    }
                                }
                            }
                            if err.is_some() { break; }
                            cur_code = Obj::<LcnfCode>::let_(ld.to_owned(), cur_code);
                        } else {
                            erase.lets.push(ld.fvar_id().to_owned());
                        }
                    }
                    LcnfCodeDeclView::Fun(d) => {
                        let fd = d.decl();
                        if name_tree_value(used.borrow(), fd.fvar_id()).is_some() {
                            fvars.clear();
                            visit_used_code(fd.value(), &mut |id| fvars.push(id.to_owned()));
                            for fv in fvars.drain(..) {
                                if seen_ptrs.insert(fv.borrow().addr()) {
                                    match name_set_insert_obj(used, fv) {
                                        Ok(u) => used = u,
                                        Err(e) => {
                                            err = Some(e);
                                            used = Obj::<TreeImpl<FVarId, Any>>::leaf();
                                            break;
                                        }
                                    }
                                }
                            }
                            if err.is_some() { break; }
                            cur_code = Obj::<LcnfCode>::fun(fd.to_owned(), cur_code);
                        } else {
                            erase.erase_fun_decl(fd);
                        }
                    }
                    LcnfCodeDeclView::Jp(d) => {
                        let fd = d.decl();
                        if name_tree_value(used.borrow(), fd.fvar_id()).is_some() {
                            fvars.clear();
                            visit_used_code(fd.value(), &mut |id| fvars.push(id.to_owned()));
                            for fv in fvars.drain(..) {
                                if seen_ptrs.insert(fv.borrow().addr()) {
                                    match name_set_insert_obj(used, fv) {
                                        Ok(u) => used = u,
                                        Err(e) => {
                                            err = Some(e);
                                            used = Obj::<TreeImpl<FVarId, Any>>::leaf();
                                            break;
                                        }
                                    }
                                }
                            }
                            if err.is_some() { break; }
                            cur_code = Obj::<LcnfCode>::jp(fd.to_owned(), cur_code);
                        } else {
                            erase.erase_fun_decl(fd);
                        }
                    }
                    _ => unreachable!(),
                }
            }
            sm.set_used(used);
            (sm.into_obj(), cur_code)
        })?;
        if let Some(e) = err {
            return Err(e);
        }
        apply_lctx_erase_and_upsert(rt, c_st, 0, erase, Vec::new(), Vec::new(), Vec::new())?;
        Ok(Obj::<EstOut<Any, Any, LcnfCode>>::ok(cur_code))
    }
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.ElimDead (Decl.elimDeadVars)
// ---------------------------------------------------------------------------

#[inline]
fn let_value_safe_to_elim(pu: u8, val: Ref<'_, LcnfLetValue>) -> bool {
    if pu == 0 {
        return true;
    }
    match val.view() {
        LcnfLetValueView::Fvar(_) => false,
        LcnfLetValueView::Fap(f) => f.args().len() == 0,
        _ => true,
    }
}

#[inline]
fn elim_collect_args(args: Ref<'_, Array<LcnfArg>>, used: &mut LocalFVarSet) {
    for i in 0..args.len() {
        if let LcnfArgView::Fvar(f) = args.get(i).unwrap().view() {
            used.insert(f.fvar_id());
        }
    }
}

#[inline]
fn elim_collect_let_value(val: Ref<'_, LcnfLetValue>, used: &mut LocalFVarSet) {
    match val.view() {
        LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => {}
        LcnfLetValueView::Proj(v) => { used.insert(v.struct_()); }
        LcnfLetValueView::Reset(v) => { used.insert(v.var()); }
        LcnfLetValueView::Sproj(v) => { used.insert(v.var()); }
        LcnfLetValueView::Uproj(v) => { used.insert(v.var()); }
        LcnfLetValueView::Oproj(v) => { used.insert(v.var()); }
        LcnfLetValueView::Box(v) => { used.insert(v.fvar_id()); }
        LcnfLetValueView::Unbox(v) => { used.insert(v.fvar_id()); }
        LcnfLetValueView::IsShared(v) => { used.insert(v.fvar_id()); }
        LcnfLetValueView::Const(v) => elim_collect_args(v.args(), used),
        LcnfLetValueView::Fap(v) => elim_collect_args(v.args(), used),
        LcnfLetValueView::Pap(v) => elim_collect_args(v.args(), used),
        LcnfLetValueView::Ctor(v) => elim_collect_args(v.args(), used),
        LcnfLetValueView::Fvar(v) => {
            used.insert(v.fvar_id());
            elim_collect_args(v.args(), used);
        }
        LcnfLetValueView::Reuse(v) => {
            used.insert(v.var());
            elim_collect_args(v.args(), used);
        }
    }
}

enum ElimFrame {
    Let(Obj<LcnfCode>),
    Fun(Obj<LcnfCode>),
    Jp(Obj<LcnfCode>),
    Oset(Obj<LcnfCode>),
    Uset(Obj<LcnfCode>),
    Sset(Obj<LcnfCode>),
    Inc(Obj<LcnfCode>),
    Dec(Obj<LcnfCode>),
    SetTag(Obj<LcnfCode>),
    Del(Obj<LcnfCode>),
}

struct ElimDeadCtx {
    pu: u8,
    used: LocalFVarSet,
    erase: LCtxEraseBatch,
    updated_funs: Vec<(usize, Obj<FVarId>, Obj<LcnfFunDecl>)>,
}

impl ElimDeadCtx {
    fn elim_code(&mut self, mut code: Obj<LcnfCode>) -> Obj<LcnfCode> {
        let mut frames: Vec<ElimFrame> = Vec::new();
        let mut cur = loop {
            let next = match code.borrow().view() {
                LcnfCodeView::Let(c) => {
                    let k = c.k().to_owned();
                    frames.push(ElimFrame::Let(code));
                    k
                }
                LcnfCodeView::Fun(c) => {
                    let k = c.k().to_owned();
                    frames.push(ElimFrame::Fun(code));
                    k
                }
                LcnfCodeView::Jp(c) => {
                    let k = c.k().to_owned();
                    frames.push(ElimFrame::Jp(code));
                    k
                }
                LcnfCodeView::Oset(c) => {
                    let k = c.k().to_owned();
                    frames.push(ElimFrame::Oset(code));
                    k
                }
                LcnfCodeView::Uset(c) => {
                    let k = c.k().to_owned();
                    frames.push(ElimFrame::Uset(code));
                    k
                }
                LcnfCodeView::Sset(c) => {
                    let k = c.k().to_owned();
                    frames.push(ElimFrame::Sset(code));
                    k
                }
                LcnfCodeView::Inc(c) => {
                    let k = c.k().to_owned();
                    frames.push(ElimFrame::Inc(code));
                    k
                }
                LcnfCodeView::Dec(c) => {
                    let k = c.k().to_owned();
                    frames.push(ElimFrame::Dec(code));
                    k
                }
                LcnfCodeView::SetTag(c) => {
                    let k = c.k().to_owned();
                    frames.push(ElimFrame::SetTag(code));
                    k
                }
                LcnfCodeView::Del(c) => {
                    let k = c.k().to_owned();
                    frames.push(ElimFrame::Del(code));
                    k
                }
                LcnfCodeView::Return(r) => {
                    self.used.insert(r.fvar_id());
                    break code;
                }
                LcnfCodeView::Jmp(j) => {
                    self.used.insert(j.fvar_id());
                    elim_collect_args(j.args(), &mut self.used);
                    break code;
                }
                LcnfCodeView::Unreach(_) => break code,
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    let alts_ref = cs.alts();
                    let n = alts_ref.len();
                    let mut new_alts: Option<Vec<Obj<LcnfAlt>>> = None;
                    for i in 0..n {
                        let alt = alts_ref.get(i).unwrap();
                        let (old_k, new_k) = match alt.view() {
                            LcnfAltView::Alt(a) => {
                                let ok = a.code();
                                let nk = self.elim_code(ok.to_owned());
                                (ok, nk)
                            }
                            LcnfAltView::CtorAlt(a) => {
                                let ok = a.code();
                                let nk = self.elim_code(ok.to_owned());
                                (ok, nk)
                            }
                            LcnfAltView::Default(a) => {
                                let ok = a.code();
                                let nk = self.elim_code(ok.to_owned());
                                (ok, nk)
                            }
                        };
                        if !new_k.borrow().same(old_k) {
                            let vec = new_alts.get_or_insert_with(|| {
                                (0..i).map(|j| alts_ref.get(j).unwrap().to_owned()).collect()
                            });
                            let new_alt = match alt.view() {
                                LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(
                                    a.ctor_name().to_owned(),
                                    a.params().to_owned(),
                                    new_k,
                                ),
                                LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), new_k),
                                LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(new_k),
                            };
                            vec.push(new_alt);
                        } else if let Some(vec) = new_alts.as_mut() {
                            vec.push(alt.to_owned());
                        }
                    }
                    self.used.insert(cs.discr());
                    if let Some(vec) = new_alts {
                        let new_cs = Obj::<LcnfCases>::new(
                            cs.type_name().to_owned(),
                            cs.result_type().to_owned(),
                            cs.discr().to_owned(),
                            Obj::array_of(vec.into_iter()),
                        );
                        break Obj::<LcnfCode>::cases(new_cs);
                    }
                    break code;
                }
            };
            code = next;
        };

        while let Some(frame) = frames.pop() {
            match frame {
                ElimFrame::Let(orig) => {
                    let LcnfCodeView::Let(c) = orig.borrow().view() else { unreachable!() };
                    let decl = c.decl();
                    if self.used.contains(decl.fvar_id()) || !let_value_safe_to_elim(self.pu, decl.value()) {
                        elim_collect_let_value(decl.value(), &mut self.used);
                        cur = if cur.borrow().same(c.k()) {
                            orig
                        } else {
                            Obj::<LcnfCode>::let_(decl.to_owned(), cur)
                        };
                    } else {
                        self.erase.lets.push(decl.fvar_id().to_owned());
                    }
                }
                ElimFrame::Fun(orig) => {
                    let LcnfCodeView::Fun(c) = orig.borrow().view() else { unreachable!() };
                    let decl = c.decl();
                    if self.used.contains(decl.fvar_id()) {
                        let old_val = decl.value();
                        let new_val = self.elim_code(old_val.to_owned());
                        let new_decl = if new_val.borrow().same(old_val) {
                            decl.to_owned()
                        } else {
                            let d = Obj::<LcnfFunDecl>::new(
                                decl.fvar_id().to_owned(),
                                decl.binder_name().to_owned(),
                                decl.params().to_owned(),
                                decl.type_().to_owned(),
                                new_val,
                            );
                            let fv = decl.fvar_id();
                            self.updated_funs.push((fvar_hash_index(fv), fv.to_owned(), d.clone()));
                            d
                        };
                        cur = if new_decl.borrow().same(decl) && cur.borrow().same(c.k()) {
                            orig
                        } else {
                            Obj::<LcnfCode>::fun(new_decl, cur)
                        };
                    } else {
                        self.erase.erase_fun_decl(decl);
                    }
                }
                ElimFrame::Jp(orig) => {
                    let LcnfCodeView::Jp(c) = orig.borrow().view() else { unreachable!() };
                    let decl = c.decl();
                    if self.used.contains(decl.fvar_id()) {
                        let old_val = decl.value();
                        let new_val = self.elim_code(old_val.to_owned());
                        let new_decl = if new_val.borrow().same(old_val) {
                            decl.to_owned()
                        } else {
                            let d = Obj::<LcnfFunDecl>::new(
                                decl.fvar_id().to_owned(),
                                decl.binder_name().to_owned(),
                                decl.params().to_owned(),
                                decl.type_().to_owned(),
                                new_val,
                            );
                            let fv = decl.fvar_id();
                            self.updated_funs.push((fvar_hash_index(fv), fv.to_owned(), d.clone()));
                            d
                        };
                        cur = if new_decl.borrow().same(decl) && cur.borrow().same(c.k()) {
                            orig
                        } else {
                            Obj::<LcnfCode>::jp(new_decl, cur)
                        };
                    } else {
                        self.erase.erase_fun_decl(decl);
                    }
                }
                ElimFrame::Oset(orig) => {
                    let LcnfCodeView::Oset(c) = orig.borrow().view() else { unreachable!() };
                    if self.used.contains(c.fvar_id()) {
                        if let LcnfArgView::Fvar(f) = c.y().view() {
                            self.used.insert(f.fvar_id());
                        }
                        cur = if cur.borrow().same(c.k()) {
                            orig
                        } else {
                            Obj::<LcnfCode>::oset(
                                c.fvar_id().to_owned(),
                                c.i().to_owned(),
                                c.y().to_owned(),
                                cur,
                            )
                        };
                    }
                }
                ElimFrame::Uset(orig) => {
                    let LcnfCodeView::Uset(c) = orig.borrow().view() else { unreachable!() };
                    if self.used.contains(c.fvar_id()) {
                        self.used.insert(c.y());
                        cur = if cur.borrow().same(c.k()) {
                            orig
                        } else {
                            Obj::<LcnfCode>::uset(
                                c.fvar_id().to_owned(),
                                c.i().to_owned(),
                                c.y().to_owned(),
                                cur,
                            )
                        };
                    }
                }
                ElimFrame::Sset(orig) => {
                    let LcnfCodeView::Sset(c) = orig.borrow().view() else { unreachable!() };
                    if self.used.contains(c.fvar_id()) {
                        self.used.insert(c.y());
                        cur = if cur.borrow().same(c.k()) {
                            orig
                        } else {
                            Obj::<LcnfCode>::sset(
                                c.fvar_id().to_owned(),
                                c.i().to_owned(),
                                c.offset().to_owned(),
                                c.y().to_owned(),
                                c.ty().to_owned(),
                                cur,
                            )
                        };
                    }
                }
                ElimFrame::Inc(orig) => {
                    let LcnfCodeView::Inc(c) = orig.borrow().view() else { unreachable!() };
                    self.used.insert(c.fvar_id());
                    cur = if cur.borrow().same(c.k()) {
                        orig
                    } else {
                        (Obj::<LcnfCode>::inc)(
                            c.fvar_id().to_owned(),
                            c.n().to_owned(),
                            c.check(),
                            c.persistent(),
                            cur,
                        )
                    };
                }
                ElimFrame::Dec(orig) => {
                    let LcnfCodeView::Dec(c) = orig.borrow().view() else { unreachable!() };
                    self.used.insert(c.fvar_id());
                    cur = if cur.borrow().same(c.k()) {
                        orig
                    } else {
                        (Obj::<LcnfCode>::dec)(
                            c.fvar_id().to_owned(),
                            c.n().to_owned(),
                            c.check(),
                            c.persistent(),
                            c.objs().to_owned(),
                            cur,
                        )
                    };
                }
                ElimFrame::SetTag(orig) => {
                    let LcnfCodeView::SetTag(c) = orig.borrow().view() else { unreachable!() };
                    self.used.insert(c.fvar_id());
                    cur = if cur.borrow().same(c.k()) {
                        orig
                    } else {
                        Obj::<LcnfCode>::set_tag(c.fvar_id().to_owned(), c.cidx().to_owned(), cur)
                    };
                }
                ElimFrame::Del(orig) => {
                    let LcnfCodeView::Del(c) = orig.borrow().view() else { unreachable!() };
                    self.used.insert(c.fvar_id());
                    cur = if cur.borrow().same(c.k()) {
                        orig
                    } else {
                        Obj::<LcnfCode>::del(c.fvar_id().to_owned(), cur)
                    };
                }
            }
        }
        cur
    }
}

lean_rt::prim! {
    fn lcnf_decl_elim_dead_vars[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfDeclElimDeadVars => (pu, decl, _c_ctx, c_st, _core_ctx, _core_st, _w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        let old_code = match decl.borrow().value().view() {
            LcnfDeclValueView::Extern(_) => return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl)),
            LcnfDeclValueView::Code(c) => c.code().to_owned(),
        };
        let mut ctx = ElimDeadCtx {
            pu,
            used: LocalFVarSet::new(),
            erase: LCtxEraseBatch::default(),
            updated_funs: Vec::new(),
        };
        let new_code = ctx.elim_code(old_code.clone());
        apply_lctx_erase_and_upsert(rt, c_st, pu, ctx.erase, Vec::new(), Vec::new(), ctx.updated_funs)?;
        if new_code.borrow().same(old_code.borrow()) {
            Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl))
        } else {
            let mut dm = decl.into_mut();
            dm.set_value(Obj::<LcnfDeclValue>::code(new_code));
            Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(dm.into_obj()))
        }
    }
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.Check.Pure (Decl.check fast path when checkTypes == false)
// ---------------------------------------------------------------------------

struct PureCheckCtx {
    phase: u8,
    lctx: Obj<LcnfLCtx>,
    env: Obj<Any>,
    all: LocalFVarSet,
    vars: LocalFVarSet,
    jps: LocalFVarSet,
    verified_funs: FxHashSet<(usize, usize)>,
}

impl PureCheckCtx {
    #[inline]
    fn check_param<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, param: Ref<'_, LcnfParam>) -> R<bool> {
        let Some(found) = fvar_hashmap_find(self.lctx.borrow().params_pure(), param.fvar_id()) else {
            return Ok(false);
        };
        if param.same(found) {
            return Ok(true);
        }
        Ok(param.borrow() == found.borrow()
            && lean_rt::name::eq(param.fvar_id(), found.fvar_id())
            && lean_rt::name::eq(param.binder_name(), found.binder_name())
            && super::terms::expr_eq(rt, param.type_(), found.type_(), true)?)
    }

    #[inline]
    fn check_let_decl<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, decl: Ref<'_, LcnfLetDecl>) -> R<bool> {
        let val_ok = match decl.value().view() {
            LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => true,
            LcnfLetValueView::Proj(p) => self.vars.contains(p.struct_()),
            LcnfLetValueView::Fvar(f) => self.vars.contains(f.fvar_id()),
            LcnfLetValueView::Const(c) => {
                match super::env::const_exists_in_env(rt, self.env.borrow().erase(), c.decl_name())? {
                    Some(true) => true,
                    Some(false) => {
                        let in_phase = if self.phase <= 1 {
                            super::env::compiler::lookup_decl_exists_in_env(rt, self.env.borrow(), c.decl_name(), self.phase)?
                        } else {
                            None
                        };
                        in_phase.unwrap_or(false)
                    }
                    None => false,
                }
            }
            _ => false,
        };
        if !val_ok {
            return Ok(false);
        }
        let Some(found) = fvar_hashmap_find(self.lctx.borrow().let_decls_pure(), decl.fvar_id()) else {
            return Ok(false);
        };
        if decl.same(found) {
            return Ok(true);
        }
        pure_let_decl_eq(rt, decl, found)
    }

    fn check_fun_decl_core<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        params: Ref<'_, Array<LcnfParam>>,
        value: Ref<'_, LcnfCode>,
    ) -> R<bool> {
        let n = params.len();
        let mut added: SmallVec<[Obj<FVarId>; 8]> = SmallVec::with_capacity(n);
        for i in 0..n {
            let p = params.get(i).unwrap();
            if !self.check_param(rt, p)? {
                return Ok(false);
            }
            let fv = p.fvar_id();
            if !self.all.insert(fv) {
                return Ok(false);
            }
            if self.vars.insert(fv) {
                added.push(fv.to_owned());
            }
        }
        let ok = self.check_code(rt, value)?;
        for fv in added {
            self.vars.remove(fv.borrow());
        }
        Ok(ok)
    }

    fn check_fun_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, decl: Ref<'_, LcnfFunDecl>) -> R<bool> {
        if !self.check_fun_decl_core(rt, decl.params(), decl.value())? {
            return Ok(false);
        }
        let Some(found) = fvar_hashmap_find(self.lctx.borrow().fun_decls_pure(), decl.fvar_id()) else {
            return Ok(false);
        };
        if decl.same(found) {
            return Ok(true);
        }
        let pair = (decl.addr(), found.addr());
        if self.verified_funs.contains(&pair) {
            return Ok(true);
        }
        let eq = pure_fun_decl_eq_memo(rt, decl, found, &mut self.verified_funs)?;
        if eq {
            self.verified_funs.insert(pair);
        }
        Ok(eq)
    }

    fn check_code<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, mut code: Ref<'_, LcnfCode>) -> R<bool> {
        let mut added_vars: SmallVec<[Obj<FVarId>; 16]> = SmallVec::new();
        let mut added_jps: SmallVec<[Obj<FVarId>; 8]> = SmallVec::new();
        let ok = loop {
            match code.view() {
                LcnfCodeView::Let(c) => {
                    let decl = c.decl();
                    if !self.check_let_decl(rt, decl)? {
                        break false;
                    }
                    let fv = decl.fvar_id();
                    if !self.all.insert(fv) {
                        break false;
                    }
                    if self.vars.insert(fv) {
                        added_vars.push(fv.to_owned());
                    }
                    code = c.k();
                }
                LcnfCodeView::Fun(c) => {
                    let decl = c.decl();
                    let saved_jps = std::mem::replace(&mut self.jps, LocalFVarSet::new());
                    let fun_ok = self.check_fun_decl(rt, decl)?;
                    self.jps = saved_jps;
                    if !fun_ok {
                        break false;
                    }
                    let fv = decl.fvar_id();
                    if !self.all.insert(fv) {
                        break false;
                    }
                    if self.vars.insert(fv) {
                        added_vars.push(fv.to_owned());
                    }
                    code = c.k();
                }
                LcnfCodeView::Jp(c) => {
                    let decl = c.decl();
                    if !self.check_fun_decl(rt, decl)? {
                        break false;
                    }
                    let fv = decl.fvar_id();
                    if !self.all.insert(fv) {
                        break false;
                    }
                    if self.jps.insert(fv) {
                        added_jps.push(fv.to_owned());
                    }
                    code = c.k();
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    if !self.vars.contains(cs.discr()) {
                        break false;
                    }
                    let type_name = cs.type_name();
                    let alts = cs.alts();
                    let mut seen_ctors: SmallVec<[Obj<Name>; 8]> = SmallVec::new();
                    let mut alts_ok = true;
                    for i in 0..alts.len() {
                        match alts.get(i).unwrap().view() {
                            LcnfAltView::Default(a) => {
                                if !self.check_code(rt, a.code())? {
                                    alts_ok = false;
                                    break;
                                }
                            }
                            LcnfAltView::Alt(a) => {
                                let ctor_name = a.ctor_name();
                                let params = a.params();
                                let mut params_ok = true;
                                for j in 0..params.len() {
                                    if !self.check_param(rt, params.get(j).unwrap())? {
                                        params_ok = false;
                                        break;
                                    }
                                }
                                if !params_ok {
                                    alts_ok = false;
                                    break;
                                }
                                if seen_ctors.iter().any(|n| lean_rt::name::eq(n.borrow(), ctor_name)) {
                                    alts_ok = false;
                                    break;
                                }
                                seen_ctors.push(ctor_name.to_owned());
                                match super::env::ctor_info_in_env(rt, self.env.borrow().erase(), ctor_name)? {
                                    Some(Some((induct, num_fields)))
                                        if lean_rt::name::eq(induct.borrow(), type_name) && params.len() == num_fields => {}
                                    _ => {
                                        alts_ok = false;
                                        break;
                                    }
                                }
                                let mut alt_added: SmallVec<[Obj<FVarId>; 8]> = SmallVec::with_capacity(params.len());
                                let mut dup = false;
                                for j in 0..params.len() {
                                    let fv = params.get(j).unwrap().fvar_id();
                                    if !self.all.insert(fv) {
                                        dup = true;
                                        break;
                                    }
                                    if self.vars.insert(fv) {
                                        alt_added.push(fv.to_owned());
                                    }
                                }
                                let k_ok = if dup { false } else { self.check_code(rt, a.code())? };
                                for fv in alt_added {
                                    self.vars.remove(fv.borrow());
                                }
                                if !k_ok {
                                    alts_ok = false;
                                    break;
                                }
                            }
                            LcnfAltView::CtorAlt(_) => {
                                alts_ok = false;
                                break;
                            }
                        }
                    }
                    break alts_ok;
                }
                LcnfCodeView::Jmp(j) => {
                    let fv = j.fvar_id();
                    if !self.jps.contains(fv) {
                        break false;
                    }
                    let Some(fd) = fvar_hashmap_find(self.lctx.borrow().fun_decls_pure(), fv) else {
                        break false;
                    };
                    break fd.params().len() == j.args().len();
                }
                LcnfCodeView::Return(r) => break self.vars.contains(r.fvar_id()),
                LcnfCodeView::Unreach(_) => break true,
                _ => break false,
            }
        };
        for fv in added_vars {
            self.vars.remove(fv.borrow());
        }
        for fv in added_jps {
            self.jps.remove(fv.borrow());
        }
        Ok(ok)
    }
}

lean_rt::prim! {
    fn lcnf_decl_check[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfDeclCheck => (pu, decl, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Any>> {
        if pu != 0 {
            return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)));
        }
        if c_ctx.config().check_types() {
            return rt.fallback_fn((pu, decl, c_ctx, c_st, core_ctx, core_st, w));
        }
        let code = match decl.borrow().value().view() {
            LcnfDeclValueView::Extern(_) => return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0))),
            LcnfDeclValueView::Code(c) => c.code().to_owned(),
        };
        let lctx: Obj<LcnfLCtx> = c_st.with_value(rt, |st| st.lctx().to_owned());
        let env = core_st.with_value(rt, |st| st.env().to_owned());
        let mut ctx = PureCheckCtx {
            phase: c_ctx.phase(),
            lctx,
            env,
            all: LocalFVarSet::new(),
            vars: LocalFVarSet::new(),
            jps: LocalFVarSet::new(),
            verified_funs: FxHashSet::default(),
        };
        if ctx.check_fun_decl_core(rt, decl.borrow().to_signature().params(), code.borrow())? {
            Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)))
        } else {
            rt.fallback_fn((pu, decl, c_ctx, c_st, core_ctx, core_st, w))
        }
    }
}

lean_rt::prim! {
    fn lcnf_checkpoint[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCheckpoint => (pu, step_name, decls, should_check, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Any>> {
        if core_ctx.to_cold().options().has_trace() {
            return rt.fallback_fn((pu, step_name, decls, should_check, c_ctx, c_st, core_ctx, core_st, w));
        }
        if !should_check {
            return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)));
        }
        if pu != 0 {
            return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)));
        }
        if c_ctx.config().check_types() {
            return rt.fallback_fn((pu, step_name, decls, should_check, c_ctx, c_st, core_ctx, core_st, w));
        }
        let lctx: Obj<LcnfLCtx> = c_st.with_value(rt, |st| st.lctx().to_owned());
        let env = core_st.with_value(rt, |st| st.env().to_owned());
        for decl in decls.iter() {
            let code = match decl.value().view() {
                LcnfDeclValueView::Extern(_) => continue,
                LcnfDeclValueView::Code(c) => c.code().to_owned(),
            };
            let mut ctx = PureCheckCtx {
                phase: c_ctx.phase(),
                lctx: lctx.clone(),
                env: env.clone(),
                all: LocalFVarSet::new(),
                vars: LocalFVarSet::new(),
                jps: LocalFVarSet::new(),
                verified_funs: FxHashSet::default(),
            };
            if !ctx.check_fun_decl_core(rt, decl.to_signature().params(), code.borrow())? {
                return rt.fallback_fn((pu, step_name, decls, should_check, c_ctx, c_st, core_ctx, core_st, w));
            }
        }
        Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)))
    }
}

/// Follow `.proj` links from `fvar_id` in `c_st.lctx.let_decls_pure`, pushing each index onto `projs`,
/// until reaching a `.const (declName, us, args)` (`Some(...)`) or failing (`None`).
pub(super) fn pure_follow_proj_chain_to_const<C: Core>(
    rt: &Rt<MetaHost<C>>,
    c_st: Ref<'_, StRef<CompilerMState>>,
    start: Ref<'_, FVarId>,
    projs: &mut SmallVec<[usize; 4]>,
) -> Option<(Obj<Name>, Obj<List<Level>>, Obj<Array<LcnfArg>>)> {
    c_st.with_value(rt, |st| {
        let lets = st.lctx().let_decls_pure();
        let mut cur = start;
        loop {
            let d = fvar_hashmap_find(lets, cur)?;
            match d.value().view() {
                LcnfLetValueView::Proj(p) => {
                    let idx = p.idx().to_machine::<usize>()?;
                    projs.push(idx);
                    cur = p.struct_();
                }
                LcnfLetValueView::Const(c) => {
                    return Some((c.decl_name().to_owned(), c.us().to_owned(), c.args().to_owned()));
                }
                _ => return None,
            }
        }
    })
}

/// Native `LCNF.mkLetDeclErased` for pure phase, updating `core_st.ngen` and `c_st.{nextIdx, lctx}`.
pub(super) fn mk_let_decl_erased_pure<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    c_st: Ref<'_, StRef<CompilerMState>>,
    core_st: Ref<'_, StRef<CoreState>>,
) -> R<Option<Obj<LcnfLetDecl>>> {
    let Some((ngen_prefix, ngen_idx)) = core_st.with_value(rt, |st| {
        let ng = st.ngen();
        Some((ng.name_prefix().to_owned(), ng.idx().to_machine::<u64>()?))
    }) else {
        return Ok(None);
    };
    let Some(next_idx) = c_st.with_value(rt, |st| st.next_idx().to_machine::<u64>()) else {
        return Ok(None);
    };
    let (Some(next_g), Some(next_b)) = (ngen_idx.checked_add(1), next_idx.checked_add(1)) else {
        return Ok(None);
    };
    let binder_name = lean_rt::name::mk_num(Obj::<Name>::of_str("_x"), next_idx);
    let fvar_id = lean_rt::name::mk_num(ngen_prefix, ngen_idx);
    let idx_h = fvar_hash_index(fvar_id.borrow());
    let ty = terms::mk_const(rt, Obj::<Name>::of_str("lcErased"), Obj::list_of(std::iter::empty::<Obj<Level>>()))?;
    let decl = Obj::<LcnfLetDecl>::new(fvar_id.clone(), binder_name, ty, Obj::<LcnfLetValue>::erased());
    commit_internalize_states(rt, 0, next_g, next_b, Vec::new(), vec![(idx_h, fvar_id, decl.clone())], Vec::new(), c_st, core_st)?;
    Ok(Some(decl))
}

/// Erase a `Code .pure` (optional) and a slice of `CodeDecl .pure` from `c_st.lctx` in one batch.
pub(super) fn erase_pure_code_and_decls<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    code: Option<Ref<'_, LcnfCode>>,
    decls: &[Obj<LcnfCodeDecl>],
    c_st: Ref<'_, StRef<CompilerMState>>,
) -> R<()> {
    let mut batch = LCtxEraseBatch::default();
    if let Some(c) = code {
        batch.erase_code(c);
    }
    for cd in decls {
        match cd.borrow().view() {
            LcnfCodeDeclView::Let(d) => batch.lets.push(d.decl().fvar_id().to_owned()),
            LcnfCodeDeclView::Fun(d) => batch.erase_fun_decl(d.decl()),
            LcnfCodeDeclView::Jp(d) => batch.erase_fun_decl(d.decl()),
            _ => {}
        }
    }
    apply_lctx_erase_and_upsert(rt, c_st, 0, batch, Vec::new(), Vec::new(), Vec::new())
}

/// Fused `instantiateValueLevelParams` + `betaReduce params code args (mustInline := true)` for `inlineProjInst?`:
/// runs `Internalizer` directly with `params -> args` substitution (no temporary Lean `HashMapRaw`!) and updates
/// `s_st.fun_decl_info_map` via `fun_decl_info_update_impl`.
pub(super) fn beta_reduce_inline_proj<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    params: Ref<'_, Array<LcnfParam>>,
    code: Ref<'_, LcnfCode>,
    args: Ref<'_, Array<LcnfArg>>,
    level_params: Ref<'_, List<Name>>,
    us: Ref<'_, List<Level>>,
    s_st: Ref<'_, StRef<lean_rt::views::LcnfSimpState>>,
    c_st: Ref<'_, StRef<CompilerMState>>,
    core_st: Ref<'_, StRef<CoreState>>,
) -> R<Option<Obj<LcnfCode>>> {
    let Some((ngen_prefix, ngen_idx)) = core_st.with_value(rt, |st| {
        let ng = st.ngen();
        Some((ng.name_prefix().to_owned(), ng.idx().to_machine::<u64>()?))
    }) else {
        return Ok(None);
    };
    let Some(next_idx) = c_st.with_value(rt, |st| st.next_idx().to_machine::<u64>()) else {
        return Ok(None);
    };
    let old_params_obj = c_st.with_value(rt, |st| st.lctx().params_pure().to_owned());
    let has_levels = level_params.uncons().is_some() && us.uncons().is_some();
    let n = params.len().min(args.len());
    let mut new_subst: Vec<(u64, usize, Obj<FVarId>, Obj<LcnfArg>)> = Vec::with_capacity(n);
    let mut subst_by_name: HashTable<usize> = HashTable::with_capacity(n);
    for i in 0..n {
        let p_fv = params.get(i).unwrap().fvar_id();
        let arg = args.get(i).unwrap().to_owned();
        let h = lean_rt::name::hash(p_fv);
        if let Some(&pos) = subst_by_name.find(h, |&j| {
            let k = new_subst[j].2.borrow();
            k.same(p_fv) || lean_rt::name::eq(k, p_fv)
        }) {
            new_subst[pos].3 = arg;
        } else {
            let pos = new_subst.len();
            new_subst.push((h, 0, p_fv.to_owned(), arg));
            let ns = &new_subst;
            subst_by_name.insert_unique(h, pos, |&j| ns[j].0);
        }
    }
    let (res, ngen_idx, next_idx, new_params, new_lets, new_funs) = {
        let mut intr = Internalizer {
            pu: 0,
            track_lctx: true,
            unique_idents: false,
            ngen_prefix,
            ngen_idx,
            next_idx,
            old_subst: None,
            old_subst_size: 0,
            old_params: Some(old_params_obj.borrow()),
            level_subst: has_levels.then_some((level_params, us)),
            new_subst,
            subst_by_name,
            new_params: Vec::new(),
            new_param_by_name: HashTable::new(),
            new_lets: Vec::new(),
            new_funs: Vec::new(),
            any_expr: None,
            erased_expr: None,
        };
        let res = intr.internalize_code(rt, code)?;
        (res, intr.ngen_idx, intr.next_idx, intr.new_params, intr.new_lets, intr.new_funs)
    };
    drop(old_params_obj);
    let Some(new_code) = res else {
        return Ok(None);
    };
    commit_internalize_states(rt, 0, ngen_idx, next_idx, new_params, new_lets, new_funs, c_st, core_st)?;
    let empty = Obj::<HashMapRaw<FVarId, lean_rt::views::LcnfFunDeclInfo>>::new(
        Obj::small(0),
        Obj::array_of((0..8).map(|_| Obj::<AssocList<FVarId, lean_rt::views::LcnfFunDeclInfo>>::nil())),
    );
    let old_map = s_st.modify(rt, |st| {
        let mut sm = st.into_mut();
        let m = sm.replace_fun_decl_info_map(empty);
        (sm.into_obj(), m)
    })?;
    let erased_map = old_map.erase().downcast::<HashMapRaw<FVarId, Any>>().expect("FunDeclInfoMap shape");
    let (final_map, upd_ok) = match fun_decl_info_update_impl(rt, erased_map, new_code.borrow(), true, c_st) {
        Ok(updated) => (updated, true),
        Err(orig) => (orig, false),
    };
    let typed_map = final_map.erase().downcast::<HashMapRaw<FVarId, lean_rt::views::LcnfFunDeclInfo>>().expect("FunDeclInfoMap shape");
    s_st.modify(rt, |st| {
        let mut sm = st.into_mut();
        sm.set_fun_decl_info_map(typed_map);
        (sm.into_obj(), ())
    })?;
    if !upd_ok {
        return Ok(None);
    }
    Ok(Some(new_code))
}

pub(super) fn pure_lctx_fvar_type<C: Core>(
    rt: &Rt<MetaHost<C>>,
    c_st: Ref<'_, StRef<lean_rt::views::CompilerMState>>,
    fv: Ref<'_, FVarId>,
) -> Option<Obj<Expr>> {
    let idx_h = fvar_hash_index(fv);
    c_st.with_value(rt, |st| {
        let lctx = st.lctx();
        if let Some(d) = fvar_hashmap_find_hashed(lctx.let_decls_pure(), fv, idx_h) {
            Some(d.type_().to_owned())
        } else if let Some(p) = fvar_hashmap_find_hashed(lctx.params_pure(), fv, idx_h) {
            Some(p.type_().to_owned())
        } else if let Some(d) = fvar_hashmap_find_hashed(lctx.fun_decls_pure(), fv, idx_h) {
            Some(d.type_().to_owned())
        } else {
            None
        }
    })
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.JoinPointContextExtender (extend.go)
// ---------------------------------------------------------------------------

struct JpExtendCtx {
    lctx: Obj<LcnfLCtx>,
    ngen_prefix: Obj<Name>,
    ngen_idx: usize,
    ngen_dirty: bool,
    next_idx: usize,
    next_idx_dirty: bool,
    y_base: Obj<Name>,
    current_jp: Option<Obj<FVarId>>,
    candidates: LocalFVarSet,
    scope: LocalFVarSet,
    fvar_map: FVarTable<LeanOrderFVarMap<Obj<LcnfParam>>>,
    new_params: Vec<(usize, Obj<FVarId>, Obj<LcnfParam>)>,
    pending_param_types: FVarTable<Obj<Expr>>,
    updated_lets: Vec<(usize, Obj<FVarId>, Obj<LcnfLetDecl>)>,
    updated_funs: Vec<(usize, Obj<FVarId>, Obj<LcnfFunDecl>)>,
}

impl JpExtendCtx {
    fn get_type(&self, fv: Ref<'_, FVarId>) -> Option<Obj<Expr>> {
        if let Some(ty) = self.pending_param_types.get(fv) {
            return Some(ty.clone());
        }
        let lctx = self.lctx.borrow();
        if let Some(d) = fvar_hashmap_find(lctx.let_decls_pure(), fv) {
            return Some(d.type_().to_owned());
        }
        if let Some(p) = fvar_hashmap_find(lctx.params_pure(), fv) {
            return Some(p.type_().to_owned());
        }
        if let Some(d) = fvar_hashmap_find(lctx.fun_decls_pure(), fv) {
            return Some(d.type_().to_owned());
        }
        None
    }

    fn mk_aux_param(&mut self, typ: Obj<Expr>) -> Obj<LcnfParam> {
        let binder_name = lean_rt::name::mk_num(self.y_base.clone(), self.next_idx as u64);
        self.next_idx += 1;
        self.next_idx_dirty = true;
        let fvar_id: Obj<FVarId> = lean_rt::name::mk_num(self.ngen_prefix.clone(), self.ngen_idx as u64);
        self.ngen_idx += 1;
        self.ngen_dirty = true;
        let param = Obj::<LcnfParam>::new(fvar_id.clone(), binder_name, typ.clone(), false);
        let idx_h = fvar_hash_index(fvar_id.borrow());
        self.pending_param_types.insert(fvar_id.clone(), typ);
        self.new_params.push((idx_h, fvar_id, param.clone()));
        param
    }

    fn extend_by_if_necessary(&mut self, fv: Ref<'_, FVarId>) -> Option<()> {
        let Some(current_jp) = self.current_jp.clone() else {
            return Some(());
        };
        if self.scope.contains(fv) || !self.candidates.contains(fv) {
            return Some(());
        }
        let already = self.fvar_map.get(current_jp.borrow())?.contains(fv);
        if already {
            return Some(());
        }
        let typ = self.get_type(fv)?;
        let new_param = self.mk_aux_param(typ);
        self.fvar_map.get_mut(current_jp.borrow())?.insert(fv.to_owned(), new_param);
        Some(())
    }

    #[inline]
    fn replace_fvar(&self, fv: Ref<'_, FVarId>) -> Obj<FVarId> {
        if let Some(current_jp) = &self.current_jp {
            if self.candidates.contains(fv) {
                if let Some(trans) = self.fvar_map.get(current_jp.borrow()) {
                    if let Some(rep) = trans.get(fv) {
                        return rep.borrow().fvar_id().to_owned();
                    }
                }
            }
        }
        fv.to_owned()
    }

    #[inline]
    fn go_fvar(&mut self, fv: Ref<'_, FVarId>) -> Option<Obj<FVarId>> {
        if self.current_jp.is_none() {
            return Some(fv.to_owned());
        }
        self.extend_by_if_necessary(fv)?;
        Some(self.replace_fvar(fv))
    }

    fn map_args<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        args: Ref<'_, Array<LcnfArg>>,
    ) -> R<Option<Obj<Array<LcnfArg>>>> {
        if self.current_jp.is_none() {
            return Ok(Some(args.to_owned()));
        }
        let n = args.len();
        let mut out: Option<Vec<Obj<LcnfArg>>> = None;
        for i in 0..n {
            let arg = args.get(i).unwrap();
            let changed_arg = match arg.view() {
                LcnfArgView::Fvar(f) => {
                    let old_fv = f.fvar_id();
                    let Some(new_fv) = self.go_fvar(old_fv) else { return Ok(None); };
                    if new_fv.borrow().same(old_fv) {
                        None
                    } else {
                        Some(Obj::<LcnfArg>::fvar(new_fv))
                    }
                }
                LcnfArgView::Type(t) => {
                    if has_fvar(rt, t.expr())? {
                        return Ok(None);
                    }
                    None
                }
                LcnfArgView::Erased => None,
            };
            if let Some(na) = changed_arg {
                let vec = out.get_or_insert_with(|| (0..i).map(|j| args.get(j).unwrap().to_owned()).collect());
                vec.push(na);
            } else if let Some(vec) = out.as_mut() {
                vec.push(arg.to_owned());
            }
        }
        Ok(Some(match out {
            Some(vec) => Obj::array_of(vec.into_iter()),
            None => args.to_owned(),
        }))
    }

    fn map_let_value<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        val: Ref<'_, LcnfLetValue>,
    ) -> R<Option<Obj<LcnfLetValue>>> {
        if self.current_jp.is_none() {
            return Ok(Some(val.to_owned()));
        }
        match val.view() {
            LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => Ok(Some(val.to_owned())),
            LcnfLetValueView::Proj(p) => {
                let old_fv = p.struct_();
                let Some(new_fv) = self.go_fvar(old_fv) else { return Ok(None); };
                if new_fv.borrow().same(old_fv) {
                    Ok(Some(val.to_owned()))
                } else {
                    Ok(Some(Obj::<LcnfLetValue>::proj(
                        p.type_name().to_owned(),
                        p.idx().to_owned(),
                        new_fv,
                    )))
                }
            }
            LcnfLetValueView::Const(c) => {
                let Some(new_args) = self.map_args(rt, c.args())? else { return Ok(None); };
                if new_args.borrow().same(c.args()) {
                    Ok(Some(val.to_owned()))
                } else {
                    Ok(Some(Obj::<LcnfLetValue>::const_(
                        c.decl_name().to_owned(),
                        c.us().to_owned(),
                        new_args,
                    )))
                }
            }
            LcnfLetValueView::Fvar(f) => {
                let old_fv = f.fvar_id();
                let Some(new_fv) = self.go_fvar(old_fv) else { return Ok(None); };
                let Some(new_args) = self.map_args(rt, f.args())? else { return Ok(None); };
                if new_fv.borrow().same(old_fv) && new_args.borrow().same(f.args()) {
                    Ok(Some(val.to_owned()))
                } else {
                    Ok(Some(Obj::<LcnfLetValue>::fvar(new_fv, new_args)))
                }
            }
            _ => Ok(None),
        }
    }

    fn merge_jp_context_if_necessary(&mut self, jp: Ref<'_, FVarId>) -> Option<()> {
        if self.current_jp.is_none() {
            return Some(());
        }
        let fvars: SmallVec<[Obj<FVarId>; 8]> = self
            .fvar_map
            .get(jp)?
            .iter_lean_order()
            .map(|(k, _)| k.clone())
            .collect();
        for fv in fvars {
            self.extend_by_if_necessary(fv.borrow())?;
        }
        Some(())
    }

    fn go<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, mut code: Obj<LcnfCode>) -> R<Option<Obj<LcnfCode>>> {
        enum Frame {
            Let { orig: Obj<LcnfCode>, new_decl: Obj<LcnfLetDecl>, added_cand: Option<Obj<FVarId>>, added_scope: bool },
            Jp { orig: Obj<LcnfCode>, new_decl: Obj<LcnfFunDecl>, added_cand: Option<Obj<FVarId>>, added_scope: bool },
            Fun { orig: Obj<LcnfCode>, new_decl: Obj<LcnfFunDecl>, added_cand: Option<Obj<FVarId>>, added_scope: bool },
        }
        let mut frames: Vec<Frame> = Vec::new();
        let mut cur = loop {
            let next = match code.borrow().view() {
                LcnfCodeView::Let(c) => {
                    let decl = c.decl();
                    let Some(new_val) = self.map_let_value(rt, decl.value())? else {
                        return Ok(None);
                    };
                    let new_decl = if new_val.borrow().same(decl.value()) {
                        decl.to_owned()
                    } else {
                        let d = Obj::<LcnfLetDecl>::new(
                            decl.fvar_id().to_owned(),
                            decl.binder_name().to_owned(),
                            decl.type_().to_owned(),
                            new_val,
                        );
                        let fv = decl.fvar_id();
                        self.updated_lets.push((fvar_hash_index(fv), fv.to_owned(), d.clone()));
                        d
                    };
                    let fv = decl.fvar_id();
                    let (added_scope, added_cand) = if self.current_jp.is_some() {
                        (self.scope.insert(fv), self.candidates.insert(fv).then(|| fv.to_owned()))
                    } else {
                        (false, None)
                    };
                    let k = c.k().to_owned();
                    frames.push(Frame::Let { orig: code, new_decl, added_cand, added_scope });
                    k
                }
                LcnfCodeView::Jp(c) => {
                    let decl = c.decl();
                    let jp_id = decl.fvar_id().to_owned();
                    let saved_jp = self.current_jp.replace(jp_id.clone());
                    self.fvar_map.insert(jp_id.clone(), LeanOrderFVarMap::new());
                    let saved_scope = std::mem::replace(&mut self.scope, LocalFVarSet::new());
                    let ps = decl.params();
                    let mut added_param_cands: SmallVec<[Obj<FVarId>; 8]> = SmallVec::with_capacity(ps.len());
                    for i in 0..ps.len() {
                        let pfv = ps.get(i).unwrap().fvar_id();
                        self.scope.insert(pfv);
                        if self.candidates.insert(pfv) {
                            added_param_cands.push(pfv.to_owned());
                        }
                    }
                    let Some(new_val) = self.go(rt, decl.value().to_owned())? else {
                        return Ok(None);
                    };
                    let add_params: SmallVec<[Obj<LcnfParam>; 8]> = self
                        .fvar_map
                        .get(jp_id.borrow())
                        .expect("jp fvarMap")
                        .iter_lean_order()
                        .map(|(_, p)| p.clone())
                        .collect();
                    let new_decl = if add_params.is_empty() {
                        if new_val.borrow().same(decl.value()) {
                            decl.to_owned()
                        } else {
                            let d = Obj::<LcnfFunDecl>::new(
                                jp_id.clone(),
                                decl.binder_name().to_owned(),
                                ps.to_owned(),
                                decl.type_().to_owned(),
                                new_val,
                            );
                            self.updated_funs.push((fvar_hash_index(jp_id.borrow()), jp_id.clone(), d.clone()));
                            d
                        }
                    } else {
                        let mut new_ty = decl.type_().to_owned();
                        for p in add_params.iter().rev() {
                            new_ty = super::terms::mk_binding(
                                rt,
                                super::terms::FORALL,
                                p.borrow().binder_name().to_owned(),
                                p.borrow().type_().to_owned(),
                                new_ty,
                                0,
                            )?;
                        }
                        let mut all_params: Vec<Obj<LcnfParam>> = Vec::with_capacity(add_params.len() + ps.len());
                        all_params.extend(add_params);
                        for i in 0..ps.len() {
                            all_params.push(ps.get(i).unwrap().to_owned());
                        }
                        self.pending_param_types.insert(jp_id.clone(), new_ty.clone());
                        let d = Obj::<LcnfFunDecl>::new(
                            jp_id.clone(),
                            decl.binder_name().to_owned(),
                            Obj::array_of(all_params.into_iter()),
                            new_ty,
                            new_val,
                        );
                        self.updated_funs.push((fvar_hash_index(jp_id.borrow()), jp_id.clone(), d.clone()));
                        d
                    };
                    for pfv in added_param_cands {
                        self.candidates.remove(pfv.borrow());
                    }
                    self.scope = saved_scope;
                    self.current_jp = saved_jp;
                    if self.merge_jp_context_if_necessary(jp_id.borrow()).is_none() {
                        return Ok(None);
                    }
                    let (added_scope, added_cand) = if self.current_jp.is_some() {
                        (self.scope.insert(jp_id.borrow()), self.candidates.insert(jp_id.borrow()).then_some(jp_id))
                    } else {
                        (false, None)
                    };
                    let k = c.k().to_owned();
                    frames.push(Frame::Jp { orig: code, new_decl, added_cand, added_scope });
                    k
                }
                LcnfCodeView::Fun(c) => {
                    let decl = c.decl();
                    let saved_jp = self.current_jp.take();
                    let saved_cands = std::mem::replace(&mut self.candidates, LocalFVarSet::new());
                    let saved_scope = std::mem::replace(&mut self.scope, LocalFVarSet::new());
                    let Some(new_val) = self.go(rt, decl.value().to_owned())? else {
                        return Ok(None);
                    };
                    self.scope = saved_scope;
                    self.candidates = saved_cands;
                    self.current_jp = saved_jp;
                    let new_decl = if new_val.borrow().same(decl.value()) {
                        decl.to_owned()
                    } else {
                        let fv = decl.fvar_id();
                        let d = Obj::<LcnfFunDecl>::new(
                            fv.to_owned(),
                            decl.binder_name().to_owned(),
                            decl.params().to_owned(),
                            decl.type_().to_owned(),
                            new_val,
                        );
                        self.updated_funs.push((fvar_hash_index(fv), fv.to_owned(), d.clone()));
                        d
                    };
                    let fv = decl.fvar_id();
                    let (added_scope, added_cand) = if self.current_jp.is_some() {
                        (self.scope.insert(fv), self.candidates.insert(fv).then(|| fv.to_owned()))
                    } else {
                        (false, None)
                    };
                    let k = c.k().to_owned();
                    frames.push(Frame::Fun { orig: code, new_decl, added_cand, added_scope });
                    k
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    let old_discr = cs.discr();
                    let Some(new_discr) = self.go_fvar(old_discr) else {
                        return Ok(None);
                    };
                    let alts_ref = cs.alts();
                    let n = alts_ref.len();
                    let mut new_alts: Option<Vec<Obj<LcnfAlt>>> = None;
                    for i in 0..n {
                        let alt = alts_ref.get(i).unwrap();
                        let mut added_alt_cands: SmallVec<[Obj<FVarId>; 8]> = SmallVec::new();
                        let mut added_alt_scope: SmallVec<[Obj<FVarId>; 8]> = SmallVec::new();
                        if self.current_jp.is_some() {
                            if let LcnfAltView::Alt(a) = alt.view() {
                                let ps = a.params();
                                for j in 0..ps.len() {
                                    let pfv = ps.get(j).unwrap().fvar_id();
                                    if self.scope.insert(pfv) {
                                        added_alt_scope.push(pfv.to_owned());
                                    }
                                    if self.candidates.insert(pfv) {
                                        added_alt_cands.push(pfv.to_owned());
                                    }
                                }
                            }
                        }
                        let old_k = match alt.view() {
                            LcnfAltView::Alt(a) => a.code(),
                            LcnfAltView::CtorAlt(a) => a.code(),
                            LcnfAltView::Default(a) => a.code(),
                        };
                        let Some(new_k) = self.go(rt, old_k.to_owned())? else {
                            return Ok(None);
                        };
                        for pfv in added_alt_cands {
                            self.candidates.remove(pfv.borrow());
                        }
                        for pfv in added_alt_scope {
                            self.scope.remove(pfv.borrow());
                        }
                        if !new_k.borrow().same(old_k) {
                            let vec = new_alts.get_or_insert_with(|| {
                                (0..i).map(|j| alts_ref.get(j).unwrap().to_owned()).collect()
                            });
                            let new_alt = match alt.view() {
                                LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(
                                    a.ctor_name().to_owned(),
                                    a.params().to_owned(),
                                    new_k,
                                ),
                                LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), new_k),
                                LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(new_k),
                            };
                            vec.push(new_alt);
                        } else if let Some(vec) = new_alts.as_mut() {
                            vec.push(alt.to_owned());
                        }
                    }
                    if new_discr.borrow().same(old_discr) && new_alts.is_none() {
                        break code;
                    }
                    let alts_obj = match new_alts {
                        Some(vec) => Obj::array_of(vec.into_iter()),
                        None => alts_ref.to_owned(),
                    };
                    let new_cs = Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        cs.result_type().to_owned(),
                        new_discr,
                        alts_obj,
                    );
                    break Obj::<LcnfCode>::cases(new_cs);
                }
                LcnfCodeView::Jmp(j) => {
                    let fn_id = j.fvar_id();
                    let old_args = j.args();
                    let Some(mapped_args) = self.map_args(rt, old_args)? else {
                        return Ok(None);
                    };
                    let Some(jp_trans) = self.fvar_map.get(fn_id) else {
                        return Ok(None);
                    };
                    if jp_trans.is_empty() {
                        if mapped_args.borrow().same(old_args) {
                            break code;
                        }
                        break Obj::<LcnfCode>::jmp(fn_id.to_owned(), mapped_args);
                    }
                    let add_fvars: SmallVec<[Obj<FVarId>; 8]> =
                        jp_trans.iter_lean_order().map(|(k, _)| k.clone()).collect();
                    let mut final_args: Vec<Obj<LcnfArg>> =
                        Vec::with_capacity(add_fvars.len() + mapped_args.borrow().len());
                    if self.current_jp.is_some() {
                        for fv in add_fvars {
                            let Some(rep) = self.go_fvar(fv.borrow()) else {
                                return Ok(None);
                            };
                            final_args.push(Obj::<LcnfArg>::fvar(rep));
                        }
                    } else {
                        for fv in add_fvars {
                            final_args.push(Obj::<LcnfArg>::fvar(fv));
                        }
                    }
                    let mref = mapped_args.borrow();
                    for i in 0..mref.len() {
                        final_args.push(mref.get(i).unwrap().to_owned());
                    }
                    break Obj::<LcnfCode>::jmp(fn_id.to_owned(), Obj::array_of(final_args.into_iter()));
                }
                LcnfCodeView::Return(r) => {
                    let old_var = r.fvar_id();
                    let Some(new_var) = self.go_fvar(old_var) else {
                        return Ok(None);
                    };
                    if new_var.borrow().same(old_var) {
                        break code;
                    }
                    break Obj::<LcnfCode>::return_(new_var);
                }
                LcnfCodeView::Unreach(_) => break code,
                _ => return Ok(None),
            };
            code = next;
        };

        while let Some(frame) = frames.pop() {
            match frame {
                Frame::Let { orig, new_decl, added_cand, added_scope } => {
                    if let Some(fv) = added_cand {
                        self.candidates.remove(fv.borrow());
                    }
                    let LcnfCodeView::Let(c) = orig.borrow().view() else { unreachable!() };
                    if added_scope {
                        self.scope.remove(c.decl().fvar_id());
                    }
                    cur = if new_decl.borrow().same(c.decl()) && cur.borrow().same(c.k()) {
                        orig
                    } else {
                        Obj::<LcnfCode>::let_(new_decl, cur)
                    };
                }
                Frame::Jp { orig, new_decl, added_cand, added_scope } => {
                    if let Some(fv) = added_cand {
                        self.candidates.remove(fv.borrow());
                    }
                    let LcnfCodeView::Jp(c) = orig.borrow().view() else { unreachable!() };
                    if added_scope {
                        self.scope.remove(c.decl().fvar_id());
                    }
                    cur = if new_decl.borrow().same(c.decl()) && cur.borrow().same(c.k()) {
                        orig
                    } else {
                        Obj::<LcnfCode>::jp(new_decl, cur)
                    };
                }
                Frame::Fun { orig, new_decl, added_cand, added_scope } => {
                    if let Some(fv) = added_cand {
                        self.candidates.remove(fv.borrow());
                    }
                    let LcnfCodeView::Fun(c) = orig.borrow().view() else { unreachable!() };
                    if added_scope {
                        self.scope.remove(c.decl().fvar_id());
                    }
                    cur = if new_decl.borrow().same(c.decl()) && cur.borrow().same(c.k()) {
                        orig
                    } else {
                        Obj::<LcnfCode>::fun(new_decl, cur)
                    };
                }
            }
        }
        Ok(Some(cur))
    }
}

lean_rt::prim! {
    fn lcnf_join_point_extend_go[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfJoinPointExtendGo => (code, ext_ctx, ext_st, scope_st, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfCode>> {
        let root_empty = ext_ctx.current_jp().get().is_none()
            && matches!(ext_ctx.candidates().view(), TreeImplView::Leaf)
            && ext_st.with_value(rt, |m| m.size().small() == Some(0))
            && scope_st.with_value(rt, |t| matches!(t.view(), TreeImplView::Leaf));
        if !root_empty {
            return rt.fallback_fn((code, ext_ctx, ext_st, scope_st, c_ctx, c_st, core_ctx, core_st, w));
        }
        let (lctx, next_idx_opt) = c_st.with_value(rt, |st| {
            let lctx = st.lctx().to_owned();
            (lctx, st.next_idx().small())
        });
        let (ngen_prefix, ngen_idx_opt) = core_st.with_value(rt, |st| {
            let ng = st.ngen();
            (ng.name_prefix().to_owned(), ng.idx().small())
        });
        let (Some(next_idx), Some(ngen_idx)) = (next_idx_opt, ngen_idx_opt) else {
            return rt.fallback_fn((code, ext_ctx, ext_st, scope_st, c_ctx, c_st, core_ctx, core_st, w));
        };
        let mut ctx = JpExtendCtx {
            lctx,
            ngen_prefix,
            ngen_idx,
            ngen_dirty: false,
            next_idx,
            next_idx_dirty: false,
            y_base: lean_rt::name::mk_str(Obj::<Name>::anonymous_impl(), "_y"),
            current_jp: None,
            candidates: LocalFVarSet::new(),
            scope: LocalFVarSet::new(),
            fvar_map: FVarTable::new(),
            new_params: Vec::new(),
            pending_param_types: FVarTable::new(),
            updated_lets: Vec::new(),
            updated_funs: Vec::new(),
        };
        let Some(new_code) = ctx.go(rt, code.clone())? else {
            drop(ctx);
            return rt.fallback_fn((code, ext_ctx, ext_st, scope_st, c_ctx, c_st, core_ctx, core_st, w));
        };
        let JpExtendCtx {
            ngen_dirty,
            ngen_idx,
            next_idx_dirty,
            next_idx,
            new_params,
            updated_lets,
            updated_funs,
            ..
        } = ctx;
        if ngen_dirty {
            core_st.modify(rt, |st| {
                let mut sm = st.into_mut();
                sm.update_ngen(|ng| {
                    let mut ngm = ng.into_mut();
                    ngm.set_idx(Obj::small(ngen_idx));
                    ngm.into_obj()
                });
                (sm.into_obj(), ())
            })?;
        }
        if next_idx_dirty {
            c_st.modify(rt, |st| {
                let mut sm = st.into_mut();
                sm.set_next_idx(Obj::small(next_idx));
                (sm.into_obj(), ())
            })?;
        }
        apply_lctx_erase_and_upsert(
            rt,
            c_st,
            0,
            LCtxEraseBatch::default(),
            new_params,
            updated_lets,
            updated_funs,
        )?;
        Ok(Obj::<EstOut<Any, Any, LcnfCode>>::ok(new_code))
    }
}


// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.Decl.floatLetIn (whole-pass pure Rust FloatLetIn)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum FloatArm {
    Unknown,
    Dont,
    Arm(usize),
}


#[inline]
fn attach_code_decls_slice(decls: &[Obj<LcnfCodeDecl>], mut code: Obj<LcnfCode>) -> Obj<LcnfCode> {
    for d in decls.iter().rev() {
        code = match d.borrow().view() {
            LcnfCodeDeclView::Let(ld) => Obj::<LcnfCode>::let_(ld.decl().to_owned(), code),
            LcnfCodeDeclView::Fun(fd) => Obj::<LcnfCode>::fun(fd.decl().to_owned(), code),
            LcnfCodeDeclView::Jp(fd) => Obj::<LcnfCode>::jp(fd.decl().to_owned(), code),
            _ => unreachable!(),
        };
    }
    code
}

#[inline]
fn is_est_or_st_out(name: Ref<'_, Name>) -> bool {
    match name.view() {
        NameView::Str(s) if s.str().bytes() == b"Out" => match s.pre().view() {
            NameView::Str(p) => {
                matches!(p.pre().view(), NameView::Anonymous)
                    && (p.str().bytes() == b"EST" || p.str().bytes() == b"ST")
            }
            _ => false,
        },
        _ => false,
    }
}

#[inline]
fn has_float_trace_option(core_ctx: Ref<'_, lean_rt::views::CoreContext>) -> bool {
    core_ctx.to_cold().options().has_trace()
}

struct FloatLetInCtx {
    env: Obj<Any>,
    erase: LCtxEraseBatch,
    updated_funs: Vec<(usize, Obj<FVarId>, Obj<LcnfFunDecl>)>,
    borrows_cache: HashTable<(u64, Obj<Name>, Option<SmallVec<[bool; 8]>>)>,
    interner: FVarInterner,
    /// Reusable flat lookup from interned `FVarId` (`u32`) to current `Cases` decl index (`u32::MAX` = absent).
    var_to_idx: Vec<u32>,
    /// Lazy memoized free `FVarId`s (as interned `BitSet`) of `Fun`, `Jp`, and `Cases` arm bodies,
    /// keyed by `LcnfCode` `ObjId`, keeping nested `Fun`/`Jp`/`Cases` free-var queries strictly O(N).
    free_fvars_cache: FxHashMap<ObjId, (Obj<LcnfCode>, BitSet)>,
}

impl FloatLetInCtx {
    #[inline]
    fn get_or_compute_free_fvars<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
    ) -> R<Option<ObjId>> {
        let id = code.id();
        if !self.free_fvars_cache.contains_key(&id) {
            let Some(free_set) = self.compute_free_fvars(rt, code)? else {
                return Ok(None);
            };
            self.free_fvars_cache.insert(id, (code.to_owned(), free_set));
        }
        Ok(Some(id))
    }

    fn merge_cached_with_params<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
        params: Option<Ref<'_, Array<LcnfParam>>>,
        bound: &mut BitSet,
        free: &mut BitSet,
    ) -> R<bool> {
        let Some(inner_id) = self.get_or_compute_free_fvars(rt, code)? else {
            return Ok(false);
        };
        let mut added_params: SmallVec<[u32; 8]> = SmallVec::new();
        if let Some(ps) = params {
            for i in 0..ps.len() {
                let pid = self.interner.intern(ps.get(i).unwrap().fvar_id());
                if bound.insert(pid) {
                    added_params.push(pid);
                }
            }
        }
        if let Some((_, cached)) = self.free_fvars_cache.get(&inner_id) {
            free.union_minus(cached, bound);
        }
        for pid in added_params {
            bound.remove(pid);
        }
        Ok(true)
    }

    /// Compute the free `FVarId`s of `body` as an interned `BitSet`, memoizing every nested
    /// `Fun`, `Jp`, and `Cases` arm in `free_fvars_cache`.
    fn compute_free_fvars<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut cur: Ref<'_, LcnfCode>,
    ) -> R<Option<BitSet>> {
        let mut bound = BitSet::default();
        let mut free = BitSet::default();
        loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    let d = c.decl();
                    let ok = for_fvar_expr(rt, d.type_(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        if !bound.contains(id) {
                            free.insert(id);
                        }
                    })? && for_fvar_let_value(rt, d.value(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        if !bound.contains(id) {
                            free.insert(id);
                        }
                    })?;
                    if !ok {
                        return Ok(None);
                    }
                    let bid = self.interner.intern(d.fvar_id());
                    bound.insert(bid);
                    cur = c.k();
                }
                LcnfCodeView::Fun(c) => {
                    let d = c.decl();
                    let ok = for_fvar_expr(rt, d.type_(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        if !bound.contains(id) {
                            free.insert(id);
                        }
                    })? && for_fvar_params(rt, d.params(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        if !bound.contains(id) {
                            free.insert(id);
                        }
                    })?;
                    if !ok || !self.merge_cached_with_params(rt, d.value(), Some(d.params()), &mut bound, &mut free)? {
                        return Ok(None);
                    }
                    let bid = self.interner.intern(d.fvar_id());
                    bound.insert(bid);
                    cur = c.k();
                }
                LcnfCodeView::Jp(c) => {
                    let d = c.decl();
                    let ok = for_fvar_expr(rt, d.type_(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        if !bound.contains(id) {
                            free.insert(id);
                        }
                    })? && for_fvar_params(rt, d.params(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        if !bound.contains(id) {
                            free.insert(id);
                        }
                    })?;
                    if !ok || !self.merge_cached_with_params(rt, d.value(), Some(d.params()), &mut bound, &mut free)? {
                        return Ok(None);
                    }
                    let bid = self.interner.intern(d.fvar_id());
                    bound.insert(bid);
                    cur = c.k();
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    let ok = for_fvar_expr(rt, cs.result_type(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        if !bound.contains(id) {
                            free.insert(id);
                        }
                    })?;
                    if !ok {
                        return Ok(None);
                    }
                    let dv = self.interner.intern(cs.discr());
                    if !bound.contains(dv) {
                        free.insert(dv);
                    }
                    let alts = cs.alts();
                    for i in 0..alts.len() {
                        match alts.get(i).unwrap().view() {
                            LcnfAltView::Alt(a) => {
                                let ok = for_fvar_params(rt, a.params(), &mut |fv| {
                                    let id = self.interner.intern(fv);
                                    if !bound.contains(id) {
                                        free.insert(id);
                                    }
                                })?;
                                if !ok || !self.merge_cached_with_params(rt, a.code(), Some(a.params()), &mut bound, &mut free)? {
                                    return Ok(None);
                                }
                            }
                            LcnfAltView::Default(a) => {
                                if !self.merge_cached_with_params(rt, a.code(), None, &mut bound, &mut free)? {
                                    return Ok(None);
                                }
                            }
                            LcnfAltView::CtorAlt(a) => {
                                if !self.merge_cached_with_params(rt, a.code(), None, &mut bound, &mut free)? {
                                    return Ok(None);
                                }
                            }
                        }
                    }
                    break;
                }
                LcnfCodeView::Jmp(j) => {
                    let jv = self.interner.intern(j.fvar_id());
                    if !bound.contains(jv) {
                        free.insert(jv);
                    }
                    let ok = for_fvar_args(rt, j.args(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        if !bound.contains(id) {
                            free.insert(id);
                        }
                    })?;
                    if !ok {
                        return Ok(None);
                    }
                    break;
                }
                LcnfCodeView::Return(r) => {
                    let rv = self.interner.intern(r.fvar_id());
                    if !bound.contains(rv) {
                        free.insert(rv);
                    }
                    break;
                }
                LcnfCodeView::Unreach(u) => {
                    let ok = for_fvar_expr(rt, u.type_(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        if !bound.contains(id) {
                            free.insert(id);
                        }
                    })?;
                    if !ok {
                        return Ok(None);
                    }
                    break;
                }
                _ => return Ok(None),
            }
        }
        Ok(Some(free))
    }

    fn visit_cached_code_fvars<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
        f: &mut impl FnMut(u32),
    ) -> R<bool> {
        let Some(id) = self.get_or_compute_free_fvars(rt, code)? else {
            return Ok(false);
        };
        if let Some((_, free_set)) = self.free_fvars_cache.get(&id) {
            free_set.for_each_one(f);
        }
        Ok(true)
    }

    fn visit_cached_code_decl_fvars<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        decl: Ref<'_, LcnfCodeDecl>,
        f: &mut impl FnMut(u32),
    ) -> R<bool> {
        match decl.view() {
            LcnfCodeDeclView::Let(x) => {
                let d = x.decl();
                let ok = for_fvar_expr(rt, d.type_(), &mut |fv| {
                    if let Some(id) = self.interner.get(fv) {
                        f(id);
                    }
                })? && for_fvar_let_value(rt, d.value(), &mut |fv| {
                    if let Some(id) = self.interner.get(fv) {
                        f(id);
                    }
                })?;
                Ok(ok)
            }
            LcnfCodeDeclView::Fun(x) => {
                let d = x.decl();
                let ok = for_fvar_expr(rt, d.type_(), &mut |fv| {
                    if let Some(id) = self.interner.get(fv) {
                        f(id);
                    }
                })? && for_fvar_params(rt, d.params(), &mut |fv| {
                    if let Some(id) = self.interner.get(fv) {
                        f(id);
                    }
                })?;
                if !ok {
                    return Ok(false);
                }
                self.visit_cached_code_fvars(rt, d.value(), f)
            }
            LcnfCodeDeclView::Jp(x) => {
                let d = x.decl();
                let ok = for_fvar_expr(rt, d.type_(), &mut |fv| {
                    if let Some(id) = self.interner.get(fv) {
                        f(id);
                    }
                })? && for_fvar_params(rt, d.params(), &mut |fv| {
                    if let Some(id) = self.interner.get(fv) {
                        f(id);
                    }
                })?;
                if !ok {
                    return Ok(false);
                }
                self.visit_cached_code_fvars(rt, d.value(), f)
            }
            _ => Ok(false),
        }
    }

    fn visit_cached_alt_fvars<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        alt: Ref<'_, LcnfAlt>,
        f: &mut impl FnMut(u32),
    ) -> R<bool> {
        match alt.view() {
            LcnfAltView::Alt(a) => {
                let ok = for_fvar_params(rt, a.params(), &mut |fv| {
                    if let Some(id) = self.interner.get(fv) {
                        f(id);
                    }
                })?;
                if !ok {
                    return Ok(false);
                }
                self.visit_cached_code_fvars(rt, a.code(), f)
            }
            LcnfAltView::Default(a) => self.visit_cached_code_fvars(rt, a.code(), f),
            LcnfAltView::CtorAlt(a) => self.visit_cached_code_fvars(rt, a.code(), f),
        }
    }

    fn visit_let_value<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        val: Ref<'_, LcnfLetValue>,
        owned: &mut BitSet,
    ) -> R<Option<bool>> {
        #[inline]
        fn visit_arg(interner: &mut FVarInterner, owned: &mut BitSet, arg: Ref<'_, LcnfArg>, borrowed: bool) -> bool {
            let LcnfArgView::Fvar(f) = arg.view() else { return false; };
            let id = interner.intern(f.fvar_id());
            let res = owned.contains(id);
            if !borrowed {
                owned.insert(id);
            }
            res
        }
        match val.view() {
            LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => Ok(Some(false)),
            LcnfLetValueView::Proj(p) => {
                let hit = self.interner.get(p.struct_()).is_some_and(|id| owned.contains(id));
                Ok(Some(hit))
            }
            LcnfLetValueView::Fvar(f) => {
                let id = self.interner.intern(f.fvar_id());
                let mut res = owned.contains(id);
                owned.insert(id);
                let args = f.args();
                for i in 0..args.len() {
                    if visit_arg(&mut self.interner, owned, args.get(i).unwrap(), false) {
                        res = true;
                    }
                }
                Ok(Some(res))
            }
            LcnfLetValueView::Const(c) => {
                let dn = c.decl_name();
                let h = lean_rt::name::hash(dn);
                let borrows_opt = if let Some((_, _, cached)) = self
                    .borrows_cache
                    .find(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(dn) || lean_rt::name::eq(k.borrow(), dn)))
                {
                    cached.clone()
                } else {
                    let Some(res) = super::env::compiler::lookup_impure_sig_borrows_in_env(rt, self.env.borrow(), dn)? else {
                        return Ok(None);
                    };
                    self.borrows_cache
                        .insert_unique(h, (h, dn.to_owned(), res.clone()), |&(eh, _, _)| eh);
                    res
                };
                let args = c.args();
                let mut res = false;
                if let Some(borrows) = borrows_opt {
                    let np = borrows.len();
                    for i in 0..args.len() {
                        let borrowed = i < np && borrows[i];
                        if visit_arg(&mut self.interner, owned, args.get(i).unwrap(), borrowed) {
                            res = true;
                        }
                    }
                } else {
                    for i in 0..args.len() {
                        if visit_arg(&mut self.interner, owned, args.get(i).unwrap(), false) {
                            res = true;
                        }
                    }
                }
                Ok(Some(res))
            }
            _ => Ok(None),
        }
    }

    fn go<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Obj<LcnfCode>,
        c_st: Ref<'_, StRef<CompilerMState>>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> R<Option<Obj<LcnfCode>>> {
        self.go_with_decls(rt, code, Vec::new(), c_st, core_st)
    }

    fn go_fun_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        fd: Ref<'_, LcnfFunDecl>,
        c_st: Ref<'_, StRef<CompilerMState>>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> R<Option<Option<Obj<LcnfFunDecl>>>> {
        let old_val = fd.value();
        let Some(new_val) = self.go(rt, old_val.to_owned(), c_st, core_st)? else {
            return Ok(None);
        };
        if new_val.borrow().same(old_val) {
            return Ok(Some(None));
        }
        let d = Obj::<LcnfFunDecl>::new(
            fd.fvar_id().to_owned(),
            fd.binder_name().to_owned(),
            fd.params().to_owned(),
            fd.type_().to_owned(),
            new_val,
        );
        let fv = fd.fvar_id();
        self.updated_funs.push((fvar_hash_index(fv), fv.to_owned(), d.clone()));
        Ok(Some(Some(d)))
    }

    fn go_with_decls<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut code: Obj<LcnfCode>,
        mut decls: Vec<Obj<LcnfCodeDecl>>,
        c_st: Ref<'_, StRef<CompilerMState>>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> R<Option<Obj<LcnfCode>>> {
        // `decls` holds declarations in oldest-first order (`push`). Re-run `go` on any `Fun`/`Jp`
        // floated down from an enclosing `Cases` because `FloatLetIn` is not idempotent when `owned`
        // conflicts unblock further floating on a second pass (matching Lean's `attachCodeDecls` + `go`).
        for d in &mut decls {
            let replacement = match d.borrow().view() {
                LcnfCodeDeclView::Jp(c) => {
                    let Some(upd) = self.go_fun_decl(rt, c.decl(), c_st, core_st)? else {
                        return Ok(None);
                    };
                    upd.map(Obj::<LcnfCodeDecl>::jp)
                }
                LcnfCodeDeclView::Fun(c) => {
                    let Some(upd) = self.go_fun_decl(rt, c.decl(), c_st, core_st)? else {
                        return Ok(None);
                    };
                    upd.map(Obj::<LcnfCodeDecl>::fun)
                }
                _ => None,
            };
            if let Some(rep) = replacement {
                *d = rep;
            }
        }
        loop {
            let next = match code.borrow().view() {
                LcnfCodeView::Let(c) => {
                    decls.push(Obj::<LcnfCodeDecl>::let_(c.decl().to_owned()));
                    c.k().to_owned()
                }
                LcnfCodeView::Jp(c) => {
                    let fd = c.decl();
                    let Some(upd) = self.go_fun_decl(rt, fd, c_st, core_st)? else {
                        return Ok(None);
                    };
                    decls.push(Obj::<LcnfCodeDecl>::jp(upd.unwrap_or_else(|| fd.to_owned())));
                    c.k().to_owned()
                }
                LcnfCodeView::Fun(c) => {
                    let fd = c.decl();
                    let Some(upd) = self.go_fun_decl(rt, fd, c_st, core_st)? else {
                        return Ok(None);
                    };
                    decls.push(Obj::<LcnfCodeDecl>::fun(upd.unwrap_or_else(|| fd.to_owned())));
                    c.k().to_owned()
                }
                LcnfCodeView::Jmp(_) | LcnfCodeView::Return(_) | LcnfCodeView::Unreach(_) => {
                    if decls.is_empty() {
                        return Ok(Some(code));
                    }
                    // `decls` is oldest-first (`push`), so `attach_code_decls_slice` wraps newest innermost.
                    return Ok(Some(attach_code_decls_slice(&decls, code)));
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    let alts_ref = cs.alts();
                    let num_alts = alts_ref.len();
                    if decls.is_empty() {
                        let mut new_alts: Option<Vec<Obj<LcnfAlt>>> = None;
                        for i in 0..num_alts {
                            let alt = alts_ref.get(i).unwrap();
                            let old_k = match alt.view() {
                                LcnfAltView::Alt(a) => a.code(),
                                LcnfAltView::CtorAlt(a) => a.code(),
                                LcnfAltView::Default(a) => a.code(),
                            };
                            let Some(new_k) = self.go(rt, old_k.to_owned(), c_st, core_st)? else {
                                return Ok(None);
                            };
                            if !new_k.borrow().same(old_k) {
                                let vec = new_alts.get_or_insert_with(|| {
                                    (0..i).map(|j| alts_ref.get(j).unwrap().to_owned()).collect()
                                });
                                let na = match alt.view() {
                                    LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(
                                        a.ctor_name().to_owned(),
                                        a.params().to_owned(),
                                        new_k,
                                    ),
                                    LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), new_k),
                                    LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(new_k),
                                };
                                vec.push(na);
                            } else if let Some(vec) = new_alts.as_mut() {
                                vec.push(alt.to_owned());
                            }
                        }
                        if let Some(vec) = new_alts {
                            let new_cs = Obj::<LcnfCases>::new(
                                cs.type_name().to_owned(),
                                cs.result_type().to_owned(),
                                cs.discr().to_owned(),
                                Obj::array_of(vec.into_iter()),
                            );
                            return Ok(Some(Obj::<LcnfCode>::cases(new_cs)));
                        }
                        return Ok(Some(code));
                    }

                    // Fast path: for EST.Out / ST.Out, Lean sets every decision to `Dont`
                    // (no decl is erased and none is floated into any arm). Skip idx_map,
                    // alt scanning, and decl dependency scanning completely!
                    if is_est_or_st_out(cs.type_name()) {
                        let mut new_alts: Option<Vec<Obj<LcnfAlt>>> = None;
                        for arm_idx in 0..num_alts {
                            let alt = alts_ref.get(arm_idx).unwrap();
                            let old_k = match alt.view() {
                                LcnfAltView::Alt(a) => a.code(),
                                LcnfAltView::CtorAlt(a) => a.code(),
                                LcnfAltView::Default(a) => a.code(),
                            };
                            let Some(fused) = self.go(rt, old_k.to_owned(), c_st, core_st)? else {
                                return Ok(None);
                            };
                            if !fused.borrow().same(old_k) {
                                let vec = new_alts.get_or_insert_with(|| {
                                    (0..arm_idx).map(|j| alts_ref.get(j).unwrap().to_owned()).collect()
                                });
                                let na = match alt.view() {
                                    LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(
                                        a.ctor_name().to_owned(),
                                        a.params().to_owned(),
                                        fused,
                                    ),
                                    LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), fused),
                                    LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(fused),
                                };
                                vec.push(na);
                            } else if let Some(vec) = new_alts.as_mut() {
                                vec.push(alt.to_owned());
                            }
                        }
                        let new_cases = match new_alts {
                            Some(vec) => {
                                let new_cs = Obj::<LcnfCases>::new(
                                    cs.type_name().to_owned(),
                                    cs.result_type().to_owned(),
                                    cs.discr().to_owned(),
                                    Obj::array_of(vec.into_iter()),
                                );
                                Obj::<LcnfCode>::cases(new_cs)
                            }
                            None => code,
                        };
                        return Ok(Some(attach_code_decls_slice(&decls, new_cases)));
                    }

                    // Reverse decls to match Lean's `BaseFloatM.decls` list (newest at index 0).
                    decls.reverse();
                    let nd = decls.len();
                    let mut decl_ids: SmallVec<[u32; 16]> = SmallVec::with_capacity(nd);
                    for d in &decls {
                        decl_ids.push(self.interner.intern(code_decl_fvar_id(d.borrow())));
                    }
                    let mut decisions: Vec<FloatArm> = vec![FloatArm::Unknown; nd];
                    let mut owned = BitSet::default();
                    for (i, d) in decls.iter().enumerate() {
                        if let LcnfCodeDeclView::Let(ld) = d.borrow().view() {
                            let Some(ign) = float_ignore_fast(rt, ld.decl(), c_st, core_st)? else {
                                return Ok(None);
                            };
                            if ign {
                                decisions[i] = FloatArm::Dont;
                                continue;
                            }
                            let Some(dont) = self.visit_let_value(rt, ld.decl().value(), &mut owned)? else {
                                return Ok(None);
                            };
                            if dont {
                                decisions[i] = FloatArm::Dont;
                            }
                        }
                    }
                    let needed_len = self.interner.next_id as usize;
                    let mut var_to_idx = std::mem::take(&mut self.var_to_idx);
                    if var_to_idx.len() < needed_len {
                        var_to_idx.resize(needed_len, u32::MAX);
                    }
                    for (i, &id) in decl_ids.iter().enumerate() {
                        var_to_idx[id as usize] = i as u32;
                    }
                    let vti_len = var_to_idx.len();
                    if let Some(did) = self.interner.get(cs.discr()) {
                        let u = did as usize;
                        if u < vti_len {
                            let di = var_to_idx[u];
                            if di != u32::MAX {
                                decisions[di as usize] = FloatArm::Dont;
                            }
                        }
                    }
                    let mut bail = false;
                    for arm_idx in 0..num_alts {
                        let alt = alts_ref.get(arm_idx).unwrap();
                        let planned = FloatArm::Arm(arm_idx);
                        let ok = self.visit_cached_alt_fvars(rt, alt, &mut |id| {
                            let u = id as usize;
                            if u < vti_len {
                                let i = var_to_idx[u];
                                if i != u32::MAX {
                                    let i = i as usize;
                                    match decisions[i] {
                                        FloatArm::Unknown => decisions[i] = planned,
                                        cur if cur != planned => decisions[i] = FloatArm::Dont,
                                        _ => {}
                                    }
                                }
                            }
                        })?;
                        if !ok {
                            bail = true;
                            break;
                        }
                    }

                    // `goCases`: iterate `decls` newest-first; prepend into `remainders` / `arm_decls[k]`
                    // (push onto Vec and reverse at attach time -> oldest-first!).
                    // Track how many later indices `j > i` are still not `Dont`: once 0, no further
                    // dependency scanning can change any decision.
                    let mut non_dont_after = decisions.iter().filter(|&&x| x != FloatArm::Dont).count();
                    let mut remainders: Vec<Obj<LcnfCodeDecl>> = Vec::new();
                    let mut arm_decls: Vec<Vec<Obj<LcnfCodeDecl>>> = (0..num_alts).map(|_| Vec::new()).collect();
                    if !bail {
                        if non_dont_after == 0 {
                            remainders = decls;
                        } else {
                            for (i, d) in decls.iter().enumerate() {
                                let dec = decisions[i];
                                if dec != FloatArm::Dont {
                                    non_dont_after -= 1;
                                }
                                match dec {
                                    FloatArm::Unknown => match d.borrow().view() {
                                        LcnfCodeDeclView::Let(ld) => self.erase.lets.push(ld.decl().fvar_id().to_owned()),
                                        LcnfCodeDeclView::Fun(fd) => self.erase.erase_fun_decl(fd.decl()),
                                        LcnfCodeDeclView::Jp(fd) => self.erase.erase_fun_decl(fd.decl()),
                                        _ => {
                                            bail = true;
                                            break;
                                        }
                                    },
                                    FloatArm::Dont => {
                                        if non_dont_after > 0 {
                                            let ok = self.visit_cached_code_decl_fvars(rt, d.borrow(), &mut |id| {
                                                let u = id as usize;
                                                if u < vti_len {
                                                    let j = var_to_idx[u];
                                                    if j != u32::MAX {
                                                        let j = j as usize;
                                                        if j > i && decisions[j] != FloatArm::Dont {
                                                            decisions[j] = FloatArm::Dont;
                                                            non_dont_after -= 1;
                                                        }
                                                    }
                                                }
                                            })?;
                                            if !ok {
                                                bail = true;
                                                break;
                                            }
                                        }
                                        remainders.push(d.clone());
                                    }
                                    FloatArm::Arm(arm_idx) => {
                                        if non_dont_after > 0 {
                                            let target = FloatArm::Arm(arm_idx);
                                            let ok = self.visit_cached_code_decl_fvars(rt, d.borrow(), &mut |id| {
                                                let u = id as usize;
                                                if u < vti_len {
                                                    let j = var_to_idx[u];
                                                    if j != u32::MAX {
                                                        let j = j as usize;
                                                        if j > i {
                                                            match decisions[j] {
                                                                FloatArm::Unknown => decisions[j] = target,
                                                                cur if cur != target && cur != FloatArm::Dont => {
                                                                    decisions[j] = FloatArm::Dont;
                                                                    non_dont_after -= 1;
                                                                }
                                                                _ => {}
                                                            }
                                                        }
                                                    }
                                                }
                                            })?;
                                            if !ok {
                                                bail = true;
                                                break;
                                            }
                                        }
                                        arm_decls[arm_idx].push(d.clone());
                                    }
                                }
                            }
                        }
                    }
                    for &id in &decl_ids {
                        var_to_idx[id as usize] = u32::MAX;
                    }
                    self.var_to_idx = var_to_idx;
                    if bail {
                        return Ok(None);
                    }

                    let mut new_alts: Option<Vec<Obj<LcnfAlt>>> = None;
                    for arm_idx in 0..num_alts {
                        let alt = alts_ref.get(arm_idx).unwrap();
                        let old_k = match alt.view() {
                            LcnfAltView::Alt(a) => a.code(),
                            LcnfAltView::CtorAlt(a) => a.code(),
                            LcnfAltView::Default(a) => a.code(),
                        };
                        let mut pushed = std::mem::take(&mut arm_decls[arm_idx]);
                        // `pushed` has newest at index 0, oldest at end -> `reverse()` gives oldest-first
                        // matching Lean's `decl :: newArms[arm]` (`newCode.toArray`).
                        pushed.reverse();
                        let Some(fused) = self.go_with_decls(rt, old_k.to_owned(), pushed, c_st, core_st)? else {
                            return Ok(None);
                        };
                        if !fused.borrow().same(old_k) {
                            let vec = new_alts.get_or_insert_with(|| {
                                (0..arm_idx).map(|j| alts_ref.get(j).unwrap().to_owned()).collect()
                            });
                            let na = match alt.view() {
                                LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(
                                    a.ctor_name().to_owned(),
                                    a.params().to_owned(),
                                    fused,
                                ),
                                LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), fused),
                                LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(fused),
                            };
                            vec.push(na);
                        } else if let Some(vec) = new_alts.as_mut() {
                            vec.push(alt.to_owned());
                        }
                    }

                    let new_cases = match new_alts {
                        Some(vec) => {
                            let new_cs = Obj::<LcnfCases>::new(
                                cs.type_name().to_owned(),
                                cs.result_type().to_owned(),
                                cs.discr().to_owned(),
                                Obj::array_of(vec.into_iter()),
                            );
                            Obj::<LcnfCode>::cases(new_cs)
                        }
                        None => code,
                    };
                    if remainders.is_empty() {
                        return Ok(Some(new_cases));
                    }
                    remainders.reverse();
                    return Ok(Some(attach_code_decls_slice(&remainders, new_cases)));
                }
                _ => return Ok(None),
            };
            code = next;
        }
    }
}

fn run_float_let_in<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    decl: &Obj<LcnfDecl>,
    c_st: Ref<'_, StRef<CompilerMState>>,
    core_ctx: Ref<'_, lean_rt::views::CoreContext>,
    core_st: Ref<'_, StRef<CoreState>>,
) -> R<Option<Obj<LcnfDecl>>> {
    if has_float_trace_option(core_ctx) {
        return Ok(None);
    }
    let old_code = match decl.borrow().value().view() {
        LcnfDeclValueView::Extern(_) => return Ok(Some(decl.clone())),
        LcnfDeclValueView::Code(c) => c.code().to_owned(),
    };
    let env = core_st.with_value(rt, |st| st.env().to_owned());
    let mut ctx = FloatLetInCtx {
        env,
        erase: LCtxEraseBatch::default(),
        updated_funs: Vec::new(),
        borrows_cache: HashTable::new(),
        interner: FVarInterner::new(),
        var_to_idx: Vec::new(),
        free_fvars_cache: FxHashMap::default(),
    };
    let Some(new_code) = ctx.go(rt, old_code.clone(), c_st, core_st)? else {
        return Ok(None);
    };
    apply_lctx_erase_and_upsert(rt, c_st, 0, ctx.erase, Vec::new(), Vec::new(), ctx.updated_funs)?;
    if new_code.borrow().same(old_code.borrow()) {
        Ok(Some(decl.clone()))
    } else {
        let mut dm = decl.clone().into_mut();
        dm.set_value(Obj::<LcnfDeclValue>::code(new_code));
        Ok(Some(dm.into_obj()))
    }
}

lean_rt::prim! {
    fn lcnf_decl_float_let_in[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfDeclFloatLetIn => (decl, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        if let Some(out) = run_float_let_in(rt, &decl, c_st, core_ctx, core_st)? {
            return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(out));
        }
        rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    fn lcnf_float_let_in[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfFloatLetIn => (decl, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        if let Some(out) = run_float_let_in(rt, &decl, c_st, core_ctx, core_st)? {
            return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(out));
        }
        rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w))
    }
}

// ---------------------------------------------------------------------------
// Lean.IR.Decl.normalizeIds (flat-table O(1) IR ID normalizer)
// ---------------------------------------------------------------------------

struct IrNormCtx {
    next: usize,
    fast: Vec<usize>,
    slow: FxHashMap<usize, usize>,
    undo: Vec<(usize, usize)>,
}

impl IrNormCtx {
    fn new() -> Self {
        Self {
            next: 1,
            fast: Vec::new(),
            slow: FxHashMap::default(),
            undo: Vec::new(),
        }
    }

    #[inline]
    fn lookup(&self, old: usize) -> usize {
        if old < self.fast.len() {
            let v = self.fast[old];
            if v != 0 { return v; }
        } else if let Some(&v) = self.slow.get(&old) {
            return v;
        }
        old
    }

    #[inline]
    fn bind(&mut self, old: usize) -> usize {
        let n = self.next;
        self.next += 1;
        if old < 65536 {
            if old >= self.fast.len() {
                self.fast.resize((old + 1).next_power_of_two().max(64), 0);
            }
            let prev = self.fast[old];
            self.undo.push((old, prev));
            self.fast[old] = n;
        } else {
            let prev = self.slow.insert(old, n).unwrap_or(0);
            self.undo.push((old, prev));
        }
        n
    }

    #[inline]
    fn unwind(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let (old, prev) = self.undo.pop().unwrap();
            if old < self.fast.len() {
                self.fast[old] = prev;
            } else if prev == 0 {
                self.slow.remove(&old);
            } else {
                self.slow.insert(old, prev);
            }
        }
    }

    #[inline]
    fn norm_index(&self, id: Ref<'_, Nat>) -> Option<Obj<Nat>> {
        let old = id.small()?;
        Some(Obj::small(self.lookup(old)))
    }

    #[inline]
    fn norm_arg(&self, arg: Ref<'_, IrArg>) -> Option<Obj<IrArg>> {
        match arg.view() {
            IrArgView::Erased => Some(Obj::<IrArg>::erased()),
            IrArgView::Var(v) => Some(Obj::<IrArg>::var(self.norm_index(v.id_())?)),
        }
    }

    fn norm_args(&self, args: Ref<'_, Array<IrArg>>) -> Option<Obj<Array<IrArg>>> {
        let n = args.len();
        if n == 0 {
            return Some(args.to_owned());
        }
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(self.norm_arg(args.get(i).unwrap())?);
        }
        Some(Obj::array_of(out.into_iter()))
    }

    fn norm_expr(&self, e: Ref<'_, IrExpr>) -> Option<Obj<IrExpr>> {
        Some(match e.view() {
            IrExprView::Ctor(v) => Obj::<IrExpr>::ctor_(v.i().to_owned(), self.norm_args(v.ys())?),
            IrExprView::Reset(v) => Obj::<IrExpr>::reset(v.n().to_owned(), self.norm_index(v.x())?),
            IrExprView::Reuse(v) => Obj::<IrExpr>::reuse(
                self.norm_index(v.x())?,
                v.i().to_owned(),
                v.updt_header(),
                self.norm_args(v.ys())?,
            ),
            IrExprView::Proj(v) => Obj::<IrExpr>::proj(v.i().to_owned(), self.norm_index(v.x())?),
            IrExprView::Uproj(v) => Obj::<IrExpr>::uproj(v.i().to_owned(), self.norm_index(v.x())?),
            IrExprView::Sproj(v) => Obj::<IrExpr>::sproj(v.n().to_owned(), v.offset().to_owned(), self.norm_index(v.x())?),
            IrExprView::Fap(v) => Obj::<IrExpr>::fap(v.c().to_owned(), self.norm_args(v.ys())?),
            IrExprView::Pap(v) => Obj::<IrExpr>::pap(v.c().to_owned(), self.norm_args(v.ys())?),
            IrExprView::Ap(v) => Obj::<IrExpr>::ap(self.norm_index(v.x())?, self.norm_args(v.ys())?),
            IrExprView::Box(v) => Obj::<IrExpr>::box_(v.ty().to_owned(), self.norm_index(v.x())?),
            IrExprView::Unbox(v) => Obj::<IrExpr>::unbox_(self.norm_index(v.x())?),
            IrExprView::IsShared(v) => Obj::<IrExpr>::is_shared_(self.norm_index(v.x())?),
            IrExprView::Lit(_) => e.to_owned(),
        })
    }

    fn bind_params_only(&mut self, ps: Ref<'_, Array<IrParam>>) -> Option<()> {
        for i in 0..ps.len() {
            let old = ps.get(i).unwrap().x().small()?;
            self.bind(old);
        }
        Some(())
    }

    fn bind_and_norm_params(&mut self, ps: Ref<'_, Array<IrParam>>) -> Option<Obj<Array<IrParam>>> {
        let n = ps.len();
        for i in 0..n {
            let old = ps.get(i).unwrap().x().small()?;
            self.bind(old);
        }
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let p = ps.get(i).unwrap();
            let nx = self.norm_index(p.x())?;
            out.push(Obj::<IrParam>::new(nx, p.borrow(), p.ty().to_owned()));
        }
        Some(Obj::array_of(out.into_iter()))
    }

    fn norm_body(&mut self, mut body: Obj<IrFnBody>) -> Option<Obj<IrFnBody>> {
        enum Frame {
            Vdecl { x: Obj<Nat>, ty: Obj<IrType>, v: Obj<IrExpr>, mark: usize },
            Jdecl { j: Obj<Nat>, ys: Obj<Array<IrParam>>, v: Obj<IrFnBody>, mark: usize },
            Set { x: Obj<Nat>, i: Obj<Nat>, y: Obj<IrArg> },
            Uset { x: Obj<Nat>, i: Obj<Nat>, y: Obj<Nat> },
            Sset { x: Obj<Nat>, i: Obj<Nat>, offset: Obj<Nat>, y: Obj<Nat>, ty: Obj<IrType> },
            SetTag { x: Obj<Nat>, cidx: Obj<Nat> },
            Inc { x: Obj<Nat>, n: Obj<Nat>, c: bool, persistent: bool },
            Dec { x: Obj<Nat>, n: Obj<Nat>, c: bool, persistent: bool },
            Del { x: Obj<Nat> },
        }
        let mut frames: Vec<Frame> = Vec::new();
        let mut cur = loop {
            let next = match body.borrow().view() {
                IrFnBodyView::Vdecl(b) => {
                    let v = self.norm_expr(b.e())?;
                    let mark = self.undo.len();
                    let nx = Obj::small(self.bind(b.x().small()?));
                    let ty = b.ty().to_owned();
                    let k = b.b().to_owned();
                    frames.push(Frame::Vdecl { x: nx, ty, v, mark });
                    k
                }
                IrFnBodyView::Jdecl(b) => {
                    let pmark = self.undo.len();
                    let ys = self.bind_and_norm_params(b.xs())?;
                    let v = self.norm_body(b.v().to_owned())?;
                    self.unwind(pmark);
                    let jmark = self.undo.len();
                    let nj = Obj::small(self.bind(b.j().small()?));
                    let k = b.b().to_owned();
                    frames.push(Frame::Jdecl { j: nj, ys, v, mark: jmark });
                    k
                }
                IrFnBodyView::Set(b) => {
                    let x = self.norm_index(b.x())?;
                    let y = self.norm_arg(b.y())?;
                    let i = b.i().to_owned();
                    let k = b.b().to_owned();
                    frames.push(Frame::Set { x, i, y });
                    k
                }
                IrFnBodyView::Uset(b) => {
                    let x = self.norm_index(b.x())?;
                    let y = self.norm_index(b.y())?;
                    let i = b.i().to_owned();
                    let k = b.b().to_owned();
                    frames.push(Frame::Uset { x, i, y });
                    k
                }
                IrFnBodyView::Sset(b) => {
                    let x = self.norm_index(b.x())?;
                    let y = self.norm_index(b.y())?;
                    let i = b.i().to_owned();
                    let offset = b.offset().to_owned();
                    let ty = b.ty().to_owned();
                    let k = b.b().to_owned();
                    frames.push(Frame::Sset { x, i, offset, y, ty });
                    k
                }
                IrFnBodyView::SetTag(b) => {
                    let x = self.norm_index(b.x())?;
                    let cidx = b.cidx().to_owned();
                    let k = b.b().to_owned();
                    frames.push(Frame::SetTag { x, cidx });
                    k
                }
                IrFnBodyView::Inc(b) => {
                    let x = self.norm_index(b.x())?;
                    let n = b.n().to_owned();
                    let c = b.c();
                    let persistent = b.persistent();
                    let k = b.b().to_owned();
                    frames.push(Frame::Inc { x, n, c, persistent });
                    k
                }
                IrFnBodyView::Dec(b) => {
                    let x = self.norm_index(b.x())?;
                    let n = b.n().to_owned();
                    let c = b.c();
                    let persistent = b.persistent();
                    let k = b.b().to_owned();
                    frames.push(Frame::Dec { x, n, c, persistent });
                    k
                }
                IrFnBodyView::Del(b) => {
                    let x = self.norm_index(b.x())?;
                    let k = b.b().to_owned();
                    frames.push(Frame::Del { x });
                    k
                }
                IrFnBodyView::Case(b) => {
                    let x = self.norm_index(b.x())?;
                    let alts = b.cs();
                    let n = alts.len();
                    let mut out_alts = Vec::with_capacity(n);
                    for i in 0..n {
                        let alt = alts.get(i).unwrap();
                        let na = match alt.view() {
                            IrAltView::Ctor(a) => {
                                let nb = self.norm_body(a.b().to_owned())?;
                                Obj::<IrAlt>::ctor_(a.info().to_owned(), nb)
                            }
                            IrAltView::Default(a) => {
                                let nb = self.norm_body(a.b().to_owned())?;
                                Obj::<IrAlt>::default(nb)
                            }
                        };
                        out_alts.push(na);
                    }
                    break Obj::<IrFnBody>::case(
                        b.tid().to_owned(),
                        x,
                        b.x_type().to_owned(),
                        Obj::array_of(out_alts.into_iter()),
                    );
                }
                IrFnBodyView::Jmp(b) => {
                    let j = self.norm_index(b.j())?;
                    let ys = self.norm_args(b.ys())?;
                    break Obj::<IrFnBody>::jmp(j, ys);
                }
                IrFnBodyView::Ret(b) => {
                    let x = self.norm_arg(b.x())?;
                    break Obj::<IrFnBody>::ret(x);
                }
                IrFnBodyView::Unreachable => break Obj::<IrFnBody>::unreachable(),
            };
            body = next;
        };

        while let Some(frame) = frames.pop() {
            cur = match frame {
                Frame::Vdecl { x, ty, v, mark } => {
                    self.unwind(mark);
                    Obj::<IrFnBody>::vdecl(x, ty, v, cur)
                }
                Frame::Jdecl { j, ys, v, mark } => {
                    self.unwind(mark);
                    Obj::<IrFnBody>::jdecl(j, ys, v, cur)
                }
                Frame::Set { x, i, y } => Obj::<IrFnBody>::set(x, i, y, cur),
                Frame::Uset { x, i, y } => Obj::<IrFnBody>::uset(x, i, y, cur),
                Frame::Sset { x, i, offset, y, ty } => Obj::<IrFnBody>::sset(x, i, offset, y, ty, cur),
                Frame::SetTag { x, cidx } => Obj::<IrFnBody>::set_tag(x, cidx, cur),
                Frame::Inc { x, n, c, persistent } => (Obj::<IrFnBody>::inc)(x, n, c, persistent, cur),
                Frame::Dec { x, n, c, persistent } => (Obj::<IrFnBody>::dec)(x, n, c, persistent, cur),
                Frame::Del { x } => Obj::<IrFnBody>::del(x, cur),
            };
        }
        Some(cur)
    }
}

lean_rt::prim! {
    fn ir_decl_normalize_ids[C: Core](rt: MetaHost<C>) for lean_rt::overrides::IrDeclNormalizeIds => (decl) -> Obj<IrDecl> {
        let (f, xs, ty, body, info) = match decl.borrow().view() {
            IrDeclView::Extern(_) => return Ok(decl),
            IrDeclView::Fdecl(fd) => (
                fd.f().to_owned(),
                fd.xs().to_owned(),
                fd.type_().to_owned(),
                fd.body().to_owned(),
                fd.info().to_owned(),
            ),
        };
        let mut ctx = IrNormCtx::new();
        if ctx.bind_params_only(xs.borrow()).is_none() {
            return rt.fallback_fn((decl,));
        }
        let Some(new_body) = ctx.norm_body(body) else {
            return rt.fallback_fn((decl,));
        };
        Ok(Obj::<IrDecl>::fdecl(f, xs, ty, new_body, info))
    }
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.Simp.getIndInfo? & withDiscrCtorImp.updateCtx
// ---------------------------------------------------------------------------

#[inline]
pub(super) fn is_lc_erased_expr<C: Core>(rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<bool> {
    if let ExprView::Const(c) = e.view(rt)? {
        if let NameView::Str(s) = c.decl_name(rt)?.view() {
            return Ok(matches!(s.pre().view(), NameView::Anonymous) && s.str().bytes() == b"lcErased");
        }
    }
    Ok(false)
}

/// Fast path for `Lean.Compiler.LCNF.Simp.getIndInfo?`: returns `Ok(None)` when falling back to Lean
/// (e.g. head beta redex or non-engine environment), else `Ok(Some(Option<(us, params)>))`.
fn get_ind_info_fast<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    env: Ref<'_>,
    ty: Ref<'_, Expr>,
    ind: Ref<'_, Name>,
) -> R<Option<Option<(Obj<List<Level>>, Vec<Obj<LcnfArg>>)>>> {
    let mut rev_args: SmallVec<[Obj<Expr>; 8]> = SmallVec::new();
    let mut cur = ty.to_owned();
    let (decl_name, us) = loop {
        match cur.borrow().view(rt)? {
            ExprView::App(a) => {
                rev_args.push(a.arg(rt)?.to_owned());
                cur = a.fn_(rt)?.to_owned();
            }
            ExprView::Const(c) => {
                break (c.decl_name(rt)?.to_owned(), c.us(rt)?.to_owned());
            }
            ExprView::Lam(_) if !rev_args.is_empty() => return Ok(None), // headBeta redex
            ExprView::Mdata(_) => return Ok(None),
            _ => return Ok(Some(None)),
        }
    };
    if !lean_rt::name::eq(decl_name.borrow(), ind) {
        return Ok(Some(None));
    }
    let Some(opt_np) = super::env::induct_num_params_in_env(rt, env, decl_name.borrow())? else {
        return Ok(None);
    };
    let Some(num_params) = opt_np else {
        return Ok(Some(None));
    };
    let num_args = rev_args.len();
    if num_args < num_params {
        return Ok(Some(None));
    }
    let mut params = Vec::with_capacity(num_params);
    for i in 0..num_params {
        let arg_e = &rev_args[num_args - 1 - i];
        let arg = match arg_e.borrow().view(rt)? {
            ExprView::Fvar(f) => Obj::<LcnfArg>::fvar(f.fvar_id(rt)?.to_owned()),
            _ => {
                if is_lc_erased_expr(rt, arg_e.borrow())? {
                    Obj::<LcnfArg>::erased()
                } else {
                    Obj::<LcnfArg>::type_(arg_e.clone())
                }
            }
        };
        params.push(arg);
    }
    Ok(Some(Some((us, params))))
}

struct ExprEqvKeys<'a, C: Core>(&'a mut Rt<MetaHost<C>>);

impl<C: Core> super::phm::Keys<Expr> for ExprEqvKeys<'_, C> {
    type Error = lean_rt::interp::Trap;
    fn hash(&mut self, key: Ref<Expr>) -> R<u64> {
        Ok(super::handles::expr_data(self.0, key.erase())? & 0xFFFF_FFFF)
    }
    fn equal(&mut self, key: Ref<Expr>, other: Ref<Expr>) -> R<bool> {
        super::terms::expr_eq(self.0, key, other, false)
    }
}

lean_rt::prim! {
    fn lcnf_simp_get_ind_info[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfSimpGetIndInfo => (ty, ind, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Opt<Prod<List<Level>, Array<LcnfArg>>>>> {
        let env = core_st.with_value(rt, |st| st.env().to_owned());
        let Some(res) = get_ind_info_fast(rt, env.borrow(), ty.borrow(), ind)? else {
            return rt.fallback_fn((ty, ind, core_ctx, core_st, w));
        };
        let opt = match res {
            Some((us, params)) => Obj::<Opt<_>>::some(Obj::<Prod<_, _>>::pair(us, Obj::array_of(params.into_iter()))),
            None => Obj::<Opt<_>>::none(),
        };
        Ok(Obj::<EstOut<Any, Any, Opt<Prod<List<Level>, Array<LcnfArg>>>>>::ok(opt))
    }
}

lean_rt::prim! {
    fn lcnf_simp_with_discr_ctor_update_ctx[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfSimpWithDiscrCtorUpdateCtx => (discr, ctor_name, ctor_fields, d_ctx, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDiscrContext>> {
        let env = core_st.with_value(rt, |st| st.env().to_owned());
        let Some(Some(ctor_val)) = super::env::ctor_val_obj_in_env(rt, env.borrow(), ctor_name.borrow())? else {
            return rt.fallback_fn((discr, ctor_name, ctor_fields, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
        };
        let discr_ty = c_st.with_value(rt, |st| {
            let lctx = st.lctx();
            let fv = discr.borrow();
            let idx_h = fvar_hash_index(fv);
            if let Some(d) = fvar_hashmap_find_hashed(lctx.let_decls_pure(), fv, idx_h) {
                Some(d.type_().to_owned())
            } else if let Some(p) = fvar_hashmap_find_hashed(lctx.params_pure(), fv, idx_h) {
                Some(p.type_().to_owned())
            } else if let Some(d) = fvar_hashmap_find_hashed(lctx.fun_decls_pure(), fv, idx_h) {
                Some(d.type_().to_owned())
            } else {
                None
            }
        });
        let Some(discr_ty) = discr_ty else {
            return rt.fallback_fn((discr, ctor_name, ctor_fields, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
        };
        let induct = ctor_val.borrow().induct().to_owned();
        let Some(ind_res) = get_ind_info_fast(rt, env.borrow(), discr_ty.borrow(), induct.borrow())? else {
            return rt.fallback_fn((discr, ctor_name, ctor_fields, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
        };
        let nf = ctor_fields.borrow().len();
        let mut field_args: Vec<Obj<LcnfArg>> = Vec::with_capacity(nf);
        for i in 0..nf {
            field_args.push(Obj::<LcnfArg>::fvar(ctor_fields.borrow().get(i).unwrap().fvar_id().to_owned()));
        }
        match ind_res {
            Some((us, mut ctor_args)) => {
                ctor_args.extend(field_args);
                // Build `ctor.toExpr = mkAppN (.const ctorVal.name us) (ctorArgs.map Arg.toExpr)`
                let mut ctor_expr = super::terms::mk_const(
                    rt,
                    ctor_val.borrow().to_constant_val().name().to_owned(),
                    us,
                )?;
                let mut erased_expr: Option<Obj<Expr>> = None;
                for arg in &ctor_args {
                    let ae = match arg.borrow().view() {
                        LcnfArgView::Fvar(f) => super::terms::mk_fvar(f.fvar_id().to_owned()),
                        LcnfArgView::Type(t) => t.expr().to_owned(),
                        LcnfArgView::Erased => {
                            if let Some(ee) = &erased_expr {
                                ee.clone()
                            } else {
                                let nm = lean_rt::name::mk_str(Obj::<Name>::anonymous_impl(), "lcErased");
                                let ee = super::terms::mk_const(rt, nm, Obj::<List<Level>>::list_of(std::iter::empty()))?;
                                erased_expr = Some(ee.clone());
                                ee
                            }
                        }
                    };
                    ctor_expr = super::terms::mk_app(rt, ctor_expr, ae)?;
                }
                let ctor_info = Obj::<LcnfSimpCtorInfo>::ctor_(ctor_val, Obj::array_of(ctor_args.into_iter()));
                let new_discr_map = super::terms::name_tree_insert(
                    d_ctx.discr_ctor_map().to_owned(),
                    discr.clone(),
                    ctor_info,
                )?;
                let h = super::handles::expr_data(rt, ctor_expr.borrow().erase())? & 0xFFFF_FFFF;
                let new_ctor_map = super::phm::phm_insert(
                    &mut ExprEqvKeys(rt),
                    d_ctx.ctor_discr_map().to_owned(),
                    h,
                    1,
                    ctor_expr,
                    discr,
                )?;
                let out = Obj::<LcnfDiscrContext>::new(new_discr_map, new_ctor_map);
                Ok(Obj::<EstOut<Any, Any, LcnfDiscrContext>>::ok(out))
            }
            None => {
                let Some(np) = ctor_val.borrow().num_params().small() else {
                    return rt.fallback_fn((discr, ctor_name, ctor_fields, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                };
                let mut ctor_args = Vec::with_capacity(np + nf);
                for _ in 0..np {
                    ctor_args.push(Obj::<LcnfArg>::erased());
                }
                ctor_args.extend(field_args);
                let ctor_info = Obj::<LcnfSimpCtorInfo>::ctor_(ctor_val, Obj::array_of(ctor_args.into_iter()));
                let new_discr_map = super::terms::name_tree_insert(
                    d_ctx.discr_ctor_map().to_owned(),
                    discr,
                    ctor_info,
                )?;
                let out = Obj::<LcnfDiscrContext>::new(new_discr_map, d_ctx.ctor_discr_map().to_owned());
                Ok(Obj::<EstOut<Any, Any, LcnfDiscrContext>>::ok(out))
            }
        }
    }
}


// ---------------------------------------------------------------------------
// Structural equality helpers for PureCheckCtx fallback
// ---------------------------------------------------------------------------

#[inline]
fn pure_nat_eq(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> bool {
    a.same(b) || a.eq(b)
}

fn pure_arg_eq<C: Core>(rt: &mut Rt<MetaHost<C>>, a: Ref<'_, LcnfArg>, b: Ref<'_, LcnfArg>) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    match (a.view(), b.view()) {
        (LcnfArgView::Erased, LcnfArgView::Erased) => Ok(true),
        (LcnfArgView::Fvar(x), LcnfArgView::Fvar(y)) => Ok(lean_rt::name::eq(x.fvar_id(), y.fvar_id())),
        (LcnfArgView::Type(x), LcnfArgView::Type(y)) => super::terms::expr_eq(rt, x.expr(), y.expr(), true),
        _ => Ok(false),
    }
}

fn pure_args_eq<C: Core>(rt: &mut Rt<MetaHost<C>>, a: Ref<'_, Array<LcnfArg>>, b: Ref<'_, Array<LcnfArg>>) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    if a.len() != b.len() {
        return Ok(false);
    }
    for i in 0..a.len() {
        if !pure_arg_eq(rt, a.get(i).unwrap(), b.get(i).unwrap())? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn pure_levels_eq<C: Core>(rt: &mut Rt<MetaHost<C>>, mut a: Ref<'_, List<Level>>, mut b: Ref<'_, List<Level>>) -> R<bool> {
    loop {
        if a.same(b) {
            return Ok(true);
        }
        match (a.uncons(), b.uncons()) {
            (None, None) => return Ok(true),
            (Some((ha, ta)), Some((hb, tb))) => {
                if !ha.same(hb) && !super::terms::level_eq(rt, ha, hb)? {
                    return Ok(false);
                }
                a = ta;
                b = tb;
            }
            _ => return Ok(false),
        }
    }
}

fn pure_let_value_eq<C: Core>(rt: &mut Rt<MetaHost<C>>, a: Ref<'_, LcnfLetValue>, b: Ref<'_, LcnfLetValue>) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    match (a.view(), b.view()) {
        (LcnfLetValueView::Erased, LcnfLetValueView::Erased) => Ok(true),
        (LcnfLetValueView::Proj(x), LcnfLetValueView::Proj(y)) => Ok(
            pure_nat_eq(x.idx(), y.idx())
                && lean_rt::name::eq(x.type_name(), y.type_name())
                && lean_rt::name::eq(x.struct_(), y.struct_()),
        ),
        (LcnfLetValueView::Const(x), LcnfLetValueView::Const(y)) => Ok(
            lean_rt::name::eq(x.decl_name(), y.decl_name())
                && pure_levels_eq(rt, x.us(), y.us())?
                && pure_args_eq(rt, x.args(), y.args())?,
        ),
        (LcnfLetValueView::Fvar(x), LcnfLetValueView::Fvar(y)) => Ok(
            lean_rt::name::eq(x.fvar_id(), y.fvar_id()) && pure_args_eq(rt, x.args(), y.args())?,
        ),
        _ => Ok(false),
    }
}

fn pure_param_eq<C: Core>(rt: &mut Rt<MetaHost<C>>, a: Ref<'_, LcnfParam>, b: Ref<'_, LcnfParam>) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    Ok(a.borrow() == b.borrow()
        && lean_rt::name::eq(a.fvar_id(), b.fvar_id())
        && lean_rt::name::eq(a.binder_name(), b.binder_name())
        && super::terms::expr_eq(rt, a.type_(), b.type_(), true)?)
}

fn pure_params_eq<C: Core>(rt: &mut Rt<MetaHost<C>>, a: Ref<'_, Array<LcnfParam>>, b: Ref<'_, Array<LcnfParam>>) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    if a.len() != b.len() {
        return Ok(false);
    }
    for i in 0..a.len() {
        if !pure_param_eq(rt, a.get(i).unwrap(), b.get(i).unwrap())? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn pure_let_decl_eq<C: Core>(rt: &mut Rt<MetaHost<C>>, a: Ref<'_, LcnfLetDecl>, b: Ref<'_, LcnfLetDecl>) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    Ok(lean_rt::name::eq(a.fvar_id(), b.fvar_id())
        && lean_rt::name::eq(a.binder_name(), b.binder_name())
        && super::terms::expr_eq(rt, a.type_(), b.type_(), true)?
        && pure_let_value_eq(rt, a.value(), b.value())?)
}

fn pure_fun_decl_eq_memo<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    a: Ref<'_, LcnfFunDecl>,
    b: Ref<'_, LcnfFunDecl>,
    memo: &mut FxHashSet<(usize, usize)>,
) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    let pair = (a.addr(), b.addr());
    if memo.contains(&pair) {
        return Ok(true);
    }
    let eq = lean_rt::name::eq(a.fvar_id(), b.fvar_id())
        && lean_rt::name::eq(a.binder_name(), b.binder_name())
        && pure_params_eq(rt, a.params(), b.params())?
        && super::terms::expr_eq(rt, a.type_(), b.type_(), true)?
        && pure_code_eq_memo(rt, a.value(), b.value(), memo)?;
    if eq {
        memo.insert(pair);
    }
    Ok(eq)
}

fn pure_code_eq_memo<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    mut a: Ref<'_, LcnfCode>,
    mut b: Ref<'_, LcnfCode>,
    memo: &mut FxHashSet<(usize, usize)>,
) -> R<bool> {
    loop {
        if a.same(b) {
            return Ok(true);
        }
        match (a.view(), b.view()) {
            (LcnfCodeView::Let(x), LcnfCodeView::Let(y)) => {
                if !pure_let_decl_eq(rt, x.decl(), y.decl())? {
                    return Ok(false);
                }
                a = x.k();
                b = y.k();
            }
            (LcnfCodeView::Fun(x), LcnfCodeView::Fun(y)) => {
                if !pure_fun_decl_eq_memo(rt, x.decl(), y.decl(), memo)? {
                    return Ok(false);
                }
                a = x.k();
                b = y.k();
            }
            (LcnfCodeView::Jp(x), LcnfCodeView::Jp(y)) => {
                if !pure_fun_decl_eq_memo(rt, x.decl(), y.decl(), memo)? {
                    return Ok(false);
                }
                a = x.k();
                b = y.k();
            }
            (LcnfCodeView::Jmp(x), LcnfCodeView::Jmp(y)) => {
                return Ok(lean_rt::name::eq(x.fvar_id(), y.fvar_id()) && pure_args_eq(rt, x.args(), y.args())?);
            }
            (LcnfCodeView::Return(x), LcnfCodeView::Return(y)) => {
                return Ok(lean_rt::name::eq(x.fvar_id(), y.fvar_id()));
            }
            (LcnfCodeView::Unreach(x), LcnfCodeView::Unreach(y)) => {
                return super::terms::expr_eq(rt, x.type_(), y.type_(), true);
            }
            (LcnfCodeView::Cases(x), LcnfCodeView::Cases(y)) => {
                let cx = x.cases();
                let cy = y.cases();
                if !lean_rt::name::eq(cx.type_name(), cy.type_name())
                    || !lean_rt::name::eq(cx.discr(), cy.discr())
                    || !super::terms::expr_eq(rt, cx.result_type(), cy.result_type(), true)?
                {
                    return Ok(false);
                }
                let ax = cx.alts();
                let ay = cy.alts();
                if ax.len() != ay.len() {
                    return Ok(false);
                }
                for i in 0..ax.len() {
                    match (ax.get(i).unwrap().view(), ay.get(i).unwrap().view()) {
                        (LcnfAltView::Default(dx), LcnfAltView::Default(dy)) => {
                            if !pure_code_eq_memo(rt, dx.code(), dy.code(), memo)? {
                                return Ok(false);
                            }
                        }
                        (LcnfAltView::Alt(dx), LcnfAltView::Alt(dy)) => {
                            if !lean_rt::name::eq(dx.ctor_name(), dy.ctor_name())
                                || !pure_params_eq(rt, dx.params(), dy.params())?
                                || !pure_code_eq_memo(rt, dx.code(), dy.code(), memo)?
                            {
                                return Ok(false);
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                return Ok(true);
            }
            _ => return Ok(false),
        }
    }
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.Decl.insertResetReuse (PropagateBorrow + ResetReuse)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ownedness {
    Bot,
    Borrow,
    Own,
    Top,
}

impl Ownedness {
    #[inline]
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Ownedness::Bot, v) => v,
            (Ownedness::Borrow, Ownedness::Borrow) => Ownedness::Borrow,
            (Ownedness::Own, Ownedness::Own) => Ownedness::Own,
            _ => Ownedness::Top,
        }
    }

    #[inline]
    fn to_borrow(self) -> Option<bool> {
        match self {
            Ownedness::Bot => None,
            Ownedness::Borrow => Some(true),
            Ownedness::Own | Ownedness::Top => Some(false),
        }
    }
}

struct OwnednessMap {
    table: HashTable<(u64, Obj<FVarId>, Ownedness)>,
}

impl OwnednessMap {
    fn new() -> Self {
        Self { table: HashTable::new() }
    }

    #[inline]
    fn get(&self, fv: Ref<'_, FVarId>) -> Ownedness {
        let h = lean_rt::name::hash(fv);
        self.table
            .find(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv)))
            .map(|&(_, _, v)| v)
            .unwrap_or(Ownedness::Bot)
    }

    #[inline]
    pub(super) fn contains(&self, fv: Ref<'_, FVarId>) -> bool {
        let h = lean_rt::name::hash(fv);
        self.table
            .find(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv)))
            .is_some()
    }

    #[inline]
    fn insert(&mut self, fv: Ref<'_, FVarId>, v: Ownedness) {
        let h = lean_rt::name::hash(fv);
        if let Some(entry) = self
            .table
            .find_mut(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv)))
        {
            entry.2 = v;
        } else {
            self.table.insert_unique(h, (h, fv.to_owned(), v), |&(eh, _, _)| eh);
        }
    }

    #[inline]
    fn join_entry(&mut self, fv: Ref<'_, FVarId>, v: Ownedness) -> bool {
        let h = lean_rt::name::hash(fv);
        if let Some(entry) = self
            .table
            .find_mut(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv)))
        {
            let new = entry.2.join(v);
            if new == entry.2 {
                false
            } else {
                entry.2 = new;
                true
            }
        } else {
            let new = Ownedness::Bot.join(v);
            if new == Ownedness::Bot {
                false
            } else {
                self.table.insert_unique(h, (h, fv.to_owned(), new), |&(eh, _, _)| eh);
                true
            }
        }
    }
}

#[inline]
fn ctor_info_is_scalar(info: Ref<'_, LcnfCtorInfo>) -> bool {
    let is_zero = |n: Ref<'_, Nat>| n.to_machine::<u64>() == Some(0);
    is_zero(info.size()) && is_zero(info.usize()) && is_zero(info.ssize())
}

#[inline]
fn name_get_prefix<'a>(n: Ref<'a, Name>) -> Ref<'a, Name> {
    match n.view() {
        NameView::Str(s) => s.pre(),
        NameView::Num(s) => s.pre(),
        NameView::Anonymous => n,
    }
}

#[inline]
fn name_is_array_fn(n: Ref<'_, Name>) -> u8 {
    let NameView::Str(s) = n.view() else { return 0; };
    let kind = match s.str().bytes() {
        b"getInternal" => 1,
        b"get!Internal" => 2,
        b"uget" => 3,
        _ => return 0,
    };
    let NameView::Str(p) = s.pre().view() else { return 0; };
    if matches!(p.pre().view(), NameView::Anonymous) && p.str().bytes() == b"Array" {
        kind
    } else {
        0
    }
}

struct JpMap {
    table: HashTable<(u64, Obj<FVarId>, Obj<LcnfFunDecl>)>,
}

impl JpMap {
    fn new() -> Self {
        Self { table: HashTable::new() }
    }

    #[inline]
    fn get<'a>(&'a self, fv: Ref<'_, FVarId>) -> Option<Ref<'a, LcnfFunDecl>> {
        let h = lean_rt::name::hash(fv);
        self.table
            .find(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv)))
            .map(|(_, _, d)| d.borrow())
    }

    #[inline]
    fn insert(&mut self, fv: Obj<FVarId>, decl: Obj<LcnfFunDecl>) {
        let h = lean_rt::name::hash(fv.borrow());
        if let Some(entry) = self
            .table
            .find_mut(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fv.borrow()) || lean_rt::name::eq(k.borrow(), fv.borrow())))
        {
            entry.2 = decl;
        } else {
            self.table.insert_unique(h, (h, fv, decl), |&(eh, _, _)| eh);
        }
    }

    fn into_upsert_vec(self) -> Vec<(usize, Obj<FVarId>, Obj<LcnfFunDecl>)> {
        self.table
            .into_iter()
            .map(|(_, k, v)| (fvar_hash_index(k.borrow()), k, v))
            .collect()
    }
}

fn is_fvar_live_in_memo<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    code: Ref<'_, LcnfCode>,
    target: Ref<'_, FVarId>,
    target_hash: u64,
    fun_decls: Ref<'_, HashMapRaw<FVarId, LcnfFunDecl>>,
    jp_overrides: &JpMap,
    memo: &mut FxHashMap<usize, bool>,
    visiting: &mut FxHashSet<usize>,
) -> R<Option<bool>> {
    let addr = code.addr();
    if let Some(&res) = memo.get(&addr) {
        return Ok(Some(res));
    }
    if !visiting.insert(addr) {
        return Ok(Some(false));
    }
    let res = match code.view() {
        LcnfCodeView::Let(x) => {
            let d = x.decl();
            if let_value_has_target(rt, d.value(), target, target_hash)?
                || expr_has_target(rt, d.type_(), target, target_hash)?
            {
                Some(true)
            } else {
                is_fvar_live_in_memo(rt, x.k(), target, target_hash, fun_decls, jp_overrides, memo, visiting)?
            }
        }
        LcnfCodeView::Jp(x) => {
            let d = x.decl();
            match is_fvar_live_in_memo(rt, d.value(), target, target_hash, fun_decls, jp_overrides, memo, visiting)? {
                Some(true) => Some(true),
                Some(false) => {
                    is_fvar_live_in_memo(rt, x.k(), target, target_hash, fun_decls, jp_overrides, memo, visiting)?
                }
                None => None,
            }
        }
        LcnfCodeView::Fun(_) => None,
        LcnfCodeView::Uset(x) => {
            if fvar_eq(x.fvar_id(), target, target_hash) || fvar_eq(x.y(), target, target_hash) {
                Some(true)
            } else {
                is_fvar_live_in_memo(rt, x.k(), target, target_hash, fun_decls, jp_overrides, memo, visiting)?
            }
        }
        LcnfCodeView::Sset(x) => {
            if fvar_eq(x.fvar_id(), target, target_hash) || fvar_eq(x.y(), target, target_hash) {
                Some(true)
            } else {
                is_fvar_live_in_memo(rt, x.k(), target, target_hash, fun_decls, jp_overrides, memo, visiting)?
            }
        }
        LcnfCodeView::Oset(x) => {
            if fvar_eq(x.fvar_id(), target, target_hash) || arg_has_target(rt, x.y(), target, target_hash)? {
                Some(true)
            } else {
                is_fvar_live_in_memo(rt, x.k(), target, target_hash, fun_decls, jp_overrides, memo, visiting)?
            }
        }
        LcnfCodeView::Cases(x) => {
            let c = x.cases();
            if fvar_eq(c.discr(), target, target_hash) {
                Some(true)
            } else {
                let mut found = Some(false);
                let alts = c.alts();
                for i in 0..alts.len() {
                    let k = match alts.get(i).unwrap().view() {
                        LcnfAltView::Alt(a) => a.code(),
                        LcnfAltView::CtorAlt(a) => a.code(),
                        LcnfAltView::Default(a) => a.code(),
                    };
                    match is_fvar_live_in_memo(rt, k, target, target_hash, fun_decls, jp_overrides, memo, visiting)? {
                        Some(true) => { found = Some(true); break; }
                        Some(false) => {}
                        None => { found = None; break; }
                    }
                }
                found
            }
        }
        LcnfCodeView::Jmp(x) => {
            if args_has_target(rt, x.args(), target, target_hash)? {
                Some(true)
            } else {
                let jp = x.fvar_id();
                let decl = match jp_overrides.get(jp) {
                    Some(d) => d,
                    None => match fvar_hashmap_find(fun_decls, jp) {
                        Some(d) => d,
                        None => { visiting.remove(&addr); return Ok(None); }
                    },
                };
                is_fvar_live_in_memo(rt, decl.value(), target, target_hash, fun_decls, jp_overrides, memo, visiting)?
            }
        }
        LcnfCodeView::Return(x) => Some(fvar_eq(x.fvar_id(), target, target_hash)),
        LcnfCodeView::Unreach(_) => Some(false),
        LcnfCodeView::Inc(x) => {
            if fvar_eq(x.fvar_id(), target, target_hash) {
                Some(true)
            } else {
                is_fvar_live_in_memo(rt, x.k(), target, target_hash, fun_decls, jp_overrides, memo, visiting)?
            }
        }
        LcnfCodeView::Dec(x) => {
            if fvar_eq(x.fvar_id(), target, target_hash) {
                Some(true)
            } else {
                is_fvar_live_in_memo(rt, x.k(), target, target_hash, fun_decls, jp_overrides, memo, visiting)?
            }
        }
        LcnfCodeView::SetTag(x) => {
            if fvar_eq(x.fvar_id(), target, target_hash) {
                Some(true)
            } else {
                is_fvar_live_in_memo(rt, x.k(), target, target_hash, fun_decls, jp_overrides, memo, visiting)?
            }
        }
        LcnfCodeView::Del(x) => {
            if fvar_eq(x.fvar_id(), target, target_hash) {
                Some(true)
            } else {
                is_fvar_live_in_memo(rt, x.k(), target, target_hash, fun_decls, jp_overrides, memo, visiting)?
            }
        }
    };
    visiting.remove(&addr);
    if let Some(v) = res {
        memo.insert(addr, v);
    }
    Ok(res)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum UseClass {
    OwnedArg,
    Other,
    None,
}

struct ResetReuseCtx {
    env: Obj<Any>,
    fun_decls: Obj<HashMapRaw<FVarId, LcnfFunDecl>>,
    jp_overrides: JpMap,
    upsert_params: Vec<(usize, Obj<FVarId>, Obj<LcnfParam>)>,
    upsert_lets: Vec<(usize, Obj<FVarId>, Obj<LcnfLetDecl>)>,
    ngen_prefix: Obj<Name>,
    ngen_idx: u64,
    ngen_dirty: bool,
    next_idx: u64,
    next_idx_dirty: bool,
    x_prefix: Obj<Name>,
    tobject_expr: Obj<Expr>,
    ownedness: OwnednessMap,
    already_found: LocalFVarSet,
    relaxed_reuse: bool,
    sig_cache: HashTable<(u64, Obj<Name>, Option<SmallVec<[bool; 8]>>)>,
    live_memo: FxHashMap<usize, bool>,
    live_visiting: FxHashSet<usize>,
}

impl ResetReuseCtx {
    #[inline]
    fn find_jp<'a>(&'a self, jp_id: Ref<'_, FVarId>) -> Option<Ref<'a, LcnfFunDecl>> {
        if let Some(d) = self.jp_overrides.get(jp_id) {
            return Some(d);
        }
        fvar_hashmap_find(self.fun_decls.borrow(), jp_id)
    }

    fn analyze_propagated_borrows(&mut self, params: Ref<'_, Array<LcnfParam>>, code: Ref<'_, LcnfCode>) -> bool {
        for i in 0..params.len() {
            let p = params.get(i).unwrap();
            let init = if p.borrow() { Ownedness::Borrow } else { Ownedness::Top };
            self.ownedness.insert(p.fvar_id(), init);
        }
        loop {
            let mut modified = false;
            if !self.pb_collect_code(code, &mut modified) {
                return false;
            }
            if !modified {
                return true;
            }
        }
    }

    fn pb_collect_code(&mut self, mut code: Ref<'_, LcnfCode>, modified: &mut bool) -> bool {
        loop {
            match code.view() {
                LcnfCodeView::Jp(c) => {
                    let decl = c.decl();
                    let ps = decl.params();
                    for i in 0..ps.len() {
                        let p = ps.get(i).unwrap();
                        if !self.ownedness.contains(p.fvar_id()) {
                            let init = if p.borrow() { Ownedness::Borrow } else { Ownedness::Bot };
                            self.ownedness.insert(p.fvar_id(), init);
                        }
                    }
                    if !self.pb_collect_code(c.k(), modified) {
                        return false;
                    }
                    code = decl.value();
                }
                LcnfCodeView::Let(c) => {
                    let decl = c.decl();
                    if !self.pb_collect_let_value(decl.fvar_id(), decl.value(), modified) {
                        return false;
                    }
                    code = c.k();
                }
                LcnfCodeView::Jmp(c) => {
                    let Some(decl) = self.find_jp(c.fvar_id()).map(|d| d.to_owned()) else {
                        return false;
                    };
                    let args = c.args();
                    let ps = decl.borrow().params();
                    let n = args.len().min(ps.len());
                    for i in 0..n {
                        if let LcnfArgView::Fvar(arg) = args.get(i).unwrap().view() {
                            let v = self.ownedness.get(arg.fvar_id());
                            if self.ownedness.join_entry(ps.get(i).unwrap().fvar_id(), v) {
                                *modified = true;
                            }
                        }
                    }
                    return true;
                }
                LcnfCodeView::Cases(c) => {
                    let alts = c.cases().alts();
                    for i in 0..alts.len() {
                        let k = match alts.get(i).unwrap().view() {
                            LcnfAltView::Alt(a) => a.code(),
                            LcnfAltView::CtorAlt(a) => a.code(),
                            LcnfAltView::Default(a) => a.code(),
                        };
                        if !self.pb_collect_code(k, modified) {
                            return false;
                        }
                    }
                    return true;
                }
                LcnfCodeView::Uset(c) => { code = c.k(); }
                LcnfCodeView::Sset(c) => { code = c.k(); }
                LcnfCodeView::Return(_) | LcnfCodeView::Unreach(_) => return true,
                _ => return false,
            }
        }
    }

    fn pb_collect_let_value(&mut self, z: Ref<'_, FVarId>, v: Ref<'_, LcnfLetValue>, modified: &mut bool) -> bool {
        match v.view() {
            LcnfLetValueView::Oproj(p) => {
                let pv = self.ownedness.get(p.var());
                if self.ownedness.join_entry(z, pv) {
                    *modified = true;
                }
                true
            }
            LcnfLetValueView::Fap(f) => {
                let args = f.args();
                match name_is_array_fn(f.fn_()) {
                    1 | 3 => {
                        let Some(a1) = args.get(1) else { return false; };
                        if let LcnfArgView::Fvar(parent) = a1.view() {
                            let pv = self.ownedness.get(parent.fvar_id());
                            if self.ownedness.join_entry(z, pv) {
                                *modified = true;
                            }
                        }
                    }
                    2 => {
                        let Some(a1) = args.get(1) else { return false; };
                        let Some(a2) = args.get(2) else { return false; };
                        if let LcnfArgView::Fvar(parent) = a1.view() {
                            let pv = self.ownedness.get(parent.fvar_id());
                            if self.ownedness.join_entry(z, pv) {
                                *modified = true;
                            }
                        }
                        if let LcnfArgView::Fvar(parent) = a2.view() {
                            let pv = self.ownedness.get(parent.fvar_id());
                            if self.ownedness.join_entry(z, pv) {
                                *modified = true;
                            }
                        }
                    }
                    _ => {
                        let val = if args.len() == 0 { Ownedness::Borrow } else { Ownedness::Own };
                        if self.ownedness.join_entry(z, val) {
                            *modified = true;
                        }
                    }
                }
                true
            }
            LcnfLetValueView::Ctor(c) => {
                let val = if ctor_info_is_scalar(c.i()) { Ownedness::Borrow } else { Ownedness::Own };
                if self.ownedness.join_entry(z, val) {
                    *modified = true;
                }
                true
            }
            LcnfLetValueView::Fvar(_)
            | LcnfLetValueView::Pap(_)
            | LcnfLetValueView::Sproj(_)
            | LcnfLetValueView::Uproj(_)
            | LcnfLetValueView::Erased
            | LcnfLetValueView::Lit(_) => {
                if self.ownedness.join_entry(z, Ownedness::Own) {
                    *modified = true;
                }
                true
            }
            _ => false,
        }
    }

    fn apply_ownedness_params(&mut self, ps: Obj<Array<LcnfParam>>) -> Obj<Array<LcnfParam>> {
        let n = ps.borrow().len();
        let mut any_changed = false;
        let mut out: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(n);
        for i in 0..n {
            let p = ps.borrow().get(i).unwrap();
            let new_p = match self.ownedness.get(p.fvar_id()).to_borrow() {
                Some(borrow) if borrow != p.borrow() => {
                    any_changed = true;
                    let mut pm = p.to_owned().into_mut();
                    pm.set_borrow(borrow);
                    let updated = pm.into_obj();
                    let fv = updated.borrow().fvar_id().to_owned();
                    let h = fvar_hash_index(fv.borrow());
                    self.upsert_params.push((h, fv, updated.clone()));
                    updated
                }
                _ => p.to_owned(),
            };
            out.push(new_p);
        }
        if !any_changed {
            ps
        } else {
            Obj::array_of(out.into_iter())
        }
    }

    fn apply_ownedness_code(&mut self, code: Obj<LcnfCode>) -> Option<Obj<LcnfCode>> {
        match code.borrow().view() {
            LcnfCodeView::Jp(c) => {
                let decl = c.decl().to_owned();
                let k = c.k().to_owned();
                let old_ps = decl.borrow().params().to_owned();
                let new_ps = self.apply_ownedness_params(old_ps.clone());
                let old_val = decl.borrow().value().to_owned();
                let new_val = self.apply_ownedness_code(old_val.clone())?;
                let new_decl = if new_ps.borrow().same(old_ps.borrow()) && new_val.borrow().same(old_val.borrow()) {
                    decl
                } else {
                    let mut dm = decl.into_mut();
                    dm.set_params(new_ps);
                    dm.set_value(new_val);
                    let updated = dm.into_obj();
                    self.jp_overrides.insert(updated.borrow().fvar_id().to_owned(), updated.clone());
                    updated
                };
                let new_k = self.apply_ownedness_code(k.clone())?;
                if new_decl.borrow().same(c.decl()) && new_k.borrow().same(k.borrow()) {
                    Some(code)
                } else {
                    Some(Obj::<LcnfCode>::jp(new_decl, new_k))
                }
            }
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                let alts = cs.alts();
                let n = alts.len();
                let mut any_changed = false;
                let mut new_alts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(n);
                for i in 0..n {
                    let alt = alts.get(i).unwrap();
                    let old_k = match alt.view() {
                        LcnfAltView::Alt(a) => a.code().to_owned(),
                        LcnfAltView::CtorAlt(a) => a.code().to_owned(),
                        LcnfAltView::Default(a) => a.code().to_owned(),
                    };
                    let new_k = self.apply_ownedness_code(old_k.clone())?;
                    if new_k.borrow().same(old_k.borrow()) {
                        new_alts.push(alt.to_owned());
                    } else {
                        any_changed = true;
                        let updated = match alt.view() {
                            LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), new_k),
                            LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(new_k),
                            LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), a.params().to_owned(), new_k),
                        };
                        new_alts.push(updated);
                    }
                }
                if !any_changed {
                    Some(code)
                } else {
                    let new_cs = Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        cs.result_type().to_owned(),
                        cs.discr().to_owned(),
                        Obj::array_of(new_alts.into_iter()),
                    );
                    Some(Obj::<LcnfCode>::cases(new_cs))
                }
            }
            LcnfCodeView::Let(c) => {
                let k = c.k().to_owned();
                let new_k = self.apply_ownedness_code(k.clone())?;
                if new_k.borrow().same(k.borrow()) {
                    Some(code)
                } else {
                    Some(Obj::<LcnfCode>::let_(c.decl().to_owned(), new_k))
                }
            }
            LcnfCodeView::Uset(c) => {
                let k = c.k().to_owned();
                let new_k = self.apply_ownedness_code(k.clone())?;
                if new_k.borrow().same(k.borrow()) {
                    Some(code)
                } else {
                    Some(Obj::<LcnfCode>::uset(c.fvar_id().to_owned(), c.i().to_owned(), c.y().to_owned(), new_k))
                }
            }
            LcnfCodeView::Sset(c) => {
                let k = c.k().to_owned();
                let new_k = self.apply_ownedness_code(k.clone())?;
                if new_k.borrow().same(k.borrow()) {
                    Some(code)
                } else {
                    Some(Obj::<LcnfCode>::sset(
                        c.fvar_id().to_owned(),
                        c.i().to_owned(),
                        c.offset().to_owned(),
                        c.y().to_owned(),
                        c.ty().to_owned(),
                        new_k,
                    ))
                }
            }
            LcnfCodeView::Return(_) | LcnfCodeView::Jmp(_) | LcnfCodeView::Unreach(_) => Some(code),
            _ => None,
        }
    }

    fn collect_resets(&mut self, mut code: Ref<'_, LcnfCode>) -> bool {
        loop {
            match code.view() {
                LcnfCodeView::Let(c) => {
                    if let LcnfLetValueView::Reset(r) = c.decl().value().view() {
                        self.already_found.insert(r.var());
                    }
                    code = c.k();
                }
                LcnfCodeView::Uset(c) => { code = c.k(); }
                LcnfCodeView::Sset(c) => { code = c.k(); }
                LcnfCodeView::Jp(c) => {
                    if !self.collect_resets(c.decl().value()) {
                        return false;
                    }
                    code = c.k();
                }
                LcnfCodeView::Cases(c) => {
                    let alts = c.cases().alts();
                    for i in 0..alts.len() {
                        let k = match alts.get(i).unwrap().view() {
                            LcnfAltView::Alt(a) => a.code(),
                            LcnfAltView::CtorAlt(a) => a.code(),
                            LcnfAltView::Default(a) => a.code(),
                        };
                        if !self.collect_resets(k) {
                            return false;
                        }
                    }
                    return true;
                }
                LcnfCodeView::Unreach(_) | LcnfCodeView::Return(_) | LcnfCodeView::Jmp(_) => return true,
                _ => return false,
            }
        }
    }

    #[inline]
    fn may_reuse(&self, c1: Ref<'_, LcnfCtorInfo>, c2: Ref<'_, LcnfCtorInfo>) -> bool {
        pure_nat_eq(c1.size(), c2.size())
            && pure_nat_eq(c1.usize(), c2.usize())
            && pure_nat_eq(c1.ssize(), c2.ssize())
            && (self.relaxed_reuse || lean_rt::name::eq(name_get_prefix(c1.name()), name_get_prefix(c2.name())))
    }

    #[inline]
    fn mk_fresh_fvar_id(&mut self) -> Obj<FVarId> {
        let idx = self.ngen_idx;
        self.ngen_idx += 1;
        self.ngen_dirty = true;
        lean_rt::name::mk_num(self.ngen_prefix.clone(), idx)
    }

    #[inline]
    fn mk_fresh_binder_name(&mut self) -> Obj<Name> {
        let idx = self.next_idx;
        self.next_idx += 1;
        self.next_idx_dirty = true;
        lean_rt::name::mk_num(self.x_prefix.clone(), idx)
    }

    fn lookup_sig<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        fn_name: Ref<'_, Name>,
    ) -> R<Option<Option<SmallVec<[bool; 8]>>>> {
        let h = lean_rt::name::hash(fn_name);
        if let Some((_, _, cached)) = self
            .sig_cache
            .find(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fn_name) || lean_rt::name::eq(k.borrow(), fn_name)))
        {
            return Ok(Some(cached.clone()));
        }
        let Some(res) = super::env::compiler::lookup_impure_sig_borrows_in_env(rt, self.env.borrow(), fn_name)? else {
            return Ok(None);
        };
        self.sig_cache.insert_unique(h, (h, fn_name.to_owned(), res.clone()), |&(eh, _, _)| eh);
        Ok(Some(res))
    }

    fn run_s(&mut self, x: Ref<'_, FVarId>, info: Ref<'_, LcnfCtorInfo>, c: Obj<LcnfCode>) -> Option<Obj<LcnfCode>> {
        let w = self.mk_fresh_fvar_id();
        let (c, changed) = self.s_go(w.borrow(), info, c)?;
        if changed {
            let binder_name = self.mk_fresh_binder_name();
            let val = Obj::<LcnfLetValue>::reset(info.size().to_owned(), x.to_owned());
            let decl = Obj::<LcnfLetDecl>::new(w.clone(), binder_name, self.tobject_expr.clone(), val);
            let h = fvar_hash_index(w.borrow());
            self.upsert_lets.push((h, w, decl.clone()));
            Some(Obj::<LcnfCode>::let_(decl, c))
        } else {
            Some(c)
        }
    }

    fn s_go(
        &mut self,
        w: Ref<'_, FVarId>,
        info: Ref<'_, LcnfCtorInfo>,
        c: Obj<LcnfCode>,
    ) -> Option<(Obj<LcnfCode>, bool)> {
        match c.borrow().view() {
            LcnfCodeView::Let(x) => {
                let decl = x.decl();
                if let LcnfLetValueView::Ctor(ct) = decl.value().view() {
                    let info2 = ct.i();
                    if self.may_reuse(info, info2) {
                        let update_necessary = !pure_nat_eq(info.cidx(), info2.cidx());
                        let new_val = Obj::<LcnfLetValue>::reuse(
                            w.to_owned(),
                            info2.to_owned(),
                            update_necessary,
                            ct.args().to_owned(),
                        );
                        let mut dm = decl.to_owned().into_mut();
                        dm.set_value(new_val);
                        let new_decl = dm.into_obj();
                        let fv = new_decl.borrow().fvar_id().to_owned();
                        let h = fvar_hash_index(fv.borrow());
                        self.upsert_lets.push((h, fv, new_decl.clone()));
                        return Some((Obj::<LcnfCode>::let_(new_decl, x.k().to_owned()), true));
                    }
                }
                let k = x.k().to_owned();
                let (new_k, changed) = self.s_go(w, info, k.clone())?;
                if new_k.borrow().same(k.borrow()) {
                    Some((c, changed))
                } else {
                    Some((Obj::<LcnfCode>::let_(decl.to_owned(), new_k), changed))
                }
            }
            LcnfCodeView::Jp(x) => {
                let decl = x.decl().to_owned();
                let old_val = decl.borrow().value().to_owned();
                let (new_val, changed) = self.s_go(w, info, old_val.clone())?;
                if changed {
                    let new_decl = if new_val.borrow().same(old_val.borrow()) {
                        decl
                    } else {
                        let mut dm = decl.into_mut();
                        dm.set_value(new_val);
                        let updated = dm.into_obj();
                        self.jp_overrides.insert(updated.borrow().fvar_id().to_owned(), updated.clone());
                        updated
                    };
                    if new_decl.borrow().same(x.decl()) {
                        Some((c, true))
                    } else {
                        Some((Obj::<LcnfCode>::jp(new_decl, x.k().to_owned()), true))
                    }
                } else {
                    let k = x.k().to_owned();
                    let (new_k, k_changed) = self.s_go(w, info, k.clone())?;
                    if new_k.borrow().same(k.borrow()) {
                        Some((c, k_changed))
                    } else {
                        Some((Obj::<LcnfCode>::jp(decl, new_k), k_changed))
                    }
                }
            }
            LcnfCodeView::Cases(x) => {
                let cs = x.cases();
                let alts = cs.alts();
                let n = alts.len();
                let mut any_changed = false;
                let mut any_alt_obj_changed = false;
                let mut new_alts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(n);
                for i in 0..n {
                    let alt = alts.get(i).unwrap();
                    let old_k = match alt.view() {
                        LcnfAltView::Alt(a) => a.code().to_owned(),
                        LcnfAltView::CtorAlt(a) => a.code().to_owned(),
                        LcnfAltView::Default(a) => a.code().to_owned(),
                    };
                    let (new_k, ch) = self.s_go(w, info, old_k.clone())?;
                    if ch {
                        any_changed = true;
                    }
                    if new_k.borrow().same(old_k.borrow()) {
                        new_alts.push(alt.to_owned());
                    } else {
                        any_alt_obj_changed = true;
                        let updated = match alt.view() {
                            LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), new_k),
                            LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(new_k),
                            LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), a.params().to_owned(), new_k),
                        };
                        new_alts.push(updated);
                    }
                }
                if !any_alt_obj_changed {
                    Some((c, any_changed))
                } else {
                    let new_cs = Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        cs.result_type().to_owned(),
                        cs.discr().to_owned(),
                        Obj::array_of(new_alts.into_iter()),
                    );
                    Some((Obj::<LcnfCode>::cases(new_cs), any_changed))
                }
            }
            LcnfCodeView::Return(_) | LcnfCodeView::Jmp(_) | LcnfCodeView::Unreach(_) => Some((c, false)),
            LcnfCodeView::Sset(x) => {
                let k = x.k().to_owned();
                let (new_k, changed) = self.s_go(w, info, k.clone())?;
                if new_k.borrow().same(k.borrow()) {
                    Some((c, changed))
                } else {
                    Some((
                        Obj::<LcnfCode>::sset(
                            x.fvar_id().to_owned(),
                            x.i().to_owned(),
                            x.offset().to_owned(),
                            x.y().to_owned(),
                            x.ty().to_owned(),
                            new_k,
                        ),
                        changed,
                    ))
                }
            }
            LcnfCodeView::Uset(x) => {
                let k = x.k().to_owned();
                let (new_k, changed) = self.s_go(w, info, k.clone())?;
                if new_k.borrow().same(k.borrow()) {
                    Some((c, changed))
                } else {
                    Some((
                        Obj::<LcnfCode>::uset(x.fvar_id().to_owned(), x.i().to_owned(), x.y().to_owned(), new_k),
                        changed,
                    ))
                }
            }
            _ => None,
        }
    }

    fn classify_use<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        c: Ref<'_, LcnfCode>,
        x: Ref<'_, FVarId>,
        xh: u64,
    ) -> R<Option<UseClass>> {
        match c.view() {
            LcnfCodeView::Let(lc) => {
                let decl = lc.decl();
                let val = decl.value();
                match val.view() {
                    LcnfLetValueView::Fap(f) => {
                        let Some(sig_opt) = self.lookup_sig(rt, f.fn_())? else {
                            return Ok(None);
                        };
                        if let Some(borrows) = sig_opt {
                            let args = f.args();
                            let n = args.len().min(borrows.len());
                            let mut result = UseClass::None;
                            for i in 0..n {
                                if let LcnfArgView::Fvar(y) = args.get(i).unwrap().view() {
                                    if fvar_eq(y.fvar_id(), x, xh) {
                                        let borrow = borrows[i];
                                        result = match (result, borrow) {
                                            (UseClass::OwnedArg, true) => UseClass::Other,
                                            (UseClass::OwnedArg, false) => UseClass::OwnedArg,
                                            (UseClass::Other, _) => UseClass::Other,
                                            (UseClass::None, true) => UseClass::Other,
                                            (UseClass::None, false) => UseClass::OwnedArg,
                                        };
                                    }
                                }
                            }
                            Ok(Some(result))
                        } else {
                            let dep = let_value_has_target(rt, val, x, xh)?;
                            Ok(Some(if dep { UseClass::OwnedArg } else { UseClass::None }))
                        }
                    }
                    LcnfLetValueView::Pap(_) | LcnfLetValueView::Fvar(_) => {
                        let dep = let_value_has_target(rt, val, x, xh)?;
                        Ok(Some(if dep { UseClass::OwnedArg } else { UseClass::None }))
                    }
                    _ => {
                        let dep = expr_has_target(rt, decl.type_(), x, xh)?
                            || let_value_has_target(rt, val, x, xh)?;
                        Ok(Some(if dep { UseClass::Other } else { UseClass::None }))
                    }
                }
            }
            LcnfCodeView::Sset(sc) => {
                let dep = fvar_eq(sc.fvar_id(), x, xh) || fvar_eq(sc.y(), x, xh);
                Ok(Some(if dep { UseClass::Other } else { UseClass::None }))
            }
            LcnfCodeView::Uset(uc) => {
                let dep = fvar_eq(uc.fvar_id(), x, xh) || fvar_eq(uc.y(), x, xh);
                Ok(Some(if dep { UseClass::Other } else { UseClass::None }))
            }
            _ => Ok(None),
        }
    }

    fn run_d<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        x: Ref<'_, FVarId>,
        xh: u64,
        info: Ref<'_, LcnfCtorInfo>,
        c: Obj<LcnfCode>,
    ) -> R<Option<Obj<LcnfCode>>> {
        let Some((c, x_alive)) = self.d_go(rt, x, xh, info, c)? else {
            return Ok(None);
        };
        if x_alive {
            Ok(Some(c))
        } else {
            Ok(self.run_s(x, info, c))
        }
    }

    fn d_go<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        x: Ref<'_, FVarId>,
        xh: u64,
        info: Ref<'_, LcnfCtorInfo>,
        c: Obj<LcnfCode>,
    ) -> R<Option<(Obj<LcnfCode>, bool)>> {
        match c.borrow().view() {
            LcnfCodeView::Cases(cx) => {
                let Some(live) = is_fvar_live_in_memo(
                    rt,
                    c.borrow(),
                    x,
                    xh,
                    self.fun_decls.borrow(),
                    &self.jp_overrides,
                    &mut self.live_memo,
                    &mut self.live_visiting,
                )? else {
                    return Ok(None);
                };
                if live {
                    let cs = cx.cases();
                    let alts = cs.alts();
                    let n = alts.len();
                    let mut any_changed = false;
                    let mut new_alts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(n);
                    for i in 0..n {
                        let alt = alts.get(i).unwrap();
                        let old_k = match alt.view() {
                            LcnfAltView::Alt(a) => a.code().to_owned(),
                            LcnfAltView::CtorAlt(a) => a.code().to_owned(),
                            LcnfAltView::Default(a) => a.code().to_owned(),
                        };
                        let Some(new_k) = self.run_d(rt, x, xh, info, old_k.clone())? else {
                            return Ok(None);
                        };
                        if new_k.borrow().same(old_k.borrow()) {
                            new_alts.push(alt.to_owned());
                        } else {
                            any_changed = true;
                            let updated = match alt.view() {
                                LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), new_k),
                                LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(new_k),
                                LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), a.params().to_owned(), new_k),
                            };
                            new_alts.push(updated);
                        }
                    }
                    if !any_changed {
                        Ok(Some((c, true)))
                    } else {
                        let new_cs = Obj::<LcnfCases>::new(
                            cs.type_name().to_owned(),
                            cs.result_type().to_owned(),
                            cs.discr().to_owned(),
                            Obj::array_of(new_alts.into_iter()),
                        );
                        Ok(Some((Obj::<LcnfCode>::cases(new_cs), true)))
                    }
                } else {
                    Ok(Some((c, false)))
                }
            }
            LcnfCodeView::Jp(jx) => {
                let decl = jx.decl().to_owned();
                let k = jx.k().to_owned();
                let Some((new_k, found)) = self.d_go(rt, x, xh, info, k.clone())? else {
                    return Ok(None);
                };
                let old_val = decl.borrow().value().to_owned();
                let Some((new_val, _)) = self.d_go(rt, x, xh, info, old_val.clone())? else {
                    return Ok(None);
                };
                let new_decl = if new_val.borrow().same(old_val.borrow()) {
                    decl
                } else {
                    let mut dm = decl.into_mut();
                    dm.set_value(new_val);
                    let updated = dm.into_obj();
                    self.jp_overrides.insert(updated.borrow().fvar_id().to_owned(), updated.clone());
                    updated
                };
                if new_decl.borrow().same(jx.decl()) && new_k.borrow().same(k.borrow()) {
                    Ok(Some((c, found)))
                } else {
                    Ok(Some((Obj::<LcnfCode>::jp(new_decl, new_k), found)))
                }
            }
            LcnfCodeView::Let(_) | LcnfCodeView::Sset(_) | LcnfCodeView::Uset(_) => {
                if let LcnfCodeView::Let(lc) = c.borrow().view() {
                    if let LcnfLetValueView::Ctor(ct) = lc.decl().value().view() {
                        if args_has_target(rt, ct.args(), x, xh)? {
                            return Ok(Some((c, true)));
                        }
                    }
                }
                let old_k = match c.borrow().view() {
                    LcnfCodeView::Let(lc) => lc.k().to_owned(),
                    LcnfCodeView::Sset(sc) => sc.k().to_owned(),
                    LcnfCodeView::Uset(uc) => uc.k().to_owned(),
                    _ => unreachable!(),
                };
                let Some((k, found)) = self.d_go(rt, x, xh, info, old_k.clone())? else {
                    return Ok(None);
                };
                let (final_k, alive) = if found {
                    (k, true)
                } else {
                    let Some(cls) = self.classify_use(rt, c.borrow(), x, xh)? else {
                        return Ok(None);
                    };
                    match cls {
                        UseClass::OwnedArg => (k, true),
                        UseClass::Other => {
                            let Some(sk) = self.run_s(x, info, k) else {
                                return Ok(None);
                            };
                            (sk, true)
                        }
                        UseClass::None => (k, false),
                    }
                };
                if final_k.borrow().same(old_k.borrow()) {
                    Ok(Some((c, alive)))
                } else {
                    let updated = match c.borrow().view() {
                        LcnfCodeView::Let(lc) => Obj::<LcnfCode>::let_(lc.decl().to_owned(), final_k),
                        LcnfCodeView::Sset(sc) => Obj::<LcnfCode>::sset(
                            sc.fvar_id().to_owned(),
                            sc.i().to_owned(),
                            sc.offset().to_owned(),
                            sc.y().to_owned(),
                            sc.ty().to_owned(),
                            final_k,
                        ),
                        LcnfCodeView::Uset(uc) => Obj::<LcnfCode>::uset(
                            uc.fvar_id().to_owned(),
                            uc.i().to_owned(),
                            uc.y().to_owned(),
                            final_k,
                        ),
                        _ => unreachable!(),
                    };
                    Ok(Some((updated, alive)))
                }
            }
            LcnfCodeView::Return(_) | LcnfCodeView::Jmp(_) | LcnfCodeView::Unreach(_) => {
                let Some(live) = is_fvar_live_in_memo(
                    rt,
                    c.borrow(),
                    x,
                    xh,
                    self.fun_decls.borrow(),
                    &self.jp_overrides,
                    &mut self.live_memo,
                    &mut self.live_visiting,
                )? else {
                    return Ok(None);
                };
                Ok(Some((c, live)))
            }
            _ => Ok(None),
        }
    }

    fn insert_reset_reuse_code<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        c: Obj<LcnfCode>,
    ) -> R<Option<Obj<LcnfCode>>> {
        match c.borrow().view() {
            LcnfCodeView::Cases(cx) => {
                let cs = cx.cases();
                let discr = cs.discr().to_owned();
                let discr_hash = lean_rt::name::hash(discr.borrow());
                let already_found = self.already_found.contains(discr.borrow());
                let borrowed = self.ownedness.get(discr.borrow()) == Ownedness::Borrow;
                let inserted = self.already_found.insert(discr.borrow());
                let alts = cs.alts();
                let n = alts.len();
                let mut any_changed = false;
                let mut new_alts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(n);
                let mut ok = true;
                for i in 0..n {
                    let alt = alts.get(i).unwrap();
                    let old_k = match alt.view() {
                        LcnfAltView::Alt(a) => a.code().to_owned(),
                        LcnfAltView::CtorAlt(a) => a.code().to_owned(),
                        LcnfAltView::Default(a) => a.code().to_owned(),
                    };
                    let Some(k1) = self.insert_reset_reuse_code(rt, old_k.clone())? else {
                        ok = false;
                        break;
                    };
                    let final_k = match alt.view() {
                        LcnfAltView::CtorAlt(a) => {
                            let info = a.info();
                            if ctor_info_is_scalar(info) || already_found || borrowed {
                                k1
                            } else {
                                self.live_memo.clear();
                                let Some(k2) = self.run_d(rt, discr.borrow(), discr_hash, info, k1)? else {
                                    ok = false;
                                    break;
                                };
                                k2
                            }
                        }
                        _ => k1,
                    };
                    if final_k.borrow().same(old_k.borrow()) {
                        new_alts.push(alt.to_owned());
                    } else {
                        any_changed = true;
                        let updated = match alt.view() {
                            LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), final_k),
                            LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(final_k),
                            LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), a.params().to_owned(), final_k),
                        };
                        new_alts.push(updated);
                    }
                }
                if inserted {
                    self.already_found.remove(discr.borrow());
                }
                if !ok {
                    return Ok(None);
                }
                if !any_changed {
                    Ok(Some(c))
                } else {
                    let new_cs = Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        cs.result_type().to_owned(),
                        discr,
                        Obj::array_of(new_alts.into_iter()),
                    );
                    Ok(Some(Obj::<LcnfCode>::cases(new_cs)))
                }
            }
            LcnfCodeView::Jp(jx) => {
                let decl = jx.decl().to_owned();
                let old_val = decl.borrow().value().to_owned();
                let Some(new_val) = self.insert_reset_reuse_code(rt, old_val.clone())? else {
                    return Ok(None);
                };
                let new_decl = if new_val.borrow().same(old_val.borrow()) {
                    decl
                } else {
                    let mut dm = decl.into_mut();
                    dm.set_value(new_val);
                    let updated = dm.into_obj();
                    self.jp_overrides.insert(updated.borrow().fvar_id().to_owned(), updated.clone());
                    updated
                };
                let k = jx.k().to_owned();
                let Some(new_k) = self.insert_reset_reuse_code(rt, k.clone())? else {
                    return Ok(None);
                };
                if new_decl.borrow().same(jx.decl()) && new_k.borrow().same(k.borrow()) {
                    Ok(Some(c))
                } else {
                    Ok(Some(Obj::<LcnfCode>::jp(new_decl, new_k)))
                }
            }
            LcnfCodeView::Let(lc) => {
                let k = lc.k().to_owned();
                let Some(new_k) = self.insert_reset_reuse_code(rt, k.clone())? else {
                    return Ok(None);
                };
                if new_k.borrow().same(k.borrow()) {
                    Ok(Some(c))
                } else {
                    Ok(Some(Obj::<LcnfCode>::let_(lc.decl().to_owned(), new_k)))
                }
            }
            LcnfCodeView::Uset(uc) => {
                let k = uc.k().to_owned();
                let Some(new_k) = self.insert_reset_reuse_code(rt, k.clone())? else {
                    return Ok(None);
                };
                if new_k.borrow().same(k.borrow()) {
                    Ok(Some(c))
                } else {
                    Ok(Some(Obj::<LcnfCode>::uset(uc.fvar_id().to_owned(), uc.i().to_owned(), uc.y().to_owned(), new_k)))
                }
            }
            LcnfCodeView::Sset(sc) => {
                let k = sc.k().to_owned();
                let Some(new_k) = self.insert_reset_reuse_code(rt, k.clone())? else {
                    return Ok(None);
                };
                if new_k.borrow().same(k.borrow()) {
                    Ok(Some(c))
                } else {
                    Ok(Some(Obj::<LcnfCode>::sset(
                        sc.fvar_id().to_owned(),
                        sc.i().to_owned(),
                        sc.offset().to_owned(),
                        sc.y().to_owned(),
                        sc.ty().to_owned(),
                        new_k,
                    )))
                }
            }
            LcnfCodeView::Return(_) | LcnfCodeView::Jmp(_) | LcnfCodeView::Unreach(_) => Ok(Some(c)),
            _ => Ok(None),
        }
    }
}

lean_rt::prim! {
    fn lcnf_decl_insert_reset_reuse[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfDeclInsertResetReuse => (decl, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        if !c_ctx.config().reset_reuse() {
            return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl));
        }
        let code = match decl.borrow().value().view() {
            LcnfDeclValueView::Extern(_) => return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl)),
            LcnfDeclValueView::Code(c) => c.code().to_owned(),
        };
        let (fun_decls, next_idx_opt) = c_st.with_value(rt, |st| {
            (st.lctx().fun_decls_impure().to_owned(), st.next_idx().to_machine())
        });
        let (env, ngen_prefix, ngen_idx_opt) = core_st.with_value(rt, |st| {
            let ng = st.ngen();
            (st.env().to_owned(), ng.name_prefix().to_owned(), ng.idx().to_machine())
        });
        let (Some(next_idx), Some(ngen_idx)) = (next_idx_opt, ngen_idx_opt) else {
            return rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w));
        };
        let tobj_name = lean_rt::name::mk_str(Obj::<Name>::anonymous_impl(), "tobj");
        let tobject_expr = super::terms::mk_const(rt, tobj_name, Obj::<List<Level>>::list_of(std::iter::empty()))?;
        let x_prefix = lean_rt::name::mk_str(Obj::<Name>::anonymous_impl(), "_x");
        let mut ctx = ResetReuseCtx {
            env,
            fun_decls,
            jp_overrides: JpMap::new(),
            upsert_params: Vec::new(),
            upsert_lets: Vec::new(),
            ngen_prefix,
            ngen_idx,
            ngen_dirty: false,
            next_idx,
            next_idx_dirty: false,
            x_prefix,
            tobject_expr,
            ownedness: OwnednessMap::new(),
            already_found: LocalFVarSet::new(),
            relaxed_reuse: false,
            sig_cache: HashTable::new(),
            live_memo: FxHashMap::default(),
            live_visiting: FxHashSet::default(),
        };
        if !ctx.analyze_propagated_borrows(decl.borrow().to_signature().params(), code.borrow()) {
            drop(ctx);
            return rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w));
        }
        let old_params = decl.borrow().to_signature().params().to_owned();
        let new_params = ctx.apply_ownedness_params(old_params.clone());
        let Some(code1) = ctx.apply_ownedness_code(code.clone()) else {
            drop(ctx);
            return rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w));
        };
        ctx.relaxed_reuse = false;
        let Some(code2) = ctx.insert_reset_reuse_code(rt, code1)? else {
            drop(ctx);
            return rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w));
        };
        ctx.relaxed_reuse = true;
        ctx.already_found = LocalFVarSet::new();
        if !ctx.collect_resets(code2.borrow()) {
            drop(ctx);
            return rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w));
        }
        let Some(code3) = ctx.insert_reset_reuse_code(rt, code2)? else {
            drop(ctx);
            return rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w));
        };
        let ResetReuseCtx {
            ngen_dirty,
            ngen_idx: final_ngen_idx,
            next_idx_dirty: next_dirty,
            next_idx: final_next_idx,
            jp_overrides,
            upsert_params: up_p,
            upsert_lets: up_l,
            ..
        } = ctx;
        if ngen_dirty {
            core_st.modify(rt, |st| {
                let mut sm = st.into_mut();
                sm.update_ngen(|ng| {
                    let mut nm = ng.into_mut();
                    nm.set_idx(Obj::of_u64(final_ngen_idx));
                    nm.into_obj()
                });
                (sm.into_obj(), ())
            })?;
        }
        let upsert_funs = jp_overrides.into_upsert_vec();
        if next_dirty || !up_p.is_empty() || !up_l.is_empty() || !upsert_funs.is_empty() {
            c_st.modify(rt, |st| {
                let mut stm = st.into_mut();
                if next_dirty {
                    stm.set_next_idx(Obj::of_u64(final_next_idx));
                }
                if !up_p.is_empty() || !up_l.is_empty() || !upsert_funs.is_empty() {
                    stm.update_lctx(|lctx| {
                        let mut lm = lctx.into_mut();
                        if !up_p.is_empty() {
                            lm.update_params_impure(|m| bulk_upsert_fvar_map(m, up_p));
                        }
                        if !up_l.is_empty() {
                            lm.update_let_decls_impure(|m| bulk_upsert_fvar_map(m, up_l));
                        }
                        if !upsert_funs.is_empty() {
                            lm.update_fun_decls_impure(|m| bulk_upsert_fvar_map(m, upsert_funs));
                        }
                        lm.into_obj()
                    });
                }
                (stm.into_obj(), ())
            })?;
        }
        let params_changed = !new_params.borrow().same(old_params.borrow());
        let code_changed = !code3.borrow().same(code.borrow());
        if !params_changed && !code_changed {
            return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl));
        }
        let mut dm = decl.into_mut();
        if params_changed {
            dm.update_to_signature(|sig| {
                let mut sm = sig.into_mut();
                sm.set_params(new_params);
                sm.into_obj()
            });
        }
        if code_changed {
            dm.set_value(Obj::<LcnfDeclValue>::code(code3));
        }
        Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(dm.into_obj()))
    }
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.Simp.inlineCandidate?
// ---------------------------------------------------------------------------

pub(super) fn code_size_le(root: Ref<'_, LcnfCode>, max: u64) -> bool {
    let mut n: u64 = 0;
    let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
    let mut cur = root;
    loop {
        match cur.view() {
            LcnfCodeView::Let(c) => {
                n += 1;
                if n > max { return false; }
                cur = c.k();
                continue;
            }
            LcnfCodeView::Oset(c) => {
                n += 1;
                if n > max { return false; }
                cur = c.k();
                continue;
            }
            LcnfCodeView::Sset(c) => {
                n += 1;
                if n > max { return false; }
                cur = c.k();
                continue;
            }
            LcnfCodeView::Uset(c) => {
                n += 1;
                if n > max { return false; }
                cur = c.k();
                continue;
            }
            LcnfCodeView::Inc(c) => {
                n += 1;
                if n > max { return false; }
                cur = c.k();
                continue;
            }
            LcnfCodeView::Dec(c) => {
                n += 1;
                if n > max { return false; }
                cur = c.k();
                continue;
            }
            LcnfCodeView::SetTag(c) => {
                n += 1;
                if n > max { return false; }
                cur = c.k();
                continue;
            }
            LcnfCodeView::Del(c) => {
                n += 1;
                if n > max { return false; }
                cur = c.k();
                continue;
            }
            LcnfCodeView::Jp(c) => {
                n += 1;
                if n > max { return false; }
                stack.push(c.k());
                cur = c.decl().value();
                continue;
            }
            LcnfCodeView::Fun(c) => {
                n += 1;
                if n > max { return false; }
                stack.push(c.k());
                cur = c.decl().value();
                continue;
            }
            LcnfCodeView::Cases(c) => {
                n += 1;
                if n > max { return false; }
                let alts = c.cases().alts();
                for i in (0..alts.len()).rev() {
                    let k = match alts.get(i).unwrap().view() {
                        LcnfAltView::Alt(a) => a.code(),
                        LcnfAltView::CtorAlt(a) => a.code(),
                        LcnfAltView::Default(a) => a.code(),
                    };
                    stack.push(k);
                }
            }
            LcnfCodeView::Jmp(_) => {
                n += 1;
                if n > max { return false; }
            }
            LcnfCodeView::Return(_) | LcnfCodeView::Unreach(_) => {}
        }
        match stack.pop() {
            Some(next) => cur = next,
            None => return true,
        }
    }
}

pub(super) fn decl_is_cases_on_param<'a>(params: Ref<'_, Array<LcnfParam>>, mut code: Ref<'a, LcnfCode>) -> Option<usize> {
    loop {
        match code.view() {
            LcnfCodeView::Let(c) => code = c.k(),
            LcnfCodeView::Jp(c) => code = c.k(),
            LcnfCodeView::Fun(c) => code = c.k(),
            LcnfCodeView::Cases(c) => {
                let discr = c.cases().discr();
                let dh = lean_rt::name::hash(discr);
                for i in 0..params.len() {
                    let pfv = params.get(i).unwrap().fvar_id();
                    if fvar_eq(pfv, discr, dh) {
                        return Some(i);
                    }
                }
                return None;
            }
            _ => return None,
        }
    }
}

#[inline]
pub(super) fn is_name_simple(n: Ref<'_, Name>, s: &[u8]) -> bool {
    matches!(n.view(), NameView::Str(x) if matches!(x.pre().view(), NameView::Anonymous) && x.str().bytes() == s)
}

pub(super) fn instantiate_pure_params_levels<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    ps_arr: Ref<'_, Array<LcnfParam>>,
    lps: Ref<'_, List<Name>>,
    us: Ref<'_, List<Level>>,
) -> R<Obj<Array<LcnfParam>>> {
    let n = ps_arr.len();
    let mut out: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(n);
    let mut changed = false;
    for i in 0..n {
        let p = ps_arr.get(i).unwrap();
        let nty = super::terms::levels::instantiate_list::<C, false>(rt, p.type_(), lps, us)?;
        if nty.borrow().same(p.type_()) {
            out.push(p.to_owned());
        } else {
            changed = true;
            out.push(Obj::<LcnfParam>::new(p.fvar_id().to_owned(), p.binder_name().to_owned(), nty, p.borrow()));
        }
    }
    if !changed {
        return Ok(ps_arr.to_owned());
    }
    Ok(Obj::array_of(out.into_iter()))
}

pub(super) fn instantiate_pure_args_levels<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    args: Ref<'_, Array<LcnfArg>>,
    lps: Ref<'_, List<Name>>,
    us: Ref<'_, List<Level>>,
) -> R<Obj<Array<LcnfArg>>> {
    let n = args.len();
    let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(n);
    let mut changed = false;
    for i in 0..n {
        let a = args.get(i).unwrap();
        if let LcnfArgView::Type(t) = a.view() {
            let ne = super::terms::levels::instantiate_list::<C, false>(rt, t.expr(), lps, us)?;
            if ne.borrow().same(t.expr()) {
                out.push(a.to_owned());
            } else {
                changed = true;
                out.push(Obj::<LcnfArg>::type_(ne));
            }
        } else {
            out.push(a.to_owned());
        }
    }
    if !changed {
        return Ok(args.to_owned());
    }
    Ok(Obj::array_of(out.into_iter()))
}

pub(super) fn instantiate_pure_let_value_levels<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    val: Ref<'_, LcnfLetValue>,
    lps: Ref<'_, List<Name>>,
    us: Ref<'_, List<Level>>,
) -> R<Obj<LcnfLetValue>> {
    match val.view() {
        LcnfLetValueView::Const(c) => {
            let nvs = super::terms::levels::instantiate_level_list(rt, c.us(), lps, us)?;
            let nargs = instantiate_pure_args_levels(rt, c.args(), lps, us)?;
            if nvs.borrow().same(c.us()) && nargs.borrow().same(c.args()) {
                Ok(val.to_owned())
            } else {
                Ok(Obj::<LcnfLetValue>::const_(c.decl_name().to_owned(), nvs, nargs))
            }
        }
        LcnfLetValueView::Fvar(f) => {
            let nargs = instantiate_pure_args_levels(rt, f.args(), lps, us)?;
            if nargs.borrow().same(f.args()) {
                Ok(val.to_owned())
            } else {
                Ok(Obj::<LcnfLetValue>::fvar(f.fvar_id().to_owned(), nargs))
            }
        }
        _ => Ok(val.to_owned()),
    }
}

pub(super) fn instantiate_pure_fun_decl_levels<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    fd: Ref<'_, LcnfFunDecl>,
    lps: Ref<'_, List<Name>>,
    us: Ref<'_, List<Level>>,
) -> R<Obj<LcnfFunDecl>> {
    let nty = super::terms::levels::instantiate_list::<C, false>(rt, fd.type_(), lps, us)?;
    let nps = instantiate_pure_params_levels(rt, fd.params(), lps, us)?;
    let nval = instantiate_pure_code_levels(rt, fd.value(), lps, us)?;
    if nty.borrow().same(fd.type_()) && nps.borrow().same(fd.params()) && nval.borrow().same(fd.value()) {
        Ok(fd.to_owned())
    } else {
        Ok(Obj::<LcnfFunDecl>::new(fd.fvar_id().to_owned(), fd.binder_name().to_owned(), nps, nty, nval))
    }
}

pub(super) fn instantiate_pure_code_levels<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    mut cur: Ref<'_, LcnfCode>,
    lps: Ref<'_, List<Name>>,
    us: Ref<'_, List<Level>>,
) -> R<Obj<LcnfCode>> {
    enum Step<'a> {
        Let(Ref<'a, LcnfCode>, Obj<LcnfLetDecl>),
        Fun(Ref<'a, LcnfCode>, Obj<LcnfFunDecl>),
        Jp(Ref<'a, LcnfCode>, Obj<LcnfFunDecl>),
    }
    let mut stack: Vec<Step<'_>> = Vec::new();
    let mut tail = loop {
        match cur.view() {
            LcnfCodeView::Let(x) => {
                let d = x.decl();
                let nty = super::terms::levels::instantiate_list::<C, false>(rt, d.type_(), lps, us)?;
                let nval = instantiate_pure_let_value_levels(rt, d.value(), lps, us)?;
                let nd = if nty.borrow().same(d.type_()) && nval.borrow().same(d.value()) {
                    d.to_owned()
                } else {
                    Obj::<LcnfLetDecl>::new(d.fvar_id().to_owned(), d.binder_name().to_owned(), nty, nval)
                };
                stack.push(Step::Let(cur, nd));
                cur = x.k();
            }
            LcnfCodeView::Fun(x) => {
                let nd = instantiate_pure_fun_decl_levels(rt, x.decl(), lps, us)?;
                stack.push(Step::Fun(cur, nd));
                cur = x.k();
            }
            LcnfCodeView::Jp(x) => {
                let nd = instantiate_pure_fun_decl_levels(rt, x.decl(), lps, us)?;
                stack.push(Step::Jp(cur, nd));
                cur = x.k();
            }
            LcnfCodeView::Cases(x) => {
                let c = x.cases();
                let nty = super::terms::levels::instantiate_list::<C, false>(rt, c.result_type(), lps, us)?;
                let alts = c.alts();
                let mut nalts: SmallVec<[Obj<LcnfAlt>; 4]> = SmallVec::with_capacity(alts.len());
                let mut alts_changed = false;
                for i in 0..alts.len() {
                    let alt = alts.get(i).unwrap();
                    match alt.view() {
                        LcnfAltView::Default(a) => {
                            let nk = instantiate_pure_code_levels(rt, a.code(), lps, us)?;
                            if nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                alts_changed = true;
                                nalts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::Alt(a) => {
                            let nps = instantiate_pure_params_levels(rt, a.params(), lps, us)?;
                            let nk = instantiate_pure_code_levels(rt, a.code(), lps, us)?;
                            if nps.borrow().same(a.params()) && nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                alts_changed = true;
                                nalts.push(Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), nps, nk));
                            }
                        }
                        LcnfAltView::CtorAlt(a) => {
                            let nk = instantiate_pure_code_levels(rt, a.code(), lps, us)?;
                            if nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                alts_changed = true;
                                nalts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
                            }
                        }
                    }
                }
                if !alts_changed && nty.borrow().same(c.result_type()) {
                    break cur.to_owned();
                }
                let nalts_arr = if alts_changed { Obj::array_of(nalts.into_iter()) } else { alts.to_owned() };
                break Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                    c.type_name().to_owned(),
                    nty,
                    c.discr().to_owned(),
                    nalts_arr,
                ));
            }
            LcnfCodeView::Jmp(x) => {
                let nargs = instantiate_pure_args_levels(rt, x.args(), lps, us)?;
                if nargs.borrow().same(x.args()) {
                    break cur.to_owned();
                }
                break Obj::<LcnfCode>::jmp(x.fvar_id().to_owned(), nargs);
            }
            LcnfCodeView::Unreach(x) => {
                let nty = super::terms::levels::instantiate_list::<C, false>(rt, x.type_(), lps, us)?;
                if nty.borrow().same(x.type_()) {
                    break cur.to_owned();
                }
                break Obj::<LcnfCode>::unreach(nty);
            }
            _ => break cur.to_owned(),
        }
    };
    for step in stack.into_iter().rev() {
        tail = match step {
            Step::Let(orig, nd) => {
                let LcnfCodeView::Let(x) = orig.view() else { unreachable!() };
                if nd.borrow().same(x.decl()) && tail.borrow().same(x.k()) {
                    orig.to_owned()
                } else {
                    Obj::<LcnfCode>::let_(nd, tail)
                }
            }
            Step::Fun(orig, nd) => {
                let LcnfCodeView::Fun(x) = orig.view() else { unreachable!() };
                if nd.borrow().same(x.decl()) && tail.borrow().same(x.k()) {
                    orig.to_owned()
                } else {
                    Obj::<LcnfCode>::fun(nd, tail)
                }
            }
            Step::Jp(orig, nd) => {
                let LcnfCodeView::Jp(x) = orig.view() else { unreachable!() };
                if nd.borrow().same(x.decl()) && tail.borrow().same(x.k()) {
                    orig.to_owned()
                } else {
                    Obj::<LcnfCode>::jp(nd, tail)
                }
            }
        };
    }
    Ok(tail)
}

#[inline]
pub(super) fn name_ends_with_override(n: Ref<'_, Name>) -> bool {
    matches!(n.view(), NameView::Str(x) if x.str().bytes() == b"_override")
}

fn find_pure_fun_decl_obj<'a>(lctx: Ref<'a, LcnfLCtx>, mut fvar_id: Ref<'a, FVarId>) -> Option<Obj<LcnfFunDecl>> {
    loop {
        if let Some(fd) = fvar_hashmap_find(lctx.fun_decls_pure(), fvar_id) {
            return Some(fd.to_owned());
        }
        let ld = fvar_hashmap_find(lctx.let_decls_pure(), fvar_id)?;
        match ld.value().view() {
            LcnfLetValueView::Fvar(f) if f.args().len() == 0 => {
                fvar_id = f.fvar_id();
            }
            _ => return None,
        }
    }
}

fn find_pure_type_obj(lctx: Ref<'_, LcnfLCtx>, fvar_id: Ref<'_, FVarId>) -> Option<Obj<Expr>> {
    if let Some(d) = fvar_hashmap_find(lctx.let_decls_pure(), fvar_id) {
        return Some(d.type_().to_owned());
    }
    if let Some(p) = fvar_hashmap_find(lctx.params_pure(), fvar_id) {
        return Some(p.type_().to_owned());
    }
    if let Some(f) = fvar_hashmap_find(lctx.fun_decls_pure(), fvar_id) {
        return Some(f.type_().to_owned());
    }
    None
}

lean_rt::prim! {
    fn lcnf_simp_inline_candidate[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfSimpInlineCandidate => (e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Opt<LcnfInlineCandidateInfo>>> {
        let none_res = || Obj::<EstOut<Any, Any, Opt<LcnfInlineCandidateInfo>>>::ok(Obj::<Opt<LcnfInlineCandidateInfo>>::none());
        match e.borrow().view() {
            LcnfLetValueView::Const(c) => {
                let decl_name = c.decl_name();
                let args = c.args();
                if is_name_simple(decl_name, b"inline")
                    && args.len() == 2
                    && matches!(args.get(1).unwrap().view(), LcnfArgView::Fvar(_))
                {
                    return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                }
                if !s_ctx.config().inline_defs() {
                    return Ok(none_res());
                }
                let phase = c_ctx.phase();
                if phase > 1 {
                    return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                }
                let env = core_st.with_value(rt, |st| st.env().to_owned());
                let Some(small_thresh) = c_ctx.config().small_threshold().to_machine::<u64>() else {
                    return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                };
                let Some(decl_opt) = super::env::compiler::lookup_decl_for_inline_in_env(
                    rt,
                    env.borrow(),
                    decl_name,
                    phase,
                    small_thresh,
                    false,
                )? else {
                    return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                };
                let super::env::InlineDeclLookup::Code(decl_owned) = decl_opt else {
                    return Ok(none_res());
                };
                let decl = decl_owned.borrow();
                let LcnfDeclValueView::Code(code_wrap) = decl.value().view() else {
                    return Ok(none_res());
                };
                let code = code_wrap.code();
                let inline_attr = decl.inline_attr().get().map(|k| k.view());
                let is_if_reduce = matches!(inline_attr, Some(LcnfInlineAttributeKindView::InlineIfReduce));
                if !is_if_reduce && decl.recursive() {
                    return Ok(none_res());
                }
                let sig = decl.to_signature();
                let params = sig.params();
                // Cheap O(1) rejections before hitting `is_instance_in_env`:
                if !s_ctx.config().inline_partial() && args.len() < params.len() {
                    return Ok(none_res());
                }
                let should_inline = match inline_attr {
                    Some(LcnfInlineAttributeKindView::AlwaysInline)
                    | Some(LcnfInlineAttributeKindView::Inline)
                    | Some(LcnfInlineAttributeKindView::InlineIfReduce) => true,
                    Some(LcnfInlineAttributeKindView::Noinline) => false,
                    _ => {
                        let Some(thresh) = c_ctx.config().small_threshold().to_machine() else {
                            return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                        };
                        code_size_le(code, thresh)
                    }
                };
                if !should_inline {
                    return Ok(none_res());
                }
                if phase == 0 {
                    if name_ends_with_override(sig.name()) {
                        return Ok(none_res());
                    }
                    let Some(is_inst) = super::env::is_instance_in_env(rt, env.borrow(), sig.name())? else {
                        return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                    };
                    if is_inst {
                        return Ok(none_res());
                    }
                }
                if is_if_reduce {
                    let Some(param_idx) = decl_is_cases_on_param(params, code) else {
                        return Ok(none_res());
                    };
                    if param_idx >= args.len() {
                        return Ok(none_res());
                    }
                    let LcnfArgView::Fvar(arg_fv) = args.get(param_idx).unwrap().view() else {
                        return Ok(none_res());
                    };
                    let ctor_name_opt = c_st.with_value(rt, |st| {
                        let ld = fvar_hashmap_find(st.lctx().let_decls_pure(), arg_fv.fvar_id())?;
                        match ld.value().view() {
                            LcnfLetValueView::Const(cc) => Some(cc.decl_name().to_owned()),
                            _ => None,
                        }
                    });
                    let Some(ctor_name) = ctor_name_opt else {
                        return Ok(none_res());
                    };
                    let Some(is_ctor) = super::env::is_ctor_in_env(rt, env.borrow(), ctor_name.borrow())? else {
                        return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                    };
                    if !is_ctor {
                        return Ok(none_res());
                    }
                }
                let (inst_params, inst_code, inst_type) = if c.us().uncons().is_some() && sig.level_params().uncons().is_some() {
                    let ps = sig.level_params();
                    let us = c.us();
                    let ip = instantiate_pure_params_levels(rt, params, ps, us)?;
                    let ic = instantiate_pure_code_levels(rt, code, ps, us)?;
                    let it = super::terms::levels::instantiate_list::<C, false>(rt, sig.type_(), ps, us)?;
                    (ip, ic, it)
                } else {
                    (params.to_owned(), code.to_owned(), sig.type_().to_owned())
                };
                let mut inc_ok = true;
                s_st.modify(rt, |st| {
                    if let Some(cur) = st.borrow().inline().to_machine::<u64>() {
                        let mut sm = st.into_mut();
                        sm.set_inline(Obj::of_u64(cur + 1));
                        (sm.into_obj(), ())
                    } else {
                        inc_ok = false;
                        (st, ())
                    }
                })?;
                if !inc_ok {
                    return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                }
                let info = Obj::<LcnfInlineCandidateInfo>::new(
                    false,
                    inst_params,
                    inst_code,
                    inst_type,
                    args.to_owned(),
                    is_if_reduce,
                    decl.recursive(),
                );
                Ok(Obj::<EstOut<Any, Any, Opt<LcnfInlineCandidateInfo>>>::ok(
                    Obj::<Opt<LcnfInlineCandidateInfo>>::some(info),
                ))
            }
            LcnfLetValueView::Fvar(f) => {
                let fvar_id = f.fvar_id();
                let args = f.args();
                let decl_and_type = c_st.with_value(rt, |st| {
                    let lctx = st.lctx();
                    let decl = find_pure_fun_decl_obj(lctx, fvar_id)?;
                    Some((decl, find_pure_type_obj(lctx, fvar_id)))
                });
                let Some((decl, f_type_opt)) = decl_and_type else {
                    return Ok(none_res());
                };
                if args.len() == 0 {
                    return Ok(none_res());
                }
                let once_or_must = s_st.with_value(rt, |st| {
                    match fvar_hashmap_find(st.fun_decl_info_map(), decl.borrow().fvar_id()) {
                        Some(info) => matches!(info.view(), LcnfFunDeclInfoView::Once | LcnfFunDeclInfoView::MustInline),
                        None => false,
                    }
                });
                if !once_or_must {
                    let Some(thresh) = c_ctx.config().small_threshold().to_machine() else {
                        return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                    };
                    if !code_size_le(decl.borrow().value(), thresh) {
                        return Ok(none_res());
                    }
                }
                let Some(f_type) = f_type_opt else {
                    return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                };
                let mut inc_ok = true;
                s_st.modify(rt, |st| {
                    if let Some(cur) = st.borrow().inline_local().to_machine::<u64>() {
                        let mut sm = st.into_mut();
                        sm.set_inline_local(Obj::of_u64(cur + 2));
                        (sm.into_obj(), ())
                    } else {
                        inc_ok = false;
                        (st, ())
                    }
                })?;
                if !inc_ok {
                    return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                }
                let info = Obj::<LcnfInlineCandidateInfo>::new(
                    true,
                    decl.borrow().params().to_owned(),
                    decl.borrow().value().to_owned(),
                    f_type,
                    args.to_owned(),
                    false,
                    false,
                );
                Ok(Obj::<EstOut<Any, Any, Opt<LcnfInlineCandidateInfo>>>::ok(
                    Obj::<Opt<LcnfInlineCandidateInfo>>::some(info),
                ))
            }
            _ => Ok(none_res()),
        }
    }
}


// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.ExplicitRC (Decl.explicitRc)
// ---------------------------------------------------------------------------

#[derive(Clone, Default)]
struct BitSet {
    words: SmallVec<[u64; 4]>,
}

impl BitSet {
    #[inline]
    fn contains(&self, id: u32) -> bool {
        let wi = (id as usize) >> 6;
        wi < self.words.len() && (self.words[wi] & (1u64 << (id & 63))) != 0
    }

    #[inline]
    fn insert(&mut self, id: u32) -> bool {
        let wi = (id as usize) >> 6;
        if wi >= self.words.len() {
            self.words.resize(wi + 1, 0);
        }
        let bit = 1u64 << (id & 63);
        let prev = (self.words[wi] & bit) != 0;
        self.words[wi] |= bit;
        !prev
    }

    #[inline]
    fn remove(&mut self, id: u32) {
        let wi = (id as usize) >> 6;
        if wi < self.words.len() {
            self.words[wi] &= !(1u64 << (id & 63));
        }
    }

    #[inline]
    fn union_with(&mut self, other: &BitSet) {
        if other.words.len() > self.words.len() {
            self.words.resize(other.words.len(), 0);
        }
        for (dst, &src) in self.words.iter_mut().zip(other.words.iter()) {
            *dst |= src;
        }
    }

    #[inline]
    fn union_minus(&mut self, src: &BitSet, excl: &BitSet) {
        if src.words.len() > self.words.len() {
            self.words.resize(src.words.len(), 0);
        }
        let excl_len = excl.words.len();
        for (i, &w) in src.words.iter().enumerate() {
            let e = if i < excl_len { excl.words[i] } else { 0 };
            self.words[i] |= w & !e;
        }
    }

    #[inline]
    fn clear(&mut self) {
        for w in &mut self.words {
            *w = 0;
        }
    }

    #[inline]
    fn for_each_one(&self, mut f: impl FnMut(u32)) {
        for (wi, &word) in self.words.iter().enumerate() {
            let mut w = word;
            let base = (wi as u32) << 6;
            while w != 0 {
                let tz = w.trailing_zeros();
                f(base + tz);
                w &= w - 1;
            }
        }
    }
}

#[derive(Clone, Default)]
struct RcLiveVars {
    vars: BitSet,
    borrows: BitSet,
}

impl RcLiveVars {
    #[inline]
    fn union_with(&mut self, other: &RcLiveVars) {
        self.vars.union_with(&other.vars);
        self.borrows.union_with(&other.borrows);
    }

    #[inline]
    fn erase(&mut self, id: u32) {
        self.vars.remove(id);
        self.borrows.remove(id);
    }
}

#[derive(Clone, Default)]
struct DerivedNode {
    present: bool,
    parents: SmallVec<[u32; 2]>,
    children: SmallVec<[u32; 4]>,
}

#[derive(Clone)]
struct RcVarInfo {
    is_possible_ref: bool,
    is_definite_ref: bool,
    persistent: bool,
    idx: u32,
    ctor_info: Option<Obj<LcnfCtorInfo>>,
}

#[inline]
fn impure_type_ref_flags<C: Core>(rt: &mut Rt<MetaHost<C>>, ty: Ref<'_, Expr>) -> R<(bool, bool)> {
    let ExprView::Const(c) = ty.view(rt)? else { return Ok((false, false)); };
    if c.us(rt)?.uncons().is_some() {
        return Ok((false, false));
    }
    Ok(match c.decl_name(rt)?.view() {
        NameView::Str(s) if matches!(s.pre().view(), NameView::Anonymous) => match s.str().bytes() {
            b"obj" => (true, true),
            b"tobj" => (true, false),
            _ => (false, false),
        },
        _ => (false, false),
    })
}

#[inline]
fn impure_type_is_possible_ref<C: Core>(rt: &mut Rt<MetaHost<C>>, ty: Ref<'_, Expr>) -> R<bool> {
    Ok(impure_type_ref_flags(rt, ty)?.0)
}

#[inline]
fn impure_let_value_is_persistent(v: Ref<'_, LcnfLetValue>) -> bool {
    matches!(v.view(), LcnfLetValueView::Fap(f) if f.args().len() == 0)
}

#[inline]
fn mk_array_borrowed_name(kind: u8) -> Obj<Name> {
    let arr = lean_rt::name::mk_str(Obj::<Name>::anonymous_impl(), "Array");
    match kind {
        1 => lean_rt::name::mk_str(arr, "getInternalBorrowed"),
        2 => lean_rt::name::mk_str(arr, "get!InternalBorrowed"),
        3 => lean_rt::name::mk_str(arr, "ugetBorrowed"),
        _ => unreachable!(),
    }
}

struct DerivedUndo {
    child: u32,
    prev: DerivedNode,
    pushed_parents: SmallVec<[u32; 2]>,
}

struct ExplicitRcCtx {
    env: Obj<Any>,
    lctx: Obj<LcnfLCtx>,
    fvar_to_id: HashTable<(u64, Obj<FVarId>, u32)>,
    id_to_fvar: Vec<Obj<FVarId>>,
    reset_targets: BitSet,
    unconditional_borrows: Vec<u32>,
    derived: Vec<DerivedNode>,
    var_map: Vec<Option<RcVarInfo>>,
    jp_live_map: FxHashMap<u32, RcLiveVars>,
    jp_params_map: FxHashMap<u32, Obj<Array<LcnfParam>>>,
    idx: u32,
    live_vars: RcLiveVars,
    upsert_lets: Vec<(usize, Obj<FVarId>, Obj<LcnfLetDecl>)>,
    upsert_funs: Vec<(usize, Obj<FVarId>, Obj<LcnfFunDecl>)>,
    sig_cache: HashTable<(u64, Obj<Name>, Option<SmallVec<[bool; 8]>>)>,
}

impl ExplicitRcCtx {
    fn intern(&mut self, fv: Ref<'_, FVarId>) -> u32 {
        let h = lean_rt::name::hash(fv);
        if let Some(&(_, _, id)) = self
            .fvar_to_id
            .find(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv)))
        {
            return id;
        }
        let id = self.id_to_fvar.len() as u32;
        let owned = fv.to_owned();
        self.fvar_to_id.insert_unique(h, (h, owned.clone(), id), |&(eh, _, _)| eh);
        self.id_to_fvar.push(owned);
        self.derived.push(DerivedNode::default());
        self.var_map.push(None);
        id
    }

    #[inline]
    fn get_id(&self, fv: Ref<'_, FVarId>) -> Option<u32> {
        let h = lean_rt::name::hash(fv);
        self.fvar_to_id
            .find(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv)))
            .map(|&(_, _, id)| id)
    }

    fn push_derived_value(&mut self, parents: &[u32], child: u32) -> DerivedUndo {
        let mut pushed_parents: SmallVec<[u32; 2]> = SmallVec::new();
        let prev = std::mem::replace(
            &mut self.derived[child as usize],
            DerivedNode {
                present: true,
                parents: SmallVec::from_slice(parents),
                children: SmallVec::new(),
            },
        );
        if !self.reset_targets.contains(child) {
            for &p in parents {
                let pnode = &mut self.derived[p as usize];
                if pnode.present {
                    pnode.children.push(child);
                    pushed_parents.push(p);
                }
            }
        }
        DerivedUndo { child, prev, pushed_parents }
    }

    fn pop_derived_value(&mut self, undo: DerivedUndo) {
        for p in undo.pushed_parents.into_iter().rev() {
            self.derived[p as usize].children.pop();
        }
        self.derived[undo.child as usize] = undo.prev;
    }

    fn push_derived_let_value(&mut self, raw_parents: &[u32], child: u32, is_possible_ref: bool) -> Option<DerivedUndo> {
        if !is_possible_ref {
            return None;
        }
        let mut filtered: SmallVec<[u32; 2]> = SmallVec::new();
        for &p in raw_parents {
            if self.var_map[p as usize].as_ref().is_some_and(|i| i.is_possible_ref) {
                filtered.push(p);
            }
        }
        Some(self.push_derived_value(&filtered, child))
    }

    fn push_derived_let_decl(
        &mut self,
        decl: Ref<'_, LcnfLetDecl>,
        child: u32,
        is_possible_ref: bool,
    ) -> Option<Option<DerivedUndo>> {
        match decl.value().view() {
            LcnfLetValueView::Oproj(p) => {
                let pid = self.intern(p.var());
                Some(self.push_derived_let_value(&[pid], child, is_possible_ref))
            }
            LcnfLetValueView::Fap(f) => {
                let args = f.args();
                match name_is_array_fn(f.fn_()) {
                    1 | 3 => {
                        let a1 = args.get(1)?;
                        if let LcnfArgView::Fvar(parent) = a1.view() {
                            let pid = self.intern(parent.fvar_id());
                            Some(self.push_derived_let_value(&[pid], child, is_possible_ref))
                        } else {
                            Some(None)
                        }
                    }
                    2 => {
                        let a1 = args.get(1)?;
                        let a2 = args.get(2)?;
                        let mut parents: SmallVec<[u32; 2]> = SmallVec::new();
                        if let LcnfArgView::Fvar(parent) = a1.view() {
                            parents.push(self.intern(parent.fvar_id()));
                        }
                        if let LcnfArgView::Fvar(parent) = a2.view() {
                            parents.push(self.intern(parent.fvar_id()));
                        }
                        Some(self.push_derived_let_value(&parents, child, is_possible_ref))
                    }
                    _ => {
                        let undo = self.push_derived_let_value(&[], child, is_possible_ref);
                        if args.len() == 0 {
                            self.unconditional_borrows.push(child);
                        }
                        Some(undo)
                    }
                }
            }
            LcnfLetValueView::Ctor(_) | LcnfLetValueView::Reuse(_) => {
                Some(self.push_derived_let_value(&[], child, is_possible_ref))
            }
            _ => Some(None),
        }
    }

    fn collect_reset_targets(&mut self, mut code: Ref<'_, LcnfCode>) -> bool {
        loop {
            match code.view() {
                LcnfCodeView::Let(c) => {
                    if let LcnfLetValueView::Reset(r) = c.decl().value().view() {
                        let tid = self.intern(r.var());
                        self.reset_targets.insert(tid);
                    }
                    code = c.k();
                }
                LcnfCodeView::Jp(c) => {
                    let decl = c.decl();
                    let jpid = self.intern(decl.fvar_id());
                    self.jp_params_map.insert(jpid, decl.params().to_owned());
                    if !self.collect_reset_targets(decl.value()) {
                        return false;
                    }
                    code = c.k();
                }
                LcnfCodeView::Cases(c) => {
                    let alts = c.cases().alts();
                    for i in 0..alts.len() {
                        let k = match alts.get(i).unwrap().view() {
                            LcnfAltView::Alt(a) => a.code(),
                            LcnfAltView::CtorAlt(a) => a.code(),
                            LcnfAltView::Default(a) => a.code(),
                        };
                        if !self.collect_reset_targets(k) {
                            return false;
                        }
                    }
                    return true;
                }
                LcnfCodeView::Sset(c) => { code = c.k(); }
                LcnfCodeView::Uset(c) => { code = c.k(); }
                LcnfCodeView::Return(_) | LcnfCodeView::Jmp(_) | LcnfCodeView::Unreach(_) => return true,
                _ => return false,
            }
        }
    }

    fn add_descendants_into(
        derived: &[DerivedNode],
        fvar_id: u32,
        live_vars: &mut RcLiveVars,
        should_add: &impl Fn(u32, &RcLiveVars) -> bool,
    ) {
        let node = &derived[fvar_id as usize];
        if !node.present || node.children.is_empty() {
            return;
        }
        let n_children = node.children.len();
        for ci in (0..n_children).rev() {
            let child = derived[fvar_id as usize].children[ci];
            let cinfo = &derived[child as usize];
            let parents_ok = cinfo
                .parents
                .iter()
                .all(|&p| live_vars.vars.contains(p) || live_vars.borrows.contains(p));
            if parents_ok && should_add(child, live_vars) {
                live_vars.borrows.insert(child);
            }
            Self::add_descendants_into(derived, child, live_vars, should_add);
        }
    }

    fn add_borrows(&self, mut lv: RcLiveVars) -> RcLiveVars {
        let derived = &self.derived;
        let orig_vars = lv.vars.clone();
        let should_add = |y: u32, _: &RcLiveVars| !orig_vars.contains(y);
        for &x in self.unconditional_borrows.iter().rev() {
            lv.borrows.insert(x);
            Self::add_descendants_into(derived, x, &mut lv, &should_add);
        }
        orig_vars.for_each_one(|x| {
            Self::add_descendants_into(derived, x, &mut lv, &should_add);
        });
        let borrows_snap = lv.borrows.clone();
        borrows_snap.for_each_one(|x| {
            Self::add_descendants_into(derived, x, &mut lv, &should_add);
        });
        lv
    }

    fn use_var(&mut self, id: u32) {
        if !self.live_vars.vars.contains(id) {
            self.live_vars.vars.insert(id);
            Self::add_descendants_into(&self.derived, id, &mut self.live_vars, &|y, lv| !lv.vars.contains(y));
        }
    }

    fn use_var_excluding(&mut self, id: u32, excluded: &[u32]) {
        if !self.live_vars.vars.contains(id) {
            self.live_vars.vars.insert(id);
            Self::add_descendants_into(&self.derived, id, &mut self.live_vars, &|y, lv| {
                !lv.vars.contains(y) && !excluded.contains(&y)
            });
        }
    }

    fn use_args(&mut self, args: Ref<'_, Array<LcnfArg>>) {
        let n = args.len();
        if n == 0 {
            return;
        }
        let mut arg_ids: SmallVec<[u32; 8]> = SmallVec::with_capacity(n);
        for i in 0..n {
            if let LcnfArgView::Fvar(f) = args.get(i).unwrap().view() {
                arg_ids.push(self.intern(f.fvar_id()));
            }
        }
        for &id in &arg_ids {
            self.use_var_excluding(id, &arg_ids);
        }
    }

    fn use_let_value(&mut self, v: Ref<'_, LcnfLetValue>) -> bool {
        match v.view() {
            LcnfLetValueView::Oproj(p) => { let id = self.intern(p.var()); self.use_var(id); true }
            LcnfLetValueView::Uproj(p) => { let id = self.intern(p.var()); self.use_var(id); true }
            LcnfLetValueView::Sproj(p) => { let id = self.intern(p.var()); self.use_var(id); true }
            LcnfLetValueView::Box(p) => { let id = self.intern(p.fvar_id()); self.use_var(id); true }
            LcnfLetValueView::Unbox(p) => { let id = self.intern(p.fvar_id()); self.use_var(id); true }
            LcnfLetValueView::Reset(p) => { let id = self.intern(p.var()); self.use_var(id); true }
            LcnfLetValueView::Ctor(c) => { self.use_args(c.args()); true }
            LcnfLetValueView::Fap(f) => { self.use_args(f.args()); true }
            LcnfLetValueView::Pap(p) => { self.use_args(p.args()); true }
            LcnfLetValueView::Fvar(f) => {
                let id = self.intern(f.fvar_id());
                self.use_var(id);
                self.use_args(f.args());
                true
            }
            LcnfLetValueView::Reuse(r) => {
                let id = self.intern(r.var());
                self.use_var(id);
                self.use_args(r.args());
                true
            }
            LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => true,
            _ => false,
        }
    }

    fn lookup_sig<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        fn_name: Ref<'_, Name>,
    ) -> R<Option<Option<SmallVec<[bool; 8]>>>> {
        let h = lean_rt::name::hash(fn_name);
        if let Some((_, _, cached)) = self
            .sig_cache
            .find(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fn_name) || lean_rt::name::eq(k.borrow(), fn_name)))
        {
            return Ok(Some(cached.clone()));
        }
        let Some(res) = super::env::compiler::lookup_impure_sig_borrows_in_env(rt, self.env.borrow(), fn_name)? else {
            return Ok(None);
        };
        self.sig_cache.insert_unique(h, (h, fn_name.to_owned(), res.clone()), |&(eh, _, _)| eh);
        Ok(Some(res))
    }

    #[inline]
    fn add_inc(&self, id: u32, k: Obj<LcnfCode>, n: u64) -> Option<Obj<LcnfCode>> {
        if n == 0 {
            return Some(k);
        }
        let info = self.var_map[id as usize].as_ref()?;
        let fv = self.id_to_fvar[id as usize].clone();
        Some((Obj::<LcnfCode>::inc)(fv, Obj::of_u64(n), !info.is_definite_ref, info.persistent, k))
    }

    #[inline]
    fn add_dec(&self, id: u32, k: Obj<LcnfCode>) -> Option<Obj<LcnfCode>> {
        let info = self.var_map[id as usize].as_ref()?;
        let fv = self.id_to_fvar[id as usize].clone();
        match &info.ctor_info {
            Some(ci) => {
                if !ctor_info_is_scalar(ci.borrow()) {
                    Some((Obj::<LcnfCode>::dec)(
                        fv,
                        Obj::of_u64(1),
                        false,
                        info.persistent,
                        Obj::<Opt<Nat>>::some(ci.borrow().size().to_owned()),
                        k,
                    ))
                } else {
                    Some(k)
                }
            }
            None => Some((Obj::<LcnfCode>::dec)(
                fv,
                Obj::of_u64(1),
                !info.is_definite_ref,
                info.persistent,
                Obj::<Opt<Nat>>::none(),
                k,
            )),
        }
    }

    #[inline]
    fn add_dec_if_needed(&self, id: u32, k: Obj<LcnfCode>) -> Option<Obj<LcnfCode>> {
        let info = self.var_map[id as usize].as_ref()?;
        if info.is_possible_ref && !self.live_vars.borrows.contains(id) && !self.live_vars.vars.contains(id) {
            self.add_dec(id, k)
        } else {
            Some(k)
        }
    }

    fn add_dec_for_dead_params(&mut self, ps: Ref<'_, Array<LcnfParam>>, mut k: Obj<LcnfCode>) -> Option<Obj<LcnfCode>> {
        for i in 0..ps.len() {
            let id = self.get_id(ps.get(i).unwrap().fvar_id())?;
            k = self.add_dec_if_needed(id, k)?;
            self.live_vars.erase(id);
        }
        Some(k)
    }

    fn add_prolog_for_alt(&self, alt_live: &RcLiveVars, mut k: Obj<LcnfCode>) -> Option<Obj<LcnfCode>> {
        let mut decs: SmallVec<[(u32, u32); 8]> = SmallVec::new();
        let mut incs: SmallVec<[(u32, u32); 8]> = SmallVec::new();
        let mut ok = true;
        self.live_vars.vars.for_each_one(|id| {
            let Some(info) = self.var_map[id as usize].as_ref() else {
                ok = false;
                return;
            };
            if !alt_live.vars.contains(id) {
                if info.is_possible_ref && !self.live_vars.borrows.contains(id) {
                    decs.push((id, info.idx));
                }
            } else if self.live_vars.borrows.contains(id) && !alt_live.borrows.contains(id) {
                incs.push((id, info.idx));
            }
        });
        if !ok {
            return None;
        }
        decs.sort_unstable_by_key(|&(_, idx)| idx);
        for (v, _) in decs {
            k = self.add_dec(v, k)?;
        }
        incs.sort_unstable_by_key(|&(_, idx)| idx);
        for (v, _) in incs {
            k = self.add_inc(v, k, 1)?;
        }
        Some(k)
    }

    fn add_inc_before_ids(
        &self,
        arg_ids: &[Option<u32>],
        consume: impl Fn(usize) -> bool,
        mut k: Obj<LcnfCode>,
    ) -> Option<Obj<LcnfCode>> {
        let n = arg_ids.len();
        for i in 0..n {
            let Some(id) = arg_ids[i] else { continue; };
            let info = self.var_map[id as usize].as_ref()?;
            if !info.is_possible_ref {
                continue;
            }
            if arg_ids[..i].iter().any(|&prev| prev == Some(id)) {
                continue;
            }
            let mut num_consumptions: u64 = 0;
            let mut has_borrow_pos = false;
            for j in 0..n {
                if arg_ids[j] == Some(id) {
                    if consume(j) {
                        num_consumptions += 1;
                    } else {
                        has_borrow_pos = true;
                    }
                }
            }
            let num_incs = if self.live_vars.vars.contains(id) || self.live_vars.borrows.contains(id) || has_borrow_pos {
                num_consumptions
            } else {
                num_consumptions.saturating_sub(1)
            };
            k = self.add_inc(id, k, num_incs)?;
        }
        Some(k)
    }

    fn add_dec_after_full_app(
        &self,
        arg_ids: &[Option<u32>],
        ps: &[bool],
        mut k: Obj<LcnfCode>,
    ) -> Option<Obj<LcnfCode>> {
        let n = arg_ids.len();
        for i in 0..n {
            let Some(id) = arg_ids[i] else { continue; };
            let info = self.var_map[id as usize].as_ref()?;
            if !info.is_possible_ref {
                continue;
            }
            if arg_ids[..i].iter().any(|&prev| prev == Some(id)) {
                continue;
            }
            let mut is_borrow = false;
            for j in 0..n {
                if arg_ids[j] == Some(id) && j < ps.len() && ps[j] {
                    is_borrow = true;
                    break;
                }
            }
            if is_borrow && !self.live_vars.vars.contains(id) && !self.live_vars.borrows.contains(id) {
                k = self.add_dec(id, k)?;
            }
        }
        Some(k)
    }

    fn collect_arg_ids(&mut self, args: Ref<'_, Array<LcnfArg>>) -> SmallVec<[Option<u32>; 8]> {
        let n = args.len();
        let mut out = SmallVec::with_capacity(n);
        for i in 0..n {
            match args.get(i).unwrap().view() {
                LcnfArgView::Fvar(f) => out.push(Some(self.intern(f.fvar_id()))),
                _ => out.push(None),
            }
        }
        out
    }

    fn let_decl_explicit_rc<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Obj<LcnfCode>,
        decl: Ref<'_, LcnfLetDecl>,
        old_k: Ref<'_, LcnfCode>,
        mut k: Obj<LcnfCode>,
    ) -> R<Option<Obj<LcnfCode>>> {
        let Some(decl_id) = self.get_id(decl.fvar_id()) else { return Ok(None); };
        let Some(k0) = self.add_dec_if_needed(decl_id, k) else { return Ok(None); };
        k = k0;
        let rebuild_let = |decl_obj: Option<Obj<LcnfLetDecl>>, k_new: Obj<LcnfCode>| -> Obj<LcnfCode> {
            match decl_obj {
                Some(d) => Obj::<LcnfCode>::let_(d, k_new),
                None if k_new.borrow().same(old_k) => code.clone(),
                None => Obj::<LcnfCode>::let_(decl.to_owned(), k_new),
            }
        };
        let k_after = match decl.value().view() {
            LcnfLetValueView::Ctor(c) => {
                let ids = self.collect_arg_ids(c.args());
                let Some(res) = self.add_inc_before_ids(&ids, |_| true, rebuild_let(None, k)) else { return Ok(None); };
                res
            }
            LcnfLetValueView::Reuse(r) => {
                let ids = self.collect_arg_ids(r.args());
                let Some(res) = self.add_inc_before_ids(&ids, |_| true, rebuild_let(None, k)) else { return Ok(None); };
                res
            }
            LcnfLetValueView::Pap(p) => {
                let ids = self.collect_arg_ids(p.args());
                let Some(res) = self.add_inc_before_ids(&ids, |_| true, rebuild_let(None, k)) else { return Ok(None); };
                res
            }
            LcnfLetValueView::Oproj(p) => {
                let pid = self.intern(p.var());
                let Some(k1) = self.add_dec_if_needed(pid, k) else { return Ok(None); };
                let k2 = if self.live_vars.borrows.contains(decl_id) {
                    k1
                } else {
                    let Some(k2) = self.add_inc(decl_id, k1, 1) else { return Ok(None); };
                    k2
                };
                rebuild_let(None, k2)
            }
            LcnfLetValueView::Uproj(p) => {
                let pid = self.intern(p.var());
                let Some(k1) = self.add_dec_if_needed(pid, k) else { return Ok(None); };
                rebuild_let(None, k1)
            }
            LcnfLetValueView::Sproj(p) => {
                let pid = self.intern(p.var());
                let Some(k1) = self.add_dec_if_needed(pid, k) else { return Ok(None); };
                rebuild_let(None, k1)
            }
            LcnfLetValueView::Unbox(p) => {
                let pid = self.intern(p.fvar_id());
                let Some(k1) = self.add_dec_if_needed(pid, k) else { return Ok(None); };
                rebuild_let(None, k1)
            }
            LcnfLetValueView::Fap(f) => {
                let Some(Some(ps)) = self.lookup_sig(rt, f.fn_())? else { return Ok(None); };
                let args = f.args();
                let ids = self.collect_arg_ids(args);
                if ids.len() > ps.len() {
                    return Ok(None);
                }
                let Some(k1) = self.add_dec_after_full_app(&ids, &ps, k) else { return Ok(None); };
                let arr_kind = name_is_array_fn(f.fn_());
                let updated_decl = if arr_kind != 0 && self.live_vars.borrows.contains(decl_id) {
                    let new_val = Obj::<LcnfLetValue>::fap(mk_array_borrowed_name(arr_kind), args.to_owned());
                    let mut dm = decl.to_owned().into_mut();
                    dm.set_value(new_val);
                    let d = dm.into_obj();
                    let fv = d.borrow().fvar_id().to_owned();
                    let h = fvar_hash_index(fv.borrow());
                    self.upsert_lets.push((h, fv, d.clone()));
                    Some(d)
                } else {
                    None
                };
                let let_code = rebuild_let(updated_decl, k1);
                let Some(res) = self.add_inc_before_ids(&ids, |i| !ps[i], let_code) else {
                    return Ok(None);
                };
                res
            }
            LcnfLetValueView::Fvar(f) => {
                let mut ids = self.collect_arg_ids(f.args());
                ids.push(Some(self.intern(f.fvar_id())));
                let Some(res) = self.add_inc_before_ids(&ids, |_| true, rebuild_let(None, k)) else { return Ok(None); };
                res
            }
            LcnfLetValueView::Lit(_) | LcnfLetValueView::Box(_) | LcnfLetValueView::Reset(_) | LcnfLetValueView::Erased => {
                rebuild_let(None, k)
            }
            _ => return Ok(None),
        };
        if !self.use_let_value(decl.value()) {
            return Ok(None);
        }
        self.live_vars.erase(decl_id);
        Ok(Some(k_after))
    }

    fn code_explicit_rc<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Obj<LcnfCode>,
    ) -> R<Option<Obj<LcnfCode>>> {
        match code.borrow().view() {
            LcnfCodeView::Let(lc) => {
                let decl = lc.decl().to_owned();
                let k = lc.k().to_owned();
                let decl_id = self.intern(decl.borrow().fvar_id());
                let ctor_info = match decl.borrow().value().view() {
                    LcnfLetValueView::Ctor(c) => Some(c.i().to_owned()),
                    _ => None,
                };
                let saved_idx = self.idx;
                let (is_possible_ref, is_definite_ref) = impure_type_ref_flags(rt, decl.borrow().type_())?;
                let saved_info = self.var_map[decl_id as usize].replace(RcVarInfo {
                    is_possible_ref,
                    is_definite_ref,
                    persistent: impure_let_value_is_persistent(decl.borrow().value()),
                    idx: saved_idx,
                    ctor_info,
                });
                self.idx = saved_idx + 1;
                let saved_ub_len = self.unconditional_borrows.len();
                let Some(derived_undo) = self.push_derived_let_decl(decl.borrow(), decl_id, is_possible_ref) else {
                    self.unconditional_borrows.truncate(saved_ub_len);
                    self.var_map[decl_id as usize] = saved_info;
                    self.idx = saved_idx;
                    return Ok(None);
                };
                let res = match self.code_explicit_rc(rt, k.clone())? {
                    Some(k1) => self.let_decl_explicit_rc(rt, code.clone(), decl.borrow(), k.borrow(), k1)?,
                    None => None,
                };
                if let Some(undo) = derived_undo {
                    self.pop_derived_value(undo);
                }
                self.unconditional_borrows.truncate(saved_ub_len);
                self.var_map[decl_id as usize] = saved_info;
                self.idx = saved_idx;
                Ok(res)
            }
            LcnfCodeView::Jp(jx) => {
                let decl = jx.decl().to_owned();
                let k = jx.k().to_owned();
                let ps = decl.borrow().params().to_owned();
                let saved_idx = self.idx;
                let saved_ub_len = self.unconditional_borrows.len();
                let mut saved_params: SmallVec<[(u32, Option<RcVarInfo>, DerivedUndo); 8]> = SmallVec::with_capacity(ps.borrow().len());
                for i in 0..ps.borrow().len() {
                    let p = ps.borrow().get(i).unwrap();
                    let pid = self.intern(p.fvar_id());
                    let (is_possible_ref, is_definite_ref) = impure_type_ref_flags(rt, p.type_())?;
                    let old = self.var_map[pid as usize].replace(RcVarInfo {
                        is_possible_ref,
                        is_definite_ref,
                        persistent: false,
                        idx: self.idx,
                        ctor_info: None,
                    });
                    let undo = self.push_derived_value(&[], pid);
                    if p.borrow() && is_possible_ref {
                        self.unconditional_borrows.push(pid);
                    }
                    saved_params.push((pid, old, undo));
                    self.idx += 1;
                }
                let saved_live = std::mem::take(&mut self.live_vars);
                let old_val = decl.borrow().value().to_owned();
                let val_res = self.code_explicit_rc(rt, old_val.clone())?;
                let val_res2 = match val_res {
                    Some(v) => self.add_dec_for_dead_params(ps.borrow(), v),
                    None => None,
                };
                let jp_live = std::mem::replace(&mut self.live_vars, saved_live);
                for (pid, old, undo) in saved_params.into_iter().rev() {
                    self.pop_derived_value(undo);
                    self.var_map[pid as usize] = old;
                }
                self.unconditional_borrows.truncate(saved_ub_len);
                self.idx = saved_idx;
                let Some(new_val) = val_res2 else { return Ok(None); };
                let new_decl = if new_val.borrow().same(old_val.borrow()) {
                    decl
                } else {
                    let mut dm = decl.into_mut();
                    dm.set_value(new_val);
                    let updated = dm.into_obj();
                    let fv = updated.borrow().fvar_id().to_owned();
                    let h = fvar_hash_index(fv.borrow());
                    self.upsert_funs.push((h, fv, updated.clone()));
                    updated
                };
                let jp_id = self.intern(new_decl.borrow().fvar_id());
                let prev_jp_live = self.jp_live_map.insert(jp_id, jp_live);
                let new_k_res = self.code_explicit_rc(rt, k.clone())?;
                if let Some(prev) = prev_jp_live {
                    self.jp_live_map.insert(jp_id, prev);
                } else {
                    self.jp_live_map.remove(&jp_id);
                }
                let Some(new_k) = new_k_res else { return Ok(None); };
                if new_decl.borrow().same(jx.decl()) && new_k.borrow().same(k.borrow()) {
                    Ok(Some(code))
                } else {
                    Ok(Some(Obj::<LcnfCode>::jp(new_decl, new_k)))
                }
            }
            LcnfCodeView::Cases(cx) => {
                let cs = cx.cases();
                let discr_id = self.intern(cs.discr());
                let alts = cs.alts();
                let n = alts.len();
                let mut processed: SmallVec<[(Obj<LcnfCode>, RcLiveVars); 8]> = SmallVec::with_capacity(n);
                let saved_live = std::mem::take(&mut self.live_vars);
                for i in 0..n {
                    let alt = alts.get(i).unwrap();
                    self.live_vars.vars.clear();
                    self.live_vars.borrows.clear();
                    let (old_k, ctor_info_opt) = match alt.view() {
                        LcnfAltView::CtorAlt(a) => (a.code().to_owned(), Some(a.info().to_owned())),
                        LcnfAltView::Default(a) => (a.code().to_owned(), None),
                        LcnfAltView::Alt(a) => (a.code().to_owned(), None),
                    };
                    let saved_idx = self.idx;
                    let saved_discr_info = if let Some(ci) = ctor_info_opt {
                        let is_ref = !ctor_info_is_scalar(ci.borrow());
                        let next_idx = saved_idx + 1;
                        self.idx = next_idx;
                        let prev = self.var_map[discr_id as usize].clone();
                        if let Some(ref mut info) = self.var_map[discr_id as usize] {
                            info.is_possible_ref = is_ref;
                            info.is_definite_ref = is_ref;
                            info.idx = next_idx;
                            info.ctor_info = Some(ci);
                        }
                        Some(prev)
                    } else {
                        None
                    };
                    let k_res = self.code_explicit_rc(rt, old_k)?;
                    if let Some(prev) = saved_discr_info {
                        self.var_map[discr_id as usize] = prev;
                        self.idx = saved_idx;
                    }
                    let Some(k_new) = k_res else {
                        self.live_vars = saved_live;
                        return Ok(None);
                    };
                    let alt_live = std::mem::take(&mut self.live_vars);
                    processed.push((k_new, alt_live));
                }
                let mut case_live = RcLiveVars::default();
                for (_, alt_live) in &processed {
                    case_live.union_with(alt_live);
                }
                self.live_vars = case_live;
                self.use_var(discr_id);
                let mut any_changed = false;
                let mut final_alts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(n);
                for (i, (k1, alt_live)) in processed.into_iter().enumerate() {
                    let alt = alts.get(i).unwrap();
                    let (old_k, ctor_info_opt) = match alt.view() {
                        LcnfAltView::CtorAlt(a) => (a.code(), Some(a.info().to_owned())),
                        LcnfAltView::Default(a) => (a.code(), None),
                        LcnfAltView::Alt(a) => (a.code(), None),
                    };
                    let saved_idx = self.idx;
                    let saved_discr_info = if let Some(ci) = ctor_info_opt {
                        let is_ref = !ctor_info_is_scalar(ci.borrow());
                        let next_idx = saved_idx + 1;
                        self.idx = next_idx;
                        let prev = self.var_map[discr_id as usize].clone();
                        if let Some(ref mut info) = self.var_map[discr_id as usize] {
                            info.is_possible_ref = is_ref;
                            info.is_definite_ref = is_ref;
                            info.idx = next_idx;
                            info.ctor_info = Some(ci);
                        }
                        Some(prev)
                    } else {
                        None
                    };
                    let k2_opt = self.add_prolog_for_alt(&alt_live, k1);
                    if let Some(prev) = saved_discr_info {
                        self.var_map[discr_id as usize] = prev;
                        self.idx = saved_idx;
                    }
                    let Some(k2) = k2_opt else { return Ok(None); };
                    if k2.borrow().same(old_k) {
                        final_alts.push(alt.to_owned());
                    } else {
                        any_changed = true;
                        let updated = match alt.view() {
                            LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), k2),
                            LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(k2),
                            LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), a.params().to_owned(), k2),
                        };
                        final_alts.push(updated);
                    }
                }
                if !any_changed {
                    Ok(Some(code))
                } else {
                    let new_cs = Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        cs.result_type().to_owned(),
                        cs.discr().to_owned(),
                        Obj::array_of(final_alts.into_iter()),
                    );
                    Ok(Some(Obj::<LcnfCode>::cases(new_cs)))
                }
            }
            LcnfCodeView::Jmp(jx) => {
                let Some(jp_id) = self.get_id(jx.fvar_id()) else { return Ok(None); };
                let Some(jp_live) = self.jp_live_map.get(&jp_id).cloned() else { return Ok(None); };
                self.live_vars = self.add_borrows(jp_live);
                let ps_obj = match self.jp_params_map.get(&jp_id) {
                    Some(ps) => ps.clone(),
                    None => match fvar_hashmap_find(self.lctx.borrow().fun_decls_impure(), jx.fvar_id()) {
                        Some(d) => d.params().to_owned(),
                        None => return Ok(None),
                    },
                };
                let ps = ps_obj.borrow();
                let args = jx.args().to_owned();
                let ids = self.collect_arg_ids(args.borrow());
                if ids.len() > ps.len() {
                    return Ok(None);
                }
                let Some(new_code) = self.add_inc_before_ids(&ids, |i| !ps.get(i).unwrap().borrow(), code) else {
                    return Ok(None);
                };
                self.use_args(args.borrow());
                Ok(Some(new_code))
            }
            LcnfCodeView::Return(rx) => {
                self.live_vars = self.add_borrows(RcLiveVars::default());
                let id = self.intern(rx.fvar_id());
                let Some(is_possible_ref) = self.var_map[id as usize].as_ref().map(|i| i.is_possible_ref) else {
                    return Ok(None);
                };
                self.use_var(id);
                if is_possible_ref && self.live_vars.borrows.contains(id) {
                    Ok(self.add_inc(id, code, 1))
                } else {
                    Ok(Some(code))
                }
            }
            LcnfCodeView::Uset(uc) => {
                let k = uc.k().to_owned();
                let Some(new_k) = self.code_explicit_rc(rt, k.clone())? else { return Ok(None); };
                let id = self.intern(uc.fvar_id());
                self.use_var(id);
                if new_k.borrow().same(k.borrow()) {
                    Ok(Some(code))
                } else {
                    Ok(Some(Obj::<LcnfCode>::uset(uc.fvar_id().to_owned(), uc.i().to_owned(), uc.y().to_owned(), new_k)))
                }
            }
            LcnfCodeView::Sset(sc) => {
                let k = sc.k().to_owned();
                let Some(new_k) = self.code_explicit_rc(rt, k.clone())? else { return Ok(None); };
                let id = self.intern(sc.fvar_id());
                self.use_var(id);
                if new_k.borrow().same(k.borrow()) {
                    Ok(Some(code))
                } else {
                    Ok(Some(Obj::<LcnfCode>::sset(
                        sc.fvar_id().to_owned(),
                        sc.i().to_owned(),
                        sc.offset().to_owned(),
                        sc.y().to_owned(),
                        sc.ty().to_owned(),
                        new_k,
                    )))
                }
            }
            LcnfCodeView::Unreach(_) => {
                self.live_vars = self.add_borrows(RcLiveVars::default());
                Ok(Some(code))
            }
            _ => Ok(None),
        }
    }
}

lean_rt::prim! {
    fn lcnf_decl_explicit_rc[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfDeclExplicitRc => (decl, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        let code = match decl.borrow().value().view() {
            LcnfDeclValueView::Extern(_) => return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl)),
            LcnfDeclValueView::Code(c) => c.code().to_owned(),
        };
        let lctx = c_st.with_value(rt, |st| st.lctx().to_owned());
        let env = core_st.with_value(rt, |st| st.env().to_owned());
        let mut ctx = ExplicitRcCtx {
            env,
            lctx,
            fvar_to_id: HashTable::new(),
            id_to_fvar: Vec::new(),
            reset_targets: BitSet::default(),
            unconditional_borrows: Vec::new(),
            derived: Vec::new(),
            var_map: Vec::new(),
            jp_live_map: FxHashMap::default(),
            jp_params_map: FxHashMap::default(),
            idx: 0,
            live_vars: RcLiveVars::default(),
            upsert_lets: Vec::new(),
            upsert_funs: Vec::new(),
            sig_cache: HashTable::new(),
        };
        let params = decl.borrow().to_signature().params().to_owned();
        // 1. collectResetTargets
        if !ctx.collect_reset_targets(code.borrow()) {
            drop(ctx);
            return rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w));
        }
        // 2. withParams decl.params { code.explicitRc >>= addDecForDeadParams decl.params }
        for i in 0..params.borrow().len() {
            let p = params.borrow().get(i).unwrap();
            let pid = ctx.intern(p.fvar_id());
            let (is_possible_ref, is_definite_ref) = impure_type_ref_flags(rt, p.type_())?;
            ctx.var_map[pid as usize] = Some(RcVarInfo {
                is_possible_ref,
                is_definite_ref,
                persistent: false,
                idx: ctx.idx,
                ctor_info: None,
            });
            let _ = ctx.push_derived_value(&[], pid);
            if p.borrow() && is_possible_ref {
                ctx.unconditional_borrows.push(pid);
            }
            ctx.idx += 1;
        }
        let Some(code1) = ctx.code_explicit_rc(rt, code.clone())? else {
            drop(ctx);
            return rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w));
        };
        let Some(code2) = ctx.add_dec_for_dead_params(params.borrow(), code1) else {
            drop(ctx);
            return rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w));
        };
        // 3. Batch commit lctx updates (drop ctx.lctx first so c_st.lctx is unshared).
        let ExplicitRcCtx {
            upsert_lets: up_l,
            upsert_funs: up_f,
            ..
        } = ctx;
        if !up_l.is_empty() || !up_f.is_empty() {
            c_st.modify(rt, |st| {
                let mut stm = st.into_mut();
                stm.update_lctx(|lctx| {
                    let mut lm = lctx.into_mut();
                    if !up_l.is_empty() {
                        lm.update_let_decls_impure(|m| bulk_upsert_fvar_map(m, up_l));
                    }
                    if !up_f.is_empty() {
                        lm.update_fun_decls_impure(|m| bulk_upsert_fvar_map(m, up_f));
                    }
                    lm.into_obj()
                });
                (stm.into_obj(), ())
            })?;
        }
        if code2.borrow().same(code.borrow()) {
            return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl));
        }
        let mut dm = decl.into_mut();
        dm.set_value(Obj::<LcnfDeclValue>::code(code2));
        Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(dm.into_obj()))
    }
}


// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.PushProj (Code.pushProj)
// ---------------------------------------------------------------------------

#[derive(Clone)]
enum PushItem {
    Let(Obj<LcnfLetDecl>),
    Jp(Obj<LcnfFunDecl>),
    Oset(Obj<FVarId>, Obj<Nat>, Obj<LcnfArg>),
    Uset(Obj<FVarId>, Obj<Nat>, Obj<FVarId>),
    Sset(Obj<FVarId>, Obj<Nat>, Obj<Nat>, Obj<FVarId>, Obj<Expr>),
    Inc(Obj<FVarId>, Obj<Nat>, bool, bool),
    Dec(Obj<FVarId>, Obj<Nat>, bool, bool, Obj<Opt<Nat>>),
    Del(Obj<FVarId>),
    SetTag(Obj<FVarId>, Obj<Nat>),
}

impl PushItem {
    #[inline]
    fn attach(self, k: Obj<LcnfCode>) -> Obj<LcnfCode> {
        match self {
            PushItem::Let(d) => Obj::<LcnfCode>::let_(d, k),
            PushItem::Jp(d) => Obj::<LcnfCode>::jp(d, k),
            PushItem::Oset(fv, i, y) => Obj::<LcnfCode>::oset(fv, i, y, k),
            PushItem::Uset(fv, i, y) => Obj::<LcnfCode>::uset(fv, i, y, k),
            PushItem::Sset(fv, i, off, y, ty) => Obj::<LcnfCode>::sset(fv, i, off, y, ty, k),
            PushItem::Inc(fv, n, chk, pers) => (Obj::<LcnfCode>::inc)(fv, n, chk, pers, k),
            PushItem::Dec(fv, n, chk, pers, objs) => (Obj::<LcnfCode>::dec)(fv, n, chk, pers, objs, k),
            PushItem::Del(fv) => Obj::<LcnfCode>::del(fv, k),
            PushItem::SetTag(fv, cidx) => Obj::<LcnfCode>::set_tag(fv, cidx, k),
        }
    }

    #[inline]
    fn proj_fvar(&self) -> Option<Ref<'_, FVarId>> {
        let PushItem::Let(d) = self else { return None; };
        match d.borrow().value().view() {
            LcnfLetValueView::Uproj(_) | LcnfLetValueView::Oproj(_) | LcnfLetValueView::Sproj(_) => {
                Some(d.borrow().fvar_id())
            }
            _ => None,
        }
    }

    fn collect_used<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, set: &mut LocalFVarSet) -> R<bool> {
        match self {
            PushItem::Let(d) => {
                let dr = d.borrow();
                if !for_fvar_expr(rt, dr.type_(), &mut |fv| { set.insert(fv); })? {
                    return Ok(false);
                }
                for_fvar_let_value(rt, dr.value(), &mut |fv| { set.insert(fv); })
            }
            PushItem::Jp(d) => {
                let dr = d.borrow();
                if !for_fvar_expr(rt, dr.type_(), &mut |fv| { set.insert(fv); })? {
                    return Ok(false);
                }
                if !for_fvar_params(rt, dr.params(), &mut |fv| { set.insert(fv); })? {
                    return Ok(false);
                }
                for_fvar_code(rt, dr.value(), &mut |fv| { set.insert(fv); })
            }
            PushItem::Oset(fv, _, y) => {
                set.insert(fv.borrow());
                for_fvar_arg(rt, y.borrow(), &mut |f| { set.insert(f); })
            }
            PushItem::Uset(fv, _, y) => {
                set.insert(fv.borrow());
                set.insert(y.borrow());
                Ok(true)
            }
            PushItem::Sset(fv, _, _, y, _) => {
                set.insert(fv.borrow());
                set.insert(y.borrow());
                Ok(true)
            }
            PushItem::Inc(fv, _, _, _)
            | PushItem::Dec(fv, _, _, _, _)
            | PushItem::Del(fv)
            | PushItem::SetTag(fv, _) => {
                set.insert(fv.borrow());
                Ok(true)
            }
        }
    }
}

fn attach_push_items(items: Vec<PushItem>, mut k: Obj<LcnfCode>) -> Obj<LcnfCode> {
    for item in items.into_iter().rev() {
        k = item.attach(k);
    }
    k
}

struct PushProjCtx {
    upsert_funs: Vec<(usize, Obj<FVarId>, Obj<LcnfFunDecl>)>,
}

impl PushProjCtx {
    fn code_push_proj<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        root: Obj<LcnfCode>,
    ) -> R<Option<Obj<LcnfCode>>> {
        let mut decls: Vec<PushItem> = Vec::new();
        let mut cur = root.clone();
        let mut any_jp_changed = false;
        loop {
            match cur.borrow().view() {
                LcnfCodeView::Let(c) => {
                    decls.push(PushItem::Let(c.decl().to_owned()));
                    cur = c.k().to_owned();
                }
                LcnfCodeView::Jp(c) => {
                    let decl = c.decl().to_owned();
                    let old_val = decl.borrow().value().to_owned();
                    let Some(new_val) = self.code_push_proj(rt, old_val.clone())? else {
                        return Ok(None);
                    };
                    let new_decl = if new_val.borrow().same(old_val.borrow()) {
                        decl
                    } else {
                        any_jp_changed = true;
                        let mut dm = decl.into_mut();
                        dm.set_value(new_val);
                        let updated = dm.into_obj();
                        let fv = updated.borrow().fvar_id().to_owned();
                        let h = fvar_hash_index(fv.borrow());
                        self.upsert_funs.push((h, fv, updated.clone()));
                        updated
                    };
                    decls.push(PushItem::Jp(new_decl));
                    cur = c.k().to_owned();
                }
                LcnfCodeView::Oset(c) => {
                    decls.push(PushItem::Oset(c.fvar_id().to_owned(), c.i().to_owned(), c.y().to_owned()));
                    cur = c.k().to_owned();
                }
                LcnfCodeView::Uset(c) => {
                    decls.push(PushItem::Uset(c.fvar_id().to_owned(), c.i().to_owned(), c.y().to_owned()));
                    cur = c.k().to_owned();
                }
                LcnfCodeView::Sset(c) => {
                    decls.push(PushItem::Sset(
                        c.fvar_id().to_owned(),
                        c.i().to_owned(),
                        c.offset().to_owned(),
                        c.y().to_owned(),
                        c.ty().to_owned(),
                    ));
                    cur = c.k().to_owned();
                }
                LcnfCodeView::Inc(c) => {
                    decls.push(PushItem::Inc(c.fvar_id().to_owned(), c.n().to_owned(), c.check(), c.persistent()));
                    cur = c.k().to_owned();
                }
                LcnfCodeView::Dec(c) => {
                    decls.push(PushItem::Dec(
                        c.fvar_id().to_owned(),
                        c.n().to_owned(),
                        c.check(),
                        c.persistent(),
                        c.objs().to_owned(),
                    ));
                    cur = c.k().to_owned();
                }
                LcnfCodeView::Del(c) => {
                    decls.push(PushItem::Del(c.fvar_id().to_owned()));
                    cur = c.k().to_owned();
                }
                LcnfCodeView::SetTag(c) => {
                    decls.push(PushItem::SetTag(c.fvar_id().to_owned(), c.cidx().to_owned()));
                    cur = c.k().to_owned();
                }
                LcnfCodeView::Cases(cx) => {
                    let cs = cx.cases();
                    let alts = cs.alts();
                    let n_alts = alts.len();
                    // Fast path: if `decls` does not end with a projection (`.uproj`/`.oproj`/`.sproj`),
                    // `Cases.pushProjs.go` immediately hits `done ()` without using `altsUsed` at all!
                    let can_push_any = decls.last().and_then(|d| d.proj_fvar()).is_some();
                    if !can_push_any {
                        let mut any_alt_changed = false;
                        let mut new_alts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(n_alts);
                        for i in 0..n_alts {
                            let alt = alts.get(i).unwrap();
                            let old_k = match alt.view() {
                                LcnfAltView::CtorAlt(a) => a.code().to_owned(),
                                LcnfAltView::Default(a) => a.code().to_owned(),
                                LcnfAltView::Alt(a) => a.code().to_owned(),
                            };
                            let Some(new_k) = self.code_push_proj(rt, old_k.clone())? else {
                                return Ok(None);
                            };
                            if new_k.borrow().same(old_k.borrow()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                any_alt_changed = true;
                                let updated = match alt.view() {
                                    LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), new_k),
                                    LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(new_k),
                                    LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), a.params().to_owned(), new_k),
                                };
                                new_alts.push(updated);
                            }
                        }
                        if !any_jp_changed && !any_alt_changed {
                            return Ok(Some(root));
                        }
                        let new_cases = if !any_alt_changed {
                            cur
                        } else {
                            let new_cs = Obj::<LcnfCases>::new(
                                cs.type_name().to_owned(),
                                cs.result_type().to_owned(),
                                cs.discr().to_owned(),
                                Obj::array_of(new_alts.into_iter()),
                            );
                            Obj::<LcnfCode>::cases(new_cs)
                        };
                        return Ok(Some(attach_push_items(decls, new_cases)));
                    }

                    // Slow path: at least one projection can be pushed into arms.
                    let mut alts_used: SmallVec<[LocalFVarSet; 8]> = SmallVec::with_capacity(n_alts);
                    let mut alt_codes: SmallVec<[Obj<LcnfCode>; 8]> = SmallVec::with_capacity(n_alts);
                    for i in 0..n_alts {
                        let alt = alts.get(i).unwrap();
                        let k = match alt.view() {
                            LcnfAltView::CtorAlt(a) => a.code(),
                            LcnfAltView::Default(a) => a.code(),
                            LcnfAltView::Alt(a) => a.code(),
                        };
                        let mut used = LocalFVarSet::new();
                        if !for_fvar_code(rt, k, &mut |fv| { used.insert(fv); })? {
                            return Ok(None);
                        }
                        alts_used.push(used);
                        alt_codes.push(k.to_owned());
                    }
                    let mut ctx_used = LocalFVarSet::new();
                    ctx_used.insert(cs.discr());
                    let mut ctx: Vec<PushItem> = Vec::new();
                    while let Some(b) = decls.pop() {
                        if let Some(fvar) = b.proj_fvar() {
                            if !ctx_used.contains(fvar) {
                                for i in 0..n_alts {
                                    if alts_used[i].contains(fvar) {
                                        let old_k = alt_codes[i].clone();
                                        alt_codes[i] = b.clone().attach(old_k);
                                        if !b.collect_used(rt, &mut alts_used[i])? {
                                            return Ok(None);
                                        }
                                    }
                                }
                            } else {
                                if !b.collect_used(rt, &mut ctx_used)? {
                                    return Ok(None);
                                }
                                ctx.push(b);
                            }
                        } else {
                            decls.push(b);
                            break;
                        }
                    }
                    ctx.reverse();
                    decls.extend(ctx);

                    let mut new_alts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(n_alts);
                    let mut any_alt_changed = false;
                    for (i, k_in) in alt_codes.into_iter().enumerate() {
                        let alt = alts.get(i).unwrap();
                        let orig_k = match alt.view() {
                            LcnfAltView::CtorAlt(a) => a.code(),
                            LcnfAltView::Default(a) => a.code(),
                            LcnfAltView::Alt(a) => a.code(),
                        };
                        let Some(new_k) = self.code_push_proj(rt, k_in)? else {
                            return Ok(None);
                        };
                        if new_k.borrow().same(orig_k) {
                            new_alts.push(alt.to_owned());
                        } else {
                            any_alt_changed = true;
                            let updated = match alt.view() {
                                LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), new_k),
                                LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(new_k),
                                LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), a.params().to_owned(), new_k),
                            };
                            new_alts.push(updated);
                        }
                    }
                    let new_cases = if !any_alt_changed {
                        cur
                    } else {
                        let new_cs = Obj::<LcnfCases>::new(
                            cs.type_name().to_owned(),
                            cs.result_type().to_owned(),
                            cs.discr().to_owned(),
                            Obj::array_of(new_alts.into_iter()),
                        );
                        Obj::<LcnfCode>::cases(new_cs)
                    };
                    return Ok(Some(attach_push_items(decls, new_cases)));
                }
                LcnfCodeView::Jmp(_) | LcnfCodeView::Return(_) | LcnfCodeView::Unreach(_) => {
                    if !any_jp_changed {
                        return Ok(Some(root));
                    }
                    return Ok(Some(attach_push_items(decls, cur)));
                }
                _ => return Ok(None),
            }
        }
    }
}

lean_rt::prim! {
    fn lcnf_code_push_proj[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCodePushProj => (code, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfCode>> {
        let mut ctx = PushProjCtx { upsert_funs: Vec::new() };
        let Some(res) = ctx.code_push_proj(rt, code.clone())? else {
            return rt.fallback_fn((code, c_ctx, c_st, core_ctx, core_st, w));
        };
        if !ctx.upsert_funs.is_empty() {
            let up_f = ctx.upsert_funs;
            c_st.modify(rt, |st| {
                let mut stm = st.into_mut();
                stm.update_lctx(|lctx| {
                    let mut lm = lctx.into_mut();
                    lm.update_fun_decls_impure(|m| bulk_upsert_fvar_map(m, up_f));
                    lm.into_obj()
                });
                (stm.into_obj(), ())
            })?;
        }
        Ok(Obj::<EstOut<Any, Any, LcnfCode>>::ok(res))
    }
}

// ---------------------------------------------------------------------------
// Dense FVar interner shared by O(N) BitSet passes (PullFunDecls, ReduceJpArity)
// ---------------------------------------------------------------------------

struct FVarInterner {
    table: HashTable<(u64, Obj<FVarId>, u32)>,
    next_id: u32,
}

impl FVarInterner {
    fn new() -> Self {
        Self { table: HashTable::new(), next_id: 0 }
    }

    #[inline]
    fn intern(&mut self, fv: Ref<'_, FVarId>) -> u32 {
        let h = lean_rt::name::hash(fv);
        if let Some(&(_, _, id)) = self
            .table
            .find(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv)))
        {
            return id;
        }
        let id = self.next_id;
        self.next_id += 1;
        self.table.insert_unique(h, (h, fv.to_owned(), id), |&(eh, _, _)| eh);
        id
    }

    #[inline]
    fn get(&self, fv: Ref<'_, FVarId>) -> Option<u32> {
        let h = lean_rt::name::hash(fv);
        self.table
            .find(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv)))
            .map(|&(_, _, id)| id)
    }
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.PullFunDecls (Decl.pullFunDecls — O(N) bottom-up BitSet)
// ---------------------------------------------------------------------------

struct PullEntry {
    is_fun: bool,
    decl: Obj<LcnfFunDecl>,
    decl_id: u32,
    used: BitSet,
}

impl PullEntry {
    #[inline]
    fn attach(&self, k: Obj<LcnfCode>) -> Obj<LcnfCode> {
        if self.is_fun {
            Obj::<LcnfCode>::fun(self.decl.clone(), k)
        } else {
            Obj::<LcnfCode>::jp(self.decl.clone(), k)
        }
    }
}

struct PullFunDeclsCtx {
    interner: FVarInterner,
    /// Arena of pulled entries so partitioning `state` moves 4-byte IDs instead of `PullEntry` + `BitSet`.
    entries: Vec<Option<PullEntry>>,
    state: Vec<u32>,
    keep_scratch: Vec<u32>,
    /// Superset of `used` across all entries in `state`; skips scanning `state` in O(1) for unrelated `let`s.
    /// Maintained lazily on pop and rebuilt only when stale-miss scans amortize a rebuild.
    state_used: BitSet,
    stale_miss_scans: usize,
    upsert_funs: Vec<(usize, Obj<FVarId>, Obj<LcnfFunDecl>)>,
}

impl PullFunDeclsCtx {
    #[inline]
    fn alloc_entry(&mut self, entry: PullEntry) -> u32 {
        let eid = u32::try_from(self.entries.len()).expect("pullFunDecls entry arena overflow");
        self.entries.push(Some(entry));
        eid
    }

    fn rebuild_state_used(&mut self) {
        self.state_used.clear();
        for &eid in &self.state {
            if let Some(a) = &self.entries[eid as usize] {
                self.state_used.union_with(&a.used);
            }
        }
        self.stale_miss_scans = 0;
    }

    fn find_fvar_direct_deps(&mut self, fvar_id: u32) -> Vec<PullEntry> {
        if self.state.is_empty() || !self.state_used.contains(fvar_id) {
            return Vec::new();
        }
        let first = self.state.iter().position(|&eid| {
            self.entries[eid as usize].as_ref().unwrap().used.contains(fvar_id)
        });
        let Some(first) = first else {
            self.state_used.remove(fvar_id);
            self.stale_miss_scans += 1;
            let rebuild_cost = self.state_used.words.len().max(8);
            if self.stale_miss_scans >= rebuild_cost {
                self.rebuild_state_used();
            }
            return Vec::new();
        };
        let mut keep = std::mem::take(&mut self.keep_scratch);
        keep.clear();
        keep.reserve(self.state.len());
        let mut dep = Vec::new();
        for (idx, eid) in self.state.drain(..).enumerate() {
            if idx < first {
                keep.push(eid);
            } else if idx == first || self.entries[eid as usize].as_ref().unwrap().used.contains(fvar_id) {
                dep.push(self.entries[eid as usize].take().unwrap());
            } else {
                keep.push(eid);
            }
        }
        keep.reverse();
        dep.reverse();
        self.keep_scratch = std::mem::replace(&mut self.state, keep);
        if self.state.is_empty() {
            self.state_used.clear();
            self.stale_miss_scans = 0;
        } else {
            self.state_used.remove(fvar_id);
        }
        dep
    }

    fn find_fvar_deps_fixpoint(&mut self, init_todo: Vec<PullEntry>) -> Vec<PullEntry> {
        let mut stack: Vec<PullEntry> = init_todo;
        stack.reverse();
        let mut acc: Vec<PullEntry> = Vec::new();
        while let Some(p) = stack.pop() {
            let ps_new = self.find_fvar_direct_deps(p.decl_id);
            for x in ps_new.into_iter().rev() {
                stack.push(x);
            }
            acc.push(p);
        }
        acc
    }

    fn find_fvar_deps(&mut self, fvar_id: u32) -> Vec<PullEntry> {
        let ps = self.find_fvar_direct_deps(fvar_id);
        if ps.is_empty() {
            return ps;
        }
        self.find_fvar_deps_fixpoint(ps)
    }

    fn drain_scope_logical(&mut self) -> Vec<PullEntry> {
        let mut out = Vec::with_capacity(self.state.len());
        for eid in self.state.drain(..) {
            out.push(self.entries[eid as usize].take().unwrap());
        }
        self.state_used.clear();
        self.stale_miss_scans = 0;
        out
    }

    fn build_attach_dependents(ps: &[PullEntry]) -> Vec<SmallVec<[usize; 4]>> {
        let n = ps.len();
        let mut decl_bits = BitSet::default();
        let mut decl_idx: FxHashMap<u32, SmallVec<[usize; 1]>> = FxHashMap::with_capacity_and_hasher(n, Default::default());
        for (i, p) in ps.iter().enumerate() {
            decl_bits.insert(p.decl_id);
            decl_idx.entry(p.decl_id).or_default().push(i);
        }
        let mut dependents: Vec<SmallVec<[usize; 4]>> = vec![SmallVec::new(); n];
        let decl_words = &decl_bits.words;
        for (j, pj) in ps.iter().enumerate() {
            let len = pj.used.words.len().min(decl_words.len());
            for wi in 0..len {
                let mut w = pj.used.words[wi] & decl_words[wi];
                let base = (wi as u32) << 6;
                while w != 0 {
                    let tz = w.trailing_zeros();
                    if let Some(is) = decl_idx.get(&(base + tz)) {
                        for &i in is {
                            dependents[i].push(j);
                        }
                    }
                    w &= w - 1;
                }
            }
        }
        dependents
    }

    fn attach_entries(ps: &[PullEntry], k: Obj<LcnfCode>, k_used: Option<&mut BitSet>) -> Obj<LcnfCode> {
        let n = ps.len();
        if n == 0 {
            return k;
        }
        if let Some(ku) = k_used {
            for p in ps {
                ku.union_with(&p.used);
            }
        }
        if n == 1 {
            return ps[0].attach(k);
        }
        let mut visited = vec![false; n];
        if n <= 64 {
            fn visit(i: usize, ps: &[PullEntry], visited: &mut [bool], k: &mut Option<Obj<LcnfCode>>) {
                if visited[i] {
                    return;
                }
                visited[i] = true;
                let fv = ps[i].decl_id;
                for j in 0..ps.len() {
                    if !visited[j] && ps[j].used.contains(fv) {
                        visit(j, ps, visited, k);
                    }
                }
                let cur = k.take().unwrap();
                *k = Some(ps[i].attach(cur));
            }
            let mut k_opt = Some(k);
            for i in 0..n {
                visit(i, ps, &mut visited, &mut k_opt);
            }
            return k_opt.unwrap();
        }
        // For large batches, intersect `used` against the bitset of batch `decl_id`s so
        // dependency edges are collected in ascending `j` order in O(n * words + edges).
        let dependents = Self::build_attach_dependents(ps);
        fn visit_adj(
            i: usize,
            ps: &[PullEntry],
            dependents: &[SmallVec<[usize; 4]>],
            visited: &mut [bool],
            k: &mut Option<Obj<LcnfCode>>,
        ) {
            if visited[i] {
                return;
            }
            visited[i] = true;
            for &j in &dependents[i] {
                if !visited[j] {
                    visit_adj(j, ps, dependents, visited, k);
                }
            }
            let cur = k.take().unwrap();
            *k = Some(ps[i].attach(cur));
        }
        let mut k_opt = Some(k);
        for i in 0..n {
            visit_adj(i, ps, &dependents, &mut visited, &mut k_opt);
        }
        k_opt.unwrap()
    }

    fn attach_fvar_deps(&mut self, fvar_id: Ref<'_, FVarId>, k: Obj<LcnfCode>, k_used: Option<&mut BitSet>) -> Obj<LcnfCode> {
        if self.state.is_empty() {
            return k;
        }
        let Some(id) = self.interner.get(fvar_id) else {
            return k;
        };
        if !self.state_used.contains(id) {
            return k;
        }
        let ps = self.find_fvar_deps(id);
        Self::attach_entries(&ps, k, k_used)
    }

    fn attach_params_deps(&mut self, params: Ref<'_, Array<LcnfParam>>, k: Obj<LcnfCode>, mut k_used: Option<&mut BitSet>) -> Obj<LcnfCode> {
        if self.state.is_empty() {
            return k;
        }
        let mut acc: Vec<PullEntry> = Vec::new();
        for i in 0..params.len() {
            if self.state.is_empty() {
                break;
            }
            if let Some(id) = self.interner.get(params.get(i).unwrap().fvar_id()) {
                if self.state_used.contains(id) {
                    acc.extend(self.find_fvar_deps(id));
                }
            }
        }
        Self::attach_entries(&acc, k, k_used.as_deref_mut())
    }

    fn attach_jps(&mut self, k: Obj<LcnfCode>, k_used: Option<&mut BitSet>) -> Obj<LcnfCode> {
        if self.state.is_empty() {
            return k;
        }
        let mut jps = Vec::new();
        let mut funs = std::mem::take(&mut self.keep_scratch);
        funs.clear();
        for eid in self.state.drain(..) {
            if !self.entries[eid as usize].as_ref().unwrap().is_fun {
                jps.push(self.entries[eid as usize].take().unwrap());
            } else {
                funs.push(eid);
            }
        }
        self.keep_scratch = std::mem::replace(&mut self.state, funs);
        if jps.is_empty() {
            return k;
        }
        if self.state.is_empty() {
            self.state_used.clear();
            self.stale_miss_scans = 0;
        }
        let jps = self.find_fvar_deps_fixpoint(jps);
        Self::attach_entries(&jps, k, k_used)
    }

    fn add_to_pull<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        is_fun: bool,
        decl: Obj<LcnfFunDecl>,
    ) -> R<bool> {
        let saved = std::mem::take(&mut self.state);
        let saved_used = std::mem::take(&mut self.state_used);
        let saved_stale = std::mem::replace(&mut self.stale_miss_scans, 0);
        let old_val = decl.borrow().value().to_owned();
        let Some((mut value, mut used)) = self.pull(rt, old_val.clone(), true)? else {
            self.state = saved;
            self.state_used = saved_used;
            self.stale_miss_scans = saved_stale;
            return Ok(false);
        };
        value = self.attach_params_deps(decl.borrow().params(), value, Some(&mut used));
        if is_fun {
            value = self.attach_jps(value, Some(&mut used));
        }
        let new_decl = if value.borrow().same(old_val.borrow()) {
            decl
        } else {
            let mut dm = decl.into_mut();
            dm.set_value(value);
            let updated = dm.into_obj();
            let fv = updated.borrow().fvar_id().to_owned();
            let h = fvar_hash_index(fv.borrow());
            self.upsert_funs.push((h, fv, updated.clone()));
            updated
        };
        let decl_id = self.interner.intern(new_decl.borrow().fvar_id());
        // Add decl.type and decl.params to `used` (`value`'s used is already in `used`).
        let ok = {
            let dr = new_decl.borrow();
            for_fvar_expr(rt, dr.type_(), &mut |fv| {
                let id = self.interner.intern(fv);
                used.insert(id);
            })? && for_fvar_params(rt, dr.params(), &mut |fv| {
                let id = self.interner.intern(fv);
                used.insert(id);
            })?
        };
        if !ok {
            self.state = saved;
            self.state_used = saved_used;
            self.stale_miss_scans = saved_stale;
            return Ok(false);
        }
        self.state_used.union_with(&used);
        self.state_used.union_with(&saved_used);
        self.stale_miss_scans = self.stale_miss_scans.saturating_add(saved_stale);
        let eid = self.alloc_entry(PullEntry { is_fun, decl: new_decl, decl_id, used });
        let mut next_state = std::mem::take(&mut self.keep_scratch);
        next_state.clear();
        next_state.reserve(1 + self.state.len() + saved.len());
        next_state.push(eid);
        next_state.extend(self.state.drain(..));
        next_state.extend(saved);
        self.keep_scratch = std::mem::replace(&mut self.state, next_state);
        Ok(true)
    }

    fn pull<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut code: Obj<LcnfCode>,
        track_used: bool,
    ) -> R<Option<(Obj<LcnfCode>, BitSet)>> {
        let mut lets: Vec<Obj<LcnfCode>> = Vec::new();
        let (mut cur_code, mut used) = loop {
            match code.borrow().view() {
                LcnfCodeView::Let(c) => {
                    let k = c.k().to_owned();
                    lets.push(code);
                    code = k;
                }
                LcnfCodeView::Fun(c) => {
                    let decl = c.decl().to_owned();
                    let k = c.k().to_owned();
                    if !self.add_to_pull(rt, true, decl)? {
                        return Ok(None);
                    }
                    code = k;
                }
                LcnfCodeView::Jp(c) => {
                    let decl = c.decl().to_owned();
                    let k = c.k().to_owned();
                    if !self.add_to_pull(rt, false, decl)? {
                        return Ok(None);
                    }
                    code = k;
                }
                LcnfCodeView::Cases(cx) => {
                    let cs = cx.cases();
                    let alts = cs.alts();
                    let n = alts.len();
                    let mut any_changed = false;
                    let mut new_alts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(n);
                    let mut used = BitSet::default();
                    if track_used {
                        let discr_id = self.interner.intern(cs.discr());
                        used.insert(discr_id);
                        if !for_fvar_expr(rt, cs.result_type(), &mut |fv| {
                            let id = self.interner.intern(fv);
                            used.insert(id);
                        })? {
                            return Ok(None);
                        }
                    }
                    for i in 0..n {
                        let alt = alts.get(i).unwrap();
                        match alt.view() {
                            LcnfAltView::Default(a) => {
                                let old_k = a.code().to_owned();
                                let Some((new_k, alt_used)) = self.pull(rt, old_k.clone(), track_used)? else { return Ok(None); };
                                if track_used {
                                    used.union_with(&alt_used);
                                }
                                if new_k.borrow().same(old_k.borrow()) {
                                    new_alts.push(alt.to_owned());
                                } else {
                                    any_changed = true;
                                    new_alts.push(Obj::<LcnfAlt>::default(new_k));
                                }
                            }
                            LcnfAltView::Alt(a) => {
                                let old_k = a.code().to_owned();
                                let Some((k1, mut alt_used)) = self.pull(rt, old_k.clone(), track_used)? else { return Ok(None); };
                                let new_k = self.attach_params_deps(
                                    a.params(),
                                    k1,
                                    track_used.then_some(&mut alt_used),
                                );
                                if track_used {
                                    used.union_with(&alt_used);
                                    if !for_fvar_params(rt, a.params(), &mut |fv| {
                                        let id = self.interner.intern(fv);
                                        used.insert(id);
                                    })? {
                                        return Ok(None);
                                    }
                                }
                                if new_k.borrow().same(old_k.borrow()) {
                                    new_alts.push(alt.to_owned());
                                } else {
                                    any_changed = true;
                                    new_alts.push(Obj::<LcnfAlt>::alt(
                                        a.ctor_name().to_owned(),
                                        a.params().to_owned(),
                                        new_k,
                                    ));
                                }
                            }
                            LcnfAltView::CtorAlt(_) => return Ok(None),
                        }
                    }
                    let out = if !any_changed {
                        code
                    } else {
                        let new_cs = Obj::<LcnfCases>::new(
                            cs.type_name().to_owned(),
                            cs.result_type().to_owned(),
                            cs.discr().to_owned(),
                            Obj::array_of(new_alts.into_iter()),
                        );
                        Obj::<LcnfCode>::cases(new_cs)
                    };
                    break (out, used);
                }
                LcnfCodeView::Return(r) => {
                    let mut used = BitSet::default();
                    if track_used {
                        let id = self.interner.intern(r.fvar_id());
                        used.insert(id);
                    }
                    break (code, used);
                }
                LcnfCodeView::Jmp(j) => {
                    let mut used = BitSet::default();
                    if track_used {
                        let id = self.interner.intern(j.fvar_id());
                        used.insert(id);
                        if !for_fvar_args(rt, j.args(), &mut |fv| {
                            let id = self.interner.intern(fv);
                            used.insert(id);
                        })? {
                            return Ok(None);
                        }
                    }
                    break (code, used);
                }
                LcnfCodeView::Unreach(u) => {
                    let mut used = BitSet::default();
                    if track_used {
                        if !for_fvar_expr(rt, u.type_(), &mut |fv| {
                            let id = self.interner.intern(fv);
                            used.insert(id);
                        })? {
                            return Ok(None);
                        }
                    }
                    break (code, used);
                }
                _ => return Ok(None),
            }
        };
        while let Some(orig) = lets.pop() {
            let LcnfCodeView::Let(c) = orig.borrow().view() else { unreachable!() };
            let decl = c.decl();
            let k2 = self.attach_fvar_deps(decl.fvar_id(), cur_code, track_used.then_some(&mut used));
            if track_used {
                if !for_fvar_expr(rt, decl.type_(), &mut |fv| {
                    let id = self.interner.intern(fv);
                    used.insert(id);
                })? || !for_fvar_let_value(rt, decl.value(), &mut |fv| {
                    let id = self.interner.intern(fv);
                    used.insert(id);
                })? {
                    return Ok(None);
                }
            }
            cur_code = if k2.borrow().same(c.k()) {
                orig
            } else {
                Obj::<LcnfCode>::let_(decl.to_owned(), k2)
            };
        }
        Ok(Some((cur_code, used)))
    }
}

lean_rt::prim! {
    fn lcnf_decl_pull_fun_decls[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfDeclPullFunDecls => (decl, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        let code = match decl.borrow().value().view() {
            LcnfDeclValueView::Extern(_) => return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl)),
            LcnfDeclValueView::Code(c) => c.code().to_owned(),
        };
        let mut ctx = PullFunDeclsCtx {
            interner: FVarInterner::new(),
            entries: Vec::new(),
            state: Vec::new(),
            keep_scratch: Vec::new(),
            state_used: BitSet::default(),
            stale_miss_scans: 0,
            upsert_funs: Vec::new(),
        };
        let Some((k1, _)) = ctx.pull(rt, code.clone(), false)? else {
            return rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w));
        };
        let remaining = ctx.drain_scope_logical();
        let k2 = PullFunDeclsCtx::attach_entries(&remaining, k1, None);
        if !ctx.upsert_funs.is_empty() {
            let up_f = ctx.upsert_funs;
            c_st.modify(rt, |st| {
                let mut stm = st.into_mut();
                stm.update_lctx(|lctx| {
                    let mut lm = lctx.into_mut();
                    lm.update_fun_decls_pure(|m| bulk_upsert_fvar_map(m, up_f));
                    lm.into_obj()
                });
                (stm.into_obj(), ())
            })?;
        }
        if k2.borrow().same(code.borrow()) {
            return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl));
        }
        let mut dm = decl.into_mut();
        dm.set_value(Obj::<LcnfDeclValue>::code(k2));
        Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(dm.into_obj()))
    }
}

// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.ReduceJpArity (Decl.reduceJpArity — O(N) bottom-up BitSet)
// ---------------------------------------------------------------------------

struct ReduceJpArityCtx {
    interner: FVarInterner,
    masks: FxHashMap<u32, SmallVec<[bool; 8]>>,
    erase_params: Vec<Obj<FVarId>>,
    upsert_funs: Vec<(usize, Obj<FVarId>, Obj<LcnfFunDecl>)>,
}

impl ReduceJpArityCtx {
    fn flush_lctx<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, c_st: Ref<'_, StRef<CompilerMState>>) -> R<()> {
        if self.erase_params.is_empty() && self.upsert_funs.is_empty() {
            return Ok(());
        }
        let erase = std::mem::take(&mut self.erase_params);
        let up_f = std::mem::take(&mut self.upsert_funs);
        c_st.modify(rt, |st| {
            let mut stm = st.into_mut();
            stm.update_lctx(|lctx| {
                let mut lm = lctx.into_mut();
                if !erase.is_empty() {
                    lm.update_params_pure(|m| bulk_erase_fvar_map(m, &erase));
                }
                if !up_f.is_empty() {
                    lm.update_fun_decls_pure(|m| bulk_upsert_fvar_map(m, up_f));
                }
                lm.into_obj()
            });
            (stm.into_obj(), ())
        })?;
        Ok(())
    }

    fn reduce<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Obj<LcnfCode>,
        c_ctx: Ref<'_, lean_rt::views::LcnfCompilerContext>,
        c_st: Ref<'_, StRef<CompilerMState>>,
        core_ctx: Ref<'_, lean_rt::views::CoreContext>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> R<Option<(Obj<LcnfCode>, BitSet)>> {
        match code.borrow().view() {
            LcnfCodeView::Let(c) => {
                let decl = c.decl();
                let k = c.k().to_owned();
                let Some((new_k, mut used)) = self.reduce(rt, k.clone(), c_ctx, c_st, core_ctx, core_st)? else {
                    return Ok(None);
                };
                if !for_fvar_expr(rt, decl.type_(), &mut |fv| {
                    let id = self.interner.intern(fv);
                    used.insert(id);
                })? || !for_fvar_let_value(rt, decl.value(), &mut |fv| {
                    let id = self.interner.intern(fv);
                    used.insert(id);
                })? {
                    return Ok(None);
                }
                if new_k.borrow().same(k.borrow()) {
                    Ok(Some((code, used)))
                } else {
                    Ok(Some((Obj::<LcnfCode>::let_(decl.to_owned(), new_k), used)))
                }
            }
            LcnfCodeView::Fun(c) => {
                let decl = c.decl().to_owned();
                let old_val = decl.borrow().value().to_owned();
                let Some((new_val, mut val_used)) = self.reduce(rt, old_val.clone(), c_ctx, c_st, core_ctx, core_st)? else {
                    return Ok(None);
                };
                let new_decl = if new_val.borrow().same(old_val.borrow()) {
                    decl
                } else {
                    let mut dm = decl.into_mut();
                    dm.set_value(new_val);
                    let updated = dm.into_obj();
                    let fv = updated.borrow().fvar_id().to_owned();
                    let h = fvar_hash_index(fv.borrow());
                    self.upsert_funs.push((h, fv, updated.clone()));
                    updated
                };
                {
                    let dr = new_decl.borrow();
                    if !for_fvar_expr(rt, dr.type_(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        val_used.insert(id);
                    })? || !for_fvar_params(rt, dr.params(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        val_used.insert(id);
                    })? {
                        return Ok(None);
                    }
                }
                let k = c.k().to_owned();
                let Some((new_k, mut k_used)) = self.reduce(rt, k.clone(), c_ctx, c_st, core_ctx, core_st)? else {
                    return Ok(None);
                };
                k_used.union_with(&val_used);
                if new_decl.borrow().same(c.decl()) && new_k.borrow().same(k.borrow()) {
                    Ok(Some((code, k_used)))
                } else {
                    Ok(Some((Obj::<LcnfCode>::fun(new_decl, new_k), k_used)))
                }
            }
            LcnfCodeView::Jp(c) => {
                let decl = c.decl().to_owned();
                let old_val = decl.borrow().value().to_owned();
                let Some((new_val, mut val_used)) = self.reduce(rt, old_val.clone(), c_ctx, c_st, core_ctx, core_st)? else {
                    return Ok(None);
                };
                let ps = decl.borrow().params();
                let n = ps.len();
                let mut mask: SmallVec<[bool; 8]> = SmallVec::with_capacity(n);
                let mut params_new: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(n);
                let mut dropped_any = false;
                for i in (0..n).rev() {
                    let param = ps.get(i).unwrap();
                    let keep = self.interner.get(param.fvar_id()).is_some_and(|id| val_used.contains(id));
                    if keep {
                        if !for_fvar_expr(rt, param.type_(), &mut |fv| {
                            let id = self.interner.intern(fv);
                            val_used.insert(id);
                        })? {
                            return Ok(None);
                        }
                        mask.push(true);
                        params_new.push(param.to_owned());
                    } else {
                        dropped_any = true;
                        self.erase_params.push(param.fvar_id().to_owned());
                        mask.push(false);
                    }
                }
                mask.reverse();
                params_new.reverse();
                if dropped_any {
                    // Flush lctx before calling Lean `Code.inferType` + `mkForallParams`.
                    self.flush_lctx(rt, c_st)?;
                    let ty_out = lean_rt::calls::lcnf_code_infer_type(
                        rt,
                        0,
                        new_val.clone(),
                        c_ctx,
                        c_st,
                        core_ctx,
                        core_st,
                        lean_rt::typed::Erased,
                    )?;
                    let lean_rt::views::EstOutView::Ok(val_ty) = ty_out.borrow().view() else {
                        return Ok(None);
                    };
                    let val_ty_obj = val_ty.field0().to_owned();
                    let params_arr = Obj::array_of(params_new.into_iter());
                    let ft_out = lean_rt::calls::lcnf_mk_forall_params(
                        rt,
                        0,
                        params_arr.clone(),
                        val_ty_obj.borrow(),
                        c_ctx,
                        c_st,
                        core_ctx,
                        core_st,
                        lean_rt::typed::Erased,
                    )?;
                    let lean_rt::views::EstOutView::Ok(new_ty) = ft_out.borrow().view() else {
                        return Ok(None);
                    };
                    let new_ty_obj = new_ty.field0().to_owned();
                    let mut dm = decl.into_mut();
                    dm.set_type(new_ty_obj.clone());
                    dm.set_params(params_arr);
                    dm.set_value(new_val);
                    let new_decl = dm.into_obj();
                    let fv = new_decl.borrow().fvar_id().to_owned();
                    let h = fvar_hash_index(fv.borrow());
                    self.upsert_funs.push((h, fv, new_decl.clone()));
                    if !for_fvar_expr(rt, new_ty_obj.borrow(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        val_used.insert(id);
                    })? {
                        return Ok(None);
                    }
                    let jp_id = self.interner.intern(new_decl.borrow().fvar_id());
                    let prev_mask = self.masks.insert(jp_id, mask);
                    let k = c.k().to_owned();
                    let k_res = self.reduce(rt, k, c_ctx, c_st, core_ctx, core_st)?;
                    if let Some(prev) = prev_mask {
                        self.masks.insert(jp_id, prev);
                    } else {
                        self.masks.remove(&jp_id);
                    }
                    let Some((new_k, mut k_used)) = k_res else { return Ok(None); };
                    k_used.union_with(&val_used);
                    Ok(Some((Obj::<LcnfCode>::jp(new_decl, new_k), k_used)))
                } else {
                    let new_decl = if new_val.borrow().same(old_val.borrow()) {
                        decl
                    } else {
                        let mut dm = decl.into_mut();
                        dm.set_value(new_val);
                        let updated = dm.into_obj();
                        let fv = updated.borrow().fvar_id().to_owned();
                        let h = fvar_hash_index(fv.borrow());
                        self.upsert_funs.push((h, fv, updated.clone()));
                        updated
                    };
                    if !for_fvar_expr(rt, new_decl.borrow().type_(), &mut |fv| {
                        let id = self.interner.intern(fv);
                        val_used.insert(id);
                    })? {
                        return Ok(None);
                    }
                    let k = c.k().to_owned();
                    let Some((new_k, mut k_used)) = self.reduce(rt, k.clone(), c_ctx, c_st, core_ctx, core_st)? else {
                        return Ok(None);
                    };
                    k_used.union_with(&val_used);
                    if new_decl.borrow().same(c.decl()) && new_k.borrow().same(k.borrow()) {
                        Ok(Some((code, k_used)))
                    } else {
                        Ok(Some((Obj::<LcnfCode>::jp(new_decl, new_k), k_used)))
                    }
                }
            }
            LcnfCodeView::Cases(cx) => {
                let cs = cx.cases();
                let alts = cs.alts();
                let n = alts.len();
                let mut any_changed = false;
                let mut new_alts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(n);
                let mut used = BitSet::default();
                let discr_id = self.interner.intern(cs.discr());
                used.insert(discr_id);
                if !for_fvar_expr(rt, cs.result_type(), &mut |fv| {
                    let id = self.interner.intern(fv);
                    used.insert(id);
                })? {
                    return Ok(None);
                }
                for i in 0..n {
                    let alt = alts.get(i).unwrap();
                    let old_k = match alt.view() {
                        LcnfAltView::Alt(a) => a.code().to_owned(),
                        LcnfAltView::Default(a) => a.code().to_owned(),
                        LcnfAltView::CtorAlt(a) => a.code().to_owned(),
                    };
                    let Some((new_k, alt_used)) = self.reduce(rt, old_k.clone(), c_ctx, c_st, core_ctx, core_st)? else {
                        return Ok(None);
                    };
                    used.union_with(&alt_used);
                    if let LcnfAltView::Alt(a) = alt.view() {
                        if !for_fvar_params(rt, a.params(), &mut |fv| {
                            let id = self.interner.intern(fv);
                            used.insert(id);
                        })? {
                            return Ok(None);
                        }
                    }
                    if new_k.borrow().same(old_k.borrow()) {
                        new_alts.push(alt.to_owned());
                    } else {
                        any_changed = true;
                        let updated = match alt.view() {
                            LcnfAltView::Alt(a) => Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), a.params().to_owned(), new_k),
                            LcnfAltView::Default(_) => Obj::<LcnfAlt>::default(new_k),
                            LcnfAltView::CtorAlt(a) => Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), new_k),
                        };
                        new_alts.push(updated);
                    }
                }
                if !any_changed {
                    Ok(Some((code, used)))
                } else {
                    let new_cs = Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        cs.result_type().to_owned(),
                        cs.discr().to_owned(),
                        Obj::array_of(new_alts.into_iter()),
                    );
                    Ok(Some((Obj::<LcnfCode>::cases(new_cs), used)))
                }
            }
            LcnfCodeView::Return(r) => {
                let mut used = BitSet::default();
                let id = self.interner.intern(r.fvar_id());
                used.insert(id);
                Ok(Some((code, used)))
            }
            LcnfCodeView::Unreach(u) => {
                let mut used = BitSet::default();
                if !for_fvar_expr(rt, u.type_(), &mut |fv| {
                    let id = self.interner.intern(fv);
                    used.insert(id);
                })? {
                    return Ok(None);
                }
                Ok(Some((code, used)))
            }
            LcnfCodeView::Jmp(j) => {
                let fv = j.fvar_id();
                let jp_id = self.interner.intern(fv);
                let mut used = BitSet::default();
                used.insert(jp_id);
                if let Some(mask) = self.masks.get(&jp_id).cloned() {
                    let args = j.args();
                    let n = mask.len().min(args.len());
                    let mut kept: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(n);
                    for i in 0..n {
                        if mask[i] {
                            let arg = args.get(i).unwrap();
                            if !for_fvar_arg(rt, arg, &mut |f| {
                                let id = self.interner.intern(f);
                                used.insert(id);
                            })? {
                                return Ok(None);
                            }
                            kept.push(arg.to_owned());
                        }
                    }
                    let new_code = Obj::<LcnfCode>::jmp(fv.to_owned(), Obj::array_of(kept.into_iter()));
                    Ok(Some((new_code, used)))
                } else {
                    if !for_fvar_args(rt, j.args(), &mut |f| {
                        let id = self.interner.intern(f);
                        used.insert(id);
                    })? {
                        return Ok(None);
                    }
                    Ok(Some((code, used)))
                }
            }
            _ => Ok(None),
        }
    }
}

lean_rt::prim! {
    fn lcnf_decl_reduce_jp_arity[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfDeclReduceJpArity => (decl, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        let code = match decl.borrow().value().view() {
            LcnfDeclValueView::Extern(_) => return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl)),
            LcnfDeclValueView::Code(c) => c.code().to_owned(),
        };
        let mut ctx = ReduceJpArityCtx {
            interner: FVarInterner::new(),
            masks: FxHashMap::default(),
            erase_params: Vec::new(),
            upsert_funs: Vec::new(),
        };
        let Some((new_code, _)) = ctx.reduce(rt, code.clone(), c_ctx, c_st, core_ctx, core_st)? else {
            ctx.flush_lctx(rt, c_st)?;
            return rt.fallback_fn((decl, c_ctx, c_st, core_ctx, core_st, w));
        };
        ctx.flush_lctx(rt, c_st)?;
        if new_code.borrow().same(code.borrow()) {
            return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl));
        }
        let mut dm = decl.into_mut();
        dm.set_value(Obj::<LcnfDeclValue>::code(new_code));
        Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(dm.into_obj()))
    }
}


// ---------------------------------------------------------------------------
// Lean.Compiler.LCNF.mkFixedParamsMap (native port of FixedParams.lean)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum FixedAbsVal {
    Top,
    Erased,
    Val(u32),
}

#[derive(Clone, Copy)]
enum FixedIrArg {
    Param(u32),
    WrappedParam(u32),
    Erased,
    Top,
}

struct FixedIrCall {
    targets: SmallVec<[usize; 2]>,
    args: SmallVec<[FixedIrArg; 8]>,
}

struct FixedDeclIr {
    canonical_idx: usize,
    num_params: usize,
    calls: Vec<FixedIrCall>,
}

struct FixedExtractEnv<'a> {
    entries: SmallVec<[(u64, Ref<'a, FVarId>, u32, bool); 16]>,
}

impl<'a> FixedExtractEnv<'a> {
    fn from_decl(decl: Ref<'a, LcnfDecl>) -> Self {
        let params = decl.to_signature().params();
        let n = params.len();
        let mut entries = SmallVec::with_capacity(n);
        for i in 0..n {
            let fv = params.get(i).unwrap().fvar_id();
            entries.push((lean_rt::name::hash(fv), fv, i as u32, false));
        }
        Self { entries }
    }

    #[inline]
    fn get(&self, fv: Ref<'_, FVarId>) -> Option<(u32, bool)> {
        let h = lean_rt::name::hash(fv);
        for &(eh, efv, idx, wrapped) in self.entries.iter().rev() {
            if eh == h && (efv.same(fv) || lean_rt::name::eq(efv, fv)) {
                return Some((idx, wrapped));
            }
        }
        None
    }

    fn resolve_fvar(&self, fv: Ref<'_, FVarId>) -> FixedIrArg {
        match self.get(fv) {
            Some((idx, false)) => FixedIrArg::Param(idx),
            Some((idx, true)) => FixedIrArg::WrappedParam(idx),
            None => FixedIrArg::Top,
        }
    }

    fn resolve_arg<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, arg: Ref<'_, LcnfArg>) -> R<FixedIrArg> {
        match arg.view() {
            LcnfArgView::Erased => Ok(FixedIrArg::Erased),
            LcnfArgView::Fvar(f) => Ok(self.resolve_fvar(f.fvar_id())),
            LcnfArgView::Type(t) => match t.expr().view(rt)? {
                ExprView::Fvar(ef) => Ok(self.resolve_fvar(ef.fvar_id(rt)?)),
                _ => Ok(FixedIrArg::Top),
            },
        }
    }

    fn is_equivalent_fun_decl(&self, decl: Ref<'a, LcnfFunDecl>) -> Option<u32> {
        let LcnfCodeView::Let(lc) = decl.value().view() else { return None };
        let LcnfCodeView::Return(rc) = lc.k().view() else { return None };
        let ld = lc.decl();
        let LcnfLetValueView::Fvar(fv_call) = ld.value().view() else { return None };
        let params = decl.params();
        let args = fv_call.args();
        if args.len() != params.len() {
            return None;
        }
        if !lean_rt::name::eq(rc.fvar_id(), ld.fvar_id()) {
            return None;
        }
        let (param_idx, _) = self.get(fv_call.fvar_id())?;
        for i in 0..params.len() {
            let p_fv = params.get(i).unwrap().fvar_id();
            match args.get(i).unwrap().view() {
                LcnfArgView::Erased => {}
                LcnfArgView::Fvar(a) if lean_rt::name::eq(a.fvar_id(), p_fv) => {}
                _ => return None,
            }
        }
        Some(param_idx)
    }

    fn extract_code<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        decls: &[Ref<'a, LcnfDecl>],
        by_hash: &FxHashMap<u64, SmallVec<[usize; 2]>>,
        mut code: Ref<'a, LcnfCode>,
        calls: &mut Vec<FixedIrCall>,
    ) -> R<()> {
        loop {
            match code.view() {
                LcnfCodeView::Let(c) => {
                    if let LcnfLetValueView::Const(cc) = c.decl().value().view() {
                        let dn = cc.decl_name();
                        let h = lean_rt::name::hash(dn);
                        if let Some(cands) = by_hash.get(&h) {
                            let mut targets: SmallVec<[usize; 2]> = SmallVec::new();
                            for &idx in cands {
                                if lean_rt::name::eq(dn, decls[idx].to_signature().name()) {
                                    targets.push(idx);
                                }
                            }
                            if !targets.is_empty() {
                                let raw_args = cc.args();
                                let mut args: SmallVec<[FixedIrArg; 8]> = SmallVec::with_capacity(raw_args.len());
                                for i in 0..raw_args.len() {
                                    args.push(self.resolve_arg(rt, raw_args.get(i).unwrap())?);
                                }
                                calls.push(FixedIrCall { targets, args });
                            }
                        }
                    }
                    code = c.k();
                }
                LcnfCodeView::Fun(c) => {
                    let fd = c.decl();
                    if let Some(param_idx) = self.is_equivalent_fun_decl(fd) {
                        let fv = fd.fvar_id();
                        self.entries.push((lean_rt::name::hash(fv), fv, param_idx, true));
                        self.extract_code(rt, decls, by_hash, c.k(), calls)?;
                        self.entries.pop();
                        return Ok(());
                    } else {
                        self.extract_code(rt, decls, by_hash, fd.value(), calls)?;
                        code = c.k();
                    }
                }
                LcnfCodeView::Jp(c) => {
                    self.extract_code(rt, decls, by_hash, c.decl().value(), calls)?;
                    code = c.k();
                }
                LcnfCodeView::Cases(c) => {
                    let alts = c.cases().alts();
                    for i in 0..alts.len() {
                        let alt_code = match alts.get(i).unwrap().view() {
                            LcnfAltView::Alt(a) => a.code(),
                            LcnfAltView::Default(a) => a.code(),
                            LcnfAltView::CtorAlt(a) => a.code(),
                        };
                        self.extract_code(rt, decls, by_hash, alt_code, calls)?;
                    }
                    return Ok(());
                }
                LcnfCodeView::Return(_) | LcnfCodeView::Jmp(_) | LcnfCodeView::Unreach(_) => return Ok(()),
                _ => return Ok(()),
            }
        }
    }
}

struct FixedParamsCtx<'a> {
    irs: &'a [FixedDeclIr],
    main_canonical: usize,
    main_params_len: usize,
    fixed: Vec<bool>,
    visited: FxHashSet<(usize, SmallVec<[FixedAbsVal; 8]>)>,
}

impl<'a> FixedParamsCtx<'a> {
    #[inline]
    fn eval_ir_arg(vals: &[FixedAbsVal], arg: FixedIrArg) -> FixedAbsVal {
        match arg {
            FixedIrArg::Param(j) => vals[j as usize],
            FixedIrArg::WrappedParam(j) => match vals[j as usize] {
                FixedAbsVal::Val(v) => FixedAbsVal::Val(v),
                _ => FixedAbsVal::Top,
            },
            FixedIrArg::Erased => FixedAbsVal::Erased,
            FixedIrArg::Top => FixedAbsVal::Top,
        }
    }

    fn eval_decl(&mut self, decl_idx: usize, vals: &[FixedAbsVal]) -> bool {
        let ir = &self.irs[decl_idx];
        for call in &ir.calls {
            let first_t = call.targets[0];
            if self.irs[first_t].canonical_idx == self.main_canonical {
                for i in 0..self.main_params_len {
                    if i < call.args.len() {
                        let v = Self::eval_ir_arg(vals, call.args[i]);
                        if v != FixedAbsVal::Val(i as u32) && v != FixedAbsVal::Erased {
                            self.fixed[i] = false;
                        }
                    } else {
                        self.fixed[i] = false;
                    }
                }
                if !self.fixed.iter().any(|&b| b) {
                    return false;
                }
            }
            for &t_idx in &call.targets {
                let target = &self.irs[t_idx];
                let p_len = target.num_params;
                let mut next_vals: SmallVec<[FixedAbsVal; 8]> = SmallVec::with_capacity(p_len);
                for i in 0..p_len {
                    if i < call.args.len() {
                        next_vals.push(Self::eval_ir_arg(vals, call.args[i]));
                    } else {
                        next_vals.push(FixedAbsVal::Top);
                    }
                }
                let key = (target.canonical_idx, next_vals.clone());
                if self.visited.insert(key) {
                    if !self.eval_decl(t_idx, &next_vals) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

lean_rt::prim! {
    fn lcnf_mk_fixed_params_map[C: Core](rt: MetaHost<C>, decls: Obj) -> Obj {
        let decls_ref = decls.borrow().downcast::<Array<LcnfDecl>>().map_err(lean_rt::interp::Trap)?;
        let n = decls_ref.len();
        let decl_slice: Vec<Ref<'_, LcnfDecl>> = (0..n).map(|i| decls_ref.get(i).unwrap()).collect();
        let mut by_hash: FxHashMap<u64, SmallVec<[usize; 2]>> = FxHashMap::default();
        let mut canonical_idx: Vec<usize> = Vec::with_capacity(n);
        for (i, &d) in decl_slice.iter().enumerate() {
            let nm = d.to_signature().name();
            let h = lean_rt::name::hash(nm);
            let bucket = by_hash.entry(h).or_default();
            let canon = bucket.iter().copied().find(|&j| lean_rt::name::eq(nm, decl_slice[j].to_signature().name())).unwrap_or(i);
            canonical_idx.push(canon);
            bucket.push(i);
        }
        let mut irs: Vec<FixedDeclIr> = Vec::with_capacity(n);
        for (i, &d) in decl_slice.iter().enumerate() {
            let num_params = d.to_signature().params().len();
            let mut calls = Vec::new();
            if let LcnfDeclValueView::Code(c) = d.value().view() {
                let mut env = FixedExtractEnv::from_decl(d);
                env.extract_code(rt, &decl_slice, &by_hash, c.code(), &mut calls)?;
            }
            irs.push(FixedDeclIr { canonical_idx: canonical_idx[i], num_params, calls });
        }
        let mut result: Obj<TreeImpl<Name, Any>> = Obj::<TreeImpl<Name, Any>>::leaf();
        for (i, &decl) in decl_slice.iter().enumerate() {
            let sig = decl.to_signature();
            let num_params = irs[i].num_params;
            let fixed = if !irs[i].calls.is_empty() {
                let init_vals: SmallVec<[FixedAbsVal; 8]> = (0..num_params).map(|j| FixedAbsVal::Val(j as u32)).collect();
                let mut ctx = FixedParamsCtx {
                    irs: &irs,
                    main_canonical: irs[i].canonical_idx,
                    main_params_len: num_params,
                    fixed: vec![true; num_params],
                    visited: FxHashSet::default(),
                };
                let _ = ctx.eval_decl(i, &init_vals);
                ctx.fixed
            } else {
                vec![true; num_params]
            };
            let arr = Obj::array_of(fixed.into_iter().map(|b| Obj::<Any>::scalar(b as usize))).erase();
            result = super::terms::name_tree_insert(result, sig.name().to_owned(), arr)?;
        }
        Ok(result.erase())
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_typed("Lean.Compiler.LCNF.mkFixedParamsMap", lcnf_mk_fixed_params_map::<C>());
    rt.over_sig(eval_app_loop::<C>());
    rt.over_sig(lcnf_code_depends_on::<C>());
    rt.over_sig(lcnf_code_decl_depends_on::<C>());
    rt.over_sig(lcnf_dep_on::<C>());
    rt.over_sig(lcnf_let_value_dep_on::<C>());
    rt.over_sig(lcnf_arg_dep_on::<C>());
    rt.over_sig(lcnf_arg_dep_on_red_arg::<C>());
    rt.over_sig(lcnf_type_dep_on::<C>());
    rt.over_sig(lcnf_code_is_fvar_live_in::<C>());
    rt.over_sig(lcnf_code_collect_used::<C>());
    rt.over_sig(lcnf_fun_decl_collect_used::<C>());
    rt.over_sig(lcnf_code_decl_collect_used::<C>());
    rt.over_sig(lcnf_collect_type::<C>());
    rt.over_sig(lcnf_collect_let_value::<C>());
    rt.over_sig(lcnf_collect_args::<C>());
    rt.over_sig(lcnf_pull_find_fvar_direct_deps::<C>());
    rt.over_sig(lcnf_pull_find_fvar_direct_deps_red_arg::<C>());
    rt.over_sig(lcnf_pull_find_fvar_direct_deps_any::<C>());
    rt.over_sig(lcnf_simp_ctor_discr::<C>());
    rt.over_sig(lcnf_simp_ctor_discr_red_arg::<C>());
    rt.over_sig(lcnf_simp_find_fun_decl::<C>());
    rt.over_sig(lcnf_simp_find_fun_decl_red_arg::<C>());
    rt.over_sig(lcnf_is_arrow_class::<C>());
    rt.over_sig(lcnf_is_arrow_class_red_arg::<C>());
    rt.over_sig(lcnf_fun_decl_info_update::<C>());
    rt.over_sig(lcnf_code_internalize::<C>());
    rt.over_sig(lcnf_normalize_fvar_ids::<C>());
    rt.over_sig(lcnf_internalize_code::<C>());
    rt.over_sig(lcnf_internalize_fun_decl::<C>());
    rt.over_sig(lcnf_internalize_code_decl::<C>());
    rt.over_sig(lcnf_simp_attach_code_decls::<C>());
    rt.over_sig(lcnf_simp_mark_used_code::<C>());
    rt.over_sig(lcnf_simp_mark_used_fun_decl::<C>());
    rt.over_sig(lcnf_simp_mark_used_let_decl::<C>());
    rt.over_sig(lcnf_simp_mark_used_let_value::<C>());
    rt.over_sig(lcnf_decl_elim_dead_vars::<C>());
    rt.over_sig(lcnf_decl_check::<C>());
    rt.over_sig(lcnf_checkpoint::<C>());
    super::lcnf_types::register(rt);
    super::lcnf_simp::register(rt);
    super::lcnf_to_lcnf::register(rt);
    super::lcnf_mono::register(rt);
    super::lcnf_impure::register(rt);
    super::lcnf_specialize::register(rt);
    super::lcnf_worklists::register(rt);
    rt.over_sig(lcnf_join_point_extend_go::<C>());
    rt.over_sig(lcnf_decl_float_let_in::<C>());
    rt.over_sig(lcnf_float_let_in::<C>());
    rt.over_sig(ir_decl_normalize_ids::<C>());
    rt.over_sig(lcnf_simp_get_ind_info::<C>());
    rt.over_sig(lcnf_simp_with_discr_ctor_update_ctx::<C>());
    rt.over_sig(lcnf_decl_insert_reset_reuse::<C>());
    rt.over_sig(lcnf_simp_inline_candidate::<C>());
    rt.over_sig(lcnf_decl_explicit_rc::<C>());
    rt.over_sig(lcnf_code_push_proj::<C>());
    rt.over_sig(lcnf_decl_pull_fun_decls::<C>());
    rt.over_sig(lcnf_decl_reduce_jp_arity::<C>());
}

#[cfg(test)]
mod pull_fun_decls_tests {
    use super::*;

    fn dummy_fun_decl() -> Obj<LcnfFunDecl> {
        let fv = Obj::<FVarId>::of_str("_test_fv");
        let ty = Obj::<Expr>::const_impl(0, Obj::<Name>::of_str("Unit"), Obj::list_of(std::iter::empty()));
        let code = Obj::<LcnfCode>::return_(fv.clone());
        Obj::<LcnfFunDecl>::new(fv, Obj::<Name>::of_str("_test_fn"), Obj::array_of(std::iter::empty()), ty, code)
    }

    #[derive(Clone)]
    struct RefEntry {
        is_fun: bool,
        decl_id: u32,
        used: BitSet,
    }

    struct RefScope {
        state: Vec<RefEntry>,
    }

    impl RefScope {
        fn push_front(&mut self, e: RefEntry) {
            self.state.insert(0, e);
        }
        fn find_deps(&mut self, fv: u32) -> Vec<u32> {
            let init = self.find_direct_entries(fv);
            if init.is_empty() {
                return Vec::new();
            }
            self.fixpoint(init)
        }
        fn find_direct_entries(&mut self, fv: u32) -> Vec<RefEntry> {
            if !self.state.iter().any(|e| e.used.contains(fv)) {
                return Vec::new();
            }
            let mut keep = Vec::new();
            let mut dep = Vec::new();
            for e in self.state.drain(..) {
                if e.used.contains(fv) {
                    dep.push(e);
                } else {
                    keep.push(e);
                }
            }
            keep.reverse();
            dep.reverse();
            self.state = keep;
            dep
        }
        fn fixpoint(&mut self, mut todo: Vec<RefEntry>) -> Vec<u32> {
            todo.reverse();
            let mut acc = Vec::new();
            while let Some(p) = todo.pop() {
                let ps_new = self.find_direct_entries(p.decl_id);
                for x in ps_new.into_iter().rev() {
                    todo.push(x);
                }
                acc.push(p.decl_id);
            }
            acc
        }
        fn extract_jps(&mut self) -> Vec<u32> {
            let mut jps = Vec::new();
            let mut funs = Vec::new();
            for e in self.state.drain(..) {
                if !e.is_fun { jps.push(e); } else { funs.push(e); }
            }
            self.state = funs;
            if jps.is_empty() {
                return Vec::new();
            }
            self.fixpoint(jps)
        }
    }

    #[test]
    fn pull_scope_exact_order_parity_randomized() {
        // Test PullScope (inverted index + O(1) rev flip + nested scopes + stale buckets + attach_jps)
        // against the naive Lean List-partition reference implementation across 300 random workloads.
        let mut seed: u64 = 0x517cc1b727220a95;
        let mut next = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        for trial in 0..300 {
            let mut ctx = PullFunDeclsCtx {
                interner: FVarInterner::new(),
                entries: Vec::new(),
                state: Vec::new(),
                keep_scratch: Vec::new(),
                state_used: BitSet::default(),
                stale_miss_scans: 0,
                upsert_funs: Vec::new(),
            };
            let mut ref_s = RefScope { state: Vec::new() };
            let mut next_decl: u32 = 100;

            let dummy_decl = dummy_fun_decl();
            let steps = 40 + (next() % 40) as usize;
            for step in 0..steps {
                let op = next() % 10;
                match op {
                    0..=3 => {
                        let decl_id = next_decl;
                        next_decl += 1;
                        let is_fun = (next() & 1) == 0;
                        let n_used = (next() % 5) as usize;
                        let mut bits = Vec::with_capacity(n_used);
                        for _ in 0..n_used {
                            if next() % 3 == 0 && next_decl > 101 {
                                bits.push(100 + (next() as u32 % (decl_id - 100)));
                            } else {
                                bits.push((next() % 24) as u32);
                            }
                        }
                        let mut used = BitSet::default();
                        for &b in &bits { used.insert(b); }
                        ctx.state_used.union_with(&used);
                        let eid = ctx.alloc_entry(PullEntry {
                            is_fun,
                            decl: dummy_decl.clone(),
                            decl_id,
                            used: used.clone(),
                        });
                        ctx.state.insert(0, eid);
                        ref_s.push_front(RefEntry { is_fun, decl_id, used });
                    }
                    4..=5 => {
                        let saved = std::mem::take(&mut ctx.state);
                        let saved_used = std::mem::take(&mut ctx.state_used);
                        let saved_stale = std::mem::replace(&mut ctx.stale_miss_scans, 0);
                        let saved_ref = std::mem::replace(&mut ref_s.state, Vec::new());

                        let inner_count = 1 + (next() % 4) as usize;
                        for _ in 0..inner_count {
                            let decl_id = next_decl;
                            next_decl += 1;
                            let is_fun = (next() & 1) == 0;
                            let mut used = BitSet::default();
                            for _ in 0..(next() % 4) {
                                used.insert((next() % 24) as u32);
                            }
                            ctx.state_used.union_with(&used);
                            let eid = ctx.alloc_entry(PullEntry {
                                is_fun,
                                decl: dummy_decl.clone(),
                                decl_id,
                                used: used.clone(),
                            });
                            ctx.state.insert(0, eid);
                            ref_s.push_front(RefEntry { is_fun, decl_id, used });
                        }
                        let q = (next() % 24) as u32;
                        let got_inner: Vec<u32> = ctx.find_fvar_deps(q).into_iter().map(|e| e.decl_id).collect();
                        let exp_inner = ref_s.find_deps(q);
                        assert_eq!(got_inner, exp_inner, "trial={trial} step={step} inner query {q}");

                        let outer_decl = next_decl;
                        next_decl += 1;
                        let is_fun = (next() & 1) == 0;
                        let mut outer_used = BitSet::default();
                        for _ in 0..(next() % 4) {
                            outer_used.insert((next() % 24) as u32);
                        }
                        ctx.state_used.union_with(&outer_used);
                        ctx.state_used.union_with(&saved_used);
                        ctx.stale_miss_scans = saved_stale;
                        let eid = ctx.alloc_entry(PullEntry {
                            is_fun,
                            decl: dummy_decl.clone(),
                            decl_id: outer_decl,
                            used: outer_used.clone(),
                        });
                        let mut next_state = std::mem::take(&mut ctx.keep_scratch);
                        next_state.clear();
                        next_state.push(eid);
                        next_state.extend(ctx.state.drain(..));
                        next_state.extend(saved);
                        ctx.keep_scratch = std::mem::replace(&mut ctx.state, next_state);

                        let mut merged_ref = Vec::with_capacity(1 + ref_s.state.len() + saved_ref.len());
                        merged_ref.push(RefEntry { is_fun, decl_id: outer_decl, used: outer_used });
                        merged_ref.extend(ref_s.state.drain(..));
                        merged_ref.extend(saved_ref);
                        ref_s.state = merged_ref;
                    }
                    6..=8 => {
                        let q = if next() % 4 == 0 && next_decl > 100 {
                            100 + (next() as u32 % (next_decl - 100))
                        } else {
                            (next() % 28) as u32
                        };
                        let got: Vec<u32> = ctx.find_fvar_deps(q).into_iter().map(|e| e.decl_id).collect();
                        let exp = ref_s.find_deps(q);
                        assert_eq!(got, exp, "trial={trial} step={step} find_fvar_deps({q})");
                    }
                    _ => {
                        let mut jps = Vec::new();
                        let mut funs = std::mem::take(&mut ctx.keep_scratch);
                        funs.clear();
                        for eid in ctx.state.drain(..) {
                            if !ctx.entries[eid as usize].as_ref().unwrap().is_fun {
                                jps.push(ctx.entries[eid as usize].take().unwrap());
                            } else {
                                funs.push(eid);
                            }
                        }
                        ctx.keep_scratch = std::mem::replace(&mut ctx.state, funs);
                        let got: Vec<u32> = if jps.is_empty() {
                            Vec::new()
                        } else {
                            if ctx.state.is_empty() {
                                ctx.state_used.clear();
                                ctx.stale_miss_scans = 0;
                            }
                            ctx.find_fvar_deps_fixpoint(jps).into_iter().map(|e| e.decl_id).collect()
                        };
                        let exp = ref_s.extract_jps();
                        assert_eq!(got, exp, "trial={trial} step={step} attach_jps");
                    }
                }
            }

            let got_rem: Vec<u32> = ctx.drain_scope_logical().into_iter().map(|e| e.decl_id).collect();
            let exp_rem: Vec<u32> = ref_s.state.into_iter().map(|e| e.decl_id).collect();
            assert_eq!(got_rem, exp_rem, "trial={trial} final drain_scope_logical");
        }
    }

    #[test]
    fn attach_entries_large_batch_order_parity() {
        // Verify the n > 64 bitset-intersecting adjacency builder produces the exact same
        // topological attachment order as the O(n^2) loop for n = 100 with sparse and dense DAG edges.
        let n = 100usize;
        let mut seed: u64 = 0x9e3779b97f4a7c15;
        let mut next = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        let dummy_decl = dummy_fun_decl();
        let mut ps = Vec::with_capacity(n);
        for i in 0..n {
            let decl_id = (i as u32) * 3 + 7; // spread across multiple BitSet words (> 64)
            let mut used = BitSet::default();
            for _ in 0..6 {
                used.insert((next() % 500) as u32);
            }
            for k in 0..i {
                if next() % 11 == 0 {
                    used.insert((k as u32) * 3 + 7);
                }
            }
            ps.push(PullEntry { is_fun: true, decl: dummy_decl.clone(), decl_id, used });
        }

        // Reference O(n^2) order
        let mut ref_order = Vec::with_capacity(n);
        let mut vis_ref = vec![false; n];
        fn visit_ref(i: usize, ps: &[PullEntry], vis: &mut [bool], out: &mut Vec<usize>) {
            if vis[i] { return; }
            vis[i] = true;
            let fv = ps[i].decl_id;
            for j in 0..ps.len() {
                if !vis[j] && ps[j].used.contains(fv) {
                    visit_ref(j, ps, vis, out);
                }
            }
            out.push(i);
        }
        for i in 0..n {
            visit_ref(i, &ps, &mut vis_ref, &mut ref_order);
        }

        // Production BitSet-intersection adjacency builder (`PullFunDeclsCtx::build_attach_dependents`)
        let dependents = PullFunDeclsCtx::build_attach_dependents(&ps);
        let mut fast_order = Vec::with_capacity(n);
        let mut vis_fast = vec![false; n];
        fn visit_fast(i: usize, dep: &[SmallVec<[usize; 4]>], vis: &mut [bool], out: &mut Vec<usize>) {
            if vis[i] { return; }
            vis[i] = true;
            for &j in &dep[i] {
                if !vis[j] {
                    visit_fast(j, dep, vis, out);
                }
            }
            out.push(i);
        }
        for i in 0..n {
            visit_fast(i, &dependents, &mut vis_fast, &mut fast_order);
        }
        assert_eq!(fast_order, ref_order);
    }
}




