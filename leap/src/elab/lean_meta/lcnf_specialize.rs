#![forbid(unsafe_code)]

//! Native implementation of `Lean.Compiler.LCNF.Specialize.main`.
//!
//! Runs the specialization fixpoint loop, `visitCode` traversal, `scope`/`ground`/`underApplied`
//! tracking, `shouldSpecialize`, and `Collector.collect` (`Closure.run`) in Rust using flat
//! `FVarMap`s and `PureOverlay`, calling into Lean only for the rare actual specialization sites
//! (`mkKey`, `findSpecCache?`, `mkSpecDecl`, `cacheSpec`, `saveBase`, `etaExpand`, `Decl.simp`,
//! and `updateLocalSpecParamInfo`).

use crate::core::Core;
use crate::env::Store;
use crate::expr::{BI, E as NativeE, Expr as NativeExpr};
use crate::level::{LNode, Level as NativeLevel};
use crate::name::Name as NativeName;
use hashbrown::HashTable;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::name::NameRef;
use lean_rt::obj::{Any, Obj, ObjId, Ref};
use lean_rt::typed::{Erased, Value};
use lean_rt::view::IoResult;
use lean_rt::view::{Array, List, Opt, StRef};
use lean_rt::views::{
    AssocList, AssocListView, CompilerMState, CoreContext, CoreState, EstOut, EstOutView, Expr,
    ExprView, FVarId, HashMapRaw, LcnfAlt, LcnfAltView, LcnfArg, LcnfArgView, LcnfCases, LcnfCode,
    LcnfCodeDecl, LcnfCodeDeclView, LcnfCodeView, LcnfCompilerContext, LcnfDecl, LcnfDeclValue,
    LcnfDeclValueView, LcnfFunDecl, LcnfLetDecl, LcnfLetValue, LcnfLetValueView, LcnfLitValue,
    LcnfLitValueView, LcnfParam, LcnfSimpConfig, LcnfSpecParamInfo, LcnfSpecParamInfoView, Level,
    Name,
};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

use super::boundary;
use super::env::{self, Env};
use super::handles;
use super::lcnf_simp::{get_arrow_arity, FVarMap, PureOverlay};
use super::lend::Lend as _;
use super::syntax;
use super::terms;
use super::MetaHost;

type H<C> = MetaHost<C>;

/// Flat `Name`-keyed map without string allocation.
struct NameMap<V> {
    table: HashTable<(u64, Obj<Name>, V)>,
}

impl<V> NameMap<V> {
    fn new() -> Self {
        Self { table: HashTable::new() }
    }

    fn is_empty(&self) -> bool {
        self.table.is_empty()
    }

    fn clear(&mut self) {
        self.table.clear();
    }

    fn get(&self, k: Ref<'_, Name>) -> Option<&V> {
        let h = lean_rt::name::hash(k);
        self.table
            .find(h, |e| e.0 == h && (e.1.borrow().same(k) || lean_rt::name::eq(e.1.borrow(), k)))
            .map(|e| &e.2)
    }

    fn insert(&mut self, k: Obj<Name>, v: V) {
        let h = lean_rt::name::hash(k.borrow());
        if let Some(slot) = self.table.find_mut(h, |e| {
            e.0 == h && (e.1.borrow().same(k.borrow()) || lean_rt::name::eq(e.1.borrow(), k.borrow()))
        }) {
            slot.2 = v;
        } else {
            self.table.insert_unique(h, (h, k, v), |e| e.0);
        }
    }

    fn iter(&self) -> impl Iterator<Item = (&Obj<Name>, &V)> {
        self.table.iter().map(|e| (&e.1, &e.2))
    }

    fn len(&self) -> usize {
        self.table.len()
    }
}

/// Scrambled bucket index for `Std.HashMap Name V` (`Name.hash` + `Std.DHashMap.Internal.scrambleHash`).
#[inline(always)]
fn name_hash_index(name: Ref<'_, Name>) -> usize {
    let h = lean_rt::name::hash(name);
    let fold = h ^ (h >> 32);
    (fold ^ (fold >> 16)) as usize
}

/// Build an empty Lean `Std.HashMap` (`HashMapRaw` with size 0 and 8 nil buckets).
fn empty_lean_hashmap() -> Obj<Any> {
    let buckets: Vec<Obj<AssocList<Name, Any>>> =
        (0..8).map(|_| Obj::<AssocList<Name, Any>>::nil()).collect();
    Obj::<HashMapRaw<Name, Any>>::new(Obj::small(0), Obj::array_of(buckets.into_iter())).erase()
}

/// Materialize a `NameMap<Obj<Array<Any>>>` as a Lean `Std.HashMap Name (Array Bool)`.
fn build_lean_name_hashmap(map: &NameMap<Obj<Array<Any>>>) -> Obj<Any> {
    let size = map.len();
    if size == 0 {
        return empty_lean_hashmap();
    }
    let needed = size * 4 / 3;
    let mut cap = 8usize;
    while needed > cap {
        cap *= 2;
    }
    let mask = cap - 1;
    let mut buckets: Vec<Obj<AssocList<Name, Array<Any>>>> =
        (0..cap).map(|_| Obj::<AssocList<Name, Array<Any>>>::nil()).collect();
    for (k, v) in map.iter() {
        let idx = name_hash_index(k.borrow()) & mask;
        let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<Name, Array<Any>>>::nil());
        buckets[idx] = Obj::<AssocList<Name, Array<Any>>>::cons(k.clone(), v.clone(), tail);
    }
    Obj::<HashMapRaw<Name, Array<Any>>>::new(Obj::small(size), Obj::array_of(buckets.into_iter()))
        .erase()
}

/// Empty `FVarIdSet` (`Std.DTreeMap.Internal.Impl.leaf` = tag 1, 0 fields).
#[inline(always)]
fn empty_fvar_set() -> Obj<Any> {
    Obj::scalar(1)
}

/// Minimal `Specialize.Context` with empty sets and `declName` (for `mkSpecDecl` / `updateLocalSpecParamInfo` / `loop`).
fn mk_minimal_spec_ctx(decl_name: Obj<Name>) -> Obj<Any> {
    Obj::ctor::<4>(
        0,
        [empty_fvar_set(), empty_fvar_set(), empty_fvar_set(), decl_name.erase()],
        0,
    )
}

/// Build a Lean `Specialize.State` object.
fn mk_spec_state(
    processed: Obj<Array<LcnfDecl>>,
    working: Obj<Array<LcnfDecl>>,
    local_spec: Obj<Any>,
    parent_masks: Obj<Any>,
    changed: bool,
) -> Obj<Any> {
    let mut o = Obj::ctor::<4>(
        0,
        [processed.erase(), working.erase(), local_spec, parent_masks],
        1,
    );
    o.set_scalar_field(4, 0, changed);
    o
}

fn is_type_former_type_lean<C: Core>(rt: &mut Rt<H<C>>, mut ty: Obj<Expr>) -> R<bool> {
    loop {
        match ty.borrow().view(rt)? {
            ExprView::Sort(_) => return Ok(true),
            ExprView::ForallE(f) => ty = f.body(rt)?.to_owned(),
            ExprView::App(_) => {
                let mut head = ty.borrow();
                while let ExprView::App(a) = head.view(rt)? {
                    head = a.fn_(rt)?;
                }
                if !matches!(head.view(rt)?, ExprView::Lam(_)) {
                    return Ok(false);
                }
                let next = terms::head_beta(rt, ty.clone())?;
                if next.borrow().same(ty.borrow()) {
                    return Ok(false);
                }
                ty = next;
            }
            _ => return Ok(false),
        }
    }
}

fn is_arrow_class_fast<C: Core>(
    rt: &mut Rt<H<C>>,
    env_obj: Ref<'_, Any>,
    mut ty: Ref<'_, Expr>,
) -> R<Option<bool>> {
    loop {
        match ty.view(rt)? {
            ExprView::ForallE(b) => ty = b.body(rt)?,
            ExprView::App(a) => {
                let mut f = a.fn_(rt)?;
                loop {
                    match f.view(rt)? {
                        ExprView::App(a2) => f = a2.fn_(rt)?,
                        ExprView::Lam(_) => return Ok(None),
                        ExprView::Const(c) => {
                            let dn = c.decl_name(rt)?.to_owned();
                            return env::is_class_in_env(rt, env_obj, dn.borrow());
                        }
                        _ => return Ok(Some(false)),
                    }
                }
            }
            ExprView::Const(c) => {
                let dn = c.decl_name(rt)?.to_owned();
                return env::is_class_in_env(rt, env_obj, dn.borrow());
            }
            _ => return Ok(Some(false)),
        }
    }
}

fn is_arrow_class<C: Core>(
    rt: &mut Rt<H<C>>,
    env_obj: Ref<'_, Any>,
    ty: Ref<'_, Expr>,
    core_ctx: Ref<'_, CoreContext>,
    core_st: Ref<'_, StRef<CoreState>>,
) -> R<Result<bool, Obj<IoResult<Any>>>> {
    if let Some(b) = is_arrow_class_fast(rt, env_obj, ty)? {
        return Ok(Ok(b));
    }
    let res = lean_rt::calls::lcnf_is_arrow_class(rt, ty.to_owned(), core_ctx, core_st, Erased)?;
    match res.borrow().view() {
        EstOutView::Ok(ok) => Ok(Ok(ok.field0().get().is_some())),
        EstOutView::Error(_) => Ok(Err(res.rethrow())),
    }
}

fn is_decl_template_like<C: Core>(
    rt: &mut Rt<H<C>>,
    decl: Obj<LcnfDecl>,
    core_ctx: Ref<'_, CoreContext>,
    core_st: Ref<'_, StRef<CoreState>>,
) -> R<Result<bool, Obj<IoResult<Any>>>> {
    let res = lean_rt::calls::lcnf_decl_is_template_like(rt, 0, decl, core_ctx, core_st, Erased)?;
    match res.borrow().view() {
        EstOutView::Ok(ok) => Ok(Ok(ok.field0().erase().unbox() != 0)),
        EstOutView::Error(_) => Ok(Err(res.rethrow())),
    }
}

fn prescan_has_candidate<C: Core>(
    rt: &mut Rt<H<C>>,
    env_obj: &Obj<Any>,
    scc_names: &[Obj<Name>],
    code: Ref<'_, LcnfCode>,
) -> R<Option<bool>> {
    let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
    stack.push(code);
    let mut has_cand = false;
    while let Some(cur) = stack.pop() {
        match cur.view() {
            LcnfCodeView::Let(c) => {
                let d = c.decl();
                if let LcnfLetValueView::Const(cv) = d.value().view() {
                    if !cv.args().is_empty() {
                        let dn = cv.decl_name();
                        for s in scc_names {
                            if s.borrow().same(dn) || lean_rt::name::eq(s.borrow(), dn) {
                                return Ok(Some(true));
                            }
                        }
                        if !has_cand {
                            let Some(has_entry) =
                                env::compiler::has_spec_entry_in_env(rt, env_obj.borrow(), dn)?
                            else {
                                return Ok(None);
                            };
                            if has_entry {
                                let inst_red = lean_rt::calls::is_instance_reducible_core(
                                    rt,
                                    env_obj.clone(),
                                    dn.to_owned(),
                                )?;
                                if !inst_red {
                                    has_cand = true;
                                }
                            }
                        }
                    }
                }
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
            LcnfCodeView::Cases(c) => {
                for alt in c.cases().alts().iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => stack.push(a.code()),
                        LcnfAltView::Default(d) => stack.push(d.code()),
                        LcnfAltView::CtorAlt(a) => stack.push(a.code()),
                    }
                }
            }
            LcnfCodeView::Jmp(_) | LcnfCodeView::Return(_) | LcnfCodeView::Unreach(_) => {}
            _ => return Ok(None),
        }
    }
    Ok(Some(has_cand))
}

fn all_fvar_in_expr<C: Core, F: Fn(Ref<'_, FVarId>) -> bool>(
    rt: &mut Rt<H<C>>,
    e: Ref<'_, Expr>,
    pred: &F,
) -> R<bool> {
    if !terms::has_fvar(rt, e)? {
        return Ok(true);
    }
    let mut stack: SmallVec<[Obj<Expr>; 16]> = SmallVec::new();
    stack.push(e.to_owned());
    while let Some(cur) = stack.pop() {
        if !terms::has_fvar(rt, cur.borrow())? {
            continue;
        }
        match cur.borrow().view(rt)? {
            ExprView::Fvar(f) => {
                if !pred(f.fvar_id(rt)?) {
                    return Ok(false);
                }
            }
            ExprView::App(a) => {
                stack.push(a.arg(rt)?.to_owned());
                stack.push(a.fn_(rt)?.to_owned());
            }
            ExprView::Lam(l) => {
                stack.push(l.body(rt)?.to_owned());
                stack.push(l.binder_type(rt)?.to_owned());
            }
            ExprView::ForallE(f) => {
                stack.push(f.body(rt)?.to_owned());
                stack.push(f.binder_type(rt)?.to_owned());
            }
            ExprView::LetE(l) => {
                stack.push(l.body(rt)?.to_owned());
                stack.push(l.value(rt)?.to_owned());
                stack.push(l.type_(rt)?.to_owned());
            }
            ExprView::Mdata(m) => stack.push(m.expr(rt)?.to_owned()),
            ExprView::Proj(p) => stack.push(p.struct_(rt)?.to_owned()),
            _ => {}
        }
    }
    Ok(true)
}

fn all_fvar_in_arg<C: Core, F: Fn(Ref<'_, FVarId>) -> bool>(
    rt: &mut Rt<H<C>>,
    arg: Ref<'_, LcnfArg>,
    pred: &F,
) -> R<bool> {
    match arg.view() {
        LcnfArgView::Erased => Ok(true),
        LcnfArgView::Fvar(f) => Ok(pred(f.fvar_id())),
        LcnfArgView::Type(t) => all_fvar_in_expr(rt, t.expr(), pred),
    }
}

fn all_fvar_in_let_value<C: Core, F: Fn(Ref<'_, FVarId>) -> bool>(
    rt: &mut Rt<H<C>>,
    val: Ref<'_, LcnfLetValue>,
    pred: &F,
) -> R<bool> {
    match val.view() {
        LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => Ok(true),
        LcnfLetValueView::Proj(p) => Ok(pred(p.struct_())),
        LcnfLetValueView::Const(c) => {
            for a in c.args().iter() {
                if !all_fvar_in_arg(rt, a, pred)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        LcnfLetValueView::Fvar(f) => {
            if !pred(f.fvar_id()) {
                return Ok(false);
            }
            for a in f.args().iter() {
                if !all_fvar_in_arg(rt, a, pred)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn all_fvar_in_code<C: Core, F: Fn(Ref<'_, FVarId>) -> bool>(
    rt: &mut Rt<H<C>>,
    code: Ref<'_, LcnfCode>,
    pred: &F,
) -> R<bool> {
    let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
    stack.push(code);
    while let Some(cur) = stack.pop() {
        match cur.view() {
            LcnfCodeView::Let(c) => {
                let d = c.decl();
                if !all_fvar_in_expr(rt, d.type_(), pred)?
                    || !all_fvar_in_let_value(rt, d.value(), pred)?
                {
                    return Ok(false);
                }
                stack.push(c.k());
            }
            LcnfCodeView::Fun(c) => {
                let d = c.decl();
                if !all_fvar_in_expr(rt, d.type_(), pred)? {
                    return Ok(false);
                }
                for p in d.params().iter() {
                    if !all_fvar_in_expr(rt, p.type_(), pred)? {
                        return Ok(false);
                    }
                }
                stack.push(c.k());
                stack.push(d.value());
            }
            LcnfCodeView::Jp(c) => {
                let d = c.decl();
                if !all_fvar_in_expr(rt, d.type_(), pred)? {
                    return Ok(false);
                }
                for p in d.params().iter() {
                    if !all_fvar_in_expr(rt, p.type_(), pred)? {
                        return Ok(false);
                    }
                }
                stack.push(c.k());
                stack.push(d.value());
            }
            LcnfCodeView::Cases(c) => {
                let cases = c.cases();
                if !pred(cases.discr()) || !all_fvar_in_expr(rt, cases.result_type(), pred)? {
                    return Ok(false);
                }
                for alt in cases.alts().iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            for p in a.params().iter() {
                                if !all_fvar_in_expr(rt, p.type_(), pred)? {
                                    return Ok(false);
                                }
                            }
                            stack.push(a.code());
                        }
                        LcnfAltView::Default(d) => stack.push(d.code()),
                        LcnfAltView::CtorAlt(a) => stack.push(a.code()),
                    }
                }
            }
            LcnfCodeView::Jmp(j) => {
                if !pred(j.fvar_id()) {
                    return Ok(false);
                }
                for a in j.args().iter() {
                    if !all_fvar_in_arg(rt, a, pred)? {
                        return Ok(false);
                    }
                }
            }
            LcnfCodeView::Return(r) => {
                if !pred(r.fvar_id()) {
                    return Ok(false);
                }
            }
            LcnfCodeView::Unreach(u) => {
                if !all_fvar_in_expr(rt, u.type_(), pred)? {
                    return Ok(false);
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

#[derive(Clone, Copy)]
struct SpecializeFns {
    mk_key: u32,
    find_spec_cache: u32,
    cache_spec: u32,
    mk_spec_decl: u32,
    save_base: u32,
    eta_expand: u32,
    decl_simp: u32,
    update_local_spec: u32,
    loop_fn: u32,
}

impl SpecializeFns {
    fn resolve<C: Core>(rt: &Rt<H<C>>) -> Option<Self> {
        let lookup = |name: &str, arity: usize| -> Option<u32> {
            let id = rt.find_str(name)?;
            (rt.arity(id) == Some(arity)).then_some(id)
        };
        let lookup_priv = |priv_name: &str, pub_name: &str, arity: usize| -> Option<u32> {
            lookup(priv_name, arity).or_else(|| lookup(pub_name, arity))
        };
        Some(Self {
            mk_key: lookup_priv(
                "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.mkKey",
                "Lean.Compiler.LCNF.Specialize.mkKey",
                8,
            )?,
            find_spec_cache: lookup("Lean.Compiler.LCNF.Specialize.findSpecCache?", 4)?,
            cache_spec: lookup("Lean.Compiler.LCNF.Specialize.cacheSpec", 5)?,
            mk_spec_decl: lookup_priv(
                "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.mkSpecDecl",
                "Lean.Compiler.LCNF.Specialize.mkSpecDecl",
                13,
            )?,
            save_base: lookup("Lean.Compiler.LCNF.Decl.saveBase", 4)?,
            eta_expand: lookup("Lean.Compiler.LCNF.Decl.etaExpand", 6)?,
            decl_simp: lookup("Lean.Compiler.LCNF.Decl.simp", 7)?,
            update_local_spec: lookup_priv(
                "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.updateLocalSpecParamInfo",
                "Lean.Compiler.LCNF.Specialize.updateLocalSpecParamInfo",
                7,
            )?,
            loop_fn: lookup_priv(
                "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.loop",
                "Lean.Compiler.LCNF.Specialize.loop",
                8,
            )?,
        })
    }
}

/// Rust port of `Lean.Compiler.LCNF.Closure` + `Specialize.Collector.collect`.
struct Collector<'a> {
    overlay: &'a PureOverlay,
    scope: &'a FVarMap<()>,
    ground: &'a FVarMap<()>,
    under_applied: &'a FVarMap<()>,
    visited: FVarMap<()>,
    params: Vec<Obj<LcnfParam>>,
    decls: Vec<Obj<LcnfCodeDecl>>,
}

impl<'a> Collector<'a> {
    fn new(runner: &'a SpecializeRunner<'_>) -> Self {
        Self {
            overlay: &runner.overlay,
            scope: &runner.scope,
            ground: &runner.ground,
            under_applied: &runner.under_applied,
            visited: FVarMap::new(),
            params: Vec::new(),
            decls: Vec::new(),
        }
    }

    #[inline]
    fn should_abstract(&self, fv: Ref<'_, FVarId>) -> bool {
        self.overlay.find_fun(fv).is_none()
            && self.under_applied.get(fv).is_none()
            && self.ground.get(fv).is_none()
    }

    fn collect_type<C: Core>(&mut self, rt: &mut Rt<H<C>>, ty: Ref<'_, Expr>) -> R<bool> {
        if !terms::has_fvar(rt, ty)? {
            return Ok(true);
        }
        // Match `Expr.forEachWhere Expr.isFVar` left-to-right pre-order with DAG memoization.
        let mut seen: FxHashSet<ObjId> = FxHashSet::default();
        let mut stack: SmallVec<[Obj<Expr>; 16]> = SmallVec::new();
        stack.push(ty.to_owned());
        while let Some(cur) = stack.pop() {
            if !terms::has_fvar(rt, cur.borrow())? {
                continue;
            }
            if !seen.insert(cur.borrow().id()) {
                continue;
            }
            match cur.borrow().view(rt)? {
                ExprView::Fvar(f) => {
                    let fv = f.fvar_id(rt)?.to_owned();
                    if !self.collect_fvar(rt, fv.borrow())? {
                        return Ok(false);
                    }
                }
                ExprView::ForallE(f) => {
                    stack.push(f.body(rt)?.to_owned());
                    stack.push(f.binder_type(rt)?.to_owned());
                }
                ExprView::Lam(l) => {
                    stack.push(l.body(rt)?.to_owned());
                    stack.push(l.binder_type(rt)?.to_owned());
                }
                ExprView::LetE(l) => {
                    stack.push(l.body(rt)?.to_owned());
                    stack.push(l.value(rt)?.to_owned());
                    stack.push(l.type_(rt)?.to_owned());
                }
                ExprView::App(a) => {
                    stack.push(a.arg(rt)?.to_owned());
                    stack.push(a.fn_(rt)?.to_owned());
                }
                ExprView::Mdata(m) => stack.push(m.expr(rt)?.to_owned()),
                ExprView::Proj(p) => stack.push(p.struct_(rt)?.to_owned()),
                _ => {}
            }
        }
        Ok(true)
    }

    fn collect_params<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        params: Ref<'_, Array<LcnfParam>>,
    ) -> R<bool> {
        for p in params.iter() {
            if !self.collect_type(rt, p.type_())? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn collect_arg<C: Core>(&mut self, rt: &mut Rt<H<C>>, arg: Ref<'_, LcnfArg>) -> R<bool> {
        match arg.view() {
            LcnfArgView::Erased => Ok(true),
            LcnfArgView::Type(t) => self.collect_type(rt, t.expr()),
            LcnfArgView::Fvar(f) => self.collect_fvar(rt, f.fvar_id()),
        }
    }

    fn collect_let_value<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        val: Ref<'_, LcnfLetValue>,
    ) -> R<bool> {
        match val.view() {
            LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => Ok(true),
            LcnfLetValueView::Proj(p) => self.collect_fvar(rt, p.struct_()),
            LcnfLetValueView::Const(c) => {
                for a in c.args().iter() {
                    if !self.collect_arg(rt, a)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            LcnfLetValueView::Fvar(f) => {
                if !self.collect_fvar(rt, f.fvar_id())? {
                    return Ok(false);
                }
                for a in f.args().iter() {
                    if !self.collect_arg(rt, a)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn collect_fun_decl<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl: Ref<'_, LcnfFunDecl>,
    ) -> R<bool> {
        if !self.collect_type(rt, decl.type_())? {
            return Ok(false);
        }
        if !self.collect_params(rt, decl.params())? {
            return Ok(false);
        }
        self.collect_code(rt, decl.value())
    }

    fn collect_code<C: Core>(&mut self, rt: &mut Rt<H<C>>, code: Ref<'_, LcnfCode>) -> R<bool> {
        let mut cur = code;
        loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    let d = c.decl();
                    if !self.collect_type(rt, d.type_())? {
                        return Ok(false);
                    }
                    if !self.collect_let_value(rt, d.value())? {
                        return Ok(false);
                    }
                    cur = c.k();
                }
                LcnfCodeView::Fun(c) => {
                    if !self.collect_fun_decl(rt, c.decl())? {
                        return Ok(false);
                    }
                    cur = c.k();
                }
                LcnfCodeView::Jp(c) => {
                    if !self.collect_fun_decl(rt, c.decl())? {
                        return Ok(false);
                    }
                    cur = c.k();
                }
                LcnfCodeView::Cases(c) => {
                    let cases = c.cases();
                    if !self.collect_type(rt, cases.result_type())? {
                        return Ok(false);
                    }
                    if !self.collect_fvar(rt, cases.discr())? {
                        return Ok(false);
                    }
                    for alt in cases.alts().iter() {
                        match alt.view() {
                            LcnfAltView::Default(d) => {
                                if !self.collect_code(rt, d.code())? {
                                    return Ok(false);
                                }
                            }
                            LcnfAltView::Alt(a) => {
                                if !self.collect_params(rt, a.params())? {
                                    return Ok(false);
                                }
                                if !self.collect_code(rt, a.code())? {
                                    return Ok(false);
                                }
                            }
                            LcnfAltView::CtorAlt(_) => return Ok(false),
                        }
                    }
                    return Ok(true);
                }
                LcnfCodeView::Jmp(j) => {
                    // Matches `Closure.lean:112`: `.jmp _ args => args.forM collectArg`
                    for a in j.args().iter() {
                        if !self.collect_arg(rt, a)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                LcnfCodeView::Unreach(u) => return self.collect_type(rt, u.type_()),
                LcnfCodeView::Return(r) => return self.collect_fvar(rt, r.fvar_id()),
                _ => return Ok(false),
            }
        }
    }

    fn collect_fvar<C: Core>(&mut self, rt: &mut Rt<H<C>>, fv: Ref<'_, FVarId>) -> R<bool> {
        if self.visited.get(fv).is_some() {
            return Ok(true);
        }
        self.visited.insert(fv.to_owned(), ());
        if self.scope.get(fv).is_none() {
            return Ok(true);
        }
        if let Some(fun_decl) = self.overlay.find_fun(fv) {
            let fun_decl = fun_decl.to_owned();
            if self.should_abstract(fun_decl.borrow().fvar_id()) {
                let d = fun_decl.borrow();
                self.params.push(Obj::<LcnfParam>::new(
                    d.fvar_id().to_owned(),
                    d.binder_name().to_owned(),
                    d.type_().to_owned(),
                    false,
                ));
            } else {
                if !self.collect_fun_decl(rt, fun_decl.borrow())? {
                    return Ok(false);
                }
                self.decls.push(Obj::<LcnfCodeDecl>::fun(fun_decl));
            }
            return Ok(true);
        }
        if let Some(param) = self.overlay.find_param(fv) {
            let param = param.to_owned();
            if !self.collect_type(rt, param.borrow().type_())? {
                return Ok(false);
            }
            self.params.push(param);
            return Ok(true);
        }
        if let Some(let_decl) = self.overlay.find_let(fv) {
            let let_decl = let_decl.to_owned();
            if !self.collect_type(rt, let_decl.borrow().type_())? {
                return Ok(false);
            }
            if self.should_abstract(let_decl.borrow().fvar_id()) {
                let d = let_decl.borrow();
                self.params.push(Obj::<LcnfParam>::new(
                    d.fvar_id().to_owned(),
                    d.binder_name().to_owned(),
                    d.type_().to_owned(),
                    false,
                ));
            } else {
                if !self.collect_let_value(rt, let_decl.borrow().value())? {
                    return Ok(false);
                }
                self.decls.push(Obj::<LcnfCodeDecl>::let_(let_decl));
            }
            return Ok(true);
        }
        Ok(false)
    }

    fn run<C: Core>(
        mut self,
        rt: &mut Rt<H<C>>,
        params_info: Ref<'_, Array<LcnfSpecParamInfo>>,
        args: Ref<'_, Array<LcnfArg>>,
    ) -> R<Option<(Vec<Option<Obj<LcnfArg>>>, Vec<Obj<LcnfParam>>, Vec<Obj<LcnfCodeDecl>>)>> {
        let n = params_info.len().min(args.len());
        let mut arg_mask: Vec<Option<Obj<LcnfArg>>> = Vec::with_capacity(n);
        for i in 0..n {
            let info = params_info.get(i).unwrap();
            let arg = args.get(i).unwrap();
            match info.view() {
                LcnfSpecParamInfoView::Other => {
                    arg_mask.push(None);
                }
                LcnfSpecParamInfoView::FixedNeutral
                | LcnfSpecParamInfoView::User
                | LcnfSpecParamInfoView::FixedInst(_)
                | LcnfSpecParamInfoView::FixedHO => {
                    arg_mask.push(Some(arg.to_owned()));
                    if !self.collect_arg(rt, arg)? {
                        return Ok(None);
                    }
                }
            }
        }
        // Matches `Closure.run`: exclude any decl whose fvarId was abstracted into `params`.
        let mut param_fvars: FVarMap<()> = FVarMap::new();
        for p in &self.params {
            param_fvars.insert(p.borrow().fvar_id().to_owned(), ());
        }
        let filtered_decls = if param_fvars.is_empty() {
            self.decls
        } else {
            self.decls
                .into_iter()
                .filter(|d| {
                    let fv = match d.borrow().view() {
                        LcnfCodeDeclView::Let(l) => l.decl().fvar_id(),
                        LcnfCodeDeclView::Fun(f) => f.decl().fvar_id(),
                        LcnfCodeDeclView::Jp(j) => j.decl().fvar_id(),
                        _ => return true,
                    };
                    param_fvars.get(fv).is_none()
                })
                .collect()
        };
        Ok(Some((arg_mask, self.params, filtered_decls)))
    }
}

// ---------------------------------------------------------------------------
// Native `Specialize.mkKey`: `expandCodeDecls` + `ToExpr` + `Meta.transform`
// (headBeta + usedLetOnly) + `normLevelParams`, entirely in native `Store`.
// ---------------------------------------------------------------------------

/// Base ID for temporary synthetic FVars used only inside `KeyTransform`.
/// `mk_key_native` verifies `!st.has_fvar(key)` before running `KeyTransform` and
/// abstracts every synthetic FVar back into a `BVar` before returning, so these IDs
/// cannot collide with real FVars and never escape into the returned key.
const MK_KEY_SYNTH_FVAR_BASE: u32 = 0x8000_0000;

/// Resolve a Lean `FVarId` to its primary native `u32` ID, registering an undeclared FVar if needed.
/// Returns `Ok(None)` if conversion unexpectedly yields a non-`FVar` expression so the caller falls
/// back to Lean IR.
fn lean_fvar_to_native_id<C: Core>(rt: &mut Rt<H<C>>, fv: Ref<'_, FVarId>) -> R<Option<u32>> {
    if let Some(&id) = rt.host.hs.fvar_of.get(&NameRef(fv)) {
        return Ok(Some(id));
    }
    let fv_obj = terms::constructors::mk_fvar(fv.to_owned());
    let e = handles::to_expr(&mut rt.host, fv_obj.borrow().erase())?;
    match rt.elab().m.st().get(e) {
        NativeE::FVar(id) => Ok(Some(id)),
        _ => Ok(None),
    }
}

/// Primary native `u32` ID plus any alternate IDs (`fvar_alts`) mapped to the same Lean `FVarId`.
fn lean_fvar_group<C: Core>(rt: &mut Rt<H<C>>, fv: Ref<'_, FVarId>) -> R<Option<SmallVec<[u32; 2]>>> {
    let Some(primary) = lean_fvar_to_native_id(rt, fv)? else {
        return Ok(None);
    };
    let mut group: SmallVec<[u32; 2]> = SmallVec::new();
    group.push(primary);
    if let Some(alts) = rt.host.hs.fvar_alts_of(fv) {
        for &a in alts {
            if a != primary {
                group.push(a);
            }
        }
    }
    Ok(Some(group))
}

fn lit_value_to_native<C: Core>(rt: &mut Rt<H<C>>, lit: Ref<'_, LcnfLitValue>) -> R<NativeExpr> {
    let st = rt.elab().m.st();
    match lit.view() {
        LcnfLitValueView::Nat(n) => {
            if let Some(u) = n.val().to_machine::<u64>() {
                Ok(st.nat_lit(u))
            } else {
                let big = n.val().big().into_parts().1;
                let idx = st.ex.bignats.intern(big);
                Ok(st.mk(NativeE::BigNat(idx)))
            }
        }
        LcnfLitValueView::Str(s) => {
            let text = std::str::from_utf8(s.val().bytes()).map_err(|e| Trap(e.to_string()))?;
            let idx = st.ex.strs.intern(text.into());
            Ok(st.mk(NativeE::Str(idx)))
        }
        LcnfLitValueView::Uint8(x) => {
            let fn_name = st.names.of("UInt8.ofNat");
            let c = st.cnst(fn_name, &[]);
            let v = st.nat_lit(x.val() as u64);
            Ok(st.app(c, v))
        }
        LcnfLitValueView::Uint16(x) => {
            let fn_name = st.names.of("UInt16.ofNat");
            let c = st.cnst(fn_name, &[]);
            let v = st.nat_lit(x.val() as u64);
            Ok(st.app(c, v))
        }
        LcnfLitValueView::Uint32(x) => {
            let fn_name = st.names.of("UInt32.ofNat");
            let c = st.cnst(fn_name, &[]);
            let v = st.nat_lit(x.val() as u64);
            Ok(st.app(c, v))
        }
        LcnfLitValueView::Uint64(x) => {
            let fn_name = st.names.of("UInt64.ofNat");
            let c = st.cnst(fn_name, &[]);
            let v = st.nat_lit(x.val());
            Ok(st.app(c, v))
        }
        LcnfLitValueView::Usize(x) => {
            let fn_name = st.names.of("USize.ofNat");
            let c = st.cnst(fn_name, &[]);
            let v = st.nat_lit(x.val());
            Ok(st.app(c, v))
        }
    }
}

fn arg_to_native<C: Core>(rt: &mut Rt<H<C>>, arg: Ref<'_, LcnfArg>) -> R<Option<NativeExpr>> {
    match arg.view() {
        LcnfArgView::Erased => {
            let st = rt.elab().m.st();
            let n = st.names.of("lcErased");
            Ok(Some(st.cnst(n, &[])))
        }
        LcnfArgView::Fvar(f) => {
            let Some(id) = lean_fvar_to_native_id(rt, f.fvar_id())? else {
                return Ok(None);
            };
            Ok(Some(rt.elab().m.st().fvar(id)))
        }
        LcnfArgView::Type(t) => Ok(Some(handles::to_expr(&mut rt.host, t.expr().erase())?)),
    }
}

fn let_value_to_native<C: Core>(rt: &mut Rt<H<C>>, v: Ref<'_, LcnfLetValue>) -> R<Option<NativeExpr>> {
    match v.view() {
        LcnfLetValueView::Lit(l) => Ok(Some(lit_value_to_native(rt, l.value())?)),
        LcnfLetValueView::Erased => {
            let st = rt.elab().m.st();
            let n = st.names.of("lcErased");
            Ok(Some(st.cnst(n, &[])))
        }
        LcnfLetValueView::Proj(p) => {
            let Some(struct_id) = lean_fvar_to_native_id(rt, p.struct_())? else {
                return Ok(None);
            };
            let tn = syntax::native_name_ref(&mut rt.host, p.type_name());
            let idx = if let Some(u) = p.idx().to_machine::<u32>() {
                crate::expr::ProjIndex::Small(u)
            } else {
                let big = p.idx().big().into_parts().1;
                rt.elab().m.st().ex.proj_index(big)
            };
            let st = rt.elab().m.st();
            let fv = st.fvar(struct_id);
            Ok(Some(st.mk(NativeE::Proj(tn, idx, fv))))
        }
        LcnfLetValueView::Const(c) => {
            let mut us: SmallVec<[NativeLevel; 4]> = SmallVec::new();
            for u in c.us().iter() {
                us.push(handles::to_level(&mut rt.host, u.erase())?);
            }
            let mut args: SmallVec<[NativeExpr; 8]> = SmallVec::with_capacity(c.args().len());
            for a in c.args().iter() {
                let Some(na) = arg_to_native(rt, a)? else {
                    return Ok(None);
                };
                args.push(na);
            }
            let dn = syntax::native_name_ref(&mut rt.host, c.decl_name());
            let st = rt.elab().m.st();
            let head = st.cnst(dn, &us);
            Ok(Some(st.apps(head, &args)))
        }
        LcnfLetValueView::Fvar(f) => {
            let Some(id) = lean_fvar_to_native_id(rt, f.fvar_id())? else {
                return Ok(None);
            };
            let mut args: SmallVec<[NativeExpr; 8]> = SmallVec::with_capacity(f.args().len());
            for a in f.args().iter() {
                let Some(na) = arg_to_native(rt, a)? else {
                    return Ok(None);
                };
                args.push(na);
            }
            let st = rt.elab().m.st();
            let head = st.fvar(id);
            Ok(Some(st.apps(head, &args)))
        }
        _ => Ok(None),
    }
}

/// Port of `Lean.Compiler.LCNF.ToExpr.Expr.abstract'` operating on native `Store` expressions.
fn to_expr_abstract_native(
    st: &mut Store,
    offset: u32,
    level_map: &FxHashMap<u32, u32>,
    e: NativeExpr,
) -> NativeExpr {
    if !st.has_fvar(e) || level_map.is_empty() {
        return e;
    }
    fn go(
        st: &mut Store,
        o: u32,
        m: &FxHashMap<u32, u32>,
        memo: &mut FxHashMap<(NativeExpr, u32), NativeExpr>,
        e: NativeExpr,
    ) -> NativeExpr {
        if !st.has_fvar(e) {
            return e;
        }
        if let Some(&cached) = memo.get(&(e, o)) {
            return cached;
        }
        let res = match st.get(e) {
            NativeE::FVar(id) => match m.get(&id) {
                Some(&lvl) => st.bvar(o.saturating_sub(lvl).saturating_sub(1)),
                None => e,
            },
            NativeE::App(f, a) => {
                let nf = go(st, o, m, memo, f);
                let na = go(st, o, m, memo, a);
                if nf == f && na == a { e } else { st.app(nf, na) }
            }
            NativeE::MData(kv, b) => {
                let nb = go(st, o, m, memo, b);
                if nb == b { e } else { st.mk(NativeE::MData(kv, nb)) }
            }
            NativeE::Proj(tn, idx, b) => {
                let nb = go(st, o, m, memo, b);
                if nb == b { e } else { st.mk(NativeE::Proj(tn, idx, nb)) }
            }
            NativeE::Pi(n, bi, d, b) => {
                let nd = go(st, o, m, memo, d);
                let nb = go(st, o + 1, m, memo, b);
                if nd == d && nb == b { e } else { st.pi(n, bi, nd, nb) }
            }
            NativeE::Lam(n, bi, d, b) => {
                let nd = go(st, o, m, memo, d);
                let nb = go(st, o + 1, m, memo, b);
                if nd == d && nb == b { e } else { st.lam(n, bi, nd, nb) }
            }
            NativeE::Let(n, t, v, b, nd) => {
                let nt = go(st, o, m, memo, t);
                let nv = go(st, o, m, memo, v);
                let nb = go(st, o + 1, m, memo, b);
                if nt == t && nv == v && nb == b { e } else { st.mk(NativeE::Let(n, nt, nv, nb, nd)) }
            }
            _ => e,
        };
        memo.insert((e, o), res);
        res
    }
    let mut memo = FxHashMap::default();
    go(st, offset, level_map, &mut memo, e)
}

fn to_expr_register_fvar<C: Core>(
    rt: &mut Rt<H<C>>,
    fv: Ref<'_, FVarId>,
    level: u32,
    level_map: &mut FxHashMap<u32, u32>,
) -> R<bool> {
    let Some(group) = lean_fvar_group(rt, fv)? else {
        return Ok(false);
    };
    for id in group {
        level_map.insert(id, level);
    }
    Ok(true)
}

fn to_expr_mk_lambda_params<C: Core>(
    rt: &mut Rt<H<C>>,
    params: Ref<'_, Array<LcnfParam>>,
    mut offset: u32,
    level_map: &FxHashMap<u32, u32>,
    mut body: NativeExpr,
) -> R<NativeExpr> {
    for i in (0..params.len()).rev() {
        let p = params.get(i).unwrap();
        let ty = handles::to_expr(&mut rt.host, p.type_().erase())?;
        let bn = syntax::native_name_ref(&mut rt.host, p.binder_name());
        let st = rt.elab().m.st();
        let dom = to_expr_abstract_native(st, offset.saturating_sub(1), level_map, ty);
        body = st.lam(bn, BI::Default, dom, body);
        offset = offset.saturating_sub(1);
    }
    Ok(body)
}

fn fun_decl_to_expr_m_native<C: Core>(
    rt: &mut Rt<H<C>>,
    decl: Ref<'_, LcnfFunDecl>,
    offset: u32,
    level_map: &mut FxHashMap<u32, u32>,
) -> R<Option<NativeExpr>> {
    let params = decl.params();
    let mut cur_offset = offset;
    for p in params.iter() {
        if !to_expr_register_fvar(rt, p.fvar_id(), cur_offset, level_map)? {
            return Ok(None);
        }
        cur_offset += 1;
    }
    let Some(body) = code_to_expr_m_native(rt, decl.value(), cur_offset, level_map)? else {
        return Ok(None);
    };
    Ok(Some(to_expr_mk_lambda_params(rt, params, cur_offset, level_map, body)?))
}

fn code_to_expr_m_native<C: Core>(
    rt: &mut Rt<H<C>>,
    code: Ref<'_, LcnfCode>,
    offset: u32,
    level_map: &mut FxHashMap<u32, u32>,
) -> R<Option<NativeExpr>> {
    match code.view() {
        LcnfCodeView::Let(c) => {
            let decl = c.decl();
            let ty_raw = handles::to_expr(&mut rt.host, decl.type_().erase())?;
            let Some(val_raw) = let_value_to_native(rt, decl.value())? else {
                return Ok(None);
            };
            let bn = syntax::native_name_ref(&mut rt.host, decl.binder_name());
            let (ty, val) = {
                let st = rt.elab().m.st();
                let ty = to_expr_abstract_native(st, offset, level_map, ty_raw);
                let val = to_expr_abstract_native(st, offset, level_map, val_raw);
                (ty, val)
            };
            if !to_expr_register_fvar(rt, decl.fvar_id(), offset, level_map)? {
                return Ok(None);
            }
            let Some(body) = code_to_expr_m_native(rt, c.k(), offset + 1, level_map)? else {
                return Ok(None);
            };
            Ok(Some(rt.elab().m.st().mk(NativeE::Let(bn, ty, val, body, true))))
        }
        LcnfCodeView::Fun(c) => {
            let decl = c.decl();
            let ty_raw = handles::to_expr(&mut rt.host, decl.type_().erase())?;
            let bn = syntax::native_name_ref(&mut rt.host, decl.binder_name());
            let ty = to_expr_abstract_native(rt.elab().m.st(), offset, level_map, ty_raw);
            let Some(val) = fun_decl_to_expr_m_native(rt, decl, offset, level_map)? else {
                return Ok(None);
            };
            if !to_expr_register_fvar(rt, decl.fvar_id(), offset, level_map)? {
                return Ok(None);
            }
            let Some(body) = code_to_expr_m_native(rt, c.k(), offset + 1, level_map)? else {
                return Ok(None);
            };
            Ok(Some(rt.elab().m.st().mk(NativeE::Let(bn, ty, val, body, true))))
        }
        LcnfCodeView::Jp(c) => {
            let decl = c.decl();
            let ty_raw = handles::to_expr(&mut rt.host, decl.type_().erase())?;
            let bn = syntax::native_name_ref(&mut rt.host, decl.binder_name());
            let ty = to_expr_abstract_native(rt.elab().m.st(), offset, level_map, ty_raw);
            let Some(val) = fun_decl_to_expr_m_native(rt, decl, offset, level_map)? else {
                return Ok(None);
            };
            if !to_expr_register_fvar(rt, decl.fvar_id(), offset, level_map)? {
                return Ok(None);
            }
            let Some(body) = code_to_expr_m_native(rt, c.k(), offset + 1, level_map)? else {
                return Ok(None);
            };
            Ok(Some(rt.elab().m.st().mk(NativeE::Let(bn, ty, val, body, true))))
        }
        LcnfCodeView::Return(r) => {
            let Some(id) = lean_fvar_to_native_id(rt, r.fvar_id())? else {
                return Ok(None);
            };
            let st = rt.elab().m.st();
            Ok(Some(match level_map.get(&id) {
                Some(&lvl) => st.bvar(offset.saturating_sub(lvl).saturating_sub(1)),
                None => st.fvar(id),
            }))
        }
        LcnfCodeView::Jmp(j) => {
            let Some(id) = lean_fvar_to_native_id(rt, j.fvar_id())? else {
                return Ok(None);
            };
            let mut args: SmallVec<[NativeExpr; 8]> = SmallVec::with_capacity(j.args().len());
            for a in j.args().iter() {
                let Some(raw) = arg_to_native(rt, a)? else {
                    return Ok(None);
                };
                args.push(to_expr_abstract_native(rt.elab().m.st(), offset, level_map, raw));
            }
            let st = rt.elab().m.st();
            let head = match level_map.get(&id) {
                Some(&lvl) => st.bvar(offset.saturating_sub(lvl).saturating_sub(1)),
                None => st.fvar(id),
            };
            Ok(Some(st.apps(head, &args)))
        }
        LcnfCodeView::Unreach(u) => {
            let ty_raw = handles::to_expr(&mut rt.host, u.type_().erase())?;
            let st = rt.elab().m.st();
            let ty = to_expr_abstract_native(st, offset, level_map, ty_raw);
            let n = st.names.of("lcUnreachable");
            let c = st.cnst(n, &[]);
            Ok(Some(st.app(c, ty)))
        }
        LcnfCodeView::Cases(c) => {
            let cs = c.cases();
            // Stock evaluates `c.alts.mapM` before `← c.discr.toExprM` (so any state updates from
            // alternatives precede reading `level_map` for `c.discr`).
            let mut alt_exprs: SmallVec<[NativeExpr; 8]> = SmallVec::with_capacity(cs.alts().len());
            for alt in cs.alts().iter() {
                match alt.view() {
                    LcnfAltView::Alt(a) => {
                        let ps = a.params();
                        let mut cur_offset = offset;
                        for p in ps.iter() {
                            if !to_expr_register_fvar(rt, p.fvar_id(), cur_offset, level_map)? {
                                return Ok(None);
                            }
                            cur_offset += 1;
                        }
                        let Some(k_e) = code_to_expr_m_native(rt, a.code(), cur_offset, level_map)? else {
                            return Ok(None);
                        };
                        let body = to_expr_mk_lambda_params(rt, ps, cur_offset, level_map, k_e)?;
                        let cn = syntax::native_name_ref(&mut rt.host, a.ctor_name());
                        let st = rt.elab().m.st();
                        let c_expr = st.cnst(cn, &[]);
                        alt_exprs.push(st.app(c_expr, body));
                    }
                    LcnfAltView::Default(a) => {
                        let Some(k_e) = code_to_expr_m_native(rt, a.code(), offset, level_map)? else {
                            return Ok(None);
                        };
                        alt_exprs.push(k_e);
                    }
                    LcnfAltView::CtorAlt(_) => return Ok(None),
                }
            }
            let Some(discr_id) = lean_fvar_to_native_id(rt, cs.discr())? else {
                return Ok(None);
            };
            let st = rt.elab().m.st();
            let discr_e = match level_map.get(&discr_id) {
                Some(&lvl) => st.bvar(offset.saturating_sub(lvl).saturating_sub(1)),
                None => st.fvar(discr_id),
            };
            let cases_name = st.names.of("cases");
            let head = st.cnst(cases_name, &[]);
            let head = st.app(head, discr_e);
            Ok(Some(st.apps(head, &alt_exprs)))
        }
        _ => Ok(None),
    }
}

/// Abstract `xs[0..count]` (matching Lean's `Expr.abstractRange`, which searches from the end so
/// the last matching index wins), supporting `fvar_alts` groups when present.
fn abstract_fvar_groups(
    st: &mut Store,
    e: NativeExpr,
    groups: &[SmallVec<[u32; 2]>],
    primary: &[u32],
    any_alts: bool,
) -> NativeExpr {
    if !st.has_fvar(e) || primary.is_empty() {
        return e;
    }
    if !any_alts {
        return st.abstract_fvars(e, primary);
    }
    let mut level_map: FxHashMap<u32, u32> = FxHashMap::default();
    for (j, grp) in groups.iter().enumerate() {
        for &id in grp {
            level_map.insert(id, j as u32);
        }
    }
    to_expr_abstract_native(st, primary.len() as u32, &level_map, e)
}

/// Exact native port of `Meta.MetaM.run' <| Meta.transform (usedLetOnly := true) key pre`
/// where `pre e := if e.isHeadBetaTarget then return .visit e.headBeta else return .continue`.
struct KeyTransform<'a> {
    st: &'a mut Store,
    cache: FxHashMap<NativeExpr, NativeExpr>,
    next_synth: u32,
    ngen_bumps: u64,
    rec_depth: u64,
    max_rec_depth: u64,
}

impl<'a> KeyTransform<'a> {
    fn visit(&mut self, e: NativeExpr) -> Result<NativeExpr, ()> {
        if let Some(&cached) = self.cache.get(&e) {
            return Ok(cached);
        }
        if self.max_rec_depth != 0 && self.rec_depth == self.max_rec_depth {
            return Err(());
        }
        self.rec_depth += 1;
        let res = self.visit_body(e);
        self.rec_depth -= 1;
        let res = res?;
        self.cache.insert(e, res);
        Ok(res)
    }

    fn visit_body(&mut self, e: NativeExpr) -> Result<NativeExpr, ()> {
        if self.st.is_head_beta_target(e) {
            let hb = self.st.head_beta(e);
            return self.visit(hb);
        }
        match self.st.get(e) {
            NativeE::Lam(..) => self.visit_lambda(e),
            NativeE::Pi(..) => self.visit_forall(e),
            NativeE::Let(..) => self.visit_let(e),
            NativeE::App(..) => {
                let (f, args) = self.st.app_args(e);
                let nf = self.visit(f)?;
                let mut changed = nf != f;
                let mut nargs: SmallVec<[NativeExpr; 8]> = SmallVec::with_capacity(args.len());
                for &a in &args {
                    let na = self.visit(a)?;
                    if na != a {
                        changed = true;
                    }
                    nargs.push(na);
                }
                Ok(if !changed { e } else { self.st.apps(nf, &nargs) })
            }
            NativeE::MData(kv, b) => {
                let nb = self.visit(b)?;
                Ok(if nb == b { e } else { self.st.mk(NativeE::MData(kv, nb)) })
            }
            NativeE::Proj(tn, idx, b) => {
                let nb = self.visit(b)?;
                Ok(if nb == b { e } else { self.st.mk(NativeE::Proj(tn, idx, nb)) })
            }
            _ => Ok(e),
        }
    }

    fn visit_lambda(&mut self, mut cur: NativeExpr) -> Result<NativeExpr, ()> {
        let mut binders: SmallVec<[(u32, NativeName, BI, NativeExpr); 8]> = SmallVec::new();
        let mut fvars: SmallVec<[NativeExpr; 8]> = SmallVec::new();
        while let NativeE::Lam(name, bi, d, b) = self.st.get(cur) {
            let d_inst = self.st.instantiate_rev(d, &fvars);
            let d_vis = self.visit(d_inst)?;
            let fv_id = MK_KEY_SYNTH_FVAR_BASE.checked_add(self.next_synth).ok_or(())?;
            self.next_synth += 1;
            self.ngen_bumps += 1;
            let fv_e = self.st.fvar(fv_id);
            binders.push((fv_id, name, bi, d_vis));
            fvars.push(fv_e);
            cur = b;
        }
        let body_inst = self.st.instantiate_rev(cur, &fvars);
        let mut r = self.visit(body_inst)?;
        let fv_ids: SmallVec<[u32; 8]> = binders.iter().map(|b| b.0).collect();
        r = self.st.abstract_fvars(r, &fv_ids);
        for i in (0..binders.len()).rev() {
            let (_, name, bi, d_ty) = binders[i];
            let t = self.st.head_beta(d_ty);
            let t = self.st.abstract_fvars(t, &fv_ids[..i]);
            r = self.st.lam(name, bi, t, r);
        }
        Ok(r)
    }

    fn visit_forall(&mut self, mut cur: NativeExpr) -> Result<NativeExpr, ()> {
        let mut binders: SmallVec<[(u32, NativeName, BI, NativeExpr); 8]> = SmallVec::new();
        let mut fvars: SmallVec<[NativeExpr; 8]> = SmallVec::new();
        while let NativeE::Pi(name, bi, d, b) = self.st.get(cur) {
            let d_inst = self.st.instantiate_rev(d, &fvars);
            let d_vis = self.visit(d_inst)?;
            let fv_id = MK_KEY_SYNTH_FVAR_BASE.checked_add(self.next_synth).ok_or(())?;
            self.next_synth += 1;
            self.ngen_bumps += 1;
            let fv_e = self.st.fvar(fv_id);
            binders.push((fv_id, name, bi, d_vis));
            fvars.push(fv_e);
            cur = b;
        }
        let body_inst = self.st.instantiate_rev(cur, &fvars);
        let mut r = self.visit(body_inst)?;
        let fv_ids: SmallVec<[u32; 8]> = binders.iter().map(|b| b.0).collect();
        r = self.st.abstract_fvars(r, &fv_ids);
        for i in (0..binders.len()).rev() {
            let (_, name, bi, d_ty) = binders[i];
            let t = self.st.head_beta(d_ty);
            let t = self.st.abstract_fvars(t, &fv_ids[..i]);
            r = self.st.pi(name, bi, t, r);
        }
        Ok(r)
    }

    fn visit_let(&mut self, mut cur: NativeExpr) -> Result<NativeExpr, ()> {
        let mut binders: SmallVec<[(u32, NativeName, NativeExpr, NativeExpr, bool); 8]> =
            SmallVec::new();
        let mut fvars: SmallVec<[NativeExpr; 8]> = SmallVec::new();
        while let NativeE::Let(name, t, v, b, nondep) = self.st.get(cur) {
            let t_inst = self.st.instantiate_rev(t, &fvars);
            let t_vis = self.visit(t_inst)?;
            let v_inst = self.st.instantiate_rev(v, &fvars);
            let v_vis = self.visit(v_inst)?;
            let fv_id = MK_KEY_SYNTH_FVAR_BASE.checked_add(self.next_synth).ok_or(())?;
            self.next_synth += 1;
            self.ngen_bumps += 1;
            let fv_e = self.st.fvar(fv_id);
            binders.push((fv_id, name, t_vis, v_vis, nondep));
            fvars.push(fv_e);
            cur = b;
        }
        let body_inst = self.st.instantiate_rev(cur, &fvars);
        let mut r = self.visit(body_inst)?;
        let fv_ids: SmallVec<[u32; 8]> = binders.iter().map(|b| b.0).collect();
        r = self.st.abstract_fvars(r, &fv_ids);
        let mut dropped: u32 = 0;
        for i in (0..binders.len()).rev() {
            if !self.st.has_loose_bvar(r, dropped) {
                dropped += 1;
                continue;
            }
            if dropped != 0 {
                r = self.st.lower_loose(r, dropped, dropped);
                dropped = 0;
            }
            let (_, name, t_vis, v_vis, nondep) = binders[i];
            let t_abs = self.st.abstract_fvars(t_vis, &fv_ids[..i]);
            let v_abs = self.st.abstract_fvars(v_vis, &fv_ids[..i]);
            r = self.st.mk(NativeE::Let(name, t_abs, v_abs, r, nondep));
        }
        if dropped != 0 {
            r = self.st.lower_loose(r, dropped, dropped);
        }
        Ok(r)
    }
}

/// Exact native port of `Lean.Compiler.LCNF.normLevelParams`.
struct NormLevelParams<'a> {
    st: &'a mut Store,
    next_idx: u64,
    map: FxHashMap<NativeName, NativeLevel>,
    param_names: SmallVec<[NativeName; 4]>,
    expr_memo: FxHashMap<NativeExpr, NativeExpr>,
}

impl<'a> NormLevelParams<'a> {
    fn norm_level(&mut self, u: NativeLevel) -> Option<NativeLevel> {
        if !self.st.lv.has_param(u) {
            return Some(u);
        }
        match self.st.lv.get(u) {
            LNode::Zero => Some(u),
            LNode::Succ(v) => {
                let nv = self.norm_level(v)?;
                Some(if nv == v { u } else { self.st.lv.succ(nv) })
            }
            LNode::Max(v, w) => {
                let nv = self.norm_level(v)?;
                let nw = self.norm_level(w)?;
                Some(self.st.lv.max(nv, nw))
            }
            LNode::IMax(v, w) => {
                let nv = self.norm_level(v)?;
                let nw = self.norm_level(w)?;
                Some(self.st.lv.imax(nv, nw))
            }
            LNode::MVar(_) => None,
            LNode::Param(n) => {
                if let Some(&mapped) = self.map.get(&n) {
                    return Some(mapped);
                }
                let idx = self.next_idx;
                self.next_idx += 1;
                let fresh_name = self.st.names.str(NativeName::ANON, &format!("u_{idx}"));
                let fresh_lvl = self.st.lv.param(fresh_name);
                self.map.insert(n, fresh_lvl);
                self.param_names.push(n);
                Some(fresh_lvl)
            }
        }
    }

    fn norm_expr(&mut self, e: NativeExpr) -> Option<NativeExpr> {
        if !self.st.ex.has_lparam(e) {
            return Some(e);
        }
        if let Some(&cached) = self.expr_memo.get(&e) {
            return Some(cached);
        }
        let res = match self.st.get(e) {
            NativeE::Const(n, us) => {
                let us_copy: SmallVec<[NativeLevel; 4]> = self.st.lv.list_get(us).into();
                let mut changed = false;
                let mut nus: SmallVec<[NativeLevel; 4]> = SmallVec::with_capacity(us_copy.len());
                for u in us_copy {
                    let nu = self.norm_level(u)?;
                    if nu != u {
                        changed = true;
                    }
                    nus.push(nu);
                }
                if !changed { e } else { self.st.cnst(n, &nus) }
            }
            NativeE::Sort(u) => {
                let nu = self.norm_level(u)?;
                if nu == u { e } else { self.st.sort(nu) }
            }
            NativeE::App(f, a) => {
                let nf = self.norm_expr(f)?;
                let na = self.norm_expr(a)?;
                if nf == f && na == a { e } else { self.st.app(nf, na) }
            }
            NativeE::Let(n, t, v, b, nd) => {
                let nt = self.norm_expr(t)?;
                let nv = self.norm_expr(v)?;
                let nb = self.norm_expr(b)?;
                if nt == t && nv == v && nb == b { e } else { self.st.mk(NativeE::Let(n, nt, nv, nb, nd)) }
            }
            NativeE::Pi(n, bi, d, b) => {
                let nd = self.norm_expr(d)?;
                let nb = self.norm_expr(b)?;
                if nd == d && nb == b { e } else { self.st.pi(n, bi, nd, nb) }
            }
            NativeE::Lam(n, bi, d, b) => {
                let nd = self.norm_expr(d)?;
                let nb = self.norm_expr(b)?;
                if nd == d && nb == b { e } else { self.st.lam(n, bi, nd, nb) }
            }
            NativeE::MData(kv, b) => {
                let nb = self.norm_expr(b)?;
                if nb == b { e } else { self.st.mk(NativeE::MData(kv, nb)) }
            }
            NativeE::Proj(tn, idx, b) => {
                let nb = self.norm_expr(b)?;
                if nb == b { e } else { self.st.mk(NativeE::Proj(tn, idx, nb)) }
            }
            NativeE::MVar(_) => return None,
            _ => e,
        };
        self.expr_memo.insert(e, res);
        Some(res)
    }
}

/// Native implementation of `Lean.Compiler.LCNF.Specialize.mkKey`.
/// Returns `Ok(Some((key, level_params_new, ngen_bumps)))`, or `Ok(None)` when the caller
/// should fall back to Lean IR `mkKey`.
fn mk_key_native<C: Core>(
    rt: &mut Rt<H<C>>,
    params: Ref<'_, Array<LcnfParam>>,
    decls: Ref<'_, Array<LcnfCodeDecl>>,
    body: Ref<'_, LcnfLetValue>,
    curr_rec_depth: u64,
    max_rec_depth: u64,
) -> R<Option<(Obj<Expr>, Obj<List<Name>>, u64)>> {
    // 1. `expandCodeDecls decls body`
    let decl_count = decls.len();
    let mut decl_groups: SmallVec<[SmallVec<[u32; 2]>; 8]> = SmallVec::with_capacity(decl_count);
    let mut decl_primary: SmallVec<[u32; 8]> = SmallVec::with_capacity(decl_count);
    let mut decl_values: SmallVec<[NativeExpr; 8]> = SmallVec::with_capacity(decl_count);
    let mut any_alts = false;
    for d in decls.iter() {
        let (fv, val) = match d.view() {
            LcnfCodeDeclView::Let(x) => {
                let ld = x.decl();
                let Some(v) = let_value_to_native(rt, ld.value())? else {
                    return Ok(None);
                };
                (ld.fvar_id(), v)
            }
            LcnfCodeDeclView::Fun(x) => {
                let fd = x.decl();
                let mut lm = FxHashMap::default();
                let Some(v) = fun_decl_to_expr_m_native(rt, fd, 0, &mut lm)? else {
                    return Ok(None);
                };
                (fd.fvar_id(), v)
            }
            LcnfCodeDeclView::Jp(x) => {
                let fd = x.decl();
                let mut lm = FxHashMap::default();
                let Some(v) = fun_decl_to_expr_m_native(rt, fd, 0, &mut lm)? else {
                    return Ok(None);
                };
                (fd.fvar_id(), v)
            }
            _ => return Ok(None),
        };
        let Some(grp) = lean_fvar_group(rt, fv)? else {
            return Ok(None);
        };
        if grp.len() > 1 {
            any_alts = true;
        }
        decl_primary.push(grp[0]);
        decl_groups.push(grp);
        decl_values.push(val);
    }
    let Some(body_raw) = let_value_to_native(rt, body)? else {
        return Ok(None);
    };
    let expanded_body = {
        let st = rt.elab().m.st();
        let mut subst: SmallVec<[NativeExpr; 8]> = SmallVec::with_capacity(decl_count);
        for i in 0..decl_count {
            let v = abstract_fvar_groups(st, decl_values[i], &decl_groups[..i], &decl_primary[..i], any_alts);
            let v = st.instantiate_rev(v, &subst);
            subst.push(v);
        }
        let b = abstract_fvar_groups(st, body_raw, &decl_groups, &decl_primary, any_alts);
        st.instantiate_rev(b, &subst)
    };

    // 2. `ToExpr.run (ToExpr.withParams params (ToExpr.mkLambdaM params (ToExpr.abstractM body)))`
    let mut param_map: FxHashMap<u32, u32> = FxHashMap::default();
    for (i, p) in params.iter().enumerate() {
        if !to_expr_register_fvar(rt, p.fvar_id(), i as u32, &mut param_map)? {
            return Ok(None);
        }
    }
    let param_offset = params.len() as u32;
    let abs_body = to_expr_abstract_native(rt.elab().m.st(), param_offset, &param_map, expanded_body);
    let key_pre = to_expr_mk_lambda_params(rt, params, param_offset, &param_map, abs_body)?;

    // 3. `Meta.MetaM.run' <| Meta.transform (usedLetOnly := true) key pre`
    // Bail to Lean if the key unexpectedly has FVars, MVars, or loose BVars (so stock's assertions/errors run).
    {
        let st = rt.elab().m.st();
        if st.has_fvar(key_pre) || st.has_mvar(key_pre) || !st.ex.closed(key_pre) {
            return Ok(None);
        }
    }
    let (key_transformed, ngen_bumps) = {
        let st = rt.elab().m.st();
        let mut tr = KeyTransform {
            st,
            cache: FxHashMap::default(),
            next_synth: 0,
            ngen_bumps: 0,
            rec_depth: curr_rec_depth,
            max_rec_depth,
        };
        let Ok(out) = tr.visit(key_pre) else {
            return Ok(None);
        };
        (out, tr.ngen_bumps)
    };

    // 4. `normLevelParams key`
    let (key_norm, param_names) = {
        let st = rt.elab().m.st();
        let mut norm = NormLevelParams {
            st,
            next_idx: 1,
            map: FxHashMap::default(),
            param_names: SmallVec::new(),
            expr_memo: FxHashMap::default(),
        };
        let Some(out) = norm.norm_expr(key_transformed) else {
            return Ok(None);
        };
        (out, norm.param_names)
    };

    let key_obj = boundary::lean_expr(&mut rt.host, key_norm);
    let lp_objs: SmallVec<[Obj<Name>; 4]> = param_names
        .into_iter()
        .map(|n| syntax::lean_name_owned(&mut rt.host, n))
        .collect();
    let level_params_new = Obj::<List<Name>>::list_of(lp_objs.into_iter());
    Ok(Some((key_obj, level_params_new, ngen_bumps)))
}

struct SpecializeRunner<'a> {
    fns: SpecializeFns,
    c_ctx: Ref<'a, LcnfCompilerContext>,
    c_st: Ref<'a, StRef<CompilerMState>>,
    core_ctx: Ref<'a, CoreContext>,
    core_st: Ref<'a, StRef<CoreState>>,
    overlay: PureOverlay,
    env_obj: Obj<Any>,
    processed_decls: Vec<Obj<LcnfDecl>>,
    working_decls: Vec<Obj<LcnfDecl>>,
    local_spec_param_info: NameMap<Obj<Array<LcnfSpecParamInfo>>>,
    parent_masks: NameMap<Obj<Array<Any>>>,
    spec_state_ref: Option<Obj<StRef<Any>>>,
    scope: FVarMap<()>,
    ground: FVarMap<()>,
    under_applied: FVarMap<()>,
    cur_decl_name: Obj<Name>,
    changed: bool,
}

impl<'a> SpecializeRunner<'a> {
    fn ensure_state_ref(&mut self) -> Obj<StRef<Any>> {
        if let Some(ref r) = self.spec_state_ref {
            return r.clone();
        }
        let init = mk_spec_state(
            Obj::array_of(std::iter::empty::<Obj<LcnfDecl>>()),
            Obj::array_of(std::iter::empty::<Obj<LcnfDecl>>()),
            empty_lean_hashmap(),
            empty_lean_hashmap(),
            false,
        );
        let r = Obj::<StRef<Any>>::unattached(init);
        self.spec_state_ref = Some(r.clone());
        r
    }

    fn sync_state_ref<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        include_parent_masks: bool,
    ) -> R<Obj<StRef<Any>>> {
        let r = self.ensure_state_ref();
        let existing_local_spec = r.borrow().with_value(rt, |st| st.field(2).to_owned());
        let parent_masks_obj = if include_parent_masks {
            build_lean_name_hashmap(&self.parent_masks)
        } else {
            empty_lean_hashmap()
        };
        let proc_arr = Obj::array_of(self.processed_decls.iter().cloned());
        let work_arr = Obj::array_of(self.working_decls.iter().cloned());
        let state = mk_spec_state(
            proc_arr,
            work_arr,
            existing_local_spec,
            parent_masks_obj,
            self.changed,
        );
        let _ = r.borrow().swap(rt, state)?;
        Ok(r)
    }

    fn read_local_spec_from_state_ref<C: Core>(
        &mut self,
        rt: &Rt<H<C>>,
        r: Ref<'_, StRef<Any>>,
    ) -> R<()> {
        let local_map_obj = r.with_value(rt, |st| st.field(2).to_owned());
        let local_map: Ref<'_, HashMapRaw<Name, Array<LcnfSpecParamInfo>>> =
            local_map_obj.borrow().downcast().map_err(Trap)?;
        self.local_spec_param_info.clear();
        for bkt in local_map.buckets().iter() {
            let mut list = bkt;
            while let AssocListView::Cons(c) = list.view() {
                self.local_spec_param_info
                    .insert(c.key().to_owned(), c.value().to_owned());
                list = c.tail();
            }
        }
        Ok(())
    }

    fn refresh_after_lean<C: Core>(&mut self, rt: &Rt<H<C>>) -> bool {
        self.env_obj = self.core_st.with_value(rt, |st| st.env().to_owned());
        self.overlay.reload(rt, self.c_st, self.core_st)
    }

    fn should_specialize<C: Core>(
        &self,
        rt: &mut Rt<H<C>>,
        params_info: Ref<'_, Array<LcnfSpecParamInfo>>,
        already_spec: bool,
        args: Ref<'_, Array<LcnfArg>>,
    ) -> R<bool> {
        let n = params_info.len().min(args.len());
        for i in 0..n {
            let info = params_info.get(i).unwrap();
            let arg = args.get(i).unwrap();
            match info.view() {
                LcnfSpecParamInfoView::Other | LcnfSpecParamInfoView::FixedNeutral => {}
                LcnfSpecParamInfoView::FixedInst(fi) => {
                    if !fi.weak()
                        && all_fvar_in_arg(rt, arg, &|fv| self.ground.get(fv).is_some())?
                    {
                        return Ok(true);
                    }
                }
                LcnfSpecParamInfoView::User => {
                    if all_fvar_in_arg(rt, arg, &|fv| self.ground.get(fv).is_some())? {
                        return Ok(true);
                    }
                }
                LcnfSpecParamInfoView::FixedHO => {
                    let ho_ok = if already_spec {
                        match arg.view() {
                            LcnfArgView::Fvar(f) => self.overlay.find_param(f.fvar_id()).is_none(),
                            LcnfArgView::Erased | LcnfArgView::Type(_) => false,
                        }
                    } else {
                        true
                    };
                    if ho_ok {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    fn specialize_app<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        val: Ref<'_, LcnfLetValue>,
    ) -> R<Result<Option<Obj<LcnfLetValue>>, Obj<IoResult<Any>>>> {
        let LcnfLetValueView::Const(c) = val.view() else {
            return Ok(Ok(None));
        };
        let args = c.args();
        if args.is_empty() {
            return Ok(Ok(None));
        }
        let dn = c.decl_name();
        // Check `localSpecParamInfo` first, then `specExtension` (matches `getSpecEntry?`).
        let (params_info_obj, already_spec) = if !self.local_spec_param_info.is_empty()
            && let Some(pi) = self.local_spec_param_info.get(dn)
        {
                (pi.clone(), true)
            } else {
                let Some(opt) =
                    env::compiler::lookup_spec_entry_in_env(rt, self.env_obj.borrow(), dn)?
                else {
                    return Err(Trap("lookup_spec_entry_in_env failed".into()));
                };
                let Some(entry) = opt.borrow().get() else {
                    return Ok(Ok(None));
                };
                (entry.params_info().to_owned(), entry.already_specialized())
            };
        if lean_rt::calls::is_instance_reducible_core(rt, self.env_obj.clone(), dn.to_owned())? {
            return Ok(Ok(None));
        }
        if !self.should_specialize(rt, params_info_obj.borrow(), already_spec, args)? {
            return Ok(Ok(None));
        }
        let Some(meta_opt) =
            env::compiler::lookup_decl_meta_in_env(rt, self.env_obj.borrow(), dn, 0)?
        else {
            return Err(Trap("lookup_decl_meta_in_env failed".into()));
        };
        if !meta_opt.is_some_and(|(_, has_code, _)| has_code) {
            return Ok(Ok(None));
        }

        // Actual specialization hit! Run `Collector.collect` in Rust.
        let Some((arg_mask_vec, params_vec, decls_vec)) =
            Collector::new(self).run(rt, params_info_obj.borrow(), args)?
        else {
            return Err(Trap("Specialize Collector.collect failed".into()));
        };

        let key_args: Vec<Obj<LcnfArg>> = arg_mask_vec.iter().filter_map(|x| x.clone()).collect();
        let key_body = Obj::<LcnfLetValue>::const_(
            dn.to_owned(),
            c.us().to_owned(),
            Obj::array_of(key_args.into_iter()),
        );
        let params_arr = Obj::array_of(params_vec.iter().cloned());
        let decls_arr = Obj::array_of(decls_vec.into_iter());

        // `argsNew := params.map (.fvar ·.fvarId) ++ getRemainingArgs paramsInfo args`
        let mut args_new_vec: Vec<Obj<LcnfArg>> =
            Vec::with_capacity(params_vec.len() + args.len());
        for p in &params_vec {
            args_new_vec.push(Obj::<LcnfArg>::fvar(p.borrow().fvar_id().to_owned()));
        }
        let pi_len = params_info_obj.borrow().len();
        let n_min = pi_len.min(args.len());
        for i in 0..n_min {
            if matches!(
                params_info_obj.borrow().get(i).unwrap().view(),
                LcnfSpecParamInfoView::Other
            ) {
                args_new_vec.push(args.get(i).unwrap().to_owned());
            }
        }
        for i in pi_len..args.len() {
            args_new_vec.push(args.get(i).unwrap().to_owned());
        }

        let us_owned = c.us().to_owned();
        let dn_owned = dn.to_owned();

        // Step 1: compute `(key_obj, level_params_new)` natively when possible, else via Lean IR.
        let curr_rec_depth = self.core_ctx.curr_rec_depth().to_machine::<u64>();
        let max_rec_depth = self.core_ctx.to_cold().max_rec_depth().to_machine::<u64>();
        let native_key = match (curr_rec_depth, max_rec_depth) {
            (Some(cur_d), Some(max_d)) => mk_key_native(
                rt,
                params_arr.borrow(),
                decls_arr.borrow(),
                key_body.borrow(),
                cur_d,
                max_d,
            )?,
            _ => None,
        };
        let (key_obj, level_params_new, overlay_flushed) =
            if let Some((key_obj, level_params_new, ngen_bumps)) = native_key {
                self.overlay.advance_fvar_ids(ngen_bumps);
                (key_obj, level_params_new, false)
            } else {
                self.overlay.flush_for_lean(rt, self.c_st, self.core_st)?;
                let mk_key_res = rt.call_values(
                    self.fns.mk_key,
                    vec![
                        Value::Obj(params_arr.clone().erase()),
                        Value::Obj(decls_arr.clone().erase()),
                        Value::Obj(key_body.erase()),
                        Value::Obj(self.c_ctx.to_owned().erase()),
                        Value::Obj(self.c_st.to_owned().erase()),
                        Value::Obj(self.core_ctx.to_owned().erase()),
                        Value::Obj(self.core_st.to_owned().erase()),
                        Value::Scalar(0),
                    ],
                )?;
                if mk_key_res.borrow().tag() != 0 {
                    return Ok(Err(mk_key_res.downcast().map_err(Trap)?));
                }
                let pair = mk_key_res.borrow().field(0);
                let key_obj: Obj<Expr> = pair.field(0).to_owned().downcast().map_err(Trap)?;
                let level_params_new: Obj<List<Name>> =
                    pair.field(1).to_owned().downcast().map_err(Trap)?;
                (key_obj, level_params_new, true)
            };

        // `usNew := levelParamsNew.map mkLevelParam`
        let mut level_names: SmallVec<[Obj<Name>; 4]> = SmallVec::new();
        for n in level_params_new.borrow().iter() {
            level_names.push(n.to_owned());
        }
        let us_new = Obj::<List<Level>>::list_of(
            level_names.into_iter().map(terms::constructors::mk_level_param),
        );

        // Step 2: look up `key_obj` in `specCacheExt` natively when the overlay wasn't flushed,
        // falling back to Lean `findSpecCache?` if native lookup declines or we already flushed.
        let cached_name = match self.lookup_spec_cache(rt, key_obj.borrow(), overlay_flushed)? {
            Ok(name) => name,
            Err(err) => return Ok(Err(err)),
        };
        if let Some(cached_name) = cached_name {
            let args_new_arr = Obj::array_of(args_new_vec.into_iter());
            return Ok(Ok(Some(Obj::<LcnfLetValue>::const_(
                cached_name,
                us_new,
                args_new_arr,
            ))));
        }

        let Some(target_opt) =
            env::compiler::lookup_base_decl_in_env(rt, self.env_obj.borrow(), dn_owned.borrow())?
        else {
            return Err(Trap("lookup_base_decl_in_env failed".into()));
        };
        let Some(target_decl) = target_opt.borrow().get().map(|d| d.to_owned()) else {
            return Err(Trap("lookup_base_decl_in_env missing target decl".into()));
        };

        // Compute `parentMask` (matches `Specialize.lean:421-433`).
        let mut parent_mask_objs: Vec<Obj<Any>> = Vec::with_capacity(args_new_vec.len());
        for arg in &args_new_vec {
            let keep = match arg.borrow().view() {
                LcnfArgView::Type(_) | LcnfArgView::Erased => false,
                LcnfArgView::Fvar(fv) => {
                    if let Some(p) = self.overlay.find_param(fv.fvar_id()) {
                        let p_ty = p.type_().to_owned();
                        if matches!(p_ty.borrow().view(rt)?, ExprView::ForallE(_)) {
                            match is_arrow_class(
                                rt,
                                self.env_obj.borrow(),
                                p_ty.borrow(),
                                self.core_ctx,
                                self.core_st,
                            )? {
                                Ok(is_cls) => !is_cls,
                                Err(err) => return Ok(Err(err)),
                            }
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
            };
            parent_mask_objs.push(Obj::scalar(keep as usize));
        }

        // Sync `processedDecls` & `workingDecls` counts into `spec_state_ref` for `mkSpecDecl`'s name index.
        let st_ref = self.sync_state_ref(rt, false)?;
        let spec_ctx = mk_minimal_spec_ctx(self.cur_decl_name.clone());
        let arg_mask_arr: Obj<Array<Opt<LcnfArg>>> = Obj::array_of(
            arg_mask_vec
                .into_iter()
                .map(|opt| match opt {
                    Some(a) => Obj::<Opt<LcnfArg>>::some(a),
                    None => Obj::<Opt<LcnfArg>>::none(),
                }),
        );

        self.overlay.flush_for_lean(rt, self.c_st, self.core_st)?;

        let mk_spec_res = rt.call_values(
            self.fns.mk_spec_decl,
            vec![
                Value::Obj(target_decl.erase()),
                Value::Obj(us_owned.erase()),
                Value::Obj(arg_mask_arr.erase()),
                Value::Obj(params_arr.erase()),
                Value::Obj(decls_arr.erase()),
                Value::Obj(level_params_new.erase()),
                Value::Obj(spec_ctx),
                Value::Obj(st_ref.erase()),
                Value::Obj(self.c_ctx.to_owned().erase()),
                Value::Obj(self.c_st.to_owned().erase()),
                Value::Obj(self.core_ctx.to_owned().erase()),
                Value::Obj(self.core_st.to_owned().erase()),
                Value::Scalar(0),
            ],
        )?;
        if mk_spec_res.borrow().tag() != 0 {
            return Ok(Err(mk_spec_res.downcast().map_err(Trap)?));
        }
        let mut spec_decl: Obj<LcnfDecl> =
            mk_spec_res.borrow().field(0).to_owned().downcast().map_err(Trap)?;
        let spec_name = spec_decl.borrow().to_signature().name().to_owned();

        // `cacheSpec key specDecl.name`
        let res = rt.call_values(
            self.fns.cache_spec,
            vec![
                Value::Obj(key_obj.erase()),
                Value::Obj(spec_name.clone().erase()),
                Value::Obj(self.core_ctx.to_owned().erase()),
                Value::Obj(self.core_st.to_owned().erase()),
                Value::Scalar(0),
            ],
        )?;
        if res.borrow().tag() != 0 {
            return Ok(Err(res.downcast().map_err(Trap)?));
        }

        // `specDecl.saveBase`
        let res = rt.call_values(
            self.fns.save_base,
            vec![
                Value::Obj(spec_decl.clone().erase()),
                Value::Obj(self.core_ctx.to_owned().erase()),
                Value::Obj(self.core_st.to_owned().erase()),
                Value::Scalar(0),
            ],
        )?;
        if res.borrow().tag() != 0 {
            return Ok(Err(res.downcast().map_err(Trap)?));
        }

        // `let specDecl ← specDecl.etaExpand; specDecl.saveBase`
        // `Decl.etaExpand` is a no-op unless `decl.value` is `.code` and `getArrowArity decl.type > decl.params.size`.
        let needs_eta = matches!(spec_decl.borrow().value().view(), LcnfDeclValueView::Code(_))
            && get_arrow_arity(rt, spec_decl.borrow().to_signature().type_().to_owned())?
                > spec_decl.borrow().to_signature().params().len();
        if needs_eta {
            let res = rt.call_values(
                self.fns.eta_expand,
                vec![
                    Value::Obj(spec_decl.erase()),
                    Value::Obj(self.c_ctx.to_owned().erase()),
                    Value::Obj(self.c_st.to_owned().erase()),
                    Value::Obj(self.core_ctx.to_owned().erase()),
                    Value::Obj(self.core_st.to_owned().erase()),
                    Value::Scalar(0),
                ],
            )?;
            if res.borrow().tag() != 0 {
                return Ok(Err(res.downcast().map_err(Trap)?));
            }
            spec_decl = res.borrow().field(0).to_owned().downcast().map_err(Trap)?;

            // `specDecl.saveBase`
            let res = rt.call_values(
                self.fns.save_base,
                vec![
                    Value::Obj(spec_decl.clone().erase()),
                    Value::Obj(self.core_ctx.to_owned().erase()),
                    Value::Obj(self.core_st.to_owned().erase()),
                    Value::Scalar(0),
                ],
            )?;
            if res.borrow().tag() != 0 {
                return Ok(Err(res.downcast().map_err(Trap)?));
            }
        }

        // `let specDecl ← specDecl.simp {}`
        let default_cfg = Obj::<LcnfSimpConfig>::new(false, false, false, true);
        let res = rt.call_values(
            self.fns.decl_simp,
            vec![
                Value::Obj(spec_decl.erase()),
                Value::Obj(default_cfg.erase()),
                Value::Obj(self.c_ctx.to_owned().erase()),
                Value::Obj(self.c_st.to_owned().erase()),
                Value::Obj(self.core_ctx.to_owned().erase()),
                Value::Obj(self.core_st.to_owned().erase()),
                Value::Scalar(0),
            ],
        )?;
        if res.borrow().tag() != 0 {
            return Ok(Err(res.downcast().map_err(Trap)?));
        }
        spec_decl = res.borrow().field(0).to_owned().downcast().map_err(Trap)?;

        // `let specDecl ← specDecl.simp { etaPoly := true, inlinePartial := true, implementedBy := true }`
        let spec_cfg = Obj::<LcnfSimpConfig>::new(true, true, true, true);
        let res = rt.call_values(
            self.fns.decl_simp,
            vec![
                Value::Obj(spec_decl.erase()),
                Value::Obj(spec_cfg.erase()),
                Value::Obj(self.c_ctx.to_owned().erase()),
                Value::Obj(self.c_st.to_owned().erase()),
                Value::Obj(self.core_ctx.to_owned().erase()),
                Value::Obj(self.core_st.to_owned().erase()),
                Value::Scalar(0),
            ],
        )?;
        if res.borrow().tag() != 0 {
            return Ok(Err(res.downcast().map_err(Trap)?));
        }
        spec_decl = res.borrow().field(0).to_owned().downcast().map_err(Trap)?;

        let final_spec_name = spec_decl.borrow().to_signature().name().to_owned();
        self.working_decls.push(spec_decl);
        self.parent_masks
            .insert(final_spec_name.clone(), Obj::array_of(parent_mask_objs.into_iter()));

        if !self.refresh_after_lean(rt) {
            return Err(Trap("overlay reload failed after specDecl.simp".into()));
        }

        let args_new_arr = Obj::array_of(args_new_vec.into_iter());
        Ok(Ok(Some(Obj::<LcnfLetValue>::const_(
            final_spec_name,
            us_new,
            args_new_arr,
        ))))
    }

    fn lookup_spec_cache<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        key_obj: Ref<'_, Expr>,
        mut overlay_flushed: bool,
    ) -> R<Result<Option<Obj<Name>>, Obj<IoResult<Any>>>> {
        let cached_name = if !overlay_flushed
            && let Some(cached) =
                env::compiler::lookup_spec_cache_in_env(rt, self.env_obj.borrow(), key_obj)?
        {
            cached
        } else {
            if !overlay_flushed {
                self.overlay.flush_for_lean(rt, self.c_st, self.core_st)?;
                overlay_flushed = true;
            }
            let cache_res = rt.call_values(
                self.fns.find_spec_cache,
                vec![
                    Value::Obj(key_obj.to_owned().erase()),
                    Value::Obj(self.core_ctx.to_owned().erase()),
                    Value::Obj(self.core_st.to_owned().erase()),
                    Value::Scalar(0),
                ],
            )?;
            if cache_res.borrow().tag() != 0 {
                return Ok(Err(cache_res.downcast().map_err(Trap)?));
            }
            let cached_opt = cache_res.borrow().field(0);
            if cached_opt.is_scalar() {
                None
            } else {
                Some(cached_opt.field(0).to_owned().downcast().map_err(Trap)?)
            }
        };
        if overlay_flushed && !self.refresh_after_lean(rt) {
            return Err(Trap("overlay reload failed after findSpecCache?".into()));
        }
        Ok(Ok(cached_name))
    }

    fn visit_fun_decl<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        fun_decl: Obj<LcnfFunDecl>,
    ) -> R<Result<Obj<LcnfFunDecl>, Obj<IoResult<Any>>>> {
        let params: SmallVec<[Obj<FVarId>; 8]> = fun_decl
            .borrow()
            .params()
            .iter()
            .map(|p| p.fvar_id().to_owned())
            .collect();
        for fv in &params {
            self.scope.insert(fv.clone(), ());
        }
        let orig_val = fun_decl.borrow().value().to_owned();
        let new_val = match self.visit_code(rt, orig_val.clone())? {
            Ok(v) => v,
            Err(e) => {
                for fv in &params {
                    self.scope.remove(fv.borrow());
                }
                return Ok(Err(e));
            }
        };
        for fv in &params {
            self.scope.remove(fv.borrow());
        }
        if new_val.borrow().same(orig_val.borrow()) {
            return Ok(Ok(fun_decl));
        }
        let d = fun_decl.borrow();
        let updated = Obj::<LcnfFunDecl>::new(
            d.fvar_id().to_owned(),
            d.binder_name().to_owned(),
            d.params().to_owned(),
            d.type_().to_owned(),
            new_val,
        );
        self.overlay.add_fun_update(updated.clone());
        Ok(Ok(updated))
    }

    fn visit_code<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        code: Obj<LcnfCode>,
    ) -> R<Result<Obj<LcnfCode>, Obj<IoResult<Any>>>> {
        // Iterative spine for straight-line `.let` / `.fun` / `.jp` chains to avoid stack overflow
        // on 10,000-let unrolled functions (`PackedKoalaBear`).
        enum Frame {
            Let {
                orig_code: Obj<LcnfCode>,
                orig_decl: Obj<LcnfLetDecl>,
                decl: Obj<LcnfLetDecl>,
                orig_k: Obj<LcnfCode>,
                fv: Obj<FVarId>,
                grd: bool,
                under_applied: bool,
            },
            Fun {
                orig_code: Obj<LcnfCode>,
                orig_decl: Obj<LcnfFunDecl>,
                decl: Obj<LcnfFunDecl>,
                orig_k: Obj<LcnfCode>,
                fv: Obj<FVarId>,
                grd: bool,
            },
            Jp {
                orig_code: Obj<LcnfCode>,
                orig_decl: Obj<LcnfFunDecl>,
                decl: Obj<LcnfFunDecl>,
                orig_k: Obj<LcnfCode>,
                fv: Obj<FVarId>,
            },
        }

        let mut frames: Vec<Frame> = Vec::new();
        let mut cur = code;
        let tail_res: Result<Obj<LcnfCode>, Obj<IoResult<Any>>> = loop {
            match cur.borrow().view() {
                LcnfCodeView::Let(c) => {
                    let orig_decl = c.decl().to_owned();
                    let orig_k = c.k().to_owned();
                    let mut decl = orig_decl.clone();
                    let spec_val = match self.specialize_app(rt, decl.borrow().value())? {
                        Ok(v) => v,
                        Err(e) => break Err(e),
                    };
                    if let Some(new_val) = spec_val {
                        self.changed = true;
                        if !new_val.borrow().same(decl.borrow().value()) {
                            let d = decl.borrow();
                            let updated = Obj::<LcnfLetDecl>::new(
                                d.fvar_id().to_owned(),
                                d.binder_name().to_owned(),
                                d.type_().to_owned(),
                                new_val,
                            );
                            self.overlay.add_let_update(updated.clone());
                            decl = updated;
                        }
                    }
                    let mut grd = all_fvar_in_let_value(rt, decl.borrow().value(), &|fv| {
                        self.ground.get(fv).is_some()
                    })?;
                    if !grd {
                        match is_arrow_class(
                            rt,
                            self.env_obj.borrow(),
                            decl.borrow().type_(),
                            self.core_ctx,
                            self.core_st,
                        )? {
                            Ok(is_cls) => grd = is_cls,
                            Err(e) => break Err(e),
                        }
                    }
                    let is_ua = match decl.borrow().value().view() {
                        LcnfLetValueView::Const(cv) => {
                            let Some(meta_opt) = env::compiler::lookup_decl_meta_in_env(
                                rt,
                                self.env_obj.borrow(),
                                cv.decl_name(),
                                0,
                            )?
                            else {
                                return Err(Trap("lookup_decl_meta_in_env failed in withLetDecl".into()));
                            };
                            meta_opt.is_some_and(|(arity, _, _)| cv.args().len() < arity)
                        }
                        LcnfLetValueView::Fvar(fv) => self
                            .overlay
                            .find_fun(fv.fvar_id())
                            .is_some_and(|fd| fv.args().len() < fd.params().len()),
                        _ => false,
                    };
                    let fv = decl.borrow().fvar_id().to_owned();
                    self.scope.insert(fv.clone(), ());
                    if grd {
                        self.ground.insert(fv.clone(), ());
                    }
                    if is_ua {
                        self.under_applied.insert(fv.clone(), ());
                    }
                    frames.push(Frame::Let {
                        orig_code: cur,
                        orig_decl,
                        decl,
                        orig_k: orig_k.clone(),
                        fv,
                        grd,
                        under_applied: is_ua,
                    });
                    cur = orig_k;
                }
                LcnfCodeView::Fun(c) => {
                    let orig_decl = c.decl().to_owned();
                    let orig_k = c.k().to_owned();
                    let decl = match self.visit_fun_decl(rt, orig_decl.clone())? {
                        Ok(d) => d,
                        Err(e) => break Err(e),
                    };
                    let grd = all_fvar_in_code(rt, decl.borrow().value(), &|fv| {
                        self.scope.get(fv).is_none() || self.ground.get(fv).is_some()
                    })?;
                    let fv = decl.borrow().fvar_id().to_owned();
                    self.scope.insert(fv.clone(), ());
                    if grd {
                        self.ground.insert(fv.clone(), ());
                    }
                    frames.push(Frame::Fun {
                        orig_code: cur,
                        orig_decl,
                        decl,
                        orig_k: orig_k.clone(),
                        fv,
                        grd,
                    });
                    cur = orig_k;
                }
                LcnfCodeView::Jp(c) => {
                    let orig_decl = c.decl().to_owned();
                    let orig_k = c.k().to_owned();
                    let decl = match self.visit_fun_decl(rt, orig_decl.clone())? {
                        Ok(d) => d,
                        Err(e) => break Err(e),
                    };
                    let fv = decl.borrow().fvar_id().to_owned();
                    self.scope.insert(fv.clone(), ());
                    frames.push(Frame::Jp {
                        orig_code: cur,
                        orig_decl,
                        decl,
                        orig_k: orig_k.clone(),
                        fv,
                    });
                    cur = orig_k;
                }
                LcnfCodeView::Cases(c) => {
                    let cases = c.cases();
                    let n_alts = cases.alts().len();
                    let mut new_alts: Vec<Obj<LcnfAlt>> = Vec::with_capacity(n_alts);
                    let mut any_changed = false;
                    let mut err_out: Option<Obj<IoResult<Any>>> = None;
                    for i in 0..n_alts {
                        let alt = cases.alts().get(i).unwrap().to_owned();
                        match alt.borrow().view() {
                            LcnfAltView::Default(d) => {
                                let orig_k = d.code().to_owned();
                                match self.visit_code(rt, orig_k.clone())? {
                                    Ok(new_k) => {
                                        if new_k.borrow().same(orig_k.borrow()) {
                                            new_alts.push(alt);
                                        } else {
                                            any_changed = true;
                                            new_alts.push(Obj::<LcnfAlt>::default(new_k));
                                        }
                                    }
                                    Err(e) => {
                                        err_out = Some(e);
                                        break;
                                    }
                                }
                            }
                            LcnfAltView::Alt(a) => {
                                let ps: SmallVec<[Obj<FVarId>; 8]> = a
                                    .params()
                                    .iter()
                                    .map(|p| p.fvar_id().to_owned())
                                    .collect();
                                for fv in &ps {
                                    self.scope.insert(fv.clone(), ());
                                }
                                let orig_k = a.code().to_owned();
                                let res = self.visit_code(rt, orig_k.clone())?;
                                for fv in &ps {
                                    self.scope.remove(fv.borrow());
                                }
                                match res {
                                    Ok(new_k) => {
                                        if new_k.borrow().same(orig_k.borrow()) {
                                            new_alts.push(alt);
                                        } else {
                                            any_changed = true;
                                            new_alts.push(Obj::<LcnfAlt>::alt(
                                                a.ctor_name().to_owned(),
                                                a.params().to_owned(),
                                                new_k,
                                            ));
                                        }
                                    }
                                    Err(e) => {
                                        err_out = Some(e);
                                        break;
                                    }
                                }
                            }
                            LcnfAltView::CtorAlt(_) => {
                                return Err(Trap("unexpected CtorAlt in pure Specialize".into()));
                            }
                        }
                    }
                    if let Some(e) = err_out {
                        break Err(e);
                    }
                    if any_changed {
                        let new_cases = Obj::<LcnfCases>::new(
                            cases.type_name().to_owned(),
                            cases.result_type().to_owned(),
                            cases.discr().to_owned(),
                            Obj::array_of(new_alts.into_iter()),
                        );
                        break Ok(Obj::<LcnfCode>::cases(new_cases));
                    }
                    break Ok(cur);
                }
                LcnfCodeView::Unreach(_) | LcnfCodeView::Jmp(_) | LcnfCodeView::Return(_) => {
                    break Ok(cur);
                }
                _ => return Err(Trap("unexpected impure LcnfCode in Specialize".into())),
            }
        };

        // Unwind frames (always cleaning up scope/ground/under_applied even on error).
        match tail_res {
            Err(e) => {
                for frame in frames.into_iter().rev() {
                    match frame {
                        Frame::Let { fv, grd, under_applied, .. } => {
                            self.scope.remove(fv.borrow());
                            if grd {
                                self.ground.remove(fv.borrow());
                            }
                            if under_applied {
                                self.under_applied.remove(fv.borrow());
                            }
                        }
                        Frame::Fun { fv, grd, .. } => {
                            self.scope.remove(fv.borrow());
                            if grd {
                                self.ground.remove(fv.borrow());
                            }
                        }
                        Frame::Jp { fv, .. } => {
                            self.scope.remove(fv.borrow());
                        }
                    }
                }
                Ok(Err(e))
            }
            Ok(mut k_out) => {
                for frame in frames.into_iter().rev() {
                    match frame {
                        Frame::Let {
                            orig_code,
                            orig_decl,
                            decl,
                            orig_k,
                            fv,
                            grd,
                            under_applied,
                        } => {
                            self.scope.remove(fv.borrow());
                            if grd {
                                self.ground.remove(fv.borrow());
                            }
                            if under_applied {
                                self.under_applied.remove(fv.borrow());
                            }
                            if decl.borrow().same(orig_decl.borrow())
                                && k_out.borrow().same(orig_k.borrow())
                            {
                                k_out = orig_code;
                            } else {
                                k_out = Obj::<LcnfCode>::let_(decl, k_out);
                            }
                        }
                        Frame::Fun { orig_code, orig_decl, decl, orig_k, fv, grd } => {
                            self.scope.remove(fv.borrow());
                            if grd {
                                self.ground.remove(fv.borrow());
                            }
                            if decl.borrow().same(orig_decl.borrow())
                                && k_out.borrow().same(orig_k.borrow())
                            {
                                k_out = orig_code;
                            } else {
                                k_out = Obj::<LcnfCode>::fun(decl, k_out);
                            }
                        }
                        Frame::Jp { orig_code, orig_decl, decl, orig_k, fv } => {
                            self.scope.remove(fv.borrow());
                            if decl.borrow().same(orig_decl.borrow())
                                && k_out.borrow().same(orig_k.borrow())
                            {
                                k_out = orig_code;
                            } else {
                                k_out = Obj::<LcnfCode>::jp(decl, k_out);
                            }
                        }
                    }
                }
                Ok(Ok(k_out))
            }
        }
    }

    fn run<C: Core>(
        mut self,
        rt: &mut Rt<H<C>>,
    ) -> R<Obj<EstOut<Any, Any, Array<LcnfDecl>>>> {
        let limit = self
            .c_ctx
            .config()
            .max_rec_specialize()
            .to_machine::<u64>()
            .unwrap_or(64);
        let mut round: u64 = 0;

        loop {
            let targets = std::mem::take(&mut self.working_decls);
            if targets.is_empty() {
                if !self.local_spec_param_info.is_empty() {
                    // Let Lean's `Specialize.loop` execute the termination block (`specExtension.addEntry`).
                    let st_ref = self.sync_state_ref(rt, false)?;
                    let spec_ctx = mk_minimal_spec_ctx(Obj::<Name>::anonymous_impl());
                    self.overlay.flush_for_lean(rt, self.c_st, self.core_st)?;
                    let res = rt.call_values(
                        self.fns.loop_fn,
                        vec![
                            Value::Obj(Obj::of_u64(round).erase()),
                            Value::Obj(spec_ctx),
                            Value::Obj(st_ref.erase()),
                            Value::Obj(self.c_ctx.to_owned().erase()),
                            Value::Obj(self.c_st.to_owned().erase()),
                            Value::Obj(self.core_ctx.to_owned().erase()),
                            Value::Obj(self.core_st.to_owned().erase()),
                            Value::Scalar(0),
                        ],
                    )?;
                    if res.borrow().tag() != 0 {
                        return Ok(res.downcast().map_err(Trap)?);
                    }
                } else {
                    self.overlay.flush(rt, self.c_st, self.core_st)?;
                }
                return Ok(Obj::<EstOut<Any, Any, Array<LcnfDecl>>>::ok(Obj::array_of(
                    self.processed_decls.into_iter(),
                )));
            }

            if round > limit {
                // Delegate exact error formatting to Lean's `Specialize.loop`.
                self.working_decls = targets;
                let st_ref = self.sync_state_ref(rt, true)?;
                let spec_ctx = mk_minimal_spec_ctx(Obj::<Name>::anonymous_impl());
                self.overlay.flush_for_lean(rt, self.c_st, self.core_st)?;
                let res = rt.call_values(
                    self.fns.loop_fn,
                    vec![
                        Value::Obj(Obj::of_u64(round).erase()),
                        Value::Obj(spec_ctx),
                        Value::Obj(st_ref.erase()),
                        Value::Obj(self.c_ctx.to_owned().erase()),
                        Value::Obj(self.c_st.to_owned().erase()),
                        Value::Obj(self.core_ctx.to_owned().erase()),
                        Value::Obj(self.core_st.to_owned().erase()),
                        Value::Scalar(0),
                    ],
                )?;
                return Ok(res.downcast().map_err(Trap)?);
            }

            for decl in targets {
                // Check `decl.isTemplateLike`.
                let is_tmpl = match is_decl_template_like(
                    rt,
                    decl.clone(),
                    self.core_ctx,
                    self.core_st,
                )? {
                    Ok(v) => v,
                    Err(e) => {
                        self.overlay.flush(rt, self.c_st, self.core_st)?;
                        return Ok(e.rethrow());
                    }
                };
                if is_tmpl {
                    self.processed_decls.push(decl);
                    continue;
                }
                let orig_code = match decl.borrow().value().view() {
                    LcnfDeclValueView::Code(c) => c.code().to_owned(),
                    LcnfDeclValueView::Extern(_) => {
                        self.processed_decls.push(decl);
                        continue;
                    }
                };

                self.scope.clear();
                self.ground.clear();
                self.under_applied.clear();
                self.cur_decl_name = decl.borrow().to_signature().name().to_owned();
                self.changed = false;

                let params: SmallVec<[(Obj<FVarId>, Obj<Expr>); 8]> = decl
                    .borrow()
                    .to_signature()
                    .params()
                    .iter()
                    .map(|p| (p.fvar_id().to_owned(), p.type_().to_owned()))
                    .collect();
                for (fv, ty) in params {
                    self.scope.insert(fv.clone(), ());
                    let is_tf = is_type_former_type_lean(rt, ty.clone())?;
                    let is_grd = if is_tf {
                        true
                    } else {
                        match is_arrow_class(
                            rt,
                            self.env_obj.borrow(),
                            ty.borrow(),
                            self.core_ctx,
                            self.core_st,
                        )? {
                            Ok(v) => v,
                            Err(e) => {
                                self.overlay.flush(rt, self.c_st, self.core_st)?;
                                return Ok(e.rethrow());
                            }
                        }
                    };
                    if is_grd {
                        self.ground.insert(fv, ());
                    }
                }

                let new_code = match self.visit_code(rt, orig_code.clone())? {
                    Ok(c) => c,
                    Err(e) => {
                        self.overlay.flush(rt, self.c_st, self.core_st)?;
                        return Ok(e.rethrow());
                    }
                };

                if self.changed {
                    let updated = if new_code.borrow().same(orig_code.borrow()) {
                        decl
                    } else {
                        let d = decl.borrow();
                        Obj::<LcnfDecl>::new(
                            d.to_signature().to_owned(),
                            Obj::<LcnfDeclValue>::code(new_code),
                            d.recursive(),
                            d.inline_attr().to_owned(),
                        )
                    };
                    self.overlay.flush_for_lean(rt, self.c_st, self.core_st)?;
                    let default_cfg = Obj::<LcnfSimpConfig>::new(false, false, false, true);
                    let res = rt.call_values(
                        self.fns.decl_simp,
                        vec![
                            Value::Obj(updated.erase()),
                            Value::Obj(default_cfg.erase()),
                            Value::Obj(self.c_ctx.to_owned().erase()),
                            Value::Obj(self.c_st.to_owned().erase()),
                            Value::Obj(self.core_ctx.to_owned().erase()),
                            Value::Obj(self.core_st.to_owned().erase()),
                            Value::Scalar(0),
                        ],
                    )?;
                    if res.borrow().tag() != 0 {
                        return Ok(res.downcast().map_err(Trap)?);
                    }
                    let simped: Obj<LcnfDecl> =
                        res.borrow().field(0).to_owned().downcast().map_err(Trap)?;
                    if !self.refresh_after_lean(rt) {
                        return Err(Trap("overlay reload failed after decl.simp".into()));
                    }
                    self.working_decls.push(simped);
                } else {
                    self.processed_decls.push(decl);
                }
            }

            // `updateLocalSpecParamInfo`: only has effect when `parentMasks` is non-empty.
            if !self.parent_masks.is_empty() {
                let st_ref = self.sync_state_ref(rt, true)?;
                let spec_ctx = mk_minimal_spec_ctx(Obj::<Name>::anonymous_impl());
                self.overlay.flush_for_lean(rt, self.c_st, self.core_st)?;
                let res = rt.call_values(
                    self.fns.update_local_spec,
                    vec![
                        Value::Obj(spec_ctx),
                        Value::Obj(st_ref.clone().erase()),
                        Value::Obj(self.c_ctx.to_owned().erase()),
                        Value::Obj(self.c_st.to_owned().erase()),
                        Value::Obj(self.core_ctx.to_owned().erase()),
                        Value::Obj(self.core_st.to_owned().erase()),
                        Value::Scalar(0),
                    ],
                )?;
                if res.borrow().tag() != 0 {
                    return Ok(res.downcast().map_err(Trap)?);
                }
                if !self.refresh_after_lean(rt) {
                    return Err(Trap("overlay reload failed after updateLocalSpecParamInfo".into()));
                }
                self.read_local_spec_from_state_ref(rt, st_ref.borrow())?;
            }

            round += 1;
        }
    }
}

lean_rt::prim! {
    fn lcnf_specialize_main[C: Core](rt: H<C>) for lean_rt::overrides::LcnfSpecializeMain => (decls, compiler_ctx, compiler_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Array<LcnfDecl>>> {
        if core_ctx.to_cold().options().has_trace() {
            return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
        }
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
        }

        // Fast no-op prescan: if no decl in the SCC has any candidate call (or intra-SCC call),
        // skip the entire specialization loop and just run `saveSpecEntries`.
        let scc_names: SmallVec<[Obj<Name>; 4]> = decls
            .borrow()
            .iter()
            .map(|d| d.to_signature().name().to_owned())
            .collect();
        let mut any_cand = false;
        let mut prescan_ok = true;
        let n_decls = decls.borrow().len();
        for idx in 0..n_decls {
            let d = decls.borrow().get(idx).unwrap().to_owned();
            let code_obj = match d.borrow().value().view() {
                LcnfDeclValueView::Code(c) => c.code().to_owned(),
                LcnfDeclValueView::Extern(_) => continue,
            };
            match is_decl_template_like(rt, d, core_ctx, core_st)? {
                Ok(true) => continue,
                Ok(false) => {}
                Err(_) => {
                    prescan_ok = false;
                    break;
                }
            }
            match prescan_has_candidate(rt, &env_obj, &scc_names, code_obj.borrow())? {
                Some(true) => {
                    any_cand = true;
                    break;
                }
                Some(false) => {}
                None => {
                    prescan_ok = false;
                    break;
                }
            }
        }

        if prescan_ok && !any_cand {
            let save = lean_rt::calls::lcnf_save_spec_entries(
                rt,
                decls.clone(),
                compiler_ctx,
                compiler_st,
                core_ctx,
                core_st,
                Erased,
            )?;
            if matches!(save.borrow().view(), EstOutView::Error(_)) {
                return Ok(save.rethrow());
            }
            return Ok(Obj::<EstOut<Any, Any, Array<LcnfDecl>>>::ok(decls));
        }

        let Some(fns) = SpecializeFns::resolve(rt) else {
            return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
        };
        // Ensure `PureOverlay` can be built before running `saveSpecEntries`.
        if PureOverlay::from_state(rt, compiler_st, core_st).is_none() {
            return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
        }

        let save = lean_rt::calls::lcnf_save_spec_entries(
            rt,
            decls.clone(),
            compiler_ctx,
            compiler_st,
            core_ctx,
            core_st,
            Erased,
        )?;
        if matches!(save.borrow().view(), EstOutView::Error(_)) {
            return Ok(save.rethrow());
        }

        let env_after_save = core_st.with_value(rt, |st| st.env().to_owned());
        let Some(overlay) = PureOverlay::from_state(rt, compiler_st, core_st) else {
            return Err(Trap("PureOverlay::from_state failed after saveSpecEntries".into()));
        };
        let working_decls: Vec<Obj<LcnfDecl>> = decls.borrow().iter().map(|d| d.to_owned()).collect();
        let runner = SpecializeRunner {
            fns,
            c_ctx: compiler_ctx,
            c_st: compiler_st,
            core_ctx,
            core_st,
            overlay,
            env_obj: env_after_save,
            processed_decls: Vec::with_capacity(working_decls.len()),
            working_decls,
            local_spec_param_info: NameMap::new(),
            parent_masks: NameMap::new(),
            spec_state_ref: None,
            scope: FVarMap::new(),
            ground: FVarMap::new(),
            under_applied: FVarMap::new(),
            cur_decl_name: Obj::<Name>::anonymous_impl(),
            changed: false,
        };
        runner.run(rt)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(lcnf_specialize_main::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::Store;
    use crate::expr::E;
    use crate::level::Level as NLevel;
    use crate::name::Name as NName;

    #[test]
    fn key_transform_and_norm_level_params_unit() {
        let mut st = Store::empty();
        let n_nat = st.names.of("Nat");
        let n_f = st.names.of("f");
        let n_x = st.names.of("x");
        let n_y = st.names.of("y");
        let n_z = st.names.of("z");
        let n_a = st.names.of("a");
        let n_b = st.names.of("b");
        let nat = st.cnst(n_nat, &[]);
        let b0 = st.bvar(0);
        let b2 = st.bvar(2);

        // 1. Nested head-beta + unused/used transitive letE chain:
        //    fun (x : (fun (z : Nat) => Nat) 0) =>
        //      let a := 1;
        //      let y := a;
        //      let z := 2;
        //      (fun (w : Nat) => f w y) x
        //    Expect: z dropped, a and y kept, domain beta-reduced to Nat, body beta-reduced to `f x y`.
        let id_nat = st.lam(n_z, BI::Default, nat, nat);
        let zero = st.nat_lit(0);
        let dom_redex = st.app(id_nat, zero);
        let f_const = st.cnst(n_f, &[]);
        // Inside `fun w => f w y`, w is BVar(0), y is BVar(2) (under z=1, y=2, a=3, x=4).
        let f_w = st.app(f_const, b0);
        let f_w_y = st.app(f_w, b2);
        let inner_lam = st.lam(n_x, BI::Default, nat, f_w_y);
        // Under z=0, y=1, a=2, x=3 -> x is BVar(3)
        let b3 = st.bvar(3);
        let body_redex = st.app(inner_lam, b3);
        let two = st.nat_lit(2);
        let let_z = st.mk(E::Let(n_z, nat, two, body_redex, true));
        // Under y=0, a=1, x=2 -> a is BVar(0) for y's value (outside y!)
        let let_y = st.mk(E::Let(n_y, nat, b0, let_z, true));
        let one = st.nat_lit(1);
        let let_a = st.mk(E::Let(n_a, nat, one, let_y, false));
        let root = st.lam(n_x, BI::Default, dom_redex, let_a);

        let (out, ngen_bumps) = {
            let mut tr = KeyTransform {
                st: &mut st,
                cache: FxHashMap::default(),
                next_synth: 0,
                ngen_bumps: 0,
                rec_depth: 0,
                max_rec_depth: 64,
            };
            let out = tr.visit(root).expect("transform succeeds");
            (out, tr.ngen_bumps)
        };
        // Binders opened: x (lam) + z (in dom_redex? no, dom_redex head-betas before visiting lam!)
        // + a, y, z (3 lets) = 4 binders.
        assert_eq!(ngen_bumps, 4);
        assert!(!st.has_fvar(out));
        assert!(st.ex.closed(out));
        // Expected: fun (x : Nat) => let a := 1; let y := a; f x y
        let exp_body = {
            let fx = st.app(f_const, b2);
            st.app(fx, b0)
        };
        let exp_let_y = st.mk(E::Let(n_y, nat, b0, exp_body, true));
        let exp_let_a = st.mk(E::Let(n_a, nat, one, exp_let_y, false));
        let expected = st.lam(n_x, BI::Default, nat, exp_let_a);
        assert_eq!(out, expected);

        // 2. NormLevelParams: shared subterm with `max` and two params `(b, a)` normalizes to `(u_1, u_2)`.
        let la = st.lv.param(n_a);
        let lb = st.lv.param(n_b);
        let lb_max_zero = st.lv.max_raw(lb, NLevel(0));
        let s_shared = st.cnst(n_f, &[lb_max_zero, la]);
        let app_shared = st.app(s_shared, s_shared);
        let (norm_e, pnames) = {
            let mut norm = NormLevelParams {
                st: &mut st,
                next_idx: 1,
                map: FxHashMap::default(),
                param_names: SmallVec::new(),
                expr_memo: FxHashMap::default(),
            };
            let out = norm.norm_expr(app_shared).expect("norm succeeds");
            (out, norm.param_names)
        };
        assert_eq!(pnames.as_slice(), &[n_b, n_a]);
        let nu1 = st.names.of("u_1");
        let nu2 = st.names.of("u_2");
        let u1 = st.lv.param(nu1);
        let u2 = st.lv.param(nu2);
        let exp_s = st.cnst(n_f, &[u1, u2]);
        let exp_app = st.app(exp_s, exp_s);
        assert_eq!(norm_e, exp_app);

        // 3. max_rec_depth bailout returns Err(()).
        let mut tr_tight = KeyTransform {
            st: &mut st,
            cache: FxHashMap::default(),
            next_synth: 0,
            ngen_bumps: 0,
            rec_depth: 2,
            max_rec_depth: 2,
        };
        assert!(tr_tight.visit(root).is_err());

        // 4. `abstract_fvar_groups` with `any_alts = true` and duplicate IDs: last index wins,
        // matching `Store::abstract_fvars` (`rposition`) and Lean's `Expr.abstractRange`.
        let fv_old = st.fvar(10);
        let fv_new = st.fvar(11);
        let pair_e = st.app(fv_old, fv_new);
        let groups: Vec<SmallVec<[u32; 2]>> = vec![
            smallvec::smallvec![11, 10],
            smallvec::smallvec![20],
            smallvec::smallvec![11, 10],
        ];
        let primary = [11u32, 20, 11];
        let abs_alts = abstract_fvar_groups(&mut st, pair_e, &groups, &primary, true);
        // Last matching index is 2 -> offset 3 - 2 - 1 = BVar(0) for both 10 and 11.
        let exp_pair = st.app(b0, b0);
        assert_eq!(abs_alts, exp_pair);
        // Same check on primary-only (`any_alts = false`) for `fv_new`.
        let abs_prim = abstract_fvar_groups(&mut st, fv_new, &groups, &primary, false);
        assert_eq!(abs_prim, b0);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn mk_key_and_spec_cache_native_match_lean_ir() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                use crate::elab::lean_meta as layer;
                use crate::elab::lean_meta::fun;
                use crate::elab::lean_meta::metam::testing::{core_context, core_state};
                use lean_rt::view::Nat;

                type Native = crate::meta::Meta;
                layer::set_imports(&["Lean".into()]);
                let mut m = layer::Meta::<Native>::load().expect("meta image");
                let mut elab = crate::elab::Elab::new(Native::new(
                    Store::empty(),
                    crate::env::Env::new(Vec::new()),
                    crate::info::Info::default(),
                ));

                m.rt.with_test_elab(&mut elab, |rt| {
                    let env0 = layer::env::environment(rt, NName::ANON).unwrap().into_obj();
                    let _base = layer::state::record_base(rt).unwrap();
                    let c_ctx = core_context(rt, 64);
                    let c_st_ref = core_state(rt, env0.clone());

                    // Build minimal `CompilerM.Context` and `CompilerM.State`.
                    let comp_cfg = Obj::<lean_rt::views::LcnfConfigOptions>::new(
                        Obj::<Nat>::of_u64(1),
                        Obj::<Nat>::of_u64(1),
                        Obj::<Nat>::of_u64(16),
                        false,
                        true,
                        Obj::<Nat>::of_u64(64),
                        true,
                    );
                    let comp_ctx_obj = Obj::<LcnfCompilerContext>::new(0, comp_cfg);
                    let empty_lctx = {
                        fn empty_map<V>() -> Obj<HashMapRaw<FVarId, V>> {
                            Obj::<HashMapRaw<FVarId, V>>::new(
                                Obj::small(0),
                                Obj::array_of(std::iter::empty()),
                            )
                        }
                        Obj::<lean_rt::views::LcnfLCtx>::new(
                            empty_map(),
                            empty_map(),
                            empty_map(),
                            empty_map(),
                            empty_map(),
                            empty_map(),
                        )
                    };
                    let comp_st_obj = Obj::<CompilerMState>::new(empty_lctx, Obj::<Nat>::of_u64(1));
                    let comp_st_ref = rt.new_ref(comp_st_obj);

                    let mk_key_fn = rt
                        .find_str("_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.mkKey")
                        .or_else(|| rt.find_str("Lean.Compiler.LCNF.Specialize.mkKey"))
                        .expect("Specialize.mkKey");
                    let find_cache_fn = fun(rt, "Lean.Compiler.LCNF.Specialize.findSpecCache?");
                    let cache_spec_fn = fun(rt, "Lean.Compiler.LCNF.Specialize.cacheSpec");

                    let nat_ty = terms::mk_const(
                        rt,
                        Obj::<Name>::of_str("Nat"),
                        Obj::list_of(std::iter::empty()),
                    )
                    .unwrap();
                    let u_b = terms::constructors::mk_level_param(Obj::<Name>::of_str("b"));
                    let u_a = terms::constructors::mk_level_param(Obj::<Name>::of_str("a"));
                    let sort_b = terms::constructors::mk_sort(rt, u_b.clone()).unwrap();
                    let sort_a = terms::constructors::mk_sort(rt, u_a.clone()).unwrap();

                    let p_fv = Obj::<Name>::of_str("_spec_p0");
                    let d_let_fv = Obj::<Name>::of_str("_spec_d0");
                    let d_fun_fv = Obj::<Name>::of_str("_spec_d1");
                    let fp_fv = Obj::<Name>::of_str("_spec_fp0");
                    let unused_fv = Obj::<Name>::of_str("_spec_unused");
                    let used_fv = Obj::<Name>::of_str("_spec_used");

                    // Param `p0 : Sort b`
                    let p0 = Obj::<LcnfParam>::new(
                        p_fv.clone(),
                        Obj::<Name>::of_str("p0"),
                        sort_b.clone(),
                        false,
                    );
                    // Let decl `d0 : Nat := 7`
                    let d0_decl = Obj::<LcnfLetDecl>::new(
                        d_let_fv.clone(),
                        Obj::<Name>::of_str("d0"),
                        nat_ty.clone(),
                        Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(7))),
                    );
                    // Fun decl `d1 (fp0 : Nat) : Nat := let unused := "hi"; let used := UInt8.ofNat 3; return fp0`
                    let fp0 = Obj::<LcnfParam>::new(
                        fp_fv.clone(),
                        Obj::<Name>::of_str("fp0"),
                        nat_ty.clone(),
                        false,
                    );
                    let unused_let = Obj::<LcnfLetDecl>::new(
                        unused_fv.clone(),
                        Obj::<Name>::of_str("unused"),
                        nat_ty.clone(),
                        Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::str_(
                            Obj::<lean_rt::view::Str>::string_of("hi"),
                        )),
                    );
                    let used_let = Obj::<LcnfLetDecl>::new(
                        used_fv.clone(),
                        Obj::<Name>::of_str("used"),
                        nat_ty.clone(),
                        Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::uint8(3)),
                    );
                    let fun_body = Obj::<LcnfCode>::let_(
                        unused_let,
                        Obj::<LcnfCode>::let_(
                            used_let,
                            Obj::<LcnfCode>::return_(used_fv.clone()),
                        ),
                    );
                    let d1_decl = Obj::<LcnfFunDecl>::new(
                        d_fun_fv.clone(),
                        Obj::<Name>::of_str("d1"),
                        Obj::array_of(std::iter::once(fp0)),
                        nat_ty.clone(),
                        fun_body,
                    );

                    // Body: `MyTarget.{b, a} p0 (d1 d0)` -> tests expandCodeDecls, headBeta of d1,
                    // usedLetOnly dropping `unused` while keeping `used`, and normLevelParams `[b, a]`.
                    let d1_call_fv = Obj::<Name>::of_str("_spec_d2");
                    let d2_decl = Obj::<LcnfLetDecl>::new(
                        d1_call_fv.clone(),
                        Obj::<Name>::of_str("d2"),
                        nat_ty.clone(),
                        Obj::<LcnfLetValue>::fvar(
                            d_fun_fv.clone(),
                            Obj::array_of(std::iter::once(Obj::<LcnfArg>::fvar(d_let_fv.clone()))),
                        ),
                    );
                    let body = Obj::<LcnfLetValue>::const_(
                        Obj::<Name>::of_str("MyTarget"),
                        Obj::list_of([u_b, u_a].into_iter()),
                        Obj::array_of(
                            [
                                Obj::<LcnfArg>::fvar(p_fv.clone()),
                                Obj::<LcnfArg>::fvar(d1_call_fv.clone()),
                                Obj::<LcnfArg>::type_(sort_a),
                                Obj::<LcnfArg>::erased(),
                            ]
                            .into_iter(),
                        ),
                    );
                    let params_arr = Obj::array_of(std::iter::once(p0));
                    let decls_arr = Obj::array_of(
                        [
                            Obj::<LcnfCodeDecl>::let_(d0_decl),
                            Obj::<LcnfCodeDecl>::fun(d1_decl),
                            Obj::<LcnfCodeDecl>::let_(d2_decl),
                        ]
                        .into_iter(),
                    );

                    // Run Lean IR `mkKey` and capture output + `ngen.idx` delta.
                    let ngen_before: u64 = c_st_ref
                        .borrow()
                        .with_value(rt, |st| st.ngen().idx().to_machine::<u64>().unwrap());
                    let lean_res = rt
                        .call_values(
                            mk_key_fn,
                            vec![
                                Value::Obj(params_arr.clone().erase()),
                                Value::Obj(decls_arr.clone().erase()),
                                Value::Obj(body.clone().erase()),
                                Value::Obj(comp_ctx_obj.clone().erase()),
                                Value::Obj(comp_st_ref.clone().erase()),
                                Value::Obj(c_ctx.clone().erase()),
                                Value::Obj(c_st_ref.clone().erase()),
                                Value::Scalar(0),
                            ],
                        )
                        .unwrap();
                    assert_eq!(lean_res.borrow().tag(), 0, "Lean mkKey failed");
                    let ngen_after: u64 = c_st_ref
                        .borrow()
                        .with_value(rt, |st| st.ngen().idx().to_machine::<u64>().unwrap());
                    let lean_pair = lean_res.borrow().field(0);
                    let lean_key: Obj<Expr> = lean_pair.field(0).to_owned().downcast().unwrap();
                    let lean_lps: Obj<List<Name>> = lean_pair.field(1).to_owned().downcast().unwrap();

                    // Run native `mk_key_native`.
                    let (nat_key, nat_lps, nat_bumps) = mk_key_native(
                        rt,
                        params_arr.borrow(),
                        decls_arr.borrow(),
                        body.borrow(),
                        0,
                        64,
                    )
                    .unwrap()
                    .expect("mk_key_native must succeed");

                    assert!(
                        terms::expr_eq(rt, nat_key.borrow(), lean_key.borrow(), true).unwrap(),
                        "native mkKey expr must structurally match Lean IR mkKey"
                    );
                    let lean_lp_vec: Vec<Obj<Name>> =
                        lean_lps.borrow().iter().map(|n| n.to_owned()).collect();
                    let nat_lp_vec: Vec<Obj<Name>> =
                        nat_lps.borrow().iter().map(|n| n.to_owned()).collect();
                    assert_eq!(nat_lp_vec.len(), lean_lp_vec.len(), "levelParamsNew length must match");
                    for (a, b) in nat_lp_vec.iter().zip(lean_lp_vec.iter()) {
                        assert!(
                            lean_rt::name::eq(a.borrow(), b.borrow()),
                            "levelParamsNew element must match"
                        );
                    }
                    assert_eq!(
                        nat_bumps,
                        ngen_after - ngen_before,
                        "Core.State.ngen.idx delta must match"
                    );

                    // Verify `lookup_spec_cache_in_env` matches `findSpecCache?` on miss and after `cacheSpec` hit.
                    let env_before = c_st_ref.borrow().with_value(rt, |st| st.env().to_owned());
                    let miss = env::compiler::lookup_spec_cache_in_env(
                        rt,
                        env_before.borrow(),
                        nat_key.borrow(),
                    )
                    .unwrap()
                    .expect("native specCacheExt lookup must answer");
                    assert!(miss.is_none(), "expected cache miss before cacheSpec");

                    let spec_name = Obj::<Name>::of_str("MyTarget._at_.Test.spec_0");
                    let cache_res = rt
                        .call_values(
                            cache_spec_fn,
                            vec![
                                Value::Obj(nat_key.clone().erase()),
                                Value::Obj(spec_name.clone().erase()),
                                Value::Obj(c_ctx.clone().erase()),
                                Value::Obj(c_st_ref.clone().erase()),
                                Value::Scalar(0),
                            ],
                        )
                        .unwrap();
                    assert_eq!(cache_res.borrow().tag(), 0, "cacheSpec failed");

                    let env_after = c_st_ref.borrow().with_value(rt, |st| st.env().to_owned());
                    let hit = env::compiler::lookup_spec_cache_in_env(
                        rt,
                        env_after.borrow(),
                        lean_key.borrow(),
                    )
                    .unwrap()
                    .expect("native specCacheExt lookup must answer after cacheSpec")
                    .expect("expected cache hit after cacheSpec");
                    assert!(lean_rt::name::eq(hit.borrow(), spec_name.borrow()));

                    let lean_hit = rt
                        .call_values(
                            find_cache_fn,
                            vec![
                                Value::Obj(nat_key.clone().erase()),
                                Value::Obj(c_ctx.clone().erase()),
                                Value::Obj(c_st_ref.clone().erase()),
                                Value::Scalar(0),
                            ],
                        )
                        .unwrap();
                    assert_eq!(lean_hit.borrow().tag(), 0);
                    let lean_hit_name: Obj<Name> =
                        lean_hit.borrow().field(0).field(0).to_owned().downcast().unwrap();
                    assert!(lean_rt::name::eq(hit.borrow(), lean_hit_name.borrow()));

                    // Second differential case: `Cases` (`Alt` + `Default`), `Jp` + `Jmp`, `Proj`, `Unreach`,
                    // and `fvar_alts` (two native IDs sharing the same Lean FVarId).
                    let p_case_fv = Obj::<Name>::of_str("_spec_case_p");
                    let p_case = Obj::<LcnfParam>::new(
                        p_case_fv.clone(),
                        Obj::<Name>::of_str("p"),
                        nat_ty.clone(),
                        false,
                    );
                    let jp_fv = Obj::<Name>::of_str("_spec_jp");
                    let jpp_fv = Obj::<Name>::of_str("_spec_jpp");
                    let alt_p_fv = Obj::<Name>::of_str("_spec_altp");
                    let proj_fv = Obj::<Name>::of_str("_spec_proj");
                    let fun_case_fv = Obj::<Name>::of_str("_spec_fcase");

                    let jpp = Obj::<LcnfParam>::new(
                        jpp_fv.clone(),
                        Obj::<Name>::of_str("jpp"),
                        nat_ty.clone(),
                        false,
                    );
                    let jp_decl = Obj::<LcnfFunDecl>::new(
                        jp_fv.clone(),
                        Obj::<Name>::of_str("jp"),
                        Obj::array_of(std::iter::once(jpp)),
                        nat_ty.clone(),
                        Obj::<LcnfCode>::return_(jpp_fv.clone()),
                    );
                    let alt_p = Obj::<LcnfParam>::new(
                        alt_p_fv.clone(),
                        Obj::<Name>::of_str("ap"),
                        nat_ty.clone(),
                        false,
                    );
                    let proj_let = Obj::<LcnfLetDecl>::new(
                        proj_fv.clone(),
                        Obj::<Name>::of_str("pr"),
                        nat_ty.clone(),
                        Obj::<LcnfLetValue>::proj(
                            Obj::<Name>::of_str("Prod"),
                            Obj::<Nat>::of_u64(0),
                            alt_p_fv.clone(),
                        ),
                    );
                    let alt1 = Obj::<LcnfAlt>::alt(
                        Obj::<Name>::of_str("Nat.succ"),
                        Obj::array_of(std::iter::once(alt_p)),
                        Obj::<LcnfCode>::let_(
                            proj_let,
                            Obj::<LcnfCode>::jmp(
                                jp_fv.clone(),
                                Obj::array_of(std::iter::once(Obj::<LcnfArg>::fvar(proj_fv))),
                            ),
                        ),
                    );
                    let alt2 = Obj::<LcnfAlt>::default(Obj::<LcnfCode>::unreach(nat_ty.clone()));
                    let cases_code = Obj::<LcnfCode>::jp(
                        jp_decl,
                        Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                            Obj::<Name>::of_str("Nat"),
                            nat_ty.clone(),
                            p_case_fv.clone(),
                            Obj::array_of([alt1, alt2].into_iter()),
                        )),
                    );
                    let fcase_decl = Obj::<LcnfFunDecl>::new(
                        fun_case_fv.clone(),
                        Obj::<Name>::of_str("fcase"),
                        Obj::array_of(std::iter::empty()),
                        nat_ty.clone(),
                        cases_code,
                    );
                    let body2 = Obj::<LcnfLetValue>::const_(
                        Obj::<Name>::of_str("CaseTarget"),
                        Obj::list_of(std::iter::empty()),
                        Obj::array_of(
                            [
                                Obj::<LcnfArg>::fvar(p_case_fv),
                                Obj::<LcnfArg>::fvar(fun_case_fv),
                            ]
                            .into_iter(),
                        ),
                    );
                    let params2 = Obj::array_of(std::iter::once(p_case));
                    let decls2 = Obj::array_of(std::iter::once(Obj::<LcnfCodeDecl>::fun(fcase_decl)));

                    let ngen_before2: u64 = c_st_ref
                        .borrow()
                        .with_value(rt, |st| st.ngen().idx().to_machine::<u64>().unwrap());
                    let lean_res2 = rt
                        .call_values(
                            mk_key_fn,
                            vec![
                                Value::Obj(params2.clone().erase()),
                                Value::Obj(decls2.clone().erase()),
                                Value::Obj(body2.clone().erase()),
                                Value::Obj(comp_ctx_obj.clone().erase()),
                                Value::Obj(comp_st_ref.clone().erase()),
                                Value::Obj(c_ctx.clone().erase()),
                                Value::Obj(c_st_ref.clone().erase()),
                                Value::Scalar(0),
                            ],
                        )
                        .unwrap();
                    assert_eq!(lean_res2.borrow().tag(), 0, "Lean mkKey (cases) failed");
                    let ngen_after2: u64 = c_st_ref
                        .borrow()
                        .with_value(rt, |st| st.ngen().idx().to_machine::<u64>().unwrap());
                    let lean_key2: Obj<Expr> =
                        lean_res2.borrow().field(0).field(0).to_owned().downcast().unwrap();

                    let (nat_key2, nat_lps2, nat_bumps2) = mk_key_native(
                        rt,
                        params2.borrow(),
                        decls2.borrow(),
                        body2.borrow(),
                        0,
                        64,
                    )
                    .unwrap()
                    .expect("mk_key_native (cases) must succeed");
                    assert!(
                        terms::expr_eq(rt, nat_key2.borrow(), lean_key2.borrow(), true).unwrap(),
                        "native mkKey (cases/jp/proj/unreach) must structurally match Lean IR"
                    );
                    assert!(nat_lps2.borrow().iter().next().is_none());
                    assert_eq!(nat_bumps2, ngen_after2 - ngen_before2);

                    // Third differential case: `any_alts` (`fvar_alts` populated for a decl FVarId),
                    // with an external Handle `Expr` referencing the older native ID.
                    let alt_fv = Obj::<Name>::of_str("_spec_alt_decl");
                    let old_native_id = 777_001u32;
                    let new_native_id = 777_002u32;
                    let alt_key = lean_rt::name::NameKey::from_owned(alt_fv.clone());
                    rt.host.hs.fvar_name.insert(old_native_id, alt_key.clone());
                    rt.host.hs.map_fvar(alt_key.clone(), old_native_id);
                    rt.host.hs.fvar_name.insert(new_native_id, alt_key.clone());
                    rt.host.hs.map_fvar(alt_key.clone(), new_native_id);
                    rt.host.hs.add_fvar_alt(alt_key, old_native_id, new_native_id);
                    assert!(
                        rt.host.hs.fvar_alts_of(alt_fv.borrow()).is_some_and(|a| a.contains(&old_native_id)),
                        "fvar_alts must hold the older native ID"
                    );
                    let old_fv_handle = {
                        let e = rt.elab().m.st().fvar(old_native_id);
                        boundary::lean_expr(&mut rt.host, e)
                    };
                    let alt_d0 = Obj::<LcnfLetDecl>::new(
                        alt_fv.clone(),
                        Obj::<Name>::of_str("ad0"),
                        nat_ty.clone(),
                        Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(42))),
                    );
                    let body3 = Obj::<LcnfLetValue>::const_(
                        Obj::<Name>::of_str("AltTarget"),
                        Obj::list_of(std::iter::empty()),
                        Obj::array_of(
                            [
                                Obj::<LcnfArg>::type_(old_fv_handle),
                                Obj::<LcnfArg>::fvar(alt_fv.clone()),
                            ]
                            .into_iter(),
                        ),
                    );
                    let empty_params = Obj::array_of(std::iter::empty());
                    let decls3 = Obj::array_of(std::iter::once(Obj::<LcnfCodeDecl>::let_(alt_d0)));
                    let lean_res3 = rt
                        .call_values(
                            mk_key_fn,
                            vec![
                                Value::Obj(empty_params.clone().erase()),
                                Value::Obj(decls3.clone().erase()),
                                Value::Obj(body3.clone().erase()),
                                Value::Obj(comp_ctx_obj.clone().erase()),
                                Value::Obj(comp_st_ref.clone().erase()),
                                Value::Obj(c_ctx.clone().erase()),
                                Value::Obj(c_st_ref.clone().erase()),
                                Value::Scalar(0),
                            ],
                        )
                        .unwrap();
                    assert_eq!(lean_res3.borrow().tag(), 0, "Lean mkKey (any_alts) failed");
                    let lean_key3: Obj<Expr> =
                        lean_res3.borrow().field(0).field(0).to_owned().downcast().unwrap();
                    let (nat_key3, _, _) = mk_key_native(
                        rt,
                        empty_params.borrow(),
                        decls3.borrow(),
                        body3.borrow(),
                        0,
                        64,
                    )
                    .unwrap()
                    .expect("mk_key_native (any_alts) must succeed");
                    assert!(
                        terms::expr_eq(rt, nat_key3.borrow(), lean_key3.borrow(), true).unwrap(),
                        "native mkKey (any_alts) must match Lean IR"
                    );

                    // Fourth case: `ir_key` fallback triggers on recursion depth exhaustion and on unresolved FVar.
                    assert!(
                        mk_key_native(rt, params_arr.borrow(), decls_arr.borrow(), body.borrow(), 64, 64)
                            .unwrap()
                            .is_none(),
                        "mk_key_native must decline when curr_rec_depth == max_rec_depth"
                    );
                    let free_body = Obj::<LcnfLetValue>::fvar(
                        Obj::<Name>::of_str("_spec_unbound_fv"),
                        Obj::array_of(std::iter::empty()),
                    );
                    assert!(
                        mk_key_native(rt, empty_params.borrow(), Obj::array_of(std::iter::empty()).borrow(), free_body.borrow(), 0, 64)
                            .unwrap()
                            .is_none(),
                        "mk_key_native must decline when key still has free variables"
                    );

                    // Fifth case: native lookup decline guard (`is_recording_deps`) + `SpecializeRunner::lookup_spec_cache`
                    // fallback path (`native key -> declined lookup -> flush -> Lean findSpecCache? -> reload`).
                    let mut recording_env = env_after.borrow().copy_ctor();
                    recording_env.set_scalar_field(13, 1, 1u8);
                    assert!(
                        env::compiler::lookup_spec_cache_in_env(
                            rt,
                            recording_env.borrow(),
                            nat_key.borrow(),
                        )
                        .unwrap()
                        .is_none(),
                        "lookup_spec_cache_in_env must decline when is_recording_deps is set"
                    );
                    let spec_fns = SpecializeFns::resolve(rt).expect("resolve SpecializeFns");
                    let overlay = PureOverlay::from_state(rt, comp_st_ref.borrow(), c_st_ref.borrow())
                        .expect("PureOverlay::from_state");
                    let mut runner = SpecializeRunner {
                        fns: spec_fns,
                        c_ctx: comp_ctx_obj.borrow(),
                        c_st: comp_st_ref.borrow(),
                        core_ctx: c_ctx.borrow(),
                        core_st: c_st_ref.borrow(),
                        overlay,
                        env_obj: recording_env,
                        processed_decls: Vec::new(),
                        working_decls: Vec::new(),
                        local_spec_param_info: NameMap::new(),
                        parent_masks: NameMap::new(),
                        spec_state_ref: None,
                        scope: FVarMap::new(),
                        ground: FVarMap::new(),
                        under_applied: FVarMap::new(),
                        cur_decl_name: Obj::<Name>::anonymous_impl(),
                        changed: false,
                    };
                    let ngen_pre_fb: u64 = c_st_ref
                        .borrow()
                        .with_value(rt, |st| st.ngen().idx().to_machine::<u64>().unwrap());
                    runner.overlay.advance_fvar_ids(3);
                    let fb_hit = runner
                        .lookup_spec_cache(rt, nat_key.borrow(), false)
                        .unwrap()
                        .ok()
                        .expect("declined lookup fallback must succeed")
                        .expect("expected cache hit through Lean findSpecCache? fallback");
                    assert!(lean_rt::name::eq(fb_hit.borrow(), spec_name.borrow()));
                    let ngen_post_fb: u64 = c_st_ref
                        .borrow()
                        .with_value(rt, |st| st.ngen().idx().to_machine::<u64>().unwrap());
                    assert_eq!(ngen_post_fb, ngen_pre_fb + 3, "declined lookup fallback must flush ngen");
                });
            })
            .expect("spawn test thread")
            .join()
            .unwrap();
    }
}
