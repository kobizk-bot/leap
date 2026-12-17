#![forbid(unsafe_code)]

//! Native implementation of `Lean.Compiler.LCNF.Specialize.main`.
//!
//! Runs the specialization fixpoint loop, `visitCode` traversal, `scope`/`ground`/`underApplied`
//! tracking, `shouldSpecialize`, and `Collector.collect` (`Closure.run`) in Rust using flat
//! `FVarMap`s and `PureOverlay`, calling into Lean only for the rare actual specialization sites
//! (`mkKey`, `findSpecCache?`, `mkSpecDecl`, `cacheSpec`, `saveBase`, `etaExpand`, `Decl.simp`,
//! and `updateLocalSpecParamInfo`).

use crate::core::Core;
use hashbrown::HashTable;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{Any, Obj, ObjId, Ref};
use lean_rt::typed::{Erased, Value};
use lean_rt::view::{Array, List, Opt, StRef};
use lean_rt::views::{
    AssocList, AssocListView, CompilerMState, CoreContext, CoreState, EstOut, EstOutView, Expr,
    ExprView, FVarId, HashMapRaw, LcnfAlt, LcnfAltView, LcnfArg, LcnfArgView, LcnfCases, LcnfCode,
    LcnfCodeDecl, LcnfCodeDeclView, LcnfCodeView, LcnfCompilerContext, LcnfDecl, LcnfDeclValue,
    LcnfDeclValueView, LcnfFunDecl, LcnfLetDecl, LcnfLetValue, LcnfLetValueView, LcnfParam,
    LcnfSimpConfig, LcnfSpecParamInfo, LcnfSpecParamInfoView, Level, Name,
};
use rustc_hash::FxHashSet;
use smallvec::SmallVec;

use super::env::{self, Env};
use super::lcnf_simp::{FVarMap, PureOverlay};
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
) -> R<Result<bool, Obj<Any>>> {
    if let Some(b) = is_arrow_class_fast(rt, env_obj, ty)? {
        return Ok(Ok(b));
    }
    let res = lean_rt::calls::lcnf_is_arrow_class(rt, ty.to_owned(), core_ctx, core_st, Erased)?;
    match res.borrow().view() {
        EstOutView::Ok(ok) => Ok(Ok(ok.field0().get().is_some())),
        EstOutView::Error(_) => Ok(Err(res.erase())),
    }
}

fn is_decl_template_like<C: Core>(
    rt: &mut Rt<H<C>>,
    decl: Obj<LcnfDecl>,
    core_ctx: Ref<'_, CoreContext>,
    core_st: Ref<'_, StRef<CoreState>>,
) -> R<Result<bool, Obj<Any>>> {
    let res = lean_rt::calls::lcnf_decl_is_template_like(rt, 0, decl, core_ctx, core_st, Erased)?;
    match res.borrow().view() {
        EstOutView::Ok(ok) => Ok(Ok(ok.field0().erase().unbox() != 0)),
        EstOutView::Error(_) => Ok(Err(res.erase())),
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
    ) -> R<Result<Option<Obj<LcnfLetValue>>, Obj<Any>>> {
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

        // Flush local overlay before calling Lean `mkKey` and `findSpecCache?`.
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
            return Ok(Err(mk_key_res));
        }
        let pair = mk_key_res.borrow().field(0);
        let key_obj: Obj<Expr> = pair.field(0).to_owned().downcast().map_err(Trap)?;
        let level_params_new: Obj<List<Name>> =
            pair.field(1).to_owned().downcast().map_err(Trap)?;

        // `usNew := levelParamsNew.map mkLevelParam`
        let mut level_names: SmallVec<[Obj<Name>; 4]> = SmallVec::new();
        for n in level_params_new.borrow().iter() {
            level_names.push(n.to_owned());
        }
        let us_new = Obj::<List<Level>>::list_of(
            level_names.into_iter().map(terms::constructors::mk_level_param),
        );

        let cache_res = rt.call_values(
            self.fns.find_spec_cache,
            vec![
                Value::Obj(key_obj.clone().erase()),
                Value::Obj(self.core_ctx.to_owned().erase()),
                Value::Obj(self.core_st.to_owned().erase()),
                Value::Scalar(0),
            ],
        )?;
        if cache_res.borrow().tag() != 0 {
            return Ok(Err(cache_res));
        }
        let cached_opt = cache_res.borrow().field(0);
        if !cached_opt.is_scalar() {
            // Cache hit!
            let cached_name: Obj<Name> =
                cached_opt.field(0).to_owned().downcast().map_err(Trap)?;
            if !self.refresh_after_lean(rt) {
                return Err(Trap("overlay reload failed after findSpecCache?".into()));
            }
            let args_new_arr = Obj::array_of(args_new_vec.into_iter());
            return Ok(Ok(Some(Obj::<LcnfLetValue>::const_(
                cached_name,
                us_new,
                args_new_arr,
            ))));
        }

        // Cache miss: reload overlay briefly to compute `parentMask` & fetch target `decl`,
        // then call `mkSpecDecl`, `cacheSpec`, `saveBase`, `etaExpand`, `saveBase`, `simp`, `simp`.
        if !self.refresh_after_lean(rt) {
            return Err(Trap("overlay reload failed before mkSpecDecl".into()));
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
            return Ok(Err(mk_spec_res));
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
            return Ok(Err(res));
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
            return Ok(Err(res));
        }

        // `let specDecl ← specDecl.etaExpand`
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
            return Ok(Err(res));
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
            return Ok(Err(res));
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
            return Ok(Err(res));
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
            return Ok(Err(res));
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

    fn visit_fun_decl<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        fun_decl: Obj<LcnfFunDecl>,
    ) -> R<Result<Obj<LcnfFunDecl>, Obj<Any>>> {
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
    ) -> R<Result<Obj<LcnfCode>, Obj<Any>>> {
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
        let tail_res: Result<Obj<LcnfCode>, Obj<Any>> = loop {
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
                    let mut err_out: Option<Obj<Any>> = None;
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
                        return Ok(e.downcast().map_err(Trap)?);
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
                                return Ok(e.downcast().map_err(Trap)?);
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
                        return Ok(e.downcast().map_err(Trap)?);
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
                return Ok(save.erase().downcast().map_err(Trap)?);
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
            return Ok(save.erase().downcast().map_err(Trap)?);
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
