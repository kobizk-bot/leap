#![forbid(unsafe_code)]

//! Native ports of `Lean.Compiler.LCNF.StructProjCases.visitDecl`,
//! `Lean.Compiler.LCNF.Decl.toMono`, and `Lean.Compiler.LCNF.Decl.extractClosed`.

use crate::core::Core;
use crate::env::Kind as ConstKind;
use crate::expr::E as NativeE;
use crate::name::Name as NativeName;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, List, Nat, Opt, StRef};
use lean_rt::views::{
    CompilerMState, CoreContext, CoreState, EstOut, EstOutView, Expr, ExprView, FVarId, LcnfAlt,
    LcnfAltView, LcnfArg, LcnfArgView, LcnfCases, LcnfCode, LcnfCodeView, LcnfCompilerContext,
    LcnfDecl, LcnfDeclValue, LcnfDeclValueView, LcnfFunDecl, LcnfInlineAttributeKind, LcnfLetDecl,
    LcnfLetValue, LcnfLetValueView, LcnfLitValue, LcnfLitValueView, LcnfParam, LcnfSignature, Name,
    NameView,
};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use super::env::{self, Env};
use super::metam::CoreArgs;
use super::handles;
use super::handles::tags::FORALL;
use super::lcnf_simp::{FVarMap, PureOverlay};
use super::lend::Lend as _;
use super::{lcnf_types, syntax, terms, MetaHost};

type H<C> = MetaHost<C>;

enum MonoErr {
    Bail,
    Trap(Trap),
}

impl From<Trap> for MonoErr {
    fn from(t: Trap) -> Self {
        MonoErr::Trap(t)
    }
}

type MonoR<T> = Result<T, MonoErr>;

#[inline]
fn mk_name_1(a: &str) -> Obj<Name> {
    Obj::<Name>::of_str(a)
}

#[inline]
fn mk_name_2(a: &str, b: &str) -> Obj<Name> {
    Obj::<Name>::str(Obj::<Name>::of_str(a), Obj::string_of(b))
}

#[inline]
fn is_name_1(n: Ref<'_, Name>, a: &str) -> bool {
    match n.view() {
        NameView::Str(s) => {
            matches!(s.pre().view(), NameView::Anonymous) && s.str().bytes() == a.as_bytes()
        }
        _ => false,
    }
}

#[inline]
fn is_name_2(n: Ref<'_, Name>, a: &str, b: &str) -> bool {
    match n.view() {
        NameView::Str(s) => s.str().bytes() == b.as_bytes() && is_name_1(s.pre(), a),
        _ => false,
    }
}

#[inline]
fn is_erased_const<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, Expr>) -> R<bool> {
    match e.view(rt)? {
        ExprView::Const(c) => Ok(is_name_1(c.decl_name(rt)?, "lcErased")),
        _ => Ok(false),
    }
}

fn mono_type_in_overlay<C: Core>(
    rt: &mut Rt<H<C>>,
    overlay: &mut PureOverlay,
    core: CoreArgs<'_>,
    triv_ext: Ref<'_>,
    ty: Ref<'_, Expr>,
) -> MonoR<Obj<Expr>> {
    overlay.with_core(rt, core.state, MonoErr::Bail, |rt| {
        let env = core.state.with_value(rt, |s| s.env().to_owned());
        let checked = Env::resolve(rt, env.borrow())?;
        lcnf_types::to_mono_type_lean(rt, checked, core, triv_ext, ty)?.ok_or(MonoErr::Bail)
    })
}

/// Native port of `Lean.Compiler.LCNF.isTypeFormerType`.
fn is_type_former_type_lean<C: Core>(rt: &mut Rt<H<C>>, mut ty: Obj<Expr>) -> R<bool> {
    loop {
        match ty.borrow().view(rt)? {
            ExprView::Sort(_) => return Ok(true),
            ExprView::ForallE(f) => {
                ty = f.body(rt)?.to_owned();
            }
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

// ---------------------------------------------------------------------------
// Pass 1: Lean.Compiler.LCNF.StructProjCases.visitDecl
// ---------------------------------------------------------------------------

struct StructProjCasesCtx<'e> {
    overlay: PureOverlay,
    core: CoreArgs<'e>,
    triv_ext: Ref<'static>,
    proj_map: FVarMap<SmallVec<[Obj<FVarId>; 6]>>,
    fvar_map: FVarMap<Obj<FVarId>>,
}

impl<'e> StructProjCasesCtx<'e> {
    #[inline]
    fn remap_fvar(&self, fv: Ref<'_, FVarId>) -> Obj<FVarId> {
        if self.fvar_map.is_empty() {
            return fv.to_owned();
        }
        self.fvar_map.get(fv).cloned().unwrap_or_else(|| fv.to_owned())
    }

    fn visit_arg(&self, arg: Ref<'_, LcnfArg>) -> Obj<LcnfArg> {
        match arg.view() {
            LcnfArgView::Fvar(f) => {
                let fv = f.fvar_id();
                let new_fv = self.remap_fvar(fv);
                if new_fv.borrow().same(fv) {
                    arg.to_owned()
                } else {
                    Obj::<LcnfArg>::fvar(new_fv)
                }
            }
            LcnfArgView::Erased | LcnfArgView::Type(_) => arg.to_owned(),
        }
    }

    fn visit_args(&self, args: Ref<'_, Array<LcnfArg>>) -> Obj<Array<LcnfArg>> {
        if self.fvar_map.is_empty() || args.is_empty() {
            return args.to_owned();
        }
        let n = args.len();
        let mut changed = false;
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(n);
        for a in args.iter() {
            let na = self.visit_arg(a);
            if !na.borrow().same(a) {
                changed = true;
            }
            out.push(na);
        }
        if !changed {
            args.to_owned()
        } else {
            Obj::array_of(out.into_iter())
        }
    }

    fn visit_let_value(&self, val: Ref<'_, LcnfLetValue>) -> MonoR<Obj<LcnfLetValue>> {
        match val.view() {
            LcnfLetValueView::Const(c) => {
                let args = c.args();
                let new_args = self.visit_args(args);
                if new_args.borrow().same(args) {
                    Ok(val.to_owned())
                } else {
                    Ok(Obj::<LcnfLetValue>::const_(
                        c.decl_name().to_owned(),
                        c.us().to_owned(),
                        new_args,
                    ))
                }
            }
            LcnfLetValueView::Fvar(f) => {
                let fv = f.fvar_id();
                let new_fv = self.remap_fvar(fv);
                let args = f.args();
                let new_args = self.visit_args(args);
                if new_fv.borrow().same(fv) && new_args.borrow().same(args) {
                    Ok(val.to_owned())
                } else {
                    Ok(Obj::<LcnfLetValue>::fvar(new_fv, new_args))
                }
            }
            LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => Ok(val.to_owned()),
            _ => Err(MonoErr::Bail),
        }
    }

    fn visit_code<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        code: Ref<'_, LcnfCode>,
    ) -> MonoR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let decl = c.decl();
                let k = c.k();
                if let LcnfLetValueView::Proj(p) = decl.value().view() {
                    let type_name = p.type_name();
                    let Some(idx) = p.idx().to_machine::<usize>() else {
                        return Err(MonoErr::Bail);
                    };
                    let base_orig = p.struct_();
                    self.overlay.erase_let_id(decl.fvar_id());
                    let base = self.remap_fvar(base_orig);
                    if let Some(proj_vars) = self.proj_map.get(base.borrow()) {
                        let Some(target) = proj_vars.get(idx).cloned() else {
                            return Err(MonoErr::Bail);
                        };
                        self.fvar_map.insert(decl.fvar_id().to_owned(), target);
                        return self.visit_code(rt, k);
                    }
                    let mut fresh = 0;
                    let core = self.core;
                    let (ctor_name, fields) = self.overlay.with_core(rt, core.state, MonoErr::Bail, |rt| {
                        let env = core.state.with_value(rt, |s| s.env().to_owned());
                        let checked = Env::resolve(rt, env.borrow())?;
                        lcnf_types::struct_ctor_mono_fields(rt, checked, core, self.triv_ext, type_name, &mut fresh)?
                            .ok_or(MonoErr::Bail)
                    })?;
                    self.overlay.advance_fvar_ids(fresh);
                    if idx >= fields.len() {
                        return Err(MonoErr::Bail);
                    }
                    let mut params: SmallVec<[Obj<LcnfParam>; 6]> =
                        SmallVec::with_capacity(fields.len());
                    let mut fvars: SmallVec<[Obj<FVarId>; 6]> =
                        SmallVec::with_capacity(fields.len());
                    for (bn, ty) in fields {
                        let param = self.overlay.mk_param(bn, ty, false);
                        fvars.push(param.borrow().fvar_id().to_owned());
                        params.push(param);
                    }
                    let target = fvars[idx].clone();
                    self.proj_map.insert(base.clone(), fvars);
                    self.fvar_map.insert(decl.fvar_id().to_owned(), target);
                    let new_k = self.visit_code(rt, k)?;
                    self.proj_map.remove(base.borrow());
                    let Some(k_ty) = self.overlay.code_infer_type_lean(rt, new_k.borrow())? else {
                        return Err(MonoErr::Bail);
                    };
                    let result_type = mono_type_in_overlay(rt, &mut self.overlay, self.core, self.triv_ext, k_ty.borrow())?;
                    let alt =
                        Obj::<LcnfAlt>::alt(ctor_name, Obj::array_of(params.into_iter()), new_k);
                    let cases = Obj::<LcnfCases>::new(
                        type_name.to_owned(),
                        result_type,
                        base,
                        Obj::array_of([alt].into_iter()),
                    );
                    Ok(Obj::<LcnfCode>::cases(cases))
                } else {
                    let new_val = self.visit_let_value(decl.value())?;
                    let new_decl = if new_val.borrow().same(decl.value()) {
                        decl.to_owned()
                    } else {
                        let d = Obj::<LcnfLetDecl>::new(
                            decl.fvar_id().to_owned(),
                            decl.binder_name().to_owned(),
                            decl.type_().to_owned(),
                            new_val,
                        );
                        self.overlay.add_let_update(d.clone());
                        d
                    };
                    let new_k = self.visit_code(rt, k)?;
                    if new_decl.borrow().same(decl) && new_k.borrow().same(k) {
                        Ok(code.to_owned())
                    } else {
                        Ok(Obj::<LcnfCode>::let_(new_decl, new_k))
                    }
                }
            }
            LcnfCodeView::Fun(c) => {
                let decl = c.decl();
                let k = c.k();
                let new_val = self.visit_code(rt, decl.value())?;
                let new_decl = if new_val.borrow().same(decl.value()) {
                    decl.to_owned()
                } else {
                    let d = Obj::<LcnfFunDecl>::new(
                        decl.fvar_id().to_owned(),
                        decl.binder_name().to_owned(),
                        decl.params().to_owned(),
                        decl.type_().to_owned(),
                        new_val,
                    );
                    self.overlay.add_fun_update(d.clone());
                    d
                };
                let new_k = self.visit_code(rt, k)?;
                if new_decl.borrow().same(decl) && new_k.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::fun(new_decl, new_k))
                }
            }
            LcnfCodeView::Jp(c) => {
                let decl = c.decl();
                let k = c.k();
                let new_val = self.visit_code(rt, decl.value())?;
                let new_decl = if new_val.borrow().same(decl.value()) {
                    decl.to_owned()
                } else {
                    let d = Obj::<LcnfFunDecl>::new(
                        decl.fvar_id().to_owned(),
                        decl.binder_name().to_owned(),
                        decl.params().to_owned(),
                        decl.type_().to_owned(),
                        new_val,
                    );
                    self.overlay.add_fun_update(d.clone());
                    d
                };
                let new_k = self.visit_code(rt, k)?;
                if new_decl.borrow().same(decl) && new_k.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::jp(new_decl, new_k))
                }
            }
            LcnfCodeView::Jmp(j) => {
                let fv = j.fvar_id();
                let new_fv = self.remap_fvar(fv);
                let args = j.args();
                let new_args = self.visit_args(args);
                if new_fv.borrow().same(fv) && new_args.borrow().same(args) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::jmp(new_fv, new_args))
                }
            }
            LcnfCodeView::Cases(c) => {
                let cases = c.cases();
                let discr_orig = cases.discr();
                let discr = self.remap_fvar(discr_orig);
                let alts = cases.alts();
                if alts.len() == 1 {
                    if let LcnfAltView::Alt(a) = alts.get(0).unwrap().view() {
                        let params = a.params();
                        let k = a.code();
                        if let Some(proj_vars) = self.proj_map.get(discr.borrow()).cloned() {
                            if proj_vars.len() != params.len() {
                                return Err(MonoErr::Bail);
                            }
                            for (p, pv) in params.iter().zip(proj_vars.into_iter()) {
                                self.fvar_map.insert(p.fvar_id().to_owned(), pv);
                                self.overlay.erase_param_id(p.fvar_id());
                            }
                            return self.visit_code(rt, k);
                        } else {
                            let fvars: SmallVec<[Obj<FVarId>; 6]> =
                                params.iter().map(|p| p.fvar_id().to_owned()).collect();
                            self.proj_map.insert(discr.clone(), fvars);
                            let new_k = self.visit_code(rt, k)?;
                            self.proj_map.remove(discr.borrow());
                            if discr.borrow().same(discr_orig) && new_k.borrow().same(k) {
                                return Ok(code.to_owned());
                            }
                            let alt = Obj::<LcnfAlt>::alt(
                                a.ctor_name().to_owned(),
                                params.to_owned(),
                                new_k,
                            );
                            let nc = Obj::<LcnfCases>::new(
                                cases.type_name().to_owned(),
                                cases.result_type().to_owned(),
                                discr,
                                Obj::array_of([alt].into_iter()),
                            );
                            return Ok(Obj::<LcnfCode>::cases(nc));
                        }
                    }
                }
                let mut changed = !discr.borrow().same(discr_orig);
                let mut new_alts: SmallVec<[Obj<LcnfAlt>; 4]> = SmallVec::with_capacity(alts.len());
                for alt in alts.iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            let nk = self.visit_code(rt, a.code())?;
                            if nk.borrow().same(a.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::alt(
                                    a.ctor_name().to_owned(),
                                    a.params().to_owned(),
                                    nk,
                                ));
                            }
                        }
                        LcnfAltView::Default(d) => {
                            let nk = self.visit_code(rt, d.code())?;
                            if nk.borrow().same(d.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::CtorAlt(_) => return Err(MonoErr::Bail),
                    }
                }
                if !changed {
                    Ok(code.to_owned())
                } else {
                    let nc = Obj::<LcnfCases>::new(
                        cases.type_name().to_owned(),
                        cases.result_type().to_owned(),
                        discr,
                        Obj::array_of(new_alts.into_iter()),
                    );
                    Ok(Obj::<LcnfCode>::cases(nc))
                }
            }
            LcnfCodeView::Return(r) => {
                let fv = r.fvar_id();
                let new_fv = self.remap_fvar(fv);
                if new_fv.borrow().same(fv) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::return_(new_fv))
                }
            }
            LcnfCodeView::Unreach(_) => Ok(code.to_owned()),
            _ => Err(MonoErr::Bail),
        }
    }
}

lean_rt::prim! {
    fn lcnf_struct_proj_cases_visit_decl[C: Core](rt: H<C>) for lean_rt::overrides::LcnfStructProjCasesVisitDecl => (decl, state_ref, compiler_ctx, compiler_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        let code_obj = match decl.borrow().value().view() {
            LcnfDeclValueView::Code(c) => c.code().to_owned(),
            LcnfDeclValueView::Extern(_) => return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl)),
        };
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decl, state_ref, compiler_ctx, compiler_st, core_ctx, core_st, w));
        }
        let triv_ext = env::compiler::trivial_struct_ext(rt)?;
        let Some(overlay) = PureOverlay::from_state(rt, compiler_st, core_st) else {
            return rt.fallback_fn((decl, state_ref, compiler_ctx, compiler_st, core_ctx, core_st, w));
        };
        let saved_core = core_st.with_value(rt, |st| st.to_owned());
        let mut ctx = StructProjCasesCtx {
            overlay,
            core: CoreArgs { ctx: core_ctx, state: core_st },
            triv_ext,
            proj_map: FVarMap::new(),
            fvar_map: FVarMap::new(),
        };
        let new_code = match ctx.visit_code(rt, code_obj.borrow()) {
            Ok(c) => c,
            Err(MonoErr::Bail) => {
                drop(ctx);
                core_st.modify(rt, |_| (saved_core, ()))?;
                return rt.fallback_fn((decl, state_ref, compiler_ctx, compiler_st, core_ctx, core_st, w));
            }
            Err(MonoErr::Trap(t)) => return Err(t),
        };
        drop(saved_core);
        ctx.overlay.flush(rt, compiler_st, core_st)?;
        let out_decl = if new_code.borrow().same(code_obj.borrow()) {
            decl
        } else {
            let mut dm = decl.into_mut();
            dm.set_value(Obj::<LcnfDeclValue>::code(new_code));
            dm.into_obj()
        };
        Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(out_decl))
    }
}

// ---------------------------------------------------------------------------
// Pass 2: Lean.Compiler.LCNF.Decl.toMono
// ---------------------------------------------------------------------------

#[derive(Clone)]
enum ConstMonoInfo {
    Ctor {
        num_params: usize,
        triv_field: Option<usize>,
    },
    MonoFn(Option<Obj<Expr>>),
}

struct ToMonoCtx<'e> {
    overlay: PureOverlay,
    env_obj: Obj<Any>,
    checked_env: Env<'e>,
    core: CoreArgs<'e>,
    triv_ext: Ref<'static>,
    type_params: FVarMap<()>,
    const_cache: FxHashMap<NativeName, ConstMonoInfo>,
    bool_expr: Option<Obj<Expr>>,
    int_expr: Option<Obj<Expr>>,
}

impl<'e> ToMonoCtx<'e> {
    /// Fast direct Lean-Expr `toMonoType` handling common cases without converting to native `Expr`.
    fn to_mono_type<C: Core>(&mut self, rt: &mut Rt<H<C>>, ty: Ref<'_, Expr>) -> MonoR<Obj<Expr>> {
        match ty.view(rt)? {
            ExprView::Sort(_) => return Ok(self.overlay.erased_expr(rt)?),
            ExprView::Fvar(_)
            | ExprView::Bvar(_)
            | ExprView::Lit(_)
            | ExprView::Lam(_)
            | ExprView::LetE(_)
            | ExprView::Proj(_)
            | ExprView::Mvar(_) => return Ok(self.overlay.any_expr(rt)?),
            ExprView::Const(c) => {
                let name = c.decl_name(rt)?;
                if is_name_1(name, "lcErased") { return Ok(self.overlay.erased_expr(rt)?); }
                if is_name_1(name, "lcAny") { return Ok(self.overlay.any_expr(rt)?); }
            }
            ExprView::ForallE(f) => {
                let body = f.body(rt)?.to_owned();
                if (handles::expr_flags(rt, body.borrow().erase())? >> 44) == 0 {
                    let dom = f.binder_type(rt)?.to_owned();
                    let bn = f.binder_name(rt)?.to_owned();
                    let bi = f.binder_info(rt)?;
                    let mono_b = self.to_mono_type(rt, body.borrow())?;
                    if is_erased_const(rt, mono_b.borrow())? {
                        return Ok(self.overlay.erased_expr(rt)?);
                    }
                    let mono_d = self.to_mono_type(rt, dom.borrow())?;
                    if mono_d.borrow().same(dom.borrow()) && mono_b.borrow().same(body.borrow()) {
                        return Ok(ty.to_owned());
                    }
                    return Ok(terms::constructors::mk_binding(
                        rt,
                        FORALL,
                        bn,
                        mono_d,
                        mono_b,
                        bi,
                    )?);
                }
            }
            _ => {}
        }
        mono_type_in_overlay(rt, &mut self.overlay, self.core, self.triv_ext, ty)
    }

    fn bool_expr<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        if let Some(ref e) = self.bool_expr {
            return Ok(e.clone());
        }
        let e = terms::mk_const(rt, mk_name_1("Bool"), Obj::list_of(std::iter::empty()))?;
        self.bool_expr = Some(e.clone());
        Ok(e)
    }

    fn int_expr<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        if let Some(ref e) = self.int_expr {
            return Ok(e.clone());
        }
        let e = terms::mk_const(rt, mk_name_1("Int"), Obj::list_of(std::iter::empty()))?;
        self.int_expr = Some(e.clone());
        Ok(e)
    }

    fn has_trivial_structure<C: Core>(
        &self,
        rt: &mut Rt<H<C>>,
        type_name_lean: Ref<'_, Name>,
    ) -> MonoR<Option<(Obj<Name>, usize, usize)>> {
        if lcnf_types::is_runtime_builtin_lean_name(type_name_lean) {
            return Ok(None);
        }
        let native_name = syntax::native_name_ref(&mut rt.host, type_name_lean);
        let Some(opt) = lcnf_types::has_trivial_structure_in_ext(
            rt,
            self.triv_ext,
            self.checked_env,
            type_name_lean,
            native_name,
        )? else {
            return Err(MonoErr::Bail);
        };
        let Some(info) = opt.borrow().get() else {
            return Ok(None);
        };
        let Some(num_params) = info.num_params().to_machine::<usize>() else {
            return Err(MonoErr::Bail);
        };
        let Some(field_idx) = info.field_idx().to_machine::<usize>() else {
            return Err(MonoErr::Bail);
        };
        Ok(Some((info.ctor_name().to_owned(), num_params, field_idx)))
    }

    fn has_implemented_by_cases_on<C: Core>(
        &self,
        rt: &mut Rt<H<C>>,
        induct_name_lean: Ref<'_, Name>,
    ) -> R<bool> {
        let native_name = syntax::native_name_ref(&mut rt.host, induct_name_lean);
        if let Some(hit) = env::impl_by_cases_on_get(rt, native_name) {
            return Ok(hit);
        }
        let cases_on_name = Obj::<Name>::str(induct_name_lean.to_owned(), Obj::string_of("casesOn"));
        let opt = lean_rt::calls::lcnf_get_implemented_by(rt, self.env_obj.clone(), cases_on_name)?;
        let has = opt.borrow().get().is_some();
        env::impl_by_cases_on_insert(rt, native_name, has);
        Ok(has)
    }

    fn lookup_const_mono_info<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl_name: Ref<'_, Name>,
    ) -> MonoR<ConstMonoInfo> {
        let native_name = syntax::native_name_ref(&mut rt.host, decl_name);
        if let Some(cached) = self.const_cache.get(&native_name) {
            return Ok(cached.clone());
        }
        let saved_view = rt.elab().m.enter_view(self.checked_env.exporting());
        let ctor_info = match rt.elab().m.find(native_name) {
            Some(info) => match &info.kind {
                ConstKind::Ctor { induct, nparams, .. } => Some((*induct, *nparams as usize)),
                _ => None,
            },
            None => None,
        };
        rt.elab().m.leave_view(saved_view);

        let entry = if let Some((induct_native, num_params)) = ctor_info {
            let induct_lean = syntax::lean_name_owned(&mut rt.host, induct_native);
            let triv_field = self
                .has_trivial_structure(rt, induct_lean.borrow())?
                .map(|(_, _, fi)| fi);
            ConstMonoInfo::Ctor {
                num_params,
                triv_field,
            }
        } else {
            let Some(ty_opt) = env::compiler::lookup_mono_decl_type_in_env(
                rt,
                self.env_obj.borrow(),
                decl_name,
            )? else {
                return Err(MonoErr::Bail);
            };
            ConstMonoInfo::MonoFn(ty_opt)
        };
        self.const_cache.insert(native_name, entry.clone());
        Ok(entry)
    }

    fn param_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        param: Ref<'_, LcnfParam>,
    ) -> MonoR<Obj<LcnfParam>> {
        let ty = param.type_();
        if is_type_former_type_lean(rt, ty.to_owned())? {
            self.type_params.insert(param.fvar_id().to_owned(), ());
        }
        let new_ty = self.to_mono_type(rt, ty)?;
        if new_ty.borrow().same(ty) {
            Ok(param.to_owned())
        } else {
            let p = Obj::<LcnfParam>::new(
                param.fvar_id().to_owned(),
                param.binder_name().to_owned(),
                new_ty,
                param.borrow(),
            );
            self.overlay.add_param_update(p.clone());
            Ok(p)
        }
    }

    fn params_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        params: Ref<'_, Array<LcnfParam>>,
    ) -> MonoR<Obj<Array<LcnfParam>>> {
        if params.is_empty() {
            return Ok(params.to_owned());
        }
        let mut changed = false;
        let mut out: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(params.len());
        for p in params.iter() {
            let np = self.param_to_mono(rt, p)?;
            if !np.borrow().same(p) {
                changed = true;
            }
            out.push(np);
        }
        if !changed {
            Ok(params.to_owned())
        } else {
            Ok(Obj::array_of(out.into_iter()))
        }
    }

    #[inline]
    fn arg_to_mono(&self, arg: Ref<'_, LcnfArg>) -> Obj<LcnfArg> {
        match arg.view() {
            LcnfArgView::Erased => arg.to_owned(),
            LcnfArgView::Type(_) => Obj::<LcnfArg>::erased(),
            LcnfArgView::Fvar(f) => {
                if !self.type_params.is_empty() && self.type_params.get(f.fvar_id()).is_some() {
                    Obj::<LcnfArg>::erased()
                } else {
                    arg.to_owned()
                }
            }
        }
    }

    fn args_to_mono(&self, args: Ref<'_, Array<LcnfArg>>) -> Obj<Array<LcnfArg>> {
        if args.is_empty() {
            return args.to_owned();
        }
        let mut changed = false;
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len());
        for a in args.iter() {
            let na = self.arg_to_mono(a);
            if !na.borrow().same(a) {
                changed = true;
            }
            out.push(na);
        }
        if !changed {
            args.to_owned()
        } else {
            Obj::array_of(out.into_iter())
        }
    }

    fn args_to_mono_with_fn_type<C: Core>(
        &self,
        rt: &mut Rt<H<C>>,
        args: Ref<'_, Array<LcnfArg>>,
        fn_ty: Ref<'_, Expr>,
    ) -> R<Obj<Array<LcnfArg>>> {
        if args.is_empty() {
            return Ok(args.to_owned());
        }
        let mut remaining: Option<Obj<Expr>> = Some(fn_ty.to_owned());
        let mut changed = false;
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len());
        for a in args.iter() {
            let mono_arg = if let Some(rem) = remaining.take() {
                if let ExprView::ForallE(f) = rem.borrow().view(rt)? {
                    let dom = f.binder_type(rt)?;
                    let body = f.body(rt)?.to_owned();
                    let erased = lcnf_types::expr_head_const_lean(rt, dom)?
                        .is_some_and(|name| is_name_1(name.borrow(), "lcErased"));
                    remaining = Some(body);
                    if erased {
                        Obj::<LcnfArg>::erased()
                    } else {
                        self.arg_to_mono(a)
                    }
                } else {
                    self.arg_to_mono(a)
                }
            } else {
                self.arg_to_mono(a)
            };
            if !mono_arg.borrow().same(a) {
                changed = true;
            }
            out.push(mono_arg);
        }
        if !changed {
            Ok(args.to_owned())
        } else {
            Ok(Obj::array_of(out.into_iter()))
        }
    }

    fn arg_to_let_value(arg: Ref<'_, LcnfArg>) -> Obj<LcnfLetValue> {
        match arg.view() {
            LcnfArgView::Fvar(f) => {
                Obj::<LcnfLetValue>::fvar(f.fvar_id().to_owned(), Obj::array_of(std::iter::empty()))
            }
            LcnfArgView::Erased | LcnfArgView::Type(_) => Obj::<LcnfLetValue>::erased(),
        }
    }

    fn let_value_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        val: Ref<'_, LcnfLetValue>,
    ) -> MonoR<Obj<LcnfLetValue>> {
        match val.view() {
            LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => Ok(val.to_owned()),
            LcnfLetValueView::Const(c) => {
                let decl_name = c.decl_name();
                let args = c.args();
                if is_name_2(decl_name, "Quot", "mk") {
                    let Some(a2) = args.get(2) else {
                        return Err(MonoErr::Bail);
                    };
                    return Ok(Self::arg_to_let_value(a2));
                }
                if is_name_2(decl_name, "Quot", "lcInv") {
                    let Some(a2) = args.get(2) else {
                        return Err(MonoErr::Bail);
                    };
                    return match a2.view() {
                        LcnfArgView::Fvar(f) => {
                            let extra_len = args.len().saturating_sub(3);
                            let mut extra: SmallVec<[Obj<LcnfArg>; 8]> =
                                SmallVec::with_capacity(extra_len);
                            for i in 3..args.len() {
                                extra.push(self.arg_to_mono(args.get(i).unwrap()));
                            }
                            Ok(Obj::<LcnfLetValue>::fvar(
                                f.fvar_id().to_owned(),
                                Obj::array_of(extra.into_iter()),
                            ))
                        }
                        LcnfArgView::Erased | LcnfArgView::Type(_) => {
                            Ok(Obj::<LcnfLetValue>::erased())
                        }
                    };
                }
                if is_name_2(decl_name, "Nat", "zero") {
                    return Ok(Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(
                        Obj::<Nat>::of_u64(0),
                    )));
                }
                if is_name_2(decl_name, "Nat", "succ") {
                    return Err(MonoErr::Bail);
                }

                match self.lookup_const_mono_info(rt, decl_name)? {
                    ConstMonoInfo::Ctor {
                        num_params,
                        triv_field: Some(field_idx),
                    } => {
                        let Some(arg) = args.get(num_params + field_idx) else {
                            return Err(MonoErr::Bail);
                        };
                        let lv = Self::arg_to_let_value(arg);
                        self.let_value_to_mono(rt, lv.borrow())
                    }
                    ConstMonoInfo::Ctor {
                        num_params,
                        triv_field: None,
                    } => {
                        let field_count = args.len().saturating_sub(num_params);
                        let mut new_args: SmallVec<[Obj<LcnfArg>; 8]> =
                            SmallVec::with_capacity(num_params + field_count);
                        for _ in 0..num_params {
                            new_args.push(Obj::<LcnfArg>::erased());
                        }
                        for i in num_params..args.len() {
                            new_args.push(self.arg_to_mono(args.get(i).unwrap()));
                        }
                        Ok(Obj::<LcnfLetValue>::const_(
                            decl_name.to_owned(),
                            Obj::list_of(std::iter::empty()),
                            Obj::array_of(new_args.into_iter()),
                        ))
                    }
                    ConstMonoInfo::MonoFn(ty_opt) => {
                        let new_args = if let Some(fn_ty) = ty_opt {
                            self.args_to_mono_with_fn_type(rt, args, fn_ty.borrow())?
                        } else {
                            self.args_to_mono(args)
                        };
                        if c.us().erase().is_scalar() && new_args.borrow().same(args) {
                            Ok(val.to_owned())
                        } else {
                            Ok(Obj::<LcnfLetValue>::const_(
                                decl_name.to_owned(),
                                Obj::list_of(std::iter::empty()),
                                new_args,
                            ))
                        }
                    }
                }
            }
            LcnfLetValueView::Fvar(f) => {
                let fv = f.fvar_id();
                if !self.type_params.is_empty() && self.type_params.get(fv).is_some() {
                    Ok(Obj::<LcnfLetValue>::erased())
                } else {
                    let new_args = self.args_to_mono(f.args());
                    if new_args.borrow().same(f.args()) {
                        Ok(val.to_owned())
                    } else {
                        Ok(Obj::<LcnfLetValue>::fvar(fv.to_owned(), new_args))
                    }
                }
            }
            LcnfLetValueView::Proj(p) => {
                let fv = p.struct_();
                if !self.type_params.is_empty() && self.type_params.get(fv).is_some() {
                    return Ok(Obj::<LcnfLetValue>::erased());
                }
                if let Some((_, _, field_idx)) = self.has_trivial_structure(rt, p.type_name())? {
                    let Some(idx) = p.idx().to_machine::<usize>() else {
                        return Err(MonoErr::Bail);
                    };
                    if field_idx == idx {
                        Ok(Obj::<LcnfLetValue>::fvar(
                            fv.to_owned(),
                            Obj::array_of(std::iter::empty()),
                        ))
                    } else {
                        Ok(Obj::<LcnfLetValue>::erased())
                    }
                } else {
                    Ok(val.to_owned())
                }
            }
            _ => Err(MonoErr::Bail),
        }
    }

    fn let_decl_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl: Ref<'_, LcnfLetDecl>,
    ) -> MonoR<Obj<LcnfLetDecl>> {
        let new_ty = self.to_mono_type(rt, decl.type_())?;
        let new_val = self.let_value_to_mono(rt, decl.value())?;
        if new_ty.borrow().same(decl.type_()) && new_val.borrow().same(decl.value()) {
            Ok(decl.to_owned())
        } else {
            let d = Obj::<LcnfLetDecl>::new(
                decl.fvar_id().to_owned(),
                decl.binder_name().to_owned(),
                new_ty,
                new_val,
            );
            self.overlay.add_let_update(d.clone());
            Ok(d)
        }
    }

    fn fun_decl_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl: Ref<'_, LcnfFunDecl>,
    ) -> MonoR<Obj<LcnfFunDecl>> {
        let new_ty = self.to_mono_type(rt, decl.type_())?;
        let new_params = self.params_to_mono(rt, decl.params())?;
        let new_val = self.code_to_mono(rt, decl.value())?;
        if new_ty.borrow().same(decl.type_())
            && new_params.borrow().same(decl.params())
            && new_val.borrow().same(decl.value())
        {
            Ok(decl.to_owned())
        } else {
            let d = Obj::<LcnfFunDecl>::new(
                decl.fvar_id().to_owned(),
                decl.binder_name().to_owned(),
                new_params,
                new_ty,
                new_val,
            );
            self.overlay.add_fun_update(d.clone());
            Ok(d)
        }
    }

    fn erase_params(&mut self, ps: Ref<'_, Array<LcnfParam>>) {
        for p in ps.iter() {
            self.overlay.erase_param_id(p.fvar_id());
        }
    }

    fn cases_single_alt_let<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        c: Ref<'_, LcnfCases>,
        fn_name: Obj<Name>,
        extra_erased_arg: bool,
    ) -> MonoR<Obj<LcnfCode>> {
        let alts = c.alts();
        if alts.len() != 1 {
            return Err(MonoErr::Bail);
        }
        let LcnfAltView::Alt(a) = alts.get(0).unwrap().view() else {
            return Err(MonoErr::Bail);
        };
        let ps = a.params();
        let Some(p) = ps.get(0) else {
            return Err(MonoErr::Bail);
        };
        let p_fv = p.fvar_id().to_owned();
        let p_bn = p.binder_name().to_owned();
        self.erase_params(ps);
        let args = if extra_erased_arg {
            Obj::array_of(
                [
                    Obj::<LcnfArg>::erased(),
                    Obj::<LcnfArg>::fvar(c.discr().to_owned()),
                ]
                .into_iter(),
            )
        } else {
            Obj::array_of([Obj::<LcnfArg>::fvar(c.discr().to_owned())].into_iter())
        };
        let any_ty = self.overlay.any_expr(rt)?;
        let decl = Obj::<LcnfLetDecl>::new(
            p_fv,
            p_bn,
            any_ty,
            Obj::<LcnfLetValue>::const_(fn_name, Obj::list_of(std::iter::empty()), args),
        );
        self.overlay.add_let_fresh(decl.clone());
        let nk = self.code_to_mono(rt, a.code())?;
        Ok(Obj::<LcnfCode>::let_(decl, nk))
    }

    fn cases_nat_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        c: Ref<'_, LcnfCases>,
    ) -> MonoR<Obj<LcnfCode>> {
        let result_ty = self.to_mono_type(rt, c.result_type())?;
        let nat_ty = self.overlay.nat_expr(rt)?;
        let bool_ty = self.bool_expr(rt)?;
        let zero_decl = self.overlay.mk_let_decl(
            mk_name_1("zero"),
            nat_ty.clone(),
            Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(0))),
        );
        let is_zero_decl = self.overlay.mk_let_decl(
            mk_name_1("isZero"),
            bool_ty,
            Obj::<LcnfLetValue>::const_(
                mk_name_2("Nat", "decEq"),
                Obj::list_of(std::iter::empty()),
                Obj::array_of(
                    [
                        Obj::<LcnfArg>::fvar(c.discr().to_owned()),
                        Obj::<LcnfArg>::fvar(zero_decl.borrow().fvar_id().to_owned()),
                    ]
                    .into_iter(),
                ),
            ),
        );
        let mut new_alts: SmallVec<[Obj<LcnfAlt>; 4]> = SmallVec::with_capacity(c.alts().len());
        for alt in c.alts().iter() {
            match alt.view() {
                LcnfAltView::Default(d) => {
                    let nk = self.code_to_mono(rt, d.code())?;
                    new_alts.push(Obj::<LcnfAlt>::default(nk));
                }
                LcnfAltView::Alt(a) => {
                    let ps = a.params();
                    if is_name_2(a.ctor_name(), "Nat", "succ") {
                        let Some(p) = ps.get(0) else {
                            return Err(MonoErr::Bail);
                        };
                        let p_fv = p.fvar_id().to_owned();
                        let p_bn = p.binder_name().to_owned();
                        self.erase_params(ps);
                        let one_decl = self.overlay.mk_let_decl(
                            mk_name_1("one"),
                            nat_ty.clone(),
                            Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(
                                1,
                            ))),
                        );
                        let sub_one_decl = Obj::<LcnfLetDecl>::new(
                            p_fv,
                            p_bn,
                            nat_ty.clone(),
                            Obj::<LcnfLetValue>::const_(
                                mk_name_2("Nat", "sub"),
                                Obj::list_of(std::iter::empty()),
                                Obj::array_of(
                                    [
                                        Obj::<LcnfArg>::fvar(c.discr().to_owned()),
                                        Obj::<LcnfArg>::fvar(
                                            one_decl.borrow().fvar_id().to_owned(),
                                        ),
                                    ]
                                    .into_iter(),
                                ),
                            ),
                        );
                        self.overlay.add_let_fresh(sub_one_decl.clone());
                        let nk = self.code_to_mono(rt, a.code())?;
                        new_alts.push(Obj::<LcnfAlt>::alt(
                            mk_name_2("Bool", "false"),
                            Obj::array_of(std::iter::empty()),
                            Obj::<LcnfCode>::let_(
                                one_decl,
                                Obj::<LcnfCode>::let_(sub_one_decl, nk),
                            ),
                        ));
                    } else {
                        self.erase_params(ps);
                        let nk = self.code_to_mono(rt, a.code())?;
                        new_alts.push(Obj::<LcnfAlt>::alt(
                            mk_name_2("Bool", "true"),
                            Obj::array_of(std::iter::empty()),
                            nk,
                        ));
                    }
                }
                LcnfAltView::CtorAlt(_) => return Err(MonoErr::Bail),
            }
        }
        let cases = Obj::<LcnfCases>::new(
            mk_name_1("Bool"),
            result_ty,
            is_zero_decl.borrow().fvar_id().to_owned(),
            Obj::array_of(new_alts.into_iter()),
        );
        Ok(Obj::<LcnfCode>::let_(
            zero_decl,
            Obj::<LcnfCode>::let_(is_zero_decl, Obj::<LcnfCode>::cases(cases)),
        ))
    }

    fn cases_int_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        c: Ref<'_, LcnfCases>,
    ) -> MonoR<Obj<LcnfCode>> {
        let result_ty = self.to_mono_type(rt, c.result_type())?;
        let nat_ty = self.overlay.nat_expr(rt)?;
        let int_ty = self.int_expr(rt)?;
        let bool_ty = self.bool_expr(rt)?;
        let zero_nat_decl = self.overlay.mk_let_decl(
            mk_name_1("natZero"),
            nat_ty.clone(),
            Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(0))),
        );
        let zero_int_decl = self.overlay.mk_let_decl(
            mk_name_1("intZero"),
            int_ty,
            Obj::<LcnfLetValue>::const_(
                mk_name_2("Int", "ofNat"),
                Obj::list_of(std::iter::empty()),
                Obj::array_of(
                    [Obj::<LcnfArg>::fvar(
                        zero_nat_decl.borrow().fvar_id().to_owned(),
                    )]
                    .into_iter(),
                ),
            ),
        );
        let is_neg_decl = self.overlay.mk_let_decl(
            mk_name_1("isNeg"),
            bool_ty,
            Obj::<LcnfLetValue>::const_(
                mk_name_2("Int", "decLt"),
                Obj::list_of(std::iter::empty()),
                Obj::array_of(
                    [
                        Obj::<LcnfArg>::fvar(c.discr().to_owned()),
                        Obj::<LcnfArg>::fvar(zero_int_decl.borrow().fvar_id().to_owned()),
                    ]
                    .into_iter(),
                ),
            ),
        );
        let mut new_alts: SmallVec<[Obj<LcnfAlt>; 4]> = SmallVec::with_capacity(c.alts().len());
        for alt in c.alts().iter() {
            match alt.view() {
                LcnfAltView::Default(d) => {
                    let nk = self.code_to_mono(rt, d.code())?;
                    new_alts.push(Obj::<LcnfAlt>::default(nk));
                }
                LcnfAltView::Alt(a) => {
                    let ps = a.params();
                    let Some(p) = ps.get(0) else {
                        return Err(MonoErr::Bail);
                    };
                    let p_fv = p.fvar_id().to_owned();
                    let p_bn = p.binder_name().to_owned();
                    self.erase_params(ps);
                    if is_name_2(a.ctor_name(), "Int", "negSucc") {
                        let abs_decl = self.overlay.mk_let_decl(
                            mk_name_1("abs"),
                            nat_ty.clone(),
                            Obj::<LcnfLetValue>::const_(
                                mk_name_2("Int", "natAbs"),
                                Obj::list_of(std::iter::empty()),
                                Obj::array_of([Obj::<LcnfArg>::fvar(c.discr().to_owned())].into_iter()),
                            ),
                        );
                        let one_decl = self.overlay.mk_let_decl(
                            mk_name_1("one"),
                            nat_ty.clone(),
                            Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(
                                1,
                            ))),
                        );
                        let sub_one_decl = Obj::<LcnfLetDecl>::new(
                            p_fv,
                            p_bn,
                            nat_ty.clone(),
                            Obj::<LcnfLetValue>::const_(
                                mk_name_2("Nat", "sub"),
                                Obj::list_of(std::iter::empty()),
                                Obj::array_of(
                                    [
                                        Obj::<LcnfArg>::fvar(
                                            abs_decl.borrow().fvar_id().to_owned(),
                                        ),
                                        Obj::<LcnfArg>::fvar(
                                            one_decl.borrow().fvar_id().to_owned(),
                                        ),
                                    ]
                                    .into_iter(),
                                ),
                            ),
                        );
                        self.overlay.add_let_fresh(sub_one_decl.clone());
                        let nk = self.code_to_mono(rt, a.code())?;
                        new_alts.push(Obj::<LcnfAlt>::alt(
                            mk_name_2("Bool", "true"),
                            Obj::array_of(std::iter::empty()),
                            Obj::<LcnfCode>::let_(
                                abs_decl,
                                Obj::<LcnfCode>::let_(
                                    one_decl,
                                    Obj::<LcnfCode>::let_(sub_one_decl, nk),
                                ),
                            ),
                        ));
                    } else {
                        let abs_decl = Obj::<LcnfLetDecl>::new(
                            p_fv,
                            p_bn,
                            nat_ty.clone(),
                            Obj::<LcnfLetValue>::const_(
                                mk_name_2("Int", "natAbs"),
                                Obj::list_of(std::iter::empty()),
                                Obj::array_of([Obj::<LcnfArg>::fvar(c.discr().to_owned())].into_iter()),
                            ),
                        );
                        self.overlay.add_let_fresh(abs_decl.clone());
                        let nk = self.code_to_mono(rt, a.code())?;
                        new_alts.push(Obj::<LcnfAlt>::alt(
                            mk_name_2("Bool", "false"),
                            Obj::array_of(std::iter::empty()),
                            Obj::<LcnfCode>::let_(abs_decl, nk),
                        ));
                    }
                }
                LcnfAltView::CtorAlt(_) => return Err(MonoErr::Bail),
            }
        }
        let cases = Obj::<LcnfCases>::new(
            mk_name_1("Bool"),
            result_ty,
            is_neg_decl.borrow().fvar_id().to_owned(),
            Obj::array_of(new_alts.into_iter()),
        );
        Ok(Obj::<LcnfCode>::let_(
            zero_nat_decl,
            Obj::<LcnfCode>::let_(
                zero_int_decl,
                Obj::<LcnfCode>::let_(is_neg_decl, Obj::<LcnfCode>::cases(cases)),
            ),
        ))
    }

    fn trivial_struct_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        ctor_name: Ref<'_, Name>,
        field_idx: usize,
        c: Ref<'_, LcnfCases>,
    ) -> MonoR<Obj<LcnfCode>> {
        let alts = c.alts();
        if alts.len() != 1 {
            return Err(MonoErr::Bail);
        }
        let LcnfAltView::Alt(a) = alts.get(0).unwrap().view() else {
            return Err(MonoErr::Bail);
        };
        if !lean_rt::name::eq(a.ctor_name(), ctor_name) {
            return Err(MonoErr::Bail);
        }
        let ps = a.params();
        let Some(p) = ps.get(field_idx) else {
            return Err(MonoErr::Bail);
        };
        let p_fv = p.fvar_id().to_owned();
        let p_bn = p.binder_name().to_owned();
        let p_ty = p.type_().to_owned();
        self.erase_params(ps);
        let mono_ty = self.to_mono_type(rt, p_ty.borrow())?;
        let decl = Obj::<LcnfLetDecl>::new(
            p_fv,
            p_bn,
            mono_ty,
            Obj::<LcnfLetValue>::fvar(c.discr().to_owned(), Obj::array_of(std::iter::empty())),
        );
        self.overlay.add_let_fresh(decl.clone());
        let nk = self.code_to_mono(rt, a.code())?;
        Ok(Obj::<LcnfCode>::let_(decl, nk))
    }

    fn code_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        code: Ref<'_, LcnfCode>,
    ) -> MonoR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let decl = c.decl();
                let k = c.k();
                if let LcnfLetValueView::Const(cv) = decl.value().view() {
                    if is_name_2(cv.decl_name(), "Nat", "succ") {
                        let args = cv.args();
                        if args.len() != 1 {
                            return Err(MonoErr::Bail);
                        }
                        let arg0 = args.get(0).unwrap().to_owned();
                        let nat_ty = self.overlay.nat_expr(rt)?;
                        let bn = self.overlay.mk_fresh_x_name();
                        let one_decl = self.overlay.mk_let_decl(
                            bn,
                            nat_ty,
                            Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(
                                1,
                            ))),
                        );
                        let new_val = Obj::<LcnfLetValue>::const_(
                            mk_name_2("Nat", "add"),
                            Obj::list_of(std::iter::empty()),
                            Obj::array_of(
                                [
                                    arg0,
                                    Obj::<LcnfArg>::fvar(one_decl.borrow().fvar_id().to_owned()),
                                ]
                                .into_iter(),
                            ),
                        );
                        let new_decl = Obj::<LcnfLetDecl>::new(
                            decl.fvar_id().to_owned(),
                            decl.binder_name().to_owned(),
                            decl.type_().to_owned(),
                            new_val,
                        );
                        self.overlay.add_let_update(new_decl.clone());
                        let nk = self.code_to_mono(rt, k)?;
                        return Ok(Obj::<LcnfCode>::let_(
                            one_decl,
                            Obj::<LcnfCode>::let_(new_decl, nk),
                        ));
                    }
                }
                let new_decl = self.let_decl_to_mono(rt, decl)?;
                let new_k = self.code_to_mono(rt, k)?;
                if new_decl.borrow().same(decl) && new_k.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::let_(new_decl, new_k))
                }
            }
            LcnfCodeView::Fun(c) => {
                let decl = c.decl();
                let k = c.k();
                let new_decl = self.fun_decl_to_mono(rt, decl)?;
                let new_k = self.code_to_mono(rt, k)?;
                if new_decl.borrow().same(decl) && new_k.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::fun(new_decl, new_k))
                }
            }
            LcnfCodeView::Jp(c) => {
                let decl = c.decl();
                let k = c.k();
                let new_decl = self.fun_decl_to_mono(rt, decl)?;
                let new_k = self.code_to_mono(rt, k)?;
                if new_decl.borrow().same(decl) && new_k.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::jp(new_decl, new_k))
                }
            }
            LcnfCodeView::Unreach(u) => {
                let ty = u.type_();
                let new_ty = self.to_mono_type(rt, ty)?;
                if new_ty.borrow().same(ty) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::unreach(new_ty))
                }
            }
            LcnfCodeView::Jmp(j) => {
                let args = j.args();
                let new_args = self.args_to_mono(args);
                if new_args.borrow().same(args) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::jmp(j.fvar_id().to_owned(), new_args))
                }
            }
            LcnfCodeView::Return(_) => Ok(code.to_owned()),
            LcnfCodeView::Cases(c) => {
                let cases = c.cases();
                let tn = cases.type_name();
                if let NameView::Str(s) = tn.view() {
                    if matches!(s.pre().view(), NameView::Anonymous) {
                        match s.str().bytes() {
                            b"Nat" => return self.cases_nat_to_mono(rt, cases),
                            b"Int" => return self.cases_int_to_mono(rt, cases),
                            b"UInt8" => {
                                return self.cases_single_alt_let(
                                    rt,
                                    cases,
                                    mk_name_2("UInt8", "toBitVec"),
                                    false,
                                )
                            }
                            b"UInt16" => {
                                return self.cases_single_alt_let(
                                    rt,
                                    cases,
                                    mk_name_2("UInt16", "toBitVec"),
                                    false,
                                )
                            }
                            b"UInt32" => {
                                return self.cases_single_alt_let(
                                    rt,
                                    cases,
                                    mk_name_2("UInt32", "toBitVec"),
                                    false,
                                )
                            }
                            b"UInt64" => {
                                return self.cases_single_alt_let(
                                    rt,
                                    cases,
                                    mk_name_2("UInt64", "toBitVec"),
                                    false,
                                )
                            }
                            b"USize" => {
                                return self.cases_single_alt_let(
                                    rt,
                                    cases,
                                    mk_name_2("USize", "toBitVec"),
                                    false,
                                )
                            }
                            b"Array" => {
                                return self.cases_single_alt_let(
                                    rt,
                                    cases,
                                    mk_name_2("Array", "toList"),
                                    true,
                                )
                            }
                            b"ByteArray" => {
                                return self.cases_single_alt_let(
                                    rt,
                                    cases,
                                    mk_name_2("ByteArray", "data"),
                                    false,
                                )
                            }
                            b"FloatArray" => {
                                return self.cases_single_alt_let(
                                    rt,
                                    cases,
                                    mk_name_2("FloatArray", "data"),
                                    false,
                                )
                            }
                            b"String" => {
                                return self.cases_single_alt_let(
                                    rt,
                                    cases,
                                    mk_name_2("String", "toByteArray"),
                                    false,
                                )
                            }
                            b"Float" => {
                                return self.cases_single_alt_let(
                                    rt,
                                    cases,
                                    mk_name_2("Float", "toModel"),
                                    false,
                                )
                            }
                            b"Float32" => {
                                return self.cases_single_alt_let(
                                    rt,
                                    cases,
                                    mk_name_2("Float32", "toModel"),
                                    false,
                                )
                            }
                            b"Thunk" => return Err(MonoErr::Bail),
                            b"Task" => {
                                return self.cases_single_alt_let(
                                    rt,
                                    cases,
                                    mk_name_2("Task", "get"),
                                    true,
                                )
                            }
                            _ => {}
                        }
                    }
                }
                if let Some((ctor_name, _, field_idx)) = self.has_trivial_structure(rt, tn)? {
                    return self.trivial_struct_to_mono(rt, ctor_name.borrow(), field_idx, cases);
                }
                let result_ty = self.to_mono_type(rt, cases.result_type())?;
                let native_tn = syntax::native_name_ref(&mut rt.host, tn);
                let saved_view = rt.elab().m.enter_view(self.checked_env.exporting());
                let is_induct = matches!(
                    rt.elab().m.find(native_tn).map(|i| &i.kind),
                    Some(ConstKind::Induct { .. })
                );
                rt.elab().m.leave_view(saved_view);
                if !is_induct {
                    return Err(MonoErr::Bail);
                }
                if self.has_implemented_by_cases_on(rt, tn)? {
                    return Err(MonoErr::Bail);
                }
                let mut changed = !result_ty.borrow().same(cases.result_type());
                let mut new_alts: SmallVec<[Obj<LcnfAlt>; 4]> =
                    SmallVec::with_capacity(cases.alts().len());
                for alt in cases.alts().iter() {
                    match alt.view() {
                        LcnfAltView::Default(d) => {
                            let nk = self.code_to_mono(rt, d.code())?;
                            if nk.borrow().same(d.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::Alt(a) => {
                            let nps = self.params_to_mono(rt, a.params())?;
                            let nk = self.code_to_mono(rt, a.code())?;
                            if nps.borrow().same(a.params()) && nk.borrow().same(a.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::alt(
                                    a.ctor_name().to_owned(),
                                    nps,
                                    nk,
                                ));
                            }
                        }
                        LcnfAltView::CtorAlt(_) => return Err(MonoErr::Bail),
                    }
                }
                if !changed {
                    Ok(code.to_owned())
                } else {
                    let nc = Obj::<LcnfCases>::new(
                        tn.to_owned(),
                        result_ty,
                        cases.discr().to_owned(),
                        Obj::array_of(new_alts.into_iter()),
                    );
                    Ok(Obj::<LcnfCode>::cases(nc))
                }
            }
            _ => Err(MonoErr::Bail),
        }
    }
}

lean_rt::prim! {
    fn lcnf_decl_to_mono[C: Core](rt: H<C>) for lean_rt::overrides::LcnfDeclToMono => (decl, compiler_ctx, compiler_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decl, compiler_ctx, compiler_st, core_ctx, core_st, w));
        }
        env::to_lcnf_flags_begin(rt, checked_env)?;
        let triv_ext = env::compiler::trivial_struct_ext(rt)?;
        let Some(overlay) = PureOverlay::from_state(rt, compiler_st, core_st) else {
            return rt.fallback_fn((decl, compiler_ctx, compiler_st, core_ctx, core_st, w));
        };
        let saved_core = core_st.with_value(rt, |st| st.to_owned());
        let mut ctx = ToMonoCtx {
            overlay,
            env_obj: env_obj.clone(),
            checked_env,
            core: CoreArgs { ctx: core_ctx, state: core_st },
            triv_ext,
            type_params: FVarMap::new(),
            const_cache: FxHashMap::default(),
            bool_expr: None,
            int_expr: None,
        };
        let sig = decl.borrow().to_signature().to_owned();
        let val = decl.borrow().value().to_owned();
        let res: MonoR<(Obj<Expr>, Obj<Array<LcnfParam>>, Obj<LcnfDeclValue>)> = (|| {
            let new_type = ctx.to_mono_type(rt, sig.borrow().type_())?;
            let new_params = ctx.params_to_mono(rt, sig.borrow().params())?;
            let new_val = match val.borrow().view() {
                LcnfDeclValueView::Code(c) => {
                    let nc = ctx.code_to_mono(rt, c.code())?;
                    if nc.borrow().same(c.code()) {
                        val.clone()
                    } else {
                        Obj::<LcnfDeclValue>::code(nc)
                    }
                }
                LcnfDeclValueView::Extern(_) => val.clone(),
            };
            Ok((new_type, new_params, new_val))
        })();
        let (new_type, new_params, new_val) = match res {
            Ok(v) => v,
            Err(MonoErr::Bail) => {
                drop(ctx);
                core_st.modify(rt, |_| (saved_core, ()))?;
                return rt.fallback_fn((decl, compiler_ctx, compiler_st, core_ctx, core_st, w));
            }
            Err(MonoErr::Trap(t)) => return Err(t),
        };
        drop(saved_core);
        ctx.overlay.flush(rt, compiler_st, core_st)?;
        let new_sig = Obj::<LcnfSignature>::new(
            sig.borrow().name().to_owned(),
            Obj::list_of(std::iter::empty()),
            new_type,
            new_params,
            sig.borrow().safe(),
        );
        let new_decl = Obj::<LcnfDecl>::new(
            new_sig,
            new_val,
            decl.borrow().recursive(),
            decl.borrow().inline_attr().to_owned(),
        );
        let save_res = lean_rt::calls::lcnf_decl_save_mono(rt, new_decl.clone(), core_ctx, core_st, Erased)?;
        if matches!(save_res.borrow().view(), EstOutView::Error(_)) {
            return Ok(save_res.erase().downcast().map_err(Trap)?);
        }
        Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(new_decl))
    }
}

// ---------------------------------------------------------------------------
// Pass 3: Lean.Compiler.LCNF.Decl.extractClosed
// ---------------------------------------------------------------------------

#[inline]
fn is_irrelevant_arg(arg: Ref<'_, LcnfArg>) -> bool {
    matches!(arg.view(), LcnfArgView::Erased | LcnfArgView::Type(_))
}

fn code_depends_on_set(code: Ref<'_, LcnfCode>, set: &FVarMap<()>) -> bool {
    if set.is_empty() {
        return false;
    }
    let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
    stack.push(code);
    while let Some(cur) = stack.pop() {
        match cur.view() {
            LcnfCodeView::Let(c) => {
                if let_value_depends_on_set(c.decl().value(), set) {
                    return true;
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
                let cases = c.cases();
                if set.get(cases.discr()).is_some() {
                    return true;
                }
                for alt in cases.alts().iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => stack.push(a.code()),
                        LcnfAltView::Default(d) => stack.push(d.code()),
                        LcnfAltView::CtorAlt(a) => stack.push(a.code()),
                    }
                }
            }
            LcnfCodeView::Jmp(j) => {
                if set.get(j.fvar_id()).is_some() || args_depend_on_set(j.args(), set) {
                    return true;
                }
            }
            LcnfCodeView::Return(r) => {
                if set.get(r.fvar_id()).is_some() {
                    return true;
                }
            }
            LcnfCodeView::Unreach(_) => {}
            _ => return true,
        }
    }
    false
}

#[inline]
fn args_depend_on_set(args: Ref<'_, Array<LcnfArg>>, set: &FVarMap<()>) -> bool {
    for a in args.iter() {
        if let LcnfArgView::Fvar(f) = a.view() {
            if set.get(f.fvar_id()).is_some() {
                return true;
            }
        }
    }
    false
}

#[inline]
fn let_value_depends_on_set(val: Ref<'_, LcnfLetValue>, set: &FVarMap<()>) -> bool {
    match val.view() {
        LcnfLetValueView::Const(c) => args_depend_on_set(c.args(), set),
        LcnfLetValueView::Fvar(f) => {
            set.get(f.fvar_id()).is_some() || args_depend_on_set(f.args(), set)
        }
        LcnfLetValueView::Proj(p) => set.get(p.struct_()).is_some(),
        LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => false,
        _ => true,
    }
}

struct ExtractClosedCtx<'a> {
    overlay: PureOverlay,
    base_name: Obj<Name>,
    scc_names: SmallVec<[Obj<Name>; 4]>,
    env_obj: Obj<Any>,
    exporting: bool,
    core_ctx: Ref<'a, CoreContext>,
    core_st: Ref<'a, StRef<CoreState>>,
    fvar_decision_cache: FVarMap<bool>,
    decls: Vec<Obj<LcnfDecl>>,
    empty_name_arr: Obj<Array<Name>>,
}

impl<'a> ExtractClosedCtx<'a> {
    fn check_const_flags<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        name: Ref<'_, Name>,
        args: Ref<'_, Array<LcnfArg>>,
        is_root: bool,
    ) -> MonoR<bool> {
        // Check SCC membership
        for s in &self.scc_names {
            if s.borrow().same(name) || lean_rt::name::eq(s.borrow(), name) {
                return Ok(false);
            }
        }
        if env::compiler::has_never_extract(rt, self.env_obj.borrow(), name.erase())? {
            return Ok(false);
        }
        if !is_root {
            return Ok(true);
        }
        let native_name = syntax::native_name_ref(&mut rt.host, name);
        let saved_view = rt.elab().m.enter_view(self.exporting);
        let const_ok = {
            let m = &rt.elab().m;
            match m.find(native_name) {
                Some(info) => match &info.kind {
                    ConstKind::Def { .. } => matches!(m.st_ref().get(info.ty), NativeE::Pi(..)),
                    ConstKind::Ctor { .. } => !args.iter().all(is_irrelevant_arg),
                    _ => true,
                },
                None => true,
            }
        };
        rt.elab().m.leave_view(saved_view);
        if !const_ok {
            return Ok(false);
        }
        let Some(meta_opt) =
            env::compiler::lookup_decl_meta_in_env(rt, self.env_obj.borrow(), name, 1)?
        else {
            return Err(MonoErr::Bail);
        };
        if let Some((arity, _, _)) = meta_opt {
            if arity == 0 {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn should_extract_arg<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        arg: Ref<'_, LcnfArg>,
    ) -> MonoR<bool> {
        match arg.view() {
            LcnfArgView::Fvar(f) => self.should_extract_fvar(rt, f.fvar_id()),
            LcnfArgView::Type(_) | LcnfArgView::Erased => Ok(true),
        }
    }

    fn should_extract_args<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        args: Ref<'_, Array<LcnfArg>>,
    ) -> MonoR<bool> {
        for a in args.iter() {
            if !self.should_extract_arg(rt, a)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn should_extract_fvar<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        fv: Ref<'_, FVarId>,
    ) -> MonoR<bool> {
        if let Some(&res) = self.fvar_decision_cache.get(fv) {
            return Ok(res);
        }
        let res = if let Some(ld) = self.overlay.find_let(fv).map(|d| d.to_owned()) {
            self.should_extract_let_value(rt, false, ld.borrow().value())?
        } else {
            false
        };
        self.fvar_decision_cache.insert(fv.to_owned(), res);
        Ok(res)
    }

    fn should_extract_let_value<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        is_root: bool,
        val: Ref<'_, LcnfLetValue>,
    ) -> MonoR<bool> {
        match val.view() {
            LcnfLetValueView::Lit(l) => match l.value().view() {
                LcnfLitValueView::Str(_) => Ok(true),
                LcnfLitValueView::Nat(n) => {
                    if !is_root {
                        Ok(true)
                    } else {
                        Ok(n.val().to_machine::<u64>().map_or(true, |x| x >= (1u64 << 63)))
                    }
                }
                _ => Ok(!is_root),
            },
            LcnfLetValueView::Erased => Ok(!is_root),
            LcnfLetValueView::Const(c) => {
                let name = c.decl_name();
                let args = c.args();
                if !self.check_const_flags(rt, name, args, is_root)? {
                    return Ok(false);
                }
                self.should_extract_args(rt, args)
            }
            LcnfLetValueView::Fvar(f) => {
                if !self.should_extract_fvar(rt, f.fvar_id())? {
                    return Ok(false);
                }
                self.should_extract_args(rt, f.args())
            }
            LcnfLetValueView::Proj(p) => self.should_extract_fvar(rt, p.struct_()),
            _ => Err(MonoErr::Bail),
        }
    }

    fn search_array_literal<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl: Ref<'_, LcnfLetDecl>,
        k: Ref<'_, LcnfCode>,
    ) -> MonoR<Option<(Obj<LcnfLetDecl>, Obj<LcnfCode>)>> {
        let LcnfLetValueView::Const(c) = decl.value().view() else {
            return Ok(None);
        };
        if !is_name_2(c.decl_name(), "Array", "push") || c.args().len() != 3 {
            return Ok(None);
        }
        let LcnfArgView::Fvar(pf) = c.args().get(1).unwrap().view() else {
            return Ok(None);
        };
        let parent_id = pf.fvar_id();
        let Some(parent_decl) = self.overlay.find_let(parent_id).map(|d| d.to_owned()) else {
            return Ok(None);
        };
        let size_fvar = match parent_decl.borrow().value().view() {
            LcnfLetValueView::Const(pc)
                if pc.args().len() == 2
                    && (is_name_2(pc.decl_name(), "Array", "mkEmpty")
                        || is_name_2(pc.decl_name(), "Array", "emptyWithCapacity")) =>
            {
                match pc.args().get(1).unwrap().view() {
                    LcnfArgView::Fvar(sf) => sf.fvar_id().to_owned(),
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        let Some(size_decl) = self.overlay.find_let(size_fvar.borrow()).map(|d| d.to_owned()) else {
            return Ok(None);
        };
        let size = match size_decl.borrow().value().view() {
            LcnfLetValueView::Lit(l) => match l.value().view() {
                LcnfLitValueView::Nat(n) => match n.val().to_machine::<usize>() {
                    Some(sz) if sz > 0 => sz,
                    _ => return Ok(None),
                },
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };

        let mut prev_arr_id = parent_decl.borrow().fvar_id().to_owned();
        let mut cur_decl = decl.to_owned();
        let mut cur_k = k.to_owned();
        let mut illegal_set: FVarMap<()> = FVarMap::new();
        let mut rem = size;

        loop {
            let (arr_id, elem_arg) = match cur_decl.borrow().value().view() {
                LcnfLetValueView::Const(cc)
                    if cc.args().len() == 3 && is_name_2(cc.decl_name(), "Array", "push") =>
                {
                    let LcnfArgView::Fvar(af) = cc.args().get(1).unwrap().view() else {
                        return Ok(None);
                    };
                    (af.fvar_id().to_owned(), cc.args().get(2).unwrap().to_owned())
                }
                _ => return Ok(None),
            };
            if !arr_id.borrow().same(prev_arr_id.borrow())
                && !lean_rt::name::eq(arr_id.borrow(), prev_arr_id.borrow())
            {
                return Ok(None);
            }
            if !self.should_extract_arg(rt, elem_arg.borrow())? {
                return Ok(None);
            }
            rem -= 1;
            if rem != 0 {
                illegal_set.insert(cur_decl.borrow().fvar_id().to_owned(), ());
                let (next_decl, next_k) = match cur_k.borrow().view() {
                    LcnfCodeView::Let(lc) => (lc.decl().to_owned(), lc.k().to_owned()),
                    _ => return Ok(None),
                };
                prev_arr_id = cur_decl.borrow().fvar_id().to_owned();
                cur_decl = next_decl;
                cur_k = next_k;
            } else {
                // Check for optional trailing `ByteArray.mk` / `FloatArray.mk`.
                if let LcnfCodeView::Let(lc) = cur_k.borrow().view() {
                    let nd = lc.decl();
                    if let LcnfLetValueView::Const(nc) = nd.value().view() {
                        if nc.args().len() == 1
                            && (is_name_2(nc.decl_name(), "ByteArray", "mk")
                                || is_name_2(nc.decl_name(), "FloatArray", "mk"))
                        {
                            if let LcnfArgView::Fvar(af) = nc.args().get(0).unwrap().view() {
                                if af.fvar_id().same(cur_decl.borrow().fvar_id())
                                    || lean_rt::name::eq(af.fvar_id(), cur_decl.borrow().fvar_id())
                                {
                                    illegal_set.insert(cur_decl.borrow().fvar_id().to_owned(), ());
                                    let nk = lc.k().to_owned();
                                    let nd_owned = nd.to_owned();
                                    if code_depends_on_set(nk.borrow(), &illegal_set) {
                                        return Ok(None);
                                    }
                                    return Ok(Some((nd_owned, nk)));
                                }
                            }
                        }
                    }
                }
                if code_depends_on_set(cur_k.borrow(), &illegal_set) {
                    return Ok(None);
                }
                return Ok(Some((cur_decl, cur_k)));
            }
        }
    }

    fn collect_extract_let_value(&self, val: Ref<'_, LcnfLetValue>, out: &mut Vec<Obj<LcnfLetDecl>>) {
        match val.view() {
            LcnfLetValueView::Const(c) => {
                for a in c.args().iter() {
                    if let LcnfArgView::Fvar(f) = a.view() {
                        self.collect_extract_fvar(f.fvar_id(), out);
                    }
                }
            }
            LcnfLetValueView::Fvar(f) => {
                self.collect_extract_fvar(f.fvar_id(), out);
                for a in f.args().iter() {
                    if let LcnfArgView::Fvar(af) = a.view() {
                        self.collect_extract_fvar(af.fvar_id(), out);
                    }
                }
            }
            LcnfLetValueView::Proj(p) => {
                self.collect_extract_fvar(p.struct_(), out);
            }
            LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => {}
            _ => {}
        }
    }

    fn collect_extract_fvar(&self, fv: Ref<'_, FVarId>, out: &mut Vec<Obj<LcnfLetDecl>>) {
        if let Some(ld) = self.overlay.find_let(fv).map(|d| d.to_owned()) {
            out.push(ld.clone());
            self.collect_extract_let_value(ld.borrow().value(), out);
        }
    }

    fn internalize_arg(arg: Ref<'_, LcnfArg>, subst: &FVarMap<Obj<FVarId>>) -> Obj<LcnfArg> {
        match arg.view() {
            LcnfArgView::Fvar(f) => {
                if let Some(new_fv) = subst.get(f.fvar_id()) {
                    Obj::<LcnfArg>::fvar(new_fv.clone())
                } else {
                    arg.to_owned()
                }
            }
            LcnfArgView::Erased | LcnfArgView::Type(_) => arg.to_owned(),
        }
    }

    fn internalize_args(
        args: Ref<'_, Array<LcnfArg>>,
        subst: &FVarMap<Obj<FVarId>>,
    ) -> Obj<Array<LcnfArg>> {
        if args.is_empty() || subst.is_empty() {
            return args.to_owned();
        }
        let mut changed = false;
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len());
        for a in args.iter() {
            let na = Self::internalize_arg(a, subst);
            if !na.borrow().same(a) {
                changed = true;
            }
            out.push(na);
        }
        if !changed {
            args.to_owned()
        } else {
            Obj::array_of(out.into_iter())
        }
    }

    fn internalize_let_value(
        val: Ref<'_, LcnfLetValue>,
        subst: &FVarMap<Obj<FVarId>>,
    ) -> MonoR<Obj<LcnfLetValue>> {
        match val.view() {
            LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => Ok(val.to_owned()),
            LcnfLetValueView::Const(c) => {
                let na = Self::internalize_args(c.args(), subst);
                if na.borrow().same(c.args()) {
                    Ok(val.to_owned())
                } else {
                    Ok(Obj::<LcnfLetValue>::const_(
                        c.decl_name().to_owned(),
                        c.us().to_owned(),
                        na,
                    ))
                }
            }
            LcnfLetValueView::Fvar(f) => {
                let fv = f.fvar_id();
                let new_fv = subst.get(fv).cloned().unwrap_or_else(|| fv.to_owned());
                let na = Self::internalize_args(f.args(), subst);
                if new_fv.borrow().same(fv) && na.borrow().same(f.args()) {
                    Ok(val.to_owned())
                } else {
                    Ok(Obj::<LcnfLetValue>::fvar(new_fv, na))
                }
            }
            LcnfLetValueView::Proj(p) => {
                let fv = p.struct_();
                if let Some(new_fv) = subst.get(fv) {
                    Ok(Obj::<LcnfLetValue>::proj(
                        p.type_name().to_owned(),
                        p.idx().to_owned(),
                        new_fv.clone(),
                    ))
                } else {
                    Ok(val.to_owned())
                }
            }
            _ => Err(MonoErr::Bail),
        }
    }

    fn perform_extraction<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl: Ref<'_, LcnfLetDecl>,
    ) -> MonoR<Obj<Name>> {
        let mut raw_decls: Vec<Obj<LcnfLetDecl>> = Vec::new();
        self.collect_extract_let_value(decl.value(), &mut raw_decls);
        raw_decls.reverse();
        raw_decls.push(decl.to_owned());

        let mut subst: FVarMap<Obj<FVarId>> = FVarMap::new();
        let mut int_decls: Vec<Obj<LcnfLetDecl>> = Vec::with_capacity(raw_decls.len());
        for d in &raw_decls {
            let dr = d.borrow();
            // Mono types contain no fvars; bail defensively if one ever does.
            if terms::has_fvar(rt, dr.type_())? {
                return Err(MonoErr::Bail);
            }
            let bn = match dr.binder_name().view() {
                NameView::Num(n) => self.overlay.mk_fresh_binder_name(n.pre().to_owned()),
                _ => dr.binder_name().to_owned(),
            };
            let new_val = Self::internalize_let_value(dr.value(), &subst)?;
            let new_fv = self.overlay.mk_fresh_fvar_id();
            subst.insert(dr.fvar_id().to_owned(), new_fv.clone());
            let nd = Obj::<LcnfLetDecl>::new(new_fv, bn, dr.type_().to_owned(), new_val);
            self.overlay.add_let_fresh(nd.clone());
            int_decls.push(nd);
        }

        let last_fv = int_decls.last().unwrap().borrow().fvar_id().to_owned();
        let mut closed_code = Obj::<LcnfCode>::return_(last_fv);
        for d in int_decls.into_iter().rev() {
            closed_code = Obj::<LcnfCode>::let_(d, closed_code);
        }

        let closed_expr =
            lean_rt::calls::lcnf_code_to_expr(rt, 0, closed_code.clone(), self.empty_name_arr.borrow())?;
        let existing = lean_rt::calls::lcnf_get_closed_term_name(
            rt,
            self.env_obj.clone(),
            closed_expr.borrow(),
        )?;
        if let Some(closed_name) = existing.borrow().get() {
            let name = closed_name.to_owned();
            self.overlay.erase_code(closed_code.borrow());
            return Ok(name);
        }

        let suffix = format!("_closed_{}", self.decls.len());
        let suffix = Obj::<Name>::str(Obj::anonymous_impl(), Obj::string_of(&suffix));
        let name = lean_rt::calls::append_name(rt, self.base_name.clone(), suffix)?;
        let new_env = lean_rt::calls::lcnf_cache_closed_term_name(
            rt,
            self.env_obj.clone(),
            closed_expr,
            name.clone(),
        )?;
        self.core_st.modify(rt, |st| {
            let mut m = st.into_mut();
            m.set_env(new_env);
            (m.into_obj(), ())
        })?;
        let closed_sig = Obj::<LcnfSignature>::new(
            name.clone(),
            Obj::list_of(std::iter::empty()),
            decl.type_().to_owned(),
            Obj::array_of(std::iter::empty()),
            true,
        );
        let closed_decl = Obj::<LcnfDecl>::new(
            closed_sig,
            Obj::<LcnfDeclValue>::code(closed_code),
            false,
            Obj::some(Obj::<LcnfInlineAttributeKind>::noinline()),
        );
        let save_res = lean_rt::calls::lcnf_decl_save_mono(
            rt,
            closed_decl.clone(),
            self.core_ctx,
            self.core_st,
            Erased,
        )?;
        if matches!(save_res.borrow().view(), EstOutView::Error(_)) {
            return Err(MonoErr::Trap(Trap("lcnf_decl_save_mono failed".into())));
        }
        self.env_obj = self.core_st.with_value(rt, |st| st.env().to_owned());
        self.decls.push(closed_decl);
        Ok(name)
    }

    fn visit_code<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        code: Ref<'_, LcnfCode>,
    ) -> MonoR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let decl = c.decl();
                let k = c.k();
                // Special case: `Array.mkEmpty` / `Array.emptyWithCapacity` with literal size
                if let LcnfLetValueView::Const(cv) = decl.value().view() {
                    if cv.args().len() == 2
                        && (is_name_2(cv.decl_name(), "Array", "mkEmpty")
                            || is_name_2(cv.decl_name(), "Array", "emptyWithCapacity"))
                    {
                        if let LcnfArgView::Fvar(sf) = cv.args().get(1).unwrap().view() {
                            if let Some(sdecl) =
                                self.overlay.find_let(sf.fvar_id()).map(|d| d.to_owned())
                            {
                                if let LcnfLetValueView::Lit(l) = sdecl.borrow().value().view() {
                                    if let LcnfLitValueView::Nat(n) = l.value().view() {
                                        if n.val().to_machine::<u64>() == Some(0) {
                                            let name = self.perform_extraction(rt, decl)?;
                                            let new_decl = Obj::<LcnfLetDecl>::new(
                                                decl.fvar_id().to_owned(),
                                                decl.binder_name().to_owned(),
                                                decl.type_().to_owned(),
                                                Obj::<LcnfLetValue>::const_(
                                                    name,
                                                    Obj::list_of(std::iter::empty()),
                                                    Obj::array_of(std::iter::empty()),
                                                ),
                                            );
                                            self.overlay.add_let_update(new_decl.clone());
                                            let nk = self.visit_code(rt, k)?;
                                            return Ok(Obj::<LcnfCode>::let_(new_decl, nk));
                                        } else {
                                            let nk = self.visit_code(rt, k)?;
                                            if nk.borrow().same(k) {
                                                return Ok(code.to_owned());
                                            }
                                            return Ok(Obj::<LcnfCode>::let_(decl.to_owned(), nk));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                // visitLetDefault
                if let Some((arr_decl, arr_k)) = self.search_array_literal(rt, decl, k)? {
                    let name = self.perform_extraction(rt, arr_decl.borrow())?;
                    let new_decl = Obj::<LcnfLetDecl>::new(
                        arr_decl.borrow().fvar_id().to_owned(),
                        arr_decl.borrow().binder_name().to_owned(),
                        arr_decl.borrow().type_().to_owned(),
                        Obj::<LcnfLetValue>::const_(
                            name,
                            Obj::list_of(std::iter::empty()),
                            Obj::array_of(std::iter::empty()),
                        ),
                    );
                    self.overlay.add_let_update(new_decl.clone());
                    let nk = self.visit_code(rt, arr_k.borrow())?;
                    Ok(Obj::<LcnfCode>::let_(new_decl, nk))
                } else if self.should_extract_let_value(rt, true, decl.value())? {
                    let name = self.perform_extraction(rt, decl)?;
                    let new_decl = Obj::<LcnfLetDecl>::new(
                        decl.fvar_id().to_owned(),
                        decl.binder_name().to_owned(),
                        decl.type_().to_owned(),
                        Obj::<LcnfLetValue>::const_(
                            name,
                            Obj::list_of(std::iter::empty()),
                            Obj::array_of(std::iter::empty()),
                        ),
                    );
                    self.overlay.add_let_update(new_decl.clone());
                    let nk = self.visit_code(rt, k)?;
                    Ok(Obj::<LcnfCode>::let_(new_decl, nk))
                } else {
                    let nk = self.visit_code(rt, k)?;
                    if nk.borrow().same(k) {
                        Ok(code.to_owned())
                    } else {
                        Ok(Obj::<LcnfCode>::let_(decl.to_owned(), nk))
                    }
                }
            }
            LcnfCodeView::Fun(c) => {
                let decl = c.decl();
                let k = c.k();
                let new_val = self.visit_code(rt, decl.value())?;
                let new_decl = if new_val.borrow().same(decl.value()) {
                    decl.to_owned()
                } else {
                    let d = Obj::<LcnfFunDecl>::new(
                        decl.fvar_id().to_owned(),
                        decl.binder_name().to_owned(),
                        decl.params().to_owned(),
                        decl.type_().to_owned(),
                        new_val,
                    );
                    self.overlay.add_fun_update(d.clone());
                    d
                };
                let nk = self.visit_code(rt, k)?;
                if new_decl.borrow().same(decl) && nk.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::fun(new_decl, nk))
                }
            }
            LcnfCodeView::Jp(c) => {
                let decl = c.decl();
                let k = c.k();
                let new_val = self.visit_code(rt, decl.value())?;
                let new_decl = if new_val.borrow().same(decl.value()) {
                    decl.to_owned()
                } else {
                    let d = Obj::<LcnfFunDecl>::new(
                        decl.fvar_id().to_owned(),
                        decl.binder_name().to_owned(),
                        decl.params().to_owned(),
                        decl.type_().to_owned(),
                        new_val,
                    );
                    self.overlay.add_fun_update(d.clone());
                    d
                };
                let nk = self.visit_code(rt, k)?;
                if new_decl.borrow().same(decl) && nk.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::jp(new_decl, nk))
                }
            }
            LcnfCodeView::Cases(c) => {
                let cases = c.cases();
                let mut changed = false;
                let mut new_alts: SmallVec<[Obj<LcnfAlt>; 4]> =
                    SmallVec::with_capacity(cases.alts().len());
                for alt in cases.alts().iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            let nk = self.visit_code(rt, a.code())?;
                            if nk.borrow().same(a.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::alt(
                                    a.ctor_name().to_owned(),
                                    a.params().to_owned(),
                                    nk,
                                ));
                            }
                        }
                        LcnfAltView::Default(d) => {
                            let nk = self.visit_code(rt, d.code())?;
                            if nk.borrow().same(d.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::CtorAlt(_) => return Err(MonoErr::Bail),
                    }
                }
                if !changed {
                    Ok(code.to_owned())
                } else {
                    let nc = Obj::<LcnfCases>::new(
                        cases.type_name().to_owned(),
                        cases.result_type().to_owned(),
                        cases.discr().to_owned(),
                        Obj::array_of(new_alts.into_iter()),
                    );
                    Ok(Obj::<LcnfCode>::cases(nc))
                }
            }
            LcnfCodeView::Jmp(_) | LcnfCodeView::Return(_) | LcnfCodeView::Unreach(_) => {
                Ok(code.to_owned())
            }
            _ => Err(MonoErr::Bail),
        }
    }
}

lean_rt::prim! {
    fn lcnf_decl_extract_closed[C: Core](rt: H<C>) for lean_rt::overrides::LcnfDeclExtractClosed => (decl, scc_decls, compiler_ctx, compiler_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Array<LcnfDecl>>> {
        let code_obj = match decl.borrow().value().view() {
            LcnfDeclValueView::Code(c) => c.code().to_owned(),
            LcnfDeclValueView::Extern(_) => {
                return Ok(Obj::<EstOut<Any, Any, Array<LcnfDecl>>>::ok(Obj::array_of(
                    [decl].into_iter(),
                )));
            }
        };
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decl, scc_decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
        }
        let exporting = checked_env.exporting();
        let Some(overlay) = PureOverlay::from_state(rt, compiler_st, core_st) else {
            return rt.fallback_fn((decl, scc_decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
        };
        let scc_names: SmallVec<[Obj<Name>; 4]> = scc_decls
            .borrow()
            .iter()
            .map(|d| d.to_signature().name().to_owned())
            .collect();
        let base_name = decl.borrow().to_signature().name().to_owned();
        let saved_env = env_obj.clone();
        let mut ctx = ExtractClosedCtx {
            overlay,
            base_name,
            scc_names,
            env_obj,
            exporting,
            core_ctx,
            core_st,
            fvar_decision_cache: FVarMap::new(),
            decls: Vec::new(),
            empty_name_arr: Obj::array_of(std::iter::empty()),
        };
        let new_code = match ctx.visit_code(rt, code_obj.borrow()) {
            Ok(c) => c,
            Err(MonoErr::Bail) => {
                drop(ctx);
                // Restore core_st.env in case a partial extraction mutated it before bailing.
                core_st.modify(rt, |st| {
                    let mut m = st.into_mut();
                    m.set_env(saved_env);
                    (m.into_obj(), ())
                })?;
                return rt.fallback_fn((decl, scc_decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
            }
            Err(MonoErr::Trap(t)) => return Err(t),
        };
        drop(saved_env);
        ctx.overlay.flush(rt, compiler_st, core_st)?;
        let mut out_decl = if new_code.borrow().same(code_obj.borrow()) {
            decl
        } else {
            let mut dm = decl.into_mut();
            dm.set_value(Obj::<LcnfDeclValue>::code(new_code));
            dm.into_obj()
        };
        if !ctx.decls.is_empty() {
            let elim = lean_rt::calls::lcnf_decl_elim_dead_vars(
                rt,
                0,
                out_decl,
                compiler_ctx,
                compiler_st,
                core_ctx,
                core_st,
                Erased,
            )?;
            match elim.borrow().view() {
                EstOutView::Ok(ok) => out_decl = ok.field0().to_owned(),
                EstOutView::Error(_) => return Ok(elim.erase().downcast().map_err(Trap)?),
            }
        }
        let mut res_decls = ctx.decls;
        res_decls.push(out_decl);
        Ok(Obj::<EstOut<Any, Any, Array<LcnfDecl>>>::ok(Obj::array_of(
            res_decls.into_iter(),
        )))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(lcnf_struct_proj_cases_visit_decl::<C>());
    rt.over_sig(lcnf_decl_to_mono::<C>());
    rt.over_sig(lcnf_decl_extract_closed::<C>());
}
