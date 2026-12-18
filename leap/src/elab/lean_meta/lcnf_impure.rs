#![forbid(unsafe_code)]

//! Native port of `Lean.Compiler.LCNF.Decl.toImpure`.

use crate::core::Core;
use crate::env::Kind as ConstKind;
use crate::name::Name as NativeName;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, Nat, Opt, StRef};
use lean_rt::views::{
    CompilerMState, CoreContext, CoreState, EstOut, EstOutView, Expr, ExprView, FVarId, LcnfAlt,
    LcnfAltView, LcnfArg, LcnfArgView, LcnfCases, LcnfCode, LcnfCodeView, LcnfCompilerContext,
    LcnfCacheAuxDeclResultView, LcnfCtorFieldInfo, LcnfCtorFieldInfoView, LcnfCtorInfo, LcnfCtorLayout, LcnfDecl,
    LcnfDeclValue, LcnfDeclValueView, LcnfFunDecl, LcnfLetDecl, LcnfLetValue, LcnfLetValueView,
    LcnfLitValue, LcnfLitValueView, LcnfParam, LcnfSignature, Name, NameView,
};
use smallvec::SmallVec;

use super::env::{self, Env};
use super::lcnf_simp::{FVarMap, ImpureOverlay};
use super::lend::Lend as _;
use super::{lcnf_types, syntax, terms, MetaHost};

type H<C> = MetaHost<C>;

enum ImpErr {
    Bail,
    Trap(Trap),
}

impl From<Trap> for ImpErr {
    fn from(t: Trap) -> Self {
        ImpErr::Trap(t)
    }
}

type ImpR<T> = Result<T, ImpErr>;

#[inline]
fn is_name_1(n: Ref<'_, Name>, a: &str) -> bool {
    match n.view() {
        NameView::Str(s) => {
            matches!(s.pre().view(), NameView::Anonymous) && s.str().bytes() == a.as_bytes()
        }
        _ => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ImpKind {
    Object,
    TObject,
    Tagged,
    Erased,
    Void,
    UInt8,
    UInt16,
    UInt32,
    UInt64,
    USize,
    Float,
    Float32,
    Other,
}

fn classify_impure_type<C: Core>(rt: &mut Rt<H<C>>, ty: Ref<'_, Expr>) -> R<ImpKind> {
    if let ExprView::Const(c) = ty.view(rt)? {
        if let NameView::Str(s) = c.decl_name(rt)?.view() {
            if matches!(s.pre().view(), NameView::Anonymous) {
                return Ok(match s.str().bytes() {
                    b"obj" => ImpKind::Object,
                    b"tobj" => ImpKind::TObject,
                    b"tagged" => ImpKind::Tagged,
                    b"lcErased" => ImpKind::Erased,
                    b"lcVoid" => ImpKind::Void,
                    b"UInt8" => ImpKind::UInt8,
                    b"UInt16" => ImpKind::UInt16,
                    b"UInt32" => ImpKind::UInt32,
                    b"UInt64" => ImpKind::UInt64,
                    b"USize" => ImpKind::USize,
                    b"Float" => ImpKind::Float,
                    b"Float32" => ImpKind::Float32,
                    _ => ImpKind::Other,
                });
            }
        }
    }
    Ok(ImpKind::Other)
}

#[inline]
fn is_scalar_kind(k: ImpKind) -> bool {
    matches!(
        k,
        ImpKind::Float
            | ImpKind::Float32
            | ImpKind::UInt8
            | ImpKind::UInt16
            | ImpKind::UInt32
            | ImpKind::UInt64
            | ImpKind::USize
    )
}

#[inline]
fn is_void_or_erased_kind(k: ImpKind) -> bool {
    matches!(k, ImpKind::Void | ImpKind::Erased)
}

struct ImpureTypeConsts {
    object: Option<Obj<Expr>>,
    tobject: Option<Obj<Expr>>,
    tagged: Option<Obj<Expr>>,
    void: Option<Obj<Expr>>,
    uint8: Option<Obj<Expr>>,
    uint16: Option<Obj<Expr>>,
    uint32: Option<Obj<Expr>>,
    uint64: Option<Obj<Expr>>,
    usize_: Option<Obj<Expr>>,
    float: Option<Obj<Expr>>,
    float32: Option<Obj<Expr>>,
}

impl ImpureTypeConsts {
    fn new() -> Self {
        Self {
            object: None,
            tobject: None,
            tagged: None,
            void: None,
            uint8: None,
            uint16: None,
            uint32: None,
            uint64: None,
            usize_: None,
            float: None,
            float32: None,
        }
    }

    fn get_or_mk<C: Core>(
        slot: &mut Option<Obj<Expr>>,
        rt: &mut Rt<H<C>>,
        name: &str,
    ) -> R<Obj<Expr>> {
        if let Some(ref e) = *slot {
            return Ok(e.clone());
        }
        let e = terms::mk_const(rt, Obj::<Name>::of_str(name), Obj::list_of(std::iter::empty()))?;
        *slot = Some(e.clone());
        Ok(e)
    }

    fn object<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        Self::get_or_mk(&mut self.object, rt, "obj")
    }
    fn tobject<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        Self::get_or_mk(&mut self.tobject, rt, "tobj")
    }
    fn tagged<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        Self::get_or_mk(&mut self.tagged, rt, "tagged")
    }
    fn void<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        Self::get_or_mk(&mut self.void, rt, "lcVoid")
    }
    fn uint8<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        Self::get_or_mk(&mut self.uint8, rt, "UInt8")
    }
    fn uint16<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        Self::get_or_mk(&mut self.uint16, rt, "UInt16")
    }
    fn uint32<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        Self::get_or_mk(&mut self.uint32, rt, "UInt32")
    }
    fn uint64<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        Self::get_or_mk(&mut self.uint64, rt, "UInt64")
    }
    fn usize_<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        Self::get_or_mk(&mut self.usize_, rt, "USize")
    }
    fn float<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        Self::get_or_mk(&mut self.float, rt, "Float")
    }
    fn float32<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        Self::get_or_mk(&mut self.float32, rt, "Float32")
    }

    fn boxed<C: Core>(&mut self, rt: &mut Rt<H<C>>, ty: Ref<'_, Expr>) -> R<Obj<Expr>> {
        match classify_impure_type(rt, ty)? {
            ImpKind::Object | ImpKind::Float | ImpKind::Float32 | ImpKind::UInt64 => {
                self.object(rt)
            }
            ImpKind::Void | ImpKind::Tagged | ImpKind::UInt8 | ImpKind::UInt16 => self.tagged(rt),
            _ => self.tobject(rt),
        }
    }
}

type SpillDecls = SmallVec<[Obj<LcnfLetDecl>; 2]>;

fn spill_depth(field: Ref<'_, LcnfCtorFieldInfo>) -> ImpR<usize> {
    match field.view() {
        LcnfCtorFieldInfoView::Spilled(s) => s.depth().to_machine::<usize>().ok_or(ImpErr::Bail),
        _ => Ok(0),
    }
}

fn attach_spills(spills: SpillDecls, mut code: Obj<LcnfCode>) -> Obj<LcnfCode> {
    for decl in spills.into_iter().rev() {
        code = Obj::<LcnfCode>::let_(decl, code);
    }
    code
}

struct ToImpureCtx<'a, 'e> {
    overlay: ImpureOverlay,
    consts: ImpureTypeConsts,
    env_obj: Obj<Any>,
    checked_env: Env<'e>,
    triv_ext: Ref<'static>,
    core_ctx: Ref<'a, CoreContext>,
    core_st: Ref<'a, StRef<CoreState>>,
    subst: FVarMap<Obj<LcnfArg>>,
    jp_param_mask: FVarMap<SmallVec<[bool; 8]>>,
}

impl<'a, 'e> ToImpureCtx<'a, 'e> {
    fn builtin_impure_type<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        name: Ref<'_, Name>,
    ) -> R<Option<Obj<Expr>>> {
        if let NameView::Str(s) = name.view() {
            if matches!(s.pre().view(), NameView::Anonymous) {
                return Ok(match s.str().bytes() {
                    b"UInt8" => Some(self.consts.uint8(rt)?),
                    b"UInt16" => Some(self.consts.uint16(rt)?),
                    b"UInt32" => Some(self.consts.uint32(rt)?),
                    b"UInt64" => Some(self.consts.uint64(rt)?),
                    b"USize" => Some(self.consts.usize_(rt)?),
                    b"Float" => Some(self.consts.float(rt)?),
                    b"Float32" => Some(self.consts.float32(rt)?),
                    b"lcErased" => Some(self.overlay.erased_expr(rt)?),
                    b"Int" => Some(self.consts.tobject(rt)?),
                    b"lcVoid" => Some(self.consts.void(rt)?),
                    _ => None,
                });
            }
        }
        Ok(None)
    }

    fn has_trivial_impure_structure<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        type_name_lean: Ref<'_, Name>,
    ) -> ImpR<Option<(Obj<Name>, usize, usize)>> {
        if lcnf_types::is_runtime_builtin_lean_name(type_name_lean)
            || is_name_1(type_name_lean, "lcErased")
            || is_name_1(type_name_lean, "lcVoid")
            || is_name_1(type_name_lean, "lcAny")
        {
            return Ok(None);
        }
        let res = lean_rt::calls::lcnf_has_trivial_impure_structure(
            rt,
            type_name_lean.to_owned(),
            self.core_ctx,
            self.core_st,
            Erased,
        )?;
        let opt = match res.borrow().view() {
            EstOutView::Ok(ok) => ok.field0().to_owned(),
            EstOutView::Error(_) => return Err(ImpErr::Bail),
        };
        let entry = if let Some(info) = opt.borrow().get() {
            let Some(num_params) = info.num_params().to_machine::<usize>() else {
                return Err(ImpErr::Bail);
            };
            let Some(field_idx) = info.field_idx().to_machine::<usize>() else {
                return Err(ImpErr::Bail);
            };
            Some((info.ctor_name().to_owned(), num_params, field_idx))
        } else {
            None
        };
        Ok(entry)
    }

    fn name_to_impure_type<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        name: Ref<'_, Name>,
    ) -> ImpR<Obj<Expr>> {
        if let Some(ty) = self.builtin_impure_type(rt, name)? {
            return Ok(ty);
        }
        let native_name = syntax::native_name_ref(&mut rt.host, name);
        let saved_view = rt.elab().m.enter_view(self.checked_env.exporting());
        let is_induct = matches!(
            rt.elab().m.find(native_name).map(|i| &i.kind),
            Some(ConstKind::Induct { .. })
        );
        rt.elab().m.leave_view(saved_view);
        if !is_induct {
            return Ok(self.consts.tobject(rt)?);
        }
        let res = lean_rt::calls::lcnf_name_to_impure_type(
            rt,
            name.to_owned(),
            self.core_ctx,
            self.core_st,
            Erased,
        )?;
        let ty = match res.borrow().view() {
            EstOutView::Ok(ok) => ok.field0().to_owned(),
            EstOutView::Error(_) => return Err(ImpErr::Bail),
        };
        Ok(ty)
    }

    fn get_ctor_layout<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        ctor_name: Ref<'_, Name>,
    ) -> ImpR<Obj<LcnfCtorLayout>> {
        let res = lean_rt::calls::lcnf_get_ctor_layout(
            rt,
            ctor_name.to_owned(),
            self.core_ctx,
            self.core_st,
            Erased,
        )?;
        let layout = match res.borrow().view() {
            EstOutView::Ok(ok) => ok.field0().to_owned(),
            EstOutView::Error(_) => return Err(ImpErr::Bail),
        };
        Ok(layout)
    }

    fn is_any_producing_type<C: Core>(rt: &mut Rt<H<C>>, mut ty: Ref<'_, Expr>) -> R<bool> {
        loop {
            match ty.view(rt)? {
                ExprView::Const(c) => return Ok(is_name_1(c.decl_name(rt)?, "lcAny")),
                ExprView::ForallE(f) => ty = f.body(rt)?,
                _ => return Ok(false),
            }
        }
    }

    fn to_impure_type<C: Core>(&mut self, rt: &mut Rt<H<C>>, mut ty: Ref<'_, Expr>) -> ImpR<Obj<Expr>> {
        loop {
            match ty.view(rt)? {
                ExprView::Mdata(m) => {
                    let inner = m.expr(rt)?.to_owned();
                    return self.to_impure_type(rt, inner.borrow());
                }
                ExprView::ForallE(f) => {
                    let b = f.body(rt)?;
                    return if Self::is_any_producing_type(rt, b)? {
                        Ok(self.consts.tobject(rt)?)
                    } else {
                        Ok(self.consts.object(rt)?)
                    };
                }
                ExprView::Const(c) => {
                    let dn = c.decl_name(rt)?.to_owned();
                    return self.to_impure_type_app(rt, dn.borrow(), &[]);
                }
                ExprView::App(_) => {
                    let mut args: SmallVec<[Obj<Expr>; 6]> = SmallVec::new();
                    let mut cur = ty;
                    while let ExprView::App(a) = cur.view(rt)? {
                        args.push(a.arg(rt)?.to_owned());
                        cur = a.fn_(rt)?;
                    }
                    let ExprView::Const(c) = cur.view(rt)? else {
                        return Err(ImpErr::Bail);
                    };
                    let dn = c.decl_name(rt)?.to_owned();
                    args.reverse();
                    return self.to_impure_type_app(rt, dn.borrow(), &args);
                }
                _ => return Err(ImpErr::Bail),
            }
        }
    }

    fn to_impure_type_app<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl_name: Ref<'_, Name>,
        args: &[Obj<Expr>],
    ) -> ImpR<Obj<Expr>> {
        if let Some((ctor_name, num_params, field_idx)) =
            self.has_trivial_impure_structure(rt, decl_name)?
        {
            let Some(mono_ty) = lcnf_types::trivial_impure_field_mono_type(
                rt,
                self.checked_env,
                super::metam::CoreArgs { ctx: self.core_ctx, state: self.core_st },
                self.triv_ext,
                ctor_name.borrow(),
                num_params,
                field_idx,
                args,
            )? else {
                return Err(ImpErr::Bail);
            };
            return self.to_impure_type(rt, mono_ty.borrow());
        }
        self.name_to_impure_type(rt, decl_name)
    }

    fn lower_result_type<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        ty: Ref<'_, Expr>,
        mut arity: usize,
    ) -> ImpR<Obj<Expr>> {
        let mut cur = ty.to_owned();
        while arity > 0 {
            match cur.borrow().view(rt)? {
                ExprView::ForallE(f) => {
                    cur = f.body(rt)?.to_owned();
                    arity -= 1;
                }
                ExprView::Const(c) if is_name_1(c.decl_name(rt)?, "lcErased") => {
                    return Ok(self.overlay.erased_expr(rt)?);
                }
                _ => return Err(ImpErr::Bail),
            }
        }
        self.to_impure_type(rt, cur.borrow())
    }

    /// `normFVarImp` with `translator := true` (single lookup in `subst`).
    #[inline]
    fn norm_fvar(&self, fv: Ref<'_, FVarId>) -> Option<Obj<FVarId>> {
        if self.subst.is_empty() {
            return Some(fv.to_owned());
        }
        match self.subst.get(fv) {
            None => Some(fv.to_owned()),
            Some(arg) => match arg.borrow().view() {
                LcnfArgView::Fvar(f) => Some(f.fvar_id().to_owned()),
                LcnfArgView::Erased | LcnfArgView::Type(_) => None,
            },
        }
    }

    /// `normArgImp` with `translator := true`.
    #[inline]
    fn norm_arg_pure(&self, arg: Ref<'_, LcnfArg>) -> Obj<LcnfArg> {
        match arg.view() {
            LcnfArgView::Fvar(f) => {
                if let Some(sub) = self.subst.get(f.fvar_id()) {
                    sub.clone()
                } else {
                    arg.to_owned()
                }
            }
            LcnfArgView::Erased | LcnfArgView::Type(_) => arg.to_owned(),
        }
    }

    /// `Arg.toImpure`: `normArg` then collapse `.type _` to `.erased`.
    #[inline]
    fn arg_to_impure(&self, arg: Ref<'_, LcnfArg>) -> Obj<LcnfArg> {
        let a = self.norm_arg_pure(arg);
        match a.borrow().view() {
            LcnfArgView::Fvar(_) => a,
            LcnfArgView::Erased | LcnfArgView::Type(_) => Obj::<LcnfArg>::erased(),
        }
    }

    fn norm_args_pure(&self, args: Ref<'_, Array<LcnfArg>>) -> Obj<Array<LcnfArg>> {
        if self.subst.is_empty() || args.is_empty() {
            return args.to_owned();
        }
        let mut changed = false;
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len());
        for a in args.iter() {
            let na = self.norm_arg_pure(a);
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

    fn args_to_impure(&self, args: Ref<'_, Array<LcnfArg>>) -> Obj<Array<LcnfArg>> {
        if args.is_empty() {
            return args.to_owned();
        }
        let mut changed = false;
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len());
        for a in args.iter() {
            let na = self.arg_to_impure(a);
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

    fn norm_let_value(&self, val: Ref<'_, LcnfLetValue>) -> ImpR<Obj<LcnfLetValue>> {
        if self.subst.is_empty() {
            return Ok(val.to_owned());
        }
        match val.view() {
            LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => Ok(val.to_owned()),
            LcnfLetValueView::Proj(p) => match self.norm_fvar(p.struct_()) {
                Some(fv) => {
                    if fv.borrow().same(p.struct_()) {
                        Ok(val.to_owned())
                    } else {
                        Ok(Obj::<LcnfLetValue>::proj(
                            p.type_name().to_owned(),
                            p.idx().to_owned(),
                            fv,
                        ))
                    }
                }
                None => Ok(Obj::<LcnfLetValue>::erased()),
            },
            LcnfLetValueView::Const(c) => {
                let na = self.norm_args_pure(c.args());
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
            LcnfLetValueView::Fvar(f) => match self.norm_fvar(f.fvar_id()) {
                Some(fv) => {
                    let na = self.norm_args_pure(f.args());
                    if fv.borrow().same(f.fvar_id()) && na.borrow().same(f.args()) {
                        Ok(val.to_owned())
                    } else {
                        Ok(Obj::<LcnfLetValue>::fvar(fv, na))
                    }
                }
                None => Ok(Obj::<LcnfLetValue>::erased()),
            },
            _ => Err(ImpErr::Bail),
        }
    }

    fn param_to_impure<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        param: Ref<'_, LcnfParam>,
    ) -> ImpR<Obj<LcnfParam>> {
        let ty = self.to_impure_type(rt, param.type_())?;
        let kind = classify_impure_type(rt, ty.borrow())?;
        if is_void_or_erased_kind(kind) {
            self.subst
                .insert(param.fvar_id().to_owned(), Obj::<LcnfArg>::erased());
        }
        let p = Obj::<LcnfParam>::new(
            param.fvar_id().to_owned(),
            param.binder_name().to_owned(),
            ty,
            param.borrow(),
        );
        self.overlay.add_param_update(p.clone());
        Ok(p)
    }

    fn lit_value_impure_type<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        lit: Ref<'_, LcnfLitValue>,
    ) -> R<Obj<Expr>> {
        match lit.view() {
            LcnfLitValueView::Nat(n) => {
                if n.val().to_machine::<u64>().is_some_and(|v| v < (1u64 << 31)) {
                    self.consts.tagged(rt)
                } else {
                    self.consts.tobject(rt)
                }
            }
            LcnfLitValueView::Str(_) => self.consts.object(rt),
            LcnfLitValueView::Uint8(_) => self.consts.uint8(rt),
            LcnfLitValueView::Uint16(_) => self.consts.uint16(rt),
            LcnfLitValueView::Uint32(_) => self.consts.uint32(rt),
            LcnfLitValueView::Uint64(_) => self.consts.uint64(rt),
            LcnfLitValueView::Usize(_) => self.consts.usize_(rt),
        }
    }

    fn ctor_info_type<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        ci: Ref<'_, LcnfCtorInfo>,
    ) -> R<Obj<Expr>> {
        let is_ref = ci.size().to_machine::<u64>().map_or(true, |v| v > 0)
            || ci.usize().to_machine::<u64>().map_or(true, |v| v > 0)
            || ci.ssize().to_machine::<u64>().map_or(true, |v| v > 0);
        if is_ref {
            self.consts.object(rt)
        } else {
            self.consts.tagged(rt)
        }
    }

    fn make_spill<C: Core>(&mut self, rt: &mut Rt<H<C>>, value: Obj<LcnfLetValue>) -> R<Obj<LcnfLetDecl>> {
        let name = self.overlay.mk_fresh_binder_name(Obj::<Name>::of_str("_spill"));
        Ok(self.overlay.mk_let_decl(name, self.consts.object(rt)?, value))
    }

    fn project_spills<C: Core>(
        &mut self, rt: &mut Rt<H<C>>, base: Ref<'_, FVarId>, info: Ref<'_, LcnfCtorInfo>, depth: usize,
    ) -> ImpR<SpillDecls> {
        let mut spills = SpillDecls::new();
        if depth > 0 {
            let link = info.size().to_machine::<usize>().and_then(|n| n.checked_sub(1)).ok_or(ImpErr::Bail)?;
            let mut object = base.to_owned();
            for _ in 0..depth {
                let decl = self.make_spill(rt, Obj::<LcnfLetValue>::oproj(Obj::small(link), object))?;
                object = decl.borrow().fvar_id().to_owned();
                spills.push(decl);
            }
        }
        Ok(spills)
    }

    fn pack_spills<C: Core>(
        &mut self, rt: &mut Rt<H<C>>, info: Ref<'_, LcnfCtorInfo>, args: &mut SmallVec<[Obj<LcnfArg>; 8]>,
    ) -> ImpR<SpillDecls> {
        let mut spills = SpillDecls::new();
        let size = info.size().to_machine::<usize>().ok_or(ImpErr::Bail)?;
        if args.len() > size {
            // The final object slot in the published constructor layout links to the next object.
            let link = size.checked_sub(1).filter(|n| *n > 0).ok_or(ImpErr::Bail)?;
            let spill_name = lean_rt::name::mk_str(info.name().to_owned(), "spill");
            for depth in (1..=(args.len() - 1) / link).rev() {
                let start = depth * link;
                let layout = Obj::<LcnfCtorInfo>::new(spill_name.clone(), Obj::small(0), Obj::small(args.len() - start),
                    Obj::small(0), Obj::small(0));
                let fields = Obj::array_of(args.drain(start..));
                let decl = self.make_spill(rt, Obj::<LcnfLetValue>::ctor_(layout, fields))?;
                args.push(Obj::<LcnfArg>::fvar(decl.borrow().fvar_id().to_owned()));
                spills.push(decl);
            }
        }
        Ok(spills)
    }

    fn lower_proj<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        base: Ref<'_, FVarId>,
        spills: &[Obj<LcnfLetDecl>],
        ci: Ref<'_, LcnfCtorInfo>,
        field: Ref<'_, LcnfCtorFieldInfo>,
    ) -> ImpR<(Obj<LcnfLetValue>, Obj<Expr>)> {
        match field.view() {
            LcnfCtorFieldInfoView::Object(o) => Ok((
                Obj::<LcnfLetValue>::oproj(o.i().to_owned(), base.to_owned()),
                o.type_().to_owned(),
            )),
            LcnfCtorFieldInfoView::Spilled(f) => {
                let index = spill_depth(field)?.checked_sub(1).ok_or(ImpErr::Bail)?;
                let spill = spills.get(index).ok_or(ImpErr::Bail)?;
                Ok((Obj::<LcnfLetValue>::oproj(f.i().to_owned(), spill.borrow().fvar_id().to_owned()), f.type_().to_owned()))
            }
            LcnfCtorFieldInfoView::Usize(u) => Ok((
                Obj::<LcnfLetValue>::uproj(u.i().to_owned(), base.to_owned()),
                self.consts.usize_(rt)?,
            )),
            LcnfCtorFieldInfoView::Scalar(s) => {
                let Some(sz) = ci.size().to_machine::<u64>() else {
                    return Err(ImpErr::Bail);
                };
                let Some(usz) = ci.usize().to_machine::<u64>() else {
                    return Err(ImpErr::Bail);
                };
                Ok((
                    Obj::<LcnfLetValue>::sproj(
                        Obj::<Nat>::of_u64(sz + usz),
                        s.offset().to_owned(),
                        base.to_owned(),
                    ),
                    s.type_().to_owned(),
                ))
            }
            LcnfCtorFieldInfoView::Erased => {
                Ok((Obj::<LcnfLetValue>::erased(), self.overlay.erased_expr(rt)?))
            }
            LcnfCtorFieldInfoView::Void => {
                Ok((Obj::<LcnfLetValue>::erased(), self.consts.void(rt)?))
            }
        }
    }

    fn mk_return_erased<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<LcnfCode>> {
        let bn = self.overlay.mk_fresh_x_name();
        let ty = self.overlay.erased_expr(rt)?;
        let aux = self.overlay.mk_let_decl(bn, ty, Obj::<LcnfLetValue>::erased());
        let fv = aux.borrow().fvar_id().to_owned();
        Ok(Obj::<LcnfCode>::let_(aux, Obj::<LcnfCode>::return_(fv)))
    }

    fn continue_let<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl: Obj<LcnfLetDecl>,
        k: Ref<'_, LcnfCode>,
    ) -> ImpR<Obj<LcnfCode>> {
        self.overlay.add_let_update(decl.clone());
        let nk = self.code_to_impure(rt, k)?;
        Ok(Obj::<LcnfCode>::let_(decl, nk))
    }

    fn mk_application<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl: Ref<'_, LcnfLetDecl>,
        name: Ref<'_, Name>,
        num_params: usize,
        args: Obj<Array<LcnfArg>>,
        k: Ref<'_, LcnfCode>,
    ) -> ImpR<Obj<LcnfCode>> {
        let num_args = args.borrow().len();
        if num_args < num_params {
            let obj_ty = self.consts.object(rt)?;
            let nd = Obj::<LcnfLetDecl>::new(
                decl.fvar_id().to_owned(),
                decl.binder_name().to_owned(),
                obj_ty,
                Obj::<LcnfLetValue>::pap(name.to_owned(), args),
            );
            self.continue_let(rt, nd, k)
        } else if num_args == num_params {
            let ty = self.to_impure_type(rt, decl.type_())?;
            let nd = Obj::<LcnfLetDecl>::new(
                decl.fvar_id().to_owned(),
                decl.binder_name().to_owned(),
                ty,
                Obj::<LcnfLetValue>::fap(name.to_owned(), args),
            );
            self.continue_let(rt, nd, k)
        } else {
            let raw_ty = self.to_impure_type(rt, decl.type_())?;
            let ty = self.consts.boxed(rt, raw_ty.borrow())?;
            let first_args = Obj::array_of(args.borrow().iter().take(num_params).map(|a| a.to_owned()));
            let rest_args = Obj::array_of(args.borrow().iter().skip(num_params).map(|a| a.to_owned()));
            let aux_bn = Obj::<Name>::str(decl.binder_name().to_owned(), Obj::string_of("overap"));
            let obj_ty = self.consts.object(rt)?;
            let aux_decl = self.overlay.mk_let_decl(
                aux_bn,
                obj_ty,
                Obj::<LcnfLetValue>::fap(name.to_owned(), first_args),
            );
            let res_decl = Obj::<LcnfLetDecl>::new(
                decl.fvar_id().to_owned(),
                decl.binder_name().to_owned(),
                ty,
                Obj::<LcnfLetValue>::fvar(aux_decl.borrow().fvar_id().to_owned(), rest_args),
            );
            self.overlay.add_let_update(res_decl.clone());
            let nk = self.code_to_impure(rt, k)?;
            Ok(Obj::<LcnfCode>::let_(
                aux_decl,
                Obj::<LcnfCode>::let_(res_decl, nk),
            ))
        }
    }

    fn lower_let<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl: Ref<'_, LcnfLetDecl>,
        k: Ref<'_, LcnfCode>,
    ) -> ImpR<Obj<LcnfCode>> {
        let value = self.norm_let_value(decl.value())?;
        match value.borrow().view() {
            LcnfLetValueView::Lit(l) => {
                let ty = self.lit_value_impure_type(rt, l.value())?;
                let nd = Obj::<LcnfLetDecl>::new(
                    decl.fvar_id().to_owned(),
                    decl.binder_name().to_owned(),
                    ty,
                    Obj::<LcnfLetValue>::lit(l.value().to_owned()),
                );
                self.continue_let(rt, nd, k)
            }
            LcnfLetValueView::Proj(p) => {
                let type_name = p.type_name();
                let Some(idx) = p.idx().to_machine::<usize>() else {
                    return Err(ImpErr::Bail);
                };
                let fv = p.struct_();
                if let Some((_, _, field_idx)) = self.has_trivial_impure_structure(rt, type_name)? {
                    if field_idx == idx {
                        self.subst
                            .insert(decl.fvar_id().to_owned(), Obj::<LcnfArg>::fvar(fv.to_owned()));
                    } else {
                        self.subst
                            .insert(decl.fvar_id().to_owned(), Obj::<LcnfArg>::erased());
                    }
                    self.code_to_impure(rt, k)
                } else {
                    match self.norm_fvar(fv) {
                        Some(norm_fv) => {
                            let native_tn = syntax::native_name_ref(&mut rt.host, type_name);
                            let saved_view = rt.elab().m.enter_view(self.checked_env.exporting());
                            let ctor_native = match rt.elab().m.find(native_tn) {
                                Some(info) => match &info.kind {
                                    ConstKind::Induct { ctors, .. } if ctors.len() == 1 => {
                                        Some(ctors[0])
                                    }
                                    _ => None,
                                },
                                None => None,
                            };
                            rt.elab().m.leave_view(saved_view);
                            let Some(ctor_native) = ctor_native else {
                                return Err(ImpErr::Bail);
                            };
                            let ctor_lean = syntax::lean_name_owned(&mut rt.host, ctor_native);
                            let layout = self.get_ctor_layout(rt, ctor_lean.borrow())?;
                            let fields = layout.borrow().field_info();
                            let Some(field) = fields.get(idx) else {
                                return Err(ImpErr::Bail);
                            };
                            let spills = self.project_spills(rt, norm_fv.borrow(), layout.borrow().ctor_info(), spill_depth(field)?)?;
                            let (res, ty) =
                                self.lower_proj(rt, norm_fv.borrow(), &spills, layout.borrow().ctor_info(), field)?;
                            if matches!(res.borrow().view(), LcnfLetValueView::Erased) {
                                self.subst
                                    .insert(decl.fvar_id().to_owned(), Obj::<LcnfArg>::erased());
                                self.code_to_impure(rt, k)
                            } else {
                                let nd = Obj::<LcnfLetDecl>::new(
                                    decl.fvar_id().to_owned(),
                                    decl.binder_name().to_owned(),
                                    ty,
                                    res,
                                );
                                Ok(attach_spills(spills, self.continue_let(rt, nd, k)?))
                            }
                        }
                        None => {
                            self.subst
                                .insert(decl.fvar_id().to_owned(), Obj::<LcnfArg>::erased());
                            self.code_to_impure(rt, k)
                        }
                    }
                }
            }
            LcnfLetValueView::Const(c) => {
                let name = c.decl_name();
                let args = c.args();
                let ir_args = self.args_to_impure(args);
                if let Some(arity_opt) =
                    env::compiler::lookup_impure_sig_arity_in_env(rt, self.env_obj.borrow(), name)?
                {
                    if let Some(nparams) = arity_opt {
                        return self.mk_application(rt, decl, name, nparams, ir_args, k);
                    }
                } else {
                    return Err(ImpErr::Bail);
                }
                if let Some(meta_opt) =
                    env::compiler::lookup_decl_meta_in_env(rt, self.env_obj.borrow(), name, 1)?
                {
                    if let Some((nparams, _, _)) = meta_opt {
                        return self.mk_application(rt, decl, name, nparams, ir_args, k);
                    }
                } else {
                    return Err(ImpErr::Bail);
                }

                let native_name = syntax::native_name_ref(&mut rt.host, name);
                let saved_view = rt.elab().m.enter_view(self.checked_env.exporting());
                enum FindKind {
                    Ctor {
                        induct: NativeName,
                        cidx: u32,
                        nparams: usize,
                    },
                    DefOrOpaque,
                    Other,
                }
                let fk = match rt.elab().m.find(native_name) {
                    Some(info) => match &info.kind {
                        ConstKind::Ctor {
                            induct,
                            cidx,
                            nparams,
                            ..
                        } => FindKind::Ctor {
                            induct: *induct,
                            cidx: *cidx,
                            nparams: *nparams as usize,
                        },
                        ConstKind::Def { .. } | ConstKind::Opaque { .. } => FindKind::DefOrOpaque,
                        _ => FindKind::Other,
                    },
                    None => FindKind::Other,
                };
                rt.elab().m.leave_view(saved_view);

                match fk {
                    FindKind::Ctor {
                        induct,
                        cidx,
                        nparams,
                    } => {
                        let induct_lean = syntax::lean_name_owned(&mut rt.host, induct);
                        if let Some((_, num_params, field_idx)) =
                            self.has_trivial_impure_structure(rt, induct_lean.borrow())?
                        {
                            let Some(arg) = args.get(num_params + field_idx) else {
                                return Err(ImpErr::Bail);
                            };
                            self.subst.insert(decl.fvar_id().to_owned(), arg.to_owned());
                            return self.code_to_impure(rt, k);
                        }
                        let ty = self.name_to_impure_type(rt, induct_lean.borrow())?;
                        let ty_kind = classify_impure_type(rt, ty.borrow())?;
                        if is_scalar_kind(ty_kind) {
                            let lit = match ty_kind {
                                ImpKind::UInt8 => Obj::<LcnfLitValue>::uint8(cidx as u8),
                                ImpKind::UInt16 => Obj::<LcnfLitValue>::uint16(cidx as u16),
                                ImpKind::UInt32 => Obj::<LcnfLitValue>::uint32(cidx),
                                ImpKind::UInt64 => Obj::<LcnfLitValue>::uint64(cidx as u64),
                                ImpKind::USize => Obj::<LcnfLitValue>::usize(cidx as u64),
                                _ => return Err(ImpErr::Bail),
                            };
                            let nd = Obj::<LcnfLetDecl>::new(
                                decl.fvar_id().to_owned(),
                                decl.binder_name().to_owned(),
                                ty,
                                Obj::<LcnfLetValue>::lit(lit),
                            );
                            return self.continue_let(rt, nd, k);
                        }
                        let layout = self.get_ctor_layout(rt, name)?;
                        let ctor_info = layout.borrow().ctor_info().to_owned();
                        let fields = layout.borrow().field_info().to_owned();
                        let ir_slice_len = ir_args.borrow().len().saturating_sub(nparams);
                        if ir_slice_len != fields.borrow().len() {
                            return Ok(Obj::<LcnfCode>::unreach(self.consts.tobject(rt)?));
                        }
                        let mut obj_args: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::new();
                        for i in 0..fields.borrow().len() {
                            if matches!(
                                fields.borrow().get(i).unwrap().view(),
                                LcnfCtorFieldInfoView::Object(_) | LcnfCtorFieldInfoView::Spilled(_)
                            ) {
                                obj_args.push(ir_args.borrow().get(nparams + i).unwrap().to_owned());
                            }
                        }
                        let spills = self.pack_spills(rt, ctor_info.borrow(), &mut obj_args)?;
                        let ctor_ty = self.ctor_info_type(rt, ctor_info.borrow())?;
                        let ctor_decl = Obj::<LcnfLetDecl>::new(
                            decl.fvar_id().to_owned(),
                            decl.binder_name().to_owned(),
                            ctor_ty,
                            Obj::<LcnfLetValue>::ctor_(
                                ctor_info.clone(),
                                Obj::array_of(obj_args.into_iter()),
                            ),
                        );
                        self.overlay.add_let_update(ctor_decl.clone());
                        let mut body = self.code_to_impure(rt, k)?;
                        let Some(sz) = ctor_info.borrow().size().to_machine::<u64>() else {
                            return Err(ImpErr::Bail);
                        };
                        let Some(usz) = ctor_info.borrow().usize().to_machine::<u64>() else {
                            return Err(ImpErr::Bail);
                        };
                        for i in (0..fields.borrow().len()).rev() {
                            if let LcnfArgView::Fvar(af) =
                                ir_args.borrow().get(nparams + i).unwrap().view()
                            {
                                match fields.borrow().get(i).unwrap().view() {
                                    LcnfCtorFieldInfoView::Usize(u) => {
                                        body = Obj::<LcnfCode>::uset(
                                            decl.fvar_id().to_owned(),
                                            u.i().to_owned(),
                                            af.fvar_id().to_owned(),
                                            body,
                                        );
                                    }
                                    LcnfCtorFieldInfoView::Scalar(s) => {
                                        body = Obj::<LcnfCode>::sset(
                                            decl.fvar_id().to_owned(),
                                            Obj::<Nat>::of_u64(sz + usz),
                                            s.offset().to_owned(),
                                            af.fvar_id().to_owned(),
                                            s.type_().to_owned(),
                                            body,
                                        );
                                    }
                                    LcnfCtorFieldInfoView::Object(_) | LcnfCtorFieldInfoView::Spilled(_)
                                    | LcnfCtorFieldInfoView::Erased
                                    | LcnfCtorFieldInfoView::Void => {}
                                }
                            }
                        }
                        Ok(attach_spills(spills, Obj::<LcnfCode>::let_(ctor_decl, body)))
                    }
                    FindKind::DefOrOpaque => {
                        let ty = self.to_impure_type(rt, decl.type_())?;
                        let nd = Obj::<LcnfLetDecl>::new(
                            decl.fvar_id().to_owned(),
                            decl.binder_name().to_owned(),
                            ty,
                            Obj::<LcnfLetValue>::fap(name.to_owned(), ir_args),
                        );
                        self.continue_let(rt, nd, k)
                    }
                    FindKind::Other => Err(ImpErr::Bail),
                }
            }
            LcnfLetValueView::Fvar(f) => {
                let ir_args = self.args_to_impure(f.args());
                let raw_ty = self.to_impure_type(rt, decl.type_())?;
                let ty = self.consts.boxed(rt, raw_ty.borrow())?;
                let nd = Obj::<LcnfLetDecl>::new(
                    decl.fvar_id().to_owned(),
                    decl.binder_name().to_owned(),
                    ty,
                    Obj::<LcnfLetValue>::fvar(f.fvar_id().to_owned(), ir_args),
                );
                self.continue_let(rt, nd, k)
            }
            LcnfLetValueView::Erased => {
                self.subst
                    .insert(decl.fvar_id().to_owned(), Obj::<LcnfArg>::erased());
                self.code_to_impure(rt, k)
            }
            _ => Err(ImpErr::Bail),
        }
    }

    fn alt_to_impure<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        discr: Ref<'_, FVarId>,
        alt: Ref<'_, LcnfAlt>,
    ) -> ImpR<Obj<LcnfAlt>> {
        match alt.view() {
            LcnfAltView::Alt(a) => {
                let layout = self.get_ctor_layout(rt, a.ctor_name())?;
                let ctor_info = layout.borrow().ctor_info().to_owned();
                let fields = layout.borrow().field_info().to_owned();
                let params = a.params();
                if params.len() != fields.borrow().len() {
                    return Err(ImpErr::Bail);
                }
                let mut depth = 0;
                for field in fields.borrow().iter() {
                    depth = depth.max(spill_depth(field)?);
                }
                let spills = self.project_spills(rt, discr, ctor_info.borrow(), depth)?;
                let mut lets: SmallVec<[Obj<LcnfLetDecl>; 8]> = SmallVec::new();
                for i in 0..params.len() {
                    let p = params.get(i).unwrap();
                    let f = fields.borrow().get(i).unwrap();
                    let (res, ty) = self.lower_proj(rt, discr, &spills, ctor_info.borrow(), f)?;
                    if matches!(res.borrow().view(), LcnfLetValueView::Erased) {
                        self.subst
                            .insert(p.fvar_id().to_owned(), Obj::<LcnfArg>::erased());
                    } else {
                        let d = Obj::<LcnfLetDecl>::new(
                            p.fvar_id().to_owned(),
                            p.binder_name().to_owned(),
                            ty,
                            res,
                        );
                        self.overlay.add_let_update(d.clone());
                        lets.push(d);
                    }
                }
                let mut body = self.code_to_impure(rt, a.code())?;
                for d in lets.into_iter().rev() {
                    body = Obj::<LcnfCode>::let_(d, body);
                }
                Ok(Obj::<LcnfAlt>::ctor_alt(ctor_info, attach_spills(spills, body)))
            }
            LcnfAltView::Default(d) => {
                let nk = self.code_to_impure(rt, d.code())?;
                Ok(Obj::<LcnfAlt>::default(nk))
            }
            LcnfAltView::CtorAlt(_) => Err(ImpErr::Bail),
        }
    }

    fn code_to_impure<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        code: Ref<'_, LcnfCode>,
    ) -> ImpR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => self.lower_let(rt, c.decl(), c.k()),
            LcnfCodeView::Jp(c) => {
                let decl = c.decl();
                let k = c.k();
                let params = decl.params();
                let mut new_params: SmallVec<[Obj<LcnfParam>; 8]> =
                    SmallVec::with_capacity(params.len());
                let mut keep_mask: SmallVec<[bool; 8]> = SmallVec::with_capacity(params.len());
                let mut filtered_params: SmallVec<[Obj<LcnfParam>; 8]> =
                    SmallVec::with_capacity(params.len());
                for p in params.iter() {
                    let np = self.param_to_impure(rt, p)?;
                    let k_ty = classify_impure_type(rt, np.borrow().type_())?;
                    let keep = !is_void_or_erased_kind(k_ty);
                    keep_mask.push(keep);
                    if keep {
                        filtered_params.push(np.clone());
                    }
                    new_params.push(np);
                }
                let orig_arity = new_params.len();
                self.jp_param_mask
                    .insert(decl.fvar_id().to_owned(), keep_mask);
                let new_val = self.code_to_impure(rt, decl.value())?;
                let new_k = self.code_to_impure(rt, k)?;
                let new_ty = self.lower_result_type(rt, decl.type_(), orig_arity)?;
                let new_decl = Obj::<LcnfFunDecl>::new(
                    decl.fvar_id().to_owned(),
                    decl.binder_name().to_owned(),
                    Obj::array_of(filtered_params.into_iter()),
                    new_ty,
                    new_val,
                );
                self.overlay.add_fun_update(new_decl.clone());
                Ok(Obj::<LcnfCode>::jp(new_decl, new_k))
            }
            LcnfCodeView::Jmp(j) => {
                let fv = j.fvar_id();
                let Some(mask) = self.jp_param_mask.get(fv).cloned() else {
                    return Err(ImpErr::Bail);
                };
                let args = j.args();
                let mut filtered: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(mask.len());
                for (a, keep) in args.iter().zip(mask.into_iter()) {
                    if keep {
                        filtered.push(self.arg_to_impure(a));
                    }
                }
                Ok(Obj::<LcnfCode>::jmp(
                    fv.to_owned(),
                    Obj::array_of(filtered.into_iter()),
                ))
            }
            LcnfCodeView::Cases(c) => {
                let cases = c.cases();
                let tn = cases.type_name();
                if let Some((ctor_name, _, field_idx)) =
                    self.has_trivial_impure_structure(rt, tn)?
                {
                    let alts = cases.alts();
                    if alts.len() != 1 {
                        return Err(ImpErr::Bail);
                    }
                    let LcnfAltView::Alt(a) = alts.get(0).unwrap().view() else {
                        return Err(ImpErr::Bail);
                    };
                    if !lean_rt::name::eq(a.ctor_name(), ctor_name.borrow()) {
                        return Err(ImpErr::Bail);
                    }
                    let ps = a.params();
                    if field_idx >= ps.len() {
                        return Err(ImpErr::Bail);
                    }
                    for (idx, p) in ps.iter().enumerate() {
                        if idx == field_idx {
                            self.subst.insert(
                                p.fvar_id().to_owned(),
                                Obj::<LcnfArg>::fvar(cases.discr().to_owned()),
                            );
                        } else {
                            self.subst
                                .insert(p.fvar_id().to_owned(), Obj::<LcnfArg>::erased());
                        }
                    }
                    return self.code_to_impure(rt, a.code());
                }
                match self.norm_fvar(cases.discr()) {
                    None => Ok(self.mk_return_erased(rt)?),
                    Some(discr) => {
                        let result_ty = self.to_impure_type(rt, cases.result_type())?;
                        let mut new_alts: SmallVec<[Obj<LcnfAlt>; 4]> =
                            SmallVec::with_capacity(cases.alts().len());
                        for alt in cases.alts().iter() {
                            new_alts.push(self.alt_to_impure(rt, discr.borrow(), alt)?);
                        }
                        let impure_tn = self.name_to_impure_type(rt, tn)?;
                        let mut fn_head = impure_tn.borrow();
                        while let ExprView::App(a) = fn_head.view(rt)? {
                            fn_head = a.fn_(rt)?;
                        }
                        let ExprView::Const(cc) = fn_head.view(rt)? else {
                            return Err(ImpErr::Bail);
                        };
                        let new_tn = cc.decl_name(rt)?.to_owned();
                        let nc = Obj::<LcnfCases>::new(
                            new_tn,
                            result_ty,
                            discr,
                            Obj::array_of(new_alts.into_iter()),
                        );
                        Ok(Obj::<LcnfCode>::cases(nc))
                    }
                }
            }
            LcnfCodeView::Return(r) => match self.norm_fvar(r.fvar_id()) {
                Some(fv) => Ok(Obj::<LcnfCode>::return_(fv)),
                None => Ok(self.mk_return_erased(rt)?),
            },
            LcnfCodeView::Unreach(u) => {
                let ty = self.to_impure_type(rt, u.type_())?;
                Ok(Obj::<LcnfCode>::unreach(ty))
            }
            _ => Err(ImpErr::Bail),
        }
    }
}

lean_rt::prim! {
    fn lcnf_decl_to_impure[C: Core](rt: H<C>) for lean_rt::overrides::LcnfDeclToImpure => (decl, compiler_ctx, compiler_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decl, compiler_ctx, compiler_st, core_ctx, core_st, w));
        }
        let triv_ext = env::compiler::trivial_struct_ext(rt)?;
        let Some(overlay) = ImpureOverlay::from_state(rt, compiler_st, core_st) else {
            return rt.fallback_fn((decl, compiler_ctx, compiler_st, core_ctx, core_st, w));
        };
        let mut ctx = ToImpureCtx {
            overlay,
            consts: ImpureTypeConsts::new(),
            env_obj: env_obj.clone(),
            checked_env,
            triv_ext,
            core_ctx,
            core_st,
            subst: FVarMap::new(),
            jp_param_mask: FVarMap::new(),
        };
        let sig = decl.borrow().to_signature().to_owned();
        let val = decl.borrow().value().to_owned();
        let tagged_attr = lean_rt::calls::lcnf_tagged_return_attr(rt)?;
        let tagged_return = lean_rt::calls::has_tag(
            rt,
            tagged_attr.borrow(),
            env_obj.clone(),
            sig.borrow().name().to_owned(),
        )?;
        let res: ImpR<(Obj<Expr>, Obj<Array<LcnfParam>>, Obj<LcnfDeclValue>)> = (|| {
            let params_in = sig.borrow().params();
            let mut new_params: SmallVec<[Obj<LcnfParam>; 8]> =
                SmallVec::with_capacity(params_in.len());
            for p in params_in.iter() {
                new_params.push(ctx.param_to_impure(rt, p)?);
            }
            let mut result_ty =
                ctx.lower_result_type(rt, sig.borrow().type_(), params_in.len())?;
            let new_val = match val.borrow().view() {
                LcnfDeclValueView::Code(c) => {
                    if tagged_return {
                        return Err(ImpErr::Bail);
                    }
                    let nc = ctx.code_to_impure(rt, c.code())?;
                    Obj::<LcnfDeclValue>::code(nc)
                }
                LcnfDeclValueView::Extern(_) => {
                    if tagged_return {
                        let k = classify_impure_type(rt, result_ty.borrow())?;
                        if is_scalar_kind(k) {
                            return Err(ImpErr::Bail);
                        }
                        result_ty = ctx.consts.tagged(rt)?;
                    }
                    val.clone()
                }
            };
            Ok((result_ty, Obj::array_of(new_params.into_iter()), new_val))
        })();
        let (result_ty, new_params, new_val) = match res {
            Ok(v) => v,
            Err(ImpErr::Bail) => {
                drop(ctx);
                return rt.fallback_fn((decl, compiler_ctx, compiler_st, core_ctx, core_st, w));
            }
            Err(ImpErr::Trap(t)) => return Err(t),
        };
        ctx.overlay.flush(rt, compiler_st, core_st)?;
        let new_sig = Obj::<LcnfSignature>::new(
            sig.borrow().name().to_owned(),
            sig.borrow().level_params().to_owned(),
            result_ty,
            new_params,
            sig.borrow().safe(),
        );
        let new_decl = Obj::<LcnfDecl>::new(
            new_sig,
            new_val,
            decl.borrow().recursive(),
            decl.borrow().inline_attr().to_owned(),
        );
        let save_res = lean_rt::calls::lcnf_decl_save_impure(
            rt,
            new_decl.clone(),
            core_ctx,
            core_st,
            Erased,
        )?;
        if matches!(save_res.borrow().view(), EstOutView::Error(_)) {
            return Ok(save_res.erase().downcast().map_err(Trap)?);
        }
        Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(new_decl))
    }
}


// ---------------------------------------------------------------------------
// Pass 2 (impure): Lean.Compiler.LCNF.Decl.coalesceRC
// ---------------------------------------------------------------------------

struct CoalesceRcBlock {
    inc_total: FVarMap<u64>,
    dec_total: FVarMap<u64>,
    inc_accum: FVarMap<u64>,
    dec_placed: FVarMap<()>,
}

impl CoalesceRcBlock {
    fn new() -> Self {
        Self {
            inc_total: FVarMap::new(),
            dec_total: FVarMap::new(),
            inc_accum: FVarMap::new(),
            dec_placed: FVarMap::new(),
        }
    }

    fn go(&mut self, overlay: &mut ImpureOverlay, code: Ref<'_, LcnfCode>) -> ImpR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Inc(c) => {
                let fv = c.fvar_id();
                let Some(n) = c.n().to_machine::<u64>() else {
                    return Err(ImpErr::Bail);
                };
                let prev = self.inc_total.get(fv).copied().unwrap_or(0);
                let Some(tot) = prev.checked_add(n) else {
                    return Err(ImpErr::Bail);
                };
                self.inc_total.insert(fv.to_owned(), tot);
                let nk = self.go(overlay, c.k())?;
                let prev_acc = self.inc_accum.get(fv).copied().unwrap_or(0);
                let acc = prev_acc + n;
                self.inc_accum.insert(fv.to_owned(), acc);
                let final_tot = *self.inc_total.get(fv).unwrap();
                if acc == final_tot {
                    if final_tot == n && nk.borrow().same(c.k()) {
                        Ok(code.to_owned())
                    } else {
                        Ok(Obj::<LcnfCode>::inc(
                            fv.to_owned(),
                            Obj::<Nat>::of_u64(final_tot),
                            c.check(),
                            c.persistent(),
                            nk,
                        ))
                    }
                } else {
                    Ok(nk)
                }
            }
            LcnfCodeView::Dec(c) => {
                let fv = c.fvar_id();
                let Some(n) = c.n().to_machine::<u64>() else {
                    return Err(ImpErr::Bail);
                };
                let prev = self.dec_total.get(fv).copied().unwrap_or(0);
                let Some(tot) = prev.checked_add(n) else {
                    return Err(ImpErr::Bail);
                };
                self.dec_total.insert(fv.to_owned(), tot);
                let nk = self.go(overlay, c.k())?;
                if self.dec_placed.get(fv).is_none() {
                    self.dec_placed.insert(fv.to_owned(), ());
                    let final_tot = *self.dec_total.get(fv).unwrap();
                    if final_tot == n && nk.borrow().same(c.k()) {
                        Ok(code.to_owned())
                    } else {
                        Ok(Obj::<LcnfCode>::dec(
                            fv.to_owned(),
                            Obj::<Nat>::of_u64(final_tot),
                            c.check(),
                            c.persistent(),
                            c.objs().to_owned(),
                            nk,
                        ))
                    }
                } else {
                    Ok(nk)
                }
            }
            LcnfCodeView::Let(c) => {
                let nk = self.go(overlay, c.k())?;
                if nk.borrow().same(c.k()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::let_(c.decl().to_owned(), nk))
                }
            }
            LcnfCodeView::Jp(c) => {
                let decl = c.decl();
                let mut inner = CoalesceRcBlock::new();
                let nval = inner.go(overlay, decl.value())?;
                let new_decl = if nval.borrow().same(decl.value()) {
                    decl.to_owned()
                } else {
                    let d = Obj::<LcnfFunDecl>::new(
                        decl.fvar_id().to_owned(),
                        decl.binder_name().to_owned(),
                        decl.params().to_owned(),
                        decl.type_().to_owned(),
                        nval,
                    );
                    overlay.add_fun_update(d.clone());
                    d
                };
                let nk = self.go(overlay, c.k())?;
                if new_decl.borrow().same(decl) && nk.borrow().same(c.k()) {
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
                    let mut inner = CoalesceRcBlock::new();
                    match alt.view() {
                        LcnfAltView::CtorAlt(a) => {
                            let nk = inner.go(overlay, a.code())?;
                            if nk.borrow().same(a.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
                            }
                        }
                        LcnfAltView::Default(d) => {
                            let nk = inner.go(overlay, d.code())?;
                            if nk.borrow().same(d.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::Alt(_) => return Err(ImpErr::Bail),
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
            LcnfCodeView::Del(c) => {
                let nk = self.go(overlay, c.k())?;
                if nk.borrow().same(c.k()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::del(c.fvar_id().to_owned(), nk))
                }
            }
            LcnfCodeView::Oset(c) => {
                let nk = self.go(overlay, c.k())?;
                if nk.borrow().same(c.k()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::oset(
                        c.fvar_id().to_owned(),
                        c.i().to_owned(),
                        c.y().to_owned(),
                        nk,
                    ))
                }
            }
            LcnfCodeView::Uset(c) => {
                let nk = self.go(overlay, c.k())?;
                if nk.borrow().same(c.k()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::uset(
                        c.fvar_id().to_owned(),
                        c.i().to_owned(),
                        c.y().to_owned(),
                        nk,
                    ))
                }
            }
            LcnfCodeView::Sset(c) => {
                let nk = self.go(overlay, c.k())?;
                if nk.borrow().same(c.k()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::sset(
                        c.fvar_id().to_owned(),
                        c.i().to_owned(),
                        c.offset().to_owned(),
                        c.y().to_owned(),
                        c.ty().to_owned(),
                        nk,
                    ))
                }
            }
            LcnfCodeView::SetTag(c) => {
                let nk = self.go(overlay, c.k())?;
                if nk.borrow().same(c.k()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::set_tag(
                        c.fvar_id().to_owned(),
                        c.cidx().to_owned(),
                        nk,
                    ))
                }
            }
            LcnfCodeView::Return(_) | LcnfCodeView::Jmp(_) | LcnfCodeView::Unreach(_) => {
                Ok(code.to_owned())
            }
            LcnfCodeView::Fun(_) => Err(ImpErr::Bail),
        }
    }
}

lean_rt::prim! {
    fn lcnf_decl_coalesce_rc[C: Core](rt: H<C>) for lean_rt::overrides::LcnfDeclCoalesceRc => (decl, compiler_ctx, compiler_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        let code_obj = match decl.borrow().value().view() {
            LcnfDeclValueView::Code(c) => c.code().to_owned(),
            LcnfDeclValueView::Extern(_) => return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl)),
        };
        let Some(mut overlay) = ImpureOverlay::from_state(rt, compiler_st, core_st) else {
            return rt.fallback_fn((decl, compiler_ctx, compiler_st, core_ctx, core_st, w));
        };
        let mut blk = CoalesceRcBlock::new();
        let new_code = match blk.go(&mut overlay, code_obj.borrow()) {
            Ok(c) => c,
            Err(ImpErr::Bail) => {
                drop(overlay);
                return rt.fallback_fn((decl, compiler_ctx, compiler_st, core_ctx, core_st, w));
            }
            Err(ImpErr::Trap(t)) => return Err(t),
        };
        overlay.flush(rt, compiler_st, core_st)?;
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
// Pass 3 (impure): Lean.Compiler.LCNF.toposortDecls
// ---------------------------------------------------------------------------

struct TopoCtx {
    by_name: FVarMap<usize>,
    decls: Vec<Obj<LcnfDecl>>,
    seen: Vec<bool>,
    order: Vec<Obj<LcnfDecl>>,
    env_obj: Obj<Any>,
}

impl TopoCtx {
    fn visit_const<C: Core>(&mut self, rt: &mut Rt<H<C>>, name: Ref<'_, Name>) -> R<()> {
        if let Some(&idx) = self.by_name.get(name) {
            self.process(rt, idx)?;
        }
        Ok(())
    }

    fn visit_code<C: Core>(&mut self, rt: &mut Rt<H<C>>, code: Ref<'_, LcnfCode>) -> R<()> {
        let mut stack: SmallVec<[Obj<LcnfCode>; 16]> = SmallVec::new();
        stack.push(code.to_owned());
        while let Some(cur) = stack.pop() {
            match cur.borrow().view() {
                LcnfCodeView::Let(c) => {
                    match c.decl().value().view() {
                        LcnfLetValueView::Const(cv) => {
                            let dn = cv.decl_name().to_owned();
                            self.visit_const(rt, dn.borrow())?;
                        }
                        LcnfLetValueView::Fap(cv) => {
                            let dn = cv.fn_().to_owned();
                            self.visit_const(rt, dn.borrow())?;
                        }
                        LcnfLetValueView::Pap(cv) => {
                            let dn = cv.fn_().to_owned();
                            self.visit_const(rt, dn.borrow())?;
                        }
                        _ => {}
                    }
                    stack.push(c.k().to_owned());
                }
                LcnfCodeView::Fun(c) => {
                    stack.push(c.k().to_owned());
                    stack.push(c.decl().value().to_owned());
                }
                LcnfCodeView::Jp(c) => {
                    stack.push(c.k().to_owned());
                    stack.push(c.decl().value().to_owned());
                }
                LcnfCodeView::Cases(c) => {
                    let alts = c.cases().alts();
                    for i in (0..alts.len()).rev() {
                        match alts.get(i).unwrap().view() {
                            LcnfAltView::Alt(a) => stack.push(a.code().to_owned()),
                            LcnfAltView::CtorAlt(a) => stack.push(a.code().to_owned()),
                            LcnfAltView::Default(d) => stack.push(d.code().to_owned()),
                        }
                    }
                }
                LcnfCodeView::Inc(c) => stack.push(c.k().to_owned()),
                LcnfCodeView::Dec(c) => stack.push(c.k().to_owned()),
                LcnfCodeView::Del(c) => stack.push(c.k().to_owned()),
                LcnfCodeView::Oset(c) => stack.push(c.k().to_owned()),
                LcnfCodeView::Uset(c) => stack.push(c.k().to_owned()),
                LcnfCodeView::Sset(c) => stack.push(c.k().to_owned()),
                LcnfCodeView::SetTag(c) => stack.push(c.k().to_owned()),
                LcnfCodeView::Return(_) | LcnfCodeView::Jmp(_) | LcnfCodeView::Unreach(_) => {}
            }
        }
        Ok(())
    }

    fn process<C: Core>(&mut self, rt: &mut Rt<H<C>>, idx: usize) -> R<()> {
        if self.seen[idx] {
            return Ok(());
        }
        self.seen[idx] = true;
        let decl = self.decls[idx].clone();
        if let LcnfDeclValueView::Code(c) = decl.borrow().value().view() {
            let code_obj = c.code().to_owned();
            self.visit_code(rt, code_obj.borrow())?;
        }
        let dname = decl.borrow().to_signature().name().to_owned();
        let init_opt =
            lean_rt::calls::lcnf_get_builtin_init_fn_name_for(rt, self.env_obj.clone(), dname.clone())?;
        if let Some(init_name) = init_opt.borrow().get() {
            let n = init_name.to_owned();
            self.visit_const(rt, n.borrow())?;
        } else {
            let init_opt2 =
                lean_rt::calls::lcnf_get_init_fn_name_for(rt, self.env_obj.clone(), dname)?;
            if let Some(init_name) = init_opt2.borrow().get() {
                let n = init_name.to_owned();
                self.visit_const(rt, n.borrow())?;
            }
        }
        self.order.push(decl);
        Ok(())
    }
}

lean_rt::prim! {
    fn lcnf_toposort_decls[C: Core](rt: H<C>) for lean_rt::overrides::LcnfToposortDecls => (_pu, decls, _compiler_ctx, _compiler_st, _core_ctx, core_st, _w) -> Obj<EstOut<Any, Any, Array<LcnfDecl>>> {
        let n = decls.borrow().len();
        if n <= 1 {
            return Ok(Obj::<EstOut<Any, Any, Array<LcnfDecl>>>::ok(decls));
        }
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let mut by_name: FVarMap<usize> = FVarMap::new();
        let mut decl_vec: Vec<Obj<LcnfDecl>> = Vec::with_capacity(n);
        for (i, d) in decls.borrow().iter().enumerate() {
            by_name.insert(d.to_signature().name().to_owned(), i);
            decl_vec.push(d.to_owned());
        }
        let mut ctx = TopoCtx {
            by_name,
            decls: decl_vec,
            seen: vec![false; n],
            order: Vec::with_capacity(n),
            env_obj,
        };
        for i in 0..n {
            ctx.process(rt, i)?;
        }
        Ok(Obj::<EstOut<Any, Any, Array<LcnfDecl>>>::ok(Obj::array_of(
            ctx.order.into_iter(),
        )))
    }
}

// ---------------------------------------------------------------------------
// Pass 4 (impure): Lean.Compiler.LCNF.ExplicitBoxing.run
// ---------------------------------------------------------------------------

const CLOSURE_MAX_ARGS: usize = 16;
const MAX_TAGGED_NAT: u64 = (1u64 << 31) - 1;

#[inline]
fn types_eqv_for_boxing(a: ImpKind, b: ImpKind) -> bool {
    let sa = is_scalar_kind(a);
    let sb = is_scalar_kind(b);
    sa == sb && (!sa || a == b)
}

#[inline]
fn mk_boxed_name(n: Ref<'_, Name>) -> Obj<Name> {
    Obj::<Name>::str(n.to_owned(), Obj::string_of("_boxed"))
}

fn requires_boxed_version<C: Core>(
    rt: &mut Rt<H<C>>,
    env_obj: &Obj<Any>,
    sig: Ref<'_, LcnfSignature>,
) -> R<bool> {
    let ps = sig.params();
    if ps.len() > CLOSURE_MAX_ARGS {
        return Ok(true);
    }
    if ps.is_empty() {
        return Ok(false);
    }
    let ret_k = classify_impure_type(rt, sig.type_())?;
    if is_scalar_kind(ret_k) {
        return Ok(true);
    }
    for p in ps.iter() {
        if p.borrow() {
            return Ok(true);
        }
        let pk = classify_impure_type(rt, p.type_())?;
        if is_scalar_kind(pk) || pk == ImpKind::Void {
            return Ok(true);
        }
    }
    lean_rt::calls::lcnf_is_extern(rt, env_obj.clone(), sig.name().to_owned())
}

struct ExplicitBoxingCtx<'a> {
    overlay: ImpureOverlay,
    consts: ImpureTypeConsts,
    env_obj: Obj<Any>,
    compiler_ctx: Ref<'a, LcnfCompilerContext>,
    compiler_st: Ref<'a, StRef<CompilerMState>>,
    core_ctx: Ref<'a, CoreContext>,
    core_st: Ref<'a, StRef<CoreState>>,
    curr_decl: Obj<Name>,
    curr_result_type: Obj<Expr>,
    curr_result_kind: ImpKind,
    aux_decls: Vec<Obj<LcnfDecl>>,
    next_aux_idx: usize,
}

impl<'a> ExplicitBoxingCtx<'a> {
    fn is_expensive_const_boxing(
        &self,
        fv: Ref<'_, FVarId>,
        ty_kind: ImpKind,
    ) -> Option<Obj<LcnfLetValue>> {
        if matches!(ty_kind, ImpKind::UInt8 | ImpKind::UInt16) {
            return None;
        }
        let ld = self.overlay.find_let(fv)?;
        match ld.value().view() {
            LcnfLetValueView::Lit(_) => Some(ld.value().to_owned()),
            LcnfLetValueView::Fap(f) if f.args().is_empty() => Some(ld.value().to_owned()),
            _ => None,
        }
    }

    fn mk_cast<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        fv: Ref<'_, FVarId>,
        fv_ty: Ref<'_, Expr>,
        fv_kind: ImpKind,
        exp_ty: Ref<'_, Expr>,
        exp_kind: ImpKind,
    ) -> ImpR<Obj<LcnfLetValue>> {
        if is_scalar_kind(exp_kind) {
            return Ok(Obj::<LcnfLetValue>::unbox_(fv.to_owned()));
        }
        if let Some(v) = self.is_expensive_const_boxing(fv, fv_kind) {
            let bn1 = self.overlay.mk_fresh_x_name();
            let x1 = self.overlay.mk_let_decl(bn1, fv_ty.to_owned(), v);
            let bn2 = self.overlay.mk_fresh_x_name();
            let x2 = self.overlay.mk_let_decl(
                bn2,
                exp_ty.to_owned(),
                Obj::<LcnfLetValue>::box_(fv_ty.to_owned(), x1.borrow().fvar_id().to_owned()),
            );
            let x2_fv = x2.borrow().fvar_id().to_owned();
            let body = Obj::<LcnfCode>::let_(x1, Obj::<LcnfCode>::let_(x2, Obj::<LcnfCode>::return_(x2_fv)));
            let suffix = format!("_boxed_const_{}", self.next_aux_idx);
            let aux_name = Obj::<Name>::str(self.curr_decl.clone(), Obj::string_of(&suffix));
            let aux_sig = Obj::<LcnfSignature>::new(
                aux_name.clone(),
                Obj::list_of(std::iter::empty()),
                exp_ty.to_owned(),
                Obj::array_of(std::iter::empty()),
                true,
            );
            let aux_decl = Obj::<LcnfDecl>::new(
                aux_sig,
                Obj::<LcnfDeclValue>::code(body.clone()),
                false,
                Obj::none(),
            );
            let cache_res = lean_rt::calls::lcnf_cache_aux_decl(
                rt,
                1,
                aux_decl.clone(),
                self.compiler_ctx,
                self.compiler_st,
                self.core_ctx,
                self.core_st,
                Erased,
            )?;
            let res_obj = match cache_res.borrow().view() {
                EstOutView::Ok(ok) => ok.field0().to_owned(),
                EstOutView::Error(_) => return Err(ImpErr::Bail),
            };
            self.env_obj = self.core_st.with_value(rt, |st| st.env().to_owned());
            let cached = res_obj
                .borrow()
                .downcast::<lean_rt::views::LcnfCacheAuxDeclResult>()
                .map_err(Trap)?;
            match cached.view() {
                LcnfCacheAuxDeclResultView::AlreadyCached(ac) => {
                    let cached_name = ac.decl_name().to_owned();
                    self.overlay.erase_code(body.borrow());
                    return Ok(Obj::<LcnfLetValue>::fap(
                        cached_name,
                        Obj::array_of(std::iter::empty()),
                    ));
                }
                LcnfCacheAuxDeclResultView::New => {
                    self.next_aux_idx += 1;
                    let save = lean_rt::calls::lcnf_decl_save_impure(
                        rt,
                        aux_decl.clone(),
                        self.core_ctx,
                        self.core_st,
                        Erased,
                    )?;
                    if matches!(save.borrow().view(), EstOutView::Error(_)) {
                        return Err(ImpErr::Bail);
                    }
                    self.env_obj = self.core_st.with_value(rt, |st| st.env().to_owned());
                    self.aux_decls.push(aux_decl);
                    return Ok(Obj::<LcnfLetValue>::fap(
                        aux_name,
                        Obj::array_of(std::iter::empty()),
                    ));
                }
            }
        }
        Ok(Obj::<LcnfLetValue>::box_(fv_ty.to_owned(), fv.to_owned()))
    }

    fn cast_var_if_needed<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        fv: Ref<'_, FVarId>,
        exp_ty: Ref<'_, Expr>,
        exp_kind: ImpKind,
    ) -> ImpR<(Obj<FVarId>, Option<Obj<LcnfLetDecl>>)> {
        let Some(fv_ty) = self.overlay.get_type(fv) else {
            return Err(ImpErr::Bail);
        };
        let fv_kind = classify_impure_type(rt, fv_ty.borrow())?;
        if types_eqv_for_boxing(fv_kind, exp_kind) {
            return Ok((fv.to_owned(), None));
        }
        let v = self.mk_cast(rt, fv, fv_ty.borrow(), fv_kind, exp_ty, exp_kind)?;
        let bn = self.overlay.mk_fresh_x_name();
        let cast_decl = self.overlay.mk_let_decl(bn, exp_ty.to_owned(), v);
        let new_fv = cast_decl.borrow().fvar_id().to_owned();
        Ok((new_fv, Some(cast_decl)))
    }

    fn cast_args_aux<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        args: Ref<'_, Array<LcnfArg>>,
        expected: &[Obj<Expr>],
        uniform_exp: Option<&Obj<Expr>>,
    ) -> ImpR<(Obj<Array<LcnfArg>>, SmallVec<[Obj<LcnfLetDecl>; 4]>)> {
        let mut new_args: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len());
        let mut casters: SmallVec<[Obj<LcnfLetDecl>; 4]> = SmallVec::new();
        let mut changed = false;
        let uniform_k = match uniform_exp {
            Some(e) => Some(classify_impure_type(rt, e.borrow())?),
            None => None,
        };
        for (i, arg) in args.iter().enumerate() {
            match arg.view() {
                LcnfArgView::Erased => new_args.push(arg.to_owned()),
                LcnfArgView::Fvar(f) => {
                    let fv = f.fvar_id();
                    let (exp_ty, exp_k) = if let Some(u) = uniform_exp {
                        (u.borrow(), uniform_k.unwrap())
                    } else {
                        let Some(e) = expected.get(i) else {
                            return Err(ImpErr::Bail);
                        };
                        (e.borrow(), classify_impure_type(rt, e.borrow())?)
                    };
                    let Some(fv_ty) = self.overlay.get_type(fv) else {
                        return Err(ImpErr::Bail);
                    };
                    let fv_k = classify_impure_type(rt, fv_ty.borrow())?;
                    if types_eqv_for_boxing(fv_k, exp_k) {
                        new_args.push(arg.to_owned());
                    } else {
                        let v = self.mk_cast(rt, fv, fv_ty.borrow(), fv_k, exp_ty, exp_k)?;
                        let bn = self.overlay.mk_fresh_x_name();
                        let d = self.overlay.mk_let_decl(bn, exp_ty.to_owned(), v);
                        new_args.push(Obj::<LcnfArg>::fvar(d.borrow().fvar_id().to_owned()));
                        casters.push(d);
                        changed = true;
                    }
                }
                LcnfArgView::Type(_) => return Err(ImpErr::Bail),
            }
        }
        let args_out = if changed {
            Obj::array_of(new_args.into_iter())
        } else {
            args.to_owned()
        };
        Ok((args_out, casters))
    }

    fn attach_lets(casters: SmallVec<[Obj<LcnfLetDecl>; 4]>, mut body: Obj<LcnfCode>) -> Obj<LcnfCode> {
        for d in casters.into_iter().rev() {
            body = Obj::<LcnfCode>::let_(d, body);
        }
        body
    }

    fn try_correct_let_type<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        cur_ty: Ref<'_, Expr>,
        val: Ref<'_, LcnfLetValue>,
    ) -> ImpR<Obj<Expr>> {
        match val.view() {
            LcnfLetValueView::Fap(f) => {
                let Some(ty_opt) =
                    env::compiler::lookup_impure_sig_type_in_env(rt, self.env_obj.borrow(), f.fn_())?
                else {
                    return Err(ImpErr::Bail);
                };
                let Some(ty) = ty_opt else {
                    return Err(ImpErr::Bail);
                };
                Ok(ty)
            }
            LcnfLetValueView::Pap(_) => Ok(self.consts.object(rt)?),
            LcnfLetValueView::Uproj(_) => Ok(self.consts.usize_(rt)?),
            LcnfLetValueView::Erased => Ok(self.consts.tagged(rt)?),
            LcnfLetValueView::Lit(l) => match l.value().view() {
                LcnfLitValueView::Nat(n) => {
                    if n.val().to_machine::<u64>().is_some_and(|v| v <= MAX_TAGGED_NAT) {
                        Ok(self.consts.tagged(rt)?)
                    } else {
                        Ok(cur_ty.to_owned())
                    }
                }
                LcnfLitValueView::Str(_) => Ok(self.consts.object(rt)?),
                _ => Ok(cur_ty.to_owned()),
            },
            LcnfLetValueView::Ctor(c) => {
                let ci = c.i();
                let is_ref = ci.size().to_machine::<u64>().map_or(true, |v| v > 0)
                    || ci.usize().to_machine::<u64>().map_or(true, |v| v > 0)
                    || ci.ssize().to_machine::<u64>().map_or(true, |v| v > 0);
                if is_ref {
                    Ok(self.consts.object(rt)?)
                } else {
                    Ok(self.consts.tagged(rt)?)
                }
            }
            LcnfLetValueView::Fvar(_)
            | LcnfLetValueView::Sproj(_)
            | LcnfLetValueView::Oproj(_)
            | LcnfLetValueView::Reset(_)
            | LcnfLetValueView::Reuse(_) => Ok(cur_ty.to_owned()),
            _ => Err(ImpErr::Bail),
        }
    }

    fn visit_let<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        code: Ref<'_, LcnfCode>,
        decl: Ref<'_, LcnfLetDecl>,
        k: Ref<'_, LcnfCode>,
    ) -> ImpR<Obj<LcnfCode>> {
        let new_ty = self.try_correct_let_type(rt, decl.type_(), decl.value())?;
        let decl_upd = if new_ty.borrow().same(decl.type_()) {
            decl.to_owned()
        } else {
            let d = Obj::<LcnfLetDecl>::new(
                decl.fvar_id().to_owned(),
                decl.binder_name().to_owned(),
                new_ty.clone(),
                decl.value().to_owned(),
            );
            self.overlay.add_let_update(d.clone());
            d
        };
        let nk = self.visit_code(rt, k)?;
        let decl_r = decl_upd.borrow();
        let val = decl_r.value();
        match val.view() {
            LcnfLetValueView::Ctor(c) => {
                let ci = c.i();
                let is_scalar_ctor = ci.size().to_machine::<u64>() == Some(0)
                    && ci.usize().to_machine::<u64>() == Some(0)
                    && ci.ssize().to_machine::<u64>() == Some(0);
                let ty_k = classify_impure_type(rt, new_ty.borrow())?;
                if is_scalar_ctor && is_scalar_kind(ty_k) {
                    let Some(cidx) = ci.cidx().to_machine::<u64>() else {
                        return Err(ImpErr::Bail);
                    };
                    let lit = match ty_k {
                        ImpKind::UInt8 => Obj::<LcnfLitValue>::uint8(cidx as u8),
                        ImpKind::UInt16 => Obj::<LcnfLitValue>::uint16(cidx as u16),
                        ImpKind::UInt32 => Obj::<LcnfLitValue>::uint32(cidx as u32),
                        ImpKind::UInt64 => Obj::<LcnfLitValue>::uint64(cidx),
                        ImpKind::USize => Obj::<LcnfLitValue>::usize(cidx),
                        _ => return Err(ImpErr::Bail),
                    };
                    let nd = Obj::<LcnfLetDecl>::new(
                        decl_r.fvar_id().to_owned(),
                        decl_r.binder_name().to_owned(),
                        new_ty,
                        Obj::<LcnfLetValue>::lit(lit),
                    );
                    self.overlay.add_let_update(nd.clone());
                    Ok(Obj::<LcnfCode>::let_(nd, nk))
                } else {
                    let tobj = self.consts.tobject(rt)?;
                    let (nargs, casters) = self.cast_args_aux(rt, c.args(), &[], Some(&tobj))?;
                    let nd = if nargs.borrow().same(c.args()) {
                        decl_upd.clone()
                    } else {
                        let d = Obj::<LcnfLetDecl>::new(
                            decl_r.fvar_id().to_owned(),
                            decl_r.binder_name().to_owned(),
                            new_ty,
                            Obj::<LcnfLetValue>::ctor_(ci.to_owned(), nargs),
                        );
                        self.overlay.add_let_update(d.clone());
                        d
                    };
                    let body = if nd.borrow().same(decl) && nk.borrow().same(k) {
                        code.to_owned()
                    } else {
                        Obj::<LcnfCode>::let_(nd, nk)
                    };
                    Ok(Self::attach_lets(casters, body))
                }
            }
            LcnfLetValueView::Reuse(r) => {
                let tobj = self.consts.tobject(rt)?;
                let (nargs, casters) = self.cast_args_aux(rt, r.args(), &[], Some(&tobj))?;
                let nd = if nargs.borrow().same(r.args()) {
                    decl_upd.clone()
                } else {
                    let d = Obj::<LcnfLetDecl>::new(
                        decl_r.fvar_id().to_owned(),
                        decl_r.binder_name().to_owned(),
                        new_ty,
                        Obj::<LcnfLetValue>::reuse(
                            r.var().to_owned(),
                            r.i().to_owned(),
                            r.update_header(),
                            nargs,
                        ),
                    );
                    self.overlay.add_let_update(d.clone());
                    d
                };
                let body = if nd.borrow().same(decl) && nk.borrow().same(k) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::let_(nd, nk)
                };
                Ok(Self::attach_lets(casters, body))
            }
            LcnfLetValueView::Fap(f) => {
                let Some(sig_opt) =
                    env::compiler::lookup_impure_sig_in_env(rt, self.env_obj.borrow(), f.fn_())?
                else {
                    return Err(ImpErr::Bail);
                };
                let Some(sig) = sig_opt.borrow().get() else {
                    return Err(ImpErr::Bail);
                };
                let exp_params: SmallVec<[Obj<Expr>; 8]> =
                    sig.params().iter().map(|p| p.type_().to_owned()).collect();
                let sig_ty = sig.type_().to_owned();
                let (nargs, casters) = self.cast_args_aux(rt, f.args(), &exp_params, None)?;
                let nd = if nargs.borrow().same(f.args()) {
                    decl_upd.clone()
                } else {
                    let d = Obj::<LcnfLetDecl>::new(
                        decl_r.fvar_id().to_owned(),
                        decl_r.binder_name().to_owned(),
                        new_ty.clone(),
                        Obj::<LcnfLetValue>::fap(f.fn_().to_owned(), nargs),
                    );
                    self.overlay.add_let_update(d.clone());
                    d
                };
                let dk = classify_impure_type(rt, nd.borrow().type_())?;
                let sk = classify_impure_type(rt, sig_ty.borrow())?;
                let body = if types_eqv_for_boxing(dk, sk) {
                    if nd.borrow().same(decl) && nk.borrow().same(k) {
                        code.to_owned()
                    } else {
                        Obj::<LcnfCode>::let_(nd, nk)
                    }
                } else {
                    let boxed_ty = self.consts.boxed(rt, nd.borrow().type_())?;
                    let bn = self.overlay.mk_fresh_x_name();
                    let cast_decl = self.overlay.mk_let_decl(
                        bn,
                        boxed_ty.clone(),
                        nd.borrow().value().to_owned(),
                    );
                    let bk = classify_impure_type(rt, boxed_ty.borrow())?;
                    let casted_val = self.mk_cast(
                        rt,
                        cast_decl.borrow().fvar_id(),
                        boxed_ty.borrow(),
                        bk,
                        nd.borrow().type_(),
                        dk,
                    )?;
                    let nd2 = Obj::<LcnfLetDecl>::new(
                        nd.borrow().fvar_id().to_owned(),
                        nd.borrow().binder_name().to_owned(),
                        nd.borrow().type_().to_owned(),
                        casted_val,
                    );
                    self.overlay.add_let_update(nd2.clone());
                    Obj::<LcnfCode>::let_(cast_decl, Obj::<LcnfCode>::let_(nd2, nk))
                };
                Ok(Self::attach_lets(casters, body))
            }
            LcnfLetValueView::Pap(p) => {
                let Some(sig_opt) =
                    env::compiler::lookup_impure_sig_in_env(rt, self.env_obj.borrow(), p.fn_())?
                else {
                    return Err(ImpErr::Bail);
                };
                let Some(sig) = sig_opt.borrow().get() else {
                    return Err(ImpErr::Bail);
                };
                let need_boxed = requires_boxed_version(rt, &self.env_obj, sig)?;
                let target_fn = if need_boxed {
                    mk_boxed_name(p.fn_())
                } else {
                    p.fn_().to_owned()
                };
                let tobj = self.consts.tobject(rt)?;
                let (nargs, casters) = self.cast_args_aux(rt, p.args(), &[], Some(&tobj))?;
                let nd = if !need_boxed && nargs.borrow().same(p.args()) {
                    decl_upd.clone()
                } else {
                    let d = Obj::<LcnfLetDecl>::new(
                        decl_r.fvar_id().to_owned(),
                        decl_r.binder_name().to_owned(),
                        new_ty,
                        Obj::<LcnfLetValue>::pap(target_fn, nargs),
                    );
                    self.overlay.add_let_update(d.clone());
                    d
                };
                let body = if nd.borrow().same(decl) && nk.borrow().same(k) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::let_(nd, nk)
                };
                Ok(Self::attach_lets(casters, body))
            }
            LcnfLetValueView::Fvar(f) => {
                let tobj = self.consts.tobject(rt)?;
                let (nargs, casters) = self.cast_args_aux(rt, f.args(), &[], Some(&tobj))?;
                let nd = if nargs.borrow().same(f.args()) {
                    decl_upd.clone()
                } else {
                    let d = Obj::<LcnfLetDecl>::new(
                        decl_r.fvar_id().to_owned(),
                        decl_r.binder_name().to_owned(),
                        new_ty.clone(),
                        Obj::<LcnfLetValue>::fvar(f.fvar_id().to_owned(), nargs),
                    );
                    self.overlay.add_let_update(d.clone());
                    d
                };
                let dk = classify_impure_type(rt, nd.borrow().type_())?;
                let body = if is_scalar_kind(dk) {
                    let bn = self.overlay.mk_fresh_x_name();
                    let aux_decl = self.overlay.mk_let_decl(
                        bn,
                        tobj,
                        nd.borrow().value().to_owned(),
                    );
                    let nd2 = Obj::<LcnfLetDecl>::new(
                        nd.borrow().fvar_id().to_owned(),
                        nd.borrow().binder_name().to_owned(),
                        nd.borrow().type_().to_owned(),
                        Obj::<LcnfLetValue>::unbox_(aux_decl.borrow().fvar_id().to_owned()),
                    );
                    self.overlay.add_let_update(nd2.clone());
                    Obj::<LcnfCode>::let_(aux_decl, Obj::<LcnfCode>::let_(nd2, nk))
                } else if nd.borrow().same(decl) && nk.borrow().same(k) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::let_(nd, nk)
                };
                Ok(Self::attach_lets(casters, body))
            }
            LcnfLetValueView::Erased
            | LcnfLetValueView::Reset(_)
            | LcnfLetValueView::Sproj(_)
            | LcnfLetValueView::Uproj(_)
            | LcnfLetValueView::Oproj(_)
            | LcnfLetValueView::Lit(_) => {
                if decl_upd.borrow().same(decl) && nk.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::let_(decl_upd, nk))
                }
            }
            _ => Err(ImpErr::Bail),
        }
    }

    fn visit_code<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        code: Ref<'_, LcnfCode>,
    ) -> ImpR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => self.visit_let(rt, code, c.decl(), c.k()),
            LcnfCodeView::Jp(c) => {
                let decl = c.decl();
                let nval = self.visit_code(rt, decl.value())?;
                let rty = self.curr_result_type.clone();
                let new_decl =
                    if rty.borrow().same(decl.type_()) && nval.borrow().same(decl.value()) {
                        decl.to_owned()
                    } else {
                        let d = Obj::<LcnfFunDecl>::new(
                            decl.fvar_id().to_owned(),
                            decl.binder_name().to_owned(),
                            decl.params().to_owned(),
                            rty,
                            nval,
                        );
                        self.overlay.add_fun_update(d.clone());
                        d
                    };
                let nk = self.visit_code(rt, c.k())?;
                if new_decl.borrow().same(decl) && nk.borrow().same(c.k()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::jp(new_decl, nk))
                }
            }
            LcnfCodeView::Uset(c) => {
                let nk = self.visit_code(rt, c.k())?;
                let usize_ty = self.consts.usize_(rt)?;
                let (ny, caster) =
                    self.cast_var_if_needed(rt, c.y(), usize_ty.borrow(), ImpKind::USize)?;
                let body = if ny.borrow().same(c.y()) && nk.borrow().same(c.k()) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::uset(c.fvar_id().to_owned(), c.i().to_owned(), ny, nk)
                };
                Ok(match caster {
                    Some(d) => Obj::<LcnfCode>::let_(d, body),
                    None => body,
                })
            }
            LcnfCodeView::Sset(c) => {
                let nk = self.visit_code(rt, c.k())?;
                let ty_k = classify_impure_type(rt, c.ty())?;
                let (ny, caster) = self.cast_var_if_needed(rt, c.y(), c.ty(), ty_k)?;
                let body = if ny.borrow().same(c.y()) && nk.borrow().same(c.k()) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::sset(
                        c.fvar_id().to_owned(),
                        c.i().to_owned(),
                        c.offset().to_owned(),
                        ny,
                        c.ty().to_owned(),
                        nk,
                    )
                };
                Ok(match caster {
                    Some(d) => Obj::<LcnfCode>::let_(d, body),
                    None => body,
                })
            }
            LcnfCodeView::Cases(c) => {
                let cases = c.cases();
                let mut changed = false;
                let mut new_alts: SmallVec<[Obj<LcnfAlt>; 4]> =
                    SmallVec::with_capacity(cases.alts().len());
                for alt in cases.alts().iter() {
                    match alt.view() {
                        LcnfAltView::CtorAlt(a) => {
                            let nk = self.visit_code(rt, a.code())?;
                            if nk.borrow().same(a.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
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
                        LcnfAltView::Alt(_) => return Err(ImpErr::Bail),
                    }
                }
                let tn_ty = terms::mk_const(
                    rt,
                    cases.type_name().to_owned(),
                    Obj::list_of(std::iter::empty()),
                )?;
                let tn_k = classify_impure_type(rt, tn_ty.borrow())?;
                let (ndiscr, caster) =
                    self.cast_var_if_needed(rt, cases.discr(), tn_ty.borrow(), tn_k)?;
                let rty = self.curr_result_type.clone();
                let body = if !changed
                    && ndiscr.borrow().same(cases.discr())
                    && rty.borrow().same(cases.result_type())
                {
                    code.to_owned()
                } else {
                    let nc = Obj::<LcnfCases>::new(
                        cases.type_name().to_owned(),
                        rty,
                        ndiscr,
                        Obj::array_of(new_alts.into_iter()),
                    );
                    Obj::<LcnfCode>::cases(nc)
                };
                Ok(match caster {
                    Some(d) => Obj::<LcnfCode>::let_(d, body),
                    None => body,
                })
            }
            LcnfCodeView::Return(r) => {
                let rty = self.curr_result_type.clone();
                let rk = self.curr_result_kind;
                let (nfv, caster) = self.cast_var_if_needed(rt, r.fvar_id(), rty.borrow(), rk)?;
                let body = if nfv.borrow().same(r.fvar_id()) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::return_(nfv)
                };
                Ok(match caster {
                    Some(d) => Obj::<LcnfCode>::let_(d, body),
                    None => body,
                })
            }
            LcnfCodeView::Jmp(j) => {
                let Some(jp_decl) = self.overlay.find_fun(j.fvar_id()).map(|d| d.to_owned()) else {
                    return Err(ImpErr::Bail);
                };
                let exp_params: SmallVec<[Obj<Expr>; 8]> = jp_decl
                    .borrow()
                    .params()
                    .iter()
                    .map(|p| p.type_().to_owned())
                    .collect();
                let (nargs, casters) = self.cast_args_aux(rt, j.args(), &exp_params, None)?;
                let body = if nargs.borrow().same(j.args()) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::jmp(j.fvar_id().to_owned(), nargs)
                };
                Ok(Self::attach_lets(casters, body))
            }
            LcnfCodeView::Unreach(u) => {
                if self.curr_result_type.borrow().same(u.type_()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::unreach(self.curr_result_type.clone()))
                }
            }
            _ => Err(ImpErr::Bail),
        }
    }
}

fn mk_boxed_version<C: Core>(
    rt: &mut Rt<H<C>>,
    overlay: &mut ImpureOverlay,
    consts: &mut ImpureTypeConsts,
    sig: Ref<'_, LcnfSignature>,
) -> ImpR<Obj<LcnfDecl>> {
    let ps = sig.params();
    let mut new_params: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(ps.len());
    for p in ps.iter() {
        let bty = consts.boxed(rt, p.type_())?;
        new_params.push(overlay.mk_param(p.binder_name().to_owned(), bty, false));
    }
    let mut body: SmallVec<[Obj<LcnfLetDecl>; 8]> = SmallVec::new();
    let mut args: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(ps.len());
    for (old_p, new_p) in ps.iter().zip(new_params.iter()) {
        let pk = classify_impure_type(rt, old_p.type_())?;
        if !is_scalar_kind(pk) {
            args.push(Obj::<LcnfArg>::fvar(new_p.borrow().fvar_id().to_owned()));
        } else {
            let bn = Obj::<Name>::str(old_p.binder_name().to_owned(), Obj::string_of("boxed"));
            let d = overlay.mk_let_decl(
                bn,
                old_p.type_().to_owned(),
                Obj::<LcnfLetValue>::unbox_(new_p.borrow().fvar_id().to_owned()),
            );
            args.push(Obj::<LcnfArg>::fvar(d.borrow().fvar_id().to_owned()));
            body.push(d);
        }
    }
    let app_decl = overlay.mk_let_decl(
        Obj::<Name>::of_str("res"),
        sig.type_().to_owned(),
        Obj::<LcnfLetValue>::fap(sig.name().to_owned(), Obj::array_of(args.into_iter())),
    );
    let app_fv = app_decl.borrow().fvar_id().to_owned();
    body.push(app_decl);

    let ret_k = classify_impure_type(rt, sig.type_())?;
    let ret_boxed_ty = consts.boxed(rt, sig.type_())?;
    let ret_fv = if !is_scalar_kind(ret_k) {
        app_fv
    } else {
        let r_decl = overlay.mk_let_decl(
            Obj::<Name>::of_str("r"),
            ret_boxed_ty.clone(),
            Obj::<LcnfLetValue>::box_(sig.type_().to_owned(), app_fv),
        );
        let fv = r_decl.borrow().fvar_id().to_owned();
        body.push(r_decl);
        fv
    };
    let mut code = Obj::<LcnfCode>::return_(ret_fv);
    for d in body.into_iter().rev() {
        code = Obj::<LcnfCode>::let_(d, code);
    }
    let bsig = Obj::<LcnfSignature>::new(
        mk_boxed_name(sig.name()),
        Obj::list_of(std::iter::empty()),
        ret_boxed_ty,
        Obj::array_of(new_params.into_iter()),
        true,
    );
    Ok(Obj::<LcnfDecl>::new(
        bsig,
        Obj::<LcnfDeclValue>::code(code),
        false,
        Obj::none(),
    ))
}

lean_rt::prim! {
    fn lcnf_explicit_boxing_run[C: Core](rt: H<C>) for lean_rt::overrides::LcnfExplicitBoxingRun => (decls, compiler_ctx, compiler_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Array<LcnfDecl>>> {
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
        }
        let orig_core_st = core_st.with_value(rt, |st| st.to_owned());
        let Some(mut overlay) = ImpureOverlay::from_state(rt, compiler_st, core_st) else {
            drop(orig_core_st);
            return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
        };
        let n = decls.len();
        let mut pending: Vec<(Obj<LcnfDecl>, bool)> = Vec::with_capacity(n);
        let mut cur_env = env_obj;
        let mut consts = ImpureTypeConsts::new();
        for i in 0..n {
            let decl = decls.get(i).unwrap().to_owned();
            match decl.borrow().value().view() {
                LcnfDeclValueView::Extern(_) => {
                    pending.push((decl, false));
                }
                LcnfDeclValueView::Code(c) => {
                    let code_obj = c.code().to_owned();
                    let sig = decl.borrow().to_signature();
                    let rty = sig.type_().to_owned();
                    let rk = classify_impure_type(rt, rty.borrow())?;
                    let mut ctx = ExplicitBoxingCtx {
                        overlay,
                        consts,
                        env_obj: cur_env.clone(),
                        compiler_ctx,
                        compiler_st,
                        core_ctx,
                        core_st,
                        curr_decl: sig.name().to_owned(),
                        curr_result_type: rty,
                        curr_result_kind: rk,
                        aux_decls: Vec::new(),
                        next_aux_idx: 1,
                    };
                    let new_code = match ctx.visit_code(rt, code_obj.borrow()) {
                        Ok(nc) => nc,
                        Err(ImpErr::Bail) => {
                            drop(ctx);
                            core_st.modify(rt, |_| (orig_core_st, ()))?;
                            return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
                        }
                        Err(ImpErr::Trap(t)) => return Err(t),
                    };
                    overlay = ctx.overlay;
                    consts = ctx.consts;
                    cur_env = ctx.env_obj;
                    for aux in ctx.aux_decls {
                        pending.push((aux, false));
                    }
                    let updated_decl = if new_code.borrow().same(code_obj.borrow()) {
                        decl
                    } else {
                        let mut dm = decl.into_mut();
                        dm.set_value(Obj::<LcnfDeclValue>::code(new_code));
                        dm.into_obj()
                    };
                    pending.push((updated_decl, true));
                }
            }
        }

        // addBoxedVersions (still using the single overlay; compiler_st has not been mutated yet)
        let mut boxed_decls: Vec<Obj<LcnfDecl>> = Vec::new();
        for (d, _) in &pending {
            let sig = d.borrow().to_signature();
            if requires_boxed_version(rt, &cur_env, sig)? {
                let bdecl = match mk_boxed_version(rt, &mut overlay, &mut consts, sig) {
                    Ok(bd) => bd,
                    Err(ImpErr::Bail) => {
                        drop(overlay);
                        core_st.modify(rt, |_| (orig_core_st, ()))?;
                        return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
                    }
                    Err(ImpErr::Trap(t)) => return Err(t),
                };
                boxed_decls.push(bdecl);
            }
        }

        // No bails possible beyond this point: drop orig_core_st and flush overlay ONCE at rc == 1.
        drop(orig_core_st);
        overlay.flush(rt, compiler_st, core_st)?;
        drop(overlay);

        let mut new_decls: Vec<Obj<LcnfDecl>> = Vec::with_capacity(pending.len() + boxed_decls.len());
        for (d, needs_elim) in pending {
            if needs_elim {
                let elim = lean_rt::calls::lcnf_decl_elim_dead_vars(
                    rt,
                    1,
                    d,
                    compiler_ctx,
                    compiler_st,
                    core_ctx,
                    core_st,
                    Erased,
                )?;
                let final_decl = match elim.borrow().view() {
                    EstOutView::Ok(ok) => ok.field0().to_owned(),
                    EstOutView::Error(_) => return Ok(elim.erase().downcast().map_err(Trap)?),
                };
                new_decls.push(final_decl);
            } else {
                new_decls.push(d);
            }
        }
        for bdecl in boxed_decls {
            let save = lean_rt::calls::lcnf_decl_save_impure(
                rt,
                bdecl.clone(),
                core_ctx,
                core_st,
                Erased,
            )?;
            if matches!(save.borrow().view(), EstOutView::Error(_)) {
                return Ok(save.erase().downcast().map_err(Trap)?);
            }
            new_decls.push(bdecl);
        }
        Ok(Obj::<EstOut<Any, Any, Array<LcnfDecl>>>::ok(Obj::array_of(
            new_decls.into_iter(),
        )))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(lcnf_decl_to_impure::<C>());
    rt.over_sig(lcnf_decl_coalesce_rc::<C>());
    rt.over_sig(lcnf_toposort_decls::<C>());
    rt.over_sig(lcnf_explicit_boxing_run::<C>());
}
