//! Whole-pass native Rust implementation of `Lean.Compiler.LCNF.ToLCNF.toLCNF`.
//!
//! Runs the entire expression-to-LCNF translation inside one persistent native `Meta` context
//! (updating `m.lctx` incrementally as binders are entered/left and caching `inferType`, `isProp`,
//! `isTypeFormerType`, `toLCNFType`, constant flags, and `CasesInfo`) instead of crossing
//! `MetaM.run'` across the Lean↔Rust boundary multiple times per subexpression.
#![forbid(unsafe_code)]

use super::boundary;
use super::env::{self, Env};
use super::handles;
use super::lcnf_simp::{get_arrow_arity, smap_contains_name, PureOverlay};
use super::lcnf_types::{
    head_beta, infer_app_result, infer_proj_type_native, is_lc_erased,
    is_runtime_builtin_native, is_zero_level, to_lcnf_type_full, type_former_level, LcnfTypeNames,
};
use super::lend::Lend as _;
use super::options;
use super::syntax;
use super::{MetaHost, Rt};
use crate::core::Core;
use crate::env::Kind as ConstKind;
use crate::expr::{BI, E, Expr, ProjIndex};
use crate::level::Level;
use crate::meta::{Ctx, Transparency};
use crate::name::Name as NativeName;
use lean_rt::interp::Trap;
use lean_rt::name::NameKey;
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Nat, StRef};
use lean_rt::views::{
    self as lean, CompilerMState, CoreContext, CoreState, EstOut, EstOutView, FVarId, LcnfAlt,
    LcnfArg, LcnfCases, LcnfCode, LcnfCodeView, LcnfCompilerContext, LcnfFunDecl, LcnfLetDecl,
    LcnfDecl, LcnfDeclValue, LcnfLetValue, LcnfLetValueView, LcnfLitValue, LcnfParam, LcnfSignature, Name, SMap,
};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

const FLAG_COMPUTABLE_OK: u8 = 1 << 0;
const FLAG_MACRO_INLINE: u8 = 1 << 1;
const FLAG_CSIMP: u8 = 1 << 2;
const FLAG_MATCHER_LIKE: u8 = 1 << 3;
const FLAG_CASES_ON_LIKE: u8 = 1 << 4;
const FLAG_NO_CONFUSION: u8 = 1 << 5;
const FLAG_NEVER_EXTRACT: u8 = 1 << 6;

enum ToLcnfErr {
    Trap(Trap),
    LeanErr(Obj<Any>),
    BailToLean,
}

impl From<Trap> for ToLcnfErr {
    fn from(t: Trap) -> Self {
        ToLcnfErr::Trap(t)
    }
}

type ToR<T> = Result<T, ToLcnfErr>;

fn unwrap_est<T>(res: Obj<EstOut<Any, Any, T>>) -> ToR<Obj<T>> {
    match res.borrow().view() {
        EstOutView::Ok(ok) => Ok(ok.field0().to_owned()),
        EstOutView::Error(e) => Err(ToLcnfErr::LeanErr(e.field0().to_owned())),
    }
}

#[derive(Clone)]
enum NativeArg {
    Fvar(u32, Obj<FVarId>),
    Erased,
    Type(Expr),
}

impl NativeArg {
    fn to_lean<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> Obj<LcnfArg> {
        match self {
            NativeArg::Fvar(_, fv) => Obj::<LcnfArg>::fvar(fv.clone()),
            NativeArg::Erased => Obj::<LcnfArg>::erased(),
            NativeArg::Type(e) => Obj::<LcnfArg>::type_(boundary::lean_expr(&mut rt.host, *e)),
        }
    }
}

#[derive(Clone)]
enum NativeLetValue {
    Erased,
    LitNat(u64),
    LitBigNat(num_bigint::BigUint),
    LitStr(String),
    Proj(NativeName, usize, u32, Obj<FVarId>),
    Const(NativeName, SmallVec<[Level; 4]>, SmallVec<[NativeArg; 8]>),
    Fvar(u32, Obj<FVarId>, SmallVec<[NativeArg; 8]>),
}

#[derive(Clone)]
struct NativeParam {
    native_fv: u32,
    lean_fv: Obj<FVarId>,
    bn_native: NativeName,
    lcnf_ty: Expr,
    lean: Obj<LcnfParam>,
}

#[derive(Clone)]
struct NativeAlt {
    ctor_name: Option<NativeName>,
    params: SmallVec<[NativeParam; 4]>,
    code: Obj<LcnfCode>,
    code_ty: Expr,
}

#[derive(Clone)]
struct NativeCases {
    type_name: NativeName,
    result_type: Expr,
    discr_fv: u32,
    discr_lean: Obj<FVarId>,
    alts: Vec<NativeAlt>,
}

impl NativeCases {
    fn to_lean<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> Obj<LcnfCases> {
        let tn = syntax::lean_name_owned(&mut rt.host, self.type_name);
        let rty = boundary::lean_expr(&mut rt.host, self.result_type);
        let alts_arr = Obj::array_of(self.alts.iter().map(|a| match a.ctor_name {
            Some(cn) => {
                let cn_l = syntax::lean_name_owned(&mut rt.host, cn);
                let ps = Obj::array_of(a.params.iter().map(|p| p.lean.clone()));
                Obj::<LcnfAlt>::alt(cn_l, ps, a.code.clone())
            }
            None => Obj::<LcnfAlt>::default(a.code.clone()),
        }));
        Obj::<LcnfCases>::new(tn, rty, self.discr_lean.clone(), alts_arr)
    }
}

enum Element {
    Jp(Obj<LcnfFunDecl>),
    Fun(Obj<LcnfFunDecl>),
    Let(Obj<LcnfLetDecl>),
    Cases(NativeParam, NativeCases),
    Unreach(NativeParam),
}

#[derive(Clone)]
enum CasesAltInfo {
    Ctor { ctor_name: NativeName, num_fields: usize },
    Default { num_hyps: usize },
}

#[derive(Clone)]
struct CasesInfo {
    ind_name: NativeName,
    arity: usize,
    discr_pos: usize,
    motive_pos: usize,
    alts_start: usize,
    alts_end: usize,
    alt_infos: SmallVec<[CasesAltInfo; 4]>,
}

struct SpecialNames {
    lc_proof: NativeName,
    lc_proof_const: Expr,
    nat_name: NativeName,
    nat_expr: Expr,
    string_name: NativeName,
    string_expr: Expr,
    quot_mk: NativeName,
    quot_lift: NativeName,
    quot_lc_inv: NativeName,
    eq_rec: NativeName,
    eq_rec_on: NativeName,
    eq_ndrec: NativeName,
    heq_rec: NativeName,
    heq_ndrec: NativeName,
    and_rec: NativeName,
    iff_rec: NativeName,
    false_rec: NativeName,
    empty_rec: NativeName,
    lc_unreachable: NativeName,
    with_ptr_eq: NativeName,
    with_ptr_eq_unsafe: NativeName,
}

impl SpecialNames {
    fn new<C: Core>(m: &mut C) -> Self {
        let st = m.st();
        let lc_proof = st.names.of("lcProof");
        let lc_proof_const = st.cnst(lc_proof, &[]);
        let nat_name = st.names.of("Nat");
        let nat_expr = st.cnst(nat_name, &[]);
        let string_name = st.names.of("String");
        let string_expr = st.cnst(string_name, &[]);
        let quot_mk = st.names.of("Quot.mk");
        let quot_lift = st.names.of("Quot.lift");
        let quot_lc_inv = st.names.of("Quot.lcInv");
        let eq_rec = st.names.of("Eq.rec");
        let eq_rec_on = st.names.of("Eq.recOn");
        let eq_ndrec = st.names.of("Eq.ndrec");
        let heq_rec = st.names.of("HEq.rec");
        let heq_ndrec = st.names.of("HEq.ndrec");
        let and_rec = st.names.of("And.rec");
        let iff_rec = st.names.of("Iff.rec");
        let false_rec = st.names.of("False.rec");
        let empty_rec = st.names.of("Empty.rec");
        let lc_unreachable = st.names.of("lcUnreachable");
        let with_ptr_eq = st.names.of("withPtrEq");
        let with_ptr_eq_unsafe = st.names.of("withPtrEqUnsafe");
        Self {
            lc_proof,
            lc_proof_const,
            nat_name,
            nat_expr,
            string_name,
            string_expr,
            quot_mk,
            quot_lift,
            quot_lc_inv,
            eq_rec,
            eq_rec_on,
            eq_ndrec,
            heq_rec,
            heq_ndrec,
            and_rec,
            iff_rec,
            false_rec,
            empty_rec,
            lc_unreachable,
            with_ptr_eq,
            with_ptr_eq_unsafe,
        }
    }
}

/// Lean's ToLCNF.CacheKey uses Expr.eqv, including for the optional expected type.
#[derive(Clone, Copy)]
struct VisitKey {
    expr: Expr,
    expected: Option<Expr>,
    ignore_noncomputable: bool,
    hash: u64,
}

impl VisitKey {
    fn new<C: Core>(rt: &mut Rt<MetaHost<C>>, expr: Expr, expected: Option<Expr>, ignore_noncomputable: bool) -> ToR<Self> {
        let expr_hash = handles::native_expr_hash(rt, expr)?;
        let expected_hash = match expected {
            Some(ty) => u64::from(handles::native_expr_hash(rt, ty)?) + 1,
            None => 0,
        };
        let hash = lean_rt::name::mix_hash(u64::from(expr_hash), expected_hash * 2 + u64::from(ignore_noncomputable));
        Ok(Self { expr, expected, ignore_noncomputable, hash })
    }

    fn eqv(&self, other: &Self, st: &crate::env::Store) -> bool {
        self.ignore_noncomputable == other.ignore_noncomputable
            && st.expr_eqv(self.expr, other.expr)
            && match (self.expected, other.expected) {
                (Some(a), Some(b)) => st.expr_eqv(a, b),
                (None, None) => true,
                _ => false,
            }
    }
}

/// The lowering caches use Lean expression equality, which ignores binder names and binder info.
#[derive(Default)]
struct TypeCache<V> {
    entries: hashbrown::HashTable<(u32, Expr, V)>,
}

impl<V: Copy> TypeCache<V> {
    fn get(&self, store: &crate::env::Store, hash: u32, ty: Expr) -> Option<V> {
        self.entries.find(u64::from(hash), |entry| store.expr_eqv(entry.1, ty)).map(|entry| entry.2)
    }

    fn insert(&mut self, hash: u32, ty: Expr, value: V) {
        self.entries.insert_unique(u64::from(hash), (hash, ty, value), |entry| u64::from(entry.0));
    }
}

struct ToLcnfRunner<'a> {
    c_ctx: Ref<'a, LcnfCompilerContext>,
    c_st: Ref<'a, StRef<CompilerMState>>,
    core_ctx: Ref<'a, CoreContext>,
    core_st: Ref<'a, StRef<CoreState>>,
    env: Obj<Any>,
    csimp_smap: Obj<SMap<Name, Any>>,
    is_module: bool,
    exporting: bool,
    max_rec_depth: u64,
    rec_depth: u64,
    names: LcnfTypeNames,
    special: SpecialNames,
    overlay: PureOverlay,
    orig_c_st: Option<Obj<CompilerMState>>,
    orig_core_st: Option<Obj<CoreState>>,
    expected_type: Option<Expr>,
    ignore_noncomputable: bool,
    should_cache: bool,
    visit_cache: hashbrown::HashTable<(VisitKey, NativeArg)>,
    infer_cache: FxHashMap<(Ctx, Expr), Expr>,
    is_prop_cache: FxHashMap<(Ctx, Expr), bool>,
    type_cache: TypeCache<Expr>,
    is_type_former_cache: TypeCache<bool>,
    cases_info_cache: FxHashMap<NativeName, (CasesInfo, u64)>,
    /// Maps native FVar ID (`u32`) to its LCNF type (`Expr`), for `LetValue.inferType` / `isPredicateType` / `Code.inferType`.
    fvar_lcnf_types: FxHashMap<u32, Expr>,
    /// Maps Lean `FVarId` (via `NameKey`) to native `u32` FVar ID for locally created LCNF decls.
    lean_to_native_fv: FxHashMap<NameKey, u32>,
    /// Maps native `u32` FVar ID to Lean `FVarId` for locally created LCNF decls.
    native_to_lean_fv: FxHashMap<u32, Obj<FVarId>>,
    /// Native FVar IDs of type-former ctor fields that must be replaced with `lcAny` in types.
    to_any: FxHashSet<u32>,
    /// Current sequence of LCNF elements in the active scope.
    seq: Vec<Element>,
}

impl<'a> ToLcnfRunner<'a> {
    #[inline]
    fn is_lc_proof<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, e: Expr) -> bool {
        let st = rt.elab().m.st_ref();
        if let E::App(f, _) = st.get(e)
            && let E::Const(c, us) = st.get(f)
        {
            return c == self.special.lc_proof && st.lv.list_get(us).is_empty();
        }
        false
    }

    #[inline]
    fn mk_lc_proof<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, p: Expr) -> Expr {
        rt.elab().m.st().app(self.special.lc_proof_const, p)
    }

    #[inline]
    fn is_marked_borrowed<C: Core>(rt: &mut Rt<MetaHost<C>>, ty: Expr) -> bool {
        matches!(rt.elab().m.st_ref().get(ty), E::MData(kv, _) if rt.elab().m.st_ref().is_borrowed(kv))
    }

    /// Run Lean code the pass calls under the overlay's name generator (`with_core`). Native code it reaches may set
    /// the engine's local context to its own; the pass's (stock's `ToLCNF.State.lctx`) stays as it was.
    fn with_lean<C: Core, T>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        f: impl FnOnce(&mut Rt<MetaHost<C>>) -> ToR<T>,
    ) -> ToR<T> {
        let lctx = rt.elab().m.lctx();
        let out = self.overlay.with_core(rt, self.core_st, ToLcnfErr::BailToLean, f);
        rt.elab().m.set_lctx(lctx);
        self.env = self.core_st.with_value(rt, |st| st.env().to_owned());
        out
    }

    fn flush_and_reload<C: Core, T>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        f: impl FnOnce(
            &mut Rt<MetaHost<C>>,
            Ref<'a, LcnfCompilerContext>,
            Ref<'a, StRef<CompilerMState>>,
            Ref<'a, CoreContext>,
            Ref<'a, StRef<CoreState>>,
        ) -> ToR<T>,
    ) -> ToR<T> {
        if self.orig_c_st.is_none() {
            self.orig_c_st = Some(self.c_st.with_value(rt, |st| st.to_owned()));
            self.orig_core_st = Some(self.core_st.with_value(rt, |st| st.to_owned()));
        }
        self.overlay.flush_for_lean(rt, self.c_st, self.core_st)?;
        let lctx = rt.elab().m.lctx();
        let out = f(rt, self.c_ctx, self.c_st, self.core_ctx, self.core_st);
        rt.elab().m.set_lctx(lctx);
        if !self.overlay.reload(rt, self.c_st, self.core_st) {
            return Err(ToLcnfErr::BailToLean);
        }
        // Reload env in case Lean helper (e.g. CSimp.replaceConstant?) updated extraModUses.
        self.env = self.core_st.with_value(rt, |st| st.env().to_owned());
        out
    }

    fn bind_fvar<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        native_fv: u32,
        lean_fv: Obj<FVarId>,
        lcnf_ty: Expr,
    ) {
        let key = NameKey::from_owned(lean_fv.clone());
        rt.host.hs.fvar_name.insert(native_fv, key.clone());
        rt.host.hs.map_fvar(key.clone(), native_fv);
        self.fvar_lcnf_types.insert(native_fv, lcnf_ty);
        self.lean_to_native_fv.insert(key, native_fv);
        self.native_to_lean_fv.insert(native_fv, lean_fv);
    }

    fn lookup_lcnf_type_of_lean_fv(&self, fv: Ref<'_, FVarId>) -> Option<Expr> {
        let key = NameKey::from_owned(fv.to_owned());
        let &nfv = self.lean_to_native_fv.get(&key)?;
        self.fvar_lcnf_types.get(&nfv).copied()
    }

    fn infer_type<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr) -> ToR<Expr> {
        let lctx = rt.elab().m.lctx();
        if let Some(&ty) = self.infer_cache.get(&(lctx, e)) {
            return Ok(ty);
        }
        let ty = rt
            .elab()
            .m
            .with_transparency(Transparency::Default, |m| m.infer(e))
            .map_err(|_| ToLcnfErr::BailToLean)?;
        self.infer_cache.insert((lctx, e), ty);
        Ok(ty)
    }

    fn is_prop<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, ty: Expr) -> ToR<bool> {
        let lctx = rt.elab().m.lctx();
        if let Some(&b) = self.is_prop_cache.get(&(lctx, ty)) {
            return Ok(b);
        }
        let b = rt
            .elab()
            .m
            .with_transparency(Transparency::Default, |m| m.is_prop(ty))
            .map_err(|_| ToLcnfErr::BailToLean)?;
        self.is_prop_cache.insert((lctx, ty), b);
        Ok(b)
    }

    fn is_type_former_type<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, ty: Expr) -> ToR<bool> {
        // Quick structural check matching `ToLCNF.isTypeFormerType.quick`.
        let mut cur = ty;
        let quick = loop {
            match rt.elab().m.st_ref().get(cur) {
                E::Pi(_, _, _, b) | E::MData(_, b) => cur = b,
                E::Let(..) => break None,
                E::Sort(_) => break Some(true),
                E::BVar(_) => break Some(false),
                _ => {
                    let (h, _) = rt.elab().m.st_ref().app_head(cur);
                    match rt.elab().m.st_ref().get(h) {
                        E::BVar(_) => break Some(false),
                        E::Const(c, _) => {
                            if matches!(rt.elab().m.find(c).map(|ci| &ci.kind), Some(ConstKind::Induct { .. })) {
                                break Some(false);
                            }
                            break None;
                        }
                        _ => break None,
                    }
                }
            }
        };
        if let Some(b) = quick {
            return Ok(b);
        }
        let hash = handles::native_expr_hash(rt, ty)?;
        if let Some(b) = self.is_type_former_cache.get(rt.elab().m.st_ref(), hash, ty) {
            return Ok(b);
        }
        let mut fresh = 0;
        let b = rt
            .elab()
            .m
            .with_transparency(Transparency::Default, |m| type_former_level(m, ty, &mut fresh))
            .ok_or(ToLcnfErr::BailToLean)?
            .is_some();
        self.overlay.advance_fvar_ids(fresh);
        self.is_type_former_cache.insert(hash, ty, b);
        Ok(b)
    }

    fn apply_to_any<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, ty: Expr) -> Expr {
        if self.to_any.is_empty() || !rt.elab().m.st_ref().has_fvar(ty) {
            return ty;
        }
        let mut memo: FxHashMap<Expr, Expr> = FxHashMap::default();
        self.apply_to_any_go(rt, ty, &mut memo)
    }

    fn apply_to_any_go<C: Core>(
        &self,
        rt: &mut Rt<MetaHost<C>>,
        e: Expr,
        memo: &mut FxHashMap<Expr, Expr>,
    ) -> Expr {
        if !rt.elab().m.st_ref().has_fvar(e) {
            return e;
        }
        if let Some(&r) = memo.get(&e) {
            return r;
        }
        let res = match rt.elab().m.st_ref().get(e) {
            E::FVar(i) => {
                if self.to_any.contains(&i) {
                    self.names.any_expr
                } else {
                    e
                }
            }
            E::App(f, a) => {
                let nf = self.apply_to_any_go(rt, f, memo);
                let na = self.apply_to_any_go(rt, a, memo);
                if nf == f && na == a { e } else { rt.elab().m.st().app(nf, na) }
            }
            E::Lam(n, bi, d, b) => {
                let nd = self.apply_to_any_go(rt, d, memo);
                let nb = self.apply_to_any_go(rt, b, memo);
                if nd == d && nb == b { e } else { rt.elab().m.st().lam(n, bi, nd, nb) }
            }
            E::Pi(n, bi, d, b) => {
                let nd = self.apply_to_any_go(rt, d, memo);
                let nb = self.apply_to_any_go(rt, b, memo);
                if nd == d && nb == b { e } else { rt.elab().m.st().pi(n, bi, nd, nb) }
            }
            E::Let(n, t, v, b, nd) => {
                let nt = self.apply_to_any_go(rt, t, memo);
                let nv = self.apply_to_any_go(rt, v, memo);
                let nb = self.apply_to_any_go(rt, b, memo);
                if nt == t && nv == v && nb == b {
                    e
                } else {
                    rt.elab().m.st().mk(E::Let(n, nt, nv, nb, nd))
                }
            }
            E::MData(kv, x) => {
                let nx = self.apply_to_any_go(rt, x, memo);
                if nx == x { e } else { rt.elab().m.st().mk(E::MData(kv, nx)) }
            }
            E::Proj(s, i, x) => {
                let nx = self.apply_to_any_go(rt, x, memo);
                if nx == x { e } else { rt.elab().m.st().mk(E::Proj(s, i, nx)) }
            }
            _ => e,
        };
        memo.insert(e, res);
        res
    }

    fn to_lcnf_type<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, ty: Expr) -> ToR<Expr> {
        let hash = handles::native_expr_hash(rt, ty)?;
        if let Some(r) = self.type_cache.get(rt.elab().m.st_ref(), hash, ty) {
            return Ok(r);
        }
        let is_mod = self.is_module;
        let mut fresh = 0;
        let ty1 = rt
            .elab()
            .m
            .with_transparency(Transparency::Default, |m| to_lcnf_type_full(m, ty, is_mod, &mut fresh))
            .ok_or(ToLcnfErr::BailToLean)?;
        self.overlay.advance_fvar_ids(fresh);
        let ty2 = self.apply_to_any(rt, ty1);
        self.type_cache.insert(hash, ty, ty2);
        Ok(ty2)
    }

    fn is_predicate_type<C: Core>(rt: &mut Rt<MetaHost<C>>, mut ty: Expr) -> bool {
        loop {
            let m = &mut rt.elab().m;
            ty = head_beta(m, ty);
            match m.st_ref().get(ty) {
                E::Pi(_, _, _, body) => ty = body,
                E::Sort(level) => return is_zero_level(m, level),
                _ => return false,
            }
        }
    }

    fn join_types<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, a: Expr, b: Expr) -> Expr {
        self.join_types_opt(rt, a, b).unwrap_or(self.names.any_expr)
    }

    fn join_types_opt<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, a: Expr, b: Expr) -> Option<Expr> {
        if is_lc_erased(&rt.elab().m, &self.names, a) || is_lc_erased(&rt.elab().m, &self.names, b) {
            return Some(self.names.erased_expr);
        }
        if a == b {
            return Some(a);
        }
        let a2 = head_beta(&mut rt.elab().m, a);
        let b2 = head_beta(&mut rt.elab().m, b);
        if a != a2 || b != b2 {
            return self.join_types_opt(rt, a2, b2);
        }
        let ga = rt.elab().m.st_ref().get(a);
        let gb = rt.elab().m.st_ref().get(b);
        match (ga, gb) {
            (E::MData(_, a_in), _) => self.join_types_opt(rt, a_in, b),
            (_, E::MData(_, b_in)) => self.join_types_opt(rt, a, b_in),
            (E::App(f, a_arg), E::App(g, b_arg)) => {
                if let (Some(jf), Some(ja)) = (self.join_types_opt(rt, f, g), self.join_types_opt(rt, a_arg, b_arg)) {
                    Some(rt.elab().m.st().app(jf, ja))
                } else {
                    Some(self.names.any_expr)
                }
            }
            (E::Pi(n, _, d1, b1), E::Pi(_, _, d2, b2)) => {
                if let Some(jd) = self.join_types_opt(rt, d1, d2) {
                    let jb = self.join_types(rt, b1, b2);
                    Some(rt.elab().m.st().pi(n, BI::Default, jd, jb))
                } else {
                    Some(self.names.any_expr)
                }
            }
            (E::Lam(n, _, d1, b1), E::Lam(_, _, d2, b2)) => {
                if let Some(jd) = self.join_types_opt(rt, d1, d2) {
                    let jb = self.join_types(rt, b1, b2);
                    Some(rt.elab().m.st().lam(n, BI::Default, jd, jb))
                } else {
                    Some(self.names.any_expr)
                }
            }
            _ => Some(self.names.any_expr),
        }
    }

    /// The matcher `decl_name`'s arity, `MatcherInfo` and alternatives' parameter counts (`MatcherInfo.altNumParams`), or
    /// none when it is not a matcher: from the native table, else from the environment as Lean's `Meta.getMatcherInfo?`
    /// reads it, since Lean code adds matchers (`to_additive`'s and `to_dual`'s translations) that the table takes only
    /// once the code's frame ends.
    fn matcher<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, decl_name: NativeName) -> ToR<Option<(usize, Obj<lean::MatcherInfo>, Obj<lean_rt::view::Array<lean_rt::view::Nat>>)>> {
        if let Some(mi) = rt.elab().m.info().matchers.get(&decl_name).map(|m| m.to_owned()) {
            let arity = (mi.num_params + 1 + mi.num_discrs) as usize + mi.alt_num_params.len();
            let info = super::records::matcher_info(rt, &mi)?;
            let alt_params = Obj::array_of(mi.alt_num_params.iter().map(|&n| Obj::of_u64(n.into())));
            return Ok(Some((arity, info, alt_params)));
        }
        let names = &rt.elab().m.st_ref().names;
        if !matches!(names.part(decl_name), crate::name::Part::Str(s) if names.sym_str(s).starts_with("match_")) {
            return Ok(None);
        }
        let name = syntax::lean_name_owned(&mut rt.host, decl_name);
        let found = lean_rt::calls::get_matcher_info_core(rt, self.env.clone(), name)?;
        let Some(info) = found.borrow().get().map(|i| i.to_owned()) else { return Ok(None) };
        let arity = lean_rt::calls::matcher_arity(rt, info.borrow())?;
        let Some(arity) = arity.borrow().small() else { return Err(ToLcnfErr::BailToLean) };
        let alt_params = lean_rt::calls::matcher_alt_num_params(rt, info.clone())?;
        Ok(Some((arity as usize, info, alt_params)))
    }

    fn const_flags<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, decl_name: NativeName) -> ToR<u8> {
        if let Some(f) = env::to_lcnf_flags_get(rt, decl_name) {
            return Ok(f);
        }
        let lean_name = syntax::lean_name_owned(&mut rt.host, decl_name);
        let mut flags = 0u8;
        let compiler_builtin = decl_name == self.special.quot_mk || decl_name == self.special.quot_lift
            || decl_name == self.special.with_ptr_eq;
        let is_ext = lean_rt::calls::is_extern(rt, self.env.clone(), lean_name.clone())?;
        let has_imp = lean_rt::calls::lcnf_get_implemented_by(rt, self.env.clone(), lean_name.clone())?
            .borrow()
            .get()
            .is_some();
        let computable_ok = if compiler_builtin || is_ext || has_imp {
            true
        } else {
            let nc1 = lean_rt::calls::is_noncomputable_decl(rt, self.env.clone(), lean_name.clone())?;
            if nc1 {
                false
            } else {
                let unsafe_rec_native = rt.elab().m.st().names.str(decl_name, "_unsafe_rec");
                let unsafe_rec = syntax::lean_name_owned(&mut rt.host, unsafe_rec_native);
                let nc2 = lean_rt::calls::is_noncomputable_decl(rt, self.env.clone(), unsafe_rec)?;
                if nc2 {
                    false
                } else {
                    let orig_kind = lean_rt::calls::original_kind(rt, self.env.clone(), lean_name.clone())?;
                    match orig_kind.borrow().get() {
                        // ConstantKind: 0=defn, 1=thm, 2=axiom, 3=opaque, 4=quot, 5=induct, 6=ctor, 7=recursor
                        Some(k) if k.is_scalar() && matches!(k.unbox(), 1 | 2 | 4 | 5) => false,
                        _ => true,
                    }
                }
            }
        };
        if computable_ok {
            flags |= FLAG_COMPUTABLE_OK;
        }
        if lean_rt::calls::lcnf_has_macro_inline(rt, self.env.clone(), lean_name.clone())? {
            flags |= FLAG_MACRO_INLINE;
        }
        if smap_contains_name(self.csimp_smap.borrow(), lean_name.borrow()) {
            flags |= FLAG_CSIMP;
        }
        if lean_rt::calls::lcnf_is_matcher_like_core(rt, self.env.clone(), lean_name.clone())? {
            flags |= FLAG_MATCHER_LIKE;
        }
        if lean_rt::calls::lcnf_is_cases_on_like(rt, self.env.clone(), lean_name.clone())? {
            flags |= FLAG_CASES_ON_LIKE;
        }
        if lean_rt::calls::lcnf_is_no_confusion(rt, self.env.clone(), lean_name.clone())? {
            flags |= FLAG_NO_CONFUSION;
        }
        if env::compiler::has_never_extract(rt, self.env.borrow(), lean_name.borrow().erase())? {
            flags |= FLAG_NEVER_EXTRACT;
        }
        env::to_lcnf_flags_insert(rt, decl_name, flags);
        Ok(flags)
    }

    fn cleanup_binder_name<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, bn: NativeName) -> Obj<Name> {
        if rt.elab().m.st_ref().names.has_macro_scopes(bn) {
            let erased = rt.elab().m.st().names.erase_macro_scopes(bn);
            let ln = syntax::lean_name_owned(&mut rt.host, erased);
            self.overlay.mk_fresh_binder_name(ln)
        } else {
            syntax::lean_name_owned(&mut rt.host, bn)
        }
    }

    fn mk_param<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        bn: NativeName,
        ty: Expr,
        borrow: bool,
    ) -> ToR<(NativeParam, Expr)> {
        let lean_bn = self.cleanup_binder_name(rt, bn);
        let lcnf_ty = self.to_lcnf_type(rt, ty)?;
        let lean_ty = boundary::lean_expr(&mut rt.host, lcnf_ty);
        let source_name = syntax::native_name_ref(&mut rt.host, lean_bn.borrow());
        let param_obj = self.overlay.mk_param(lean_bn, lean_ty, borrow);
        let lean_fv = param_obj.borrow().fvar_id().to_owned();
        let binder_name = syntax::native_name_ref(&mut rt.host, param_obj.borrow().binder_name());
        let fv_expr = rt.elab().m.push_local_raw(source_name, ty, None, BI::Default);
        let native_fv = rt.elab().m.fvar_id(fv_expr);
        self.bind_fvar(rt, native_fv, lean_fv.clone(), lcnf_ty);
        let np = NativeParam {
            native_fv,
            lean_fv,
            bn_native: binder_name,
            lcnf_ty,
            lean: param_obj,
        };
        Ok((np, fv_expr))
    }

    fn mk_aux_param<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, lcnf_ty: Expr) -> NativeParam {
        let lean_ty = boundary::lean_expr(&mut rt.host, lcnf_ty);
        let param_obj = self.overlay.mk_aux_param(lean_ty, false);
        let lean_fv = param_obj.borrow().fvar_id().to_owned();
        let bn_native = syntax::native_name_ref(&mut rt.host, param_obj.borrow().binder_name());
        // Allocate a fresh native fvar id without mutating active m.lctx (aux params only live in LCNF types).
        let saved = rt.elab().m.lctx();
        let fv_expr = rt.elab().m.push_local_raw(bn_native, lcnf_ty, None, BI::Default);
        let native_fv = rt.elab().m.fvar_id(fv_expr);
        rt.elab().m.set_lctx(saved);
        self.bind_fvar(rt, native_fv, lean_fv.clone(), lcnf_ty);
        NativeParam {
            native_fv,
            lean_fv,
            bn_native,
            lcnf_ty,
            lean: param_obj,
        }
    }

    fn mk_let_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        bn: NativeName,
        ty: Expr,
        val: Expr,
        lcnf_ty: Expr,
        arg: &NativeArg,
    ) -> ToR<(Obj<LcnfLetDecl>, Expr)> {
        let lean_bn = self.cleanup_binder_name(rt, bn);
        let val_lean = match arg {
            NativeArg::Fvar(_, fv) => Obj::<LcnfLetValue>::fvar(fv.clone(), Obj::array_of(std::iter::empty())),
            NativeArg::Erased | NativeArg::Type(_) => Obj::<LcnfLetValue>::erased(),
        };
        let lean_ty = boundary::lean_expr(&mut rt.host, lcnf_ty);
        let source_name = syntax::native_name_ref(&mut rt.host, lean_bn.borrow());
        let decl_obj = self.overlay.mk_let_decl(lean_bn, lean_ty, val_lean);
        let lean_fv = decl_obj.borrow().fvar_id().to_owned();
        let fv_expr = rt.elab().m.push_local_raw(source_name, ty, Some(val), BI::Default);
        let native_fv = rt.elab().m.fvar_id(fv_expr);
        self.bind_fvar(rt, native_fv, lean_fv, lcnf_ty);
        self.seq.push(Element::Let(decl_obj.clone()));
        Ok((decl_obj, fv_expr))
    }

    fn infer_app_type_core<C: Core>(
        &self,
        rt: &mut Rt<MetaHost<C>>,
        f_type: Expr,
        args: &[NativeArg],
    ) -> Expr {
        let mut arg_exprs: SmallVec<[Expr; 8]> = SmallVec::with_capacity(args.len());
        for a in args {
            let ae = match a {
                NativeArg::Fvar(nfv, _) => rt.elab().m.st().mk(E::FVar(*nfv)),
                NativeArg::Erased => self.names.erased_expr,
                NativeArg::Type(e) => *e,
            };
            arg_exprs.push(ae);
        }
        infer_app_result(&mut rt.elab().m, f_type, &arg_exprs, self.names.any_expr)
    }

    fn infer_let_value_type<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        lv: &NativeLetValue,
    ) -> ToR<Expr> {
        match lv {
            NativeLetValue::Erased => Ok(self.names.erased_expr),
            NativeLetValue::LitNat(_) | NativeLetValue::LitBigNat(_) => Ok(self.special.nat_expr),
            NativeLetValue::LitStr(_) => Ok(self.special.string_expr),
            NativeLetValue::Fvar(nfv, _, args) => {
                let &fty = self.fvar_lcnf_types.get(nfv).ok_or(ToLcnfErr::BailToLean)?;
                Ok(self.infer_app_type_core(rt, fty, args))
            }
            NativeLetValue::Const(decl_name, us, args) => {
                let name = syntax::lean_name_owned(&mut rt.host, *decl_name);
                let levels = Obj::list_of(us.iter().map(|&u| handles::level(&mut rt.host, u)));
                let (c_ctx, c_st, core_ctx, core_st) = (self.c_ctx, self.c_st, self.core_ctx, self.core_st);
                let ty = self.with_lean(rt, |rt| {
                    unwrap_est(lean_rt::calls::lcnf_infer_const_type(
                        rt, name, levels, c_ctx, c_st, core_ctx, core_st, Erased,
                    )?)
                })?;
                let fty = boundary::to_expr_here(rt, ty.borrow())?;
                Ok(self.infer_app_type_core(rt, fty, args))
            }
            NativeLetValue::Proj(_, idx, _, s_lean) => {
                let Some(s_ty_lean) = self.overlay.get_type(s_lean.borrow()) else {
                    return Err(ToLcnfErr::BailToLean);
                };
                let core = super::metam::CoreArgs { ctx: self.core_ctx, state: self.core_st };
                self.with_lean(rt, |rt| {
                    let env = core.state.with_value(rt, |s| s.env().to_owned());
                    let checked_env = Env::resolve(rt, env.borrow())?;
                    infer_proj_type_native(rt, checked_env, core, s_ty_lean.borrow(), *idx, false)?
                        .ok_or(ToLcnfErr::BailToLean)
                })
            }
        }
    }

    fn native_let_value_to_lean<C: Core>(
        &self,
        rt: &mut Rt<MetaHost<C>>,
        lv: &NativeLetValue,
    ) -> Obj<LcnfLetValue> {
        match lv {
            NativeLetValue::Erased => Obj::<LcnfLetValue>::erased(),
            NativeLetValue::LitNat(n) => Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::of_u64(*n))),
            NativeLetValue::LitBigNat(n) => {
                Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_big(num_bigint::BigInt::from(n.clone()))))
            }
            NativeLetValue::LitStr(s) => Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::str_(Obj::string_of(s))),
            NativeLetValue::Proj(s_name, idx, _, s_fv) => {
                let sn = syntax::lean_name_owned(&mut rt.host, *s_name);
                Obj::<LcnfLetValue>::proj(sn, Obj::of_u64(*idx as u64), s_fv.clone())
            }
            NativeLetValue::Const(c_name, us, args) => {
                let cn = syntax::lean_name_owned(&mut rt.host, *c_name);
                let us_l = Obj::list_of(us.iter().map(|&l| handles::level(&mut rt.host, l)));
                let args_l = Obj::array_of(args.iter().map(|a| a.to_lean(rt)));
                Obj::<LcnfLetValue>::const_(cn, us_l, args_l)
            }
            NativeLetValue::Fvar(_, fv, args) => {
                let args_l = Obj::array_of(args.iter().map(|a| a.to_lean(rt)));
                Obj::<LcnfLetValue>::fvar(fv.clone(), args_l)
            }
        }
    }

    fn mk_aux_let_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        lv: NativeLetValue,
    ) -> ToR<(u32, Obj<FVarId>)> {
        if let NativeLetValue::Fvar(nfv, ref fv, ref args) = lv
            && args.is_empty()
        {
            return Ok((nfv, fv.clone()));
        }
        let lcnf_ty = self.infer_let_value_type(rt, &lv)?;
        let lean_ty = boundary::lean_expr(&mut rt.host, lcnf_ty);
        let lean_val = self.native_let_value_to_lean(rt, &lv);
        let bn = self.overlay.mk_fresh_binder_name(self.overlay.name_x.clone());
        let decl = self.overlay.mk_let_decl(bn, lean_ty, lean_val);
        let lean_fv = decl.borrow().fvar_id().to_owned();
        let bn_native = syntax::native_name_ref(&mut rt.host, decl.borrow().binder_name());
        let saved = rt.elab().m.lctx();
        let fv_expr = rt.elab().m.push_local_raw(bn_native, lcnf_ty, None, BI::Default);
        let native_fv = rt.elab().m.fvar_id(fv_expr);
        rt.elab().m.set_lctx(saved);
        self.bind_fvar(rt, native_fv, lean_fv.clone(), lcnf_ty);
        self.seq.push(Element::Let(decl));
        Ok((native_fv, lean_fv))
    }

    fn let_value_to_arg<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        lv: NativeLetValue,
    ) -> ToR<NativeArg> {
        let (nfv, lfv) = self.mk_aux_let_decl(rt, lv)?;
        Ok(NativeArg::Fvar(nfv, lfv))
    }

    fn mk_unreachable<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, lcnf_ty: Expr) -> NativeArg {
        let p = self.mk_aux_param(rt, lcnf_ty);
        let res = NativeArg::Fvar(p.native_fv, p.lean_fv.clone());
        self.seq.push(Element::Unreach(p));
        res
    }

    fn code_infer_type<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, mut code: Ref<'_, LcnfCode>) -> ToR<Expr> {
        loop {
            match code.view() {
                LcnfCodeView::Let(c) => code = c.k(),
                LcnfCodeView::Fun(c) => code = c.k(),
                LcnfCodeView::Jp(c) => code = c.k(),
                LcnfCodeView::Return(r) => {
                    return self
                        .lookup_lcnf_type_of_lean_fv(r.fvar_id())
                        .ok_or(ToLcnfErr::BailToLean);
                }
                LcnfCodeView::Jmp(j) => {
                    let fty = self
                        .lookup_lcnf_type_of_lean_fv(j.fvar_id())
                        .ok_or(ToLcnfErr::BailToLean)?;
                    let mut args: SmallVec<[NativeArg; 8]> = SmallVec::with_capacity(j.args().len());
                    for a in j.args().iter() {
                        match a.view() {
                            lean::LcnfArgView::Erased => args.push(NativeArg::Erased),
                            lean::LcnfArgView::Fvar(fv) => {
                                let key = NameKey::from_owned(fv.fvar_id().to_owned());
                                let &nfv = self.lean_to_native_fv.get(&key).ok_or(ToLcnfErr::BailToLean)?;
                                args.push(NativeArg::Fvar(nfv, fv.fvar_id().to_owned()));
                            }
                            lean::LcnfArgView::Type(t) => {
                                let e = boundary::to_expr_here(rt, t.expr())?;
                                args.push(NativeArg::Type(e));
                            }
                        }
                    }
                    return Ok(self.infer_app_type_core(rt, fty, &args));
                }
                LcnfCodeView::Unreach(u) => {
                    return Ok(boundary::to_expr_here(rt, u.type_())?);
                }
                LcnfCodeView::Cases(c) => {
                    return Ok(boundary::to_expr_here(rt, c.cases().result_type())?);
                }
                _ => return Err(ToLcnfErr::BailToLean),
            }
        }
    }

    fn mk_forall_params<C: Core>(
        rt: &mut Rt<MetaHost<C>>,
        params: &[NativeParam],
        mut body: Expr,
    ) -> Expr {
        for p in params.iter().rev() {
            let abs = rt.elab().m.st().abstract_fvars(body, &[p.native_fv]);
            body = rt.elab().m.st().pi(p.bn_native, BI::Default, p.lcnf_ty, abs);
        }
        body
    }

    fn mk_aux_fun_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        params: &[NativeParam],
        code: Obj<LcnfCode>,
        code_ty: Expr,
        prefix: Obj<Name>,
    ) -> (u32, Obj<LcnfFunDecl>, Expr) {
        let fun_ty = Self::mk_forall_params(rt, params, code_ty);
        let lean_ty = boundary::lean_expr(&mut rt.host, fun_ty);
        let lean_ps = Obj::array_of(params.iter().map(|p| p.lean.clone()));
        let bn = self.overlay.mk_fresh_binder_name(prefix);
        let fd = self.overlay.mk_fun_decl(bn, lean_ty, lean_ps, code);
        let lean_fv = fd.borrow().fvar_id().to_owned();
        let bn_native = syntax::native_name_ref(&mut rt.host, fd.borrow().binder_name());
        let saved = rt.elab().m.lctx();
        let fv_expr = rt.elab().m.push_local_raw(bn_native, fun_ty, None, BI::Default);
        let native_fv = rt.elab().m.fvar_id(fv_expr);
        rt.elab().m.set_lctx(saved);
        self.bind_fvar(rt, native_fv, lean_fv, fun_ty);
        (native_fv, fd, fun_ty)
    }

    fn mk_aux_jp_decl_from_param<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        param: NativeParam,
        code: Obj<LcnfCode>,
        code_ty: Expr,
    ) -> (u32, Obj<LcnfFunDecl>, Expr) {
        let prefix = self.overlay.name_jp.clone();
        self.mk_aux_fun_decl(rt, &[param], code, code_ty, prefix)
    }

    fn find_fun_in_overlay(&self, fv: Ref<'_, FVarId>) -> Option<Obj<LcnfFunDecl>> {
        loop {
            if let Some(fd) = self.overlay.find_fun(fv) {
                return Some(fd.to_owned());
            }
            if let Some(ld) = self.overlay.find_let(fv)
                && let LcnfLetValueView::Fvar(f) = ld.value().view()
                && f.args().len() == 0
            {
                let next = f.fvar_id().to_owned();
                if next.borrow().same(fv) {
                    return None;
                }
                return self.find_fun_in_overlay(next.borrow());
            }
            return None;
        }
    }

    fn replace_fvars_native<C: Core>(
        rt: &mut Rt<MetaHost<C>>,
        e: Expr,
        sub: &FxHashMap<u32, u32>,
    ) -> Expr {
        if sub.is_empty() || !rt.elab().m.st_ref().has_fvar(e) {
            return e;
        }
        let mut memo: FxHashMap<Expr, Expr> = FxHashMap::default();
        fn go<C: Core>(
            rt: &mut Rt<MetaHost<C>>,
            e: Expr,
            sub: &FxHashMap<u32, u32>,
            memo: &mut FxHashMap<Expr, Expr>,
        ) -> Expr {
            if !rt.elab().m.st_ref().has_fvar(e) {
                return e;
            }
            if let Some(&r) = memo.get(&e) {
                return r;
            }
            let res = match rt.elab().m.st_ref().get(e) {
                E::FVar(i) => match sub.get(&i) {
                    Some(&j) => rt.elab().m.st().mk(E::FVar(j)),
                    None => e,
                },
                E::App(f, a) => {
                    let nf = go(rt, f, sub, memo);
                    let na = go(rt, a, sub, memo);
                    if nf == f && na == a { e } else { rt.elab().m.st().app(nf, na) }
                }
                E::Lam(n, bi, d, b) => {
                    let nd = go(rt, d, sub, memo);
                    let nb = go(rt, b, sub, memo);
                    if nd == d && nb == b { e } else { rt.elab().m.st().lam(n, bi, nd, nb) }
                }
                E::Pi(n, bi, d, b) => {
                    let nd = go(rt, d, sub, memo);
                    let nb = go(rt, b, sub, memo);
                    if nd == d && nb == b { e } else { rt.elab().m.st().pi(n, bi, nd, nb) }
                }
                E::MData(kv, x) => {
                    let nx = go(rt, x, sub, memo);
                    if nx == x { e } else { rt.elab().m.st().mk(E::MData(kv, nx)) }
                }
                E::Proj(s, i, x) => {
                    let nx = go(rt, x, sub, memo);
                    if nx == x { e } else { rt.elab().m.st().mk(E::Proj(s, i, nx)) }
                }
                _ => e,
            };
            memo.insert(e, res);
            res
        }
        go(rt, e, sub, &mut memo)
    }

    fn bind_cases<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        jp_decl: Obj<LcnfFunDecl>,
        cases: NativeCases,
    ) -> ToR<(Obj<LcnfCode>, Expr)> {
        let jp_fv = jp_decl.borrow().fvar_id().to_owned();
        let mut alt_jps: Vec<(Obj<FVarId>, Obj<LcnfFunDecl>)> = Vec::new();
        let mut new_alts: Vec<NativeAlt> = Vec::with_capacity(cases.alts.len());
        let mut result_ty: Option<Expr> = None;
        for alt in cases.alts {
            let new_code = self.bind_cases_go(rt, alt.code.borrow(), jp_fv.borrow(), &mut alt_jps)?;
            let new_ty = self.code_infer_type(rt, new_code.borrow())?;
            result_ty = Some(match result_ty {
                None => new_ty,
                Some(prev) => self.join_types(rt, prev, new_ty),
            });
            new_alts.push(NativeAlt {
                ctor_name: alt.ctor_name,
                params: alt.params,
                code: new_code,
                code_ty: new_ty,
            });
        }
        let Some(res_ty) = result_ty else {
            return Err(ToLcnfErr::BailToLean);
        };
        let new_cases = NativeCases {
            type_name: cases.type_name,
            result_type: res_ty,
            discr_fv: cases.discr_fv,
            discr_lean: cases.discr_lean,
            alts: new_alts,
        };
        let mut result = Obj::<LcnfCode>::cases(new_cases.to_lean(rt));
        // Match `FVarIdMap` (`Std.TreeMap` ordered by `Name.quickCmp`) fold order for remaining alt JPs.
        alt_jps.sort_by(|(a, _), (b, _)| a.borrow().quick_cmp(b.borrow()));
        for (_, alt_jp) in alt_jps {
            result = Obj::<LcnfCode>::jp(alt_jp, result);
        }
        Ok((Obj::<LcnfCode>::jp(jp_decl, result), res_ty))
    }

    fn bind_cases_go<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
        jp_fv: Ref<'_, FVarId>,
        alt_jps: &mut Vec<(Obj<FVarId>, Obj<LcnfFunDecl>)>,
    ) -> ToR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let decl = c.decl();
                let k = c.k();
                if let LcnfCodeView::Return(r) = k.view()
                    && (decl.fvar_id().same(r.fvar_id()) || lean_rt::name::eq(decl.fvar_id(), r.fvar_id()))
                    && let LcnfLetValueView::Fvar(f) = decl.value().view()
                {
                    let f_id = f.fvar_id();
                    if let Some(bn) = self.overlay.get_binder_name(f_id) {
                        let is_alt_prefix = match bn.borrow().view() {
                            lean::NameView::Num(n) => {
                                matches!(n.pre().view(), lean::NameView::Str(s) if s.pre().is_scalar() && s.str().bytes() == b"_alt")
                            }
                            lean::NameView::Str(n) => {
                                matches!(n.pre().view(), lean::NameView::Str(s) if s.pre().is_scalar() && s.str().bytes() == b"_alt")
                            }
                            _ => false,
                        };
                        if is_alt_prefix
                            && let Some(fun_decl) = self.find_fun_in_overlay(f_id)
                        {
                            let args = f.args().to_owned();
                            self.overlay.erase_let_id(decl.fvar_id());
                            if let Some((_, existing)) = alt_jps.iter().find(|(k_id, _)| {
                                k_id.borrow().same(f_id) || lean_rt::name::eq(k_id.borrow(), f_id)
                            }) {
                                return Ok(Obj::<LcnfCode>::jmp(
                                    existing.borrow().fvar_id().to_owned(),
                                    args,
                                ));
                            }
                            let f_params = fun_decl.borrow().params().to_owned();
                            let nargs = args.borrow().len();
                            if nargs > f_params.borrow().len() {
                                return Err(ToLcnfErr::BailToLean);
                            }
                            let mut sub: FxHashMap<u32, u32> = FxHashMap::default();
                            let mut jp_params: SmallVec<[NativeParam; 8]> = SmallVec::with_capacity(nargs);
                            let mut jp_args: SmallVec<[NativeArg; 8]> = SmallVec::with_capacity(nargs);
                            for i in 0..nargs {
                                let p = f_params.borrow().get(i).unwrap();
                                let p_key = NameKey::from_owned(p.fvar_id().to_owned());
                                let &old_nfv = self.lean_to_native_fv.get(&p_key).ok_or(ToLcnfErr::BailToLean)?;
                                let old_ty = *self.fvar_lcnf_types.get(&old_nfv).ok_or(ToLcnfErr::BailToLean)?;
                                let new_ty = Self::replace_fvars_native(rt, old_ty, &sub);
                                let np = self.mk_aux_param(rt, new_ty);
                                sub.insert(old_nfv, np.native_fv);
                                jp_args.push(NativeArg::Fvar(np.native_fv, np.lean_fv.clone()));
                                jp_params.push(np);
                            }
                            let f_key = NameKey::from_owned(f_id.to_owned());
                            let &f_nfv = self.lean_to_native_fv.get(&f_key).ok_or(ToLcnfErr::BailToLean)?;
                            let lv = NativeLetValue::Fvar(f_nfv, f_id.to_owned(), jp_args);
                            let lv_ty = self.infer_let_value_type(rt, &lv)?;
                            let lv_lean = self.native_let_value_to_lean(rt, &lv);
                            let lv_ty_lean = boundary::lean_expr(&mut rt.host, lv_ty);
                            let bn_x = self.overlay.mk_fresh_binder_name(self.overlay.name_x.clone());
                            let let_decl = self.overlay.mk_let_decl(bn_x, lv_ty_lean, lv_lean);
                            let let_fv = let_decl.borrow().fvar_id().to_owned();
                            let let_bn_n = syntax::native_name_ref(&mut rt.host, let_decl.borrow().binder_name());
                            let saved = rt.elab().m.lctx();
                            let let_fv_e = rt.elab().m.push_local_raw(let_bn_n, lv_ty, None, BI::Default);
                            let let_nfv = rt.elab().m.fvar_id(let_fv_e);
                            rt.elab().m.set_lctx(saved);
                            self.bind_fvar(rt, let_nfv, let_fv.clone(), lv_ty);
                            let jmp_code = Obj::<LcnfCode>::jmp(
                                jp_fv.to_owned(),
                                Obj::array_of(std::iter::once(Obj::<LcnfArg>::fvar(let_fv))),
                            );
                            let jp_val = Obj::<LcnfCode>::let_(let_decl, jmp_code);
                            let jp_val_ty = self.code_infer_type(rt, jp_val.borrow())?;
                            let jp_prefix = self.overlay.name_jp.clone();
                            let (_, alt_jp, _) = self.mk_aux_fun_decl(rt, &jp_params, jp_val, jp_val_ty, jp_prefix);
                            let alt_jp_fv = alt_jp.borrow().fvar_id().to_owned();
                            alt_jps.push((f_id.to_owned(), alt_jp));
                            return Ok(Obj::<LcnfCode>::jmp(alt_jp_fv, args));
                        }
                    }
                }
                let nk = self.bind_cases_go(rt, k, jp_fv, alt_jps)?;
                if let Some(pos) = alt_jps.iter().position(|(k_id, _)| {
                    k_id.borrow().same(decl.fvar_id()) || lean_rt::name::eq(k_id.borrow(), decl.fvar_id())
                }) {
                    let (_, alt_jp) = alt_jps.remove(pos);
                    Ok(Obj::<LcnfCode>::let_(decl.to_owned(), Obj::<LcnfCode>::jp(alt_jp, nk)))
                } else {
                    Ok(Obj::<LcnfCode>::let_(decl.to_owned(), nk))
                }
            }
            LcnfCodeView::Fun(c) => {
                let nk = self.bind_cases_go(rt, c.k(), jp_fv, alt_jps)?;
                Ok(Obj::<LcnfCode>::fun(c.decl().to_owned(), nk))
            }
            LcnfCodeView::Jp(c) => {
                let fd = c.decl();
                let nval = self.bind_cases_go(rt, fd.value(), jp_fv, alt_jps)?;
                let nval_ty = self.code_infer_type(rt, nval.borrow())?;
                let ps = fd.params();
                let mut nps: SmallVec<[NativeParam; 8]> = SmallVec::with_capacity(ps.len());
                for p in ps.iter() {
                    let key = NameKey::from_owned(p.fvar_id().to_owned());
                    let &nfv = self.lean_to_native_fv.get(&key).ok_or(ToLcnfErr::BailToLean)?;
                    let &pty = self.fvar_lcnf_types.get(&nfv).ok_or(ToLcnfErr::BailToLean)?;
                    let pbn = syntax::native_name_ref(&mut rt.host, p.binder_name());
                    nps.push(NativeParam {
                        native_fv: nfv,
                        lean_fv: p.fvar_id().to_owned(),
                        bn_native: pbn,
                        lcnf_ty: pty,
                        lean: p.to_owned(),
                    });
                }
                let new_fd_ty = Self::mk_forall_params(rt, &nps, nval_ty);
                let new_fd_ty_lean = boundary::lean_expr(&mut rt.host, new_fd_ty);
                let new_fd = Obj::<LcnfFunDecl>::new(
                    fd.fvar_id().to_owned(),
                    fd.binder_name().to_owned(),
                    ps.to_owned(),
                    new_fd_ty_lean,
                    nval,
                );
                let fd_key = NameKey::from_owned(fd.fvar_id().to_owned());
                if let Some(&fd_nfv) = self.lean_to_native_fv.get(&fd_key) {
                    self.fvar_lcnf_types.insert(fd_nfv, new_fd_ty);
                }
                self.overlay.add_fun_update(new_fd.clone());
                let nk = self.bind_cases_go(rt, c.k(), jp_fv, alt_jps)?;
                Ok(Obj::<LcnfCode>::jp(new_fd, nk))
            }
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                let alts = cs.alts();
                if alts.len() == 0 {
                    return Err(ToLcnfErr::BailToLean);
                }
                let mut nalts: SmallVec<[Obj<LcnfAlt>; 4]> = SmallVec::with_capacity(alts.len());
                let mut res_ty: Option<Expr> = None;
                for alt in alts.iter() {
                    let (nalt, ncode) = match alt.view() {
                        lean::LcnfAltView::Alt(a) => {
                            let nk = self.bind_cases_go(rt, a.code(), jp_fv, alt_jps)?;
                            (Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), a.params().to_owned(), nk.clone()), nk)
                        }
                        lean::LcnfAltView::Default(a) => {
                            let nk = self.bind_cases_go(rt, a.code(), jp_fv, alt_jps)?;
                            (Obj::<LcnfAlt>::default(nk.clone()), nk)
                        }
                        _ => return Err(ToLcnfErr::BailToLean),
                    };
                    let aty = self.code_infer_type(rt, ncode.borrow())?;
                    res_ty = Some(match res_ty {
                        None => aty,
                        Some(prev) => self.join_types(rt, prev, aty),
                    });
                    nalts.push(nalt);
                }
                let rty_lean = boundary::lean_expr(&mut rt.host, res_ty.unwrap());
                Ok(Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                    cs.type_name().to_owned(),
                    rty_lean,
                    cs.discr().to_owned(),
                    Obj::array_of(nalts.into_iter()),
                )))
            }
            LcnfCodeView::Return(r) => Ok(Obj::<LcnfCode>::jmp(
                jp_fv.to_owned(),
                Obj::array_of(std::iter::once(Obj::<LcnfArg>::fvar(r.fvar_id().to_owned()))),
            )),
            LcnfCodeView::Jmp(_) | LcnfCodeView::Unreach(_) => Ok(code.to_owned()),
            _ => Err(ToLcnfErr::BailToLean),
        }
    }

    fn seq_to_code<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut seq: Vec<Element>,
        mut code: Obj<LcnfCode>,
        mut code_ty: Expr,
    ) -> ToR<(Obj<LcnfCode>, Expr)> {
        while let Some(elem) = seq.pop() {
            match elem {
                Element::Jp(d) => code = Obj::<LcnfCode>::jp(d, code),
                Element::Fun(d) => code = Obj::<LcnfCode>::fun(d, code),
                Element::Let(d) => code = Obj::<LcnfCode>::let_(d, code),
                Element::Unreach(p) => {
                    self.overlay.erase_code(code.borrow());
                    self.overlay.erase_param_id(p.lean_fv.borrow());
                    for prev in seq.drain(..) {
                        match prev {
                            Element::Let(d) => self.overlay.erase_let_id(d.borrow().fvar_id()),
                            Element::Fun(d) | Element::Jp(d) => self.overlay.erase_fun_decl(d.borrow(), true),
                            Element::Cases(ap, cs) => {
                                self.overlay.erase_param_id(ap.lean_fv.borrow());
                                let cs_code = Obj::<LcnfCode>::cases(cs.to_lean(rt));
                                self.overlay.erase_code(cs_code.borrow());
                            }
                            Element::Unreach(ap) => self.overlay.erase_param_id(ap.lean_fv.borrow()),
                        }
                    }
                    let ty_lean = boundary::lean_expr(&mut rt.host, code_ty);
                    return Ok((Obj::<LcnfCode>::unreach(ty_lean), code_ty));
                }
                Element::Cases(aux_param, cases) => {
                    if let LcnfCodeView::Return(r) = code.borrow().view() {
                        if aux_param.lean_fv.borrow().same(r.fvar_id())
                            || lean_rt::name::eq(aux_param.lean_fv.borrow(), r.fvar_id())
                        {
                            self.overlay.erase_param_id(aux_param.lean_fv.borrow());
                            code_ty = cases.result_type;
                            code = Obj::<LcnfCode>::cases(cases.to_lean(rt));
                        } else {
                            // Dead `cases` (exact match to `ToLCNF.lean:181`: returns `c` directly!)
                        }
                    } else if { let hb = head_beta(&mut rt.elab().m, aux_param.lcnf_ty); matches!(rt.elab().m.st_ref().get(hb), E::Pi(..)) } {
                        self.overlay.erase_param_id(aux_param.lean_fv.borrow());
                        let cases_code = Obj::<LcnfCode>::cases(cases.to_lean(rt));
                        let fd = Obj::<LcnfFunDecl>::new(
                            aux_param.lean_fv.clone(),
                            aux_param.lean.borrow().binder_name().to_owned(),
                            Obj::array_of(std::iter::empty()),
                            aux_param.lean.borrow().type_().to_owned(),
                            cases_code,
                        );
                        self.overlay.add_fun_fresh(fd.clone());
                        let eta_fd = self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                            unwrap_est(lean_rt::calls::lcnf_fun_decl_eta_expand(rt, fd, cc, cs, coc, cos, Erased)?)
                        })?;
                        code = Obj::<LcnfCode>::fun(eta_fd, code);
                    } else {
                        let (_, jp_decl, _) = self.mk_aux_jp_decl_from_param(rt, aux_param, code, code_ty);
                        let (bound, bound_ty) = self.bind_cases(rt, jp_decl, cases)?;
                        code = bound;
                        code_ty = bound_ty;
                    }
                }
            }
        }
        Ok((code, code_ty))
    }

    fn to_code<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, result: NativeArg) -> ToR<(Obj<LcnfCode>, Expr)> {
        let (fv_n, fv_l) = match result {
            NativeArg::Fvar(nfv, lfv) => (nfv, lfv),
            NativeArg::Erased | NativeArg::Type(_) => self.mk_aux_let_decl(rt, NativeLetValue::Erased)?,
        };
        let ty = *self.fvar_lcnf_types.get(&fv_n).ok_or(ToLcnfErr::BailToLean)?;
        let seq = std::mem::take(&mut self.seq);
        self.seq_to_code(rt, seq, Obj::<LcnfCode>::return_(fv_l), ty)
    }

    fn with_new_scope<C: Core, T>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        f: impl FnOnce(&mut Self, &mut Rt<MetaHost<C>>) -> ToR<T>,
    ) -> ToR<T> {
        let saved_lctx = rt.elab().m.lctx();
        let saved_cache = self.visit_cache.clone();
        let saved_should_cache = self.should_cache;
        let saved_seq = std::mem::take(&mut self.seq);
        let saved_to_any = self.to_any.clone();
        let res = f(self, rt);
        rt.elab().m.set_lctx(saved_lctx);
        self.visit_cache = saved_cache;
        self.should_cache = saved_should_cache;
        self.seq = saved_seq;
        self.to_any = saved_to_any;
        res
    }

    /// A temporary MetaM binder in the source expression. LCNF parameters allocate their own IDs in the overlay.
    fn open_meta_local<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, name: NativeName, ty: Expr, value: Option<Expr>, bi: BI) -> Expr {
        self.overlay.advance_fvar_ids(1);
        rt.elab().m.push_local(name, ty, value, bi, false)
    }

    fn eta_expand_n<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr, n: usize) -> ToR<Expr> {
        if n == 0 {
            return Ok(e);
        }
        let saved_lctx = rt.elab().m.lctx();
        let res = (|| -> ToR<Expr> {
            let mut ty = self.infer_type(rt, e)?;
            let mut xs: SmallVec<[Expr; 8]> = SmallVec::with_capacity(n);
            for _ in 0..n {
                ty = rt
                    .elab()
                    .m
                    .with_transparency(Transparency::Default, |m| m.whnf(ty))
                    .map_err(|_| ToLcnfErr::BailToLean)?;
                match rt.elab().m.st_ref().get(ty) {
                    E::Pi(bn, bi, d, b) => {
                        let fv = self.open_meta_local(rt, bn, d, None, bi);
                        xs.push(fv);
                        ty = rt.elab().m.st().instantiate1(b, fv);
                    }
                    _ => break,
                }
            }
            let app = rt.elab().m.st().apps(e, &xs);
            rt.elab().m.mk_lambda(&xs, app).map_err(|_| ToLcnfErr::BailToLean)
        })();
        rt.elab().m.set_lctx(saved_lctx);
        res
    }

    fn count_proof_over_app<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut motive: Expr,
        max_args: usize,
    ) -> ToR<usize> {
        let saved_lctx = rt.elab().m.lctx();
        let res = (|| -> ToR<usize> {
            let mut lam_xs: SmallVec<[Expr; 8]> = SmallVec::new();
            while let E::Lam(bn, bi, d, b) = rt.elab().m.st_ref().get(motive) {
                let d_inst = if lam_xs.is_empty() { d } else { rt.elab().m.st().instantiate_rev(d, &lam_xs) };
                let fv = self.open_meta_local(rt, bn, d_inst, None, bi);
                lam_xs.push(fv);
                motive = b;
            }
            let mut body = if lam_xs.is_empty() { motive } else { rt.elab().m.st().instantiate_rev(motive, &lam_xs) };
            let mut domains: SmallVec<[Expr; 8]> = SmallVec::new();
            while let E::Pi(bn, bi, d, b) = rt.elab().m.st_ref().get(body) {
                let fv = self.open_meta_local(rt, bn, d, None, bi);
                domains.push(d);
                body = rt.elab().m.st().instantiate1(b, fv);
            }
            let mut count = 0;
            for d in domains.into_iter().take(max_args) {
                if !self.is_prop(rt, d)? { break; }
                count += 1;
            }
            Ok(count)
        })();
        rt.elab().m.set_lctx(saved_lctx);
        res
    }

    fn mk_proof_over_app<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr, n: usize) -> ToR<Expr> {
        if n == 0 {
            return Ok(e);
        }
        let mut ty = self.infer_type(rt, e)?;
        let mut head_foralls = 0usize;
        {
            let mut t = ty;
            while let E::Pi(_, _, _, b) = rt.elab().m.st_ref().get(t) {
                head_foralls += 1;
                t = b;
            }
        }
        if head_foralls < n {
            let saved_lctx = rt.elab().m.lctx();
            let expanded = (|| -> ToR<Expr> {
                let mut cur = ty;
                let mut xs: SmallVec<[Expr; 8]> = SmallVec::with_capacity(n);
                for _ in 0..n {
                    cur = rt
                        .elab()
                        .m
                        .with_transparency(Transparency::Default, |m| m.whnf(cur))
                        .map_err(|_| ToLcnfErr::BailToLean)?;
                    match rt.elab().m.st_ref().get(cur) {
                        E::Pi(bn, bi, d, b) => {
                            let fv = self.open_meta_local(rt, bn, d, None, bi);
                            xs.push(fv);
                            cur = rt.elab().m.st().instantiate1(b, fv);
                        }
                        _ => break,
                    }
                }
                rt.elab().m.mk_forall(&xs, cur).map_err(|_| ToLcnfErr::BailToLean)
            })();
            rt.elab().m.set_lctx(saved_lctx);
            ty = expanded?;
        }
        let mut vars: SmallVec<[Expr; 8]> = SmallVec::with_capacity(n);
        let mut cur = ty;
        for _ in 0..n {
            loop {
                match rt.elab().m.st_ref().get(cur) {
                    E::MData(_, inner) => cur = inner,
                    E::Pi(_, _, t, b) => {
                        let t_inst = if vars.is_empty() { t } else { rt.elab().m.st().instantiate_rev(t, &vars) };
                        let p = self.mk_lc_proof(rt, t_inst);
                        vars.push(p);
                        cur = b;
                        break;
                    }
                    _ => return Err(ToLcnfErr::BailToLean),
                }
            }
        }
        Ok(rt.elab().m.st().beta(e, &vars))
    }

    fn eta_reduce_implicit<C: Core>(rt: &mut Rt<MetaHost<C>>, e: Expr) -> Expr {
        if let E::Lam(bn, bi, d, b) = rt.elab().m.st_ref().get(e)
            && bi == BI::Implicit
        {
            let b2 = Self::eta_reduce_implicit(rt, b);
            if let E::App(f, a) = rt.elab().m.st_ref().get(b2)
                && matches!(rt.elab().m.st_ref().get(a), E::BVar(0))
                && !rt.elab().m.st_ref().has_loose_bvar(f, 0)
            {
                return rt.elab().m.st().lower_loose(f, 1, 1);
            }
            if b2 == b {
                return e;
            }
            return rt.elab().m.st().lam(bn, bi, d, b2);
        }
        e
    }

    fn must_eta_expand<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr) -> ToR<bool> {
        let (h, _) = rt.elab().m.st_ref().app_head(e);
        let E::Const(decl_name, _) = rt.elab().m.st_ref().get(h) else {
            return Ok(false);
        };
        if decl_name == self.special.eq_ndrec {
            return Ok(true);
        }
        if matches!(
            rt.elab().m.find(decl_name).map(|c| &c.kind),
            Some(ConstKind::Rec { .. } | ConstKind::Ctor { .. } | ConstKind::Quot { .. })
        ) {
            return Ok(true);
        }
        if rt.elab().m.info().projections.contains_key(&decl_name) {
            return Ok(true);
        }
        let flags = self.const_flags(rt, decl_name)?;
        Ok((flags & (FLAG_CASES_ON_LIKE | FLAG_NO_CONFUSION)) != 0)
    }

    fn constant_replacer<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr) -> ToR<Option<Expr>> {
        let (fn_e, args) = rt.elab().m.st().app_args(e);
        let E::Const(decl_name, us_id) = rt.elab().m.st_ref().get(fn_e) else {
            return Ok(None);
        };
        // 1. replaceUnsafeRecName
        if let Some(safe_name) = {
            let names = &rt.elab().m.st_ref().names;
            if names.last_str(decl_name) == Some("_unsafe_rec") {
                Some(names.prefix(decl_name))
            } else {
                None
            }
        } {
            let us: SmallVec<[Level; 4]> = rt.elab().m.st_ref().lv.list_get(us_id).iter().copied().collect();
            let c = rt.elab().m.st().cnst(safe_name, &us);
            return Ok(Some(rt.elab().m.st().apps(c, &args)));
        }
        // 2. inlineMatcher
        if let Some((arity, info, alt_params)) = self.matcher(rt, decl_name)? {
            if args.len() < arity {
                return Ok(Some(self.eta_expand_n(rt, e, arity - args.len())?));
            }
            // Lean's matcher expansion opens the alternatives as local lets. Classifying their
            // types can itself open binders, which share the compiler's Core name generator.
            let name = syntax::lean_name_owned(&mut rt.host, decl_name);
            let us: SmallVec<[Level; 4]> = rt.elab().m.st_ref().lv.list_get(us_id).iter().copied().collect();
            let levels = Obj::list_of(us.iter().map(|&u| handles::level(&mut rt.host, u)));
            let matcher_args = Obj::array_of(args[..arity].iter().map(|&a| boundary::lean_expr(&mut rt.host, a)));
            let source_ctx = rt.elab().m.lctx();
            let lctx = super::state::lean_lctx(rt, source_ctx)?;
            let mut ctx = lean_rt::calls::fresh_meta_context(rt, Obj::scalar(0))?.into_mut();
            ctx.set_lctx(lctx);
            let ctx = ctx.into_obj();
            let state = lean_rt::calls::meta_state_default(rt)?;
            let state = rt.new_ref(state);
            let (core_ctx, core_st) = (self.core_ctx, self.core_st);
            let inlined = self.with_lean(rt, |rt| {
                unwrap_est(lean_rt::calls::lcnf_inline_matcher_alts(
                    rt, name, levels, info, alt_params, Obj::small(0), matcher_args, Obj::empty(),
                    ctx.borrow(), state.borrow(), core_ctx, core_st, Erased,
                )?)
            })?;
            let inlined = boundary::to_expr_here(rt, inlined.borrow())?;
            return Ok(Some(rt.elab().m.st().apps(inlined, &args[arity..])));
        }
        let flags = self.const_flags(rt, decl_name)?;
        if (flags & FLAG_MATCHER_LIKE) != 0 {
            let (lparams, val) = {
                let c = rt.elab().m.find(decl_name).ok_or(ToLcnfErr::BailToLean)?;
                let v = match &c.kind {
                    ConstKind::Def { value, .. } | ConstKind::Opaque { value, .. } => *value,
                    _ => return Err(ToLcnfErr::BailToLean),
                };
                (c.lparams.clone(), v)
            };
            let us: SmallVec<[Level; 4]> = rt.elab().m.st_ref().lv.list_get(us_id).iter().copied().collect();
            let inst_val = rt.elab().m.st().instantiate_lparams(val, &lparams, &us);
            return Ok(Some(rt.elab().m.st().beta(inst_val, &args)));
        }
        // 3. csimp
        if (flags & FLAG_CSIMP) != 0 {
            let fn_lean = boundary::lean_expr(&mut rt.host, fn_e);
            let env_c = self.env.clone();
            let repl_opt = self.flush_and_reload(rt, |rt, _cc, _cs, coc, cos| {
                unwrap_est(lean_rt::calls::lcnf_csimp_replace_const(
                    rt,
                    env_c,
                    fn_lean.borrow(),
                    coc,
                    cos,
                    Erased,
                )?)
            })?;
            if let Some(new_fn_lean) = repl_opt.borrow().get() {
                let new_fn = boundary::to_expr_here(rt, new_fn_lean)?;
                return Ok(Some(rt.elab().m.st().apps(new_fn, &args)));
            }
        }
        // 4. macroInline
        if (flags & FLAG_MACRO_INLINE) != 0 {
            let (lparams, val) = {
                let c = rt.elab().m.find(decl_name).ok_or(ToLcnfErr::BailToLean)?;
                let v = match &c.kind {
                    ConstKind::Def { value, .. } | ConstKind::Opaque { value, .. } => *value,
                    _ => return Err(ToLcnfErr::BailToLean),
                };
                (c.lparams.clone(), v)
            };
            let us: SmallVec<[Level; 4]> = rt.elab().m.st_ref().lv.list_get(us_id).iter().copied().collect();
            let inst_val = rt.elab().m.st().instantiate_lparams(val, &lparams, &us);
            return Ok(Some(rt.elab().m.st().beta(inst_val, &args)));
        }
        Ok(None)
    }

    fn get_cases_info<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        decl_name: NativeName,
        flags: u8,
    ) -> ToR<Option<CasesInfo>> {
        if (flags & FLAG_CASES_ON_LIKE) == 0 {
            return Ok(None);
        }
        if let Some((cached, binders)) = self.cases_info_cache.get(&decl_name) {
            // getCasesInfo? opens both the eliminator's telescope and each alternative's on every lookup.
            self.overlay.advance_fvar_ids(*binders);
            return Ok(Some(cached.clone()));
        }
        let info_ty = rt.elab().m.find(decl_name).ok_or(ToLcnfErr::BailToLean)?.ty;
        let saved_lctx = rt.elab().m.lctx();
        let mut binders = 0;
        let computed = (|| -> ToR<CasesInfo> {
            rt.elab().m.set_lctx(Ctx(0));
            let mut cur = info_ty;
            let mut xs: SmallVec<[Expr; 16]> = SmallVec::new();
            let mut xs_tys: SmallVec<[Expr; 16]> = SmallVec::new();
            while let E::Pi(bn, bi, d, b) = rt.elab().m.st_ref().get(cur) {
                let d_inst = if xs.is_empty() { d } else { rt.elab().m.st().instantiate_rev(d, &xs) };
                let fv = rt.elab().m.push_local(bn, d_inst, None, bi, false);
                xs.push(fv);
                xs_tys.push(d_inst);
                cur = b;
            }
            let r = if xs.is_empty() { cur } else { rt.elab().m.st().instantiate_rev(cur, &xs) };
            let E::App(_, r_arg) = rt.elab().m.st_ref().get(r) else {
                return Err(ToLcnfErr::BailToLean);
            };
            let (r_fn, _) = rt.elab().m.st_ref().app_head(r);
            let discr_pos = xs.iter().position(|&x| x == r_arg).ok_or(ToLcnfErr::BailToLean)?;
            let motive_pos = xs.iter().position(|&x| x == r_fn).ok_or(ToLcnfErr::BailToLean)?;
            let (discr_head, _) = rt.elab().m.st_ref().app_head(xs_tys[discr_pos]);
            let E::Const(ind_name, _) = rt.elab().m.st_ref().get(discr_head) else {
                return Err(ToLcnfErr::BailToLean);
            };
            let tail_start = discr_pos + 1;
            let has_side_cond = if tail_start < xs_tys.len() {
                let mut t = xs_tys[tail_start];
                while let E::Pi(_, _, _, b) = rt.elab().m.st_ref().get(t) {
                    t = b;
                }
                let (h, _) = rt.elab().m.st_ref().app_head(t);
                h != r_fn
            } else {
                false
            };
            let alts_start = discr_pos + if has_side_cond { 2 } else { 1 };
            let alts_end = xs.len();
            let mut alt_infos: SmallVec<[CasesAltInfo; 4]> = SmallVec::with_capacity(alts_end - alts_start);
            binders += xs.len() as u64;
            let alt_lctx = rt.elab().m.lctx();
            for idx in alts_start..alts_end {
                let mut at = xs_tys[idx];
                let mut nys = 0usize;
                let mut ys: SmallVec<[Expr; 8]> = SmallVec::new();
                while let E::Pi(bn, bi, d, b) = rt.elab().m.st_ref().get(at) {
                    let d_inst = if ys.is_empty() { d } else { rt.elab().m.st().instantiate_rev(d, &ys) };
                    let fv = rt.elab().m.push_local(bn, d_inst, None, bi, false);
                    ys.push(fv);
                    nys += 1;
                    at = b;
                }
                binders += ys.len() as u64;
                let mr = if ys.is_empty() { at } else { rt.elab().m.st().instantiate_rev(at, &ys) };
                let E::App(_, motive_arg) = rt.elab().m.st_ref().get(mr) else {
                    return Err(ToLcnfErr::BailToLean);
                };
                if matches!(rt.elab().m.st_ref().get(motive_arg), E::FVar(_)) {
                    alt_infos.push(CasesAltInfo::Default { num_hyps: nys });
                } else {
                    let (mh, _) = rt.elab().m.st_ref().app_head(motive_arg);
                    let E::Const(ctor_name, _) = rt.elab().m.st_ref().get(mh) else {
                        return Err(ToLcnfErr::BailToLean);
                    };
                    let num_fields = match rt.elab().m.find(ctor_name).map(|c| &c.kind) {
                        Some(ConstKind::Ctor { nfields, .. }) => *nfields as usize,
                        _ => return Err(ToLcnfErr::BailToLean),
                    };
                    alt_infos.push(CasesAltInfo::Ctor { ctor_name, num_fields });
                }
                rt.elab().m.set_lctx(alt_lctx);
            }
            Ok(CasesInfo {
                ind_name,
                arity: xs.len(),
                discr_pos,
                motive_pos,
                alts_start,
                alts_end,
                alt_infos,
            })
        })();
        rt.elab().m.set_lctx(saved_lctx);
        let ci = computed?;
        self.overlay.advance_fvar_ids(binders);
        self.cases_info_cache.insert(decl_name, (ci.clone(), binders));
        Ok(Some(ci))
    }

    fn visit<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr) -> ToR<NativeArg> {
        if self.rec_depth >= self.max_rec_depth {
            return Err(ToLcnfErr::BailToLean);
        }
        self.rec_depth += 1;
        let r = self.visit_inner(rt, e);
        self.rec_depth -= 1;
        r
    }

    fn visit_inner<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr) -> ToR<NativeArg> {
        if self.is_lc_proof(rt, e) {
            return Ok(NativeArg::Erased);
        }
        let ty = self.infer_type(rt, e)?;
        if self.is_prop(rt, ty)? {
            return Ok(NativeArg::Erased);
        }
        if self.is_type_former_type(rt, ty)? {
            return Ok(NativeArg::Erased);
        }
        self.visit_core(rt, e)
    }

    fn visit_app_arg<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr) -> ToR<NativeArg> {
        if self.is_lc_proof(rt, e) {
            return Ok(NativeArg::Erased);
        }
        let ty = self.infer_type(rt, e)?;
        if self.is_prop(rt, ty)? {
            return Ok(NativeArg::Erased);
        }
        if self.is_type_former_type(rt, ty)? {
            let lcnf_ty = self.to_lcnf_type(rt, ty)?;
            if Self::is_predicate_type(rt, lcnf_ty) {
                Ok(NativeArg::Erased)
            } else {
                let lcnf_e = self.to_lcnf_type(rt, e)?;
                Ok(NativeArg::Type(lcnf_e))
            }
        } else {
            self.visit_core(rt, e)
        }
    }

    fn visit_core<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr) -> ToR<NativeArg> {
        if self.rec_depth >= self.max_rec_depth {
            return Err(ToLcnfErr::BailToLean);
        }
        self.rec_depth += 1;
        let res = self.visit_core_inner(rt, e);
        self.rec_depth -= 1;
        res
    }

    fn visit_core_inner<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr) -> ToR<NativeArg> {
        let key = VisitKey::new(rt, e, self.expected_type, self.ignore_noncomputable)?;
        let st = rt.elab().m.st_ref();
        if let Some((_, arg)) = self.visit_cache.find(key.hash, |(k, _)| k.eqv(&key, st)) {
            return Ok(arg.clone());
        }
        let r = match rt.elab().m.st_ref().get(e) {
            E::App(..) | E::Const(..) => self.visit_app(rt, e)?,
            E::Proj(s, i, inner) => self.visit_proj(rt, s, i, inner)?,
            E::MData(_, inner) => self.visit(rt, inner)?,
            E::Lam(..) => self.visit_lambda(rt, e)?,
            E::Let(..) => self.visit_let(rt, e)?,
            E::Nat(n) => self.let_value_to_arg(rt, NativeLetValue::LitNat(n))?,
            E::BigNat(idx) => {
                let v = rt.elab().m.st_ref().ex.bignats[idx as usize].clone();
                self.let_value_to_arg(rt, NativeLetValue::LitBigNat(v))?
            }
            E::Str(idx) => {
                let s = rt.elab().m.st_ref().ex.strs[idx as usize].to_string();
                self.let_value_to_arg(rt, NativeLetValue::LitStr(s))?
            }
            E::FVar(fv) => {
                if self.to_any.contains(&fv) {
                    NativeArg::Erased
                } else {
                    let lfv = match self.native_to_lean_fv.get(&fv) {
                        Some(o) => o.clone(),
                        None => return Err(ToLcnfErr::BailToLean),
                    };
                    NativeArg::Fvar(fv, lfv)
                }
            }
            _ => return Err(ToLcnfErr::BailToLean),
        };
        if self.should_cache {
            let st = rt.elab().m.st_ref();
            self.visit_cache.entry(key.hash, |(k, _)| k.eqv(&key, st), |(k, _)| k.hash)
                .insert((key, r.clone()));
        }
        Ok(r)
    }

    fn visit_app<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr) -> ToR<NativeArg> {
        if let Some(e2) = self.constant_replacer(rt, e)? {
            return self.visit_core(rt, e2);
        }
        self.visit_app_core(rt, e)
    }

    fn visit_app_core<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr) -> ToR<NativeArg> {
        let (fn_e, args) = rt.elab().m.st().app_args(e);
        if let E::Const(decl_name, us_id) = rt.elab().m.st_ref().get(fn_e) {
            let flags = self.const_flags(rt, decl_name)?;
            if !self.ignore_noncomputable && (flags & FLAG_COMPUTABLE_OK) == 0 {
                return Err(ToLcnfErr::BailToLean);
            }
            if decl_name == self.special.with_ptr_eq {
                if args.len() < 5 {
                    let expanded = self.eta_expand_n(rt, e, 5 - args.len())?;
                    return self.visit(rt, expanded);
                }
                let ctx = rt.elab().m.lctx();
                let lctx = super::state::lean_lctx(rt, ctx)?;
                let ty = boundary::lean_expr(&mut rt.host, args[0]);
                self.flush_and_reload(rt, |rt, _, _, core_ctx, core_st| {
                    let mut meta_ctx = lean_rt::calls::fresh_meta_context(rt, Obj::scalar(0))?.into_mut();
                    meta_ctx.set_lctx(lctx);
                    let init = lean_rt::calls::meta_state_default(rt)?;
                    let meta_st = rt.new_ref(init);
                    unwrap_est(lean_rt::calls::lcnf_check_ptr_eq_type(rt, ty, meta_ctx.into_obj().borrow(),
                        meta_st.borrow(), core_ctx, core_st, Erased)?)
                })?;
                let st = rt.elab().m.st();
                let head = st.mk(E::Const(self.special.with_ptr_eq_unsafe, us_id));
                let lowered = st.apps(head, &args);
                return self.visit_core(rt, lowered);
            }
            if decl_name == self.special.quot_lift {
                return self.visit_quot_lift(rt, e, fn_e, &args);
            }
            if decl_name == self.special.quot_mk {
                return self.visit_ctor(rt, 3, e);
            }
            if decl_name == self.special.eq_rec
                || decl_name == self.special.eq_rec_on
                || decl_name == self.special.eq_ndrec
            {
                return self.visit_eq_rec(rt, e, decl_name, &args);
            }
            if decl_name == self.special.heq_rec || decl_name == self.special.heq_ndrec {
                return self.visit_heq_rec(rt, e, decl_name, &args);
            }
            if decl_name == self.special.and_rec || decl_name == self.special.iff_rec {
                return self.visit_and_iff_rec(rt, e, &args, 3);
            }
            if decl_name == self.special.false_rec || decl_name == self.special.empty_rec {
                return self.visit_unreach_app(rt, e, 2, &args);
            }
            if decl_name == self.special.lc_unreachable {
                return self.visit_unreach_app(rt, e, 1, &args);
            }
            if let Some(ci) = self.get_cases_info(rt, decl_name, flags)? {
                return self.visit_cases(rt, &ci, e, fn_e, &args);
            }
            if let Some(ConstKind::Ctor { nparams, nfields, .. }) =
                rt.elab().m.find(decl_name).map(|c| &c.kind)
            {
                let arity = (*nparams + *nfields) as usize;
                return self.visit_ctor(rt, arity, e);
            }
            if (flags & FLAG_NO_CONFUSION) != 0 {
                return Err(ToLcnfErr::BailToLean);
            }
            if let Some(proj_info) = rt.elab().m.info().projections.get(&decl_name) {
                return self.visit_proj_fn(rt, proj_info, e, decl_name, us_id, &args);
            }
            return self.visit_app_default_const(rt, decl_name, us_id, flags, &args);
        }
        let saved_exp = self.expected_type;
        self.expected_type = None;
        let f_arg = self.visit(rt, fn_e);
        self.expected_type = saved_exp;
        match f_arg? {
            NativeArg::Erased | NativeArg::Type(_) => Ok(NativeArg::Erased),
            NativeArg::Fvar(nfv, lfv) => {
                let mut nargs: SmallVec<[NativeArg; 8]> = SmallVec::with_capacity(args.len());
                self.expected_type = None;
                for &a in &args {
                    let na = self.visit_app_arg(rt, a);
                    if na.is_err() {
                        self.expected_type = saved_exp;
                    }
                    nargs.push(na?);
                }
                self.expected_type = saved_exp;
                self.let_value_to_arg(rt, NativeLetValue::Fvar(nfv, lfv, nargs))
            }
        }
    }

    fn visit_app_default_const<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        decl_name: NativeName,
        us_id: crate::level::Levels,
        flags: u8,
        args: &[Expr],
    ) -> ToR<NativeArg> {
        let saved_exp = self.expected_type;
        self.expected_type = None;
        let mut nargs: SmallVec<[NativeArg; 8]> = SmallVec::with_capacity(args.len());
        for &a in args {
            let r = self.visit_app_arg(rt, a);
            if r.is_err() {
                self.expected_type = saved_exp;
            }
            nargs.push(r?);
        }
        self.expected_type = saved_exp;
        if (flags & FLAG_NEVER_EXTRACT) != 0 {
            self.should_cache = false;
        }
        let us: SmallVec<[Level; 4]> = rt.elab().m.st_ref().lv.list_get(us_id).iter().copied().collect();
        self.let_value_to_arg(rt, NativeLetValue::Const(decl_name, us, nargs))
    }

    fn mk_over_application<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        app: NativeArg,
        args: &[Expr],
        arity: usize,
    ) -> ToR<NativeArg> {
        if args.len() == arity {
            return Ok(app);
        }
        match app {
            NativeArg::Fvar(nfv, lfv) => {
                let mut nargs: SmallVec<[NativeArg; 8]> = SmallVec::with_capacity(args.len() - arity);
                for &a in &args[arity..] {
                    nargs.push(self.visit_app_arg(rt, a)?);
                }
                self.let_value_to_arg(rt, NativeLetValue::Fvar(nfv, lfv, nargs))
            }
            NativeArg::Erased | NativeArg::Type(_) => Ok(NativeArg::Erased),
        }
    }

    fn visit_ctor<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, arity: usize, e: Expr) -> ToR<NativeArg> {
        let saved_exp = self.expected_type;
        self.expected_type = None;
        let res = (|| -> ToR<NativeArg> {
            let (fn_e, args) = rt.elab().m.st().app_args(e);
            if args.len() < arity {
                let expanded = self.eta_expand_n(rt, e, arity - args.len())?;
                return self.visit(rt, expanded);
            }
            let E::Const(decl_name, us_id) = rt.elab().m.st_ref().get(fn_e) else {
                return Err(ToLcnfErr::BailToLean);
            };
            let ctor_nparams = match rt.elab().m.find(decl_name).map(|c| &c.kind) {
                Some(ConstKind::Ctor { nparams, .. }) => Some(*nparams as usize),
                _ => None,
            };
            let saved_ign = self.ignore_noncomputable;
            let mut nargs: SmallVec<[NativeArg; 8]> = SmallVec::with_capacity(args.len());
            for (idx, &a) in args.iter().enumerate() {
                self.ignore_noncomputable = saved_ign || ctor_nparams.is_some_and(|np| idx < np);
                let na = self.visit_app_arg(rt, a);
                if na.is_err() {
                    self.ignore_noncomputable = saved_ign;
                }
                nargs.push(na?);
            }
            self.ignore_noncomputable = saved_ign;
            let flags = self.const_flags(rt, decl_name)?;
            if (flags & FLAG_NEVER_EXTRACT) != 0 {
                self.should_cache = false;
            }
            let us: SmallVec<[Level; 4]> = rt.elab().m.st_ref().lv.list_get(us_id).iter().copied().collect();
            self.let_value_to_arg(rt, NativeLetValue::Const(decl_name, us, nargs))
        })();
        self.expected_type = saved_exp;
        res
    }

    fn visit_quot_lift<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        e: Expr,
        fn_e: Expr,
        args: &[Expr],
    ) -> ToR<NativeArg> {
        let arity = 6;
        let saved_exp = self.expected_type;
        self.expected_type = None;
        let res = (|| -> ToR<NativeArg> {
            if args.len() < arity {
                let expanded = self.eta_expand_n(rt, e, arity - args.len())?;
                return self.visit(rt, expanded);
            }
            let alpha = self.visit_app_arg(rt, args[0])?;
            let r = self.visit_app_arg(rt, args[1])?;
            let f = self.visit_app_arg(rt, args[3])?;
            let q = self.visit_app_arg(rt, args[5])?;
            let E::Const(_, us_id) = rt.elab().m.st_ref().get(fn_e) else {
                return Err(ToLcnfErr::BailToLean);
            };
            let us_slice = rt.elab().m.st_ref().lv.list_get(us_id);
            if us_slice.len() != 2 {
                return Err(ToLcnfErr::BailToLean);
            }
            let u = us_slice[0];
            let (invq_n, invq_l) = self.mk_aux_let_decl(
                rt,
                NativeLetValue::Const(
                    self.special.quot_lc_inv,
                    smallvec::smallvec![u],
                    smallvec::smallvec![alpha, r, q],
                ),
            )?;
            match f {
                NativeArg::Erased => Ok(NativeArg::Erased),
                NativeArg::Type(_) => Err(ToLcnfErr::BailToLean),
                NativeArg::Fvar(fnfv, flfv) => {
                    let app = self.let_value_to_arg(
                        rt,
                        NativeLetValue::Fvar(fnfv, flfv, smallvec::smallvec![NativeArg::Fvar(invq_n, invq_l)]),
                    )?;
                    self.mk_over_application(rt, app, args, arity)
                }
            }
        })();
        self.expected_type = saved_exp;
        res
    }

    fn visit_eq_rec<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        e: Expr,
        decl_name: NativeName,
        args: &[Expr],
    ) -> ToR<NativeArg> {
        let arity = 6;
        let saved_exp = self.expected_type;
        self.expected_type = None;
        let res = (|| -> ToR<NativeArg> {
            if args.len() < arity {
                let expanded = self.eta_expand_n(rt, e, arity - args.len())?;
                return self.visit(rt, expanded);
            }
            let minor_pos = if decl_name == self.special.eq_rec || decl_name == self.special.eq_ndrec {
                3
            } else {
                5
            };
            let minor = self.visit(rt, args[minor_pos])?;
            self.mk_over_application(rt, minor, args, arity)
        })();
        self.expected_type = saved_exp;
        res
    }

    fn visit_heq_rec<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        e: Expr,
        decl_name: NativeName,
        args: &[Expr],
    ) -> ToR<NativeArg> {
        let arity = 7;
        let saved_exp = self.expected_type;
        self.expected_type = None;
        let res = (|| -> ToR<NativeArg> {
            if args.len() < arity {
                let expanded = self.eta_expand_n(rt, e, arity - args.len())?;
                return self.visit(rt, expanded);
            }
            let minor_pos = if decl_name == self.special.heq_rec || decl_name == self.special.heq_ndrec {
                3
            } else {
                6
            };
            let minor = self.visit(rt, args[minor_pos])?;
            self.mk_over_application(rt, minor, args, arity)
        })();
        self.expected_type = saved_exp;
        res
    }

    fn visit_unreach_app<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        e: Expr,
        arity: usize,
        args: &[Expr],
    ) -> ToR<NativeArg> {
        let saved_exp = self.expected_type;
        self.expected_type = None;
        let res = (|| -> ToR<NativeArg> {
            if args.len() < arity {
                let expanded = self.eta_expand_n(rt, e, arity - args.len())?;
                return self.visit(rt, expanded);
            }
            let ty = self.infer_type(rt, e)?;
            let lcnf_ty = self.to_lcnf_type(rt, ty)?;
            Ok(self.mk_unreachable(rt, lcnf_ty))
        })();
        self.expected_type = saved_exp;
        res
    }

    fn visit_and_iff_rec<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        e: Expr,
        args: &[Expr],
        minor_pos: usize,
    ) -> ToR<NativeArg> {
        let arity = 5;
        let saved_exp = self.expected_type;
        self.expected_type = None;
        let res = (|| -> ToR<NativeArg> {
            if args.len() < arity {
                let expanded = self.eta_expand_n(rt, e, arity - args.len())?;
                return self.visit(rt, expanded);
            }
            let ha = self.mk_lc_proof(rt, args[0]);
            let hb = self.mk_lc_proof(rt, args[1]);
            let minor = rt.elab().m.st().beta(args[minor_pos], &[ha, hb]);
            let full = rt.elab().m.st().apps(minor, &args[arity..]);
            self.visit(rt, full)
        })();
        self.expected_type = saved_exp;
        res
    }

    fn visit_proj_fn<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        proj_info: crate::info::ProjInfo,
        e: Expr,
        decl_name: NativeName,
        us_id: crate::level::Levels,
        args: &[Expr],
    ) -> ToR<NativeArg> {
        let type_name = {
            let names = &rt.elab().m.st_ref().names;
            if proj_info.ctor.is_anon() {
                return Err(ToLcnfErr::BailToLean);
            }
            names.prefix(proj_info.ctor)
        };
        if is_runtime_builtin_native(&rt.elab().m, type_name) {
            let arity = proj_info.nparams as usize + 1;
            if args.len() < arity {
                let expanded = self.eta_expand_n(rt, e, arity - args.len())?;
                return self.visit(rt, expanded);
            }
            let flags = self.const_flags(rt, decl_name)?;
            return self.visit_app_default_const(rt, decl_name, us_id, flags, args);
        }
        let (lparams, val) = {
            let c = rt.elab().m.find(decl_name).ok_or(ToLcnfErr::BailToLean)?;
            let v = match &c.kind {
                ConstKind::Def { value, .. } | ConstKind::Opaque { value, .. } => *value,
                _ => return Err(ToLcnfErr::BailToLean),
            };
            (c.lparams.clone(), v)
        };
        let us: SmallVec<[Level; 4]> = rt.elab().m.st_ref().lv.list_get(us_id).iter().copied().collect();
        let f = rt.elab().m.st().instantiate_lparams(val, &lparams, &us);
        let beta = rt.elab().m.st().beta(f, args);
        self.visit(rt, beta)
    }

    fn visit_bounded_lambda<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut e: Expr,
        mut n: usize,
    ) -> ToR<(SmallVec<[NativeParam; 4]>, Expr)> {
        let mut xs: SmallVec<[Expr; 8]> = SmallVec::with_capacity(n);
        let mut ps: SmallVec<[NativeParam; 4]> = SmallVec::with_capacity(n);
        while n > 0 {
            let E::Lam(bn, _, d, b) = rt.elab().m.st_ref().get(e) else {
                break;
            };
            let d_inst = if xs.is_empty() { d } else { rt.elab().m.st().instantiate_rev(d, &xs) };
            let borrow = Self::is_marked_borrowed(rt, d_inst);
            let (p, fv) = self.mk_param(rt, bn, d_inst, borrow)?;
            xs.push(fv);
            ps.push(p);
            e = b;
            n -= 1;
        }
        let body = if xs.is_empty() { e } else { rt.elab().m.st().instantiate_rev(e, &xs) };
        Ok((ps, body))
    }

    fn visit_lambda_binders<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut e: Expr,
    ) -> ToR<(SmallVec<[NativeParam; 4]>, Expr, Option<Expr>)> {
        let mut xs: SmallVec<[Expr; 8]> = SmallVec::new();
        let mut ps: SmallVec<[NativeParam; 4]> = SmallVec::new();
        let mut e_ty_opt = self.expected_type;
        while let E::Lam(bn, _, d, b) = rt.elab().m.st_ref().get(e) {
            let d_inst = if xs.is_empty() { d } else { rt.elab().m.st().instantiate_rev(d, &xs) };
            let (borrow, next_ety) = if let Some(ety) = e_ty_opt
                && let E::Pi(_, _, d_exp, b_exp) = rt.elab().m.st_ref().get(ety)
            {
                (
                    Self::is_marked_borrowed(rt, d_inst) || Self::is_marked_borrowed(rt, d_exp),
                    Some(b_exp),
                )
            } else {
                (Self::is_marked_borrowed(rt, d_inst), None)
            };
            let (p, fv) = self.mk_param(rt, bn, d_inst, borrow)?;
            xs.push(fv);
            ps.push(p);
            e = b;
            e_ty_opt = next_ety;
        }
        let body = if xs.is_empty() { e } else { rt.elab().m.st().instantiate_rev(e, &xs) };
        let body_ety = e_ty_opt.map(|et| {
            if xs.is_empty() {
                et
            } else {
                rt.elab().m.st().instantiate_rev(et, &xs)
            }
        });
        Ok((ps, body, body_ety))
    }

    fn visit_alt<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        alt_info: &CasesAltInfo,
        e: Expr,
        nproofs: usize,
    ) -> ToR<(Expr, NativeAlt)> {
        self.with_new_scope(rt, |this, rt| match alt_info {
            CasesAltInfo::Default { num_hyps } => {
                let e2 = this.mk_proof_over_app(rt, e, num_hyps + nproofs)?;
                let arg = this.visit(rt, e2)?;
                let (c, c_ty) = this.to_code(rt, arg)?;
                Ok((
                    c_ty,
                    NativeAlt {
                        ctor_name: None,
                        params: SmallVec::new(),
                        code: c,
                        code_ty: c_ty,
                    },
                ))
            }
            CasesAltInfo::Ctor { ctor_name, num_fields } => {
                let saved_exp = this.expected_type;
                this.expected_type = None;
                let (mut ps, mut body) = this.visit_bounded_lambda(rt, e, *num_fields)?;
                if ps.len() < *num_fields {
                    let expanded = this.eta_expand_n(rt, body, *num_fields - ps.len())?;
                    let (ps2, body2, _) = this.visit_lambda_binders(rt, expanded)?;
                    ps.extend(ps2);
                    body = body2;
                }
                this.expected_type = saved_exp;
                for p in &mut ps {
                    let fv_e = rt.elab().m.st().mk(E::FVar(p.native_fv));
                    let p_orig_ty = this.infer_type(rt, fv_e)?;
                    if this.is_type_former_type(rt, p_orig_ty)? {
                        this.to_any.insert(p.native_fv);
                    }
                    let new_ty = this.apply_to_any(rt, p.lcnf_ty);
                    if new_ty != p.lcnf_ty {
                        p.lcnf_ty = new_ty;
                        this.fvar_lcnf_types.insert(p.native_fv, new_ty);
                        let lean_ty = boundary::lean_expr(&mut rt.host, new_ty);
                        let updated = Obj::<LcnfParam>::new(
                            p.lean_fv.clone(),
                            p.lean.borrow().binder_name().to_owned(),
                            lean_ty,
                            p.lean.borrow().borrow(),
                        );
                        this.overlay.add_param_update(updated.clone());
                        p.lean = updated;
                    }
                }
                let body2 = this.mk_proof_over_app(rt, body, nproofs)?;
                let arg = this.visit(rt, body2)?;
                let (c, c_ty) = this.to_code(rt, arg)?;
                Ok((
                    c_ty,
                    NativeAlt {
                        ctor_name: Some(*ctor_name),
                        params: ps,
                        code: c,
                        code_ty: c_ty,
                    },
                ))
            }
        })
    }

    fn visit_cases<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        ci: &CasesInfo,
        e: Expr,
        fn_e: Expr,
        args: &[Expr],
    ) -> ToR<NativeArg> {
        if args.len() < ci.arity {
            let expanded = self.eta_expand_n(rt, e, ci.arity - args.len())?;
            return self.visit(rt, expanded);
        }
        let nproofs = self.count_proof_over_app(rt, args[ci.motive_pos], args.len() - ci.arity)?;
        let arity = ci.arity + nproofs;
        let prefix_app = rt.elab().m.st().apps(fn_e, &args[..arity]);
        let prefix_ty = self.infer_type(rt, prefix_app)?;
        let mut result_ty = self.to_lcnf_type(rt, prefix_ty)?;
        let (ind_ty, ind_nparams, ind_ctors) = {
            let c = rt.elab().m.find(ci.ind_name).ok_or(ToLcnfErr::BailToLean)?;
            match &c.kind {
                ConstKind::Induct { nparams, ctors, .. } => (c.ty, *nparams as usize, ctors.clone()),
                _ => return Err(ToLcnfErr::BailToLean),
            }
        };
        if ci.alt_infos.is_empty() {
            return Ok(self.mk_unreachable(rt, result_ty));
        }
        let saved_lctx = rt.elab().m.lctx();
        rt.elab().m.set_lctx(Ctx(0));
        let is_ind_pred = (|| -> ToR<bool> {
            let mut ty = ind_ty;
            loop {
                let w = rt.elab().m.with_transparency(Transparency::Default, |m| m.whnf(ty))
                    .map_err(|_| ToLcnfErr::BailToLean)?;
                match rt.elab().m.st_ref().get(w) {
                    E::Pi(n, bi, d, b) => {
                        let x = self.open_meta_local(rt, n, d, None, bi);
                        ty = rt.elab().m.st().instantiate1(b, x);
                    }
                    E::Sort(l) => return Ok(is_zero_level(&rt.elab().m, l)),
                    _ => return Ok(false),
                }
            }
        })();
        rt.elab().m.set_lctx(saved_lctx);
        if is_ind_pred? {
            if ci.alt_infos.len() != 1 || ind_ctors.is_empty() {
                return Err(ToLcnfErr::BailToLean);
            }
            let ctor_ty = rt.elab().m.find(ind_ctors[0]).ok_or(ToLcnfErr::BailToLean)?.ty;
            let CasesAltInfo::Ctor { num_fields, .. } = ci.alt_infos[0] else {
                return Err(ToLcnfErr::BailToLean);
            };
            let saved_lctx = rt.elab().m.lctx();
            let field_args = (|| -> ToR<SmallVec<[Expr; 8]>> {
                rt.elab().m.set_lctx(Ctx(0));
                let mut cur = ctor_ty;
                let mut params: SmallVec<[Expr; 8]> = SmallVec::new();
                let mut param_tys: SmallVec<[Expr; 8]> = SmallVec::new();
                while let E::Pi(bn, bi, d, b) = rt.elab().m.st_ref().get(cur) {
                    let d_inst = if params.is_empty() { d } else { rt.elab().m.st().instantiate_rev(d, &params) };
                    let fv = self.open_meta_local(rt, bn, d_inst, None, bi);
                    params.push(fv);
                    param_tys.push(d_inst);
                    cur = b;
                }
                let ind_app = if params.is_empty() { cur } else { rt.elab().m.st().instantiate_rev(cur, &params) };
                let (_, ind_app_args) = rt.elab().m.st().app_args(ind_app);
                let index_args = &ind_app_args[ind_nparams..];
                let mut out: SmallVec<[Expr; 8]> = SmallVec::with_capacity(num_fields);
                for i in 0..num_fields {
                    let p = params[ind_nparams + i];
                    let fa = if let Some(idx_i) = index_args.iter().position(|&a| a == p) {
                        args[ind_nparams + 1 + idx_i]
                    } else {
                        self.mk_lc_proof(rt, param_tys[ind_nparams + i])
                    };
                    out.push(fa);
                }
                Ok(out)
            })();
            rt.elab().m.set_lctx(saved_lctx);
            let field_args = field_args?;
            let f = args[ci.alts_start];
            let applied = rt.elab().m.st().apps(f, &field_args);
            if args.len() == ci.arity {
                return self.visit(rt, applied);
            }
            let saved_exp = self.expected_type;
            self.expected_type = None;
            let res = (|| -> ToR<NativeArg> {
                let over = self.mk_proof_over_app(rt, applied, nproofs)?;
                let r = self.visit(rt, over)?;
                self.mk_over_application(rt, r, args, arity)
            })();
            self.expected_type = saved_exp;
            return res;
        }
        let saved_exp = self.expected_type;
        self.expected_type = None;
        let discr = self.visit_app_arg(rt, args[ci.discr_pos]);
        self.expected_type = saved_exp;
        let (discr_n, discr_l) = match discr? {
            NativeArg::Fvar(nfv, lfv) => (nfv, lfv),
            NativeArg::Erased | NativeArg::Type(_) => self.mk_aux_let_decl(rt, NativeLetValue::Erased)?,
        };
        let mut alts: Vec<NativeAlt> = Vec::with_capacity(ci.alt_infos.len());
        for (offset, alt_info) in ci.alt_infos.iter().enumerate() {
            let (alt_ty, alt) = self.visit_alt(rt, alt_info, args[ci.alts_start + offset], nproofs)?;
            result_ty = self.join_types(rt, alt_ty, result_ty);
            alts.push(alt);
        }
        let cases = NativeCases {
            type_name: ci.ind_name,
            result_type: result_ty,
            discr_fv: discr_n,
            discr_lean: discr_l,
            alts,
        };
        let aux_param = self.mk_aux_param(rt, result_ty);
        let result_arg = NativeArg::Fvar(aux_param.native_fv, aux_param.lean_fv.clone());
        self.seq.push(Element::Cases(aux_param, cases));
        self.expected_type = None;
        let out = self.mk_over_application(rt, result_arg, args, arity);
        self.expected_type = saved_exp;
        out
    }

    fn visit_lambda<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Expr) -> ToR<NativeArg> {
        let b = Self::eta_reduce_implicit(rt, e);
        if !matches!(rt.elab().m.st_ref().get(b), E::Lam(..)) && !self.must_eta_expand(rt, b)? {
            return self.visit(rt, b);
        }
        let (nfv, fun_decl) = self.with_new_scope(rt, |this, rt| {
            let (ps, body, body_ety) = this.visit_lambda_binders(rt, e)?;
            let saved_exp = this.expected_type;
            this.expected_type = body_ety;
            let body_arg = this.visit(rt, body);
            this.expected_type = saved_exp;
            let (code, code_ty) = this.to_code(rt, body_arg?)?;
            let prefix = this.overlay.name_f.clone();
            let (nfv, fd, _) = this.mk_aux_fun_decl(rt, &ps, code, code_ty, prefix);
            Ok((nfv, fd))
        })?;
        let lfv = fun_decl.borrow().fvar_id().to_owned();
        self.seq.push(Element::Fun(fun_decl));
        Ok(NativeArg::Fvar(nfv, lfv))
    }

    fn visit_proj<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        s: NativeName,
        idx: ProjIndex,
        inner: Expr,
    ) -> ToR<NativeArg> {
        if is_runtime_builtin_native(&rt.elab().m, s) {
            return Err(ToLcnfErr::BailToLean);
        }
        let ProjIndex::Small(i) = idx else {
            return Err(ToLcnfErr::BailToLean);
        };
        let saved_exp = self.expected_type;
        self.expected_type = None;
        let inner_arg = self.visit(rt, inner);
        self.expected_type = saved_exp;
        match inner_arg? {
            NativeArg::Erased | NativeArg::Type(_) => Ok(NativeArg::Erased),
            NativeArg::Fvar(nfv, lfv) => {
                self.let_value_to_arg(rt, NativeLetValue::Proj(s, i as usize, nfv, lfv))
            }
        }
    }

    fn visit_let<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, mut e: Expr) -> ToR<NativeArg> {
        let mut xs: SmallVec<[Expr; 8]> = SmallVec::new();
        while let E::Let(bn, ty, val, body, _) = rt.elab().m.st_ref().get(e) {
            let ty_inst = if xs.is_empty() { ty } else { rt.elab().m.st().instantiate_rev(ty, &xs) };
            let val_inst = if xs.is_empty() { val } else { rt.elab().m.st().instantiate_rev(val, &xs) };
            if self.is_prop(rt, ty_inst)? || self.is_type_former_type(rt, ty_inst)? {
                xs.push(val_inst);
            } else {
                let ty_lcnf = self.to_lcnf_type(rt, ty_inst)?;
                let saved_exp = self.expected_type;
                self.expected_type = Some(ty_lcnf);
                let val_arg = self.visit(rt, val_inst);
                self.expected_type = saved_exp;
                let (_, fv_e) = self.mk_let_decl(rt, bn, ty_inst, val_inst, ty_lcnf, &val_arg?)?;
                xs.push(fv_e);
            }
            e = body;
        }
        let tail = if xs.is_empty() { e } else { rt.elab().m.st().instantiate_rev(e, &xs) };
        self.visit(rt, tail)
    }
}

lean_rt::prim! {
    /// Whole-pass native implementation of `Lean.Compiler.LCNF.ToLCNF.toLCNF`.
    fn lcnf_to_lcnf[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfToLcnf => (e, e_type, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfCode>> {
        if c_ctx.phase() != 0 {
            return rt.fallback_fn((e, e_type, c_ctx, c_st, core_ctx, core_st, w));
        }
        let Some(max_rec_depth) = core_ctx.to_cold().max_rec_depth().to_machine::<u64>() else {
            return rt.fallback_fn((e, e_type, c_ctx, c_st, core_ctx, core_st, w));
        };
        let Some(rec_depth) = core_ctx.curr_rec_depth().to_machine::<u64>() else {
            return rt.fallback_fn((e, e_type, c_ctx, c_st, core_ctx, core_st, w));
        };
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((e, e_type, c_ctx, c_st, core_ctx, core_st, w));
        }
        let is_module = checked_env.is_module();
        let exporting = checked_env.exporting();
        env::to_lcnf_flags_begin(rt, checked_env)?;
        let Some(csimp_smap) = env::csimp_smap_in(rt, checked_env)? else {
            return rt.fallback_fn((e, e_type, c_ctx, c_st, core_ctx, core_st, w));
        };
        let Some(overlay) = PureOverlay::from_state(rt, c_st, core_st) else {
            return rt.fallback_fn((e, e_type, c_ctx, c_st, core_ctx, core_st, w));
        };
        let native_e = boundary::to_expr_here(rt, e.borrow())?;
        let native_ty = boundary::to_expr_here(rt, e_type.borrow())?;
        // Bail if input expression has free variables or metavariables (ToLCNF.run starts with empty lctx).
        if rt.elab().m.st_ref().has_fvar(native_e) || rt.elab().m.st_ref().has_mvar(native_e) {
            drop(overlay);
            return rt.fallback_fn((e, e_type, c_ctx, c_st, core_ctx, core_st, w));
        }
        let names = LcnfTypeNames::new(&mut rt.elab().m);
        let special = SpecialNames::new(&mut rt.elab().m);
        let old_lctx = rt.elab().m.lctx();
        rt.elab().m.set_lctx(Ctx(0));
        let saved_view = rt.elab().m.enter_view(exporting);

        let mut runner = ToLcnfRunner {
            c_ctx,
            c_st,
            core_ctx,
            core_st,
            env: env_obj,
            csimp_smap,
            is_module,
            exporting,
            max_rec_depth,
            rec_depth,
            names,
            special,
            overlay,
            orig_c_st: None,
            orig_core_st: None,
            expected_type: Some(native_ty),
            ignore_noncomputable: false,
            should_cache: true,
            visit_cache: hashbrown::HashTable::new(),
            infer_cache: FxHashMap::default(),
            is_prop_cache: FxHashMap::default(),
            type_cache: TypeCache::default(),
            is_type_former_cache: TypeCache::default(),
            cases_info_cache: FxHashMap::default(),
            fvar_lcnf_types: FxHashMap::default(),
            lean_to_native_fv: FxHashMap::default(),
            native_to_lean_fv: FxHashMap::default(),
            to_any: FxHashSet::default(),
            seq: Vec::new(),
        };

        let res = (|| -> ToR<Obj<LcnfCode>> {
            let arg = runner.visit(rt, native_e)?;
            let (code, _) = runner.to_code(rt, arg)?;
            Ok(code)
        })();

        rt.elab().m.set_lctx(old_lctx);
        rt.elab().m.leave_view(saved_view);

        match res {
            Ok(code) => {
                runner.orig_c_st = None;
                runner.orig_core_st = None;
                runner.overlay.flush(rt, c_st, core_st)?;
                Ok(Obj::<EstOut<Any, Any, LcnfCode>>::ok(code))
            }
            Err(ToLcnfErr::Trap(t)) => Err(t),
            Err(ToLcnfErr::LeanErr(err)) => {
                runner.orig_c_st = None;
                runner.orig_core_st = None;
                runner.overlay.flush(rt, c_st, core_st)?;
                Ok(Obj::<EstOut<Any, Any, LcnfCode>>::error(err))
            }
            Err(ToLcnfErr::BailToLean) => {
                let orig_c = runner.orig_c_st.take();
                let orig_core = runner.orig_core_st.take();
                drop(runner);
                if let Some(st) = orig_c {
                    c_st.modify(rt, |_| (st, ()))?;
                }
                if let Some(st) = orig_core {
                    core_st.modify(rt, |_| (st, ()))?;
                }
                rt.fallback_fn((e, e_type, c_ctx, c_st, core_ctx, core_st, w))
            }
        }
    }
}


/// Native port of `Meta.lambdaTelescope value fun xs body => Meta.mkLambdaFVars xs (← Meta.etaExpand body)`.
fn eta_expand_decl_value<C: Core>(m: &mut C, value: Expr, fresh: &mut u64) -> ToR<Expr> {
    let mut xs: SmallVec<[Expr; 16]> = SmallVec::new();
    let mut cur = value;
    while let E::Lam(bn, bi, dom, body) = m.st_ref().get(cur) {
        let dom_inst = if xs.is_empty() { dom } else { m.st().instantiate_rev(dom, &xs) };
        *fresh += 1;
        let fv = m.push_local(bn, dom_inst, None, bi, false);
        xs.push(fv);
        cur = body;
    }
    let body = if xs.is_empty() { cur } else { m.st().instantiate_rev(cur, &xs) };
    let body_ty = m
        .with_transparency(Transparency::Default, |m| m.infer(body))
        .map_err(|_| ToLcnfErr::BailToLean)?;
    let mut ys: SmallVec<[Expr; 8]> = SmallVec::new();
    let mut ty_cur = body_ty;
    loop {
        let ty_w = m
            .with_transparency(Transparency::Default, |m| m.whnf(ty_cur))
            .map_err(|_| ToLcnfErr::BailToLean)?;
        if let E::Pi(bn, bi, dom, b) = m.st_ref().get(ty_w) {
            *fresh += 1;
            let fv = m.push_local(bn, dom, None, bi, false);
            ys.push(fv);
            ty_cur = m.st().instantiate1(b, fv);
        } else {
            break;
        }
    }
    let eta_body = if ys.is_empty() {
        body
    } else {
        let app = m.st().apps(body, &ys);
        m.mk_lambda(&ys, app).map_err(|_| ToLcnfErr::BailToLean)?
    };
    if xs.is_empty() {
        Ok(eta_body)
    } else {
        m.mk_lambda(&xs, eta_body).map_err(|_| ToLcnfErr::BailToLean)
    }
}

lean_rt::prim! {
    /// Whole-pass native implementation of `Lean.Compiler.LCNF.toDecl`.
    /// Eliminates the `Meta.MetaM.run'` round-trip (`toLCNFType` + `Meta.etaExpand`) and
    /// feeds native `(value, lcnf_type)` directly into `ToLcnfRunner`.
    fn lcnf_to_decl[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfToDecl => (decl_name_arg, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        if c_ctx.phase() != 0 || options::ignore_borrow_annotation(core_ctx) {
            return rt.fallback_fn((decl_name_arg, c_ctx, c_st, core_ctx, core_st, w));
        }
        let Some(max_rec_depth) = core_ctx.to_cold().max_rec_depth().to_machine::<u64>() else {
            return rt.fallback_fn((decl_name_arg, c_ctx, c_st, core_ctx, core_st, w));
        };
        let Some(rec_depth) = core_ctx.curr_rec_depth().to_machine::<u64>() else {
            return rt.fallback_fn((decl_name_arg, c_ctx, c_st, core_ctx, core_st, w));
        };
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decl_name_arg, c_ctx, c_st, core_ctx, core_st, w));
        }
        let is_module = checked_env.is_module();
        let exporting = checked_env.exporting();

        let raw_native = syntax::native_name_ref(&mut rt.host, decl_name_arg.borrow());
        let (native_decl_name, decl_name) = {
            let names = &rt.elab().m.st_ref().names;
            if names.last_str(raw_native) == Some("_unsafe_rec") {
                let base = names.prefix(raw_native);
                (base, syntax::lean_name_owned(&mut rt.host, base))
            } else {
                (raw_native, decl_name_arg.clone())
            }
        };
        if lean_rt::calls::is_extern(rt, env_obj.clone(), decl_name.clone())?
            || lean_rt::calls::lcnf_has_init_attr(rt, env_obj.clone(), decl_name.clone())?
            || lean_rt::calls::lcnf_is_export(rt, env_obj.clone(), decl_name.clone())?
        {
            return rt.fallback_fn((decl_name_arg, c_ctx, c_st, core_ctx, core_st, w));
        }

        let unsafe_rec_name = rt.elab().m.st().names.str(native_decl_name, "_unsafe_rec");
        let (info_type, info_value, lparams, safe) = {
            let saved_view = rt.elab().m.enter_view(exporting);
            let out = (|| {
                let m = &rt.elab().m;
                let info = m.find(unsafe_rec_name).or_else(|| m.find(native_decl_name))?;
                let val = match &info.kind {
                    ConstKind::Def { value, .. } | ConstKind::Opaque { value, .. } => *value,
                    _ => return None,
                };
                let (ty, lps) = (info.ty, info.lparams.clone());
                let safe = match rt.elab().m.find(native_decl_name) {
                    None => true,
                    Some(c) => {
                        if c.unsafe_ {
                            false
                        } else if matches!(c.kind, ConstKind::Opaque { .. }) {
                            rt.elab().m.find(unsafe_rec_name).is_none()
                        } else {
                            true
                        }
                    }
                };
                Some((ty, val, lps, safe))
            })();
            rt.elab().m.leave_view(saved_view);
            match out {
                Some(x) => x,
                None => return rt.fallback_fn((decl_name_arg, c_ctx, c_st, core_ctx, core_st, w)),
            }
        };
        if rt.elab().m.st_ref().has_fvar(info_value) || rt.elab().m.st_ref().has_mvar(info_value) {
            return rt.fallback_fn((decl_name_arg, c_ctx, c_st, core_ctx, core_st, w));
        }

        let inline_attr = lean_rt::calls::get_inline_attribute(rt, env_obj.clone(), decl_name.clone())?;
        env::to_lcnf_flags_begin(rt, checked_env)?;
        let Some(csimp_smap) = env::csimp_smap_in(rt, checked_env)? else {
            return rt.fallback_fn((decl_name_arg, c_ctx, c_st, core_ctx, core_st, w));
        };
        let Some(overlay) = PureOverlay::from_state(rt, c_st, core_st) else {
            return rt.fallback_fn((decl_name_arg, c_ctx, c_st, core_ctx, core_st, w));
        };
        let names = LcnfTypeNames::new(&mut rt.elab().m);
        let special = SpecialNames::new(&mut rt.elab().m);
        let old_lctx = rt.elab().m.lctx();
        rt.elab().m.set_lctx(Ctx(0));
        let saved_view = rt.elab().m.enter_view(exporting);

        let mut fresh = 0;
        let prep: ToR<(Expr, Expr)> = (|| {
            let lcnf_ty = to_lcnf_type_full(&mut rt.elab().m, info_type, is_module, &mut fresh)
                .ok_or(ToLcnfErr::BailToLean)?;
            let expanded = eta_expand_decl_value(&mut rt.elab().m, info_value, &mut fresh)?;
            rt.elab().m.set_lctx(Ctx(0));
            Ok((lcnf_ty, expanded))
        })();

        let (lcnf_ty, expanded) = match prep {
            Ok(x) => x,
            Err(ToLcnfErr::Trap(t)) => {
                rt.elab().m.set_lctx(old_lctx);
                rt.elab().m.leave_view(saved_view);
                return Err(t);
            }
            Err(_) => {
                rt.elab().m.set_lctx(old_lctx);
                rt.elab().m.leave_view(saved_view);
                drop(overlay);
                return rt.fallback_fn((decl_name_arg, c_ctx, c_st, core_ctx, core_st, w));
            }
        };

        let mut overlay = overlay;
        overlay.advance_fvar_ids(fresh);
        let mut runner = ToLcnfRunner {
            c_ctx,
            c_st,
            core_ctx,
            core_st,
            env: env_obj,
            csimp_smap,
            is_module,
            exporting,
            max_rec_depth,
            rec_depth,
            names,
            special,
            overlay,
            orig_c_st: None,
            orig_core_st: None,
            expected_type: Some(lcnf_ty),
            ignore_noncomputable: false,
            should_cache: true,
            visit_cache: hashbrown::HashTable::new(),
            infer_cache: FxHashMap::default(),
            is_prop_cache: FxHashMap::default(),
            type_cache: TypeCache::default(),
            is_type_former_cache: TypeCache::default(),
            cases_info_cache: FxHashMap::default(),
            fvar_lcnf_types: FxHashMap::default(),
            lean_to_native_fv: FxHashMap::default(),
            native_to_lean_fv: FxHashMap::default(),
            to_any: FxHashSet::default(),
            seq: Vec::new(),
        };

        let res = (|| -> ToR<Obj<LcnfCode>> {
            let arg = runner.visit(rt, expanded)?;
            let (code, _) = runner.to_code(rt, arg)?;
            Ok(code)
        })();

        rt.elab().m.set_lctx(old_lctx);
        rt.elab().m.leave_view(saved_view);

        match res {
            Ok(code) => {
                let (params, val_code) = match code.borrow().view() {
                    LcnfCodeView::Fun(fc) if matches!(fc.k().view(), LcnfCodeView::Return(_)) => {
                        let fd = fc.decl();
                        let ps = fd.params().to_owned();
                        let vc = fd.value().to_owned();
                        runner.overlay.erase_fun_decl(fd, false);
                        (ps, vc)
                    }
                    _ => (Obj::array_of(std::iter::empty()), code),
                };
                runner.orig_c_st = None;
                runner.orig_core_st = None;
                runner.overlay.flush(rt, c_st, core_st)?;
                drop(runner);
                let lparams_lean = Obj::list_of(lparams.iter().map(|&n| syntax::lean_name_owned(&mut rt.host, n)));
                let lean_ty = boundary::lean_expr(&mut rt.host, lcnf_ty);
                let need_eta = get_arrow_arity(rt, lean_ty.clone())? > params.borrow().len();
                let sig = Obj::<LcnfSignature>::new(decl_name, lparams_lean, lean_ty, params, safe);
                let decl = Obj::<LcnfDecl>::new(sig, Obj::<LcnfDeclValue>::code(val_code), false, inline_attr);
                if need_eta {
                    lean_rt::calls::lcnf_decl_eta_expand(rt, decl, c_ctx, c_st, core_ctx, core_st, w)
                } else {
                    Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl))
                }
            }
            Err(ToLcnfErr::Trap(t)) => Err(t),
            Err(ToLcnfErr::LeanErr(err)) => {
                runner.orig_c_st = None;
                runner.orig_core_st = None;
                runner.overlay.flush(rt, c_st, core_st)?;
                Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::error(err))
            }
            Err(ToLcnfErr::BailToLean) => {
                let orig_c = runner.orig_c_st.take();
                let orig_core = runner.orig_core_st.take();
                drop(runner);
                if let Some(st) = orig_c {
                    c_st.modify(rt, |_| (st, ()))?;
                }
                if let Some(st) = orig_core {
                    core_st.modify(rt, |_| (st, ()))?;
                }
                rt.fallback_fn((decl_name_arg, c_ctx, c_st, core_ctx, core_st, w))
            }
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(lcnf_to_lcnf::<C>());
    rt.over_sig(lcnf_to_decl::<C>());
}
