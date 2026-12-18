//! Lean's structural simplifier `Sym.Simp` (`Sym/Simp/SimpM`, `Main`, `App`, `CongrInfo`, `Result`, `Simproc`): a
//! term is given to the `pre` method, then its parts are simplified by congruence (`CongrInfo` says how), then the
//! `post` method runs; a step that changes the term is followed by simplifying the result. Results are cached by the
//! shared term, in a persistent cache unless they depend on the local context. Proofs are built without inferring the
//! types of proofs.
use super::{CongrInfo, SymState};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::simp::Kind;
use crate::expr::{BI, E, Expr};
use crate::meta::{R, err};
use rustc_hash::FxHashMap;
use std::rc::Rc;

/// Lean's `Sym.Simp.Result`: no change, or a new term with a proof of `e = e'`. `done` stops further simplification
/// of the result; `cd` says the result depends on the local context.
#[derive(Clone, Copy, Debug)]
pub enum SymRes {
    Rfl { done: bool, cd: bool },
    Step { e: Expr, proof: Expr, done: bool, cd: bool },
}

impl SymRes {
    pub const RFL: SymRes = SymRes::Rfl { done: false, cd: false };
    pub fn rfl(done: bool, cd: bool) -> SymRes {
        SymRes::Rfl { done, cd }
    }
    pub fn rfl_cd(cd: bool) -> SymRes {
        SymRes::Rfl { done: false, cd }
    }
    pub fn step(e: Expr, proof: Expr) -> SymRes {
        SymRes::Step { e, proof, done: false, cd: false }
    }
    pub fn step_cd(e: Expr, proof: Expr, cd: bool) -> SymRes {
        SymRes::Step { e, proof, done: false, cd }
    }
    pub fn cd(self) -> bool {
        match self {
            SymRes::Rfl { cd, .. } | SymRes::Step { cd, .. } => cd,
        }
    }
    pub fn is_rfl(self) -> bool {
        matches!(self, SymRes::Rfl { .. })
    }
    /// Lean's `withContextDependent`.
    pub fn with_cd(self) -> SymRes {
        match self {
            SymRes::Rfl { done, .. } => SymRes::Rfl { done, cd: true },
            SymRes::Step { e, proof, done, .. } => SymRes::Step { e, proof, done, cd: true },
        }
    }
    /// `with_cd` when `cd` and the result is not context-dependent yet.
    pub fn or_cd(self, cd: bool) -> SymRes {
        if cd && !self.cd() { self.with_cd() } else { self }
    }
    /// Cbv's `markAsDoneIfFailed`.
    pub fn mark_done_if_failed(self) -> SymRes {
        match self {
            SymRes::Rfl { cd, .. } => SymRes::Rfl { done: true, cd },
            s => s,
        }
    }
}

/// Lean's `Sym.Simp.Config`.
#[derive(Clone, Copy, Debug)]
pub struct SimpConfig {
    pub max_steps: u64,
    pub max_discharge_depth: u64,
}

impl Default for SimpConfig {
    fn default() -> Self {
        SimpConfig { max_steps: 100_000, max_discharge_depth: 2 }
    }
}

/// Lean's `Sym.Simp.State`.
#[derive(Default)]
pub struct SimpState {
    pub num_steps: u64,
    pub persistent: FxHashMap<Expr, SymRes>,
    pub transient: FxHashMap<Expr, SymRes>,
}

/// Lean's `Sym.Simp.Methods`: the `pre` and `post` simprocs of a simplification.
pub trait SymMethods<C: Core> {
    fn pre(&self, el: &mut Elab<C>, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes>;
    fn post(&self, el: &mut Elab<C>, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes>;
}

/// A running `SimpM`: the `SymM` state, the simplifier's state, configuration and methods.
pub struct SimpCx<'a, C: Core> {
    pub sym: &'a mut SymState,
    pub st: SimpState,
    pub cfg: SimpConfig,
    pub discharge_depth: u64,
    pub methods: &'a dyn SymMethods<C>,
}

impl<C: Core> Elab<C> {
    /// Lean's `SimpM.run'`: `f` in a fresh simplification of `methods` and `cfg`.
    pub(in crate::elab) fn sym_simp_run<T>(&mut self, sym: &mut SymState, methods: &dyn SymMethods<C>, cfg: SimpConfig, f: impl FnOnce(&mut Self, &mut SimpCx<'_, C>) -> R<T>) -> R<T> {
        let mut cx = SimpCx { sym, st: SimpState::default(), cfg, discharge_depth: 0, methods };
        f(self, &mut cx)
    }

    /// Lean's `Sym.Simp.simp` (`simpImpl`).
    pub(in crate::elab) fn sym_simp(&mut self, cx: &mut SimpCx<'_, C>, e1: Expr) -> R<SymRes> {
        self.with_inc_rec_depth(|me| me.sym_simp_impl(cx, e1))
    }

    fn sym_simp_impl(&mut self, cx: &mut SimpCx<'_, C>, e1: Expr) -> R<SymRes> {
        if !self.m.tick() {
            return Err(self.m.limit_error("simp"));
        }
        if cx.st.num_steps >= cx.cfg.max_steps {
            return err("`simp` failed: maximum number of steps exceeded");
        }
        if let Some(&r) = cx.st.persistent.get(&e1) {
            return Ok(r);
        }
        if let Some(&r) = cx.st.transient.get(&e1) {
            return Ok(r);
        }
        cx.st.num_steps += 1;
        let methods = cx.methods;
        let r1 = methods.pre(self, cx, e1)?;
        match r1 {
            SymRes::Rfl { done: true, .. } | SymRes::Step { done: true, .. } => Ok(self.sym_cache(cx, e1, r1)),
            SymRes::Step { e: e2, proof: h1, done: false, cd: cd1 } => {
                let r2 = self.sym_simp(cx, e2)?;
                let r = self.sym_eq_trans_result(cx.sym, e1, e2, h1, r2, cd1)?;
                Ok(self.sym_cache(cx, e1, r))
            }
            SymRes::Rfl { done: false, cd: cd1 } => {
                let r2 = self.sym_simp_step(cx, e1)?;
                let r2 = match r2 {
                    SymRes::Step { done: true, .. } | SymRes::Rfl { done: true, .. } => r2,
                    SymRes::Rfl { done: false, cd } => methods.post(self, cx, e1)?.or_cd(cd),
                    SymRes::Step { e: e2, proof: h1, done: false, cd } => {
                        let r = methods.post(self, cx, e2)?;
                        self.sym_eq_trans_result(cx.sym, e1, e2, h1, r, cd)?
                    }
                };
                let r2 = r2.or_cd(cd1);
                match r2 {
                    SymRes::Rfl { .. } | SymRes::Step { done: true, .. } => Ok(self.sym_cache(cx, e1, r2)),
                    SymRes::Step { e: e2, proof: h1, done: false, cd } => {
                        let r3 = self.sym_simp(cx, e2)?;
                        let r = self.sym_eq_trans_result(cx.sym, e1, e2, h1, r3, cd)?;
                        Ok(self.sym_cache(cx, e1, r))
                    }
                }
            }
        }
    }

    fn sym_cache(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, r: SymRes) -> SymRes {
        if r.cd() {
            cx.st.transient.insert(e, r);
        } else {
            cx.st.persistent.insert(e, r);
        }
        r
    }

    /// Lean's `simpStep`: congruence on the parts of `e`.
    fn sym_simp_step(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        match self.m.st_ref().get(e) {
            E::Nat(_) | E::BigNat(_) | E::Str(_) | E::Sort(_) | E::BVar(_) | E::Const(..) | E::FVar(_) | E::MVar(_) => Ok(SymRes::RFL),
            E::Proj(..) => err("unexpected kernel projection term during simplification\npre-process and fold them as projection applications"),
            E::MData(kv, b) => match self.sym_simp(cx, b)? {
                SymRes::Rfl { cd, .. } => Ok(SymRes::rfl_cd(cd)),
                SymRes::Step { e: b2, proof, cd, .. } => {
                    let m = self.m.st().mdata(kv, b2);
                    let m = self.sym_share_inc(cx.sym, m)?;
                    Ok(SymRes::step_cd(m, proof, cd))
                }
            },
            E::Lam(..) | E::Pi(..) | E::Let(..) => err("Sym.Simp: binders are not supported yet"),
            E::App(..) => self.sym_simp_app_args(cx, e),
        }
    }

    /// Lean's `mkEqTrans`.
    pub(in crate::elab) fn sym_eq_trans(&mut self, s: &mut SymState, e1: Expr, e2: Expr, h1: Expr, e3: Expr, h2: Expr) -> R<Expr> {
        let a = self.sym_infer(s, e1)?;
        let u = self.sym_level(s, a)?;
        let c = self.m.st().cnst(s.ns.eq_trans, &[u]);
        Ok(self.m.st().apps(c, &[a, e1, e2, e3, h1, h2]))
    }

    /// Lean's `mkEqTransResult`: the step `e₁ = e₂` by `h₁` followed by `r₂`.
    pub(in crate::elab) fn sym_eq_trans_result(&mut self, s: &mut SymState, e1: Expr, e2: Expr, h1: Expr, r2: SymRes, cd1: bool) -> R<SymRes> {
        Ok(match r2 {
            SymRes::Rfl { done, cd } => SymRes::Step { e: e2, proof: h1, done, cd: cd1 || cd },
            SymRes::Step { e: e3, proof: h2, done, cd } => {
                let p = self.sym_eq_trans(s, e1, e2, h1, e3, h2)?;
                SymRes::Step { e: e3, proof: p, done, cd: cd1 || cd }
            }
        })
    }

    /// Lean's `Sym.Simp.resultToDischargeResult`.
    pub(in crate::elab) fn sym_result_to_discharge(&mut self, cx: &SimpCx<'_, C>, e: Expr, r: SymRes) -> Result<(Expr, bool), bool> {
        match r {
            SymRes::Rfl { cd, .. } => Err(cd),
            SymRes::Step { e: e2, proof, cd, .. } => {
                if cx.sym.is_true(e2) {
                    let c = self.m.st().cnst(cx.sym.ns.of_eq_true, &[]);
                    let p = self.m.st().apps(c, &[e, proof]);
                    Ok((p, cd))
                } else {
                    Err(cd)
                }
            }
        }
    }

    /// Lean 4.37's `Sym.Simp.simpArrowTelescope`: simplify a non-dependent arrow telescope `p₁ → ... → pₙ → q`
    /// through `Arrow` to avoid quadratic de Bruijn binder shifting.
    pub(in crate::elab) fn sym_simp_arrow_telescope(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        if !matches!(self.m.st_ref().get(e), E::Pi(_, _, _, b) if !self.m.st_ref().has_loose_bvars(b)) {
            return Ok(SymRes::RFL);
        }
        #[derive(Clone)]
        struct ArrowInfo {
            name: crate::name::Name,
            bi: BI,
            u: crate::level::Level,
            v: crate::level::Level,
        }
        fn to_arrow<C: Core>(el: &mut Elab<C>, s: &mut SymState, e: Expr) -> R<(Expr, Vec<ArrowInfo>, crate::level::Level)> {
            if let E::Pi(name, bi, alpha, beta) = el.m.st_ref().get(e)
                && !el.m.st_ref().has_loose_bvars(beta)
            {
                let (arrow, mut infos, v) = to_arrow(el, s, beta)?;
                let u = el.sym_level(s, alpha)?;
                let c = el.m.st().cnst(s.ns.arrow, &[u, v]);
                let c = el.sym_share_inc(s, c)?;
                let arrow = el.sym_apps(s, c, &[alpha, arrow])?;
                let imax = el.m.st().lv.imax_core(u, v);
                infos.push(ArrowInfo { name, bi, u, v });
                return Ok((arrow, infos, imax));
            }
            let v = el.sym_level(s, e)?;
            Ok((e, Vec::new(), v))
        }
        fn to_forall<C: Core>(el: &mut Elab<C>, s: &mut SymState, e: Expr, infos: &[ArrowInfo]) -> R<Expr> {
            let Some((info, rest)) = infos.split_last() else { return Ok(e) };
            let Some(args) = el.match_app(e, s.ns.arrow, 2) else { return Ok(e) };
            let beta = to_forall(el, s, args[1], rest)?;
            let f = el.m.st().pi(info.name, info.bi, args[0], beta);
            el.sym_share_inc(s, f)
        }
        fn simp_arrows<C: Core>(el: &mut Elab<C>, cx: &mut SimpCx<'_, C>, e: Expr, infos: &[ArrowInfo]) -> R<(SymRes, Vec<ArrowInfo>)> {
            let Some((info, rest)) = infos.split_last() else {
                return Ok((el.sym_simp(cx, e)?, Vec::new()));
            };
            let Some(args) = el.match_app(e, cx.sym.ns.arrow, 2) else {
                return Ok((el.sym_simp(cx, e)?, infos.to_vec()));
            };
            let f = el.m.st_ref().app_fn(e);
            let (p, q) = (args[0], args[1]);
            let p_r = el.sym_simp(cx, p)?;
            let p_res = match p_r {
                SymRes::Rfl { .. } => p,
                SymRes::Step { e: p2, .. } => p2,
            };
            let v_is_zero = el.m.st_ref().lv.is_zero(info.v);
            if cx.sym.is_false(p_res) && v_is_zero {
                let true_e = cx.sym.shared.true_;
                return Ok((
                    match p_r {
                        SymRes::Rfl { cd, .. } => {
                            let prf = el.mk_const_lv(cx.sym.ns.false_arrow, &[], &[q]);
                            SymRes::step_cd(true_e, prf, cd)
                        }
                        SymRes::Step { proof: h, cd, .. } => {
                            let prf = el.mk_const_lv(cx.sym.ns.false_arrow_congr, &[], &[p, q, h]);
                            SymRes::step_cd(true_e, prf, cd)
                        }
                    },
                    Vec::new(),
                ));
            }
            let (q_r, mut kept) = simp_arrows(el, cx, q, rest)?;
            let q_res = match q_r {
                SymRes::Rfl { .. } => q,
                SymRes::Step { e: q2, .. } => q2,
            };
            if cx.sym.is_true(q_res) {
                let true_e = cx.sym.shared.true_;
                let cd = p_r.cd() || q_r.cd();
                return Ok((
                    match q_r {
                        SymRes::Rfl { .. } => {
                            let prf = el.mk_const_lv(cx.sym.ns.arrow_true, &[info.u], &[p]);
                            SymRes::step_cd(true_e, prf, cd)
                        }
                        SymRes::Step { proof: h, .. } => {
                            let prf = el.mk_const_lv(cx.sym.ns.arrow_true_congr, &[info.u], &[p, q, h]);
                            SymRes::step_cd(true_e, prf, cd)
                        }
                    },
                    Vec::new(),
                ));
            }
            let f_ls = match el.m.st_ref().get(f) {
                E::Const(_, ls) => el.m.st_ref().lv.list_get(ls).to_vec(),
                _ => vec![info.u, info.v],
            };
            match (p_r, q_r) {
                (SymRes::Rfl { cd: cd1, .. }, SymRes::Rfl { cd: cd2, .. }) => {
                    let cd = cd1 || cd2;
                    if cx.sym.is_true(p) && v_is_zero {
                        let prf = el.mk_const_lv(cx.sym.ns.true_arrow, &[], &[q]);
                        Ok((SymRes::step_cd(q, prf, cd), kept))
                    } else {
                        Ok((SymRes::rfl_cd(cd), infos.to_vec()))
                    }
                }
                (SymRes::Step { e: p2, proof: h, cd: cd1, .. }, SymRes::Rfl { cd: cd2, .. }) => {
                    let cd = cd1 || cd2;
                    if cx.sym.is_true(p2) && v_is_zero {
                        let prf = el.mk_const_lv(cx.sym.ns.true_arrow_congr_left, &[], &[p, q, h]);
                        Ok((SymRes::step_cd(q, prf, cd), kept))
                    } else {
                        let e2 = el.sym_apps(cx.sym, f, &[p2, q])?;
                        let prf = el.mk_const_lv(cx.sym.ns.arrow_congr_left, &f_ls, &[p, p2, q, h]);
                        kept.push(info.clone());
                        Ok((SymRes::step_cd(e2, prf, cd), kept))
                    }
                }
                (SymRes::Rfl { cd: cd1, .. }, SymRes::Step { e: q2, proof: h, cd: cd2, .. }) => {
                    let cd = cd1 || cd2;
                    if cx.sym.is_true(p) && v_is_zero {
                        let prf = el.mk_const_lv(cx.sym.ns.true_arrow_congr_right, &[], &[q, q2, h]);
                        Ok((SymRes::step_cd(q2, prf, cd), kept))
                    } else {
                        let e2 = el.sym_apps(cx.sym, f, &[p, q2])?;
                        let prf = el.mk_const_lv(cx.sym.ns.arrow_congr_right, &f_ls, &[p, q, q2, h]);
                        kept.push(info.clone());
                        Ok((SymRes::step_cd(e2, prf, cd), kept))
                    }
                }
                (SymRes::Step { e: p2, proof: h1, cd: cd1, .. }, SymRes::Step { e: q2, proof: h2, cd: cd2, .. }) => {
                    let cd = cd1 || cd2;
                    if cx.sym.is_true(p2) && v_is_zero {
                        let prf = el.mk_const_lv(cx.sym.ns.true_arrow_congr, &[], &[p, q, q2, h1, h2]);
                        Ok((SymRes::step_cd(q2, prf, cd), kept))
                    } else {
                        let e2 = el.sym_apps(cx.sym, f, &[p2, q2])?;
                        let prf = el.mk_const_lv(cx.sym.ns.arrow_congr, &f_ls, &[p, p2, q, q2, h1, h2]);
                        kept.push(info.clone());
                        Ok((SymRes::step_cd(e2, prf, cd), kept))
                    }
                }
            }
        }
        let (arrow, infos, v) = to_arrow(self, cx.sym, e)?;
        let (res, kept) = simp_arrows(self, cx, arrow, &infos)?;
        match res {
            SymRes::Rfl { cd, .. } => Ok(SymRes::rfl(true, cd)),
            SymRes::Step { e: arrow2, proof: h, cd, .. } => {
                let e2 = to_forall(self, cx.sym, arrow2, &kept)?;
                let alpha = self.m.st().sort(v);
                let v1 = self.m.st().lv.succ(v);
                let r1 = self.mk_const_lv(cx.sym.ns.eq_refl, &[v1], &[alpha, arrow]);
                let h = self.mk_const_lv(cx.sym.ns.eq_trans, &[v1], &[alpha, e, arrow, arrow2, r1, h]);
                let r2 = self.mk_const_lv(cx.sym.ns.eq_refl, &[v1], &[alpha, e2]);
                let h = self.mk_const_lv(cx.sym.ns.eq_trans, &[v1], &[alpha, e, arrow2, e2, h, r2]);
                Ok(SymRes::Step { e: e2, proof: h, done: true, cd })
            }
        }
    }

    /// Lean's `Simproc.andThen` (`f >> g`) on `e`, `f`'s result `r1` given.
    pub(in crate::elab) fn sym_and_then(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, r1: SymRes, g: impl FnOnce(&mut Self, &mut SimpCx<'_, C>, Expr) -> R<SymRes>) -> R<SymRes> {
        match r1 {
            SymRes::Step { done: true, .. } | SymRes::Rfl { done: true, .. } => Ok(r1),
            SymRes::Rfl { done: false, cd } => Ok(g(self, cx, e)?.or_cd(cd)),
            SymRes::Step { e: e2, proof: h1, done: false, cd } => {
                let r2 = g(self, cx, e2)?;
                self.sym_eq_trans_result(cx.sym, e, e2, h1, r2, cd)
            }
        }
    }

    /// Lean's `Simproc.orElse` (`f <|> g`) on `e`, `f`'s result `r1` given.
    pub(in crate::elab) fn sym_or_else(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, r1: SymRes, g: impl FnOnce(&mut Self, &mut SimpCx<'_, C>, Expr) -> R<SymRes>) -> R<SymRes> {
        match r1 {
            SymRes::Step { .. } | SymRes::Rfl { done: true, .. } => Ok(r1),
            SymRes::Rfl { done: false, cd } => Ok(g(self, cx, e)?.or_cd(cd)),
        }
    }

    /// Lean's `Simproc.tryCatch`: an error other than a runtime one is no change.
    pub(in crate::elab) fn sym_try_catch(&mut self, r: R<SymRes>) -> R<SymRes> {
        match r {
            Err(e) if e.is_error() => Ok(SymRes::RFL),
            r => r,
        }
    }

    // Congruence (`Sym/Simp/App`).

    /// `f a` shared (Lean's `mkAppS`).
    pub(in crate::elab) fn sym_app(&mut self, s: &mut SymState, f: Expr, a: Expr) -> R<Expr> {
        let e = self.m.st().app(f, a);
        self.sym_share_inc(s, e)
    }

    /// `f args` shared (Lean's `mkAppNS`).
    pub(in crate::elab) fn sym_apps(&mut self, s: &mut SymState, f: Expr, args: &[Expr]) -> R<Expr> {
        let e = self.m.st().apps(f, args);
        self.sym_share_inc(s, e)
    }

    fn mk_const_lv(&mut self, c: crate::name::Name, us: &[crate::level::Level], args: &[Expr]) -> Expr {
        let f = self.m.st().cnst(c, us);
        self.m.st().apps(f, args)
    }

    /// Lean's `mkCongr`: the congruence of `e = f a` from the results of `f` and `a` (non-dependent).
    pub(in crate::elab) fn sym_mk_congr(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, f: Expr, a: Expr, fr: SymRes, ar: SymRes) -> R<SymRes> {
        let s = &mut *cx.sym;
        let prefix = |me: &mut Self, s: &mut SymState| -> R<(crate::level::Level, crate::level::Level, Expr, Expr)> {
            let alpha = me.sym_infer(s, a)?;
            let u = me.sym_level(s, alpha)?;
            let beta = me.sym_infer(s, e)?;
            let v = me.sym_level(s, beta)?;
            Ok((u, v, alpha, beta))
        };
        Ok(match (fr, ar) {
            (SymRes::Rfl { cd: c1, .. }, SymRes::Rfl { cd: c2, .. }) => SymRes::rfl_cd(c1 || c2),
            (SymRes::Step { e: f2, proof: hf, cd: c1, .. }, SymRes::Rfl { cd: c2, .. }) => {
                let e2 = self.sym_app(s, f2, a)?;
                let (u, v, al, be) = prefix(self, s)?;
                let h = self.mk_const_lv(s.ns.congr_fun_p, &[u, v], &[al, be, f, f2, hf, a]);
                SymRes::step_cd(e2, h, c1 || c2)
            }
            (SymRes::Rfl { cd: c1, .. }, SymRes::Step { e: a2, proof: ha, cd: c2, .. }) => {
                let e2 = self.sym_app(s, f, a2)?;
                let (u, v, al, be) = prefix(self, s)?;
                let h = self.mk_const_lv(s.ns.congr_arg, &[u, v], &[al, be, a, a2, f, ha]);
                SymRes::step_cd(e2, h, c1 || c2)
            }
            (SymRes::Step { e: f2, proof: hf, cd: c1, .. }, SymRes::Step { e: a2, proof: ha, cd: c2, .. }) => {
                let e2 = self.sym_app(s, f2, a2)?;
                let (u, v, al, be) = prefix(self, s)?;
                let h = self.mk_const_lv(s.ns.congr, &[u, v], &[al, be, f, f2, a, a2, hf, ha]);
                SymRes::step_cd(e2, h, c1 || c2)
            }
        })
    }

    /// Lean's `mkCongrFun`: `f a = f' a` by `congrFun` from `hf : f = f'` (dependent).
    pub(in crate::elab) fn sym_mk_congr_fun(&mut self, s: &mut SymState, e: Expr, f: Expr, a: Expr, f2: Expr, hf: Expr, done: bool, cd: bool) -> R<SymRes> {
        let ft = self.sym_infer(s, f)?;
        let ft = self.whnf_d(ft)?;
        let E::Pi(x, _, _, bx) = self.m.st_ref().get(ft) else {
            return self.throw_msg(crate::md!["failed to build congruence proof, function expected", crate::meta::msg_data::MsgData::Indent(f)]);
        };
        let alpha = self.sym_infer(s, a)?;
        let u = self.sym_level(s, alpha)?;
        let et = self.sym_infer(s, e)?;
        let v = self.sym_level(s, et)?;
        let beta = self.m.st().lam(x, BI::Default, alpha, bx);
        let e2 = self.sym_app(s, f2, a)?;
        let h = self.mk_const_lv(s.ns.congr_fun, &[u, v], &[alpha, beta, f, f2, hf, a]);
        Ok(SymRes::Step { e: e2, proof: h, done, cd })
    }

    /// Lean's `simpOverApplied`: the last `n` arguments of `e` peeled off (through metadata), the function simplified
    /// by `simp_fn`, the arguments simplified when non-dependent and not proofs.
    pub(in crate::elab) fn sym_simp_over_applied(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, n: usize, simp_fn: &mut dyn FnMut(&mut Self, &mut SimpCx<'_, C>, Expr) -> R<SymRes>) -> R<SymRes> {
        if n == 0 {
            return simp_fn(self, cx, e);
        }
        match self.m.st_ref().get(e) {
            E::MData(_, b) => self.sym_simp_over_applied(cx, b, n, simp_fn),
            E::App(f, a) => {
                let fr = self.sym_simp_over_applied(cx, f, n - 1, simp_fn)?;
                let ft = self.sym_infer(cx.sym, f)?;
                let ft = self.whnf_d(ft)?;
                let E::Pi(_, _, alpha, beta) = self.m.st_ref().get(ft) else { return err("simpOverApplied: function expected") };
                if !self.m.st_ref().has_loose_bvar(beta, 0) {
                    let ar = if self.m.is_prop(alpha)? { SymRes::RFL } else { self.sym_simp(cx, a)? };
                    self.sym_mk_congr(cx, e, f, a, fr, ar)
                } else {
                    match fr {
                        SymRes::Rfl { cd, .. } => Ok(SymRes::rfl_cd(cd)),
                        SymRes::Step { e: f2, proof: hf, cd, .. } => self.sym_mk_congr_fun(cx.sym, e, f, a, f2, hf, false, cd),
                    }
                }
            }
            _ => err("simpOverApplied: application expected"),
        }
    }

    /// Lean's `propagateOverApplied`: the function simplified by `simp_fn` after peeling `n` arguments, the change
    /// carried through the arguments by `congrFun`.
    pub(in crate::elab) fn sym_propagate_over_applied(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, n: usize, simp_fn: &mut dyn FnMut(&mut Self, &mut SimpCx<'_, C>, Expr) -> R<SymRes>) -> R<SymRes> {
        if n == 0 {
            return simp_fn(self, cx, e);
        }
        let E::App(f, a) = self.m.st_ref().get(e) else { return err("propagateOverApplied: application expected") };
        let r = self.sym_propagate_over_applied(cx, f, n - 1, simp_fn)?;
        match r {
            SymRes::Rfl { .. } => Ok(r),
            SymRes::Step { e: f2, proof: hf, done, cd } => self.sym_mk_congr_fun(cx.sym, e, f, a, f2, hf, done, cd),
        }
    }

    /// Lean's `whnfToForall`.
    fn sym_whnf_to_forall(&mut self, s: &mut SymState, t: Expr) -> R<Expr> {
        if matches!(self.m.st_ref().get(t), E::Pi(..)) {
            return Ok(t);
        }
        let t = self.whnf_d(t)?;
        if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
            return err("function type expected");
        }
        self.sym_share_inc(s, t)
    }

    /// Lean's `getFnType e n`: the type of `e` through the types of its function after `n` arguments.
    fn sym_get_fn_type(&mut self, s: &mut SymState, e: Expr, n: usize) -> R<Expr> {
        if n == 0 {
            return self.sym_infer(s, e);
        }
        let E::App(f, _) = self.m.st_ref().get(e) else { return err("getFnType: application expected") };
        let t = self.sym_get_fn_type(s, f, n - 1)?;
        let t = self.sym_whnf_to_forall(s, t)?;
        let E::Pi(_, _, _, b) = self.m.st_ref().get(t) else { unreachable!() };
        Ok(b)
    }

    /// Lean's `simpFixedPrefix`.
    fn sym_simp_fixed_prefix(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, prefix: usize, suffix: usize) -> R<SymRes> {
        let n = self.m.st_ref().app_nargs(e);
        if n <= prefix {
            return Ok(SymRes::RFL);
        }
        if n > prefix + suffix {
            return self.sym_simp_over_applied(cx, e, n - prefix - suffix, &mut |me, cx, e| Ok(me.fixed_prefix_go(cx, suffix, e)?.0));
        }
        Ok(self.fixed_prefix_go(cx, n - prefix, e)?.0)
    }

    fn fixed_prefix_go(&mut self, cx: &mut SimpCx<'_, C>, i: usize, e: Expr) -> R<(SymRes, Expr)> {
        if i == 0 {
            return Ok((SymRes::RFL, e));
        }
        let E::App(f, a) = self.m.st_ref().get(e) else { return err("simpFixedPrefix: application expected") };
        let (hf, ftype) = self.fixed_prefix_go(cx, i - 1, f)?;
        let ar = self.sym_simp(cx, a)?;
        let s = &mut *cx.sym;
        Ok(match (hf, ar) {
            (SymRes::Rfl { cd: c1, .. }, SymRes::Rfl { cd: c2, .. }) => (SymRes::rfl_cd(c1 || c2), e),
            (SymRes::Step { e: f2, proof: hf, cd: c1, .. }, SymRes::Rfl { cd: c2, .. }) => {
                let t = self.sym_whnf_to_forall(s, ftype)?;
                let E::Pi(_, _, alpha, beta) = self.m.st_ref().get(t) else { unreachable!() };
                let e2 = self.sym_app(s, f2, a)?;
                let u = self.sym_level(s, alpha)?;
                let v = self.sym_level(s, beta)?;
                let h = self.mk_const_lv(s.ns.congr_fun_p, &[u, v], &[alpha, beta, f, f2, hf, a]);
                (SymRes::step_cd(e2, h, c1 || c2), beta)
            }
            (SymRes::Rfl { cd: c1, .. }, SymRes::Step { e: a2, proof: ha, cd: c2, .. }) => {
                let ft = self.sym_get_fn_type(s, f, i - 1)?;
                let t = self.sym_whnf_to_forall(s, ft)?;
                let E::Pi(_, _, alpha, beta) = self.m.st_ref().get(t) else { unreachable!() };
                let e2 = self.sym_app(s, f, a2)?;
                let u = self.sym_level(s, alpha)?;
                let v = self.sym_level(s, beta)?;
                let h = self.mk_const_lv(s.ns.congr_arg, &[u, v], &[alpha, beta, a, a2, f, ha]);
                (SymRes::step_cd(e2, h, c1 || c2), beta)
            }
            (SymRes::Step { e: f2, proof: hf, cd: c1, .. }, SymRes::Step { e: a2, proof: ha, cd: c2, .. }) => {
                let t = self.sym_whnf_to_forall(s, ftype)?;
                let E::Pi(_, _, alpha, beta) = self.m.st_ref().get(t) else { unreachable!() };
                let e2 = self.sym_app(s, f2, a2)?;
                let u = self.sym_level(s, alpha)?;
                let v = self.sym_level(s, beta)?;
                let h = self.mk_const_lv(s.ns.congr, &[u, v], &[alpha, beta, f, f2, a, a2, hf, ha]);
                (SymRes::step_cd(e2, h, c1 || c2), beta)
            }
        })
    }

    /// Lean's `simpInterlaced`: argument `i` simplified when `rewritable[i]`, changes carried through the fixed ones
    /// by `congrFun`.
    pub(in crate::elab) fn sym_simp_interlaced(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, rewritable: &[bool]) -> R<SymRes> {
        let n = self.m.st_ref().app_nargs(e);
        if n == 0 {
            return Ok(SymRes::RFL);
        }
        if n > rewritable.len() {
            let k = rewritable.len();
            return self.sym_simp_over_applied(cx, e, n - k, &mut |me, cx, e| me.interlaced_go(cx, k, e, rewritable));
        }
        self.interlaced_go(cx, n, e, rewritable)
    }

    fn interlaced_go(&mut self, cx: &mut SimpCx<'_, C>, i: usize, e: Expr, rewritable: &[bool]) -> R<SymRes> {
        if i == 0 {
            return Ok(SymRes::RFL);
        }
        let E::App(f, a) = self.m.st_ref().get(e) else { return err("simpInterlaced: application expected") };
        let fr = self.interlaced_go(cx, i - 1, f, rewritable)?;
        if rewritable[i - 1] {
            let ar = self.sym_simp(cx, a)?;
            self.sym_mk_congr(cx, e, f, a, fr, ar)
        } else {
            match fr {
                SymRes::Rfl { cd, .. } => Ok(SymRes::rfl_cd(cd)),
                SymRes::Step { e: f2, proof: hf, cd, .. } => self.sym_mk_congr_fun(cx.sym, e, f, a, f2, hf, false, cd),
            }
        }
    }

    /// Lean's `simpUsingCongrThm`: the arguments of kind `.eq` simplified, the theorem instantiated with the
    /// originals and the results, subsingleton instances resynthesized where their types changed.
    fn sym_simp_using_congr_thm(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, proof: Expr, ty: Expr, kinds: &[Kind]) -> R<SymRes> {
        let n = self.m.st_ref().app_nargs(e);
        if n > kinds.len() {
            let k = kinds.len();
            return self.sym_simp_over_applied(cx, e, n - k, &mut |me, cx, e| me.congr_thm_eq_args(cx, e, proof, ty, kinds));
        }
        if n < kinds.len() {
            return self.sym_simp_over_applied(cx, e, n, &mut |_, _, _| Ok(SymRes::RFL));
        }
        self.congr_thm_eq_args(cx, e, proof, ty, kinds)
    }

    fn congr_thm_eq_args(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, proof: Expr, ty: Expr, kinds: &[Kind]) -> R<SymRes> {
        // `simpEqArgs`: from the last argument to the first, each `.eq` one simplified.
        let (_, args) = self.m.st_ref().app_args(e);
        let mut results: Vec<Option<SymRes>> = vec![None; args.len()];
        let mut any_step = false;
        let mut any_cd = false;
        for i in (0..args.len()).rev() {
            if kinds[i] == Kind::Eq {
                let r = self.sym_simp(cx, args[i])?;
                any_cd |= r.cd();
                any_step |= !r.is_rfl();
                results[i] = Some(r);
            }
        }
        if !any_step {
            return Ok(SymRes::rfl_cd(any_cd));
        }
        let s = &mut *cx.sym;
        let mut proof = proof;
        let mut t = ty;
        let mut subst: Vec<Expr> = Vec::new();
        for (i, &arg) in args.iter().enumerate() {
            proof = self.m.st().app(proof, arg);
            t = self.binding_body(t)?;
            match kinds[i] {
                Kind::Fixed | Kind::Cast => subst.push(arg),
                Kind::Subsingleton => {
                    subst.push(arg);
                    let dom = self.binding_domain(t)?;
                    let cls_new = self.m.st().instantiate_rev(dom, &subst);
                    let at = self.sym_infer(s, arg)?;
                    let inst = if self.sym_is_def_eq_i(s, at, cls_new)? {
                        arg
                    } else {
                        // `trySynthInstance`: a stuck search is no instance.
                        match self.m.synth_instance(cls_new) {
                            Ok(Some(v)) => v,
                            Ok(None) => return Ok(SymRes::RFL),
                            Err(ex) if ex.is_stuck() => return Ok(SymRes::RFL),
                            Err(x) => return Err(x),
                        }
                    };
                    proof = self.m.st().app(proof, inst);
                    subst.push(inst);
                    t = self.binding_body(t)?;
                }
                Kind::Eq => {
                    subst.push(arg);
                    match results[i].expect("an `.eq` argument's result") {
                        SymRes::Rfl { .. } => {
                            let h = self.sym_eq_refl(s, arg)?;
                            proof = self.m.st().apps(proof, &[arg, h]);
                            subst.push(arg);
                            subst.push(h);
                        }
                        SymRes::Step { e: a2, proof: h, .. } => {
                            proof = self.m.st().apps(proof, &[a2, h]);
                            subst.push(a2);
                            subst.push(h);
                        }
                    }
                    t = self.binding_body(t)?;
                    t = self.binding_body(t)?;
                }
            }
        }
        let (f, eargs) = self.m.st_ref().app_args(t);
        if !self.m.st_ref().is_const_of(f, s.ns.eq) || eargs.len() != 3 {
            return err("simpUsingCongrThm: equality expected");
        }
        let rhs = self.m.st().instantiate_rev(eargs[2], &subst);
        let rhs = if kinds.contains(&Kind::Cast) { self.remove_unnecessary_casts(rhs) } else { rhs };
        let rhs = self.sym_share_inc(s, rhs)?;
        let cd = results.iter().flatten().any(|r| r.cd());
        Ok(SymRes::step_cd(rhs, proof, cd).or_cd(any_cd))
    }

    pub(in crate::elab) fn binding_body(&mut self, t: Expr) -> R<Expr> {
        match self.m.st_ref().get(t) {
            E::Pi(_, _, _, b) => Ok(b),
            _ => err("congruence theorem: binder expected"),
        }
    }

    pub(in crate::elab) fn binding_domain(&mut self, t: Expr) -> R<Expr> {
        match self.m.st_ref().get(t) {
            E::Pi(_, _, d, _) => Ok(d),
            _ => err("congruence theorem: binder expected"),
        }
    }

    /// Lean's `Simp.removeUnnecessaryCasts`: arguments `Eq.rec a rfl` and `Eq.ndrec a rfl` replaced by `a`.
    pub(in crate::elab) fn remove_unnecessary_casts(&mut self, e: Expr) -> Expr {
        let (f, args) = self.m.st_ref().app_args(e);
        let mut args = args.to_vec();
        let mut modified = false;
        for a in args.iter_mut() {
            let mut x = *a;
            while self.is_dummy_eq_rec(x) {
                let (_, xs) = self.m.st_ref().app_args(x);
                x = xs[3];
                modified = true;
            }
            *a = x;
        }
        if modified { self.m.st().apps(f, &args) } else { e }
    }

    fn is_dummy_eq_rec(&mut self, e: Expr) -> bool {
        let (f, args) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return false };
        let n = self.m.st_ref().names.display(c);
        (n == "Eq.rec" || n == "Eq.ndrec") && args.len() == 6 && {
            let h = self.m.st_ref().app_fn(args[5]);
            self.m.st_ref().const_name(h).is_some_and(|c| self.m.st_ref().names.display(c) == "Eq.refl")
        }
    }

    /// Lean's `simpAppArgs`: the arguments of an application simplified as its head's `CongrInfo` says.
    pub(in crate::elab) fn sym_simp_app_args(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let f = self.m.st_ref().app_fn(e);
        match self.sym_congr_info(cx.sym, f)? {
            CongrInfo::None => Ok(SymRes::RFL),
            CongrInfo::FixedPrefix(p, q) => self.sym_simp_fixed_prefix(cx, e, p, q),
            CongrInfo::Interlaced(mask) => self.sym_simp_interlaced(cx, e, &mask),
            CongrInfo::Theorem(proof, ty, kinds) => self.sym_simp_using_congr_thm(cx, e, proof, ty, &kinds),
        }
    }

    /// Lean's `simpAppArgRange`: only the arguments at positions `start ≤ i < stop` simplified (when non-dependent and
    /// not proofs).
    pub(in crate::elab) fn sym_simp_app_arg_range(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, start: usize, stop: usize) -> R<SymRes> {
        let n = self.m.st_ref().app_nargs(e);
        if n < start {
            return Ok(SymRes::RFL);
        }
        self.arg_range_go(cx, e, n - start, stop - start)
    }

    fn arg_range_go(&mut self, cx: &mut SimpCx<'_, C>, e: Expr, i: usize, stop: usize) -> R<SymRes> {
        if i == 0 {
            return Ok(SymRes::RFL);
        }
        let i = i - 1;
        let E::App(f, a) = self.m.st_ref().get(e) else { return err("simpAppArgRange: application expected") };
        let fr = self.arg_range_go(cx, f, i, stop)?;
        if i < stop {
            let ft = self.sym_infer(cx.sym, f)?;
            let ft = self.whnf_d(ft)?;
            let E::Pi(_, _, alpha, beta) = self.m.st_ref().get(ft) else { return err("simpAppArgRange: function expected") };
            if !self.m.st_ref().has_loose_bvar(beta, 0) {
                let ar = if self.m.is_prop(alpha)? { SymRes::RFL } else { self.sym_simp(cx, a)? };
                return self.sym_mk_congr(cx, e, f, a, fr, ar);
            }
        }
        match fr {
            SymRes::Rfl { cd, .. } => Ok(SymRes::rfl_cd(cd)),
            SymRes::Step { e: f2, proof: hf, cd, .. } => self.sym_mk_congr_fun(cx.sym, e, f, a, f2, hf, false, cd),
        }
    }

    /// Lean's `getCongrInfo`, cached by the function.
    pub(in crate::elab) fn sym_congr_info(&mut self, s: &mut SymState, f: Expr) -> R<CongrInfo> {
        if let Some(c) = s.congr.get(&f) {
            return Ok(c.clone());
        }
        let c = self.mk_congr_info(f)?;
        s.congr.insert(f, c.clone());
        Ok(c)
    }

    /// Lean's `mkCongrInfo`.
    fn mk_congr_info(&mut self, f: Expr) -> R<CongrInfo> {
        if self.m.is_proof(f)? {
            return Ok(CongrInfo::None);
        }
        let infos = self.param_deps(f, usize::MAX)?;
        let kinds = Self::congr_kinds(&infos);
        if kinds.iter().all(|k| matches!(k, Kind::Fixed | Kind::Eq)) {
            if kinds.iter().all(|&k| k == Kind::Fixed) {
                return Ok(CongrInfo::None);
            }
            if let Some(p) = fixed_prefix(&kinds) {
                return Ok(CongrInfo::FixedPrefix(p, kinds.len() - p));
            }
            return Ok(CongrInfo::Interlaced(Rc::new(kinds.iter().map(|&k| k == Kind::Eq).collect())));
        }
        if let Some((proof, ty)) = self.global_simp_congr(f, &kinds)? {
            return Ok(CongrInfo::Theorem(proof, ty, Rc::new(kinds)));
        }
        let backs: Vec<Vec<usize>> = infos.iter().map(|p| p.back.clone()).collect();
        let saved = self.m.lctx();
        let r = self.mk_congr_simp(f, &backs, &kinds, BI::Inst);
        self.m.set_lctx(saved);
        match r? {
            Some((ty, proof)) => Ok(CongrInfo::Theorem(proof, ty, Rc::new(kinds))),
            None => Ok(CongrInfo::None),
        }
    }
}

/// Lean's `isFixedPrefix?`: `fixed* eq+` gives the number of fixed arguments.
fn fixed_prefix(kinds: &[Kind]) -> Option<usize> {
    let first_eq = kinds.iter().position(|&k| k == Kind::Eq)?;
    if kinds[..first_eq].iter().any(|&k| k != Kind::Fixed) {
        return None;
    }
    kinds[first_eq..].iter().all(|&k| k == Kind::Eq).then_some(first_eq)
}
