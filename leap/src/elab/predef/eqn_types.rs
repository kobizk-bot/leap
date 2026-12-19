//! Equation statements from the definition's unfolding equality (Lean's `mkEqnTypes`).
//! Each alternative has the local context produced by the matcher's splitter.
use super::super::Elab;
use super::super::simp::{SRes, SimpCfg, SimpCtx, Step, UnfoldPre};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{MKind, R, Transparency, err};
use crate::name::Name;

use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone, PartialEq, Eq, Hash)]
struct MatchToSplit {
    decl_name: Name,
    levels: Vec<Level>,
    params: Vec<Expr>,
    discrs: Vec<Expr>,
}

struct EqnTelescopeRes {
    expr: Expr,
    ty: Expr,
    proof: Option<Expr>,
}

impl<C: Core> Elab<C> {
    /// Lean 4.37 `Eqns.mkEqnTypes`: normalizes the initial goal, recursively splits eligible matchers,
    /// and saves terminal goals while preserving RHS `let`/`have` bindings.
    pub(super) fn mk_eqn_types(&mut self, decl_names: &[Name], target: Expr) -> R<Vec<Expr>> {
        let root = self.m.new_mvar(target, MKind::SyntheticOpaque);
        let first = self.normalize_eqn(self.mvar_id(root))?;
        let mut pending = vec![first];
        let mut out = Vec::new();
        while let Some(g) = pending.pop() {
            if !self.m.tick() { return Err(self.m.limit_error("mkEqnTypes")); }
            if let Some(gs) = self.split_equation_match(g, decl_names)? {
                pending.extend(gs.into_iter().rev());
                continue;
            }
            out.push(self.save_eqn(g)?);
        }
        Ok(out)
    }

    /// Lean 4.37 `Eqns.resolveLetVar`: follows a chain of local `let`/`have` aliases until reaching
    /// an ordinary variable or a non-variable value.
    fn resolve_let_var(&mut self, mut e: Expr) -> Expr {
        loop {
            let stripped = self.m.st().strip_mdata(e);
            if let E::FVar(id) = self.m.st_ref().get(stripped)
                && let Some(val) = self.m.fdecl(id).val
            {
                e = val;
                continue;
            }
            return e;
        }
    }

    /// Lean 4.37 `Eqns.zetaUnused`: eliminates unused leading `let`/`have` bindings in `e`.
    fn zeta_unused(&mut self, e: Expr) -> R<Expr> {
        if !matches!(self.m.st_ref().get(e), E::Let(..)) {
            return Ok(e);
        }
        let saved = self.m.lctx();
        let res = (|| {
            let mut xs = Vec::new();
            let mut x_ids = Vec::new();
            let mut cur = e;
            while let E::Let(n, t, v, b, nondep) = self.m.st_ref().get(cur) {
                let t = self.m.st().instantiate_rev(t, &xs);
                let v = self.m.st().instantiate_rev(v, &xs);
                let x = self.m.push_local(n, t, Some(v), BI::Default, nondep);
                x_ids.push(self.m.fvar_id(x));
                xs.push(x);
                cur = b;
            }
            let body = self.m.st().instantiate_rev(cur, &xs);
            let mut used: FxHashSet<u32> = self.fvars_of(body).into_iter().collect();
            let mut kept = Vec::new();
            for &id in x_ids.iter().rev() {
                if used.contains(&id) {
                    let d = self.m.fdecl(id);
                    let (ty, val) = (d.ty, d.val);
                    used.extend(self.fvars_of(ty));
                    if let Some(v) = val {
                        used.extend(self.fvars_of(v));
                    }
                    kept.push(id);
                }
            }
            if kept.len() == x_ids.len() {
                return Ok(e);
            }
            kept.reverse();
            self.m.mk_let_fvars(&kept, body, false)
        })();
        self.m.set_lctx(saved);
        res
    }

    /// Lean 4.37 `Eqns.getEqnTelescopeInfo` + `computeFixedUsed false`: returns
    /// `(fixed, used, levels_per_binding, body_ty_abstracted, body_level)` for a leading `let`/`have` telescope.
    fn eqn_telescope_meta(&mut self, e: Expr) -> R<(Vec<bool>, Vec<bool>, Vec<Level>, Expr, Level)> {
        let saved = self.m.lctx();
        let res = (|| {
            let mut xs = Vec::new();
            let mut x_ids = Vec::new();
            let mut decls = Vec::new();
            let mut levels = Vec::new();
            let mut nondeps = Vec::new();
            let mut cur = e;
            while let E::Let(n, t, v, b, nondep) = self.m.st_ref().get(cur) {
                let t = self.m.st().instantiate_rev(t, &xs);
                let v = self.m.st().instantiate_rev(v, &xs);
                let lvl = self.m.get_level(t)?;
                let x = self.m.push_local(n, t, Some(v), BI::Default, nondep);
                x_ids.push(self.m.fvar_id(x));
                xs.push(x);
                decls.push((t, v));
                levels.push(lvl);
                nondeps.push(nondep);
                cur = b;
            }
            let body = self.m.st().instantiate_rev(cur, &xs);
            let body_ty = self.m.infer(body)?;
            let body_lvl = self.m.get_level(body_ty)?;
            let indices: FxHashMap<u32, usize> = x_ids.iter().enumerate().map(|(i, &id)| (id, i)).collect();
            let mut fixed = vec![false; x_ids.len()];
            for id in self.fvars_of(body_ty) {
                if let Some(&i) = indices.get(&id) {
                    fixed[i] = true;
                }
            }
            for (i, &nd) in nondeps.iter().enumerate() {
                if !nd {
                    fixed[i] = true;
                }
            }
            let mut used = vec![false; x_ids.len()];
            for id in self.fvars_of(body) {
                if let Some(&i) = indices.get(&id) {
                    used[i] = true;
                }
            }
            for i in (0..x_ids.len()).rev() {
                let (is_fixed, is_used) = (fixed[i], used[i]);
                if is_fixed || is_used {
                    let (t, v) = decls[i];
                    for id in self.fvars_of(t).into_iter().chain(self.fvars_of(v)) {
                        if let Some(&j) = indices.get(&id) {
                            fixed[j] |= is_fixed;
                            used[j] |= is_used;
                        }
                    }
                }
            }
            let body_ty_abs = self.m.st().abstract_fvars(body_ty, &x_ids);
            Ok((fixed, used, levels, body_ty_abs, body_lvl))
        })();
        self.m.set_lctx(saved);
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn simp_eqn_telescope_aux(
        &mut self,
        ctx: &mut SimpCtx,
        fixed: &[bool],
        used: &[bool],
        levels: &[Level],
        body_ty_abs: Expr,
        body_lvl: Level,
        e: Expr,
        i: usize,
        xs: &mut Vec<Expr>,
        x_ids: &mut Vec<u32>,
    ) -> R<EqnTelescopeRes> {
        if i < fixed.len() {
            let E::Let(n, t, v, b, nondep) = self.m.st_ref().get(e) else {
                unreachable!("eqn telescope length mismatch");
            };
            let t_inst = self.m.st().instantiate_rev(t, xs);
            let v_inst = self.m.st().instantiate_rev(v, xs);
            let rv = if !used[i] {
                SRes::same(v_inst)
            } else if fixed[i] {
                SRes::same(self.dsimp(ctx, v_inst)?)
            } else {
                self.simp(ctx, v_inst)?
            };
            let v_new = if self.m.st_ref().expr_eqv(rv.expr, v_inst) { v } else { self.m.st().abstract_fvars(rv.expr, x_ids) };
            let hv = rv.proof.map(|h| self.m.st().abstract_fvars(h, x_ids));
            let saved = self.m.lctx();
            let x = self.m.push_local(n, t_inst, Some(rv.expr), BI::Default, false);
            let id = self.m.fvar_id(x);
            xs.push(x);
            x_ids.push(id);
            let rb = self.with_new_lemmas(ctx, &[x], |me, ctx| {
                me.simp_eqn_telescope_aux(ctx, fixed, used, levels, body_ty_abs, body_lvl, b, i + 1, xs, x_ids)
            });
            xs.pop();
            x_ids.pop();
            self.m.set_lctx(saved);
            let rb = rb?;
            let ty = if fixed[i] {
                self.m.st().mk(E::Let(n, t, v_new, rb.ty, false))
            } else {
                self.m.st().lower_loose(rb.ty, 1, 1)
            };
            let nondep_out = nondep && self.m.st_ref().expr_eqv(rb.expr, b);
            let expr = self.m.st().mk(E::Let(n, t, v_new, rb.expr, nondep_out));
            let hb = rb.proof.map(|h| self.m.st().mk(E::Let(n, t, v_new, h, false)));
            let hv = hv.map(|h| {
                let lam = self.m.st().lam(n, BI::Default, t, b);
                self.mk_const_app("congrArg", &[levels[i], body_lvl], &[t, ty, v, v_new, lam, h])
            });
            let proof = match (hv, hb) {
                (None, hb) => hb,
                (hv, None) => hv,
                (Some(hv), Some(hb)) => {
                    let mid = self.m.st().mk(E::Let(n, t, v_new, b, nondep));
                    Some(self.mk_const_app("Eq.trans", &[body_lvl], &[ty, e, mid, expr, hv, hb]))
                }
            };
            Ok(EqnTelescopeRes { expr, ty, proof })
        } else {
            let body_inst = self.m.st().instantiate_rev(e, xs);
            let rb = self.simp(ctx, body_inst)?;
            let expr = if self.m.st_ref().expr_eqv(rb.expr, body_inst) { e } else { self.m.st().abstract_fvars(rb.expr, x_ids) };
            let proof = rb.proof.map(|h| self.m.st().abstract_fvars(h, x_ids));
            Ok(EqnTelescopeRes { expr, ty: body_ty_abs, proof })
        }
    }

    /// Lean 4.37 `Eqns.simpEqn`: pre-simproc for equation RHS normalization.
    pub(in crate::elab) fn simp_eqn_pre(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        if matches!(self.m.st_ref().get(e), E::Let(..)) {
            let (fixed, used, levels, body_ty_abs, body_lvl) = self.eqn_telescope_meta(e)?;
            let mut xs = Vec::with_capacity(fixed.len());
            let mut x_ids = Vec::with_capacity(fixed.len());
            let r = self.simp_eqn_telescope_aux(ctx, &fixed, &used, &levels, body_ty_abs, body_lvl, e, 0, &mut xs, &mut x_ids)?;
            let expr = self.zeta_unused(r.expr)?;
            if self.m.st_ref().expr_eqv(expr, e) {
                return Ok(Step::Done(SRes::new(expr, r.proof)));
            }
            let expr = self.m.let_to_have(expr)?;
            return Ok(Step::Visit(SRes::new(expr, r.proof)));
        }
        if self.match_matcher_app(e, false).is_some() {
            // Lean's `withSimpContext` leaves `Meta.Config.zetaDelta` enabled so `reduceRecMatcher?` and
            // `rwMatcherApp?` unfold local `let` bindings pushed by `simpEqnTelescope` even under `neutralConfig`.
            let zeta = self.m.enter_zeta_delta(true, Default::default());
            let r = (|| -> R<Option<Step>> {
                if let Some(e2) = self.m.reduce_rec_matcher(e)? {
                    return Ok(Some(Step::Visit(SRes::same(e2))));
                }
                if let Some(r) = self.rw_matcher_app(e)? {
                    return Ok(Some(Step::Visit(SRes::new(r.expr, r.proof))));
                }
                Ok(None)
            })();
            self.m.exit_zeta_delta(zeta);
            if let Some(step) = r? {
                return Ok(step);
            }
        }
        Ok(Step::Continue(None))
    }

    fn dsimp_eqn_telescope_aux(
        &mut self,
        ctx: &mut SimpCtx,
        used: &[bool],
        e: Expr,
        i: usize,
        xs: &mut Vec<Expr>,
        x_ids: &mut Vec<u32>,
    ) -> R<Expr> {
        if i < used.len() {
            let E::Let(n, t, v, b, nondep) = self.m.st_ref().get(e) else {
                unreachable!("eqn telescope length mismatch");
            };
            let t_inst = self.m.st().instantiate_rev(t, xs);
            let v_inst = self.m.st().instantiate_rev(v, xs);
            let value_new = if used[i] { self.dsimp(ctx, v_inst)? } else { v_inst };
            let v_new = if self.m.st_ref().expr_eqv(value_new, v_inst) { v } else { self.m.st().abstract_fvars(value_new, x_ids) };
            let saved = self.m.lctx();
            let x = self.m.push_local(n, t_inst, Some(value_new), BI::Default, false);
            let id = self.m.fvar_id(x);
            xs.push(x);
            x_ids.push(id);
            let b_new = self.dsimp_eqn_telescope_aux(ctx, used, b, i + 1, xs, x_ids);
            xs.pop();
            x_ids.pop();
            self.m.set_lctx(saved);
            let b_new = b_new?;
            let nondep_out = nondep && self.m.st_ref().expr_eqv(b_new, b);
            Ok(self.m.st().mk(E::Let(n, t, v_new, b_new, nondep_out)))
        } else {
            let body_inst = self.m.st().instantiate_rev(e, xs);
            let body_new = self.dsimp(ctx, body_inst)?;
            Ok(if body_new == body_inst { e } else { self.m.st().abstract_fvars(body_new, x_ids) })
        }
    }

    /// Lean 4.37 `Eqns.dsimpEqn`: pre-dsimproc for equation RHS normalization.
    pub(in crate::elab) fn dsimp_eqn_pre(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        if matches!(self.m.st_ref().get(e), E::Let(..)) {
            let (_, used, _, _, _) = self.eqn_telescope_meta(e)?;
            let mut xs = Vec::with_capacity(used.len());
            let mut x_ids = Vec::with_capacity(used.len());
            let saved_cache = std::mem::take(&mut ctx.dsimp_cache);
            let r = self.dsimp_eqn_telescope_aux(ctx, &used, e, 0, &mut xs, &mut x_ids);
            ctx.dsimp_cache = saved_cache;
            let r = self.zeta_unused(r?)?;
            if self.m.st_ref().expr_eqv(r, e) {
                return Ok(Step::Done(SRes::same(r)));
            }
            let r = self.m.let_to_have(r)?;
            return Ok(Step::Visit(SRes::same(r)));
        }
        if self.match_matcher_app(e, false).is_some() {
            let zeta = self.m.enter_zeta_delta(true, Default::default());
            let r = self.m.reduce_rec_matcher(e);
            self.m.exit_zeta_delta(zeta);
            if let Some(e2) = r? {
                return Ok(Step::Visit(SRes::same(e2)));
            }
        }
        Ok(Step::Continue(None))
    }

    /// Lean 4.37 `Eqns.normalizeEqn`: normalizes the RHS of an equality goal using `simpEqn`/`dsimpEqn`,
    /// preserving shared bindings. Returns `g` unchanged if the RHS did not change.
    fn normalize_eqn(&mut self, g: u32) -> R<u32> {
        let target = self.goal_type(g);
        let Some((_, lhs, rhs)) = self.match_eq(target)? else { return Ok(g) };
        let lctx = self.m.lctx();
        let cfg = SimpCfg {
            dsimp: true,
            eta_struct: 2,
            congr_consts: false,
            fail_if_unchanged: false,
            ..SimpCfg::neutral()
        };
        let mut ctx = SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        ctx.user_congr = false;
        ctx.unfold_pre = Some(UnfoldPre::Eqn);
        ctx.split_disch = Some((self.m.ctx_fvars(lctx), false));
        ctx.split_disch_discharges = true;
        ctx.lean_well_behaved_discharge = false;
        let eta = self.m.enter_eta_struct(false);
        let r = self.simp_main(&mut ctx, rhs);
        self.m.exit_eta_struct(eta);
        let r = r?;
        if self.m.st_ref().expr_eqv(r.expr, rhs) {
            return Ok(g);
        }
        let target_new = self.mk_eq(lhs, r.expr)?;
        let ng = self.new_goal_of(g, target_new);
        let v = if let Some(proof) = r.proof {
            let E::App(eq_fn, _) = self.m.st_ref().get(target) else {
                return err("normalizeEqn: expected equality application");
            };
            let h = self.mk_congr_arg(eq_fn, proof)?;
            self.eq_mpr_hinted(target, target_new, h, ng)?
        } else {
            let u = self.m.get_level(target)?;
            self.mk_const_app("id", &[u], &[target, ng])
        };
        self.m.assign(g, v);
        Ok(self.mvar_id(ng))
    }

    /// Lean's `reduceMatcher?`: the matcher applied to locals for its alternatives is reduced; when the result
    /// is one of them applied to arguments, the alternative applied to those, beta-reduced.
    pub(super) fn reduce_matcher_app(&mut self, e: Expr) -> R<Option<Expr>> {
        let e = self.m.st().strip_mdata(e);
        let ma = crate::or_none!(self.match_matcher_app(e, false));
        let saved = self.m.lctx();
        let r = (|| -> R<Option<(usize, Vec<Expr>)>> {
            let f = self.m.st_ref().app_fn(e);
            let mut pre = ma.params.to_vec();
            pre.push(ma.motive);
            pre.extend(ma.discrs.iter().copied());
            let aux = self.m.st().apps(f, &pre);
            let ty = self.m.infer(aux)?;
            let (hs, _) = self.forall_bounded(ty, ma.alts.len())?;
            let app = self.m.st().apps(aux, &hs);
            // `simpMatch` and `MatchEqs` run with `etaStruct := .none`.
            let r = self.m.with_eta_struct(false, |me| me.with_transparency(Transparency::Default, |me| me.whnf_core(app)))?;
            let (h, rargs) = self.m.st_ref().app_args(r);
            let j = crate::or_none!(hs.iter().position(|&x| x == h));
            let rargs = rargs.to_vec();
            Ok(Some((j, rargs)))
        })();
        self.m.set_lctx(saved);
        let (j, rargs) = crate::or_none!(r?);
        let res = self.m.st().apps(ma.alts[j], &rargs);
        let res = self.m.st().apps(res, &ma.remaining);
        Ok(Some(self.m.st().head_beta(res)))
    }

    /// Lean 4.37 `Eqns.findMatchToSplit?`: finds the first eligible matcher in `rhs` whose splitter
    /// invocation is not in `exceptions`, enclosing RHS `let`/`have` bindings over splitter arguments.
    fn find_match_to_split(&mut self, rhs: Expr, decl_names: &[Name], exceptions: &FxHashSet<MatchToSplit>) -> R<Option<MatchToSplit>> {
        let outer: FxHashSet<u32> = self.m.ctx_fvars(self.m.lctx()).into_iter().collect();
        let deep = self.m.opts().deep_recursive_split;
        let fix = self.m.n("WellFounded.fix");
        let mut lets = Vec::new();
        self.find_match_to_split_visit(&outer, deep, fix, &mut lets, rhs, decl_names, exceptions)
    }

    #[allow(clippy::too_many_arguments)]
    fn find_match_to_split_visit(
        &mut self,
        outer: &FxHashSet<u32>,
        deep: bool,
        fix: Name,
        lets: &mut Vec<u32>,
        e: Expr,
        decl_names: &[Name],
        exceptions: &FxHashSet<MatchToSplit>,
    ) -> R<Option<MatchToSplit>> {
        if !self.m.tick() {
            return Err(self.m.limit_error("findMatchToSplit"));
        }
        if let Some(ma) = self.match_matcher_app(e, false) {
            let eligible = decl_names.is_empty()
                || deep
                || ma.alts.iter().any(|&alt| self.has_bound_recursive_app(alt, decl_names));
            if eligible {
                let mut has_var = false;
                for &d in &ma.discrs {
                    let resolved = self.resolve_let_var(d);
                    if let E::FVar(id) = self.m.st_ref().get(resolved)
                        && outer.contains(&id)
                    {
                        has_var = true;
                        break;
                    }
                }
                if has_var {
                    let closed = self.m.mk_let_fvars(lets, e, true)?;
                    if !self.fvars_of(closed).into_iter().any(|x| !outer.contains(&x)) {
                        let mut params = Vec::with_capacity(ma.params.len());
                        let mut ok = true;
                        for &p in &ma.params {
                            let cp = self.m.mk_let_fvars(lets, p, true)?;
                            if self.fvars_of(cp).into_iter().any(|x| !outer.contains(&x)) {
                                ok = false;
                                break;
                            }
                            params.push(cp);
                        }
                        if ok {
                            let mut discrs = Vec::with_capacity(ma.discrs.len());
                            for &d in &ma.discrs {
                                let resolved = self.resolve_let_var(d);
                                let cd = self.m.mk_let_fvars(lets, resolved, true)?;
                                if self.fvars_of(cd).into_iter().any(|x| !outer.contains(&x)) {
                                    ok = false;
                                    break;
                                }
                                discrs.push(cd);
                            }
                            if ok {
                                let candidate = MatchToSplit {
                                    decl_name: ma.matcher_name,
                                    levels: ma.matcher_levels,
                                    params,
                                    discrs,
                                };
                                if !exceptions.contains(&candidate) {
                                    return Ok(Some(candidate));
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Some(c) = self.m.st_ref().const_name(self.m.st_ref().app_fn(e))
            && (c == fix || self.is_brec_on_recursor(c))
        {
            return Ok(None);
        }
        match self.m.st_ref().get(e) {
            E::Let(..) => {
                let saved = self.m.lctx();
                let saved_lets = lets.len();
                let r = (|| {
                    let mut xs = Vec::new();
                    let mut x_ids = Vec::new();
                    let mut cur = e;
                    while let E::Let(n, t, v, b, nondep) = self.m.st_ref().get(cur) {
                        let t = self.m.st().instantiate_rev(t, &xs);
                        let v = self.m.st().instantiate_rev(v, &xs);
                        let x = self.m.push_local(n, t, Some(v), BI::Default, nondep);
                        x_ids.push(self.m.fvar_id(x));
                        xs.push(x);
                        cur = b;
                    }
                    let body = self.m.st().instantiate_rev(cur, &xs);
                    for &id in &x_ids {
                        let val = self.m.fdecl(id).val.expect("let binding value");
                        if let Some(cand) = self.find_match_to_split_visit(outer, deep, fix, lets, val, decl_names, exceptions)? {
                            return Ok(Some(cand));
                        }
                        lets.push(id);
                    }
                    self.find_match_to_split_visit(outer, deep, fix, lets, body, decl_names, exceptions)
                })();
                lets.truncate(saved_lets);
                self.m.set_lctx(saved);
                r
            }
            E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                let saved = self.m.lctx();
                let x = self.m.push_local(n, t, None, bi, false);
                let b = self.m.st().instantiate1(b, x);
                let r = self.find_match_to_split_visit(outer, deep, fix, lets, b, decl_names, exceptions);
                self.m.set_lctx(saved);
                r
            }
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                if !matches!(self.m.st_ref().get(f), E::Const(..))
                    && let Some(cand) = self.find_match_to_split_visit(outer, deep, fix, lets, f, decl_names, exceptions)?
                {
                    return Ok(Some(cand));
                }
                for a in args {
                    if let Some(cand) = self.find_match_to_split_visit(outer, deep, fix, lets, a, decl_names, exceptions)? {
                        return Ok(Some(cand));
                    }
                }
                Ok(None)
            }
            E::MData(_, b) | E::Proj(_, _, b) => {
                self.find_match_to_split_visit(outer, deep, fix, lets, b, decl_names, exceptions)
            }
            _ => Ok(None),
        }
    }

    fn has_bound_recursive_app(&self, alt: Expr, names: &[Name]) -> bool {
        let st = self.m.st_ref();
        let mut todo = vec![alt];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = todo.pop() {
            if !seen.insert(e) { continue; }
            if st.ex.lbr(e) != 0 && st.head_const(e).is_some_and(|n| names.contains(&n)) {
                return true;
            }
            match st.get(e) {
                E::App(f, a) => todo.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([b, t]),
                E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
                E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
                _ => {}
            }
        }
        false
    }

    /// Lean 4.37 `Eqns.splitMatch?`: tries eligible RHS matchers until a splitter produces branches
    /// whose RHSs all change under normalization.
    fn split_equation_match(&mut self, g: u32, decl_names: &[Name]) -> R<Option<Vec<u32>>> {
        let target = self.goal_type(g);
        let Some((_, _, rhs)) = self.match_eq(target)? else { return Ok(None) };
        let mut exceptions = FxHashSet::default();
        while let Some(cand) = self.find_match_to_split(rhs, decl_names, &exceptions)? {
            let saved = self.save_elab();
            let attempt = (|| -> R<Vec<u32>> {
                let branches = self.refine_match(g, cand.decl_name, &cand.levels, &cand.params, &cand.discrs)?;
                let mut normalized = Vec::with_capacity(branches.len());
                for branch in branches {
                    let norm = self.normalize_eqn(branch)?;
                    if norm == branch {
                        return err("case split did not reduce the right-hand side");
                    }
                    normalized.push(norm);
                }
                Ok(normalized)
            })();
            match attempt {
                Ok(gs) => return Ok(Some(gs)),
                Err(ex) if ex.is_runtime() => return Err(ex),
                Err(_) => {
                    self.restore_elab(&saved);
                    self.goal_type(g);
                    exceptions.insert(cand);
                }
            }
        }
        Ok(None)
    }

    /// Lean's `saveEqn`: the goal closed over the locals its target mentions, their dependencies, and the
    /// propositions about them that are not just equations eliminating a local, then `simpEqnType`.
    fn save_eqn(&mut self, goal: u32) -> R<Expr> {
        let target = self.goal_type(goal);
        let locals = self.m.ctx_fvars(self.m.lctx());
        let mut used: FxHashSet<u32> = self.fvars_of(target).into_iter().collect();
        for &id in locals.iter().rev() {
            if used.contains(&id) {
                let ty = self.m.instantiate_mvars(self.m.fdecl(id).ty);
                used.extend(self.fvars_of(ty));
            }
        }
        let mut order: Vec<_> = locals.iter().copied().filter(|id| used.contains(id)).collect();
        // The target's dependencies come first. Append each relevant hypothesis with its
        // dependencies in context order, as in `saveEqn.pushDecl`.
        let positions: FxHashMap<_, _> = locals.iter().enumerate().map(|(i, &id)| (id, i)).collect();
        loop {
            let start = order.len();
            for &id in &locals {
                if used.contains(&id) { continue; }
                let ty = self.m.instantiate_mvars(self.m.fdecl(id).ty);
                if !self.m.is_prop(ty)? || !self.fvars_of(ty).iter().any(|x| used.contains(x)) {
                    continue;
                }
                if let Some((_, lhs, rhs)) = self.match_eq(ty)?
                    && [lhs, rhs].iter().any(|&e| matches!(self.m.st_ref().get(e), E::FVar(x) if !used.contains(&x)))
                {
                    continue;
                }
                self.push_eqn_local(id, &positions, &mut used, &mut order);
            }
            if start == order.len() { break; }
        }
        let ctx: Vec<_> = order.into_iter().map(|id| self.m.st().fvar(id)).collect();
        let ty = self.m.mk_forall(&ctx, target)?;
        self.simp_eqn_type(ty)
    }

    fn push_eqn_local(&mut self, id: u32, positions: &FxHashMap<u32, usize>, used: &mut FxHashSet<u32>, order: &mut Vec<u32>) {
        if !used.insert(id) { return; }
        let ty = self.m.instantiate_mvars(self.m.fdecl(id).ty);
        let mut deps = self.fvars_of(ty);
        deps.sort_unstable_by_key(|x| positions[x]);
        for x in deps {
            self.push_eqn_local(x, positions, used, order);
        }
        order.push(id);
    }

    /// Lean's `simpEqnType`: named patterns and trivial hypotheses eliminated.
    fn simp_eqn_type(&mut self, ty: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let ty = self.m.instantiate_mvars(ty);
            let (ys, body) = self.m.forall_telescope_reducing(ty)?;
            let proof_vars = self.named_pattern_proofs(body);
            let mut t = self.unfold_named_pattern(body);
            let mut eliminated: Vec<Expr> = Vec::new();
            let mut pending: Vec<Expr> = Vec::new();
            for &y in ys.iter().rev() {
                let yt = self.m.fdecl(self.m.fvar_id(y)).ty;
                if proof_vars.contains(&y) {
                    if !pending.is_empty() {
                        pending.reverse();
                        t = self.m.mk_forall(&pending, t)?;
                        pending.clear();
                    }
                    let Some((_, x, rhs)) = self.match_eq(yt)? else { return err("unexpected hypothesis in alternative") };
                    if !matches!(self.m.st_ref().get(x), E::FVar(_)) {
                        return err("unexpected hypothesis in alternative");
                    }
                    eliminated.push(x);
                    let xi = self.m.fvar_id(x);
                    t = self.replace_fvar(t, xi, rhs);
                } else if eliminated.contains(&y) {
                    if !pending.is_empty() {
                        pending.reverse();
                        t = self.m.mk_forall(&pending, t)?;
                        pending.clear();
                    }
                    if self.has_local(t, y) {
                        pending.push(y);
                    }
                } else {
                    if let Some((_, l, r)) = self.match_eq(yt)?
                        && self.m.with_transparency(Transparency::Reducible, |m| m.is_def_eq(l, r)).unwrap_or(false)
                    {
                        if !pending.is_empty() {
                            pending.reverse();
                            t = self.m.mk_forall(&pending, t)?;
                            pending.clear();
                        }
                        if !self.has_local(t, y) {
                            continue;
                        }
                        if !self.lhs_depends_on(t, y)? {
                            let refl = self.mk_eq_refl(l)?;
                            let yi = self.m.fvar_id(y);
                            t = self.replace_fvar(t, yi, refl);
                            continue;
                        }
                    }
                    pending.push(y);
                }
            }
            if !pending.is_empty() {
                pending.reverse();
                t = self.m.mk_forall(&pending, t)?;
            }
            Ok(t)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// The locals `h` of the `namedPattern _ _ _ h` in `e`.
    fn named_pattern_proofs(&mut self, e: Expr) -> Vec<Expr> {
        let np = self.m.n("namedPattern");
        let st = self.m.st_ref();
        let mut out = Vec::new();
        let mut stack = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            let (f, args) = st.app_args(x);
            if st.const_name(f) == Some(np) && args.len() == 4 {
                let mut proof = args[3];
                while let E::MData(_, inner) = st.get(proof) { proof = inner; }
                if matches!(st.get(proof), E::FVar(_)) && !out.contains(&proof) { out.push(proof); }
            }
            match st.get(x) {
                E::App(a, b) => stack.extend([a, b]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                _ => {}
            }
        }
        out
    }

    /// `lhsDependsOn`: whether the left side of the equation under `t`'s binders mentions `y`.
    fn lhs_depends_on(&mut self, t: Expr, y: Expr) -> R<bool> {
        let saved = self.m.lctx();
        let (_, body) = self.m.forall_telescope(t);
        let r = match self.match_eq(body)? {
            Some((_, l, _)) => self.has_local(l, y),
            None => self.has_local(body, y),
        };
        self.m.set_lctx(saved);
        Ok(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Kind, Store};
    use crate::meta::Meta;

    #[test]
    fn normalize_eqn_treats_alpha_equivalent_rhs_as_unchanged() {
        let mut e = Elab::new(Meta::new(Store::empty(), Env::new(vec![]), Default::default()));
        let prop = e.m.st.prop();
        let one = e.m.st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = e.m.st.sort(one);
        let u_name = e.m.n("u");
        let u_param = e.m.st.lv.param(u_name);
        let sort_u = e.m.st.sort(u_param);
        let alpha_n = e.m.n("α");
        let a_n = e.m.n("a");
        let b_n = e.m.n("b");
        let b0 = e.m.st.bvar(0);
        let b1 = e.m.st.bvar(1);
        let eq_ty_1 = e.m.st.pi(b_n, BI::Default, b1, prop);
        let eq_ty_2 = e.m.st.pi(a_n, BI::Default, b0, eq_ty_1);
        let eq_ty = e.m.st.pi(alpha_n, BI::Implicit, sort_u, eq_ty_2);
        let eq_name = e.m.n("Eq");
        e.m.env.push(Const { name: eq_name, ty: eq_ty, lparams: vec![u_name], unsafe_: false, kind: Kind::Axiom });

        let ty_a_n = e.m.n("A");
        let ty_r_n = e.m.n("R");
        let pred_n = e.m.n("P");
        let pair_n = e.m.n("pair");
        let lhs_n = e.m.n("lhs");
        let ty_a = e.m.st.cnst(ty_a_n, &[]);
        let ty_r = e.m.st.cnst(ty_r_n, &[]);
        let blank = e.m.n("_");
        let pred_ty = e.m.st.pi(blank, BI::Default, ty_a, prop);
        let pair_ty_1 = e.m.st.pi(blank, BI::Default, pred_ty, ty_r);
        let pair_ty = e.m.st.pi(blank, BI::Default, pred_ty, pair_ty_1);
        for (name, ty) in [(ty_a_n, type0), (ty_r_n, type0), (pred_n, pred_ty), (pair_n, pair_ty), (lhs_n, ty_r)] {
            e.m.env.push(Const { name, ty, lparams: Vec::new(), unsafe_: false, kind: Kind::Axiom });
        }

        let pred = e.m.st.cnst(pred_n, &[]);
        let pair = e.m.st.cnst(pair_n, &[]);
        let lhs = e.m.st.cnst(lhs_n, &[]);
        let app_p0 = e.m.st.app(pred, b0);
        let lam_u_name = e.m.n("U");
        let lam_v_name = e.m.n("V");
        let lam_u = e.m.st.lam(lam_u_name, BI::Default, ty_a, app_p0);
        let lam_v = e.m.st.lam(lam_v_name, BI::Default, ty_a, app_p0);
        let rhs = e.m.st.apps(pair, &[lam_u, lam_v]);

        // Verify simp's alpha-keyed cache actually collapses `lam_v` to `lam_u`,
        // exercising the exact `r.expr != rhs` / `expr_eqv(r.expr, rhs)` case.
        let cfg = SimpCfg {
            dsimp: true,
            eta_struct: 2,
            congr_consts: false,
            fail_if_unchanged: false,
            ..SimpCfg::neutral()
        };
        let mut ctx = SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        ctx.user_congr = false;
        ctx.unfold_pre = Some(UnfoldPre::Eqn);
        let r = e.simp_main(&mut ctx, rhs).unwrap();
        assert_ne!(r.expr, rhs);
        assert!(e.m.st.expr_eqv(r.expr, rhs));

        let eq_c = e.m.st.cnst(eq_name, &[one]);
        let target = e.m.st.apps(eq_c, &[ty_r, lhs, rhs]);
        let mv = e.m.new_mvar(target, MKind::SyntheticOpaque);
        let g = e.mvar_id(mv);

        // Matching Lean's `if r.expr == rhs then return mvarId` (`Expr.eqv`), `normalize_eqn`
        // must leave `g` untouched so the second lambda keeps its binder name `V`.
        let out = e.normalize_eqn(g).unwrap();
        assert_eq!(out, g);
        assert!(!e.m.is_assigned(g));
        let out_ty = e.goal_type(out);
        let (_, _, out_rhs) = e.match_eq(out_ty).unwrap().unwrap();
        let (_, args) = e.m.st.app_args(out_rhs);
        let E::Lam(n1, _, _, _) = e.m.st.get(args[0]) else { panic!("first lambda") };
        let E::Lam(n2, _, _, _) = e.m.st.get(args[1]) else { panic!("second lambda") };
        assert_eq!(n1, lam_u_name);
        assert_eq!(n2, lam_v_name);
    }
}
