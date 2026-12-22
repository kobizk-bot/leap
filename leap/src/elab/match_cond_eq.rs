//! Conditional and generalized equations for a match alternative (Lean's `Match.proveCondEqThm`).
use super::Elab;
use super::tactic::Goals;
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{E, Expr};
use crate::meta::{Ctx, MKind, R, err, msg_data::MsgData};
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// Lean 4.37 `MatchEqs.proveEqThm`: prove a match equation by `rfl`, or by instantiating `m.congr_eq_{alt_idx+1}`.
    pub(super) fn prove_match_eqn(&mut self, matcher: Name, alt_idx: usize, num_discrs: usize, num_overlaps: usize, ty: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        self.m.set_lctx(Ctx::default());
        let result = (|| {
            let ty = self.m.instantiate_mvars(ty);
            let root = self.m.new_mvar(ty, MKind::SyntheticOpaque);
            let (fvars, goal) = self.intros_fvars(self.mvar_id(root))?;
            let overlap_hyps = &fvars[fvars.len().saturating_sub(num_overlaps)..];
            self.refl_or_prove(
                |me| {
                    let mut gs = vec![goal];
                    Ok(me.backtracking(&mut gs, |me, gs| me.tac_eq_refl(gs))?.is_ok())
                },
                |me| {
                    let saved_ctx = me.m.lctx();
                    me.m.set_lctx(me.m.mdecl(goal).lctx);
                    let r = (|| {
                        let target = me.goal_type(goal);
                        let Some((_, lhs, _)) = me.match_eq(target)? else {
                            return err("equality expected");
                        };
                        let congr_eqn = me.match_congr_eqn(matcher, alt_idx)?;
                        let (f, lhs_args) = me.m.st_ref().app_args(lhs);
                        let lhs_args = lhs_args.to_vec();
                        let E::Const(_, ls) = me.m.st_ref().get(f) else {
                            return err("matcher application expected");
                        };
                        let ls = me.m.st_ref().lv.list_get(ls).to_vec();
                        let h = me.m.st().cnst(congr_eqn, &ls);
                        let h = me.m.st().apps(h, &lhs_args);
                        let h_ty = me.m.infer(h)?;
                        let (args, _) = me.forall_meta_telescope(h_ty);
                        if args.len() < num_discrs + num_overlaps {
                            return err("failed to prove match equation using congr_eq, unexpected arity");
                        }
                        let num_alt_vars = args.len() - num_discrs - num_overlaps;
                        let heq = me.m.n("HEq");
                        for &arg in &args[num_alt_vars..num_alt_vars + num_discrs] {
                            let arg_ty = me.m.infer(arg)?;
                            let arg_ty = me.m.instantiate_mvars(arg_ty);
                            if let Some(ha) = me.match_app(arg_ty, heq, 4) {
                                if !me.m.is_def_eq(ha[0], ha[2])? || !me.m.is_def_eq(ha[1], ha[3])? {
                                    return err("failed to prove match equation using congr_eq");
                                }
                                let u = me.m.get_level(ha[0])?;
                                let p = me.mk_const_app("HEq.refl", &[u], &[ha[0], ha[1]]);
                                me.m.assign(me.mvar_id(arg), p);
                            } else if let Some((a_ty, a, b)) = me.match_eq(arg_ty)? {
                                if !me.m.is_def_eq(a, b)? {
                                    return err("failed to prove match equation using congr_eq");
                                }
                                let u = me.m.get_level(a_ty)?;
                                let p = me.mk_const_app("Eq.refl", &[u], &[a_ty, a]);
                                me.m.assign(me.mvar_id(arg), p);
                            } else {
                                return err("failed to prove match equation using congr_eq");
                            }
                        }
                        for (&arg, &ov_id) in args[num_alt_vars + num_discrs..].iter().zip(overlap_hyps) {
                            let ov = me.m.st().fvar(ov_id);
                            if !me.m.is_def_eq(arg, ov)? {
                                return err("failed to prove match equation using congr_eq, overlap hypothesis mismatch");
                            }
                        }
                        let proof = me.m.st().apps(h, &args);
                        let proof = me.m.instantiate_mvars(proof);
                        let proof_ty = me.m.infer(proof)?;
                        let proof_ty = me.m.instantiate_mvars(proof_ty);
                        let proof = if let Some(ha) = me.match_app(proof_ty, heq, 4) {
                            let u = me.m.get_level(ha[0])?;
                            me.mk_const_app("eq_of_heq", &[u], &[ha[0], ha[1], ha[3], proof])
                        } else {
                            proof
                        };
                        let proof_ty = me.m.infer(proof)?;
                        if !me.m.is_def_eq(target, proof_ty)? {
                            return err("failed to prove match equation using congr_eq");
                        }
                        me.m.assign(goal, proof);
                        Ok(())
                    })();
                    me.m.set_lctx(saved_ctx);
                    r
                },
            )?;
            Ok(self.m.instantiate_mvars(root))
        })();
        self.m.set_lctx(saved);
        result
    }

    pub(super) fn prove_cond_eq_thm(&mut self, matcher: Name, ty: Expr, heq_pos: usize, heq_num: usize) -> R<Expr> {
        let saved = self.m.lctx();
        self.m.set_lctx(Ctx::default());
        let result = (|| {
            let ty = self.m.instantiate_mvars(ty);
            let root = self.m.new_mvar(ty, MKind::SyntheticOpaque);
            let mut goal = self.mvar_id(root);
            if heq_num > 0 {
                goal = self.intro_n(goal, heq_pos, &[], false, false)?.1;
                for _ in 0..heq_num {
                    goal = self.intro_subst_eq(goal, false)?.1;
                }
            }
            let goal = self.intros(goal)?;
            // Lean 4.37 `MatchEqs.proveCondEqThm`: congruence equations have a `HEq` target (`mvarId.hrefl`);
            // `reflOrProve` tries `rfl`/`hrefl` without `stringLitToCtor` before unfolding.
            self.refl_or_prove(
                |me| {
                    let t = me.goal_type(goal);
                    let heq = me.m.n("HEq");
                    if let Some(args) = me.match_app(t, heq, 4) {
                        if me.m.is_def_eq(args[0], args[2])? && me.m.is_def_eq(args[1], args[3])? {
                            let u = me.m.get_level(args[0])?;
                            let p = me.mk_const_app("HEq.refl", &[u], &[args[0], args[1]]);
                            me.m.assign(goal, p);
                            Ok(true)
                        } else {
                            Ok(false)
                        }
                    } else {
                        let mut gs = vec![goal];
                        Ok(me.backtracking(&mut gs, |me, gs| me.tac_eq_refl(gs))?.is_ok())
                    }
                },
                |me| {
                    if me.prove_using_str_lit_chain(matcher, goal)? {
                        return Ok(());
                    }
                    let mut gs = vec![goal];
                    let label = me.m.st_ref().names.display(matcher).to_string();
                    me.delta_target(&[matcher], &label, &mut gs)?;
                    let g = me.heq_of_eq(gs[0])?;
                    let codes = me.str_lit_codes(matcher)?;
                    let g = me.strip_discr_eq_proofs(matcher, g)?;
                    // An explicit stack visits subgoals in the same order as subgoals.forM.
                    let mut pending = vec![(g, 0u32)];
                    while let Some((g, depth)) = pending.pop() {
                        let limit = me.m.opts().max_rec_depth;
                        if limit != 0 && depth >= limit { return err("maximum recursion depth has been reached"); }
                        if !me.m.tick() { return Err(me.m.limit_error("proveCondEqThm")); }
                        let next = me.conditional_equation_step(g, matcher, &codes)?;
                        pending.extend(next.into_iter().rev().map(|g| (g, depth + 1)));
                    }
                    Ok(())
                },
            )?;
            Ok(self.m.instantiate_mvars(root))
        })();
        self.m.set_lctx(saved);
        result
    }

    /// Lean 4.37 `MatchEqs.stripDiscrEqProofs`: strip trailing discriminant-equality proof arguments
    /// (`Eq.refl d`) from both sides of the equality goal so `splitDiteTree` recognizes a `dite` head
    /// directly instead of falling through to `simpIfTarget`.
    fn strip_discr_eq_proofs(&mut self, matcher: Name, g: u32) -> R<u32> {
        let Some(n) = self.m.info().matchers.get(&matcher).map(|mi| mi.num_discr_eqs()) else {
            return Ok(g);
        };
        if n == 0 {
            return Ok(g);
        }
        let target = self.goal_type(g);
        let Some((_, original_lhs, rhs)) = self.match_eq(target)? else {
            return Ok(g);
        };
        let lhs = self.m.whnf_core(original_lhs)?;
        let g = self.modify_target_eq_lhs(g, lhs, rhs)?;
        let target = self.goal_type(g);
        let (eq_fn, eq_args) = self.m.st_ref().app_args(target);
        let E::Const(eq_name, eq_us_id) = self.m.st_ref().get(eq_fn) else { return Ok(g) };
        if eq_name != self.m.k().eq || eq_args.len() != 3 {
            return Ok(g);
        }
        let eq_us = self.m.st_ref().lv.list_get(eq_us_id).to_vec();
        let lhs = eq_args[1];
        let rhs = eq_args[2];
        let (lhs_head, lhs_args) = self.m.st_ref().app_args(lhs);
        let (rhs_head, rhs_args) = self.m.st_ref().app_args(rhs);
        if lhs_args.len() < n || rhs_args.len() < n {
            return Ok(g);
        }
        let ps = &lhs_args[lhs_args.len() - n..];
        let qs = &rhs_args[rhs_args.len() - n..];
        for &p in ps {
            if !self.m.is_proof(p)? { return Ok(g); }
        }
        for &q in qs {
            if !self.m.is_proof(q)? { return Ok(g); }
        }
        let f = self.m.st().apps(lhs_head, &lhs_args[..lhs_args.len() - n]);
        let g_rhs = self.m.st().apps(rhs_head, &rhs_args[..rhs_args.len() - n]);
        let f_type = self.m.infer(f)?;
        let g_type = self.m.infer(g_rhs)?;
        let saved = self.m.save();
        if !self.m.is_def_eq(f_type, g_type)? {
            self.m.restore(saved);
            return Ok(g);
        }
        let new_target = self.m.st().apps(eq_fn, &[f_type, f, g_rhs]);
        let mvar_new = self.new_goal_of(g, new_target);
        let mut congr_us = Vec::with_capacity(1 + eq_us.len());
        congr_us.push(crate::level::Level(0));
        congr_us.extend_from_slice(&eq_us);
        let mut proof = mvar_new;
        let mut cur_f = f;
        let mut cur_g = g_rhs;
        let mut cur_ty = f_type;
        for &p in ps {
            let w = self.m.whnf_core(cur_ty)?;
            let E::Pi(x, _, alpha, beta) = self.m.st_ref().get(w) else {
                self.m.restore(saved);
                return Ok(g);
            };
            let lam = self.m.st().lam(x, crate::expr::BI::Default, alpha, beta);
            proof = self.mk_const_app("congrFun", &congr_us, &[alpha, lam, cur_f, cur_g, proof, p]);
            cur_f = self.m.st().app(cur_f, p);
            cur_g = self.m.st().app(cur_g, p);
            cur_ty = self.m.st().instantiate1(beta, p);
        }
        self.m.assign(g, proof);
        Ok(self.mvar_id(mvar_new))
    }

    /// `MVarId.modifyTargetEqLHS`' `replaceTargetDefEq`: the goal `lhs = rhs` in place of `g`'s target when it differs,
    /// `g` assigned the new goal under `mkExpectedTypeHint` of its own target.
    fn modify_target_eq_lhs(&mut self, g: u32, lhs: Expr, rhs: Expr) -> R<u32> {
        let new_target = self.mk_eq(lhs, rhs)?;
        self.replace_target_def_eq(g, new_target)
    }

    fn conditional_equation_step(&mut self, g: u32, matcher: Name, codes: &super::match_str_lits::StrLitCodes) -> R<Goals> {
        let target = self.goal_type(g);
        let Some((_, original_lhs, rhs)) = self.match_eq(target)? else {
            return self.throw_tactic_ex("modifyTargetEqLHS", g, crate::md!["equality expected", crate::meta::msg_data::MsgData::Indent(target)]);
        };
        let lhs = self.m.whnf_core(original_lhs)?;
        let g = self.modify_target_eq_lhs(g, lhs, rhs)?;
        let mut gs = vec![g];
        if let Some(g2) = self.rw_string_lit_dite(codes, g)? {
            return Ok(vec![g2]);
        }
        if self.backtracking(&mut gs, |me, gs| me.tac_eq_refl(gs))?.is_ok() { return Ok(gs); }
        if self.backtracking(&mut gs, |me, gs| {
            if !me.contradiction_for_eqns(g)? { return err("contradiction failed"); }
            gs.clear();
            Ok(())
        })?.is_ok() { return Ok(gs); }
        // `splitDiteTree`, which `Leap.simplifyOrSplitMatcherIf` tries first, when its `split?` applies to the goal.
        if self.dite_tree_applies(g)?
            && self.backtracking(&mut gs, |me, gs| me.lean_builtin_tactic("Leap.simplifyOrSplitMatcherIf", gs))?.is_ok()
        {
            return Ok(gs);
        }
        let offset = self.m.n("Nat.Internal.elimOffset");
        let target = self.goal_type(g);
        if self.mentions_any(target, &[offset]) {
            self.delta_target(&[offset], "Nat.Internal.elimOffset", &mut gs)?;
            return Ok(gs);
        }
        if let Some(x) = self.stuck_rec_major(lhs)
            && self.backtracking(&mut gs, |me, gs| {
                *gs = me.meta_cases(g, x, &[], false, None)?.into_iter().map(|s| s.g).collect();
                Ok(())
            })?.is_ok()
        { return Ok(gs); }
        if let Some(info) = self.m.st_ref().head_const(lhs).and_then(|n| self.m.info().sparse_cases_on.get(&n)).map(|s| s.to_owned())
            && self.backtracking(&mut gs, |me, gs| { *gs = me.sparse_equation_goals(g, lhs, &info)?; Ok(()) })?.is_ok()
        { return Ok(gs); }
        if let Some(next) = self.simplify_or_split_matcher_if(g)? {
            return Ok(next);
        }
        self.goal_type(g);
        for h in self.m.ctx_fvars(self.m.lctx()) {
            let ty = self.m.fdecl(h).ty;
            if let Some((_, x, rhs)) = self.match_eq(ty)?
                && let E::FVar(x) = self.m.st_ref().get(x)
                && !self.depends_on(rhs, x)
                && self.backtracking(&mut gs, |me, gs| { gs[0] = me.subst(g, x)?; Ok(()) })?.is_ok()
            { return Ok(gs); }
        }
        self.throw_msg(crate::md![
            "failed to generate equality theorems for `match` expression `", MsgData::Name(matcher), "`\n", MsgData::Goal(g),
        ])
    }

    /// Lean's `proveCondEqThm` `simpIfTarget`/`splitIfTarget?` steps (`MatchEqs.lean`): try
    /// `simpIfTarget (useDecide := true) (useNewSemantics := true)`, rolling back state if it
    /// leaves the goal unchanged or throws a catchable error, then try
    /// `splitIfTarget? (useNewSemantics := true)` followed by `trySubst` on the positive branch.
    fn simplify_or_split_matcher_if(&mut self, g: u32) -> R<Option<Goals>> {
        let mut gs = vec![g];
        let simp_res = self.backtracking(&mut gs, |me, _| {
            let new_g = me.simp_if_goal(g, None, true, true)?;
            if new_g == g {
                return err("simpIf failed");
            }
            Ok(new_g)
        })?;
        if let Ok(new_g) = simp_res {
            return Ok(Some(vec![new_g]));
        }
        let split_res = self.backtracking(&mut gs, |me, _| {
            let Some((pos_g, pos_fvar, neg_g)) = me.split_if_target_with_fvar(g, true)? else {
                return err("splitIf failed");
            };
            let mut pos_gs = vec![pos_g];
            let _ = me.backtracking(&mut pos_gs, |me, gs| {
                gs[0] = me.subst(pos_g, pos_fvar)?;
                Ok(())
            })?;
            Ok(vec![pos_gs[0], neg_g])
        })?;
        Ok(split_res.ok())
    }

    /// `casesOnStuckLHS.findFVar?` follows projections to the major premise of the head recursor.
    pub(super) fn stuck_rec_major(&mut self, mut lhs: Expr) -> Option<u32> {
        loop {
            let (f, args) = self.m.st_ref().app_args(lhs);
            match self.m.st_ref().get(f) {
                E::Proj(_, _, e) => lhs = e,
                E::Const(n, _) => {
                    if let Some(proj) = self.m.info().projections.get(&n) {
                        lhs = *args.get(proj.nparams as usize)?;
                    } else {
                        let Kind::Rec { nparams, nindices, nmotives, nminors, .. } = self.m.const_kind(n)? else { return None };
                        let mut major = *args.get((nparams + nindices + nmotives + nminors) as usize)?;
                        while let E::MData(_, body) = self.m.st_ref().get(major) { major = body; }
                        return match self.m.st_ref().get(major) { E::FVar(x) => Some(x), _ => None };
                    }
                }
                _ => return None,
            }
        }
    }

    fn sparse_equation_goals(&mut self, g: u32, lhs: Expr, info: &crate::info::SparseCasesOnInfo) -> R<Goals> {
        let (_, args) = self.m.st_ref().app_args(lhs);
        if args.len() < info.arity as usize { return err("not enough arguments for sparse casesOn"); }
        let major = args[info.major_pos as usize];
        if let Some(ctor) = self.m.is_constructor_app(major) {
            if info.ctors.contains(&ctor) { return self.unfold_sparse_lhs(g); }
            let Some(Kind::Ctor { cidx, .. }) = self.m.const_kind(ctor) else { return err("constructor expected") };
            let cidx = *cidx as u64;
            let i = self.m.st().nat_lit(cidx);
            let indices: Vec<usize> = info.ctors.iter().map(|&n| match self.m.const_kind(n) {
                Some(Kind::Ctor { cidx, .. }) => Ok(*cidx as usize),
                _ => err("constructor expected"),
            }).collect::<R<_>>()?;
            let h = self.mk_has_not_bit_proof(i, &indices)?;
            return self.rewrite_sparse_else(g, info, h);
        }
        let E::FVar(x) = self.m.st_ref().get(major) else { return err("sparse casesOn major is not a free variable") };
        let mut goals = Vec::new();
        for s in self.meta_cases(g, x, &[], false, Some(&info.ctors))? {
            if s.ctor.is_some() {
                goals.extend(self.unfold_sparse_lhs(s.g)?);
            } else {
                let [h] = s.fields[..] else { return err("expected one field in catch-all branch") };
                goals.extend(self.rewrite_sparse_else(s.g, info, h)?);
            }
        }
        Ok(goals)
    }

    fn unfold_sparse_lhs(&mut self, g: u32) -> R<Goals> {
        let target = self.goal_type(g);
        let Some((_, lhs, rhs)) = self.match_eq(target)? else { return err("equality expected") };
        let Some(lhs) = self.m.unfold_definition(lhs)? else { return err("could not unfold sparse casesOn") };
        let target = self.mk_eq(lhs, rhs)?;
        let ng = self.new_goal_of(g, target);
        self.m.assign(g, ng);
        Ok(vec![self.mvar_id(ng)])
    }

    fn rewrite_sparse_else(&mut self, g: u32, info: &crate::info::SparseCasesOnInfo, h: Expr) -> R<Goals> {
        let target = self.goal_type(g);
        let Some((_, lhs, _)) = self.match_eq(target)? else { return err("equality expected") };
        let (f, args) = self.m.st_ref().app_args(lhs);
        if args.len() < info.arity as usize { return err("not enough arguments for sparse casesOn"); }
        let E::Const(n, us) = self.m.st_ref().get(f) else { return err("expected a sparse casesOn") };
        let else_eq = self.m.st().names.str(n, "else_eq");
        self.realize_reserved(else_eq)?;
        let c = self.m.st().cnst_l(else_eq, us);
        let h_eq = self.m.st().apps(c, &args[..info.arity as usize]);
        let h_eq = self.m.st().app(h_eq, h);
        let mut gs = vec![g];
        let (next, proof, holes) = self.rewrite_core(g, target, h_eq, false, &Default::default())?;
        let holes = self.finish_rewrite_goals(holes)?;
        self.replace_target_eq(g, next, proof, holes, &mut gs)?;
        Ok(gs)
    }
}
