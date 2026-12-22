//! `fun_induction` and `fun_cases` (Lean's `Meta/Tactic/FunIndInfo.lean`,
//! `Meta/Tactic/FunIndCollect.lean`, and `Elab/Tactic/Induction.lean` `evalFunInduction` /
//! `evalFunCases`).
#![forbid(unsafe_code)]

use rustc_hash::FxHashSet;

use super::Elab;
use super::induction::ElimInfo;
use super::predef::fun_ind::FunIndInfo;
use super::tactic::Goals;
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::msg_data::MsgData;
use crate::meta::{LocalKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// Lean's `FunInd.SeenCalls`: full candidate calls deduplicated by their non-dropped arguments
/// under `Expr.eqv` (Lean's `BEq Expr`).
#[derive(Default)]
struct SeenCalls {
    calls: Vec<Expr>,
    seen: Vec<Vec<Expr>>,
}

impl SeenCalls {
    fn push(&mut self, st: &crate::env::Store, e: Expr, info: &FunIndInfo, args: &[Expr]) {
        if info.params.len() != args.len() {
            return;
        }
        let mut keys = Vec::with_capacity(args.len());
        for (&arg, &kind) in args.iter().zip(&info.params) {
            if kind == "target" && !matches!(st.get(arg), E::FVar(_)) {
                return;
            }
            if kind != "dropped" {
                keys.push(arg);
            }
        }
        if self.seen.iter().any(|prev| {
            prev.len() == keys.len() && prev.iter().zip(&keys).all(|(&a, &b)| st.expr_eqv(a, b))
        }) {
            return;
        }
        self.calls.push(e);
        self.seen.push(keys);
    }
}

/// Lean's `FunInd.Collector.visit`.
fn visit_calls(
    st: &crate::env::Store,
    e: Expr,
    needle: &FunIndInfo,
    cache: &mut FxHashSet<Expr>,
    calls: &mut SeenCalls,
) {
    if !cache.insert(e) {
        return;
    }
    match st.get(e) {
        E::Const(..) => {}
        E::Pi(_, _, d, b) | E::Lam(_, _, d, b) => {
            visit_calls(st, d, needle, cache, calls);
            visit_calls(st, b, needle, cache, calls);
        }
        E::MData(_, b) | E::Proj(_, _, b) => {
            visit_calls(st, b, needle, cache, calls);
        }
        E::Let(_, t, v, b, _) => {
            visit_calls(st, t, needle, cache, calls);
            visit_calls(st, v, needle, cache, calls);
            visit_calls(st, b, needle, cache, calls);
        }
        E::App(..) => {
            let (f, args) = st.app_args(e);
            if let E::Const(decl_name, _) = st.get(f) {
                if decl_name == needle.fun_name && st.ex.lbr(e) == 0 {
                    calls.push(st, e, needle, &args);
                }
            } else {
                visit_calls(st, f, needle, cache, calls);
            }
            for &a in &args {
                visit_calls(st, a, needle, cache, calls);
            }
        }
        _ => {}
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `FunInd.collect`: collect saturated eligible applications of `needle.fun_name`
    /// from all non-auxiliary local declarations (value if visible, else type) and the goal type.
    fn collect_fun_ind_calls(&mut self, needle: &FunIndInfo, g: u32) -> Vec<Expr> {
        let target = self.goal_type(g);
        let fvars = self.m.ctx_fvars(self.m.lctx());
        let mut roots = Vec::with_capacity(fvars.len() + 1);
        for x in fvars {
            let d = self.m.fdecl(x);
            if matches!(d.kind, LocalKind::AuxDecl(_)) {
                continue;
            }
            let root = d.visible_value().unwrap_or(d.ty);
            roots.push(self.m.instantiate_mvars(root));
        }
        roots.push(self.m.instantiate_mvars(target));
        let st = self.m.st_ref();
        let mut cache = FxHashSet::default();
        let mut calls = SeenCalls::default();
        for root in roots {
            visit_calls(st, root, needle, &mut cache, &mut calls);
        }
        calls.calls
    }

    /// Lean's `tactic.fun_induction.unfolding` option (default `true`).
    fn fun_induction_unfolding(&self) -> bool {
        super::lean_meta::options::fun_induction_unfolding(self)
    }

    /// Lean's `getFunInduct?`: realize `declName.induct[_unfolding]` or `declName.fun_cases[_unfolding]`
    /// if `declName` is a definition, returning `None` on non-definitions or resolution failure.
    fn get_fun_induct(&mut self, unfolding: bool, cases: bool, decl_name: Name) -> R<Option<Name>> {
        if !self.m.find(decl_name).is_some_and(|c| matches!(c.kind, Kind::Def { .. })) {
            return Ok(None);
        }
        let suffix = match (cases, unfolding) {
            (false, false) => "induct",
            (false, true) => "induct_unfolding",
            (true, false) => "fun_cases",
            (true, true) => "fun_cases_unfolding",
        };
        let thm_name = self.m.st().names.str(decl_name, suffix);
        match self.realize_global_name(thm_name) {
            Ok(cs) => {
                let cs: Vec<Name> = cs.into_iter().filter(|(_, fs)| fs.is_empty()).map(|(c, _)| c).collect();
                match cs.as_slice() {
                    [c] => return Ok(Some(*c)),
                    [] => {}
                    // Ambiguous: `realizeGlobalConstNoOverloadCore` throws, caught as `none`.
                    _ => return Ok(None),
                }
            }
            Err(ex) if ex.is_runtime() => return Err(ex),
            Err(_) => return Ok(None),
        }
        // If native resolution found nothing and the theorem does not exist yet, check whether Lean's
        // reserved-name actions handle it (e.g., `fun_induction` on an imported stock `.olean`
        // recursive definition whose recursion metadata is not in `rec_eqn_base`).
        if !self.has_constant(thm_name)
            && self.reserved_name(thm_name).is_none()
            && self.declaration_name_reserved(thm_name)?
        {
            match self.lean_meta_get_fun_induct(unfolding, cases, decl_name) {
                Ok(found) => return Ok(found),
                Err(ex) if ex.is_runtime() => return Err(ex),
                Err(_) => return Ok(None),
            }
        }
        Ok(None)
    }

    /// Lean's `getFunIndInfo?`: realize the functional induction/cases principle and look up its
    /// `FunIndInfo` metadata.
    fn get_fun_ind_info(&mut self, cases: bool, unfolding: bool, fun_name: Name) -> R<Option<FunIndInfo>> {
        let Some(induct_name) = self.get_fun_induct(unfolding, cases, fun_name)? else {
            return Ok(None);
        };
        if let Some(info) = self.command.definitions.fun_ind_infos.get(&induct_name) {
            return Ok(Some(info.clone()));
        }
        let found = self.lean_meta_fun_ind_info(induct_name)?;
        if let Some(ref info) = found
            && self.m.module_of(induct_name).is_some()
        {
            self.command.definitions.fun_ind_infos.insert(induct_name, info.clone());
        }
        Ok(found)
    }

    fn throw_no_fun_ind_theorem<T>(&mut self, cases: bool, fn_name: Name) -> R<T> {
        let theorem_kind = if cases { "cases" } else { "induction" };
        self.throw_msg(crate::md![
            format!("No functional {theorem_kind} theorem for `"),
            MsgData::ConstName(fn_name),
            "`, or the function is mutually recursive",
        ])
    }

    /// Lean's `elabFunTargetCall`.
    fn elab_fun_target_call(&mut self, cases: bool, g: u32, stx: &Syntax) -> R<Expr> {
        if stx.is_ident() {
            let fn_name = self.realize_global_const_no_overload_with_info(stx)?;
            let unfolding = self.fun_induction_unfolding();
            let Some(info) = self.get_fun_ind_info(cases, unfolding, fn_name)? else {
                return self.throw_no_fun_ind_theorem(cases, fn_name);
            };
            let candidates = self.collect_fun_ind_calls(&info, g);
            if candidates.is_empty() {
                return self.throw_msg(crate::md![
                    "Could not find suitable call of `",
                    MsgData::ConstName(fn_name),
                    "` in the goal",
                ]);
            }
            if candidates.len() > 1 {
                return self.throw_msg(crate::md![
                    "Found more than one suitable call of `",
                    MsgData::ConstName(fn_name),
                    "` in the goal. Please include the desired arguments.",
                ]);
            }
            return Ok(candidates[0]);
        }
        // Lean 4.37 `elabFunTargetCall`: the call is already in the goal, so deprecated constants
        // are not reported (`Term.withoutCheckDeprecated <| elabTerm stx none`).
        let e = self.with_deprecation_context(true, |me| {
            if me.tactic_recover {
                me.with_synthesize(|el| el.elab_term(stx, None, true, true))
            } else {
                me.without_err_to_sorry(|el| el.with_synthesize(|el| el.elab_term(stx, None, true, true)))
            }
        })?;
        Ok(self.m.instantiate_mvars(e))
    }

    /// Lean's `elabFunTarget`.
    fn elab_fun_target(&mut self, cases: bool, g: u32, stx: &Syntax) -> R<(ElimInfo, Vec<Expr>)> {
        self.with_ref(stx, |me| {
            me.goal_type(g);
            let fun_call = me.elab_fun_target_call(cases, g, stx)?;
            let (fn_expr, fun_args) = me.m.st_ref().app_args(fun_call);
            let E::Const(fn_name, fn_us) = me.m.st_ref().get(fn_expr) else {
                return err("Expected application headed by a function constant");
            };
            let fn_us: Vec<Level> = me.m.st_ref().lv.list_get(fn_us).to_vec();
            let unfolding = me.fun_induction_unfolding();
            let Some(info) = me.get_fun_ind_info(cases, unfolding, fn_name)? else {
                return me.throw_no_fun_ind_theorem(cases, fn_name);
            };
            if fun_args.len() != info.params.len() {
                return me.throw_msg(crate::md![
                    "Expected fully applied application of `",
                    MsgData::ConstName(fn_name),
                    format!("` with {} arguments, but found {} arguments", info.params.len(), fun_args.len()),
                ]);
            }
            let mut us = Vec::new();
            for (&u, &keep) in fn_us.iter().zip(&info.level_mask) {
                if keep {
                    us.push(u);
                }
            }
            let mut params = Vec::new();
            let mut targets = Vec::new();
            for (&arg, &kind) in fun_args.iter().zip(&info.params) {
                match kind {
                    "dropped" => {}
                    "param" => params.push(arg),
                    "target" => targets.push(arg),
                    _ => {}
                }
            }
            let head = me.m.st().cnst(info.induct_name, &us);
            let elim_expr = me.m.st().apps(head, &params);
            let elim_info = me.tac_elim_info(elim_expr)?;
            if targets.len() != elim_info.targets_pos.len() {
                let tac_name = if cases { "fun_cases" } else { "fun_induction" };
                return me.throw_msg(crate::md![
                    format!("{tac_name} got confused trying to use `"),
                    MsgData::ConstName(info.induct_name),
                    format!("`. Does it take {} or {} targets?", targets.len(), elim_info.targets_pos.len()),
                ]);
            }
            Ok((elim_info, targets))
        })
    }

    /// Lean's `generalizeTargets`: generalize any target that is not a non-let free variable.
    fn generalize_targets(&mut self, g: u32, mut exprs: Vec<Expr>) -> R<(Vec<Expr>, u32)> {
        self.goal_type(g);
        let flags: Vec<bool> = exprs.iter().map(|&e| {
            !matches!(self.m.st_ref().get(e), E::FVar(x) if self.m.fdecl(x).visible_value().is_none())
        }).collect();
        if !flags.iter().any(|&b| b) {
            return Ok((exprs, g));
        }
        let args: Vec<(Expr, Option<Name>, Option<Name>)> = exprs.iter().zip(&flags)
            .filter_map(|(&e, &should_gen)| should_gen.then_some((e, None, None)))
            .collect();
        let (fvars, ng) = self.generalize(g, &args)?;
        let mut j = 0;
        for (e, &should_gen) in exprs.iter_mut().zip(&flags) {
            if should_gen {
                *e = self.m.st().fvar(fvars[j]);
                j += 1;
            }
        }
        Ok((exprs, ng))
    }

    /// `fun_induction f ... (generalizing ys)? (with alts)?` (Lean's `evalFunInduction`).
    pub(super) fn tac_fun_induction(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let incremental = std::mem::replace(&mut self.tac_incremental, false);
        let setup = (|| {
            let (info, targets) = self.elab_fun_target(false, g, &stx.arg(1))?;
            let (targets, g) = self.generalize_targets(g, targets)?;
            goals[0] = g;
            Ok((info, targets))
        })();
        self.tac_incremental = incremental;
        let (info, targets) = setup?;
        self.eval_induction_core(stx, info, targets, 2, 3, goals)
    }

    /// `fun_cases f ... (with alts)?` (Lean's `evalFunCases`).
    pub(super) fn tac_fun_cases(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let incremental = std::mem::replace(&mut self.tac_incremental, false);
        let setup = (|| {
            let (info, targets) = self.elab_fun_target(true, g, &stx.arg(1))?;
            let (targets, g) = self.generalize_targets(g, targets)?;
            goals[0] = g;
            Ok((info, targets))
        })();
        self.tac_incremental = incremental;
        let (info, targets) = setup?;
        self.eval_cases_core(stx, info, targets, 2, goals)
    }
}
