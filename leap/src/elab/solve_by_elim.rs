//! Native port of Lean's `solve_by_elim`, `apply_assumption`, and `apply_rules` tactics
//! (`Lean.Meta.Tactic.Backtrack`, `IndependentOf`, `Repeat`, `Symm.applySymm`, `SolveByElim`,
//! and `Lean.Elab.Tactic.SolveByElim`).
#![forbid(unsafe_code)]

use std::rc::Rc;

use rustc_hash::FxHashSet;

use super::lean_meta::{SymmLookup, SymmTrie};
use super::tactic::{ApplyConfig, ApplyNewGoals, Goals};
use super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::trace::Class as TraceClass;
use crate::meta::{ApplySubject, Ex, LocalKind, MKind, R, Transparency as T, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// Configuration for `solve_by_elim`, `apply_assumption`, and `apply_rules`
/// (`Lean.Meta.SolveByElim.SolveByElimConfig` / `ApplyRulesConfig`).
#[derive(Clone, Copy)]
pub(super) struct SolveByElimConfig {
    pub apply: ApplyConfig,
    pub max_depth: usize,
    pub commit_independent_goals: bool,
    pub transparency: T,
    pub symm: bool,
    pub exfalso: bool,
    pub backtracking: bool,
    pub intro: bool,
    pub constructor: bool,
    pub suggestions: bool,
}

impl SolveByElimConfig {
    fn solve_by_elim_default() -> Self {
        Self {
            apply: ApplyConfig::default(),
            max_depth: 6,
            commit_independent_goals: false,
            transparency: T::Default,
            symm: true,
            exfalso: true,
            backtracking: true,
            intro: true,
            constructor: true,
            suggestions: false,
        }
    }

    fn apply_rules_default() -> Self {
        Self {
            max_depth: 50,
            backtracking: false,
            intro: false,
            constructor: false,
            ..Self::solve_by_elim_default()
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConfigKind {
    SolveByElim,
    ApplyRules,
}

enum SolveSaved<C: Core> {
    Meta(C::Saved),
    Full(super::app::ElabSaved<C>),
}

/// Lazily fetched `symmExt` mirror for the duration of one tactic call.
enum SymmCache {
    Unloaded,
    Loaded(SymmLookup),
}

#[derive(Debug)]
enum SolveErr {
    /// Elaboration hit a path that must run in Lean for exact stock behaviour (e.g., a lemma term that
    /// fails to elaborate under `errToSorry`, or a `symmExt` key `native_key` cannot represent).
    Fallback,
    Fail(Ex),
}

type SR<T> = Result<T, SolveErr>;

impl From<Ex> for SolveErr {
    fn from(ex: Ex) -> Self {
        SolveErr::Fail(ex)
    }
}

fn is_fatal_solve_err(e: &SolveErr) -> bool {
    match e {
        SolveErr::Fallback => true,
        SolveErr::Fail(ex) => is_runtime_or_stack(ex),
    }
}

struct AssumptionSpec<'a> {
    only: bool,
    star: bool,
    add: &'a [Syntax],
    remove: &'a [Syntax],
}

impl AssumptionSpec<'_> {
    fn has_terms(&self) -> bool {
        !self.add.is_empty() || !self.remove.is_empty()
    }
}

fn is_runtime_or_stack(ex: &Ex) -> bool {
    ex.is_runtime() || crate::stack::exceeded()
}

impl<C: Core> Elab<C> {
    fn save_solve_state(&self, full: bool) -> SolveSaved<C> {
        if full {
            SolveSaved::Full(self.save_elab())
        } else {
            SolveSaved::Meta(self.m.save())
        }
    }

    fn restore_solve_state(&mut self, saved: SolveSaved<C>) {
        match saved {
            SolveSaved::Meta(s) => self.m.restore(s),
            SolveSaved::Full(s) => self.restore_elab(&s),
        }
    }

    fn restore_solve_state_ref(&mut self, saved: &SolveSaved<C>) {
        match saved {
            SolveSaved::Meta(s) => self.m.restore(s.clone()),
            SolveSaved::Full(s) => self.restore_elab(s),
        }
    }

    /// `Lean.Parser.Tactic.solveByElim`:
    /// `"solve_by_elim" "*"? optConfig (&" only")? (args)? (using_)?`
    pub(super) fn tac_solve_by_elim(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let star_goals = stx.arg(1).nargs() > 0;
        let cfg_stx = stx.arg(2);
        let only = stx.arg(3).nargs() > 0;
        let args_opt = stx.arg(4);
        let using_opt = stx.arg(5);
        if self.should_fallback_solve_by_elim(&cfg_stx, &using_opt) {
            self.native_tactic_unhandled = true;
            return Ok(());
        }
        let Some(cfg) = self.parse_solve_by_elim_config(&cfg_stx, ConfigKind::SolveByElim) else {
            self.native_tactic_unhandled = true;
            return Ok(());
        };
        if cfg.suggestions {
            self.native_tactic_unhandled = true;
            return Ok(());
        }
        let Some((star, add, remove)) = self.parse_solve_by_elim_args(&args_opt) else {
            self.native_tactic_unhandled = true;
            return Ok(());
        };
        let target_goals = if star_goals {
            // Match stock `getGoals` (no pre-prune, preserving the multi-goal check with `-h`).
            goals.clone()
        } else {
            vec![self.main_goal_pub(goals)?]
        };
        let spec = AssumptionSpec { only, star, add: &add, remove: &remove };
        let entry_saved = (spec.has_terms() || cfg.symm).then(|| self.save_elab());
        let remaining = match self.solve_by_elim_process(&cfg, &spec, &target_goals) {
            Ok(rem) => rem,
            Err(SolveErr::Fallback) => {
                if let Some(s) = entry_saved {
                    self.restore_elab(&s);
                }
                self.native_tactic_unhandled = true;
                return Ok(());
            }
            Err(SolveErr::Fail(ex)) => return Err(ex),
        };
        if !remaining.is_empty() {
            return err("Internal error: `solve_by_elim` unexpectedly returned subgoals");
        }
        self.prune(goals);
        Ok(())
    }

    /// `Lean.Parser.Tactic.applyAssumption`:
    /// `"apply_assumption" optConfig (&" only")? (args)? (using_)?`
    pub(super) fn tac_apply_assumption(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let cfg_stx = stx.arg(1);
        let only = stx.arg(2).nargs() > 0;
        let args_opt = stx.arg(3);
        let using_opt = stx.arg(4);
        if self.should_fallback_solve_by_elim(&cfg_stx, &using_opt) {
            self.native_tactic_unhandled = true;
            return Ok(());
        }
        let Some(mut cfg) = self.parse_solve_by_elim_config(&cfg_stx, ConfigKind::SolveByElim) else {
            self.native_tactic_unhandled = true;
            return Ok(());
        };
        cfg.backtracking = false;
        cfg.max_depth = 1;
        let Some((star, add, remove)) = self.parse_solve_by_elim_args(&args_opt) else {
            self.native_tactic_unhandled = true;
            return Ok(());
        };
        let g = self.main_goal_pub(goals)?;
        let spec = AssumptionSpec { only, star, add: &add, remove: &remove };
        let entry_saved = (spec.has_terms() || cfg.symm).then(|| self.save_elab());
        let new_goals = match self.solve_by_elim_process(&cfg, &spec, &[g]) {
            Ok(gs) => gs,
            Err(SolveErr::Fallback) => {
                if let Some(s) = entry_saved {
                    self.restore_elab(&s);
                }
                self.native_tactic_unhandled = true;
                return Ok(());
            }
            Err(SolveErr::Fail(ex)) => return Err(ex),
        };
        goals.splice(0..1, new_goals);
        self.prune(goals);
        Ok(())
    }

    /// `Lean.Parser.Tactic.applyRules`:
    /// `"apply_rules" optConfig (&" only")? (args)? (using_)?`
    pub(super) fn tac_apply_rules(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let cfg_stx = stx.arg(1);
        let only = stx.arg(2).nargs() > 0;
        let args_opt = stx.arg(3);
        let using_opt = stx.arg(4);
        if self.should_fallback_solve_by_elim(&cfg_stx, &using_opt) {
            self.native_tactic_unhandled = true;
            return Ok(());
        }
        let Some(mut cfg) = self.parse_solve_by_elim_config(&cfg_stx, ConfigKind::ApplyRules) else {
            self.native_tactic_unhandled = true;
            return Ok(());
        };
        cfg.backtracking = false;
        let Some((star, add, remove)) = self.parse_solve_by_elim_args(&args_opt) else {
            self.native_tactic_unhandled = true;
            return Ok(());
        };
        let g = self.main_goal_pub(goals)?;
        let spec = AssumptionSpec { only, star, add: &add, remove: &remove };
        let entry_saved = (spec.has_terms() || cfg.symm).then(|| self.save_elab());
        let new_goals = match self.solve_by_elim_process(&cfg, &spec, &[g]) {
            Ok(gs) => gs,
            Err(SolveErr::Fallback) => {
                if let Some(s) = entry_saved {
                    self.restore_elab(&s);
                }
                self.native_tactic_unhandled = true;
                return Ok(());
            }
            Err(SolveErr::Fail(ex)) => return Err(ex),
        };
        goals.splice(0..1, new_goals);
        self.prune(goals);
        Ok(())
    }

    fn should_fallback_solve_by_elim(&self, cfg_stx: &Syntax, using_opt: &Syntax) -> bool {
        if using_opt.nargs() > 0 {
            return true;
        }
        let opts = self.m.opts();
        if opts.trace_meta.enabled(TraceClass::SolveByElim) || opts.trace_profiler {
            return true;
        }
        let cfg_nonempty = cfg_stx.kind() == self.k.opt_config
            && cfg_stx.arg(0).kind() == self.k.null
            && cfg_stx.arg(0).nargs() > 0;
        if opts.in_server && cfg_nonempty {
            return true;
        }
        false
    }

    /// Parse `optConfig` when all items are plain literal option values (or `{ field := literal, ... }`).
    /// Returns `None` on non-literal expressions or unrecognized fields so the Lean meta elaborator
    /// handles them with exact diagnostics.
    fn parse_solve_by_elim_config(&self, stx: &Syntax, kind: ConfigKind) -> Option<SolveByElimConfig> {
        let mut cfg = match kind {
            ConfigKind::SolveByElim => SolveByElimConfig::solve_by_elim_default(),
            ConfigKind::ApplyRules => SolveByElimConfig::apply_rules_default(),
        };
        if stx.nargs() == 0 {
            return Some(cfg);
        }
        if stx.kind() != self.k.opt_config || stx.arg(0).kind() != self.k.null {
            return None;
        }
        for raw_item in stx.arg(0).args() {
            let mut item = raw_item.clone();
            while (item.kind() == self.k.config_item || item.kind() == self.k.null) && item.nargs() == 1 {
                item = item.arg(0);
            }
            let ik = item.kind();
            if ik == self.k.pos_config_item {
                let name = self.plain_field_name(&item.arg(1))?;
                self.set_bool_config(&mut cfg, kind, &name, true)?;
            } else if ik == self.k.neg_config_item {
                let name = self.plain_field_name(&item.arg(1))?;
                self.set_bool_config(&mut cfg, kind, &name, false)?;
            } else if ik == self.k.val_config_item {
                let name = self.plain_field_name(&item.arg(1))?;
                let val = item.arg(3);
                if name == "config" {
                    self.parse_config_struct_literal(&mut cfg, kind, &val)?;
                } else {
                    self.set_val_config(&mut cfg, kind, &name, &val)?;
                }
            } else {
                return None;
            }
        }
        Some(cfg)
    }

    fn parse_config_struct_literal(&self, cfg: &mut SolveByElimConfig, kind: ConfigKind, val: &Syntax) -> Option<()> {
        if val.kind() != self.k.struct_inst {
            return None;
        }
        // Reject `{ s with ... }`, `..`, or `{ ... : T }` so Lean handles them.
        if val.arg(1).nargs() > 0 || val.arg(3).arg(0).nargs() > 0 || val.arg(4).nargs() > 0 {
            return None;
        }
        // `(config := { ... })` replaces the whole config (matching `Config.lean`'s `{valSrc, source with}`).
        *cfg = match kind {
            ConfigKind::SolveByElim => SolveByElimConfig::solve_by_elim_default(),
            ConfigKind::ApplyRules => SolveByElimConfig::apply_rules_default(),
        };
        let fields = val.arg(2).arg(0);
        for f in fields.args().iter().step_by(2) {
            if f.kind() != self.k.struct_inst_field {
                return None;
            }
            let lval = f.arg(0);
            // Simple identifier lval with no nested projections/indices.
            if lval.nargs() < 2 || lval.arg(1).nargs() > 0 {
                return None;
            }
            let field_name = self.plain_field_name(&lval.arg(0))?;
            let opt_def = f.arg(1);
            if opt_def.nargs() < 3 || opt_def.arg(0).nargs() > 0 || opt_def.arg(1).nargs() > 0 {
                return None;
            }
            let fdef = opt_def.arg(2);
            if fdef.kind() != self.k.struct_inst_field_def || fdef.nargs() < 3 {
                return None;
            }
            let rhs = fdef.arg(2);
            self.set_val_config(cfg, kind, &field_name, &rhs)?;
        }
        Some(())
    }

    fn plain_field_name(&self, stx: &Syntax) -> Option<String> {
        let n = stx.ident_name()?;
        let base = self.m.st_ref().names.erase_macro_scopes(n);
        Some(self.m.st_ref().names.display(base))
    }

    fn set_bool_config(&self, cfg: &mut SolveByElimConfig, kind: ConfigKind, name: &str, v: bool) -> Option<()> {
        match name {
            "symm" => cfg.symm = v,
            "exfalso" => cfg.exfalso = v,
            "commitIndependentGoals" => cfg.commit_independent_goals = v,
            "synthAssignedInstances" => cfg.apply.synth_assigned_instances = v,
            "allowSynthFailures" => cfg.apply.allow_synth_failures = v,
            "approx" => cfg.apply.approx = v,
            "backtracking" if kind == ConfigKind::SolveByElim => cfg.backtracking = v,
            "intro" if kind == ConfigKind::SolveByElim => cfg.intro = v,
            "constructor" if kind == ConfigKind::SolveByElim => cfg.constructor = v,
            "suggestions" if kind == ConfigKind::SolveByElim => cfg.suggestions = v,
            _ => return None,
        }
        Some(())
    }

    fn set_val_config(&self, cfg: &mut SolveByElimConfig, kind: ConfigKind, name: &str, val: &Syntax) -> Option<()> {
        match name {
            "maxDepth" => {
                if val.kind() != self.k.num {
                    return None;
                }
                let atom = val.arg(0);
                let s = atom.atom_val()?;
                cfg.max_depth = s.parse::<usize>().ok()?;
            }
            "transparency" => {
                // Accept only scope-independent forms (`.ctor` or fully qualified); bare/partial names depend on
                // open namespaces or resolve to other constants (e.g. `default` -> `Inhabited.default`).
                let (is_dot, s) = self.ctor_name_with_dot(val)?;
                cfg.transparency = if is_dot {
                    match s.as_str() {
                        "all" => T::All,
                        "default" => T::Default,
                        "reducible" => T::Reducible,
                        "instances" => T::Instances,
                        "none" => T::None,
                        "implicit" => T::Implicit,
                        _ => return None,
                    }
                } else {
                    match s.as_str() {
                        "Lean.Meta.TransparencyMode.all" => T::All,
                        "Lean.Meta.TransparencyMode.default" => T::Default,
                        "Lean.Meta.TransparencyMode.reducible" => T::Reducible,
                        "Lean.Meta.TransparencyMode.instances" => T::Instances,
                        "Lean.Meta.TransparencyMode.none" => T::None,
                        "Lean.Meta.TransparencyMode.implicit" => T::Implicit,
                        _ => return None,
                    }
                };
            }
            "newGoals" => {
                let (is_dot, s) = self.ctor_name_with_dot(val)?;
                cfg.apply.new_goals = if is_dot {
                    match s.as_str() {
                        "nonDependentFirst" => ApplyNewGoals::NonDependentFirst,
                        "nonDependentOnly" => ApplyNewGoals::NonDependentOnly,
                        "all" => ApplyNewGoals::All,
                        _ => return None,
                    }
                } else {
                    match s.as_str() {
                        "Lean.Meta.ApplyNewGoals.nonDependentFirst" => ApplyNewGoals::NonDependentFirst,
                        "Lean.Meta.ApplyNewGoals.nonDependentOnly" => ApplyNewGoals::NonDependentOnly,
                        "Lean.Meta.ApplyNewGoals.all" => ApplyNewGoals::All,
                        _ => return None,
                    }
                };
            }
            _ => {
                let b = self.parse_bool_lit(val)?;
                self.set_bool_config(cfg, kind, name, b)?;
            }
        }
        Some(())
    }

    fn parse_bool_lit(&self, val: &Syntax) -> Option<bool> {
        let (is_dot, s) = self.ctor_name_with_dot(val)?;
        if is_dot {
            match s.as_str() {
                "true" => Some(true),
                "false" => Some(false),
                _ => None,
            }
        } else {
            match s.as_str() {
                "true" | "Bool.true" => Some(true),
                "false" | "Bool.false" => Some(false),
                _ => None,
            }
        }
    }

    fn ctor_name_with_dot(&self, val: &Syntax) -> Option<(bool, String)> {
        if val.kind() == self.k.dot_ident {
            return Some((true, self.plain_field_name(&val.arg(1))?));
        }
        Some((false, self.plain_field_name(val)?))
    }

    /// `Lean.Elab.Tactic.SolveByElim.parseArgs`.
    fn parse_solve_by_elim_args(&self, args_opt: &Syntax) -> Option<(bool, Vec<Syntax>, Vec<Syntax>)> {
        let mut star = false;
        let mut add = Vec::new();
        let mut remove = Vec::new();
        if args_opt.nargs() == 0 {
            return Some((false, add, remove));
        }
        let args_node = args_opt.arg(0);
        if args_node.kind() != self.k.solve_by_elim_args {
            return None;
        }
        for item in args_node.arg(1).args().iter().step_by(2) {
            if item.kind() != self.k.solve_by_elim_arg || item.nargs() == 0 {
                return None;
            }
            let inner = item.arg(0);
            if inner.kind() == self.k.solve_by_elim_star {
                star = true;
            } else if inner.kind() == self.k.solve_by_elim_erase {
                remove.push(inner.arg(1));
            } else {
                add.push(inner);
            }
        }
        Some((star, add, remove))
    }

    /// `Lean.Elab.Tactic.SolveByElim.processSyntax` + `Lean.Meta.SolveByElim.solveByElim`.
    fn solve_by_elim_process(
        &mut self,
        cfg: &SolveByElimConfig,
        spec: &AssumptionSpec<'_>,
        goals: &[u32],
    ) -> SR<Goals> {
        if !spec.remove.is_empty() && goals.len() > 1 {
            return Err(SolveErr::Fail(Ex::error(
                "Removing local hypotheses is not supported when operating on multiple goals.",
            )));
        }
        if spec.star && !spec.only {
            return Err(SolveErr::Fail(Ex::error("It doesn't make sense to use `*` without `only`.")));
        }
        if !spec.remove.is_empty() && spec.only && !spec.star {
            return Err(SolveErr::Fail(Ex::error(
                "It doesn't make sense to remove local hypotheses when using `only` without `*`.",
            )));
        }
        let mut symm_cache = SymmCache::Unloaded;
        self.solve_by_elim_core(cfg, spec, &mut symm_cache, goals)
    }

    /// `Lean.Meta.SolveByElim.solveByElim`.
    fn solve_by_elim_core(
        &mut self,
        cfg: &SolveByElimConfig,
        spec: &AssumptionSpec<'_>,
        symm_cache: &mut SymmCache,
        goals: &[u32],
    ) -> SR<Goals> {
        // Match stock `try run cfg goals catch e => match goals, cfg.exfalso | [g], true => run cfg [← g.exfalso]`
        // without restoring state before `g.exfalso` (which checks `g` is unassigned).
        match self.solve_by_elim_run(cfg, spec, symm_cache, goals) {
            Ok(res) => Ok(res),
            Err(e) if is_fatal_solve_err(&e) => Err(e),
            Err(e) => {
                if goals.len() == 1 && cfg.exfalso {
                    let g = goals[0];
                    if self.m.is_assigned(g) {
                        return Err(SolveErr::Fail(Ex::error("exfalso: goal is already assigned")));
                    }
                    let exfalso_g = self.exfalso_goal(g)?;
                    self.solve_by_elim_run(cfg, spec, symm_cache, &[exfalso_g])
                } else {
                    Err(e)
                }
            }
        }
    }

    fn solve_by_elim_run(
        &mut self,
        cfg: &SolveByElimConfig,
        spec: &AssumptionSpec<'_>,
        symm_cache: &mut SymmCache,
        goals: &[u32],
    ) -> SR<Goals> {
        if cfg.backtracking {
            self.backtrack_independent_goals(cfg, spec, symm_cache, goals, goals)
        } else {
            self.repeat1_apply_first(cfg, spec, symm_cache, goals)
        }
    }

    /// `Lean.Meta.Tactic.Backtrack.processIndependentGoals`.
    fn backtrack_independent_goals(
        &mut self,
        cfg: &SolveByElimConfig,
        spec: &AssumptionSpec<'_>,
        symm_cache: &mut SymmCache,
        goals: &[u32],
        remaining: &[u32],
    ) -> SR<Goals> {
        let mut igs = Vec::new();
        let mut ogs = Vec::new();
        for &g in remaining {
            if self.is_independent_of(goals, g)? {
                igs.push(g);
            } else {
                ogs.push(g);
            }
        }
        if igs.is_empty() {
            return self.backtrack_run(cfg, spec, symm_cache, cfg.max_depth, remaining, Vec::new());
        }
        let mut failed = Vec::new();
        let mut new_subgoals = Vec::new();
        for g in igs {
            let saved = self.save_solve_state(spec.has_terms());
            match self.backtrack_run(cfg, spec, symm_cache, cfg.max_depth, &[g], Vec::new()) {
                Ok(subs) => new_subgoals.extend(subs),
                Err(e) if is_fatal_solve_err(&e) => return Err(e),
                Err(_) => {
                    self.restore_solve_state(saved);
                    failed.push(g);
                }
            }
        }
        let mut next_goals: Goals = goals.iter().copied().filter(|&g| !self.m.is_assigned(g)).collect();
        next_goals.extend(new_subgoals.iter().copied());
        if cfg.commit_independent_goals && !new_subgoals.is_empty() {
            let saved = self.save_solve_state(spec.has_terms());
            let rest = match self.backtrack_independent_goals(cfg, spec, symm_cache, &next_goals, &ogs) {
                Ok(r) => r,
                Err(e) if is_fatal_solve_err(&e) => return Err(e),
                Err(_) => {
                    self.restore_solve_state(saved);
                    ogs
                }
            };
            new_subgoals.extend(failed);
            new_subgoals.extend(rest);
            Ok(new_subgoals)
        } else if !failed.is_empty() {
            Err(SolveErr::Fail(Ex::error("solve_by_elim failed")))
        } else {
            let rest = self.backtrack_independent_goals(cfg, spec, symm_cache, &next_goals, &ogs)?;
            new_subgoals.extend(rest);
            Ok(new_subgoals)
        }
    }

    /// `Lean.Meta.Tactic.Backtrack.run`.
    fn backtrack_run(
        &mut self,
        cfg: &SolveByElimConfig,
        spec: &AssumptionSpec<'_>,
        symm_cache: &mut SymmCache,
        n: usize,
        curr: &[u32],
        mut acc: Goals,
    ) -> SR<Goals> {
        if n == 0 {
            return Err(SolveErr::Fail(Ex::error("Backtrack exceeded the recursion limit")));
        }
        let Some((&g, gs)) = curr.split_first() else {
            acc.reverse();
            return Ok(acc);
        };
        if self.m.is_assigned(g) {
            return self.backtrack_run(cfg, spec, symm_cache, n, gs, acc);
        }
        let full_save = spec.has_terms();
        // `next g`: elaborate lemmas in `g`'s context and try each with continuation `run (n - 1)`.
        let lemmas_res = self.elab_context_lemmas(cfg, spec, symm_cache, g);
        match lemmas_res {
            Err(e) if is_fatal_solve_err(&e) => return Err(e),
            Err(_) => {}
            Ok(lemmas) => {
                // Capture the full elab snapshot once per goal instead of once per failing candidate.
                let base_saved = self.save_solve_state(full_save);
                for e in lemmas {
                    let Some(r) = self.apply_single_lemma(cfg, g, e)? else {
                        continue;
                    };
                    let mut next_curr = Vec::with_capacity(r.len() + gs.len());
                    next_curr.extend(r);
                    next_curr.extend_from_slice(gs);
                    match self.backtrack_run(cfg, spec, symm_cache, n - 1, &next_curr, acc.clone()) {
                        Ok(res) => return Ok(res),
                        Err(e) if is_fatal_solve_err(&e) => return Err(e),
                        Err(_) => {
                            self.restore_solve_state_ref(&base_saved);
                        }
                    }
                }
            }
        }
        // `cfg.discharge g`: `constructorAfter` wraps `introsAfter`, so try `constructor` first, then `intro1P`.
        let mut last_err = None;
        if cfg.constructor {
            let saved = self.m.save();
            match self.constructor_first_all(g) {
                Ok(l) => {
                    let mut next_curr = Vec::with_capacity(l.len() + gs.len());
                    next_curr.extend(l);
                    next_curr.extend_from_slice(gs);
                    return self.backtrack_run(cfg, spec, symm_cache, n - 1, &next_curr, acc);
                }
                Err(ex) if is_runtime_or_stack(&ex) => return Err(SolveErr::Fail(ex)),
                Err(ex) => {
                    self.m.restore(saved);
                    last_err = Some(ex);
                }
            }
        }
        if cfg.intro {
            let saved = self.m.save();
            match self.intro_n(g, 1, &[], false, true) {
                Ok((_, ng)) => {
                    let mut next_curr = Vec::with_capacity(1 + gs.len());
                    next_curr.push(ng);
                    next_curr.extend_from_slice(gs);
                    return self.backtrack_run(cfg, spec, symm_cache, n - 1, &next_curr, acc);
                }
                Err(ex) if is_runtime_or_stack(&ex) => return Err(SolveErr::Fail(ex)),
                Err(ex) => {
                    self.m.restore(saved);
                    last_err = Some(ex);
                }
            }
        }
        Err(SolveErr::Fail(last_err.unwrap_or_else(|| Ex::error("solve_by_elim failed"))))
    }

    /// `Lean.Meta.repeat1'` / `repeat'Core` specialized to `applyFirstLemma` (iterative so large `maxDepth`
    /// cannot overflow the Rust stack).
    fn repeat1_apply_first(
        &mut self,
        cfg: &SolveByElimConfig,
        spec: &AssumptionSpec<'_>,
        symm_cache: &mut SymmCache,
        initial: &[u32],
    ) -> SR<Goals> {
        let mut n = cfg.max_depth;
        let mut progress = false;
        let mut cur: Goals = initial.to_vec();
        let mut stk: Vec<Goals> = Vec::new();
        let mut acc: Goals = Vec::new();
        loop {
            if cur.is_empty() {
                let Some(next) = stk.pop() else { break };
                cur = next;
                continue;
            }
            let g = cur.remove(0);
            if self.m.is_assigned(g) {
                continue;
            }
            if n == 0 {
                acc.push(g);
                acc.extend(cur);
                for rest in stk.into_iter().rev() {
                    acc.extend(rest);
                }
                break;
            }
            n -= 1;
            let saved = self.save_solve_state(spec.has_terms());
            match self.apply_first_lemma(cfg, spec, symm_cache, g) {
                Ok(Some(goals_next)) => {
                    progress = true;
                    stk.push(cur);
                    cur = goals_next;
                }
                Ok(None) => {
                    self.restore_solve_state(saved);
                    acc.push(g);
                }
                Err(e) if is_fatal_solve_err(&e) => return Err(e),
                Err(_) => {
                    self.restore_solve_state(saved);
                    acc.push(g);
                }
            }
        }
        if !progress {
            return Err(SolveErr::Fail(Ex::error("`repeat1'` made no progress")));
        }
        acc.retain(|&g| !self.m.is_assigned(g));
        Ok(acc)
    }

    /// `Lean.Meta.SolveByElim.applyFirstLemma`.
    fn apply_first_lemma(
        &mut self,
        cfg: &SolveByElimConfig,
        spec: &AssumptionSpec<'_>,
        symm_cache: &mut SymmCache,
        g: u32,
    ) -> SR<Option<Goals>> {
        let lemmas = self.elab_context_lemmas(cfg, spec, symm_cache, g)?;
        for e in lemmas {
            if let Some(gs) = self.apply_single_lemma(cfg, g, e)? {
                return Ok(Some(gs));
            }
        }
        Ok(None)
    }

    /// One candidate step of `Lean.Meta.SolveByElim.applyTactics`:
    /// `withTransparency cfg.transparency (g.apply e cfg.apply)` followed by filtering out subgoals closed
    /// by `g.inferInstance`. Restores `Meta` state and returns `Ok(None)` on non-runtime failure.
    fn apply_single_lemma(&mut self, cfg: &SolveByElimConfig, g: u32, e: Expr) -> R<Option<Goals>> {
        let saved = self.m.save();
        let subgoals = match self.with_transparency(cfg.transparency, |me| {
            me.apply_core_cfg(g, e, cfg.apply, ApplySubject::Term)
        }) {
            Ok(gs) => gs,
            Err(ex) if is_runtime_or_stack(&ex) => return Err(ex),
            Err(_) => {
                self.m.restore(saved);
                return Ok(None);
            }
        };
        let mut remaining = Vec::with_capacity(subgoals.len());
        for sg in subgoals {
            if !self.try_infer_instance_goal(sg)? {
                remaining.push(sg);
            }
        }
        Ok(Some(remaining))
    }

    /// `MVarId.inferInstance` returning `true` iff `sg` was unassigned and closed by `synthInstance`.
    fn try_infer_instance_goal(&mut self, sg: u32) -> R<bool> {
        if self.m.is_assigned(sg) {
            return Ok(false);
        }
        let saved_lctx = self.m.lctx();
        let d = self.m.mdecl(sg);
        let (lctx, ty) = (d.lctx, d.ty);
        self.m.set_lctx(lctx);
        let saved = self.m.save();
        let res = self.m.synth_instance(ty);
        let closed = match res {
            Ok(Some(val)) => {
                self.m.assign(sg, val);
                Ok(true)
            }
            Ok(None) => {
                self.m.restore(saved);
                Ok(false)
            }
            Err(ex) if is_runtime_or_stack(&ex) => Err(ex),
            Err(_) => {
                self.m.restore(saved);
                Ok(false)
            }
        };
        self.m.set_lctx(saved_lctx);
        closed
    }

    /// `MVarId.constructor { newGoals := .all }` (`findAll := false`, no ambiguity warning).
    fn constructor_first_all(&mut self, g: u32) -> R<Goals> {
        let saved_lctx = self.m.lctx();
        let decl = self.m.mdecl(g);
        let (lctx, ty) = (decl.lctx, decl.ty);
        self.m.set_lctx(lctx);
        let res = (|| {
            if self.m.is_assigned(g) {
                return err("constructor: goal is already assigned");
            }
            let t = self.m.whnf(ty)?;
            let t = self.m.instantiate_mvars(t);
            let f = self.m.st_ref().app_fn(t);
            let E::Const(ind, us) = self.m.st_ref().get(f) else {
                return err("target is not an inductive datatype");
            };
            let Some(crate::env::Kind::Induct { ctors, .. }) = self.m.const_kind(ind).cloned() else {
                return err("target is not an inductive datatype");
            };
            let cfg = ApplyConfig { new_goals: ApplyNewGoals::All, ..Default::default() };
            for c in ctors {
                let saved = self.m.save();
                let e = self.m.st().cnst_l(c, us);
                match self.apply_core_cfg(g, e, cfg, ApplySubject::Term) {
                    Ok(new_goals) => return Ok(new_goals),
                    Err(ex) if is_runtime_or_stack(&ex) => return Err(ex),
                    Err(_) => self.m.restore(saved),
                }
            }
            err("no applicable constructor found")
        })();
        self.m.set_lctx(saved_lctx);
        res
    }

    /// `Lean.Meta.SolveByElim.elabContextLemmas` + `mkAssumptionSet`.
    fn elab_context_lemmas(
        &mut self,
        cfg: &SolveByElimConfig,
        spec: &AssumptionSpec<'_>,
        symm_cache: &mut SymmCache,
        g: u32,
    ) -> SR<Vec<Expr>> {
        let saved_lctx = self.m.lctx();
        let lctx = self.m.mdecl(g).lctx;
        self.m.set_lctx(lctx);
        let res = self.elab_context_lemmas_in_ctx(cfg, spec, symm_cache, lctx);
        self.m.set_lctx(saved_lctx);
        res
    }

    fn elab_context_lemmas_in_ctx(
        &mut self,
        cfg: &SolveByElimConfig,
        spec: &AssumptionSpec<'_>,
        symm_cache: &mut SymmCache,
        lctx: crate::meta::Ctx,
    ) -> SR<Vec<Expr>> {
        let include_locals = !spec.only || spec.star;
        let mut removed = Vec::new();
        let mut added = Vec::new();
        if spec.has_terms() {
            // Mirror `TermElabM.run'`: keep `pending`/`synth` isolated (no extra synthesis pass). If any user term
            // fails to elaborate or logs an error, fall back to Lean so stock's `errToSorry` error & synthetic sorry
            // behaviour is preserved verbatim.
            let saved_pending = std::mem::take(&mut self.pending);
            let saved_mvar_errors = std::mem::take(&mut self.mvar_errors);
            let saved_err = std::mem::replace(&mut self.err_to_sorry, false);
            let msg_before = self.messages.len();
            let mvar_mark = self.m.num_mvars() as u32;
            let elab_res: SR<()> = (|| {
                let mut elab_one = |t: &Syntax| -> SR<Expr> {
                    match self.elab_term(t, None, true, true) {
                        Ok(e) => {
                            if self.messages.len() > msg_before {
                                Err(SolveErr::Fallback)
                            } else {
                                Ok(e)
                            }
                        }
                        Err(ex) if is_runtime_or_stack(&ex) => Err(SolveErr::Fail(ex)),
                        Err(_) => Err(SolveErr::Fallback),
                    }
                };
                if include_locals {
                    for t in spec.remove {
                        removed.push(elab_one(t)?);
                    }
                }
                for t in spec.add {
                    added.push(elab_one(t)?);
                }
                Ok(())
            })();
            self.pending = saved_pending;
            self.mvar_errors = saved_mvar_errors;
            self.err_to_sorry = saved_err;
            self.synth.retain(|&id, _| id < mvar_mark);
            self.synth_refs.retain(|&id, _| id < mvar_mark);
            elab_res?;
        }
        let mut out = Vec::new();
        if include_locals {
            for x in self.m.ctx_fvars(lctx) {
                // `LocalDecl.isImplementationDetail`: `d.kind != .default` (excludes both `ImplDetail` and `AuxDecl`).
                if self.m.fdecl(x).kind == LocalKind::Default {
                    let fv = self.m.st().fvar(x);
                    if !removed.contains(&fv) {
                        out.push(fv);
                    }
                }
            }
            if cfg.symm {
                self.saturate_symm(symm_cache, &mut out)?;
            }
        }
        out.extend(added);
        if !spec.only {
            for name_str in ["rfl", "trivial", "congrFun", "congrArg"] {
                if let Some(e) = self.elab_default_lemma(name_str)? {
                    out.push(e);
                }
            }
        }
        Ok(out)
    }

    /// Elaborate one of the hygienic default lemmas (`rfl`, `trivial`, `congrFun`, `congrArg`) with fresh
    /// universe level metavariables and leading implicit metavariables, matching `Elab.Term.elabTerm `(c) none`.
    fn elab_default_lemma(&mut self, name_str: &str) -> R<Option<Expr>> {
        let name = self.m.n(name_str);
        if self.m.find(name).is_none() {
            return Ok(None);
        }
        let e = self.mk_const(name, &[])?;
        let mut ty = self.m.infer(e)?;
        let mut ms = Vec::new();
        let mut start = 0;
        loop {
            let E::Pi(x, bi, d, b) = self.m.st_ref().get(ty) else { break };
            if bi != BI::Implicit {
                break;
            }
            let d = self.m.st().instantiate_rev(d, &ms[start..]);
            ms.push(self.m.new_mvar_named(d, MKind::Natural, x));
            ty = b;
            if ms.len() - start >= 16 {
                ty = self.m.st().instantiate_rev(ty, &ms[start..]);
                start = ms.len();
            }
        }
        Ok(Some(if ms.is_empty() { e } else { self.m.st().apps(e, &ms) }))
    }

    /// `Lean.Meta.SolveByElim.saturateSymm` + `Lean.Expr.applySymm`.
    fn saturate_symm(&mut self, symm_cache: &mut SymmCache, hyps: &mut Vec<Expr>) -> SR<()> {
        let orig_len = hyps.len();
        let mut extra = Vec::new();
        for i in 0..orig_len {
            let hyp = hyps[i];
            if let Some(s) = self.apply_symm_expr(symm_cache, hyp)? {
                extra.push(s);
            }
        }
        hyps.extend(extra);
        Ok(())
    }

    /// `Lean.Expr.applySymm` (returning `Ok(None)` when no binary-relation `@[symm]` lemma applies,
    /// or `Err(SolveErr::Fallback)` if `symmExt` contains a key `native_key` cannot represent).
    fn apply_symm_expr(&mut self, symm_cache: &mut SymmCache, e: Expr) -> SR<Option<Expr>> {
        let tgt = self.m.infer(e)?;
        let tgt = self.m.instantiate_mvars(tgt);
        let E::App(f, _) = self.m.st_ref().get(tgt) else { return Ok(None) };
        let E::App(rel, _) = self.m.st_ref().get(f) else { return Ok(None) };
        let symm: Rc<SymmTrie> = match symm_cache {
            SymmCache::Unloaded => {
                let loaded = self.lean_meta_symm_trie()?;
                *symm_cache = SymmCache::Loaded(loaded);
                match symm_cache {
                    SymmCache::Loaded(SymmLookup::Ready(rc)) => rc.clone(),
                    SymmCache::Loaded(SymmLookup::Unsupported) => return Err(SolveErr::Fallback),
                    SymmCache::Loaded(SymmLookup::Missing) | SymmCache::Unloaded => return Ok(None),
                }
            }
            SymmCache::Loaded(SymmLookup::Ready(rc)) => rc.clone(),
            SymmCache::Loaded(SymmLookup::Unsupported) => return Err(SolveErr::Fallback),
            SymmCache::Loaded(SymmLookup::Missing) => return Ok(None),
        };
        if symm.names.is_empty() {
            return Ok(None);
        }
        let idxs = self.m.dt_get_match(&symm.trie, rel)?;
        if idxs.is_empty() {
            return Ok(None);
        }
        let saved = self.m.save();
        for idx in idxs {
            self.m.restore(saved.clone());
            let Some(&lem_name) = symm.names.get(idx as usize) else { continue };
            let lem = match self.mk_const(lem_name, &[]) {
                Ok(c) => c,
                Err(ex) if is_runtime_or_stack(&ex) => return Err(SolveErr::Fail(ex)),
                Err(_) => continue,
            };
            let lem_ty = match self.m.infer(lem) {
                Ok(t) => t,
                Err(ex) if is_runtime_or_stack(&ex) => return Err(SolveErr::Fail(ex)),
                Err(_) => continue,
            };
            let (args, _, body) = match self.with_transparency(T::Reducible, |me| {
                me.meta_telescope(lem_ty, usize::MAX)
            }) {
                Ok(t) => t,
                Err(ex) if is_runtime_or_stack(&ex) => return Err(SolveErr::Fail(ex)),
                Err(_) => continue,
            };
            let Some(&last) = args.last() else { continue };
            match self.m.is_def_eq(last, e) {
                Ok(true) => {
                    let body = self.m.instantiate_mvars(body);
                    let u = match self.m.get_level(body) {
                        Ok(u) => u,
                        Err(ex) if is_runtime_or_stack(&ex) => return Err(SolveErr::Fail(ex)),
                        Err(_) => continue,
                    };
                    let app = self.m.st().apps(lem, &args);
                    return Ok(Some(self.mk_const_app("id", &[u], &[body, app])));
                }
                Ok(false) => {}
                Err(ex) if is_runtime_or_stack(&ex) => return Err(SolveErr::Fail(ex)),
                Err(_) => {}
            }
        }
        self.m.restore(saved);
        Ok(None)
    }

    /// `Lean.MVarId.isIndependentOf`.
    fn is_independent_of(&mut self, goals: &[u32], g: u32) -> R<bool> {
        let saved_lctx = self.m.lctx();
        let d = self.m.mdecl(g);
        let (lctx, raw_ty) = (d.lctx, d.ty);
        self.m.set_lctx(lctx);
        let res = (|| {
            let t = self.m.instantiate_mvars(raw_ty);
            if self.m.st_ref().has_mvar(t) {
                return Ok(false);
            }
            let sort = self.m.infer(t)?;
            if matches!(self.m.st_ref().get(sort), E::Sort(l) if l == Level(0)) {
                return Ok(true);
            }
            if self.is_subsingleton_type(raw_ty)? {
                return Ok(true);
            }
            for &g2 in goals {
                if self.mvar_dependencies(g2).contains(&g) {
                    return Ok(false);
                }
            }
            Ok(true)
        })();
        self.m.set_lctx(saved_lctx);
        res
    }

    /// `Lean.MVarId.isSubsingleton` (caller must already be in `g`'s local context).
    fn is_subsingleton_type(&mut self, ty: Expr) -> R<bool> {
        let sub_name = self.m.n("Subsingleton");
        if self.m.find(sub_name).is_none() {
            return Ok(false);
        }
        let saved = self.m.save();
        let res = (|| {
            let u = self.m.get_level(ty)?;
            let sub_ty = self.mk_const_app("Subsingleton", &[u], &[ty]);
            Ok(self.m.synth_instance(sub_ty)?.is_some())
        })();
        self.m.restore(saved);
        match res {
            Ok(b) => Ok(b),
            Err(ex) if is_runtime_or_stack(&ex) => Err(ex),
            Err(_) => Ok(false),
        }
    }

    /// `Lean.MVarId.getMVarDependencies` (`includeDelayed := false`).
    fn mvar_dependencies(&mut self, root: u32) -> FxHashSet<u32> {
        let mut deps = FxHashSet::default();
        let mut visited = FxHashSet::default();
        let mut stack = vec![root];
        while let Some(mvar_id) = stack.pop() {
            if !visited.insert(mvar_id) {
                continue;
            }
            let d = self.m.mdecl(mvar_id);
            let (ty, lctx) = (d.ty, d.lctx);
            let mut exprs = vec![ty];
            for fv in self.m.ctx_fvars(lctx) {
                let fd = self.m.fdecl(fv);
                exprs.push(fd.ty);
                if let Some(v) = fd.val {
                    exprs.push(v);
                }
            }
            for e in exprs {
                for m in self.m.get_mvars(e) {
                    if self.m.delayed(m).is_none() {
                        deps.insert(m);
                    }
                    if !visited.contains(&m) {
                        stack.push(m);
                    }
                }
            }
            if let Some(delayed) = self.m.delayed(mvar_id) {
                let pending = delayed.pending;
                if !self.m.is_assigned(pending) && self.m.delayed(pending).is_none() {
                    deps.insert(pending);
                }
                if !visited.contains(&pending) {
                    stack.push(pending);
                }
            }
        }
        deps
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Kind, Store};
    use crate::meta::Meta;

    fn mk_elab_with_env(consts: Vec<Const>) -> Elab<Meta> {
        Elab::new(Meta::new(Store::empty(), Env::new(consts), Default::default()))
    }

    fn mk_empty_elab() -> Elab<Meta> {
        mk_elab_with_env(Vec::new())
    }

    fn push_named(el: &mut Elab<Meta>, name: &str, ty: Expr) -> Expr {
        let n = el.m.n(name);
        el.m.push_local(n, ty, None, BI::Default, false)
    }

    fn new_goal(el: &mut Elab<Meta>, ty: Expr) -> u32 {
        let mv = el.m.new_mvar(ty, MKind::SyntheticOpaque);
        el.mvar_id(mv)
    }

    fn err_text(err: SolveErr) -> String {
        let SolveErr::Fail(ex) = err else { return "<fallback>".to_string() };
        let caught = match ex.into_caught() {
            Ok(c) => c,
            Err(r) => r.report(),
        };
        match caught {
            crate::meta::Caught::Error(msg) => msg.formatted().unwrap_or_default().to_string(),
            _ => String::new(),
        }
    }

    #[test]
    fn solve_by_elim_backtracks_across_candidates() {
        let mut el = mk_empty_elab();
        let prop = el.m.st.prop();
        let one = el.m.st.lv.succ(Level(0));
        let type0 = el.m.st.sort(one);
        let a_ty = push_named(&mut el, "A", type0);
        let b_ty = push_named(&mut el, "B", prop);
        let p1_ty = el.m.st.pi(Name::ANON, BI::Default, a_ty, prop);
        let p1 = push_named(&mut el, "P1", p1_ty);
        let p2 = push_named(&mut el, "P2", p1_ty);
        // f : (x : A) → P1 x → P2 x → B
        let x0 = el.m.st.bvar(0);
        let p1_x = el.m.st.app(p1, x0);
        let x1 = el.m.st.bvar(1);
        let p2_x = el.m.st.app(p2, x1);
        let t2 = el.m.st.pi(Name::ANON, BI::Default, p2_x, b_ty);
        let t1 = el.m.st.pi(Name::ANON, BI::Default, p1_x, t2);
        let x_n = el.m.n("x");
        let f_ty = el.m.st.pi(x_n, BI::Default, a_ty, t1);
        let _f = push_named(&mut el, "f", f_ty);
        // Dead-end candidate `a1 : A`, `ha1 : P1 a1` (no `P2 a1`).
        let a1 = push_named(&mut el, "a1", a_ty);
        let p1_a1 = el.m.st.app(p1, a1);
        let _ha1 = push_named(&mut el, "ha1", p1_a1);
        // Working candidate `a2 : A`, `ha2_1 : P1 a2`, `ha2_2 : P2 a2`.
        let a2 = push_named(&mut el, "a2", a_ty);
        let p1_a2 = el.m.st.app(p1, a2);
        let p2_a2 = el.m.st.app(p2, a2);
        let _ha2_1 = push_named(&mut el, "ha2_1", p1_a2);
        let _ha2_2 = push_named(&mut el, "ha2_2", p2_a2);

        let g = new_goal(&mut el, b_ty);
        let spec = AssumptionSpec { only: false, star: false, add: &[], remove: &[] };

        // Without backtracking (`apply_rules` mode), `ha1` commits `a1` and leaves `P2 a1` unsolved.
        let mut cfg_no_bt = SolveByElimConfig::solve_by_elim_default();
        cfg_no_bt.backtracking = false;
        cfg_no_bt.exfalso = false;
        let saved = el.m.save();
        let rem = el.solve_by_elim_process(&cfg_no_bt, &spec, &[g]).unwrap();
        assert!(!rem.is_empty(), "without backtracking, dead-end branch should leave subgoals");
        el.m.restore(saved);

        // With backtracking, `solve_by_elim` rolls back `a1` and closes `g` with `a2`.
        let cfg_bt = SolveByElimConfig { exfalso: false, ..SolveByElimConfig::solve_by_elim_default() };
        let rem = el.solve_by_elim_process(&cfg_bt, &spec, &[g]).unwrap();
        assert!(rem.is_empty());
        assert!(el.m.is_assigned(g));
    }

    #[test]
    fn solve_by_elim_intro_and_constructor_discharge() {
        let mut el = mk_empty_elab();
        let prop = el.m.st.prop();
        let p = push_named(&mut el, "P", prop);
        let h_n = el.m.n("h");
        let p_to_p = el.m.st.pi(h_n, BI::Default, p, p);
        let g = new_goal(&mut el, p_to_p);
        let spec = AssumptionSpec { only: false, star: false, add: &[], remove: &[] };

        // With `intro := false`, `P → P` cannot be proved.
        let cfg_no_intro = SolveByElimConfig { intro: false, exfalso: false, ..SolveByElimConfig::solve_by_elim_default() };
        let saved = el.m.save();
        assert!(el.solve_by_elim_process(&cfg_no_intro, &spec, &[g]).is_err());
        el.m.restore(saved);

        // With `intro := true`, `intro1P` introduces `h : P` and closes the goal.
        let cfg = SolveByElimConfig { exfalso: false, ..SolveByElimConfig::solve_by_elim_default() };
        let rem = el.solve_by_elim_process(&cfg, &spec, &[g]).unwrap();
        assert!(rem.is_empty());
        assert!(el.m.is_assigned(g));
    }

    #[test]
    fn solve_by_elim_exfalso_and_apply_assumption_depth() {
        let mut st = Store::empty();
        let prop = st.prop();
        let false_n = st.names.of("False");
        let false_e = st.cnst(false_n, &[]);
        let u = st.names.of("u");
        let lu = st.lv.param(u);
        let sort_u = st.sort(lu);
        let bv1 = st.bvar(1);
        let inner = st.pi(Name::ANON, BI::Default, false_e, bv1);
        let elim_ty = st.pi(Name::ANON, BI::Implicit, sort_u, inner);
        let false_elim_n = st.names.of("False.elim");
        let consts = vec![
            Const { name: false_n, lparams: vec![], ty: prop, kind: Kind::Induct { nparams: 0, nindices: 0, ctors: vec![], all: vec![false_n], nnested: 0, is_rec: false, reflexive: false }, unsafe_: false },
            Const { name: false_elim_n, lparams: vec![u], ty: elim_ty, kind: Kind::Axiom, unsafe_: false },
        ];
        let mut el = Elab::new(Meta::new(st, Env::new(consts), Default::default()));
        let prop = el.m.st.prop();
        let p = push_named(&mut el, "P", prop);
        let q = push_named(&mut el, "Q", prop);
        let false_e = el.m.st.cnst(false_n, &[]);
        let p_to_false = el.m.st.pi(Name::ANON, BI::Default, p, false_e);
        let _h = push_named(&mut el, "h", p_to_false);
        let g = new_goal(&mut el, q);
        let spec = AssumptionSpec { only: false, star: false, add: &[], remove: &[] };

        // `apply_assumption` with `exfalso := false` fails on `Q`.
        let mut cfg = SolveByElimConfig::solve_by_elim_default();
        cfg.backtracking = false;
        cfg.max_depth = 1;
        cfg.exfalso = false;
        let saved = el.m.save();
        assert!(el.solve_by_elim_process(&cfg, &spec, &[g]).is_err());
        el.m.restore(saved);

        // `apply_assumption` with `exfalso := true` uses `False.elim` + `h` and returns `[?P]`.
        cfg.exfalso = true;
        let new_goals = el.solve_by_elim_process(&cfg, &spec, &[g]).unwrap();
        assert_eq!(new_goals.len(), 1);
        assert_eq!(el.m.mdecl(new_goals[0]).ty, p);
        assert!(el.m.is_assigned(g));
    }

    #[test]
    fn assumption_set_validation_errors_match_lean() {
        let mut el = mk_empty_elab();
        let prop = el.m.st.prop();
        let g1 = new_goal(&mut el, prop);
        let g2 = new_goal(&mut el, prop);
        let h = Syntax::ident(el.m.n("h"));
        let cfg = SolveByElimConfig::solve_by_elim_default();

        let err1 = err_text(el.solve_by_elim_process(&cfg, &AssumptionSpec { only: false, star: true, add: &[], remove: &[] }, &[g1]).err().unwrap());
        assert!(err1.contains("It doesn't make sense to use `*` without `only`."), "got: {err1}");

        let err2 = err_text(el.solve_by_elim_process(&cfg, &AssumptionSpec { only: true, star: false, add: &[], remove: &[h.clone()] }, &[g1]).err().unwrap());
        assert!(err2.contains("It doesn't make sense to remove local hypotheses when using `only` without `*`."), "got: {err2}");

        let err3 = err_text(el.solve_by_elim_process(&cfg, &AssumptionSpec { only: false, star: false, add: &[], remove: &[h] }, &[g1, g2]).err().unwrap());
        assert!(err3.contains("Removing local hypotheses is not supported when operating on multiple goals."), "got: {err3}");
    }

    #[test]
    fn mvar_dependencies_tracks_indirect_and_delayed_mvars() {
        let mut el = mk_empty_elab();
        let sort0 = el.m.st.sort(Level(0));
        let one = el.m.st.lv.succ(Level(0));
        let sort1 = el.m.st.sort(one);
        let m1 = el.m.new_mvar(sort1, MKind::Natural);
        let m1_id = el.mvar_id(m1);
        let m2 = el.m.new_mvar(m1, MKind::Natural);
        let m2_id = el.mvar_id(m2);
        let m3 = el.m.new_mvar(sort0, MKind::Natural);
        let m3_id = el.mvar_id(m3);
        let _x = push_named(&mut el, "x", m1);
        let m4 = el.m.new_mvar(sort0, MKind::SyntheticOpaque);
        let m4_id = el.mvar_id(m4);

        assert!(el.mvar_dependencies(m2_id).contains(&m1_id));
        assert!(!el.mvar_dependencies(m3_id).contains(&m1_id));
        assert!(el.mvar_dependencies(m4_id).contains(&m1_id));
        // `m1 : Type` is NOT independent of `[m1, m2]` because `m2 : m1` depends on `m1`.
        assert!(!el.is_independent_of(&[m1_id, m2_id], m1_id).unwrap());
        // `m3 : Prop` IS independent of `[m1, m2, m3]` by proof irrelevance.
        assert!(el.is_independent_of(&[m1_id, m2_id, m3_id], m3_id).unwrap());
    }

    #[test]
    fn parse_opt_config_literals_and_fallback() {
        let mut el = mk_empty_elab();
        let max_depth = Syntax::node(
            el.k.config_item,
            vec![Syntax::node(
                el.k.val_config_item,
                vec![
                    Syntax::atom("("),
                    Syntax::ident(el.m.n("maxDepth")),
                    Syntax::atom(":="),
                    Syntax::node(el.k.num, vec![Syntax::atom("12")]),
                    Syntax::atom(")"),
                ],
            )],
        );
        let no_symm = Syntax::node(
            el.k.config_item,
            vec![Syntax::node(el.k.neg_config_item, vec![Syntax::atom("-"), Syntax::ident(el.m.n("symm"))])],
        );
        let opt = Syntax::node(el.k.opt_config, vec![Syntax::node(el.k.null, vec![max_depth, no_symm.clone()])]);
        let cfg = el.parse_solve_by_elim_config(&opt, ConfigKind::SolveByElim).expect("should parse");
        assert_eq!(cfg.max_depth, 12);
        assert!(!cfg.symm);
        assert!(cfg.exfalso);

        // Unknown field falls back (`None`) so Lean produces the exact config diagnostic.
        let bad = Syntax::node(el.k.pos_config_item, vec![Syntax::atom("+"), Syntax::ident(el.m.n("intro"))]);
        let opt_bad = Syntax::node(el.k.opt_config, vec![Syntax::node(el.k.null, vec![bad])]);
        assert!(el.parse_solve_by_elim_config(&opt_bad, ConfigKind::ApplyRules).is_none());

        // `(config := { maxDepth := 3 })` after `-symm` resets `symm` back to default (`true`).
        let mk_field = |el: &mut Elab<Meta>, name: &str, rhs: Syntax| {
            let lval = Syntax::node(el.k.null, vec![Syntax::ident(el.m.n(name)), Syntax::node(el.k.null, vec![])]);
            let fdef = Syntax::node(el.k.struct_inst_field_def, vec![Syntax::atom(":="), Syntax::node(el.k.null, vec![]), rhs]);
            let opt_def = Syntax::node(el.k.null, vec![Syntax::node(el.k.null, vec![]), Syntax::node(el.k.null, vec![]), fdef]);
            Syntax::node(el.k.struct_inst_field, vec![lval, opt_def])
        };
        let num3 = Syntax::node(el.k.num, vec![Syntax::atom("3")]);
        let depth3 = mk_field(&mut el, "maxDepth", num3);
        let struct_lit = Syntax::node(
            el.k.struct_inst,
            vec![
                Syntax::atom("{"),
                Syntax::node(el.k.null, vec![]),
                Syntax::node(el.k.struct_inst_fields, vec![Syntax::node(el.k.null, vec![depth3])]),
                Syntax::node(el.k.opt_ellipsis, vec![Syntax::node(el.k.null, vec![])]),
                Syntax::node(el.k.null, vec![]),
                Syntax::atom("}"),
            ],
        );
        let cfg_item = Syntax::node(
            el.k.config_item,
            vec![Syntax::node(
                el.k.val_config_item,
                vec![
                    Syntax::atom("("),
                    Syntax::ident(el.m.n("config")),
                    Syntax::atom(":="),
                    struct_lit,
                    Syntax::atom(")"),
                ],
            )],
        );
        let opt_reset = Syntax::node(el.k.opt_config, vec![Syntax::node(el.k.null, vec![no_symm.clone(), cfg_item.clone()])]);
        let cfg_reset = el.parse_solve_by_elim_config(&opt_reset, ConfigKind::SolveByElim).expect("should parse");
        assert_eq!(cfg_reset.max_depth, 3);
        assert!(cfg_reset.symm, "(config := ...) must reset earlier -symm");
        let opt_after = Syntax::node(el.k.opt_config, vec![Syntax::node(el.k.null, vec![cfg_item, no_symm])]);
        let cfg_after = el.parse_solve_by_elim_config(&opt_after, ConfigKind::SolveByElim).expect("should parse");
        assert_eq!(cfg_after.max_depth, 3);
        assert!(!cfg_after.symm);

        // Scope-dependent bare/partial enum names fall back (`None`); `.ctor` and fully qualified names parse.
        let mk_val = |el: &mut Elab<Meta>, field: &str, val: Syntax| {
            let item = Syntax::node(
                el.k.val_config_item,
                vec![Syntax::atom("("), Syntax::ident(el.m.n(field)), Syntax::atom(":="), val, Syntax::atom(")")],
            );
            Syntax::node(el.k.opt_config, vec![Syntax::node(el.k.null, vec![Syntax::node(el.k.config_item, vec![item])])])
        };
        for bare in ["default", "all", "none", "reducible", "TransparencyMode.reducible"] {
            let v = Syntax::ident(el.m.n(bare));
            let opt_b = mk_val(&mut el, "transparency", v);
            assert!(el.parse_solve_by_elim_config(&opt_b, ConfigKind::SolveByElim).is_none(), "bare/partial {bare} must fall back");
        }
        let dot_red = Syntax::node(el.k.dot_ident, vec![Syntax::atom("."), Syntax::ident(el.m.n("reducible"))]);
        let opt_dot = mk_val(&mut el, "transparency", dot_red);
        assert_eq!(el.parse_solve_by_elim_config(&opt_dot, ConfigKind::SolveByElim).unwrap().transparency, T::Reducible);
        let fq_all = Syntax::ident(el.m.n("Lean.Meta.ApplyNewGoals.all"));
        let opt_fq = mk_val(&mut el, "newGoals", fq_all);
        assert!(matches!(
            el.parse_solve_by_elim_config(&opt_fq, ConfigKind::SolveByElim).unwrap().apply.new_goals,
            ApplyNewGoals::All
        ));
    }

    #[test]
    fn solve_by_elim_skips_impl_detail_and_aux_decl_locals() {
        let mut el = mk_empty_elab();
        let prop = el.m.st.prop();
        let p = push_named(&mut el, "P", prop);
        let aux_n = el.m.n("rec_self");
        let aux = push_named(&mut el, "rec_self", p);
        let aux_id = el.m.fvar_id(aux);
        el.m.set_local_kind(aux_id, LocalKind::AuxDecl(Some(aux_n)));
        let imp = push_named(&mut el, "impl_tmp", p);
        let imp_id = el.m.fvar_id(imp);
        el.m.set_local_kind(imp_id, LocalKind::ImplDetail);
        let g = new_goal(&mut el, p);
        let cfg = SolveByElimConfig { exfalso: false, intro: false, constructor: false, ..SolveByElimConfig::solve_by_elim_default() };
        let spec = AssumptionSpec { only: false, star: false, add: &[], remove: &[] };
        assert!(el.solve_by_elim_process(&cfg, &spec, &[g]).is_err(), "AuxDecl and ImplDetail must not be used as hypotheses");
    }
}
