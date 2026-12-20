//! Lean's `elabSimpArgs` (`Elab/Tactic/Simp.lean`): each `simp` argument elaborated into what it adds or erases
//! (`elabSimpArg`), then all of them applied in order to the call's theorems and simprocs (`SimpTheorems.addSimpEntry`,
//! `SimpTheorems.erase`), the hypotheses of `*` last. The results per argument are what the unused-argument linter and
//! `simp?` read.
use super::Elab;
use super::simp::{LocalProof, LocalThm, SimpCtx};
use super::simp_stats::{Origin, OriginId};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// Lean's `SimpKind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SimpKind {
    Simp,
    SimpAll,
    DSimp,
}

/// Lean's `SimpEntry`, as an argument adds it.
#[derive(Clone)]
pub enum SimpEntry {
    Thm(LocalThm),
    ToUnfold(Name),
}

/// Lean's `ElabSimpArgResult`: what one argument adds or erases.
#[derive(Clone)]
pub enum SimpArgResult {
    AddEntries(Vec<SimpEntry>),
    AddSimproc { name: Name, post: bool },
    AddLetToUnfold(u32),
    /// A simp set or simproc set by its attribute name (`getSimpExtension?`, `Simp.getSimprocExtension?`).
    Ext(Name),
    Erase(Origin),
    EraseSimproc(Name),
    Star,
    /// An argument whose elaboration failed and was logged, or whose term contains a synthetic `sorry`.
    None,
}

/// Ordered simproc-table operation emitted by `elabSimpArgs` (`Elab/Tactic/Simp.lean:444–471`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SimprocArg {
    Add { name: Name, post: bool },
    Erase(Name),
    Ext(Name),
}

/// Lean's `MkSimpContextResult`: the call's context and its arguments with what each gives.
pub struct MkSimpContextResult {
    pub ctx: SimpCtx,
    pub args: Vec<(Syntax, SimpArgResult)>,
}

/// Lean's `ResolveSimpIdResult`.
enum ResolveSimpId {
    None,
    Expr(Expr),
    Simproc(Name),
    Ext(Name),
}

impl<C: Core> Elab<C> {
    /// Lean's `elabSimpArgs`: the arguments `items` (`simpStar`, `simpErase`, `simpLemma` syntax) elaborated in
    /// order, a `*` enabling the erasure of hypotheses after it (`eraseLocal` from the start), then applied to `ctx`;
    /// unless `ignore_star`, a `*` adds the propositional hypotheses not erased (`applyStarArg`). The ordered simproc
    /// additions, erasures, and extension pushes are recorded in `simproc_args`.
    pub(crate) fn elab_simp_args(&mut self, ctx: &mut SimpCtx, items: &[Syntax], erase_local: bool, kind: SimpKind, ignore_star: bool,
        simproc_args: &mut Vec<SimprocArg>) -> R<Vec<(Syntax, SimpArgResult)>> {
        // `toZetaDeltaSet`: without `zetaDelta`, the let-variables given as plain arguments, which the arguments'
        // theorems are indexed through (`withTrackingZetaDeltaSet`).
        if !ctx.cfg.zeta_delta {
            let k_lemma = self.m.n("Lean.Parser.Tactic.simpLemma");
            for it in items {
                if it.kind() == k_lemma && it.arg(0).nargs() == 0 && it.arg(1).nargs() == 0
                    && let Some(n) = it.arg(2).ident_name()
                    && let Some((x, fs)) = self.resolve_local(n)
                    && fs.is_empty()
                {
                    let id = self.m.fvar_id(x);
                    if self.m.fdecl(id).val.is_some() && ctx.index_zeta_set.insert(id) {
                        ctx.zeta_delta_args.push(id);
                    }
                }
            }
        }
        let zeta = if ctx.index_zeta_set.is_empty() {
            None
        } else {
            let tracking = self.m.enter_zeta_tracking();
            let (on, _) = self.m.zeta_delta_config();
            let delta = self.m.enter_zeta_delta(on, ctx.index_zeta_set.clone());
            Some((tracking, delta))
        };
        let result = self.elab_simp_args_core(ctx, items, erase_local, kind, ignore_star, simproc_args);
        if let Some((tracking, delta)) = zeta {
            self.m.exit_zeta_delta(delta);
            self.m.exit_zeta_tracking(tracking);
        }
        result
    }

    fn elab_simp_args_core(&mut self, ctx: &mut SimpCtx, items: &[Syntax], erase_local: bool, kind: SimpKind, ignore_star: bool,
        simproc_args: &mut Vec<SimprocArg>) -> R<Vec<(Syntax, SimpArgResult)>> {
        let mut star = false;
        let mut args = Vec::with_capacity(items.len());
        for it in items {
            // `elabSimpArg`: at the argument, an error logged and the argument dropped under `recover`. Its
            // `try … catch` is `TacticM`'s, which restores the state before the handler (`tryCatchRestore`): the
            // messages the failed elaboration logged go with it. A runtime error is not caught.
            let el = erase_local || star;
            let r = self.with_ref(it, |me| {
                let (saved, lctx) = (me.save_elab(), me.m.lctx());
                match me.elab_simp_arg(ctx, it, el, kind) {
                    Ok(r) => Ok(r),
                    Err(ex) if ex.is_runtime() => Err(ex),
                    Err(ex) => {
                        me.restore_elab(&saved);
                        me.m.set_lctx(lctx);
                        if !me.tactic_recover {
                            return Err(ex);
                        }
                        me.log_exception(ex)?;
                        Ok(SimpArgResult::None)
                    }
                }
            })?;
            star = !ignore_star && (star || matches!(r, SimpArgResult::Star));
            args.push((it.clone(), r));
        }
        for (stx, arg) in &args {
            match arg {
                SimpArgResult::AddEntries(entries) => {
                    for e in entries {
                        self.apply_simp_entry(ctx, e.clone());
                    }
                }
                SimpArgResult::AddLetToUnfold(x) => {
                    ctx.add_unfold_fvar(*x, self.m.st_ref().fvar_root(*x));
                    ctx.overlay_version += 1;
                }
                &SimpArgResult::AddSimproc { name, post } => {
                    // `Simprocs.addCore` takes it out of `erased`.
                    ctx.erased_simprocs.remove(&name);
                    ctx.listed_simprocs.insert(name);
                    ctx.native_phases.insert((name, post));
                    simproc_args.push(SimprocArg::Add { name, post });
                }
                SimpArgResult::Erase(o) => {
                    // A hypothesis is erased without a check (its theorem is added later, by `*`), and so is
                    // anything under `autoUnfold`.
                    if matches!(o, Origin::Fvar(_)) || ctx.cfg.auto_unfold {
                        self.erase_core(ctx, o);
                    } else {
                        self.simp_theorems_erase(ctx, o, Some(stx))?;
                    }
                }
                &SimpArgResult::EraseSimproc(n) => {
                    ctx.erased_simprocs.insert(n);
                    simproc_args.push(SimprocArg::Erase(n));
                }
                &SimpArgResult::Ext(n) => {
                    if self.m.simp_set(n).is_some() {
                        ctx.sets.push(n);
                        self.add_set_state(ctx, n);
                    }
                    simproc_args.push(SimprocArg::Ext(n));
                }
                SimpArgResult::Star | SimpArgResult::None => {}
            }
        }
        ctx.init_used_zeta_delta.extend(ctx.zeta_delta_args.iter().copied().filter(|&x| self.m.zeta_tracked_contains(x)));
        if star {
            // `applyStarArg`: `getPropHyps`, those erased skipped.
            for x in self.local_hyps() {
                let ty = self.m.fdecl(x).ty;
                if !ctx.erased.contains(&OriginId::Fvar(x)) && self.m.is_prop(ty)? {
                    let h = self.m.st().fvar(x);
                    self.add_hyp_thm_as(ctx, h, false, false, Origin::Fvar(x), super::simp::DEFAULT_PRIO)?;
                }
            }
        }
        Ok(args)
    }

    /// Lean's `elabSimpArg`: what the argument `arg` adds or erases. A local hypothesis is erased as such only with
    /// `erase_local`.
    fn elab_simp_arg(&mut self, ctx: &SimpCtx, arg: &Syntax, erase_local: bool, kind: SimpKind) -> R<SimpArgResult> {
        let k = arg.kind();
        if k == self.m.n("Lean.Parser.Tactic.simpErase") {
            let id = arg.arg(1);
            let n = id.ident_name().unwrap_or(Name::ANON);
            // `Term.isLocalIdent?`.
            if erase_local
                && let Some((x, fs)) = self.resolve_local(n)
                && fs.is_empty()
            {
                return Ok(SimpArgResult::Erase(Origin::Fvar(self.m.fvar_id(x))));
            }
            // `observing (realizeGlobalConstNoOverloadWithInfo id)`.
            let msg_len = self.messages.len();
            match self.realize_global_const_no_overload_with_info(&id) {
                Ok(c) => {
                    return Ok(if self.is_simproc_decl(c)? { SimpArgResult::EraseSimproc(c) } else { SimpArgResult::Erase(Origin::decl(c)) });
                }
                Err(ex) if !ex.is_error() => return Err(ex),
                Err(_) => self.messages.truncate(msg_len),
            }
            let name = self.m.st_ref().names.erase_macro_scopes(n);
            if self.is_builtin_simproc_decl(name) {
                return Ok(SimpArgResult::EraseSimproc(name));
            }
            // `throwUnknownConstantAt id name`.
            return self.with_ref(&id, |me| Err(crate::meta::Ex::error(me.unknown_constant(name))));
        }
        if k == self.m.n("Lean.Parser.Tactic.simpLemma") {
            let post = arg.arg(0).nargs() == 0 || arg.arg(0).arg(0).kind() == self.m.n("Lean.Parser.Tactic.simpPost");
            let inv = arg.arg(1).nargs() > 0;
            let term = arg.arg(2);
            return match self.resolve_simp_id_theorem(&term)? {
                ResolveSimpId::Expr(e) => {
                    let id = self.simp_arg_id();
                    self.elab_decl_to_unfold_or_theorem(ctx, Origin::Stx { id, stx: arg.clone() }, e, post, inv, kind)
                }
                ResolveSimpId::Simproc(name) => {
                    if inv {
                        return self.with_ref(&arg.arg(1), |me| {
                            me.throw_msg(crate::md!["Invalid `←` modifier: `", crate::meta::msg_data::MsgData::ConstName(name), "` is a simproc"])
                        });
                    }
                    Ok(SimpArgResult::AddSimproc { name, post })
                }
                ResolveSimpId::Ext(n) => {
                    if inv {
                        return self.with_ref(&arg.arg(1), |me| {
                            me.throw_msg(crate::md!["Invalid `←` modifier: Cannot be used on a simp extension"])
                        });
                    }
                    Ok(SimpArgResult::Ext(n))
                }
                ResolveSimpId::None => {
                    let id = self.simp_arg_id();
                    self.elab_simp_theorem(ctx, Origin::Stx { id, stx: arg.clone() }, &term, post, inv)
                }
            };
        }
        if k == self.m.n("Lean.Parser.Tactic.simpStar") {
            return Ok(SimpArgResult::Star);
        }
        err("unexpected syntax")
    }

    /// The identifier of a term argument's origin (`mkFreshId`).
    fn simp_arg_id(&mut self) -> Name {
        self.macro_scoped("_simp_arg")
    }

    /// Lean's `resolveSimpIdTheorem?`: an identifier as a local or constant, a simproc, a builtin simproc or a simp
    /// or simproc set; another term as a function alias `(· op ·)`.
    fn resolve_simp_id_theorem(&mut self, term: &Syntax) -> R<ResolveSimpId> {
        let Some(n) = term.ident_name() else {
            return Ok(match self.cdot_function_alias(term) {
                Some(c) => {
                    let c = self.const_fresh(c);
                    ResolveSimpId::Expr(c)
                }
                None => ResolveSimpId::None,
            });
        };
        // `Term.resolveId?`: a local variable, else exactly one constant without fields.
        if let Some((x, fs)) = self.resolve_local(n)
            && fs.is_empty()
        {
            self.add_term_info(term, x, None, None, super::info_tree::Elaborator::Anonymous, false);
            return Ok(ResolveSimpId::Expr(x));
        }
        let plain = self.m.st_ref().names.erase_macro_scopes(n);
        match self.resolve_name(n, term.pre(), &[]) {
            Ok(cs) if cs.len() == 1 && cs[0].1.is_empty() => {
                let e = cs[0].0;
                self.add_term_info(term, e, None, None, super::info_tree::Elaborator::Anonymous, false);
                if let Some(c) = self.m.st_ref().const_name(e) {
                    if self.is_simproc_decl(c)? {
                        self.check_term_deprecation(term, e, None, crate::elab::lean_meta::DeprecationHint::Ident)?;
                        return Ok(ResolveSimpId::Simproc(c));
                    }
                    // Lean 4.37 `resolveSimpIdTheorem?`: unfolding a definition by name does not emit a deprecation warning.
                    if !matches!(self.m.find(c).map(|ci| &ci.kind), Some(crate::env::Kind::Def { .. })) {
                        self.check_term_deprecation(term, e, None, crate::elab::lean_meta::DeprecationHint::Ident)?;
                    }
                } else {
                    self.check_term_deprecation(term, e, None, crate::elab::lean_meta::DeprecationHint::Ident)?;
                }
                return Ok(ResolveSimpId::Expr(e));
            }
            // Several constants: `resolveId?` throws, and the name is tried as a simp set (`resolveExt`).
            Ok(cs) if cs.len() > 1 => {}
            // No constant (`resolveId?` gives `none`, which the native resolution reports as an error): a builtin
            // simproc by the name, else a simp set.
            _ => {
                if self.is_simproc_decl(plain)? {
                    return Ok(ResolveSimpId::Simproc(plain));
                }
            }
        }
        // `resolveExt`: `getSimpExtension?` records the simp set's extension as a `meta` dependency.
        if let Some(ext) = self.lean_simp_extension_name(plain)? {
            self.record_extra_mod_use_from_decl(ext, true)?;
        }
        if self.m.simp_set(plain).is_some() || self.lean_meta_simp_ext_registered(plain)? {
            return Ok(ResolveSimpId::Ext(plain));
        }
        Ok(ResolveSimpId::None)
    }

    /// Lean's `Simp.isBuiltinSimproc`: a builtin simproc declaration.
    pub(super) fn is_builtin_simproc_decl(&mut self, c: Name) -> bool {
        super::method_specs::BUILTIN_SIMPROC_DECLS.contains(&self.m.st_ref().names.display(c).as_str())
            || self.lean_builtin_simproc(c)
    }

    /// Lean's `Simp.isSimproc`: a simproc declaration, native or Lean's, builtin ones included.
    pub(super) fn is_simproc_decl(&mut self, c: Name) -> R<bool> {
        let builtin = super::method_specs::BUILTIN_SIMPROC_DECLS.contains(&self.m.st_ref().names.display(c).as_str());
        Ok(self.is_simproc(c) || builtin || self.lean_meta_is_simproc(c)?)
    }

    /// Lean's `elabDeclToUnfoldOrTheorem`.
    fn elab_decl_to_unfold_or_theorem(&mut self, ctx: &SimpCtx, origin: Origin, e: Expr, post: bool, inv: bool, kind: SimpKind) -> R<SimpArgResult> {
        match self.m.st_ref().get(e) {
            E::Const(c, _) => {
                let ty = self.m.find(c).expect("a resolved constant").ty;
                if self.m.is_prop(ty)? {
                    let thms = self.mk_simp_theorems_from_const(c, post, inv, super::simp::DEFAULT_PRIO)?;
                    return Ok(SimpArgResult::AddEntries(thms.into_iter().map(SimpEntry::Thm).collect()));
                }
                if inv {
                    let n = self.m.st_ref().names.display(c);
                    return err(format!("Invalid `←` modifier: `{n}` is a declaration name to be unfolded\n\nHint: The simplifier cannot \"refold\" definitions by name. Use `rw` for this instead,\nor use the `←` simp modifier with an equational lemma for `{n}`."));
                }
                if kind == SimpKind::DSimp {
                    return Ok(SimpArgResult::AddEntries(vec![SimpEntry::ToUnfold(c)]));
                }
                Ok(SimpArgResult::AddEntries(self.mk_simp_entry_of_decl_to_unfold(c)?))
            }
            E::FVar(x) => {
                let (ty, has_value) = {
                    let d = self.m.fdecl(x);
                    (d.ty, d.val.is_some())
                };
                if self.m.is_prop(ty)? {
                    let ps = self.m.st().lv.list(&[]);
                    let thms = self.mk_simp_theorems_from_expr(ctx, origin, e, ps, post, inv, super::simp::DEFAULT_PRIO)?;
                    return Ok(SimpArgResult::AddEntries(thms.into_iter().map(SimpEntry::Thm).collect()));
                }
                if !has_value {
                    return self.throw_msg(crate::md!["Invalid argument: Variable `", e, "` is not a proposition or let-declaration"]);
                }
                if inv {
                    return self.throw_msg(crate::md![
                        "Invalid `←` modifier: `", e, "` is a let-declaration name to be unfolded",
                        crate::meta::msg_data::MsgData::note("The simplifier cannot \"refold\" local declarations by name"),
                    ]);
                }
                Ok(SimpArgResult::AddLetToUnfold(x))
            }
            _ => {
                let ps = self.m.st().lv.list(&[]);
                let thms = self.mk_simp_theorems_from_expr(ctx, origin, e, ps, post, inv, super::simp::DEFAULT_PRIO)?;
                Ok(SimpArgResult::AddEntries(thms.into_iter().map(SimpEntry::Thm).collect()))
            }
        }
    }

    /// Lean's `mkSimpEntryOfDeclToUnfold`: a projection or reducible declaration unfolded; else a definition's
    /// equation theorems (`getEqnsFor?`), more specific ones first, all below the default priority, the definition
    /// unfolded too when it has smart unfolding or is not recursive; else the declaration unfolded.
    fn mk_simp_entry_of_decl_to_unfold(&mut self, c: Name) -> R<Vec<SimpEntry>> {
        let is_def = matches!(self.m.find(c).map(|ci| &ci.kind), Some(crate::env::Kind::Def { .. }));
        if !is_def && self.original_kind_is_def(c) {
            return err(format!("Invalid simp theorem `{}`: Expected a definition with an exposed body", self.m.st_ref().names.display(c)));
        }
        // `Simp.ignoreEquations`.
        if self.m.info().projections.contains_key(&c) || self.m.info().red(c) == crate::info::Red::Reducible {
            return Ok(vec![SimpEntry::ToUnfold(c)]);
        }
        let Some(eqns) = self.eqns_for(c)? else { return Ok(vec![SimpEntry::ToUnfold(c)]) };
        let mut entries = Vec::new();
        let n = eqns.len();
        for (i, &eqn) in eqns.iter().enumerate() {
            let prio = if n > 100 { if i + 1 == n { 0 } else { 1 } } else { 100 - i as u32 };
            for thm in self.mk_simp_theorems_from_const(eqn, true, false, prio)? {
                entries.push(SimpEntry::Thm(thm));
            }
        }
        // `Simp.unfoldEvenWithEqns`.
        let sunfold = self.m.st().names.str(c, "_sunfold");
        if self.m.find(sunfold).is_some() || !self.is_recursive_definition(c) {
            entries.push(SimpEntry::ToUnfold(c));
        }
        Ok(entries)
    }

    /// Lean's `elabSimpLocals`: current-file definitions, apart from internal details
    /// and instance-reducible definitions.
    pub(super) fn add_simp_locals(&mut self, ctx: &mut SimpCtx, dsimp: bool) {
        use crate::name::Part;
        let env = self.m.env();
        let names = &self.m.st_ref().names;
        let mut seen = rustc_hash::FxHashSet::default();
        let candidates: Vec<_> = env.since(self.m.st_ref(), env.imported_len()).filter_map(|c| {
            let n = c.name;
            if !matches!(c.kind, crate::env::Kind::Def { .. }) || self.m.module_of(n).is_some()
                || self.m.info().red(n) == crate::info::Red::InstanceReducible
            {
                return None;
            }
            if !names.is_private(n) {
                let parts = names.parts(n);
                if parts.iter().any(|part| match *part {
                    Part::Num(_) => true,
                    Part::Str(s) => names.sym_str(s).starts_with('_'),
                }) || names.last_str(n).is_some_and(|s| {
                    ["eq_", "match_", "proof_", "omega_"].iter().any(|prefix| {
                        s.strip_prefix(*prefix).is_some_and(|suffix| suffix.bytes().all(|c| c.is_ascii_digit() || c == b'_'))
                    })
                }) {
                    return None;
                }
            }
            (self.m.find(n).is_some_and(|live| std::ptr::eq(c, live)) && seen.insert(n)).then_some(n)
        }).collect();
        for c in candidates {
            if dsimp {
                ctx.unfold.insert(c);
                ctx.overlay_version += 1;
            } else if let Ok(entries) = self.mk_simp_entry_of_decl_to_unfold(c) {
                for entry in entries {
                    self.apply_simp_entry(ctx, entry);
                }
            }
        }
    }

    /// Lean's `getOriginalConstKind? env c == some .defn`: a definition, though the environment may show it as an
    /// axiom (its body not exposed).
    fn original_kind_is_def(&mut self, c: Name) -> bool {
        let is_def = |k: &crate::env::Kind| matches!(k, crate::env::Kind::Def { .. });
        match self.m.find(c).map(|ci| ci.kind.clone()) {
            Some(crate::env::Kind::Axiom) => self.m.env_get(c).is_some_and(|o| is_def(&o.kind)),
            Some(k) => is_def(&k),
            None => false,
        }
    }

    /// Lean's `elabSimpTheorem`: the term elaborated (tactic blocks run, stuck instances left), its metavariables
    /// abstracted; `None` when it contains a synthetic `sorry`.
    fn elab_simp_theorem(&mut self, ctx: &SimpCtx, origin: Origin, term: &Syntax, post: bool, inv: bool) -> R<SimpArgResult> {
        let e = self.with_synthesize_stuck_tc(super::Postpone::No, true, |el| el.elab_term(term, None, true, true))?;
        let e = self.m.instantiate_mvars(e);
        if self.has_synthetic_sorry(e) {
            return Ok(SimpArgResult::None);
        }
        let e = self.expr_eta(e);
        let (e, ps) = self.abstract_term_mvars(e)?;
        let thms = self.mk_simp_theorems_from_expr(ctx, origin, e, ps, post, inv, super::simp::DEFAULT_PRIO)?;
        Ok(SimpArgResult::AddEntries(thms.into_iter().map(SimpEntry::Thm).collect()))
    }

    /// `uneraseSimpEntry` then `addSimpEntry`: a theorem no longer erased, added (`addSimpTheorem`, its converse
    /// erased if present: `eraseFwdIfBwd`); a declaration to unfold.
    /// Lean's `BEq SimpTheorem`: two local simp theorems match when their proof terms are equal (`Expr.eqv`).
    fn local_proof_eq(&self, a: LocalProof, b: LocalProof) -> bool {
        match (a, b) {
            (LocalProof::Const(x), LocalProof::Const(y)) => x == y,
            (LocalProof::ConstPre(x, i, r), LocalProof::ConstPre(y, j, s)) => x == y && i == j && r == s,
            (LocalProof::Eqn1(x), LocalProof::Eqn1(y)) => x == y,
            (LocalProof::Term(x, _), LocalProof::Term(y, _)) => self.m.st_ref().expr_eqv(x, y),
            _ => false,
        }
    }

    pub(crate) fn apply_simp_entry(&mut self, ctx: &mut SimpCtx, e: SimpEntry) {
        ctx.overlay_version += 1;
        match e {
            SimpEntry::Thm(thm) => {
                self.note_added_origin(ctx, &thm.origin);
                // Lean's `DiscrTree.insertVal` replaces the first equal proof in this leaf, preserving order.
                // A contextual scope appends its own entries so that popping it restores the outer origins.
                let trie = if thm.post { &mut ctx.local_post } else { &mut ctx.local_pre };
                let slot = trie.edit_leaf(&thm.keys, |leaf| {
                    for &index in leaf.iter() {
                        let i = index as usize;
                        if i >= ctx.local_scope_start && self.local_proof_eq(ctx.local[i].proof, thm.proof) {
                            return Some(i);
                        }
                    }
                    leaf.push(ctx.local.len() as u32);
                    None
                });
                if let Some(i) = slot {
                    // Lean 4.37's `DiscrTree.insertAux` forces a `.suffix` path into `.chain`/`.node`
                    // before `insertVal` replaces an equal entry in place.
                    trie.mark_forced(&thm.keys);
                    ctx.local[i] = thm;
                } else {
                    ctx.local.push(thm);
                }
            }
            SimpEntry::ToUnfold(n) => {
                ctx.unfold.insert(n);
            }
        }
    }

    /// What adding a theorem of origin `o` does besides indexing it: no longer erased (`uneraseSimpEntry`), its
    /// converse erased if present, the forward theorem of a `←` one and the `←` theorem of a forward one
    /// (`eraseFwdIfBwd`, by `Origin.converse`), a lemma of the set (`lemmaNames`).
    pub(crate) fn note_added_origin(&mut self, ctx: &mut SimpCtx, o: &Origin) {
        let id = o.id();
        ctx.erased.remove(&id);
        ctx.overlay_version += 1;
        if let Some(c) = o.converse()
            && self.is_lemma(ctx, &c)
        {
            self.erase_core(ctx, &c);
        }
        ctx.lemma_names.insert(id);
    }

    /// `SimpTheorems.isLemma`: a theorem of the call's first theorem set, its base simp set's or added, not erased.
    pub(crate) fn is_lemma(&self, ctx: &SimpCtx, o: &Origin) -> bool {
        let id = o.id();
        if ctx.erased.contains(&id) {
            return false;
        }
        if ctx.lemma_names.contains(&id) {
            return true;
        }
        match (o, ctx.base_set()) {
            (&Origin::Decl { name, inv, .. }, Some(set)) => self.with_simp_scope(|scope| self.m.simp_set(set).is_some_and(|s| s.has_lemma(name, inv, scope))),
            _ => false,
        }
    }

    /// `SimpTheorems.eraseCore`: the origin erased (and no longer a lemma); a declaration no longer unfolded, and the
    /// equation theorems the base set unfolds it by erased too.
    pub(crate) fn erase_core(&mut self, ctx: &mut SimpCtx, o: &Origin) {
        let id = o.id();
        ctx.erased.insert(id);
        ctx.overlay_version += 1;
        ctx.lemma_names.remove(&id);
        if let Origin::Decl { name, .. } = *o {
            ctx.unfold.remove(&name);
            let eqns = self.with_simp_scope(|scope| {
                self.m.simp_set(ctx.base_set()?)?.unfold_thms(name, scope).map(<[Name]>::to_vec)
            });
            for eqn in eqns.unwrap_or_default() {
                self.erase_core(ctx, &Origin::Decl { name: eqn, post: true, inv: false });
            }
        }
    }

    /// `SimpTheorems.erase`: a lemma, declaration to unfold or definition with equation theorems erased, else its
    /// converse (`attribute [-simp] foo` undoes `attribute [simp ←] foo`), else nothing, with Lean's warning at `warn`.
    pub(crate) fn simp_theorems_erase(&mut self, ctx: &mut SimpCtx, o: &Origin, warn: Option<&Syntax>) -> R<()> {
        let known = self.is_lemma(ctx, o) || match *o {
            Origin::Decl { name, .. } => ctx.unfold.contains(&name)
                || self.with_simp_scope(|scope| ctx.base_set().and_then(|s| self.m.simp_set(s)?.unfold_thms(name, scope)).is_some()),
            _ => false,
        };
        if known {
            self.erase_core(ctx, o);
            return Ok(());
        }
        if let Some(c) = o.converse()
            && self.is_lemma(ctx, &c)
        {
            self.erase_core(ctx, &c);
            return Ok(());
        }
        if let Some(r) = warn {
            let key = match *o {
                Origin::Decl { name, .. } | Origin::Stx { id: name, .. } | Origin::Other(name) => self.m.st_ref().names.display(name),
                Origin::Fvar(x) => self.m.st_ref().names.display(self.m.local_name(self.m.lctx(), x)),
            };
            self.log_at(r, super::log::Severity::Warning, format!("`{key}` does not have the `[simp]` attribute").into())?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::{Meta, discr::{Key, TrieRead}}};

    #[test]
    fn local_simp_replaces_equal_proofs_only_in_the_current_leaf_phase_and_scope() {
        let mut el = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
        let mut ctx = SimpCtx::new(Vec::new(), Default::default());
        let mut add = |ctx: &mut SimpCtx, key: Key, post: bool, proof: u32, origin: u32| {
            el.apply_simp_entry(ctx, SimpEntry::Thm(LocalThm {
                proof: LocalProof::Const(Name(proof)), post, perm: false, rfl: false, backward_rfl: false,
                origin: Origin::Fvar(origin), keys: vec![key], prio: 1000,
            }));
        };
        add(&mut ctx, Key::Star, true, 1, 10);
        add(&mut ctx, Key::Star, true, 2, 20);
        add(&mut ctx, Key::Other, true, 1, 30);
        add(&mut ctx, Key::Star, false, 1, 40);
        add(&mut ctx, Key::Star, true, 1, 11);
        ctx.local_scope_start = ctx.local.len();
        add(&mut ctx, Key::Star, true, 1, 50);
        add(&mut ctx, Key::Star, true, 1, 51);
        let origins: Vec<_> = ctx.local.iter().map(|t| t.origin.id()).collect();
        assert_eq!(origins, [11, 20, 30, 40, 51].map(OriginId::Fvar));
        assert_eq!(ctx.local_post.vals(ctx.local_post.star(0).unwrap()), &[0, 1, 4]);
        assert_eq!(ctx.local_pre.vals(ctx.local_pre.star(0).unwrap()), &[3]);
        assert_eq!(ctx.local_post.vals(ctx.local_post.child(0, Key::Other).unwrap()), &[2]);
    }

    #[test]
    fn duplicate_local_simp_proof_forces_wildcard_reduction() {
        let mut st = Store::empty();
        let u1 = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(u1);
        let nat_n = st.names.of("Nat");
        let f_n = st.names.of("f");
        let g_n = st.names.of("g");
        let h_n = st.names.of("h");
        let x_n = st.names.of("x");
        let y_n = st.names.of("y");
        let nat_ty = st.cnst(nat_n, &[]);
        let inner = st.pi(y_n, crate::expr::BI::Default, nat_ty, nat_ty);
        let f_ty = st.pi(x_n, crate::expr::BI::Default, nat_ty, inner);
        let axiom = |name, ty| crate::env::Const { name, lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false };
        let env = Env::new(vec![
            axiom(nat_n, type0),
            axiom(f_n, f_ty),
            axiom(g_n, nat_ty),
            axiom(h_n, nat_ty),
        ]);
        let mut el = Elab::new(Meta::new(st, env, Default::default()));
        let nat_ty = el.m.st.cnst(nat_n, &[]);
        let f_c = el.m.st.cnst(f_n, &[]);
        let g_c = el.m.st.cnst(g_n, &[]);
        let h_c = el.m.st.cnst(h_n, &[]);
        let s_n = el.m.st.names.of("s");
        let s_e = el.m.push_local(s_n, nat_ty, Some(h_c), crate::expr::BI::Default, false);
        let s_id = el.m.fvar_id(s_e);
        let term = el.m.st.apps(f_c, &[s_e, g_c]);

        let mut ctx = SimpCtx::new(Vec::new(), Default::default());
        let keys = vec![Key::Const(f_n, 2), Key::Star, Key::Star];
        let mk_entry = |origin: u32| SimpEntry::Thm(LocalThm {
            proof: LocalProof::Const(Name(1)), post: true, perm: false, rfl: false, backward_rfl: false,
            origin: Origin::Fvar(origin), keys: keys.clone(), prio: 1000,
        });

        // First insertion: single-value `.suffix`, skips reducing `s`.
        el.apply_simp_entry(&mut ctx, mk_entry(10));
        let mut zset = rustc_hash::FxHashSet::default();
        zset.insert(s_id);
        let (res, used) = el.m.with_zeta_delta(false, zset.clone(), |m| {
            m.with_zeta_delta_tracking(|m| m.dt_get_match(&ctx.local_post, term))
        });
        assert_eq!(res.unwrap(), vec![0]);
        assert!(!used.contains(&s_id));

        // Second insertion of the same proof replaces the single slot in place, forcing the path out of `.suffix`.
        el.apply_simp_entry(&mut ctx, mk_entry(11));
        assert_eq!(ctx.local.len(), 1);
        let (res, used) = el.m.with_zeta_delta(false, zset.clone(), |m| {
            m.with_zeta_delta_tracking(|m| m.dt_get_match(&ctx.local_post, term))
        });
        assert_eq!(res.unwrap(), vec![0]);
        assert!(used.contains(&s_id), "forced single-slot leaf must reduce star argument");

        // Same behavior through SimpMatchTree.
        let tree = crate::meta::discr::SimpMatchTree {
            mapped: None, added: None, local: Some(&ctx.local_post), post: true, active: &[], scope_hash: 0,
        };
        let (res, used) = el.m.with_zeta_delta(false, zset, |m| {
            m.with_zeta_delta_tracking(|m| m.dt_get_match_with_extra(&tree, term))
        });
        assert_eq!(res.unwrap().len(), 1);
        assert!(used.contains(&s_id), "SimpMatchTree must honor forced local leaf");
    }
}
