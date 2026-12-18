//! Lean's `Meta/Match/Rewrite`: rewriting an `if` by its condition (`rwIfWith`) and a matcher application by the
//! congruence equation of one alternative (`rwMatcher`), with proofs. Functional induction uses them on the goals
//! of the cases it splits into.
use super::super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{MKind, R};
use crate::name::Name;

/// A rewrite of `e`: the new expression and the proof `e = expr`, `None` when nothing changed or the change is
/// definitional (Lean's `Simp.Result`).
pub struct Rewrite {
    pub expr: Expr,
    pub proof: Option<Expr>,
}

impl<C: Core> Elab<C> {
    /// Lean's `rwIfWith`: `ite c t f` (`dite`, `cond`) rewritten to the branch the hypothesis `hc` selects.
    pub(in crate::elab) fn rw_if_with(&mut self, hc: Expr, e: Expr) -> R<Rewrite> {
        let (f, args) = self.m.st_ref().app_args(e);
        let Some(E::Const(n, us)) = Some(self.m.st_ref().get(f)) else { return Ok(Rewrite { expr: e, proof: None }) };
        let us: Vec<crate::level::Level> = self.m.st_ref().lv.list_get(us).to_vec();
        let name = self.m.st_ref().names.display(n);
        let hct = self.m.infer(hc)?;
        match name.as_str() {
            "ite" | "dite" if args.len() == 5 => {
                let (alpha, c, h, t, fe) = (args[0], args[1], args[2], args[3], args[4]);
                let dep = name == "dite";
                if self.m.is_def_eq(c, hct)? {
                    let expr = if dep { self.m.st().beta(t, &[hc]) } else { t };
                    let thm = if dep { "dite_eq_left" } else { "ite_eq_left" };
                    let proof = self.mk_const_app(thm, &us, &[c, h, hc, alpha, t, fe]);
                    return Ok(Rewrite { expr, proof: Some(proof) });
                }
                let not_c = self.mk_const_app("Not", &[], &[c]);
                if self.m.is_def_eq(not_c, hct)? {
                    let expr = if dep { self.m.st().beta(fe, &[hc]) } else { fe };
                    let thm = if dep { "dite_eq_right" } else { "ite_eq_right" };
                    let proof = self.mk_const_app(thm, &us, &[c, h, hc, alpha, t, fe]);
                    return Ok(Rewrite { expr, proof: Some(proof) });
                }
            }
            "cond" if args.len() == 4 => {
                let (alpha, c, t, fe) = (args[0], args[1], args[2], args[3]);
                for (lit, thm, branch) in [("Bool.true", "Bool.cond_pos", t), ("Bool.false", "Bool.cond_neg", fe)] {
                    let b = self.mk_const_app(lit, &[], &[]);
                    let eq = self.mk_eq(c, b)?;
                    if self.m.is_def_eq(hct, eq)? {
                        let proof = self.mk_const_app(thm, &us, &[alpha, c, t, fe, hc]);
                        return Ok(Rewrite { expr: branch, proof: Some(proof) });
                    }
                }
            }
            _ => {}
        }
        Ok(Rewrite { expr: e, proof: None })
    }

    /// Lean's `rwMatcher`: the matcher application `e`, its discriminants substituted for alternative `alt_idx`'s
    /// patterns, rewritten to that alternative by its congruence equation, the equation's hypotheses discharged by
    /// assumption or reflexivity; `PSigma.casesOn` and `PSum.casesOn` reduced. Unchanged when it does not apply.
    pub(in crate::elab) fn rw_matcher(&mut self, alt_idx: usize, e: Expr) -> R<Rewrite> {
        let head = self.m.st_ref().const_name(self.m.st_ref().app_fn(e)).map(|n| self.m.st_ref().names.display(n));
        if matches!(head.as_deref(), Some("PSum.casesOn" | "PSigma.casesOn")) {
            let mut e = e;
            loop {
                if let Some(r) = self.m.reduce_rec_matcher(e)? {
                    e = self.m.st().head_beta(r);
                    continue;
                }
                let e2 = self.m.st().head_beta(e);
                if e2 == e {
                    break;
                }
                e = e2;
            }
            return Ok(Rewrite { expr: e, proof: None });
        }
        let Some(ma) = self.match_matcher_app(e, false) else { return Ok(Rewrite { expr: e, proof: None }) };
        let eqns = self.match_congr_eqns(ma.matcher_name)?;
        let Some(&thm) = eqns.get(alt_idx) else { return Ok(Rewrite { expr: e, proof: None }) };
        let s = self.m.save();
        match self.rw_matcher_core(thm, &ma, e) {
            Ok(Some(r)) => Ok(r),
            _ => {
                self.m.restore(s);
                Ok(Rewrite { expr: e, proof: None })
            }
        }
    }

    fn rw_matcher_core(&mut self, thm: crate::name::Name, ma: &super::matcher_app::MatcherApp, e: Expr) -> R<Option<Rewrite>> {
        let (_, args) = self.m.st_ref().app_args(e);
        let c = self.m.st().cnst(thm, &ma.matcher_levels);
        let eq_proof = self.m.st().apps(c, &args);
        // `forallMetaTelescope`.
        let mut ty = self.m.infer(eq_proof)?;
        let mut hyps = Vec::new();
        loop {
            let t = self.m.whnf_forall(ty)?;
            let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { break };
            let mv = self.m.new_mvar(d, MKind::Natural);
            hyps.push(mv);
            ty = self.m.st().instantiate1(b, mv);
        }
        let proof = self.m.st().apps(eq_proof, &hyps);
        let heq = self.m.n("HEq");
        let (f, targs) = self.m.st_ref().app_args(ty);
        let (is_heq, lhs, rhs) = match self.m.st_ref().const_name(f) {
            Some(n) if n == heq && targs.len() == 4 => (true, targs[1], targs[3]),
            _ => match self.match_eq(ty)? {
                Some((_, l, r)) => (false, l, r),
                None => return Ok(None),
            },
        };
        if !self.m.is_def_eq(e, lhs)? {
            return Ok(None);
        }
        for &h in &hyps {
            let id = self.mvar_id(h);
            if self.m.is_assigned(id) {
                continue;
            }
            let ht = self.m.instantiate_mvars(self.m.mdecl(id).ty);
            let ok = if self.is_eqn_thm_hypothesis(ht)? {
                self.assumption_for(id, ht)?
            } else if self.match_eq(ht)?.is_some() {
                self.assumption_for(id, ht)? || self.refl_for(id, ht)?
            } else if self.m.st_ref().const_name(self.m.st_ref().app_fn(ht)) == Some(heq) {
                self.assumption_for(id, ht)? || self.refl_for(id, ht)? || self.heq_of_eq_assumption_for(id, ht)?
            } else {
                true
            };
            if !ok {
                return Ok(None);
            }
        }
        if hyps.iter().any(|&h| !self.m.is_assigned(self.mvar_id(h))) {
            return Ok(None);
        }
        let rhs = self.m.instantiate_mvars(rhs);
        let proof = self.m.instantiate_mvars(proof);
        let proof = if is_heq {
            let proof_type = self.m.infer(proof)?;
            let (head, args) = self.m.st_ref().app_args(proof_type);
            let [alpha, lhs, beta, rhs] = *args.as_slice() else { return Ok(None) };
            // `mkEqOfHEq` requires the types on both sides to be definitionally equal.
            if self.m.st_ref().const_name(head) != Some(heq) || !self.m.is_def_eq(alpha, beta)? {
                return Ok(None);
            }
            let u = self.m.get_level(alpha)?;
            self.mk_const_app("eq_of_heq", &[u], &[alpha, lhs, rhs, proof])
        } else {
            proof
        };
        Ok(Some(Rewrite { expr: rhs, proof: Some(proof) }))
    }

    /// Lean's `Simp.isEqnThmHypothesis`: `∀ xs, eqs → False`, every binder an equation or depended on.
    pub(in crate::elab) fn is_eqn_thm_hypothesis(&mut self, t: Expr) -> R<bool> {
        if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
            return Ok(false);
        }
        let heq = self.m.n("HEq");
        let fls = self.m.n("False");
        let mut x = t;
        loop {
            match self.m.st_ref().get(x) {
                E::Pi(_, _, d, b) => {
                    // `d.isEq || d.isHEq`: the application itself, not reduced.
                    let (f, args) = self.m.st_ref().app_args(d);
                    let is_eq = (args.len() == 3 && self.m.st_ref().is_const_of(f, self.m.k().eq))
                        || (args.len() == 4 && self.m.st_ref().is_const_of(f, heq));
                    if !(is_eq || self.m.st_ref().has_loose_bvar(b, 0)) {
                        return Ok(false);
                    }
                    x = b;
                }
                // `Expr.isFalse`: the annotations cleaned up.
                _ => { let x = self.cleanup_annotations(x); return Ok(self.m.st_ref().const_name(x) == Some(fls)) }
            }
        }
    }

    /// `MVarId.assumption`: a local of the type assigned to the goal `g`.
    fn assumption_for(&mut self, g: u32, t: Expr) -> R<bool> {
        let lctx = self.m.mdecl(g).lctx;
        for x in self.m.ctx_fvars(lctx).into_iter().rev() {
            let xt = self.m.fdecl(x).ty;
            if self.m.is_def_eq(xt, t)? {
                let xe = self.m.st().fvar(x);
                self.m.assign(g, xe);
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `MVarId.refl` and `MVarId.hrefl`: the goal `a = b` (`a ≍ b`) closed by reflexivity when its sides are
    /// definitionally equal.
    fn refl_for(&mut self, g: u32, t: Expr) -> R<bool> {
        let (f, args) = self.m.st_ref().app_args(t);
        let heq = self.m.n("HEq");
        let (alpha, a, b, is_heq) = match self.m.st_ref().const_name(f) {
            Some(n) if n == heq && args.len() == 4 => {
                // `MVarId.hrefl`: `apply HEq.refl`, which unifies `HEq α a α a` with the target, so the types are
                // compared as implicit arguments (`isDefEqArgs`' transparency bump), and then `a` with `b`.
                let u = self.m.get_level(args[0])?;
                let refl_ty = self.mk_const_app("HEq", &[u], &[args[0], args[1], args[0], args[1]]);
                if !self.m.is_def_eq(refl_ty, t)? {
                    return Ok(false);
                }
                let p = self.mk_const_app("HEq.refl", &[u], &[args[0], args[1]]);
                self.m.assign(g, p);
                return Ok(true);
            }
            _ => match self.match_eq(t)? {
                Some((alpha, a, b)) => (alpha, a, b, false),
                None => return Ok(false),
            },
        };
        if !self.m.is_def_eq(a, b)? {
            return Ok(false);
        }
        let u = self.m.get_level(alpha)?;
        let p = self.mk_const_app(if is_heq { "HEq.refl" } else { "Eq.refl" }, &[u], &[alpha, a]);
        self.m.assign(g, p);
        Ok(true)
    }

    /// Lean 4.37 `(← h.heqOfEq).assumption`: if `t` is `HEq α a β b` with `α =?= β`, try to close `g`
    /// with `heq_of_eq h` for a local `h : a = b`.
    fn heq_of_eq_assumption_for(&mut self, g: u32, t: Expr) -> R<bool> {
        let (f, args) = self.m.st_ref().app_args(t);
        if self.m.st_ref().const_name(f) != Some(self.m.n("HEq")) || args.len() != 4 {
            return Ok(false);
        }
        let s = self.m.save();
        let (alpha, a, b) = (args[0], args[1], args[3]);
        // `apply heq_of_eq` unifies `HEq α a α b` with the target: the types as implicit arguments.
        let u = self.m.get_level(alpha)?;
        let pattern = self.mk_const_app("HEq", &[u], &[alpha, a, alpha, b]);
        if !self.m.is_def_eq(pattern, t)? {
            self.m.restore(s);
            return Ok(false);
        }
        let eq_ty = self.mk_eq(a, b)?;
        let lctx = self.m.mdecl(g).lctx;
        for x in self.m.ctx_fvars(lctx).into_iter().rev() {
            let xt = self.m.fdecl(x).ty;
            if self.m.is_def_eq(xt, eq_ty)? {
                let u = self.m.get_level(alpha)?;
                let xe = self.m.st().fvar(x);
                let p = self.mk_const_app("heq_of_eq", &[u], &[alpha, a, b, xe]);
                self.m.assign(g, p);
                return Ok(true);
            }
        }
        self.m.restore(s);
        Ok(false)
    }

    /// Lean 4.37 `Eqns.rwMatcherApp?`: tries each alternative's congruence equation in order via `rwMatcher`,
    /// skipping alternatives whose literal pattern differs from a literal discriminant when no local hypothesis
    /// can make the context inconsistent. Re-applies `remaining` arguments via `congrFun`.
    pub(in crate::elab) fn rw_matcher_app(&mut self, e: Expr) -> R<Option<Rewrite>> {
        let Some(app) = self.match_matcher_app(e, false) else { return Ok(None) };
        let head = self.m.st().cnst(app.matcher_name, &app.matcher_levels);
        let mut f = self.m.st().apps(head, &app.params);
        f = self.m.st().app(f, app.motive);
        f = self.m.st().apps(f, &app.discrs);
        f = self.m.st().apps(f, &app.alts);
        let mut discr_lits = Vec::with_capacity(app.discrs.len());
        for &d in &app.discrs {
            discr_lits.push(self.rw_lit_value(d)?);
        }
        let alt_lits = if !discr_lits.iter().any(|x| x.is_some()) || self.rw_has_hyp()? {
            Vec::new()
        } else {
            self.rw_get_alt_lits(&app)?
        };
        for i in 0..app.alts.len() {
            if let Some(pat_lits) = alt_lits.get(i)
                && Self::rw_is_different(&discr_lits, pat_lits)
            {
                continue;
            }
            let r = self.rw_matcher(i, f)?;
            if r.expr != f {
                let expr = self.m.st().apps(r.expr, &app.remaining);
                let proof = match r.proof {
                    None => None,
                    Some(mut p) => {
                        for &arg in &app.remaining {
                            p = self.mk_congr_fun(p, arg)?;
                        }
                        Some(p)
                    }
                };
                return Ok(Some(Rewrite { expr, proof }));
            }
        }
        Ok(None)
    }

    fn rw_is_numeral(&self, n: Expr) -> bool {
        let st = self.m.st_ref();
        match st.get(n) {
            E::Nat(_) | E::BigNat(_) => true,
            _ => {
                let (f, args) = st.app_args(n);
                st.is_const_of(f, self.m.k().of_nat)
                    && args.len() == 3
                    && st.is_const_of(args[0], self.m.k().nat)
                    && matches!(st.get(args[1]), E::Nat(_) | E::BigNat(_))
            }
        }
    }

    fn rw_is_lit_candidate(&mut self, e: Expr) -> bool {
        let (f, args) = self.m.st_ref().app_args(e);
        let Some(head) = self.m.st_ref().const_name(f) else { return false };
        let head_name = self.m.st_ref().names.display(head);
        match (head_name.as_str(), args.as_slice()) {
            ("OfNat.ofNat", &[ty, _, _]) => {
                let (tf, targs) = self.m.st_ref().app_args(ty);
                let Some(tn) = self.m.st_ref().const_name(tf) else { return false };
                let tn = self.m.st_ref().names.display(tn);
                match (tn.as_str(), targs.as_slice()) {
                    ("Nat" | "Int" | "UInt8" | "UInt16" | "UInt32" | "UInt64", &[]) => true,
                    ("Fin" | "BitVec", &[n]) => self.rw_is_numeral(n),
                    _ => false,
                }
            }
            ("Neg.neg", &[ty, _, _]) => self.m.st_ref().const_name(ty) == Some(self.m.n("Int")),
            ("Char.ofNat", &[_]) => true,
            ("BitVec.ofNat", &[n, _]) => self.rw_is_numeral(n),
            _ => false,
        }
    }

    fn rw_lit_value(&mut self, e: Expr) -> R<Option<Expr>> {
        if matches!(self.m.st_ref().get(e), E::Str(_)) {
            return Ok(Some(e));
        }
        if !self.rw_is_lit_candidate(e) || !self.is_match_value(e)? {
            return Ok(None);
        }
        Ok((self.norm_lit_value(e)? == e).then_some(e))
    }

    fn rw_has_hyp(&mut self) -> R<bool> {
        let xs = self.m.ctx_fvars(self.m.lctx());
        for &id in xs.iter().rev() {
            let d = self.m.fdecl(id);
            if d.is_implementation_detail() {
                continue;
            }
            let ty = d.ty;
            let sort = self.m.infer(ty)?;
            let sort = self.m.instantiate_mvars(sort);
            match self.m.st_ref().get(sort) {
                E::Sort(u) => {
                    if !self.m.st_ref().lv.is_never_zero(u) {
                        return Ok(true);
                    }
                }
                _ => return Ok(true),
            }
        }
        Ok(false)
    }

    fn rw_get_alt_lits(&mut self, app: &super::matcher_app::MatcherApp) -> R<Vec<Vec<Option<Expr>>>> {
        let Some(info) = self.m.find(app.matcher_name) else { return Ok(Vec::new()) };
        let mut ty = info.ty;
        for _ in 0..(app.params.len() + 1 + app.discrs.len()) {
            let E::Pi(_, _, _, b) = self.m.st_ref().get(ty) else { return Ok(Vec::new()) };
            ty = b;
        }
        let mut out = Vec::with_capacity(app.alts.len());
        for _ in 0..app.alts.len() {
            let E::Pi(_, _, d, b) = self.m.st_ref().get(ty) else { return Ok(Vec::new()) };
            let mut body = d;
            while let E::Pi(_, _, _, inner) = self.m.st_ref().get(body) {
                body = inner;
            }
            let (_, args) = self.m.st_ref().app_args(body);
            let mut lits = Vec::with_capacity(args.len());
            for a in args {
                lits.push(self.rw_lit_value(a)?);
            }
            out.push(lits);
            ty = b;
        }
        Ok(out)
    }

    fn rw_is_different(discr_lits: &[Option<Expr>], pat_lits: &[Option<Expr>]) -> bool {
        discr_lits.iter().zip(pat_lits).any(|(d, p)| matches!((d, p), (Some(a), Some(b)) if a != b))
    }
}
