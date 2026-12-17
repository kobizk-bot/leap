import JS.Types.Safety.Bounds

/-!
# Negated literals and outcomes

A negated numeric literal has its literal type, and a typed outcome gives the outcome
`ExpressionSafety` states.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

theorem safe_negLit {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy}
    {s : State} {env : EnvLoc} {n : Number} {l : Lit} (hl : Lit.ofNumber? n.neg = some l)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.unary .neg (.num n)).summary [] (ExprR env Γ σ (.lit l) (some Φ) (some Φ))
      (run (evalExpr (k + 1) env (.unary .neg (.num n))) s) := by
  rw [evalExpr_unary]
  cases k with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ k =>
    rw [run_bind, show run (evalExpr (k + 1) env (.num n)) s = (.ok (.number n), s) by
      simp [evalExpr, run_pure]]
    exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_lit]; exact ValueHasType.ofNumber hl)
      ht.flow)

theorem Flow.forget_nil (Φ : Flow) : Φ.forget [] = Φ := by
  simp only [Flow.forget, List.contains_nil, Bool.not_false, List.any_nil, Bool.and_self]
  have h {α : Type} (l : List α) : l.filter (fun _ => true) = l := List.filter_eq_self.mpr (by simp)
  rw [h, h]

/-- An expression outcome, from a typed outcome. -/
theorem ExprOutcome.of_out {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    {e : Expr} {τ : Ty} {Φt Φf : Fl} {o : Except Abort Value × State} (ht : Typed W s env Γ σ Φ)
    (h : Out W s env e.summary [] (ExprR env Γ σ τ Φt Φf) o) :
    ExprOutcome W env Γ σ τ Φt Φf (Φ.weaken Γ e.summary) o := by
  rcases o with ⟨r, s'⟩
  rcases r with ex | v
  · cases ex with
    | throw v =>
      obtain ⟨W', hst, hthv⟩ := h
      refine ⟨W', hst.ext, hst.ok, ?_⟩
      have := ht.flow.frame ht.store hst.ext hst.ok hst.preserves hst.assigns hst.newEnvs
      rwa [Flow.forget_nil] at this
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, _, hty, hf⟩ := h
    exact ⟨W', hst.ext, hst.ok, hty, hf⟩

end JS.Types
