import JS.Types.Safety.Switch

/-!
# Statements of the fragment

Expression statements, `let` and `const` declarations of names in blocks, blocks, `if`, `while`,
`do`-`while`, `for` with or without declarations, `for`-`of` over arrays, tuples and strings,
`switch` with literal tests, `try`, labels, `break`, `continue`, `return` and `throw`: each is safe
with one more fuel than its parts.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

theorem StmtOutcome.of_out {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    {st : Stmt} {Φ' : Fl} {J : Jumps} {o : Except Abort Completion × State}
    (ht : Typed W s env Γ σ Φ) (h : Out W s env st.summary [] (StmtR env Γ σ Φ' J) o) :
    StmtOutcome W env Γ σ Φ' J (Φ.weaken Γ st.summary) o := by
  rcases o with ⟨r, s'⟩
  rcases r with ex | c
  · cases ex with
    | throw v =>
      obtain ⟨W', hst, hthv⟩ := h
      refine ⟨W', hst.ext, hst.ok, ?_⟩
      have := ht.flow.frame ht.store hst.ext hst.ok hst.preserves hst.assigns hst.newEnvs
      rwa [Flow.forget_nil] at this
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, hR⟩ := h
    cases c with
    | normal => exact ⟨W', hst.ext, hst.ok, hR⟩
    | brk l => obtain ⟨Ψ, hm, hf⟩ := hR; exact ⟨W', Ψ, hst.ext, hst.ok, hm, hf⟩
    | cont l => obtain ⟨Ψ, hm, hf⟩ := hR; exact ⟨W', Ψ, hst.ext, hst.ok, hm, hf⟩
    | ret v => exact ⟨W', hst.ext, hst.ok, hR.2⟩

/-- The induction step for statements: safety at fuel `j + 1` from that of expressions and
statements with each fuel up to `j`. -/
theorem fragment_stmt_step {j : Nat} (ihe : ∀ i ≤ j, ExprSafe FragmentExpr i)
    (ihs : ∀ i ≤ j, StmtSafe FragmentStmt i) : StmtSafe FragmentStmt (j + 1) := by
  intro Γ σ Φ L st Φ' J W s env hfo hd hc ht
  simp only [FragmentStmt] at hfo
  cases hd with
  | expr hde =>
    exact safe_exprStmt (ihe j (Nat.le_refl j)) (by simpa [FragmentExpr, Stmt.inFragment] using hfo) hde hc ht
  | funDecl => exact safe_funDeclStmt ht
  | empty => exact safe_empty ht
  | block hsc =>
    simp only [Stmt.summary] at hc ⊢
    exact safe_block ihe ihs (by simpa [Stmt.inFragment] using hfo) hsc hc ht
  | ite hdc hd₁ hd₂ =>
    simp only [Stmt.inFragment, Stmt.optInFragment, Bool.and_eq_true] at hfo
    cases j with
    | zero => simp only [evalLabeled, evalExpr, run_bind, run_throw]; trivial
    | succ i =>
      exact safe_ite (ihe (i + 1) (Nat.le_refl _)) (ihs i (by omega)) hfo.1.1 hfo.1.2 hfo.2 hdc hd₁
        hd₂ hc ht
  | ifThen hdc hd₁ =>
    simp only [Stmt.inFragment, Stmt.optInFragment, Bool.and_eq_true] at hfo
    cases j with
    | zero => simp only [evalLabeled, evalExpr, run_bind, run_throw]; trivial
    | succ i =>
      exact safe_ifThen (ihe (i + 1) (Nat.le_refl _)) (ihs i (by omega)) hfo.1.1 hfo.1.2 hdc hd₁ hc ht
  | whileLoop hle hdc hdb hle₁ hle₂ =>
    simp only [Stmt.inFragment, Bool.and_eq_true] at hfo
    exact safe_whileStmt ihe ihs hfo.1 hfo.2 hle hdc hdb hle₁ hle₂ hc ht
  | forLoop hf =>
    simp only [Stmt.inFragment, Bool.and_eq_true] at hfo
    exact safe_forStmt (init := none) ihe ihs (fun _ h => by cases h)
      (fun c h => by subst h; simpa [FragmentExpr, Stmt.optExprInFragment] using hfo.1.1)
      (fun u h => by subst h; simpa [FragmentExpr, Stmt.optExprInFragment] using hfo.1.2) hfo.2 (.forLoop hf) hc ht
  | forExpr hde hval hf =>
    simp only [Stmt.inFragment, Bool.and_eq_true] at hfo
    exact safe_forStmt (init := some _) ihe ihs (fun e h => by cases h; exact hfo.1.1.1)
      (fun c h => by subst h; simpa [FragmentExpr, Stmt.optExprInFragment] using hfo.1.1.2)
      (fun u h => by subst h; simpa [FragmentExpr, Stmt.optExprInFragment] using hfo.1.2) hfo.2 (.forExpr hde hval hf) hc ht
  | forDecl hk hn hmut hfresh hwfd hds hfor =>
    rcases hk with rfl | rfl <;> simp only [Stmt.inFragment, Bool.and_eq_true] at hfo <;>
    exact safe_forDeclStmt ihe ihs (by simp) hfo.1.1.1
      (fun c h => by subst h; simpa [FragmentExpr, Stmt.optExprInFragment] using hfo.1.1.2)
      (fun u h => by subst h; simpa [FragmentExpr, Stmt.optExprInFragment] using hfo.1.2) hfo.2
      (.forDecl (by simp) hn hmut hfresh hwfd hds hfor) hc ht
  | forOf hk hn hmut hfresh hwfd hde hu hle₀ hbp hdb hle₁ hle₂ =>
    rcases hk with rfl | rfl <;> simp only [Stmt.inFragment, Bool.and_eq_true] at hfo <;>
    exact safe_forOfStmt ihe ihs hfo.1.1 hfo.1.2 hfo.2
      (.forOf (by simp) hn hmut hfresh hwfd hde hu hle₀ hbp hdb hle₁ hle₂) hc ht
  | switch hdd hval hlit hscope hnd hdef hcases =>
    simp only [Stmt.inFragment, Bool.and_eq_true] at hfo
    exact safe_switchStmt ihe ihs hfo.1 (noDecl_cases hfo.2) (.switch hdd hval hlit hscope hnd hdef hcases) hc ht
  | doWhileLoop hle hdb hdc hle₁ =>
    simp only [Stmt.inFragment, Bool.and_eq_true] at hfo
    exact safe_doWhileStmt ihe ihs hfo.2 hfo.1 hle hdb hdc hle₁ hc ht
  | ret hde hsub _ =>
    exact safe_ret (ihe j (Nat.le_refl j)) (by simpa [FragmentExpr, Stmt.inFragment] using hfo) hde hsub hc ht
  | retUndefined hu _ => exact safe_retUndefined hu ht
  | brk _ _ => exact safe_brk ht
  | cont _ _ => exact safe_cont ht
  | throw hde _ =>
    exact safe_throw (ihe j (Nat.le_refl j)) (by simpa [FragmentExpr, Stmt.inFragment] using hfo) hde hc ht
  | labeled hdl =>
    exact safe_labeled (ihs j (Nat.le_refl j)) (by simpa [FragmentStmt, Stmt.inFragment] using hfo) hdl hc ht
  | tryCatch hsb hh =>
    simp only [Stmt.inFragment, Bool.and_eq_true] at hfo
    exact safe_try ihe ihs hfo.1.1 (fun p hb h => by
        subst h
        rcases p with _ | p
        · simp_all [Stmt.handlerInFragment, Pattern.optInFragment]
        · simp_all [Stmt.handlerInFragment, Pattern.optInFragment])
      (fun fb h => by cases h) (.tryCatch hsb hh) hc ht
  | tryFinally hsb hh hsf =>
    simp only [Stmt.inFragment, Bool.and_eq_true] at hfo
    exact safe_try ihe ihs hfo.1.1 (fun p hb h => by
        subst h
        rcases p with _ | p
        · simp_all [Stmt.handlerInFragment, Pattern.optInFragment]
        · simp_all [Stmt.handlerInFragment, Pattern.optInFragment])
      (fun fb h => by cases h; simpa [Stmt.finInFragment] using hfo.2) (.tryFinally hsb hh hsf) hc ht
  | _ => simp [Stmt.inFragment] at hfo

end JS.Types
