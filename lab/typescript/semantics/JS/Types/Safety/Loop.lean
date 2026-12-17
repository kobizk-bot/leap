import JS.Types.Safety.Scope

/-!
# Loops

A `while` loop of the fragment keeps its invariant facts at the test: the facts before the loop
imply them, and so do those after the body and at its `continue` statements.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- Facts that imply others: those hold too. -/
theorem FlowOK.le {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ Ψ : Flow}
    (h : FlowOK W s env Γ σ Φ) (hs : StoreOK W s) (hle : Φ.le Γ Ψ = true) : FlowOK W s env Γ σ Ψ := by
  simp only [Flow.le, Bool.and_eq_true, List.all_eq_true] at hle
  obtain ⟨⟨⟨htys, _⟩, hbds⟩, _⟩ := hle
  refine h.retype (fun i a hi => by simpa using hbds (i, a) hi) (fun x t hx => ?_) ?_
  · have := htys (x, t) hx
    simp only at this
    split at this
    · rename_i t' ht'
      unfold Flow.typeOf at ht'
      split at ht'
      · rename_i u hu
        exact h.types x u (lookup_mem hu)
      · cases hx' : Γ.lookup x with
        | none => rw [hx'] at ht'; cases ht'
        | some _ => rfl
    · cases this
  · intro x vt l b v t hx hb hv ht
    unfold Flow.typeOf at ht
    cases hu : Ψ.types.lookup x with
    | some u =>
      simp only [hu, Option.some.injEq] at ht
      subst ht
      have := htys (x, u) (lookup_mem hu)
      simp only at this
      split at this
      · rename_i t' ht'
        exact (EnvMatches.current_value (Φ := Φ) h hx ht' hb hv).of_subtype (sub_subst σ _ _ this)
      · cases this
    | none =>
      simp only [hu, hx, Option.map_some, Option.some.injEq] at ht
      subst t
      obtain ⟨l', b', bs, hb', hw, hm, _⟩ := h.vars x vt hx
      obtain ⟨rfl, rfl⟩ := hb.unique hb'
      exact hs.binding hb hw hm hv

theorem EnvMatches.le {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Fl} {Ψ : Flow}
    (h : EnvMatches W s env Γ σ Φ) (hs : StoreOK W s) (hle : Fl.le Γ Φ (some Ψ) = true) :
    FlowOK W s env Γ σ Ψ := by
  cases Φ with
  | none => exact absurd h EnvMatches.not_none
  | some Φ => exact FlowOK.le h hs hle

/-- Iterations of a `while` loop of the fragment from its invariant facts are safe with each fuel
up to `k`. -/
theorem safe_while {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j)
    {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc} {L : List String} {c : Expr} {body : Stmt}
    {τ : Ty} {Φh : Flow} {t f Φe : Fl} {J : Jumps}
    (hPc : FragmentExpr c) (hQ : FragmentStmt body) (hdc : HasType Γ (some Φh) c τ t f)
    (hdb : HasStmt (Γ.pushJump (.loop L)) t [] body Φe J) (hle₁ : Fl.le Γ Φe (some Φh) = true)
    (hle₂ : Fl.le Γ (J.flow (isContinue L)) (some Φh) = true)
    (hc : Γ.Covers (Stmt.while c body).summary) :
    ∀ n ≤ k, ∀ {W : StoreTy} {s : State}, Typed W s env Γ σ Φh →
      Out W s env (Stmt.while c body).summary []
        (StmtR env Γ σ (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L)))
        (run (evalWhile n env L c body) s) := by
  simp only [Stmt.summary] at hc ⊢
  have ha : ∀ x ∈ c.summary.assigned ++ (c.summary ++ body.summary).assigned,
      x ∈ (c.summary ++ body.summary).assigned := by
    intro x hx
    simp only [Summary.append_assigned, List.mem_append] at hx ⊢
    rcases hx with h | h | h <;> simp [h]
  have hca : (c.summary.calls || (c.summary ++ body.summary).calls) = true →
      (c.summary ++ body.summary).calls = true := by
    intro h
    simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢
    rcases h with h | h | h <;> simp [h]
  have hb' : ∀ x ∈ body.summary.assigned ++ (c.summary ++ body.summary).assigned,
      x ∈ (c.summary ++ body.summary).assigned := by
    intro x hx
    simp only [Summary.append_assigned, List.mem_append] at hx ⊢
    rcases hx with h | h | h <;> simp [h]
  have hcb : (body.summary.calls || (c.summary ++ body.summary).calls) = true →
      (c.summary ++ body.summary).calls = true := by
    intro h
    simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢
    rcases h with h | h | h <;> simp [h]
  intro n
  induction n with
  | zero => intro _ W s _; simp only [evalWhile, run_throw]; trivial
  | succ n ih =>
    intro hn W s ht
    simp only [evalWhile]
    refine Out.bind_into (sm₂ := c.summary ++ body.summary) ht.store ht.env
      (ihe n (by omega) hPc hdc hc.left ht) (fun W₁ v s₁ hst ⟨_, _, hf⟩ => ?_) ha hca
    cases hbv : toBoolean v
    · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact Out.pure hst.ok
        (show EnvMatches W₁ s₁ env Γ σ (Fl.join f (J.flow isBreak)) from hf.join_left _ hst.ok)
    · simp only [hbv, ↓reduceIte] at hf ⊢
      obtain ⟨Φt, rfl, hf₁⟩ := hf.some_of
      have ht₁ := ht.next hst hf₁
      cases n with
      | zero => simp only [evalStmt]; trivial
      | succ m =>
        rw [evalStmt_succ]
        refine Out.bind_into (sm₂ := c.summary ++ body.summary) hst.ok ht₁.env
          (ihs m (by omega) hQ hdb hc.right ht₁.pushJump) (fun W₂ c' s₂ hst₂ hR => ?_) hb' hcb
        have hs₂ := hst₂.ok
        have pop : ∀ j Ψ, (j, Ψ) ∈ J → isLoopJump L j = false →
            FlowOK W₂ s₂ env (Γ.pushJump (.loop L)) σ Ψ →
            StmtR env Γ σ (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L)) W₂
              (match j with | (true, l) => .brk l | (false, l) => .cont l) s₂ := by
          intro j Ψ hm hj hf
          rcases j with ⟨_ | _, l⟩ <;> exact ⟨Ψ, List.mem_filter.mpr ⟨hm, by simp [hj]⟩, hf.popJump⟩
        cases hlc : loopContinues c' L
        · simp only [Bool.not_false, ↓reduceIte]
          refine Out.pure hs₂ ?_
          cases c' with
          | normal => simp [loopContinues] at hlc
          | brk l =>
            obtain ⟨Ψ, hm, hf⟩ := hR
            cases l with
            | none =>
              exact (Jumps.flow_mem (p := isBreak) hs₂ hm rfl hf.popJump).join_right _ hs₂
            | some l => exact pop _ Ψ hm (by simp [isLoopJump, isBreak, isContinue]) hf
          | cont l =>
            obtain ⟨Ψ, hm, hf⟩ := hR
            cases l with
            | none => simp [loopContinues] at hlc
            | some l =>
              simp only [loopContinues] at hlc
              have hl : l ∉ L := by simpa using hlc
              exact pop _ Ψ hm (by simp [isLoopJump, isBreak, isContinue, hl]) hf
          | ret v => exact hR
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hinv : FlowOK W₂ s₂ env Γ σ Φh := by
            cases c' with
            | normal => exact EnvMatches.le (EnvMatches.popJump hR) hs₂ hle₁
            | brk l => simp [loopContinues] at hlc
            | cont l =>
              obtain ⟨Ψ, hm, hf⟩ := hR
              have hp : isContinue L (false, l) = true := by
                cases l with
                | none => rfl
                | some l => simpa [isContinue, loopContinues] using hlc
              exact EnvMatches.le (Jumps.flow_mem hs₂ hm hp hf.popJump) hs₂ hle₂
            | ret v => simp [loopContinues] at hlc
          exact ih (by omega) (ht₁.next hst₂ hinv)

/-- `while` loops of the fragment are safe with fuel `k + 1`. -/
theorem safe_whileStmt {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j)
    (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j) {Γ : Ctx} {σ : List (String × Ty)} {Φ Φh : Flow}
    {L : List String} {c : Expr} {body : Stmt} {τ : Ty} {t f Φe : Fl} {J : Jumps} {W : StoreTy}
    {s : State} {env : EnvLoc}
    (hPc : FragmentExpr c) (hQ : FragmentStmt body) (hle : Flow.le Γ Φ Φh = true)
    (hdc : HasType Γ (some Φh) c τ t f) (hdb : HasStmt (Γ.pushJump (.loop L)) t [] body Φe J)
    (hle₁ : Fl.le Γ Φe (some Φh) = true) (hle₂ : Fl.le Γ (J.flow (isContinue L)) (some Φh) = true)
    (hc : Γ.Covers (Stmt.while c body).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.while c body).summary []
      (StmtR env Γ σ (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L)))
      (run (evalLabeled (k + 1) env L (.while c body)) s) := by
  simp only [evalLabeled]
  exact safe_while ihe ihs hPc hQ hdc hdb hle₁ hle₂ hc k (Nat.le_refl k)
    ⟨ht.tvars, ht.store, ht.library, ht.flow.le ht.store hle, ht.closed, ht.closures, ht.wf⟩

/-- Iterations of a `do`-`while` loop of the fragment from its invariant facts are safe with
each fuel up to `k`. -/
theorem safe_doWhile {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j)
    {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc} {L : List String} {c : Expr} {body : Stmt}
    {τ : Ty} {Φh : Flow} {t f Φe : Fl} {J : Jumps}
    (hPc : FragmentExpr c) (hQ : FragmentStmt body)
    (hdb : HasStmt (Γ.pushJump (.loop L)) (some Φh) [] body Φe J)
    (hdc : HasType Γ (Fl.join Φe (J.flow (isContinue L))) c τ t f) (hle : Fl.le Γ t (some Φh) = true)
    (hc : Γ.Covers (Stmt.doWhile body c).summary) :
    ∀ n ≤ k, ∀ {W : StoreTy} {s : State}, Typed W s env Γ σ Φh →
      Out W s env (Stmt.doWhile body c).summary []
        (StmtR env Γ σ (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L)))
        (run (evalDoWhile n env L body c) s) := by
  simp only [Stmt.summary] at hc ⊢
  have hb' : ∀ x ∈ body.summary.assigned ++ (body.summary ++ c.summary).assigned,
      x ∈ (body.summary ++ c.summary).assigned := by
    intro x hx
    simp only [Summary.append_assigned, List.mem_append] at hx ⊢
    rcases hx with h | h | h <;> simp [h]
  have hcb : (body.summary.calls || (body.summary ++ c.summary).calls) = true →
      (body.summary ++ c.summary).calls = true := by
    intro h
    simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢
    rcases h with h | h | h <;> simp [h]
  have ha : ∀ x ∈ c.summary.assigned ++ (body.summary ++ c.summary).assigned,
      x ∈ (body.summary ++ c.summary).assigned := by
    intro x hx
    simp only [Summary.append_assigned, List.mem_append] at hx ⊢
    rcases hx with h | h | h <;> simp [h]
  have hca : (c.summary.calls || (body.summary ++ c.summary).calls) = true →
      (body.summary ++ c.summary).calls = true := by
    intro h
    simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢
    rcases h with h | h | h <;> simp [h]
  intro n
  induction n with
  | zero => intro _ W s _; simp only [evalDoWhile, run_throw]; trivial
  | succ n ih =>
    intro hn W s ht
    simp only [evalDoWhile]
    cases n with
    | zero => simp only [evalStmt, run_bind, run_throw]; trivial
    | succ m =>
      rw [evalStmt_succ]
      refine Out.bind_into (sm₂ := body.summary ++ c.summary) ht.store ht.env
        (ihs m (by omega) hQ hdb hc.left ht.pushJump) (fun W₂ c' s₂ hst₂ hR => ?_) hb' hcb
      have hs₂ := hst₂.ok
      have pop : ∀ j Ψ, (j, Ψ) ∈ J → isLoopJump L j = false →
          FlowOK W₂ s₂ env (Γ.pushJump (.loop L)) σ Ψ →
          StmtR env Γ σ (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L)) W₂
            (match j with | (true, l) => .brk l | (false, l) => .cont l) s₂ := by
        intro j Ψ hm hj hf
        rcases j with ⟨_ | _, l⟩ <;> exact ⟨Ψ, List.mem_filter.mpr ⟨hm, by simp [hj]⟩, hf.popJump⟩
      cases hlc : loopContinues c' L
      · simp only [Bool.not_false, ↓reduceIte]
        refine Out.pure hs₂ ?_
        cases c' with
        | normal => simp [loopContinues] at hlc
        | brk l =>
          obtain ⟨Ψ, hm, hf⟩ := hR
          cases l with
          | none =>
            exact (Jumps.flow_mem (p := isBreak) hs₂ hm rfl hf.popJump).join_right _ hs₂
          | some l => exact pop _ Ψ hm (by simp [isLoopJump, isBreak, isContinue]) hf
        | cont l =>
          obtain ⟨Ψ, hm, hf⟩ := hR
          cases l with
          | none => simp [loopContinues] at hlc
          | some l =>
            simp only [loopContinues] at hlc
            have hl : l ∉ L := by simpa using hlc
            exact pop _ Ψ hm (by simp [isLoopJump, isBreak, isContinue, hl]) hf
        | ret v => exact hR
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hmid : EnvMatches W₂ s₂ env Γ σ (Fl.join Φe (J.flow (isContinue L))) := by
          cases c' with
          | normal => exact (EnvMatches.popJump hR).join_left _ hs₂
          | brk l => simp [loopContinues] at hlc
          | cont l =>
            obtain ⟨Ψ, hm, hf⟩ := hR
            have hp : isContinue L (false, l) = true := by
              cases l with
              | none => rfl
              | some l => simpa [isContinue, loopContinues] using hlc
            exact (Jumps.flow_mem hs₂ hm hp hf.popJump).join_right _ hs₂
          | ret v => simp [loopContinues] at hlc
        obtain ⟨Φc, hΦc, hfc⟩ := hmid.some_of
        rw [hΦc] at hdc
        have ht₂ := ht.next hst₂ hfc
        refine Out.bind_into (sm₂ := body.summary ++ c.summary) hs₂ ht₂.env
          (ihe (m + 1) (by omega) hPc hdc hc.right ht₂) (fun W₃ v s₃ hst₃ ⟨_, _, hf₃⟩ => ?_) ha hca
        cases hbv : toBoolean v
        · simp only [hbv, Bool.not_false, ↓reduceIte] at hf₃ ⊢
          exact Out.pure hst₃.ok
            (show EnvMatches W₃ s₃ env Γ σ (Fl.join f (J.flow isBreak)) from hf₃.join_left _ hst₃.ok)
        · simp only [hbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf₃ ⊢
          exact ih (by omega) (ht₂.next hst₃ (EnvMatches.le hf₃ hst₃.ok hle))

/-- `do`-`while` loops of the fragment are safe with fuel `k + 1`. -/
theorem safe_doWhileStmt {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j)
    (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j) {Γ : Ctx} {σ : List (String × Ty)} {Φ Φh : Flow}
    {L : List String} {c : Expr} {body : Stmt} {τ : Ty} {t f Φe : Fl} {J : Jumps} {W : StoreTy}
    {s : State} {env : EnvLoc}
    (hPc : FragmentExpr c) (hQ : FragmentStmt body) (hle₀ : Flow.le Γ Φ Φh = true)
    (hdb : HasStmt (Γ.pushJump (.loop L)) (some Φh) [] body Φe J)
    (hdc : HasType Γ (Fl.join Φe (J.flow (isContinue L))) c τ t f) (hle : Fl.le Γ t (some Φh) = true)
    (hc : Γ.Covers (Stmt.doWhile body c).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.doWhile body c).summary []
      (StmtR env Γ σ (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L)))
      (run (evalLabeled (k + 1) env L (.doWhile body c)) s) := by
  simp only [evalLabeled]
  exact safe_doWhile ihe ihs hPc hQ hdb hdc hle hc k (Nat.le_refl k)
    ⟨ht.tvars, ht.store, ht.library, ht.flow.le ht.store hle₀, ht.closed, ht.closures, ht.wf⟩

/-- Iterations of a `for` loop of the fragment without per-iteration bindings, from its invariant
facts, are safe with each fuel up to `k`. -/
theorem safe_forBody {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j)
    (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j) {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc}
    {L : List String} {init : Option ForInit} {test update : Option Expr} {body : Stmt}
    {Φh : Flow} {t f Φe Φu : Fl} {J : Jumps}
    (hPt : ∀ c, test = some c → FragmentExpr c) (hPu : ∀ u, update = some u → FragmentExpr u)
    (hQ : FragmentStmt body) (hdt : HasTest Γ Φh test t f)
    (hdb : HasStmt (Γ.pushJump (.loop L)) t [] body Φe J)
    (hdu : HasUpdate Γ (Fl.join Φe (J.flow (isContinue L))) update Φu)
    (hle : Fl.le Γ Φu (some Φh) = true) (hc : Γ.Covers (Stmt.for init test update body).summary) :
    ∀ n ≤ k, ∀ {W : StoreTy} {s : State}, Typed W s env Γ σ Φh →
      Out W s env (Stmt.for init test update body).summary []
        (StmtR env Γ σ (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L)))
        (run (forBody n env L [] test update body) s) := by
  simp only [Stmt.summary] at hc ⊢
  generalize hS : ForInit.optSummary init ++ Expr.optSummary test ++ Expr.optSummary update ++ body.summary = S
    at hc ⊢
  have sub_le : ∀ (a : Summary), (∀ x ∈ a.assigned, x ∈ S.assigned) → (a.calls = true → S.calls = true) →
      (∀ x ∈ a.assigned ++ S.assigned, x ∈ S.assigned) ∧ ((a.calls || S.calls) = true → S.calls = true) := by
    intro a ha hc'
    refine ⟨fun x hx => ?_, fun h => ?_⟩
    · rcases List.mem_append.mp hx with h | h
      · exact ha x h
      · exact h
    · rcases Bool.or_eq_true _ _ |>.mp h with h | h
      · exact hc' h
      · exact h
  have hbS := sub_le body.summary (fun x hx => by rw [← hS]; simp [hx]) (fun h => by rw [← hS]; simp [h])
  have hcovb : Γ.Covers body.summary := fun y hy => hc y (by rw [← hS]; simp [hy])
  have hupd : ∀ u, update = some u → Γ.Covers u.summary ∧
      (∀ x ∈ u.summary.assigned ++ S.assigned, x ∈ S.assigned) ∧ ((u.summary.calls || S.calls) = true → S.calls = true) := by
    intro u hu
    subst hu
    exact ⟨fun y hy => hc y (by rw [← hS]; simp [Expr.optSummary, hy]),
      sub_le _ (fun x hx => by rw [← hS]; simp [Expr.optSummary, hx]) (fun h => by rw [← hS]; simp [Expr.optSummary, h])⟩
  have htst : ∀ c, test = some c → Γ.Covers c.summary ∧
      (∀ x ∈ c.summary.assigned ++ S.assigned, x ∈ S.assigned) ∧ ((c.summary.calls || S.calls) = true → S.calls = true) := by
    intro c hc'
    subst hc'
    exact ⟨fun y hy => hc y (by rw [← hS]; simp [Expr.optSummary, hy]),
      sub_le _ (fun x hx => by rw [← hS]; simp [Expr.optSummary, hx]) (fun h => by rw [← hS]; simp [Expr.optSummary, h])⟩
  intro n
  induction n with
  | zero => intro _ W s _; simp only [forBody, run_throw]; trivial
  | succ n ih =>
    intro hn W s ht
    -- the body, the update and the next iteration, from the facts the test establishes
    have rest : ∀ {W₁ : StoreTy} {s₁ : State} {Φb : Flow}, t = some Φb → Typed W₁ s₁ env Γ σ Φb →
        Out W₁ s₁ env S [] (StmtR env Γ σ (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L)))
          (run (do
            let c ← evalStmt n env body
            if (!loopContinues c L) = true then pure (exitBreakable c)
              else
                match update with
                | some u => do
                  let _ ← evalExpr n env u
                  forBody n env L [] test update body
                | _ => forBody n env L [] test update body) s₁) := by
      intro W₁ s₁ Φb hΦb ht₁
      rw [hΦb] at hdb
      cases n with
      | zero => simp only [evalStmt, run_bind, run_throw]; trivial
      | succ m =>
        rw [evalStmt_succ]
        refine Out.bind_into (sm₂ := S) ht₁.store ht₁.env
          (ihs m (by omega) hQ hdb hcovb ht₁.pushJump) (fun W₂ c' s₂ hst₂ hR => ?_) hbS.1 hbS.2
        have hs₂ := hst₂.ok
        have pop : ∀ j Ψ, (j, Ψ) ∈ J → isLoopJump L j = false →
            FlowOK W₂ s₂ env (Γ.pushJump (.loop L)) σ Ψ →
            StmtR env Γ σ (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L)) W₂
              (match j with | (true, l) => .brk l | (false, l) => .cont l) s₂ := by
          intro j Ψ hm hj hf
          rcases j with ⟨_ | _, l⟩ <;> exact ⟨Ψ, List.mem_filter.mpr ⟨hm, by simp [hj]⟩, hf.popJump⟩
        cases hlc : loopContinues c' L
        · simp only [Bool.not_false, ↓reduceIte]
          refine Out.pure hs₂ ?_
          cases c' with
          | normal => simp [loopContinues] at hlc
          | brk l =>
            obtain ⟨Ψ, hm, hf⟩ := hR
            cases l with
            | none =>
              exact (Jumps.flow_mem (p := isBreak) hs₂ hm rfl hf.popJump).join_right _ hs₂
            | some l => exact pop _ Ψ hm (by simp [isLoopJump, isBreak, isContinue]) hf
          | cont l =>
            obtain ⟨Ψ, hm, hf⟩ := hR
            cases l with
            | none => simp [loopContinues] at hlc
            | some l =>
              simp only [loopContinues] at hlc
              have hl : l ∉ L := by simpa using hlc
              exact pop _ Ψ hm (by simp [isLoopJump, isBreak, isContinue, hl]) hf
          | ret v => exact hR
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hmid : EnvMatches W₂ s₂ env Γ σ (Fl.join Φe (J.flow (isContinue L))) := by
            cases c' with
            | normal => exact (EnvMatches.popJump hR).join_left _ hs₂
            | brk l => simp [loopContinues] at hlc
            | cont l =>
              obtain ⟨Ψ, hm, hf⟩ := hR
              have hp : isContinue L (false, l) = true := by
                cases l with
                | none => rfl
                | some l => simpa [isContinue, loopContinues] using hlc
              exact (Jumps.flow_mem hs₂ hm hp hf.popJump).join_right _ hs₂
            | ret v => simp [loopContinues] at hlc
          obtain ⟨Φm, hΦm, hfm⟩ := hmid.some_of
          have ht₂ := ht₁.next hst₂ hfm
          cases hdu with
          | none =>
            rw [hΦm] at hle
            exact ih (by omega) (ht₂.next (Step.refl hs₂ env {} [])
              (EnvMatches.le (show EnvMatches W₂ s₂ env Γ σ (some Φm) from hfm) hs₂ hle))
          | some hdu' =>
            rw [hΦm] at hdu'
            obtain ⟨hcu, huS₁, huS₂⟩ := hupd _ rfl
            refine Out.bind_into (sm₂ := S) hs₂ ht₂.env
              (ihe (m + 1) (by omega) (hPu _ rfl) hdu' hcu ht₂) (fun W₃ v s₃ hst₃ ⟨_, _, hf₃⟩ => ?_)
              huS₁ huS₂
            exact ih (by omega) (ht₂.next hst₃ (EnvMatches.le (hf₃.val hst₃.ok) hst₃.ok hle))
    simp only [forBody]
    cases hdt with
    | none => exact rest rfl ht
    | some hdc =>
      cases n with
      | zero => simp only [run_bind, run_evalExpr_zero]; trivial
      | succ m =>
        obtain ⟨hct, htS₁, htS₂⟩ := htst _ rfl
        refine Out.bind_into (sm₂ := S) ht.store ht.env
          (ihe (m + 1) (by omega) (hPt _ rfl) hdc hct ht) (fun W₁ v s₁ hst ⟨_, _, hf₁⟩ => ?_) htS₁ htS₂
        cases hbv : toBoolean v
        · simp only [hbv, Bool.not_false, ↓reduceIte] at hf₁ ⊢
          exact Out.pure hst.ok
            (show EnvMatches W₁ s₁ env Γ σ (Fl.join f (J.flow isBreak)) from hf₁.join_left _ hst.ok)
        · simp only [hbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf₁ ⊢
          obtain ⟨Φt, hΦt, hft⟩ := hf₁.some_of
          exact rest hΦt (ht.next hst hft)

theorem perIterationEnv_nil {env : EnvLoc} : perIterationEnv env [] = pure env := by
  simp [perIterationEnv]

/-- `for` loops of the fragment without declarations are safe with fuel `k + 1`. -/
theorem safe_forStmt {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j)
    (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j) {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}
    {L : List String} {init : Option Expr} {test update : Option Expr} {body : Stmt} {Φ' : Fl}
    {J : Jumps} {W : StoreTy} {s : State} {env : EnvLoc}
    (hPi : ∀ e, init = some e → FragmentExpr e)
    (hPt : ∀ c, test = some c → FragmentExpr c) (hPu : ∀ u, update = some u → FragmentExpr u)
    (hQ : FragmentStmt body) (hd : HasStmt Γ (some Φ) L (.for (init.map .expr) test update body) Φ' J)
    (hc : Γ.Covers (Stmt.for (init.map .expr) test update body).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.for (init.map .expr) test update body).summary [] (StmtR env Γ σ Φ' J)
      (run (evalLabeled (k + 1) env L (.for (init.map .expr) test update body)) s) := by
  have loop : ∀ {Φ₀ : Flow} {W₁ : StoreTy} {s₁ : State}, HasFor Γ Φ₀ L (.for (init.map .expr) test update body) Φ' J →
      Typed W₁ s₁ env Γ σ Φ₀ →
      Out W₁ s₁ env (Stmt.for (init.map .expr) test update body).summary [] (StmtR env Γ σ Φ' J)
        (run (evalFor k env L [] test update body) s₁) := by
    intro Φ₀ W₁ s₁ hf ht₁
    cases hf with
    | mk hle₀ hdt hdb hdu hle =>
      cases k with
      | zero => simp only [evalFor, run_throw]; trivial
      | succ k =>
        simp only [evalFor, perIterationEnv_nil, pure_bind]
        exact safe_forBody (fun j hj => ihe j (by omega)) (fun j hj => ihs j (by omega)) hPt hPu hQ hdt hdb
          hdu hle hc k (Nat.le_refl k)
          ⟨ht₁.tvars, ht₁.store, ht₁.library, ht₁.flow.le ht₁.store hle₀, ht₁.closed, ht₁.closures, ht₁.wf⟩
  cases init with
  | none =>
    cases hd with
    | forLoop hf => simp only [evalLabeled, Option.map_none]; exact loop hf ht
  | some e =>
    cases hd with
    | forExpr hde hval hf =>
      simp only [evalLabeled, Option.map_some]
      simp only [Option.map_some, Stmt.summary, ForInit.optSummary] at hc ⊢
      refine Out.bind_into (sm₂ := e.summary ++ Expr.optSummary test ++ Expr.optSummary update ++ body.summary)
        ht.store ht.env (ihe k (Nat.le_refl k) (hPi e rfl) hde (fun y hy => hc y (by simp [hy])) ht)
        (fun W₁ v s₁ hst ⟨_, _, hf₁⟩ => ?_) (fun x hx => by simp at hx ⊢; rcases hx with h | h <;> simp [h])
        (fun h => by simp at h ⊢; rcases h with h | h <;> simp [h])
      have h₁ := hf₁.val hst.ok
      rw [hval] at h₁
      have := loop hf (ht.next hst h₁)
      simpa [Stmt.summary, ForInit.optSummary] using this

end JS.Types
