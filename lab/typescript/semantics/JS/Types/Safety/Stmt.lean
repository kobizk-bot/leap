import JS.Types.Safety.Fragment

/-!
# Statements

The safety of typed statements at each fuel, from that of their parts at less fuel: the
expression statement, `return`, `break`, `continue`, `throw`, `if` and labeled statements.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- What a typed statement's completion satisfies. -/
def StmtR (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty)) (Φ' : Fl) (J : Jumps) :
    StoreTy → Completion → State → Prop := fun W c s =>
  match c with
  | .normal => EnvMatches W s env Γ σ Φ'
  | .brk l => ∃ Ψ, ((true, l), Ψ) ∈ J ∧ FlowOK W s env Γ σ Ψ
  | .cont l => ∃ Ψ, ((false, l), Ψ) ∈ J ∧ FlowOK W s env Γ σ Ψ
  | .ret v => v.Valid s ∧ ValueHasType W v (Γ.ret.subst σ)

/-- Typed statements satisfying `P` are safe with fuel `k`. -/
def StmtSafe (P : Stmt → Prop) (k : Nat) : Prop :=
  ∀ {Γ σ Φ L st Φ' J W s env}, P st → HasStmt Γ (some Φ) L st Φ' J → Γ.Covers st.summary →
    Typed W s env Γ σ Φ → Out W s env st.summary [] (StmtR env Γ σ Φ' J) (run (evalLabeled k env L st) s)

theorem stmt_zero (P : Stmt → Prop) : StmtSafe P 0 := by
  intro Γ σ Φ L st Φ' J W s env _ _ _ _
  simp only [evalLabeled, run_throw]
  trivial

theorem FlowOK.pushJump {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    {j : Jump} (h : FlowOK W s env Γ σ Φ) : FlowOK W s env (Γ.pushJump j) σ Φ :=
  ⟨h.vars, h.scope, h.types, h.bounds, h.this⟩

theorem FlowOK.popJump {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    {j : Jump} (h : FlowOK W s env (Γ.pushJump j) σ Φ) : FlowOK W s env Γ σ Φ :=
  ⟨h.vars, h.scope, h.types, h.bounds, h.this⟩

theorem EnvMatches.popJump {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Fl}
    {j : Jump} (h : EnvMatches W s env (Γ.pushJump j) σ Φ) : EnvMatches W s env Γ σ Φ := by
  cases Φ with
  | none => exact h
  | some Φ => exact FlowOK.popJump (j := j) h

theorem Typed.pushJump {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    {j : Jump} (h : Typed W s env Γ σ Φ) : Typed W s env (Γ.pushJump j) σ Φ :=
  ⟨h.tvars, h.store, h.library, h.flow.pushJump, h.closed, h.closures, h.wf⟩

/-- The facts of a jump that satisfies `p` hold at the join of those jumps' facts. -/
theorem Jumps.flow_mem {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {J : Jumps}
    {p : JumpRef → Bool} {j : JumpRef} {Ψ : Flow} (hs : StoreOK W s) (hm : (j, Ψ) ∈ J)
    (hp : p j = true) (hf : FlowOK W s env Γ σ Ψ) : EnvMatches W s env Γ σ (J.flow p) := by
  unfold Jumps.flow
  have key : ∀ (J : Jumps) (acc : Fl), (j, Ψ) ∈ J ∨ EnvMatches W s env Γ σ acc →
      EnvMatches W s env Γ σ (J.foldl (fun acc (j, Φ) => if p j then Fl.join acc (some Φ) else acc) acc) := by
    intro J
    induction J with
    | nil => intro acc h; simpa using h
    | cons q J ih =>
      intro acc h
      rcases q with ⟨j', Ψ'⟩
      simp only [List.foldl_cons]
      apply ih
      rcases h with h | h
      · rcases List.mem_cons.mp h with he | h
        · cases he
          right
          simp only [hp, ↓reduceIte]
          exact EnvMatches.join_right acc hf hs
        · exact .inl h
      · right
        split
        · exact h.join_left _ hs
        · exact h
  exact key J none (.inl hm)

section cases

variable {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {s : State}
  {env : EnvLoc} {L : List String}

theorem safe_exprStmt {P : Expr → Prop} (ih : ExprSafe P k) {e : Expr} {τ : Ty} {t f : Fl}
    (hP : P e) (hd : HasType Γ (some Φ) e τ t f) (hc : Γ.Covers (Stmt.expr e).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.expr e).summary [] (StmtR env Γ σ (Fl.val t f) [])
      (run (evalLabeled (k + 1) env L (.expr e)) s) := by
  simp only [evalLabeled]
  simp only [Stmt.summary] at hc ⊢
  refine Out.bind_into (sm₂ := {}) ht.store ht.env (ih hP hd hc ht)
    (fun W₁ v s₁ hst ⟨_, _, hf⟩ => Out.pure hst.ok (hf.val hst.ok)) (by simp) (by simp)

theorem safe_empty (ht : Typed W s env Γ σ Φ) :
    Out W s env Stmt.empty.summary [] (StmtR env Γ σ (some Φ) [])
      (run (evalLabeled (k + 1) env L .empty) s) := by
  simp only [evalLabeled]
  exact Out.pure ht.store (show EnvMatches W s env Γ σ (some Φ) from ht.flow)

theorem safe_funDeclStmt {x : String} {g : Function} (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.funDecl x g).summary [] (StmtR env Γ σ (some Φ) [])
      (run (evalLabeled (k + 1) env L (.funDecl x g)) s) := by
  simp only [evalLabeled]
  exact Out.pure ht.store (show EnvMatches W s env Γ σ (some Φ) from ht.flow)

theorem safe_brk {l : Option String} (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.break l).summary [] (StmtR env Γ σ none [((true, l), Φ)])
      (run (evalLabeled (k + 1) env L (.break l)) s) := by
  simp only [evalLabeled]
  exact Out.pure ht.store ⟨Φ, by simp, ht.flow⟩

theorem safe_cont {l : Option String} (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.continue l).summary [] (StmtR env Γ σ none [((false, l), Φ)])
      (run (evalLabeled (k + 1) env L (.continue l)) s) := by
  simp only [evalLabeled]
  exact Out.pure ht.store ⟨Φ, by simp, ht.flow⟩

theorem safe_retUndefined (hu : sub .undefined Γ.ret = true) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.return none).summary [] (StmtR env Γ σ none [])
      (run (evalLabeled (k + 1) env L (.return none)) s) := by
  simp only [evalLabeled]
  have := ValueHasType.of_subtype (W := W) (v := .undefined) (s := Ty.undefined.subst σ)
    (by rw [Ty.subst_undefined]; rfl) (sub_subst σ _ _ hu)
  exact Out.pure ht.store ⟨trivial, this⟩

theorem safe_ret {P : Expr → Prop} (ih : ExprSafe P k) {e : Expr} {τ : Ty} {t f : Fl}
    (hP : P e) (hd : HasType Γ (some Φ) e τ t f) (hsub : sub τ Γ.ret = true)
    (hc : Γ.Covers (Stmt.return (some e)).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.return (some e)).summary [] (StmtR env Γ σ none [])
      (run (evalLabeled (k + 1) env L (.return (some e))) s) := by
  simp only [evalLabeled]
  simp only [Stmt.summary, Expr.optSummary] at hc ⊢
  refine Out.bind_into (sm₂ := {}) ht.store ht.env (ih hP hd hc ht)
    (fun W₁ v s₁ hst ⟨hv, hty, _⟩ => Out.pure hst.ok ⟨hv, hty.of_subtype (sub_subst σ _ _ hsub)⟩)
    (by simp) (by simp)

theorem safe_throw {P : Expr → Prop} (ih : ExprSafe P k) {e : Expr} {τ : Ty} {t f : Fl}
    (hP : P e) (hd : HasType Γ (some Φ) e τ t f) (hc : Γ.Covers (Stmt.throw e).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.throw e).summary [] (StmtR env Γ σ none [])
      (run (evalLabeled (k + 1) env L (.throw e)) s) := by
  simp only [evalLabeled]
  simp only [Stmt.summary] at hc ⊢
  refine Out.bind_into (sm₂ := {}) ht.store ht.env (ih hP hd hc ht)
    (fun W₁ v s₁ hst ⟨hvv, _⟩ => ⟨W₁, Step.refl hst.ok env {} [], hvv⟩) (by simp) (by simp)

theorem StmtR.mono {Φ₁ Φ' : Fl} {J₁ J' : Jumps} {W' : StoreTy} {c : Completion} {s' : State}
    {Γ' : Ctx} (h : StmtR env Γ' σ Φ₁ J₁ W' c s')
    (hn : EnvMatches W' s' env Γ' σ Φ₁ → EnvMatches W' s' env Γ σ Φ')
    (hj : ∀ j Ψ, (j, Ψ) ∈ J₁ → FlowOK W' s' env Γ' σ Ψ → ∃ Ψ', (j, Ψ') ∈ J' ∧ FlowOK W' s' env Γ σ Ψ')
    (hr : Γ'.ret = Γ.ret) : StmtR env Γ σ Φ' J' W' c s' := by
  cases c with
  | normal => exact hn h
  | brk l => obtain ⟨Ψ, hm, hf⟩ := h; exact hj _ Ψ hm hf
  | cont l => obtain ⟨Ψ, hm, hf⟩ := h; exact hj _ Ψ hm hf
  | ret v => obtain ⟨hv, hty⟩ := h; exact ⟨hv, hr ▸ hty⟩

theorem evalStmt_succ {k : Nat} {st : Stmt} : evalStmt (k + 1) env st = evalLabeled k env [] st := by
  simp only [evalStmt]

theorem safe_ite {P : Expr → Prop} {Q : Stmt → Prop} (ihe : ExprSafe P (k + 1))
    (ihs : StmtSafe Q k) {c : Expr} {s₁ s₂ : Stmt} {τ : Ty} {t f Φ₁ Φ₂ : Fl} {J₁ J₂ : Jumps}
    (hPc : P c) (hQ₁ : Q s₁) (hQ₂ : Q s₂) (hdc : HasType Γ (some Φ) c τ t f)
    (hd₁ : HasStmt Γ t [] s₁ Φ₁ J₁) (hd₂ : HasStmt Γ f [] s₂ Φ₂ J₂)
    (hc : Γ.Covers (Stmt.if c s₁ (some s₂)).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.if c s₁ (some s₂)).summary [] (StmtR env Γ σ (Fl.join Φ₁ Φ₂) (J₁ ++ J₂))
      (run (evalLabeled (k + 2) env L (.if c s₁ (some s₂))) s) := by
  simp only [evalLabeled, evalStmt_succ]
  simp only [Stmt.summary, Stmt.optSummary] at hc ⊢
  refine Out.bind_into (sm₂ := s₁.summary ++ s₂.summary) ht.store ht.env (ihe hPc hdc hc.left.left ht)
    (fun W₁ v s₁' hst ⟨_, _, hf⟩ => ?_)
    (fun x hx => by
      simp only [Summary.append_assigned, List.mem_append] at hx ⊢
      rcases hx with h | h | h <;> simp [h])
    (fun h => by
      simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢
      rcases h with h | h | h <;> simp [h])
  cases hb : toBoolean v
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    obtain ⟨Φf, rfl, hf₁⟩ := hf.some_of
    refine (ihs hQ₂ hd₂ hc.right (ht.next hst hf₁)).mono (fun _ hx => List.mem_append_right _ hx)
      (fun h => by simp [h]) (fun _ h => h) (fun W₂ c s₂' hst₂ hR => hR.mono
        (fun hn => hn.join_right _ hst₂.ok)
        (fun j Ψ hm hf => ⟨Ψ, List.mem_append_right _ hm, hf⟩) rfl)
  · simp only [hb, ↓reduceIte] at hf ⊢
    obtain ⟨Φt, rfl, hf₁⟩ := hf.some_of
    refine (ihs hQ₁ hd₁ hc.left.right (ht.next hst hf₁)).mono (fun _ hx => List.mem_append_left _ hx)
      (fun h => by simp [h]) (fun _ h => h) (fun W₂ c s₂' hst₂ hR => hR.mono
        (fun hn => hn.join_left _ hst₂.ok)
        (fun j Ψ hm hf => ⟨Ψ, List.mem_append_left _ hm, hf⟩) rfl)

theorem safe_ifThen {P : Expr → Prop} {Q : Stmt → Prop} (ihe : ExprSafe P (k + 1))
    (ihs : StmtSafe Q k) {c : Expr} {s₁ : Stmt} {τ : Ty} {t f Φ₁ : Fl} {J₁ : Jumps}
    (hPc : P c) (hQ₁ : Q s₁) (hdc : HasType Γ (some Φ) c τ t f)
    (hd₁ : HasStmt Γ t [] s₁ Φ₁ J₁) (hc : Γ.Covers (Stmt.if c s₁ none).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.if c s₁ none).summary [] (StmtR env Γ σ (Fl.join Φ₁ f) J₁)
      (run (evalLabeled (k + 2) env L (.if c s₁ none)) s) := by
  simp only [evalLabeled, evalStmt_succ]
  simp only [Stmt.summary, Stmt.optSummary] at hc ⊢
  refine Out.bind_into (sm₂ := s₁.summary) ht.store ht.env (ihe hPc hdc hc.left.left ht)
    (fun W₁ v s₁' hst ⟨_, _, hf⟩ => ?_)
    (fun x hx => by
      simp only [Summary.append_assigned, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
      exact hx)
    (fun h => by simpa using h)
  cases hb : toBoolean v
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    exact Out.pure hst.ok (show EnvMatches W₁ s₁' env Γ σ (Fl.join Φ₁ f) from hf.join_right _ hst.ok)
  · simp only [hb, ↓reduceIte] at hf ⊢
    obtain ⟨Φt, rfl, hf₁⟩ := hf.some_of
    refine (ihs hQ₁ hd₁ hc.left.right (ht.next hst hf₁)).mono (fun _ hx => hx)
      (fun h => h) (fun _ h => h) (fun W₂ c s₂' hst₂ hR => hR.mono
        (fun hn => hn.join_left _ hst₂.ok) (fun j Ψ hm hf => ⟨Ψ, hm, hf⟩) rfl)

theorem safe_labeled {Q : Stmt → Prop} (ihs : StmtSafe Q k) {l : String} {st : Stmt} {Φs : Fl}
    {J : Jumps} (hQ : Q st) (hd : HasStmt (Γ.pushJump (.label l)) (some Φ) (L ++ [l]) st Φs J)
    (hc : Γ.Covers (Stmt.labeled l st).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.labeled l st).summary []
      (StmtR env Γ σ (Fl.join Φs (J.flow (isBreakOf l))) (J.rest (isBreakOf l)))
      (run (evalLabeled (k + 1) env L (.labeled l st)) s) := by
  simp only [evalLabeled]
  simp only [Stmt.summary] at hc ⊢
  have ho := ihs hQ hd hc ht.pushJump
  rw [run_bind]
  rcases hr : run (evalLabeled k env (L ++ [l]) st) s with ⟨r, s'⟩
  rw [hr] at ho
  rcases r with e | c
  · cases e with
    | throw v => exact ho
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact ho
  · obtain ⟨W', hst, hR⟩ := ho
    have keep : ∀ j Ψ, (j, Ψ) ∈ J → isBreakOf l j = false →
        FlowOK W' s' env (Γ.pushJump (.label l)) σ Ψ →
        ∃ Ψ', (j, Ψ') ∈ J.rest (isBreakOf l) ∧ FlowOK W' s' env Γ σ Ψ' :=
      fun j Ψ hm hj hf => ⟨Ψ, List.mem_filter.mpr ⟨hm, by simp [hj]⟩, hf.popJump⟩
    cases c with
    | brk lb =>
      obtain ⟨Ψ, hm, hf⟩ := hR
      cases lb with
      | none =>
        refine ⟨W', hst, keep _ Ψ hm (by simp [isBreakOf]) hf⟩
      | some l' =>
        by_cases hl : l' = l
        · subst hl
          simp only [↓reduceIte]
          refine ⟨W', hst, ?_⟩
          exact EnvMatches.join_right Φs
            (Jumps.flow_mem hst.ok hm (by simp [isBreakOf]) hf.popJump) hst.ok
        · simp only [hl, ↓reduceIte]
          exact ⟨W', hst, keep _ Ψ hm (by simp [isBreakOf, hl]) hf⟩
    | normal => exact ⟨W', hst, (EnvMatches.popJump hR).join_left _ hst.ok⟩
    | cont lb =>
      obtain ⟨Ψ, hm, hf⟩ := hR
      exact ⟨W', hst, keep _ Ψ hm (by simp [isBreakOf]) hf⟩
    | ret v => exact ⟨W', hst, hR⟩

end cases

end JS.Types
