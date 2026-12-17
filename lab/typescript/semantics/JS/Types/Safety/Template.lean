import JS.Types.Safety.Operators

/-!
# Template literals

A template literal evaluates its substitutions in order and converts each, a primitive value, to
a string without running code, giving a string.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

variable {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc}

/-- The substitutions after the first `n` strings, with the strings that follow them. -/
theorem safe_subs {P : Expr → Prop} {k : Nat} (ihk : ExprSafe P k) :
    ∀ (subs : List Expr) (strs : List JSString) (acc : JSString) {Φ : Flow} {Φ' : Fl} {W : StoreTy} {s : State},
      strs.length = subs.length → (∀ e ∈ subs, P e) → HasSubs Γ (some Φ) subs Φ' →
      Γ.Covers (Expr.summaries subs) → Typed W s env Γ σ Φ →
      Out W s env (Expr.summaries subs) [] (fun W' _ s' => EnvMatches W' s' env Γ σ Φ')
        (run (forIn (subs.zip strs) acc fun x acc => do
          let v ← evalExpr k env x.fst
          let str ← toJSString (callFunction k) v
          pure (ForInStep.yield (acc ++ str ++ x.snd))) s)
  | [], strs, acc, Φ, Φ', W, s, _, _, hd, _, ht => by
    cases hd
    simp only [List.zip_nil_left, List.forIn_nil]
    exact Out.pure ht.store (show EnvMatches W s env Γ σ (some Φ) from ht.flow)
  | e :: es, [], _, _, _, _, _, hl, _, _, _, _ => by simp at hl
  | e :: es, str :: strs, acc, Φ, Φ', W, s, hl, hP, hd, hc, ht => by
    cases hd with
    | cons hde hprim hrest =>
    simp only [List.zip_cons_cons, List.forIn_cons, Expr.summaries] at hc ⊢
    rw [bind_assoc]
    refine Out.bind ht.store ht.env (ihk (hP e (by simp)) hde hc.left ht) (fun W₁ v s₁ hst ⟨hv, hty, hf⟩ => ?_)
    obtain ⟨Φ₁, heq, hf₁⟩ := (hf.val hst.ok).some_of
    rw [heq] at hrest
    have ht₁ := ht.next hst hf₁
    have hpv := hty.prim_of_sub hprim
    obtain ⟨r, hr⟩ : ∃ r, run (toJSString (callFunction k) v) s₁ = (.ok r, s₁) := by
      obtain ⟨r, hr⟩ := run_primitiveToString (s := s₁) hpv
      refine ⟨r, ?_⟩
      cases v <;> first | exact hpv.elim | exact hr
    simp only [run_bind, hr, run_pure]
    exact safe_subs ihk es strs _ (by simpa using hl) (fun e he => hP e (by simp [he])) hrest hc.right ht₁

/-- A template literal: a string, with the facts after its substitutions. -/
theorem safe_template {P : Expr → Prop} {k : Nat} (ihk : ExprSafe P k) {strs : List JSString}
    {subs : List Expr} {Φ : Flow} {Φ' : Fl} {W : StoreTy} {s : State} (hl : strs.length = subs.length + 1)
    (hP : ∀ e ∈ subs, P e) (hd : HasSubs Γ (some Φ) subs Φ') (hc : Γ.Covers (Expr.template strs subs).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.template strs subs).summary [] (ExprR env Γ σ .string Φ' Φ')
      (run (evalExpr (k + 1) env (.template strs subs)) s) := by
  simp only [Expr.summary] at hc ⊢
  simp only [evalExpr]
  exact Out.bind_into (sm₂ := {}) ht.store ht.env
    (safe_subs ihk subs strs.tail _ (by simp [hl]) hP hd hc ht)
    (fun W₁ _ s₁ hst hf => Out.pure hst.ok ⟨trivial, by rw [Ty.subst_string]; exact ⟨_, rfl⟩, by simpa using hf⟩)
    (by simp) (by simp)

end JS.Types
