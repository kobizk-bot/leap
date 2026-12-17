import JS.Logic.Frame

namespace JS.Logic

set_option maxHeartbeats 800000

/-- Simple assignment evaluates the right operand before writing a mutable local binding. -/
theorem Frame.assign {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc} {σ : State}
    {x : String} {old v : Value} {e : Expr} {Q : Post Value}
    (hF : Frame c Γ env σ) (hx : Γ.lookup x = some ⟨some old, true⟩)
    (he : evalPure σ env e = some v) (hv : v.Valid σ)
    (hk : ∀ σ', Frame c (updateVars Γ x ⟨some v, true⟩) env σ' → Kept σ σ' → Q.ok v σ') :
    Total (evalExpr · env (.assign none (.ident x) e)) Q σ := by
  have hn : Total (evalNamed · env e (JSString.ofString x))
      ⟨fun w s' => w = v ∧ s' = σ, fun _ _ => False⟩ σ :=
    evalNamed_expr (by intro f h; subst e; cases he) (by intro n cl h; subst e; cases he)
      (Total.evalPure he ⟨rfl, rfl⟩)
  apply Total.of_succ
  apply Total.of_succ
  change Total (fun k => evalNamed (k + 1) env e (JSString.ofString x) >>= fun w =>
    putRef (k + 1) env (.binding x) w >>= fun _ => pure w) Q σ
  apply Total.bind
  refine Total.mono hn.succ (fun w s' h => ?_) (fun _ _ h => h.elim)
  rcases h with ⟨hw, hs⟩
  subst w
  subst s'
  change Total (fun _ => setBinding env x v >>= fun _ => pure v) Q σ
  refine Total.of_run (by rw [run_bind_ok (run_setBinding (hF.lookupBinding_local hx) hF.record (by simp) rfl)]) ?_
  exact hk _ (hF.write (fun w h => by cases h; exact hv))
    ((Kept.refl σ).write hF.fenv_ne_global _ _ _)

/-- Compound assignment reads the old binding before evaluating its right operand. -/
theorem Frame.compound {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc} {σ : State}
    {x : String} {old v result : Value} {e : Expr} {op : BinaryOp} {Q : Post Value}
    (hF : Frame c Γ env σ) (hx : Γ.lookup x = some ⟨some old, true⟩)
    (he : evalPure σ env e = some v) (hb : binaryP op old v = some result)
    (hv : result.Valid σ)
    (hk : ∀ σ', Frame c (updateVars Γ x ⟨some result, true⟩) env σ' → Kept σ σ' →
      Q.ok result σ') :
    Total (evalExpr · env (.assign (some op) (.ident x) e)) Q σ := by
  apply Total.of_succ
  apply Total.of_succ
  conv => enter [1, k]; rw [evalExpr, evalRef]; simp only [pure_bind]; rw [getRef]; simp only [bind_assoc, pure_bind]; simp only [getRef, putRef, bind_assoc, pure_bind]
  refine Total.bind_run (fun _ => run_getBinding (hF.lookupBinding_local hx) rfl) ?_
  apply Total.bind
  refine (Total.evalPure he ?_).succ
  refine Total.bind_run (fun _ => run_binaryOp hb) ?_
  refine Total.of_run (by rw [run_bind_ok (run_setBinding (hF.lookupBinding_local hx) hF.record (by simp) rfl)]) ?_
  exact hk _ (hF.write (fun w h => by cases h; exact hv))
    ((Kept.refl σ).write hF.fenv_ne_global _ _ _)

/-- Binary expressions evaluate operands from left to right, including their effects. -/
theorem evalExpr_binary {s : State} {env : EnvLoc} {Q : Post Value} {op : BinaryOp} {l r : Expr}
    (hop : op ≠ .instanceof ∧ op ≠ .in)
    (h : Total (evalExpr · env l) ⟨fun x s1 =>
      Total (evalExpr · env r) ⟨fun y s2 => ∃ v, binaryP op x y = some v ∧ Q.ok v s2,
        Q.throw⟩ s1, Q.throw⟩ s) :
    Total (evalExpr · env (.binary op l r)) Q s := by
  apply Total.of_succ
  cases op <;> try { exact False.elim (hop.1 rfl) } <;> try { exact False.elim (hop.2 rfl) }
  all_goals
    change Total (fun k => evalExpr k env l >>= fun x => evalExpr k env r >>= fun y => binaryOp (callFunction k) _ x y) Q s
    apply Total.bind
    refine Total.mono h (fun x s1 hx => ?_) (fun _ _ h => h)
    apply Total.bind
    refine Total.mono hx (fun y s2 ⟨v, hb, hv⟩ => ?_) (fun _ _ h => h)
    exact Total.of_forall (fun _ => run_binaryOp hb) hv

end JS.Logic
