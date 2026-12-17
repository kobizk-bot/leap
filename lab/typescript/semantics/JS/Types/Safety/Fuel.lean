import JS.Types.Safety.Statements
import JS.Types.Safety.Body

/-!
# Safety of the fragment

Expressions, statements and calls of the fragment are safe at every fuel, by one induction on
fuel: a call runs its closure's body with less fuel, and an expression's calls run with less fuel
than the expression.
-/

namespace JS.Types

open JS.Logic (run)

/-- Expressions, statements and calls of the fragment are safe at every fuel. -/
theorem fragment_safe : ∀ k, ExprSafe FragmentExpr k ∧ StmtSafe FragmentStmt k ∧ CallSafe k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  have hcall : CallSafe k :=
    callSafe_of (closure_call_safe (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2.1))
  refine ⟨?_, ?_, hcall⟩
  · cases k with
    | zero => exact expr_zero _
    | succ m =>
      exact fun hfo hd hc ht => fragment_step (fun j hj => (ih j (by omega)).1)
        (ih m (by omega)).2.2 (fun j hj => (ih j (by omega)).2.2) hd _ _ _ _ _ rfl hfo hc ht
  · cases k with
    | zero => exact stmt_zero _
    | succ m =>
      exact fragment_stmt_step (fun j hj => (ih j (by omega)).1) (fun j hj => (ih j (by omega)).2.1)

/-- `ExpressionSafety` for expressions of the fragment, in states whose closures run functions of
the fragment. -/
theorem fragment_expressionSafety :
    ∀ Γ σ Φ e τ Φt Φf W s env, e.inFragment = true → HasType Γ (some Φ) e τ Φt Φf →
      Γ.WF → σ.map (·.1) = Γ.tvars → Closed σ → Γ.Covers e.summary → StoreOK W s → LibraryOK W s →
      EnvMatches W s env Γ σ (some Φ) → FragmentClosures s →
      ∀ k, ExprOutcome W env Γ σ τ Φt Φf (Φ.weaken Γ e.summary) ((evalExpr k env e).run s) := by
  intro Γ σ Φ e τ Φt Φf W s env hfo hd hwf hσ hcl hc hs hl he hfc k
  have ht : Typed W s env Γ σ Φ := ⟨hσ, hs, hl, he, hcl, hfc, hwf⟩
  exact ExprOutcome.of_out ht ((fragment_safe k).1 hfo hd hc ht)

/-- `StatementSafety` for statements of the fragment, in states whose closures run functions of
the fragment. -/
theorem fragment_statementSafety :
    ∀ Γ σ Φ L st Φ' J W s env, st.inFragment = true → HasStmt Γ (some Φ) L st Φ' J →
      Γ.WF → σ.map (·.1) = Γ.tvars → Closed σ → Γ.Covers st.summary → StoreOK W s → LibraryOK W s →
      EnvMatches W s env Γ σ (some Φ) → FragmentClosures s →
      ∀ k, StmtOutcome W env Γ σ Φ' J (Φ.weaken Γ st.summary) ((evalLabeled k env L st).run s) := by
  intro Γ σ Φ L st Φ' J W s env hfo hd hwf hσ hcl hc hs hl he hfc k
  have ht : Typed W s env Γ σ Φ := ⟨hσ, hs, hl, he, hcl, hfc, hwf⟩
  exact StmtOutcome.of_out ht ((fragment_safe k).2.1 hfo hd hc ht)

/-- The outcome of a call as `CallOutcome` states it. -/
theorem CallOut.callOutcome {W : StoreTy} {s : State} {τ : Ty} {o : Except Abort Value × State}
    (h : CallOut W s τ o) : CallOutcome W s τ o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | v
  · cases e with
    | throw v =>
      obtain ⟨W', hst, hthv⟩ := h
      exact ⟨W', hst.ext, ⟨hst.newObjs, hst.newEnvs⟩, hst.ok, hst.preserves, hst.unshared, hthv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, hv, hvv⟩ := h
    exact ⟨W', hst.ext, ⟨hst.newObjs, hst.newEnvs⟩, hst.ok, hst.preserves, hst.unshared, hv, hvv⟩

/-- `CallSafety` for calls from states whose closures run functions of the fragment: a typed
function value behaves as its type says. -/
theorem fragment_callSafety :
    ∀ W f F, ValueHasType W f F →
      ∀ tps recv ps rest res σ, F = .fn tps recv ps rest res → σ.map (·.1) = tps → Closed σ →
      ∀ W' s k thisV args, W ≼ W' → StoreOK W' s → LibraryOK W' s → FragmentClosures s →
        ValueHasType W' thisV (recv.subst σ) → thisV.Valid s →
        ArgsHaveTypes W' args (ps.map (·.subst σ)) (rest.map (·.subst σ)) → (∀ a ∈ args, a.Valid s) →
        CallOutcome W' s (res.subst σ) ((callFunction k f thisV args).run s) := by
  intro W f F hf tps recv ps rest res σ hF hσ hcl W' s k thisV args hw hs hl hfc ht htv ha hav
  exact ((fragment_safe k).2.2 hs hl hfc (ValueHasType.mono hw _ hf) hF hσ hcl ht htv ha hav).callOutcome

end JS.Types
