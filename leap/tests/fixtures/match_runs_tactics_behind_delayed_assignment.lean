/-! A match whose pattern variable's type mentions a postponed term runs the tactic blocks that term left pending
(`runPendingTacticsAt`), found through the delayed assignment of the lambda body that waits for it
(`collectMVars` instantiates the pending metavariable): `f`'s body `.mk0 … (by decide)` resumes once `M` is known, and
`hu`'s type is then complete (grh-compact's `IntegralParameter`, `fun _ _ C D ⟨u, hf⟩ ↦ ?_` after `.mk0 … (by simp)`). -/

structure W where n : Nat
def W.mk' (k : Nat) : W := ⟨k⟩
structure U where w : W
def U.mk0 (w : W) (_ : w.n ≠ 100) : U := ⟨w⟩
theorem ind {M : Type} (f : Nat → M) (p : M → Prop) (base : ∀ x, p (f x)) : p (f 0) := base 0

example : True := by
  have := ind (fun _ ↦ .mk0 (W.mk' 2) (by decide)) (fun w : U ↦ (∃ u, u = w.w.n) → True) (fun _ ⟨u, hu⟩ ↦ trivial)
  trivial
