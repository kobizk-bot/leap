/-! A simp argument's metavariables are abstracted as `abstractMVars` does: a tactic block that introduced binders
leaves a delayed-assigned metavariable whose pending proof still mentions the argument's implicit `f`, and that
metavariable becomes a hypothesis of the theorem (discharged by simp) rather than a hole through which `f` reaches
the final proof (grh-compact's `LabelIdempotents`, `finMean_equiv (…) (by tauto)` among `simpa`'s arguments). -/

opaque G : (Nat → Nat) → Nat
opaque H : (Nat → Nat) → Nat
axiom G_eq_H {f g : Nat → Nat} (h : ∀ x, f x = g x) : G f = H g

example : G id = H id := by
  simp [G_eq_H (by intro x; rfl)]
