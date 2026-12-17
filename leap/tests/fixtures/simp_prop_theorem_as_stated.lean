module
@[expose] public section

/-! A simp theorem `p` that is no equation rewrites `p` to `True` as stated (`preprocess` keeps only the proof
`eq_true h`, whose type gives the left side): an abbreviation stays folded, so `HFC ?f` matches
`HFC fun y => g (x + y)` where its unfolding would need a higher-order match (grh-compact's `HeckeBasic`, whose
`HasFiniteCosets K ?f` conjunct closes `HasFiniteCosets K fun x_1 => f (x⁻¹ * x_1)`). -/

abbrev HFC (f : Nat → Nat) : Prop := ∃ n, f (n + 1) = 0

example (g : Nat → Nat) (x : Nat) (H : ∀ f : Nat → Nat, HFC f) : HFC (fun y => g (x + y)) := by
  simp only [H]

example (g : Nat → Nat) (x : Nat) (H : ∀ f : Nat → Nat, HFC f ∧ f 0 = f 0) : HFC (fun y => g (x + y)) := by
  simp only [H]
