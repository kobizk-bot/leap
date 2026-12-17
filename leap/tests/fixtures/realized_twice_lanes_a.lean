module

@[expose] public section

/-! Realizes `Ne.eq_def` itself: no import has it. -/

theorem realizedTwice_a (x y : Nat) (h : x ≠ y) : ¬x = y := by
  rw [Ne.eq_def] at h
  exact h
