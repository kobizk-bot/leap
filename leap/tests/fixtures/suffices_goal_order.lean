module

public section

/-! The tactic `suffices` is `refine_lift`: the new goals of its `from` term come first, the supposed statement's
last (`rotate_right`). -/

theorem sufficesGoalOrder (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  suffices h : q from ⟨?_, h⟩
  · exact hp
  · exact hq
