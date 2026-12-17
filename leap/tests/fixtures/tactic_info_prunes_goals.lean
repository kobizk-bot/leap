import Batteries.Tactic.PermuteGoals

/-! Each tactic starts by dropping the solved goals from the goal list (`withTacticInfoContext`'s
`getUnsolvedGoals`): `apply`'s goals list the `by` arguments it solves after unifying, and `swap` then exchanges the
two goals left (`Mathlib.Geometry.Manifold.Instances.Icc`'s `isImmersionOfComplement_subtypeVal_Icc`). -/

theorem mk3 {a b c : Prop} (ha : a) (hb : b) (hc : c) : a ∧ b ∧ c := ⟨ha, hb, hc⟩

example (a b c : Prop) (ha : a) (hb : b) (hc : c) : a ∧ b ∧ c := by
  apply mk3 (by exact ha) ?_; swap
  · exact hb
  · exact hc
