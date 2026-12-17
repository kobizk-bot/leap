module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Set
public import Mathlib.Basic.Real.Basic
public section

/-! Simprocs run in the caller's `zetaDelta`, not simp's own (Lean's simp sets that only around its rewriting steps):
Mathlib's `field` simproc sees through a let variable, as it does for the unfolded term. -/

example (a b x : ℝ) (hb : b ≠ 0) (h : x = (-b⁻¹ * a) * 2) : True := by
  simp [field] at h
  guard_hyp h : x * b = -(a * 2)
  trivial

example (a b x : ℝ) (hb : b ≠ 0) : True := by
  let c : ℝ := -b⁻¹ * a
  have h' : x = c * 2 := sorry
  simp [field] at h'
  guard_hyp h' : x * b = -(a * 2)
  trivial

example (a b x : ℝ) (hb : b ≠ 0) (h : x = (-b⁻¹ * a) * 2) : True := by
  set c : ℝ := -b⁻¹ * a with hc
  have h' : x = c * 2 := h
  simp [field] at h'
  guard_hyp h' : x * b = -(a * 2)
  trivial
