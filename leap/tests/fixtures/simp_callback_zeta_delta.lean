import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A Lean simproc that `simp` calls back (Mathlib's `field`) runs in the run's `zetaDeltaSet`: its discharger
simplifies the side goal `0 < f 0` with the run's arguments, whose positivity proof states it of the let variable
`g` the run unfolds, and clears the denominators. -/

theorem simpCallbackZetaDelta (f : ℕ → ℝ) (k e a : ℝ) (hk : 0 < k) (he : 0 < e) (hf : 1 < f 0)
    (h : a * f 0 ≤ k * (√(e * f 0 / k) * √(e * f 0 / k))) : a ≤ e := by
  let g := f 0
  change a * g ≤ k * (√(e * g / k) * √(e * g / k)) at h
  simp [g, field, (lt_trans one_pos hf : 0 < g), hk, he, le_of_lt] at h
  exact h
