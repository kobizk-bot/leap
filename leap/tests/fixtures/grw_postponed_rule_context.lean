import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GRewrite

/-! A `grw` rule whose `mod_cast` postpones (its expected type has metavariables) is resumed in its metavariable's local
context, which matching under the `∑` binder extended with the bound variable: the cast proof mentions it. -/

example (f : ℕ → ℝ) (g : ℕ → ℂ) (s : Finset ℕ) (h : ∀ i, |f i| ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ∑ i ∈ s, ‖(f i : ℂ) * g i‖ ≤ ∑ i ∈ s, 1 * 1 := by
  grw [norm_mul_le_of_le (mod_cast h ..) (hg _)]
