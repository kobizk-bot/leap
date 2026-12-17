module
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Nat
@[expose] public section

/-! `exact` elaborates against the goal's type as it is, its metavariables uninstantiated (`closeMainGoalUsing`'s
`mvarId.getType`): unfolding `EqOn' ?f ?g s` gives `?f a = ?g a`, which the inner goal shows beta-reduced
(`Mathlib.Probability.Distributions.Exponential`). -/

def EqOn' (f g : Nat → Nat) (s : Set Nat) : Prop := ∀ ⦃x⦄, x ∈ s → f x = g x

def L (s : Set Nat) (f : Nat → Nat) : Nat := f 0

theorem L_congr {s : Set Nat} {f g : Nat → Nat} (h : EqOn' f g s) : L s f = L s g := by
  sorry

theorem L_zero (s : Set Nat) : L s (fun _ => 0) = 0 := rfl

example (x : Nat) (hx : x < 10) : L (Set.Iic x) (fun y => if 10 ≤ y then 1 else 0) = 0 := by
  rw [L_congr, L_zero]
  exact fun a (_ : a ≤ _) ↦ by rw [ite_eq_right (by omega)]
