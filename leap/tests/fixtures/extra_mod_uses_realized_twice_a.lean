module

public import Mathlib.Order.Basic
public import Mathlib.Data.List.Nodup

@[expose] public section

/-! `Ne.eq_def`, which `Mathlib.Order.Basic` and `Mathlib.Data.List.Nodup` each realize (neither imports the other),
is recorded as a use of the first of them in this module's import order. -/

theorem neEqDefOfTwo (a b : Nat) (h : a ≠ b) : ¬a = b := by
  simp only [Ne.eq_def] at h
  exact h
