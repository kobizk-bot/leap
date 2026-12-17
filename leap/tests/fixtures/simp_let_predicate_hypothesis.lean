module

public import Mathlib.Data.List.Nodup

@[expose] public section

open Classical in
/-- A hypothesis about a `let`-bound predicate rewrites its occurrences. -/
theorem letHyp (n : Nat) : True := by
  let a : Nat → Prop := fun i => ∃ k, k + 0 = i
  have h : a n := ⟨n, rfl⟩
  have : ¬(if a n then (0 : Nat) else 1) = 1 ∨ a n := by simp [h]
  trivial

open Classical in
/-- The same with another `let` variable among the arguments, which `simp` unfolds. -/
theorem letHypZeta (n : Nat) : True := by
  let a : Nat → Prop := fun i => ∃ k, k + 0 = i
  let w : Nat → Nat := fun i => if a i then 0 else 1
  have h : a n := ⟨n, rfl⟩
  have : ¬w n = 1 ∨ a n := by simp [w, h]
  trivial
