module

public import Mathlib.Data.List.Nodup

@[expose] public section

/-! A `simp` whose run calls back into Lean code (a Lean simproc of the imports) records no dependency on the
extension of the default simp set: stock's `simp` takes that set from `getSimpTheorems`, which records nothing. -/

theorem simpCallbackSets (n m : Nat) (h : n ≤ m) : n ≤ m + 0 := by simp; omega
