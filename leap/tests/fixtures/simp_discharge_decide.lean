import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Insert

-- A rewrite's hypothesis is discharged at its type as `inferType` gives it, `¬ Nat.Prime ?n` with `?n` assigned:
-- `decide` takes no term with metavariables, so the discharger decides `Nat.Prime 0` once its visit instantiated it,
-- and `not_false_eq_true` closes `¬False`, used (`Nat.smoothNumbers_one`'s proof).

def dischargedSet (_ : Nat) : Set Nat := {1}

theorem dischargedSet_succ {n : Nat} (_ : ¬ n.Prime) : dischargedSet (n + 1) = dischargedSet n := rfl

theorem dischargedSet_zero : dischargedSet 0 = {1} := rfl

#guard_msgs in
example : dischargedSet 1 = {1} := by
  simp +decide only [not_false_eq_true, dischargedSet_succ, dischargedSet_zero]
