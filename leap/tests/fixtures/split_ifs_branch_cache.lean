module
public import Mathlib.Tactic.SplitIfs
public section

/-! `split_ifs` simplifies with a discharger that uses the hypotheses simp introduces (`ite_congr`'s condition in a
then-branch), so a result reached in a then-branch is not reused in the else-branch: `simpLocation` with a discharger
has `wellBehavedDischarge := false` (`Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff`). -/

example (p : Prop) [Decidable p] (a b : Nat) (f : Nat → Nat) :
    (if p then f (if p then a else b) else (if p then a else b)) = (if p then f a else b) := by
  split_ifs <;> rfl
