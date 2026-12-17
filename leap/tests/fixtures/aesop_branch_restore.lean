module
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public section

/-! Aesop's search restores the states of the goals it expanded and applies rules in each: a goal it restores has
the assignments of its own branch, none of another branch's (`Mathlib.GroupTheory.Coset.Card`). -/

open scoped Pointwise

variable {α : Type*} [Group α]

theorem aesopBranchRestore (s : Subgroup α) (t : Set α) :
    ⋃ x : s, (fun y : α => y * (x : α)) ⁻¹' t = t * (s : Set α) := by
  aesop (add simp [Set.mem_mul])
