import Lean

section
attribute [local cases_eliminator] Fin.lastCases

example {n : Nat} (i : Fin (n + 1)) : i = Fin.last n ∨ ∃ j : Fin n, i = j.castSucc := by
  cases i with
  | last => exact Or.inl rfl
  | cast j => exact Or.inr ⟨j, rfl⟩
end

namespace Last
attribute [scoped induction_eliminator] Fin.lastCases
end Last

open scoped Last in
example {n : Nat} (i : Fin (n + 1)) : i = Fin.last n ∨ ∃ j : Fin n, i = j.castSucc := by
  induction i with
  | last => exact Or.inl rfl
  | cast j => exact Or.inr ⟨j, rfl⟩

example {n : Nat} (i : Fin (n + 1)) : i.val < n + 1 := by
  cases i with
  | mk i h => exact h

example {n : Nat} (i : Fin (n + 1)) : i.val < n + 1 := by
  induction i with
  | mk i h => exact h
