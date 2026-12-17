import Mathlib.Tactic.FinCases

theorem finCasesListTags (x : Nat) (h : x ∈ [1, 2, 3]) : 0 < x := by
  fin_cases h
  case «1» => decide
  all_goals decide
