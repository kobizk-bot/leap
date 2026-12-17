module

public section

/-! The tactics `if` and `by_cases` are `open Classical in refine …`: their conditions elaborate with `Classical`'s
scoped instances, so a condition needing `Decidable (x = x)` for any type elaborates. -/

noncomputable def classicalIfCondition {α : Type} (x : α) : Nat := by
  if h : (if x = x then 1 else 0) = 1 then exact 0 else exact 1

noncomputable def classicalByCasesCondition {α : Type} (x : α) : Nat := by
  by_cases h : (if x = x then 1 else 0) = 1
  · exact 0
  · exact 1
