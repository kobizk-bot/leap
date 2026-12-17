module

import all Init.Data.List.Sort.Basic

public section

/-! `fun_induction` of public definitions of a `module` whose bodies are not exposed: their principles are derived from
the bodies the module sees (the realization's environment does not export), also of a well-founded recursive function
through its unary form, which the exported view has as an axiom. -/

def funIndWfMerge [Monad m] (xs ys : List α) (le : α → α → m Bool) : m (List α) := do
  match xs, ys with
  | [], ys => return ys
  | xs, [] => return xs
  | x :: xs, y :: ys =>
    if ← le x y then
      return x :: (← funIndWfMerge xs (y :: ys) le)
    else
      return y :: (← funIndWfMerge (x :: xs) ys le)

def funIndWfSort [Monad m] (xs : List α) (le : α → α → m Bool) : m (List α) :=
  match xs with
  | [] => return []
  | [a] => return [a]
  | a :: b :: xs => do
    let lr := List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩
    funIndWfMerge (← funIndWfSort lr.1 le) (← funIndWfSort lr.2 le) le
termination_by xs.length

theorem funIndWfMerge_self [Monad m] (xs ys : List α) (le : α → α → m Bool) :
    funIndWfMerge xs ys le = funIndWfMerge xs ys le := by
  fun_induction funIndWfMerge xs ys le <;> rfl

theorem funIndWfSort_self [Monad m] (xs : List α) (le : α → α → m Bool) :
    funIndWfSort xs le = funIndWfSort xs le := by
  fun_induction funIndWfSort xs le with
  | case1 | case2 => rfl
  | case3 a b xs lr ih1 ih2 => rfl

theorem funIndWfSort_cases [Monad m] (xs : List α) (le : α → α → m Bool) :
    funIndWfSort xs le = funIndWfSort xs le := by
  fun_cases funIndWfSort xs le <;> rfl
