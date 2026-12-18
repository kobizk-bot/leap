unsafe inductive MLList.{u} (m : Type u → Type u) (α : Type u) : Type u
  | nil
  | cons (x : α) (xs : MLList m α)
  | squash (step : m (MLList m α))
