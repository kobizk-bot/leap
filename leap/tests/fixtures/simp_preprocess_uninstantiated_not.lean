-- `preprocess` leaves `inferType h` uninstantiated so `¬ ?m` (with `?m := b = true`, as after
-- `Decidable.byContradiction`) rewrites `b = true` to `False` via `eq_false` instead of `b` to `false`
-- via `Bool.of_not_eq_true`, letting `↓reduceIte` fire without `Bool.false_eq_true`.

theorem by_contradiction_not_bool_eq_true (answer : Bool)
    (h : (if answer = true then 1 else 2) = 3) : answer = true := by
  refine @Decidable.byContradiction _ _ ?_
  intro no
  simp only [no, ↓reduceIte] at h
  cases h

theorem by_contradiction_not_bool_eq_false (answer : Bool)
    (h : (if answer = false then 1 else 2) = 3) : answer = false := by
  refine @Decidable.byContradiction _ _ ?_
  intro no
  simp only [no, ↓reduceIte] at h
  cases h
