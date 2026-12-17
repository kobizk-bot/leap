def wrappedLen (xs : List Nat) : Nat := xs.length

theorem countdown (xs : List Nat) (i : Nat) : True := by
  by_cases h : i < wrappedLen xs
  · change i < xs.length at h
    exact countdown xs (i + 1)
  · trivial
termination_by xs.length - i
decreasing_by omega
