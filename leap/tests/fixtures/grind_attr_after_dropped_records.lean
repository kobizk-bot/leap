module

/-! `try?` tries its candidates on environments it goes back from, which drops the records their realizations took;
the `grind` theorem it proves afterwards is in the states the next `grind` reads, though the module's record log
shrank before its record. -/

inductive CNat where
  | zero
  | succ (n : CNat)

def cadd : CNat → CNat → CNat
  | .zero, n => n
  | .succ m, n => .succ (cadd m n)

@[grind =] theorem cadd_zero_left (n : CNat) : cadd .zero n = n := by
  try?

theorem cadd_zero_left_twice (n : CNat) : cadd .zero (cadd .zero n) = n := by
  grind
