import Lean.Elab.Tactic.Simp

example (n : Nat) :
    18446744073709551616 * n + 18446744073709551616 * n =
      36893488147419103232 * n := by
  simp +arith only

example (n : Nat) :
    18446744073709551616 * (n + n) =
      36893488147419103232 * n := by
  simp +arith only
