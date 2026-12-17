import Mathlib.Tactic.Linter.UnusedTactic

#guard_msgs in
def cdotTacticSourceInfo : Nat → Nat := (by induction · <;> exact 0)
