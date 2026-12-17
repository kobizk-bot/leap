import Lean

inductive RuntimeSorry : Prop
  | mk

instance runtimeSorryDecidable : Decidable RuntimeSorry := sorry

/--
error: Tactic `native_decide` failed: Could not evaluate decidable instance. Error: cannot evaluate code because 'runtimeSorryDecidable' uses 'sorry' and/or contains errors
-/
#guard_msgs in example : RuntimeSorry := by native_decide
