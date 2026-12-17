import Lean
open Lean Elab Tactic

axiom f : Nat → Nat
axiom f_cond (x : Nat) (h : x = 0) : f x = 0
elab "note" : tactic => logInfo "attempt"

set_option linter.unusedSimpArgs false

/-- info: attempt -/
#guard_msgs in
example (x : Nat) : f x = f x := by
  simp (disch := note) only [f_cond]

/-- info: attempt -/
#guard_msgs in
example (x : Nat) : f x = f x := by
  simp (disch := note; fail) only [f_cond]

#guard_msgs in
example (x : Nat) : f x = f x := by
  simp (disch := try (note; fail)) only [f_cond]

set_option linter.extra.unnecessarySeqFocus true

#guard_msgs in
example : True := by repeat apply id <;> trivial

/--
warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.extra.unnecessarySeqFocus false`
-/
#guard_msgs in
example : True := by apply id <;> trivial
