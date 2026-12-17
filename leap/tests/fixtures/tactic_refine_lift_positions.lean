/-! The `have`, `let` and `suffices` tactics elaborate `refine_lift` terms quoted under the tactic's syntax: the
body's `?_` has the tactic's position, which an error about a placeholder its value leaves unassigned is reported at. -/

/--
@ +3:33...34
error: don't know how to synthesize placeholder for argument `m`
context:
⊢ Nat
---
@ +2:2...6
error: don't know how to synthesize placeholder
context:
⊢ 0 ≤ 1
-/
#guard_msgs (positions := true) in
example : True := by
  have h : 0 ≤ 1 := by
    obtain e | e := Nat.le_total _ 0
    · sorry
    · sorry
  trivial

/--
@ +3:33...34
error: don't know how to synthesize placeholder for argument `m`
context:
⊢ Nat
---
@ +1:18...+6:9
error: unsolved goals
⊢ True
-/
#guard_msgs (positions := true) in
example : True := by
  let h : 0 ≤ 1 := by
    obtain e | e := Nat.le_total _ 0
    · sorry
    · sorry
  trivial

/--
@ +3:31...32
error: don't know how to synthesize placeholder for argument `m`
context:
⊢ Nat
---
@ +2:2...31
error: don't know how to synthesize placeholder
context:
⊢ 0 ≤ 1
-/
#guard_msgs (positions := true) in
example : True := by
  suffices h : 0 ≤ 1 by trivial
  obtain e | e := Nat.le_total _ 0
  · sorry
  · sorry

/--
@ +2:21...22
error: don't know how to synthesize placeholder for argument `a`
context:
⊢ Nat
---
@ +1:18...+3:9
error: unsolved goals
⊢ True
-/
#guard_msgs (positions := true) in
example : True := by
  have h : Nat := id _
  trivial

/--
@ +2:19...20
error: don't know how to synthesize placeholder for argument `a`
context:
⊢ Nat
---
@ +1:18...+3:9
error: unsolved goals
⊢ True
-/
#guard_msgs (positions := true) in
example : True := by
  have : Nat := id _
  trivial
