module
public meta import Lean.Elab.Command

open Lean

/-! `#eval`'s `elabTermForEval` reports the metavariables the native term elaborator left unassigned through the
term state's error registry (`Term.logUnassignedUsingErrorInfos`): implicit arguments with their names, and
placeholders. -/

set_option pp.mvars false

/--
error: don't know how to synthesize implicit argument `α`
  @none ?_
context:
⊢ Type _
-/
#guard_msgs in
#eval none

/--
error: don't know how to synthesize implicit argument `α`
  @List.head? ?_ []
context:
⊢ Type _
---
error: don't know how to synthesize implicit argument `α`
  @List.nil ?_
context:
⊢ Type _
-/
#guard_msgs in
#eval [].head?

def c {α} : Sum α Nat := Sum.inr 10

def Sum.someRight {α β} (s : Sum α β) : Option β :=
  match s with
  | Sum.inl _ => none
  | Sum.inr b => some b

/--
error: don't know how to synthesize implicit argument `α`
  @Sum.someRight ?_ Nat c
context:
⊢ Type _
---
error: don't know how to synthesize implicit argument `α`
  @c ?_
context:
⊢ Type _
-/
#guard_msgs in
#eval Sum.someRight c

def foo {n : Nat} := 2 * n

/--
error: don't know how to synthesize implicit argument `n`
  @foo ?_
context:
⊢ Nat
-/
#guard_msgs in
#eval foo

/--
error: don't know how to synthesize placeholder for argument `init`
context:
⊢ CoreM Unit
---
error: don't know how to synthesize placeholder for argument `f`
context:
⊢ CoreM Unit → Name → ConstantInfo → CoreM Unit
-/
#guard_msgs in
#eval show CoreM Unit from do
  (← getEnv).constants.fold _ _
