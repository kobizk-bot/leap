import Lean

/-! A realization Lean code asks for reports its messages at the caller's reference, as `realizeConst` localizes
them (`Std.Tactic.Do`'s `mvcgen -leave [sampler]` reports `sampler`'s equations' `sorry` at `sampler`). -/

open Lean Elab Tactic Meta

def withSorry : Nat → Nat
  | 0 => sorry
  | n+1 => n

elab "eqns_of " id:ident : tactic => withRef id do
  let _ ← getEqnsFor? id.getId

/--
@ +2:10...19
warning: declaration uses `sorry`
-/
#guard_msgs (positions := true) in
example : True := by
  eqns_of withSorry
  trivial
