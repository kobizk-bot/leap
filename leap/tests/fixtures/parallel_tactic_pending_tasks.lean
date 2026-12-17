module

public meta import Lean.Elab.Tactic.Try

open Lean Meta Elab Tactic Try

opaque TaskGoal : Prop
axiom taskGoalHolds : TaskGoal

elab "heartbeat_hungry" : tactic => do
  for _ in [:10000] do
    let mvar ← mkFreshExprMVar (some (mkConst ``Nat))
    let _ ← instantiateMVars mvar
  evalTactic (← `(tactic| exact taskGoalHolds))

@[local try_suggestion 900]
meta def heartbeatHungry (_ : MVarId) (_ : Try.Info) : MetaM (Array (TSyntax `tactic)) := do
  return #[← `(tactic| heartbeat_hungry)]

@[local try_suggestion 700]
meta def heartbeatCheap (_ : MVarId) (_ : Try.Info) : MetaM (Array (TSyntax `tactic)) := do
  return #[← `(tactic| exact taskGoalHolds)]

set_option maxHeartbeats 100 in
example : TaskGoal := by
  try?
