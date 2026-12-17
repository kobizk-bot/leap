module
public meta import Lean.Elab.Tactic.BuiltinTactic
public section

open Lean Meta Elab Tactic

/-! Lean code makes a cached auxiliary theorem, restores the state from before it (`SavedState.restore`, as `grind?`
replays its scripts), and makes the same theorem again, in a declaration's tactic and in a command: the second one is
a constant of the restored environment, and the proof that uses it checks. -/

opaque auxRestoreProp : Prop
axiom auxRestoreHolds : auxRestoreProp

meta def auxRestoreProof : MetaM Expr := do
  let saved ← saveState
  discard <| mkAuxTheorem (mkConst ``auxRestoreProp) (mkConst ``auxRestoreHolds) (cache := true)
  saved.restore
  let p ← mkAuxTheorem (mkConst ``auxRestoreProp) (mkConst ``auxRestoreHolds) (cache := true)
  let some n := p.getAppFn.constName? | throwError "the auxiliary theorem is not a constant: {p}"
  unless (← getEnv).contains n do throwError "{n} is not in the restored environment"
  return p

elab "aux_restore" : tactic => do closeMainGoal `aux_restore (← auxRestoreProof)

theorem auxRestoreTactic : auxRestoreProp := by aux_restore

theorem auxRestoreTwice : auxRestoreProp ∧ auxRestoreProp := ⟨by aux_restore, by aux_restore⟩

run_meta discard auxRestoreProof
