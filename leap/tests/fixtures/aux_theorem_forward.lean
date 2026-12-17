module
public meta import Lean.Elab.Tactic.BuiltinTactic
public section

open Lean Meta Elab Tactic

/-! Lean code makes a cached auxiliary theorem, goes back to the state from before it and makes it again there, then
returns to the later state and uses the first one (`grind?` replays a script in a restored state and keeps its first
proof): each is a constant of the environment it was made in, and the proof that uses the first checks. -/

opaque auxForwardProp : Prop
axiom auxForwardHolds : auxForwardProp

meta def auxForwardName (p : Expr) : MetaM Name := do
  let some n := p.getAppFn.constName? | throwError "the auxiliary theorem is not a constant: {p}"
  unless (← getEnv).contains n do throwError "{n} is not in the environment it was made in"
  return n

meta def auxForwardProof : MetaM Expr := do
  let before ← saveState
  let first ← mkAuxTheorem (mkConst ``auxForwardProp) (mkConst ``auxForwardHolds) (cache := true)
  let firstName ← auxForwardName first
  let after ← saveState
  before.restore
  discard <| auxForwardName (← mkAuxTheorem (mkConst ``auxForwardProp) (mkConst ``auxForwardHolds) (cache := true))
  after.restore
  unless (← getEnv).contains firstName do throwError "{firstName} is gone from the state that made it"
  return first

elab "aux_forward" : tactic => do closeMainGoal `aux_forward (← auxForwardProof)

theorem auxForwardTactic : auxForwardProp := by aux_forward

theorem auxForwardTwice : auxForwardProp ∧ auxForwardProp := ⟨by aux_forward, by aux_forward⟩

run_meta discard auxForwardProof
