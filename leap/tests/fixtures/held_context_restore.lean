module
public meta import Lean.Elab.ElabRules
public meta import Lean.Elab.Tactic.BuiltinTactic
public meta import Lean.Elab.Parallel
public section

open Lean Elab

/-! Lean code restores an older metavariable context and then a newer one it still holds. The newer context's
elaboration state comes back with it: the tactic block it left pending runs and closes the proof. -/

opaque heldProp : Prop
axiom heldProof : heldProp

/-- A native call on the current context. -/
meta def touch : MetaM Unit := do
  let m ← Meta.mkFreshExprMVar (mkConst ``Nat)
  discard <| Meta.isDefEq m (mkNatLit 1)

/-- A proof whose tactic block waits as a pending synthetic metavariable. -/
meta def pendingProof : TermElabM Expr := do
  Term.elabTerm (← `((by exact heldProof : heldProp))) none

meta def finish (e : Expr) : TermElabM Expr := do
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

elab "newer_after_older" : term => do
  let s0 ← Term.saveState
  let e ← pendingProof
  let s1 ← Term.saveState
  s0.restore
  touch
  s1.restore
  finish e

elab "newer_after_observing" : term => do
  let held ← IO.mkRef (none : Option (Expr × Term.SavedState))
  let _ ← observing? (m := TermElabM) (α := Unit) do
    let e ← pendingProof
    held.set (some (e, ← Term.saveState))
    throwError "roll back"
  touch
  let some (e, s) ← held.get | throwError "no state"
  s.restore
  finish e

elab "newer_after_without_modifying" : term => do
  let (e, s) ← Term.withoutModifyingElabMetaStateWithInfo do
    let e ← pendingProof
    return (e, ← Term.saveState)
  touch
  s.restore
  finish e

elab "newer_after_nested" : term => do
  let s0 ← Term.saveState
  let e ← pendingProof
  let s1 ← Term.saveState
  touch
  let s2 ← Term.saveState
  s0.restore
  touch
  s1.restore
  touch
  s0.restore
  touch
  s2.restore
  touch
  s1.restore
  finish e

/-- The pending proof elaborated in a tactic. -/
meta def pendingTacticProof : Tactic.TacticM Expr := do
  Tactic.elabTermEnsuringType (← `((by exact heldProof : heldProp))) none (mayPostpone := true)

elab "newer_after_task" : tactic => do
  let s0 ← Tactic.saveState
  let e ← pendingTacticProof
  let s1 ← Tactic.saveState
  s0.restore
  discard <| Tactic.TacticM.par [(touch : Tactic.TacticM Unit)]
  s1.restore
  Tactic.closeMainGoal `newer_after_task (← finish e)

elab "newer_in_task" : tactic => do
  let results ← Tactic.TacticM.par [do
    let s0 ← Tactic.saveState
    let e ← pendingTacticProof
    let s1 ← Tactic.saveState
    s0.restore
    touch
    s1.restore
    Tactic.closeMainGoal `newer_in_task (← finish e)]
  if let [.ok (_, s)] := results then s.restore

theorem newerAfterOlder : heldProp := newer_after_older

theorem newerAfterObserving : heldProp := newer_after_observing

theorem newerAfterWithoutModifying : heldProp := newer_after_without_modifying

theorem newerAfterNested : heldProp := newer_after_nested

theorem newerAfterTask : heldProp := by newer_after_task

theorem newerInTask : heldProp := by newer_in_task
