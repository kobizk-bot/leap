module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Term.TermElabM
public meta import Lean.Meta.Closure

public section

namespace CallbackEnv

open Lean Meta Elab Tactic

elab "closeWithCallbackProof" : tactic => do
  let proof ← mkAuxTheorem (mkConst ``True) (mkConst ``True.intro) (cache := false)
  (← getMainGoal).assign proof
  replaceMainGoal []

elab "addDiscardedCallbackProof" : tactic =>
  addDecl (.thmDecl {
    name := `CallbackEnv.nestedAuxProof.discarded
    levelParams := []
    type := mkConst ``True
    value := mkConst ``True.intro })

elab "testNestedCallbackProofs" : tactic => do
  let discarded := `CallbackEnv.nestedAuxProof.discarded
  withoutModifyingEnv do
    evalTactic (← `(tactic| addDiscardedCallbackProof))
    unless (← getEnv).contains discarded do
      throwError "the first callback did not publish its declaration"
  evalTactic (← `(tactic| closeWithCallbackProof))
  if (← getEnv).contains discarded then
    throwError "the second callback brought back the discarded declaration"

theorem nestedAuxProof : True := by
  testNestedCallbackProofs

elab "#bump_forwarded_height" : command => do
  modifyEnv fun env =>
    setDefHeightOverride env ``nestedAuxProof (getMaxHeight env (mkConst ``nestedAuxProof) + 1)

elab "#test_forwarded_state" : command => Elab.Command.liftCoreM do
  let bump := liftCommandElabM <| Elab.Command.elabCommand (← `(command| #bump_forwarded_height))
  let check (height : UInt32) : CoreM Unit := do
    unless getMaxHeight (← getEnv) (mkConst ``nestedAuxProof) == height do
      throwError "expected definition height {height}"
  withoutModifyingEnv do
    bump
    check 1
  check 0
  modifyEnv (setDefHeightOverride · ``nestedAuxProof 5)
  bump
  check 6
  withoutModifyingEnv do
    bump
    check 7
  check 6

#test_forwarded_state

elab "#check_retained_forwarded_state" : command => do
  unless getMaxHeight (← getEnv) (mkConst ``nestedAuxProof) == 6 do
    throwError "the outer command lost its retained extension state"

#check_retained_forwarded_state

end CallbackEnv
end
