import Lean.Elab.Tactic.Try
open Lean Meta Elab Tactic

opaque P : Prop
axiom Pintro : P

@[try_suggestion]
def autoTryTestSuggestion (goal : MVarId) (_info : Try.Info) :
    MetaM (Array (TSyntax `tactic)) := goal.withContext do
  let ty := (← instantiateMVars (← goal.getType)).consumeMData
  if ty.isConstOf ``P then
    if (← getLCtx).findFromUserName? `h |>.isSome then
      return #[← `(tactic| exact $(mkIdent `h))]
    return #[← `(tactic| exact $(mkIdent ``Pintro))]
  return #[]

set_option debug.tactic.try.onlyUserSuggestions true
set_option autoTry.onEmptyProof true

/--
error: unsolved goals
⊢ P
---
info: Try this:
  [apply] exact Pintro
-/
#guard_msgs in
example : P := by

set_option autoTry.onEmptyProof false
set_option autoTry.onSorry true

/--
warning: declaration uses `sorry`
---
info: Try this:
  [apply] exact Pintro
-/
#guard_msgs in
example : P := by sorry

/--
warning: declaration uses `sorry`
---
info: Try this:
  [apply] exact h
-/
#guard_msgs in
example (h : P) : P := by first | sorry | exact h

elab "inspect_tactic_state " tac:tactic : tactic => do
  let goal ← getMainGoal
  let saved ← getResetInfoTrees
  evalTactic tac
  let trees ← getResetInfoTrees
  let #[.node (.ofTacticInfo info) _] := trees.toArray
    | throwError "expected the tactic's info node"
  unless info.goalsBefore == [goal] && info.mctxBefore.decls.contains goal &&
      !info.mctxBefore.eAssignment.contains goal && info.goalsAfter.isEmpty &&
      info.mctxAfter.eAssignment.contains goal do
    throwError "the tactic's before and after contexts disagree with its goal states"
  modifyInfoState fun s => { s with trees := trees.foldl (·.push ·) saved }

example (h : P) : P := by inspect_tactic_state exact h
