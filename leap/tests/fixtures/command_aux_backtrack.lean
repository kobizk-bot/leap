import Lean.Elab.Command
import Lean.Elab.Tactic

open Lean Meta Elab Command Tactic

-- A custom command elaborates tactics that create an auxiliary matcher, then backtracks across a nested
-- `elabTerm` call (which runs `commit_command_aux`), and finally calls `addDecl` referencing the matcher.
elab "run_custom_thm " decl:ident " : " ty:term " := " "by " ts:tacticSeq : command =>
  liftTermElabM do
    let target ← instantiateMVars (← Term.elabType ty)
    let proof ← mkFreshExprMVar target
    let goals ← Tactic.run proof.mvarId! (withoutRecover (evalTactic ts))
    Term.synthesizeSyntheticMVarsNoPostponing
    unless goals.isEmpty do throwError "unsolved goals"
    addDecl (.thmDecl {
      name := decl.getId
      levelParams := []
      type := target
      value := ← instantiateMVars proof
    })

run_custom_thm custom_matcher_after_backtrack : ∀ (p : Option Nat), p = p := by
  intro p
  let spec : Option Nat → Prop := fun q =>
    match q with
    | none => 0 = 0
    | some 0 => 1 = 1
    | some (n + 1) => n = n
  have ih : ∀ q, spec q → spec q := fun _ h => h
  try
    run_tac do
      discard <| Lean.Elab.Term.elabTerm (← `(Nat.zero)) none
    fail "force rollback"
  have goal : spec p := by
    cases p with
    | none => rfl
    | some n => cases n <;> rfl
  have _ := ih p goal
  rfl

#check @custom_matcher_after_backtrack

run_meta do
  let env ← getEnv
  for (n, _) in env.constants.map₂.toList do
    if n == `match_1 || n == `_proof_1 then
      throwError "unprefixed command auxiliary declaration: {n}"
