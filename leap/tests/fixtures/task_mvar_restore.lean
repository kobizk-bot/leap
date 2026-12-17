module
public meta import Lean.Elab.ElabRules
public meta import Lean.Elab.Parallel
public section

open Lean Elab Tactic

elab "restore_task_proof" : tactic => do
  let [.ok (_, finished)] ← TacticM.par [do
    let goal ← getMainGoal
    let n ← Meta.mkFreshExprMVar (mkConst ``Nat)
    let proof ← Meta.whnf (mkApp (mkConst ``Nat.le.refl) n)
    unless ← Meta.isDefEq n (mkNatLit 1) do
      throwError "could not assign the proof argument"
    goal.assign proof
    setGoals []] | throwError "proof task failed"
  let restoreProof : TacticM Unit := do
    finished.restore
    let m ← Meta.mkFreshExprMVar (mkConst ``Nat)
    discard <| Meta.isDefEq m (mkNatLit 0)
  let [.ok _, .ok (_, restored)] ← TacticM.par [restoreProof, restoreProof]
    | throwError "restoring the proof task failed"
  restored.restore

theorem restoredTaskProof : 1 ≤ 1 := by restore_task_proof
