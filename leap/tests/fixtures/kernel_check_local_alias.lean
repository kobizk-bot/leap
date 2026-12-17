import Lean

open Lean Meta Elab Tactic

elab "checkLocal" : tactic => withMainContext do
  let n ← getFVarFromUserName `n
  let i ← getFVarFromUserName `i
  let g ← (← getMainGoal).replaceLocalDeclDefEq n.fvarId! (mkConst ``Nat)
  g.withContext do
    checkWithKernel i
    if let .ok _ := Kernel.check (← getEnv) {} n then
      throwError "expected the kernel to reject an unbound local"
  replaceMainGoal [g]

example (n : id Nat) (i : Fin n) : i = i := by
  checkLocal
  rfl
