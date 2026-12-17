import Lean.Elab.Tactic.Basic
import Lean.Elab.Command
import Lean.AddDecl

open Lean Meta Elab Tactic

def queryCountdown : Nat → Nat
  | 0 => 0
  | n+1 => queryCountdown n

elab "stageQuery " n:num mode:ident : tactic => do
  let some parent ← Term.getDeclName? | throwError "expected declaration"
  let name := parent ++ `auxiliary
  let ty ← mkEq (mkApp (mkConst ``queryCountdown) (mkNatLit 30000)) (mkNatLit 0)
  let proof ← mkEqRefl (mkNatLit 0)
  let deferred := mode.getId == `deferred
  -- Catch inside CoreM so tactic backtracking does not restore the old environment.
  let action : CoreM Bool := do
    try
      withOptions (fun o => Elab.async.set (maxHeartbeats.set o n.getNat) deferred) do
        addDecl (.thmDecl { name, levelParams := [], type := ty, value := proof })
      return true
    catch _ => return false
  let returned ← liftM action
  let expected := n.getNat != 100
  unless returned == (deferred || expected) do throwError "unexpected addDecl result"
  let _ ← getConstInfo name
  let env ← getEnv
  unless (Kernel.check env {} (mkConst name)).isOk == expected do
    throwError "first kernel query disagrees for {name}"
  unless (env.toKernelEnv.find? name).isSome == expected do
    throwError "checked environment disagrees for {name}"
  (← getMainGoal).assign (mkConst ``True.intro)
  replaceMainGoal []

theorem caughtLow : True := by stageQuery 100 immediate
theorem restoredHigh : True := by stageQuery 20000 deferred
theorem explicitZero : True := by stageQuery 0 deferred

run_meta do
  let env ← getEnv
  for (name, expected) in [(`caughtLow.auxiliary, false), (`restoredHigh.auxiliary, true), (`explicitZero.auxiliary, true)] do
    unless (env.toKernelEnv.find? name).isSome == expected && (Kernel.check env {} (mkConst name)).isOk == expected do
      throwError "wrong published declaration {name}"
