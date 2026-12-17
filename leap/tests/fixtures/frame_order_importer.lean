module
public meta import Lean.Elab.Command
public import CompPoly.Bivariate.Bytes

open Lean Elab Command Meta

/-! The producer's frame's entries reach its importers in the order they were made: the newer instance is found. -/

example : (inferInstance : OrderPick Nat).v = 2 := rfl

/-- info: [orderPickA, orderPickB] -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `CompPoly.Bivariate.Bytes | throwError "no producer"
  let names := (instanceExtension.ext.getModuleEntries env idx).filterMap fun
    | .global e => e.globalName?
    | .scoped _ e => e.globalName?
  logInfo m!"{names.toList}"
