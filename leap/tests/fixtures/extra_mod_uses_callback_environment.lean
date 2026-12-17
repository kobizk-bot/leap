import Lean

open Lean Elab Term Meta Command

/-! A Lean elaborator the native elaborator calls back reads its own environment as stock does: an earlier Core run
of the command recorded an extra module use (the native `omega`'s) in an environment the command then went back from,
and the callback, in a later Core run on the environment before, does not see it. -/

/-- Whether environment `env` lacks the extra module use of `Init.Omega`: recording it there traces. -/
def lacksOmega (env : Environment) : TermElabM Bool := withoutModifyingEnv do
  setEnv env
  let saved ← getTraceState
  let lacks : Bool ← withOptions (fun o => o.setBool `trace.extraModUses true) do
    let n := (← getTraceState).traces.size
    recordExtraModUse `Init.Omega false
    return decide ((← getTraceState).traces.size > n)
  modifyTraceState fun _ => saved
  return lacks

elab "omega_lacks" : term => do
  logInfo m!"callback lacks {← lacksOmega (← getEnv)}"
  return mkConst ``Nat.zero

elab "probe_callback" : command => do
  let env0 ← getEnv
  liftTermElabM do
    let e ← Term.elabTerm (← `((by omega : (1 : Nat) < 2))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    discard <| instantiateMVars e
  let envOmega ← getEnv
  setEnv env0
  liftTermElabM do
    let e ← Term.elabTerm (← `((omega_lacks : Nat))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    discard <| instantiateMVars e
  setEnv envOmega
  liftTermElabM do
    logInfo m!"kept lacks {← lacksOmega (← getEnv)}"

probe_callback
