import Lean

open Lean Elab Term Meta Command

/-! Lean code that runs native work in an environment it then discards (`withoutModifyingEnv'`, as well-founded
recursion's `mkFix` runs the decreasing proofs) sees each environment as stock does: the restored one lacks the extra
module use the native `omega` recorded, the discarded one keeps it, and `copyExtraModUses` carries it over. -/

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

elab "probe_uses" : command => liftTermElabM do
  let (_, envNew) ← withoutModifyingEnv' do
    let e ← Term.elabTerm (← `((by omega : (1 : Nat) < 2))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    discard <| instantiateMVars e
  let restoredLacks ← lacksOmega (← getEnv)
  let keptLacks ← lacksOmega envNew
  modifyEnv (copyExtraModUses envNew)
  let copiedLacks ← lacksOmega (← getEnv)
  logInfo m!"restored lacks {restoredLacks}, kept lacks {keptLacks}, copied lacks {copiedLacks}"

probe_uses
