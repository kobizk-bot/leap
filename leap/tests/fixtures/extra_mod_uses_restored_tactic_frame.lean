import Lean

open Lean Elab Term Meta Tactic

/-! Lean tactic code run from a native declaration (`rt.host.command = false`, `core_state = None`) that triggers
native work in an environment it then discards (`withoutModifyingEnv'`, as `aesop` does around `rfl` / `simp`) sees
each environment as stock does straight after the restore: the restored environment lacks both the Lean-recorded and
native-recorded extra module uses, and the exported module keeps neither. -/

/-- Whether environment `env` lacks the extra module use of `mod`: recording it there traces. -/
def lacksUse (env : Environment) (mod : Name) : TermElabM Bool := withoutModifyingEnv do
  setEnv env
  let saved ← getTraceState
  let lacks : Bool ← withOptions (fun o => o.setBool `trace.extraModUses true) do
    let n := (← getTraceState).traces.size
    recordExtraModUse mod false
    return decide ((← getTraceState).traces.size > n)
  modifyTraceState fun _ => saved
  return lacks

elab "probe_tactic_restore" : tactic => do
  let (_, envNew) ← withoutModifyingEnv' do
    -- Record a Lean-side extraModUse, then enter native work (`omega`) so `take_up_before_native`
    -- logs it into a bound record layer before `withoutModifyingEnv'` restores the earlier epoch.
    recordExtraModUse `Init.Data.List.Basic false
    let e ← Term.elabTerm (← `((by omega : (1 : Nat) < 2))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    discard <| instantiateMVars e
  let restoredLacksList ← lacksUse (← getEnv) `Init.Data.List.Basic
  let restoredLacksOmega ← lacksUse (← getEnv) `Init.Omega
  let keptLacksList ← lacksUse envNew `Init.Data.List.Basic
  let keptLacksOmega ← lacksUse envNew `Init.Omega
  logInfo m!"restored lacks list={restoredLacksList} omega={restoredLacksOmega}, kept lacks list={keptLacksList} omega={keptLacksOmega}"
  evalTactic (← `(tactic| exact trivial))

theorem native_thm_restored_tactic_frame : True := by
  probe_tactic_restore
