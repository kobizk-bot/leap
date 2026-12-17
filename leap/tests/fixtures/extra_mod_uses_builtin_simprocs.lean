module

public meta import Lean.Meta.Tactic.Grind.SimpUtil
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Simp.Main
import all Lean.ExtraModUses
meta import Lean.CoreM

/-! `grind`'s own simprocs are Lean's builtin simproc declarations (`builtin_simproc_decl`), which `recordSimpUses`
does not record (`isBuiltinSimproc`): a `simp` run with them records no dependency on their module. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

open Lean Meta Elab Tactic in
theorem builtinSimprocProbe (p : Prop) (h : p) : ¬¬p := by
  run_tac do
    let ctx ← Simp.mkContext (simpTheorems := #[])
    let (some g, _) ← simpTarget (← getMainGoal) ctx (← Grind.getSimprocs) | throwError "closed"
    replaceMainGoal [g]
  exact h

/--
info: Init.Coe false false
Init.Data.Array.Basic false false
Init.Data.List.Basic false false
Init.Data.List.Notation false false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.Tactics false false
Lean.Exception false false
-/
#guard_msgs in
#eval dumpExtraModUses
