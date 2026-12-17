module
public import Mathlib.Logic.Equiv.Basic
public meta import Lean.Environment
public section

/-! Lean code reads an imported module's constants off its `ModuleData` (`constNames`), as ImportGraph's and stock's
metadata exporter do. -/

open Lean in
run_meta do
  let env ← getEnv
  let some i := env.getModuleIdx? `Mathlib.Logic.Equiv.Basic | throwError "no module"
  let data := env.header.moduleData[i.toNat]!
  logInfo m!"toPerm listed: {data.constNames.contains ``Function.Involutive.toPerm}"
