module
public import CompPoly.Data.Bytes.Bias
public meta import Lean.Meta.Basic
public section

/-! Lean code that imports a module the current module does not see (`importModules`, as a program such as stock's
metadata exporter does) reads that module's constants off its `ModuleData` (`constNames`, `constants`), which are the
module's whoever reads them. -/

open Lean in
run_meta do
  let env ← importModules #[{ module := `Mathlib.Logic.Equiv.Basic }] {}
  let some i := env.getModuleIdx? `Mathlib.Logic.Equiv.Basic | throwError "no module"
  let data := env.header.moduleData[i.toNat]!
  logInfo m!"toPerm listed: {data.constNames.contains `Function.Involutive.toPerm} {data.constNames.size == data.constants.size}"
