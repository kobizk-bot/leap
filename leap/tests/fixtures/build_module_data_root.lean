module
public import CompPoly.Data.Classes.LawfulBEq
public meta import Lean.Meta.Basic
public section

/-! Lean code that imports a build module the current module does not see (`importModules`) reads its constants off
its `ModuleData` (`constNames`, `constants`), which are the module's whoever reads them. -/

open Lean in
run_meta do
  let env ← importModules #[{ module := `CompPoly.Data.Bytes.Bias }] {}
  let some i := env.getModuleIdx? `CompPoly.Data.Bytes.Bias | throwError "no module"
  let data := env.header.moduleData[i.toNat]!
  logInfo m!"listed: {data.constNames.contains `buildModuleDataConst} {data.constNames.size == data.constants.size}"
