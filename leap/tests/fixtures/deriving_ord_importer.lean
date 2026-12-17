module
public meta import Lean.Elab.Command
public import CompPoly.Bivariate.Bytes

open Lean Elab Command Meta

/-! The matchers the producer's deriving handlers registered reach its importers. -/

/-- info: [DerivedColor.match_on_same_ctor, DerivedTree.match_on_same_ctor] -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `CompPoly.Bivariate.Bytes | throwError "no producer"
  let names := (Match.Extension.extension.getModuleEntries env idx).map (·.name.eraseMacroScopes)
  logInfo m!"{names.qsort Name.lt}"
