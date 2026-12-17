import CompPoly.Data.Bytes.Bias
import Lean.Elab.PreDefinition.PartialFixpoint.Eqns

open Lean Elab in
run_meta do
  let env ← getEnv
  match PartialFixpoint.eqnInfoExt.find? env ``pfLoop with
  | some i => logInfo m!"pf: {i.declNames} {i.declNameNonRec} {i.fixedParamPerms.numFixed} {i.fixpointType.size} {i.levelParams}"
  | none => logInfo m!"pf: none"
