import CompPoly.Data.Bytes.Bias
import Lean.Elab.PreDefinition.WF.Eqns

open Lean Elab in
run_meta do
  let env ← getEnv
  let describe (n : Name) : String := match WF.eqnInfoExt.find? env n with
    | some i => s!"{i.declNames} {i.declNameNonRec} {i.argsPacker.varNamess} {i.fixedParamPerms.numFixed} {i.levelParams}"
    | none => "none"
  logInfo m!"half: {describe ``wfHalf}"
  logInfo m!"down: {describe (mkPrivateNameCore `CompPoly.Data.Bytes.Bias `wfDown)}"
