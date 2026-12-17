import CompPoly.Multilinear.Unique
import CompPoly.Data.Classes.LawfulBEq
import Lean.Meta.Basic

open Lean in
run_meta do
  let env ← getEnv
  for m in [`CompPoly.Data.Classes.LawfulBEq, `CompPoly.Multilinear.Unique] do
    let some i := env.getModuleIdx? m | throwError "no module {m}"
    logInfo m!"{m}: {env.header.moduleData[i.toNat]!.constNames.contains ``myNe.eq_def}"
