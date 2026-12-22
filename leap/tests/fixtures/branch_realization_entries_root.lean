import CompPoly.Data.Bytes.Bias
import Lean.Elab.Command

open Lean Meta in
run_meta do
  let env ← getEnv
  let some i := env.getModuleIdx? `CompPoly.Data.Bytes.Bias | throwError "no module"
  let n := `base.entry
  let congr := (congrKindsExt.toEnvExtension.getState env).importedEntries[i.toNat]!
  let induct := (funIndInfoExt.toEnvExtension.getState env).importedEntries[i.toNat]!
  logInfo m!"constant {(env.find? n).isSome}, congruence entries {(congr.filter (·.1 == n)).size}, \
    induction entries {(induct.filter (·.1 == n)).size}"
