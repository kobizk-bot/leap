module

import all CompPoly.Data.Bytes.Bias
public meta import Lean.Elab.Command
public meta import Lean.ExtraModUses

open Lean in
run_meta do
  let env ← getEnv
  let some i := env.getModuleIdx? `CompPoly.Data.Bytes.Bias | throwError "no module"
  let uses := getExtraModUses env i
  logInfo m!"private Init.Omega uses {(uses.filter fun e => e.module == `Init.Omega && !e.isExported && !e.isMeta).size}"
