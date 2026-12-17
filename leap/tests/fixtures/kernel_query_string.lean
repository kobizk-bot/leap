module
public meta import Lean.Elab.Command
public section

open Lean

run_meta do
  let env ← getEnv
  let literal := mkStrLit "λ"
  let .ok ty := Kernel.check env {} literal | throwError "could not infer a string literal"
  unless ty == mkConst ``String do throwError "unexpected string literal type"
  let .ok value := Kernel.whnf env {} literal | throwError "could not normalize a string literal"
  let .ok true := Kernel.isDefEq env {} literal value | throwError "string literal differs from its normal form"
