module
public meta import Lean.Elab.Command
public section

open Lean

run_meta do
  let large : Nat := 18446744073709551616
  let expr := mkBVar 0
  unless expr.hasLooseBVar 0 && !expr.hasLooseBVar large do
    throwError "invalid bound variable lookup"
  unless expr.lowerLooseBVars 0 1 == expr && expr.liftLooseBVars 0 large == expr do
    throwError "unexpected shift of a bound variable"

  let env := (← getEnv).toKernelEnv
  let type := mkSort Level.one
  let types := [{ name := `WideParameterCount, type, ctors := [{ name := `WideParameterCount.mk, type := mkConst `WideParameterCount }] }]
  unless (env.addDeclCore 0 0 (.inductDecl [] 0 types false) none).isOk do
    throwError "kernel refused the zero-parameter declaration"
  if (env.addDeclCore 0 0 (.inductDecl [] large types false) none).isOk then
    throwError "kernel accepted an out-of-range parameter count"
