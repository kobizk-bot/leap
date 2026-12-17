module
public import CompPoly.Bivariate.Bytes
public meta import Lean.Elab.Command
public meta import Lean.Meta.Coe

run_meta do
  unless Lean.Meta.isCoeDecl (← Lean.getEnv) `coeDeclFixture do
    throwError "coercion declaration tag is missing from the imported module"
