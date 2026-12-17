module
public meta import Lean.Elab.Command
public meta import Lean.Meta.Coe

@[coe_decl] public abbrev coeDeclFixture (n : Nat) : Nat := n

run_meta do
  unless Lean.Meta.isCoeDecl (← Lean.getEnv) `coeDeclFixture do
    throwError "coercion declaration tag is missing in the current module"
