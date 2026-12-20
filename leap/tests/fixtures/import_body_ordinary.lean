module

public import CompPoly.Bivariate.Bytes
meta import Lean.Meta.Check
meta import Lean.AddDecl

open Lean Meta

-- Submit the raw proof to the kernel. Elaborating `rfl` against the goal would already
-- fail in the elaborator and would not exercise the kernel's import view.
private meta def checkRefl (name target : Name) : MetaM Unit := do
  let nat := mkConst ``Nat
  let seven := mkNatLit 7
  addDecl <| .thmDecl {
    name
    levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) nat (mkConst target) seven
    value := mkApp2 (mkConst ``Eq.refl [1]) nat seven
  }

run_meta withOptions (Elab.async.set · false) do
  let env ← getEnv
  let accepted ← try
    checkRefl `fixtureHiddenRefl ``fixtureHidden
    pure true
  catch _ =>
    pure false
  setEnv env
  if accepted then throwError "the imported definition unfolded in the kernel"
  checkRefl `fixtureExposedRefl ``fixtureExposed
