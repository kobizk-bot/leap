module

import CompPoly.Bivariate.Bytes
meta import Lean.Meta.WHNF

open Lean Meta

run_meta do
  for (name, other) in [(``fixtureLeft, ``fixtureRight), (``fixtureRight, ``fixtureLeft)] do
    let some (.defnInfo d) := (← getEnv).find? name
      | throwError "expected an exported definition for {name}"
    unless d.safety == .unsafe && d.all.length == 2 do
      throwError "expected a mutual unsafe definition for {name}"
    let some value ← unfoldDefinition? (mkApp (mkConst name) (mkNatLit 0)) (ignoreTransparency := true)
      | throwError "missing body of {name}"
    unless value.getAppFn.isConstOf other do
      throwError "unexpected unfolded body of {name}"
