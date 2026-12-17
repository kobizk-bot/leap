module

public import Mathlib.Tactic.Attr.Register
import all Lean.ExtraModUses
meta import Lean.CoreM

/-! Gives `functor_norm` to `Nat.add_zero`, a declaration of another module: an indirect module use for the importers,
and here a dependency on the declaration's module, exported since the attribute is global and the declaration public
(`elabAttr`'s `recordExtraModUseFromDecl`). -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

attribute [functor_norm] Nat.add_zero

/--
info: Init.Coe false false
Init.Core true false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Notation false false
Mathlib.Tactic.Attr.Register false false
-/
#guard_msgs in
#eval dumpExtraModUses
