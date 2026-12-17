module

public import Init.Ext
import all Lean.ExtraModUses
meta import Lean.CoreM

/-! An `@[ext]` theorem's `ext_iff` is proved outside the exporting context (`realizeExtIffTheorem`'s
`withoutExporting`), so the tactics of its proof record private dependencies. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

public structure ExtIffProbe where
  x : Nat
  y : Nat

@[ext] public theorem ExtIffProbe.ext' {p q : ExtIffProbe} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p; cases q; cases hx; cases hy; rfl

/--
info: Init.Coe false false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Ext false false
Init.Notation false false
Init.Notation true false
Init.Tactics false false
-/
#guard_msgs in
#eval dumpExtraModUses
