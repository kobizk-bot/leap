module

public import Lean.Elab.BuiltinCommand
public meta import Lean.Meta.Tactic.LibrarySearch
import CompPoly.Fields.BN254

open Lean Meta LibrarySearch

/--
error: Processing failure with LibraryVisibility.needsHidden in CompPoly.Fields.BN254:
  Unknown constant `LibraryVisibility.Hidden`

Note: A public declaration `LibraryVisibility.Hidden` exists but is imported privately; consider adding `public import CompPoly.Fields.BN254`.
-/
#guard_msgs in
run_meta do
  withExporting do
    guard (← getEnv).isExporting
    guard ((← getEnv).find? `LibraryVisibility.Hidden).isNone
    let stars := (← getStarLemmas).map Prod.fst
    guard (stars.contains `LibraryVisibility.visible)
    guard (!stars.contains `LibraryVisibility.needsHidden)
