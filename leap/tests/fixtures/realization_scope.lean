import Lean
open Lean Meta

def anchor := 42

run_meta do
  discard <| mkFreshUserName `before
  let next := (← getThe Core.State).nextMacroScope
  realizeConst ``anchor `anchor.checked do
    let ctx ← readThe Core.Context
    guard (ctx.quotContext == .anonymous)
    guard (ctx.currMacroScope == firstFrontendMacroScope)
    guard ((← getThe Core.State).nextMacroScope == firstFrontendMacroScope + 1)
    let name ← mkFreshUserName `x
    guard (name == addMacroScope .anonymous `x (firstFrontendMacroScope + 1))
    addDecl (.thmDecl { name := `anchor.checked, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro })
  guard ((← getThe Core.State).nextMacroScope == next)
