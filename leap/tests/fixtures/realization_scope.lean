import Lean
open Lean Meta

deriving instance TypeName for Nat
deriving instance TypeName for Name

def anchor := 42

run_meta do
  discard <| mkFreshUserName `before
  let next := (← getThe Core.State).nextMacroScope
  realizeConst ``anchor `anchor.checked do
    withOptions (fun o => o.setBool `pp.universes true) do
      discard <| inferType (mkConst ``anchor)
    let ctx ← readThe Core.Context
    guard (ctx.quotContext == .anonymous)
    guard (ctx.currMacroScope == firstFrontendMacroScope)
    guard ((← getThe Core.State).nextMacroScope == firstFrontendMacroScope + 1)
    let name ← mkFreshUserName `x
    guard (name == addMacroScope .anonymous `x (firstFrontendMacroScope + 1))
    addDecl (.thmDecl { name := `anchor.checked, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro })
  guard ((← getThe Core.State).nextMacroScope == next)

def equationScope (x : Option Nat) : Nat :=
  match x with
  | none => 0
  | some y => y

run_meta do
  discard <| mkFreshUserName `caller
  let next := (← getThe Core.State).nextMacroScope
  let some eqs ← getEqnsFor? ``equationScope | failure
  guard (eqs.size == 2)
  guard ((← getThe Core.State).nextMacroScope == next)

run_meta do
  let env ← (← getEnv).enableRealizationsForConst (← getOptions) ``anchor
  setEnv env
  discard <| mkFreshUserName `caller
  let next := (← getThe Core.State).nextMacroScope
  let name ← realizeValue ``anchor (17 : Nat) do
    withOptions (fun o => o.setBool `pp.universes true) do
      discard <| inferType (mkConst ``anchor)
      let ctx ← readThe Core.Context
      guard (ctx.quotContext == .anonymous)
      guard (ctx.currMacroScope == firstFrontendMacroScope)
      guard ((← getThe Core.State).nextMacroScope == firstFrontendMacroScope + 1)
      mkFreshUserName `value
  guard (name == addMacroScope .anonymous `value (firstFrontendMacroScope + 1))
  guard ((← getThe Core.State).nextMacroScope == next)
