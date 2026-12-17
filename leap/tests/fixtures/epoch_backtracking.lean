module
public meta import Lean.Elab.Command

open Lean Meta

/-! Lean code that backtracks over environments many times while looking up the constants it keeps: each round
keeps one declaration and drops three, through `withoutModifyingEnv`, a restored `saveState` and a failing
`observing?`. Each kept declaration extends an environment that the round restored. -/

meta def natDecl (n : Name) (v : Nat) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit v, hints := .abbrev, safety := .safe }

/-- info: kept 3000, dropped 9000 -/
#guard_msgs in
run_meta do
  let rounds := 3000
  for i in [0:rounds] do
    let keep := Name.mkSimple s!"epochKeep{i}"
    addDecl (natDecl keep i)
    withoutModifyingEnv <| addDecl (natDecl (.mkSimple s!"epochDropA{i}") i)
    let saved ← saveState
    addDecl (natDecl (.mkSimple s!"epochDropB{i}") i)
    saved.restore
    discard <| observing? (α := Unit) do
      addDecl (natDecl (.mkSimple s!"epochDropC{i}") i)
      throwError "backtrack"
    let env ← getEnv
    unless env.contains `epochKeep0 && env.contains keep do throwError "lost a kept declaration in round {i}"
    if env.contains (.mkSimple s!"epochDropA{i}") || env.contains (.mkSimple s!"epochDropB{i}")
        || env.contains (.mkSimple s!"epochDropC{i}") then
      throwError "kept a dropped declaration in round {i}"
    discard <| getConstInfo (.mkSimple s!"epochKeep{i / 2}")
  let env ← getEnv
  let kept := (List.range rounds).filter fun i => env.contains (.mkSimple s!"epochKeep{i}")
  let dropped := (List.range rounds).filter fun i =>
    !env.contains (.mkSimple s!"epochDropA{i}") && !env.contains (.mkSimple s!"epochDropB{i}")
      && !env.contains (.mkSimple s!"epochDropC{i}")
  logInfo m!"kept {kept.length}, dropped {3 * dropped.length}"

example : epochKeep2999 = 2999 := rfl
