module
public meta import Lean.Elab.Command
public section

open Lean Meta Elab Command

/-! Lean code adds a declaration the kernel rejects, goes back to the environment from before it and adds a corrected
declaration of the same name (as `to_dual` retries a translation with casts): the corrected one is the constant of
the name, in a command and after another declaration's. -/

opaque retriedProp : Prop
axiom retriedHolds : retriedProp
axiom retriedOther : True

meta def addRetried (name : Name) : CoreM Unit := withOptions (Elab.async.set · false) do
  let env ← getEnv
  try
    addDecl (.thmDecl { name, levelParams := [], type := mkConst ``retriedProp, value := mkConst ``retriedOther })
  catch _ =>
    setEnv env
    addDecl (.thmDecl { name, levelParams := [], type := mkConst ``retriedProp, value := mkConst ``retriedHolds })

run_meta addRetried `retriedInCommand

theorem retriedCommandUse : retriedProp := retriedInCommand

elab "retried_after " c:command : command => do
  elabCommand c
  liftCoreM <| addRetried `retriedAfterCommand

retried_after theorem retriedFirst : True := trivial

theorem retriedAfterUse : retriedProp := retriedAfterCommand
