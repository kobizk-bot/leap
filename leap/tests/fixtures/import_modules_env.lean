import Lean
open Lean

/-- A constant of this module alone. -/
def programOwnName : Nat := 1

/-- info: (false, (false, (0, true))) -/
#guard_msgs in
#eval show IO Unit from do
  let env ← importModules #[{ module := `Lean.Data.Json.Basic }] {}
  IO.println (env.contains ``programOwnName, (env.find? ``programOwnName).isSome, env.constants.map₂.toList.length,
    env.contains ``Lean.Json)

/-- info: (true, false) -/
#guard_msgs in
#eval show IO Unit from do
  let unloaded ← importModules #[{ module := `Lean.Meta.Instances }] {}
  enableInitializersExecution
  let loaded ← importModules (loadExts := true) #[{ module := `Lean.Meta.Instances }] {}
  IO.println ((Meta.instanceExtension.getState unloaded).instanceNames.isEmpty,
    (Meta.instanceExtension.getState loaded).instanceNames.isEmpty)

/-- info: true -/
#guard_msgs in
#eval show IO Unit from do
  match ← (importModules #[{ module := `AeneasMeta }] {}).toBaseIO with
  | .ok _ => IO.println false
  | .error _ => IO.println true

/-- info: ([], true) -/
#guard_msgs in
#eval show IO Unit from do
  enableInitializersExecution
  let env ← importModules (loadExts := true) #[{ module := `Lean }] {}
  let inputCtx := Parser.mkInputContext "def leapFoo := 1\ntheorem leapFooEq : leapFoo = 1 := rfl\n" "<input>"
  let s ← Elab.IO.processCommands inputCtx {} (Elab.Command.mkState env {} {})
  IO.println ((← s.commandState.messages.toList.mapM (·.toString)), s.commandState.env.contains `leapFoo)
