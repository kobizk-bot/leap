import Lean
open Lean

/-- The messages of Lean's frontend run on `input` in `env`. -/
def frontendMessages (env : Environment) (input : String) : IO (List String) := do
  let s ← Elab.IO.processCommands (Parser.mkInputContext input "<input>") {} (Elab.Command.mkState env {} {})
  s.commandState.messages.toList.mapM (·.toString)

/-- info: ([], ([], [])) -/
#guard_msgs in
#eval show IO Unit from do
  enableInitializersExecution
  let env ← importModules (loadExts := true) #[{ module := `Init }] {}
  let first ← frontendMessages env "def q : List System.FilePath := [System.FilePath.mk \"a\"]\ndef widgetDir : System.FilePath := \"widget\"\n"
  let second ← frontendMessages env "def widgetDir : System.FilePath := \"widget\"\n"
  let declarations ← frontendMessages env "abbrev Field := Nat\nstructure Dep where\n  n : Field\ndef readDep : Field := (Dep.mk 7).n\n"
  IO.println (first, second, declarations)
