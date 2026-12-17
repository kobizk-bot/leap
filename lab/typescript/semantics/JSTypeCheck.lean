import JS.Types.Check
import JS.Types.Json

open JS JS.Types

/-- `jstypecheck TYPED.json`: type checks a typed program from `ts2ast.ts --typed`. Prints each
export of its entry module with its type, or the type error as `file:line:column: message` with
exit status 1. -/
def main (args : List String) : IO UInt32 := do
  try
    let [file] := args | throw (IO.userError "usage: jstypecheck TYPED.json")
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
    let tp ← IO.ofExcept (TypedProgram.ofJson json)
    match typecheck tp with
    | .ok (D, _) =>
      for (name, t) in tp.entryExports D do IO.println s!"{name}: {t}"
      return 0
    | .error e =>
      IO.println (tp.format e)
      return 1
  catch e =>
    IO.eprintln e.toString
    return 2
