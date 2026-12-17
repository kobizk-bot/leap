import JS.Json
import JS.Run

open JS

/-- The thrown object's constructor name, for runtime-negative conformance tests; getters on the
way run with the given fuel. -/
def exceptionType (fuel : Nat) (state : State) (v : Value) : Option String :=
  let call := callFunction fuel
  let readType : M Value := do
    let .object l := v | pure .undefined
    getV call (← getProp call l (JSString.ofString "constructor")) (JSString.ofString "name")
  match (readType.run state).run with
  | (.ok (.string name), _) => some name.toString
  | _ => none

/-- Structured module completion reporting, including user-defined error constructors, with the
output trace. -/
def moduleOutcome (fuel : Nat) (state : State) (outcome : Outcome) : Lean.Json :=
  let output : Lean.Json := .arr (state.host.output.map fun line => .str line.toString)
  match outcome with
  | .value _ => Lean.Json.mkObj [("status", .str "completed"), ("output", output)]
  | .exception v => Lean.Json.mkObj [
      ("status", .str "threw"), ("value", .str (JS.serialize state 8 v)),
      ("errorType", (exceptionType fuel state v).elim .null Lean.Json.str), ("output", output)]
  | .pending => Lean.Json.mkObj [("status", .str "pending"), ("output", output)]
  | .outOfFuel => Lean.Json.mkObj [("status", .str "out-of-fuel")]
  | .unsupported what => Lean.Json.mkObj [("status", .str "unsupported"), ("reason", .str what)]
  | .limit what => Lean.Json.mkObj [("status", .str "limit"), ("reason", .str what)]

def main (args : List String) : IO UInt32 := do
  try
    let [file, entry, fuel] := args | throw (IO.userError "usage: jsrun PROGRAM.json EXPORT|--module FUEL")
    let some fuel := fuel.toNat? | throw (IO.userError "fuel must be a natural number")
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
    let ast ← IO.ofExcept (Program.ofJson json)
    let (outcome, state) := if entry == "--module" then runModule fuel ast else runExport fuel ast entry []
    IO.println (if entry == "--module" then (moduleOutcome fuel state outcome).compress else outcome.serializeRun state)
    return 0
  catch e =>
    IO.eprintln e.toString
    return 1
