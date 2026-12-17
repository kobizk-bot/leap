import JS.Json
import JS.Run

/-- Line-delimited programs, each evaluated in a fresh realm with the differential runner's value encoding. -/
def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  output.putStrLn "{\"ready\":true}"
  output.flush
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let response ← try
      let json ← IO.ofExcept (Lean.Json.parse line)
      let ast ← IO.ofExcept (JS.Program.ofJson json)
      let (outcome, state) := JS.runExport 100000 ast "main" []
      pure (Lean.Json.mkObj [("result", .str (outcome.serialize state))])
    catch error => pure (Lean.Json.mkObj [("error", .str error.toString)])
    output.putStrLn response.compress
    output.flush
