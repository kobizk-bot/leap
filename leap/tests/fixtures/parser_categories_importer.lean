import CompPoly.Data.Bytes.Bias

open Lean in
run_cmd do
  let env ← getEnv
  for (cat, text, k) in [(`panel, "first_panel", `panelA), (`panel, "second_panel", `panelB),
      (`term, "[read_panel| first_panel]", `readPanel), (`chart, "first_chart first_panel", `chartA),
      (`chart, "second_chart second_panel", `chartB), (`term, "[read_chart| second_chart first_panel]", `readChart)] do
    match Parser.runParserCategory env cat text with
    | .error msg => throwError msg
    | .ok stx => unless stx.getKind == k do throwError "expected {k}, got {stx.getKind}"

open Lean Paint in
run_cmd do
  let env ← getEnv
  match Parser.runParserCategory env `term "[painted| first_chart second_panel]" with
  | .error msg => throwError msg
  | .ok stx => unless stx.getKind == `Paint.painted do throwError "unexpected scoped parser {stx.getKind}"
