import LeapMeta
open Lean

#eval do
  let inherited := ({} : Options).setBool `pp.universes true
  let opts ← Leap.scopeOptions inherited #[
    ("tactic.fun_induction.unfolding", "true"),
    ("tactic.fun_induction.unfolding", "false"),
    ("maxRecDepth", "2_000"),
    ("trace.profiler.output", "\"quoted\\n\\\"value\"")]
  unless opts.getBool `pp.universes && !opts.getBool `tactic.fun_induction.unfolding &&
      opts.get `maxRecDepth (0 : Nat) == 2000 && opts.get `trace.profiler.output "" == "quoted\n\"value" do
    throw <| IO.userError "scope options lost inherited values or decoded a literal incorrectly"
  let context : Core.Context := { fileName := "test", fileMap := default, options := opts }
  unless Leap.coreOptions context == opts do
    throw <| IO.userError "Core options were not preserved"
  for entry in [("maxRecDepth", "true"), ("tactic.fun_induction.unfolding", "1"),
      ("trace.profiler.output", "unquoted"), ("Leap.unknownOption", "true")] do
    let r ← (Leap.scopeOptions opts #[entry]).toBaseIO
    unless r matches .error _ do
      throw <| IO.userError s!"invalid source option accepted: {entry}"
