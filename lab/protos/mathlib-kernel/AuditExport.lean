import Export

open Lean

-- Export every safe, total declaration, including internal helper declarations.
-- The sidecar audit checks that the exporter actually visited every selected root.
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := args.toArray.map fun name => { module := name.toName }
  let env ← importModules modules {}
  let entries := env.constants.toList
  let roots := entries.filterMap fun (name, info) =>
    if info.isUnsafe || info.isPartial then none else some name
  let roots := roots.toArray.qsort Name.quickLt
  let stderr ← IO.getStderr
  stderr.putStrLn <| Json.compress <| Json.mkObj [
    ("phase", toJson "imported"),
    ("environment_constants", toJson entries.length),
    ("selected_safe_total_roots", toJson roots.size),
    ("excluded_unsafe_or_partial", toJson (entries.length - roots.size))]
  M.run env do
    initState env
    dumpMetadata
    for name in roots do
      modify fun st => { st with noMDataExprs := {} }
      dumpConstant name
    let state ← get
    let missing := roots.filter fun name => !state.visitedConstants.contains name
    stderr.putStrLn <| Json.compress <| Json.mkObj [
      ("phase", toJson "exported"),
      ("visited_constants", toJson state.visitedConstants.size),
      ("missing_selected_roots", toJson missing.size),
      ("missing_sample", toJson (missing.toList.take 20 |>.map Name.toString)),
      ("elided_constants", toJson state.elidedConstants.size)]
    unless missing.isEmpty do
      throw <| IO.userError "export did not visit every selected declaration"
