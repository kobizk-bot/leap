import LeapMeta
open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (args.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  for mod in args do
    let some idx := env.getModuleIdx? mod.toName | throw <| IO.userError s!"missing module {mod}"
    for (attr, ext) in ← Leap.grindExtensions do
      for entry in ext.ext.getModuleEntries env idx do
        let (scope, entry) := Leap.scopeOf entry
        if let .ematch thm := entry then
          if Leap.originDecl thm.origin == Leap.nameToJson `LeapZeroFixture.not_mem_zero ||
              Leap.originDecl thm.origin == Leap.nameToJson `LeapZeroFixture.noZero_zero then
            let text := Leap.grindRecord attr scope entry
            let decoded ← IO.ofExcept <| Leap.grindEntryOfJson env (← IO.ofExcept (Json.parse text))
            let (_, decoded) := Leap.scopeOf decoded
            let .ematch thm' := decoded | throw <| IO.userError "decoded entry is not an e-matching theorem"
            unless thm.patterns == thm'.patterns do
              throw <| IO.userError "imported stock theorem patterns changed in record round trip"
            IO.println text
