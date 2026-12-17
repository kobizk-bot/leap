import JS

open JS

private def call : CallFn := JS.callFunction 10000

/-- TestIntegrityLevel (§7.3.16) examines array length even without writable indexed data. -/
private def frozenLengthChecks : M Unit := do
  for accessor in [false, true] do
    let array ← allocArray []
    if accessor then
      definePropertyOrThrow call array (.ofNat 0) { get := some .undefined }
    modifyObj array fun o => { o with extensible := false }
    let frozen ← Builtins.Object.testIntegrityLevel true call .undefined [.object array]
    unless frozen == .bool false do unsupported "writable length must prevent frozen integrity"
    let _ ← Builtins.Object.setIntegrityLevel true call .undefined [.object array]
    unless (← getOwnProperty? array lengthKey).any (fun p => p matches .data _ false _ _) do
      unsupported "freezing must make array length non-writable"

#eval show IO Unit from do
  match (frozenLengthChecks.run initialState).run.1 with
  | .ok () => pure ()
  | _ => throw (IO.userError "TestIntegrityLevel array length regression")
