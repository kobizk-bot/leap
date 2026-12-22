import Lean

open Lean

initialize delayedScope : ScopedEnvExtension Nat Nat Nat ←
  registerScopedEnvExtension {
    mkInitial := pure 0
    ofOLeanEntry := fun s n => pure (s + n)
    toOLeanEntry := id
    addEntry := fun s n => 10 * s + n
    finalizeImport := fun n => n * 2
  }

initialize customScope : SimpleScopedEnvExtension Nat Nat ←
  registerSimpleScopedEnvExtension {
    initial := 0
    addEntry := fun s n => 10 * s + n
    importGlobals := ScopedEnvExtension.addImportedGlobals (pure 100) (fun s n => pure (s + n))
      (fun s n => 10 * s + n)
  }

initialize customFullScope : ScopedEnvExtension Nat Nat Nat ←
  registerScopedEnvExtension {
    mkInitial := pure 0
    ofOLeanEntry := fun s n => pure (s + n)
    toOLeanEntry := id
    addEntry := fun s n => 10 * s + n
    importGlobals := fun _ => pure 7
    finalizeImport := fun n => n * 2
  }

initialize independent : SimplePersistentEnvExtension Nat Nat ←
  registerSimplePersistentEnvExtension {
    name := `Independent.moduleSummary
    addEntryFn := Nat.add
    addImportedFn := mkStateFromImportedEntries Nat.add 0
  }

initialize summarized : SimpleScopedEnvExtension Nat Nat ←
  registerSimpleScopedEnvExtensionWithSummaries (ι := Nat) {
    name := Lean.addMacroScope `Example `total 42
    initial := 0
    addEntry := Nat.add
  } (fun _ es => 100 + es.sum)
    (fun s inputs => pure <| inputs.foldl (fun n p => n + p.1.getD 0) s)

-- A failed registration must leave the existing extension in place.
initialize do
  let before ← persistentEnvExtensionsRef.get
  try
    let _ : SimplePersistentEnvExtension Nat Nat ←
      registerSimplePersistentEnvExtension {
        name := `Independent.moduleSummary
        addEntryFn := Nat.add
        addImportedFn := mkStateFromImportedEntries Nat.add 0
      }
    throw (IO.userError "duplicate registration succeeded")
  catch e =>
    unless e.toString == "invalid environment extension, 'Independent.moduleSummary' has already been used" do
      throw e
  unless (← persistentEnvExtensionsRef.get).size == before.size do
    throw (IO.userError "failed registration changed the extension registry")
