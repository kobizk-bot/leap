import Lean.Elab.BuiltinCommand

open Lean

initialize independent : SimplePersistentEnvExtension Nat Nat ←
  registerSimplePersistentEnvExtension {
    name := `Independent.moduleSummary
    addEntryFn := Nat.add
    addImportedFn := mkStateFromImportedEntries Nat.add 0
  }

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
