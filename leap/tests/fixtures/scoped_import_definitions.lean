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
