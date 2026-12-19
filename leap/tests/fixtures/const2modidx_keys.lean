import Lean.Elab.Declaration

/-! Lean code reads the imported constants (`Environment.constants.map₁`), folding over its keys as
`LibrarySuggestions.random` does, and resolves module indices via `findConstModIdxCached?` / `getModuleIdxFor?`. -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let keys := env.constants.map₁.foldl (fun cs n _ => cs.push n) #[]
  unless keys.contains ``Nat.add do
    throwError "map₁ foldl keys"
  unless env.constants.map₁.findConstModIdxCached? ``Nat.add == env.getModuleIdxFor? ``Nat.add do
    throwError "map₁ module index lookup"
  unless (env.constants.map₁.findEntry? ``Nat.add).map (·.2) == env.getModuleIdxFor? ``Nat.add do
    throwError "map₁ findEntry? lookup"
  unless (env.getModuleIdxFor? ``Nat.add).isSome do
    throwError "getModuleIdxFor? Nat.add"
