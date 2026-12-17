import Lean.Elab.Declaration

/-! Lean code reads the imported constants' modules as a map (`Environment.const2ModIdx`), its keys included, as
`LibrarySuggestions.random` does. -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let keys := env.const2ModIdx.keysArray
  unless keys.size == env.const2ModIdx.size && keys.contains ``Nat.add do
    throwError "const2ModIdx keys"
  unless env.const2ModIdx[``Nat.add]? == env.getModuleIdxFor? ``Nat.add do
    throwError "const2ModIdx lookup"
