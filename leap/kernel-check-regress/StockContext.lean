import Lean
open Lean Meta

#eval show MetaM Unit from do
  let prop := mkSort Level.zero
  let unknown ← mkFreshExprMVar prop
  withLocalDeclD `unused unknown fun _ => do
    match Kernel.check (← getEnv) (← getLCtx) prop with
    | .ok _ => IO.println "unused local metavariable type: accepted"
    | .error _ => throwError "stock rejected unrelated local metavariable"
    match Kernel.check (← getEnv) (← getLCtx) unknown with
    | .ok _ => throwError "stock accepted a metavariable expression"
    | .error _ => IO.println "metavariable expression: rejected"
  withLetDecl `unusedLet prop unknown fun _ => do
    match Kernel.check (← getEnv) (← getLCtx) prop with
    | .ok _ => IO.println "unused let metavariable value: accepted"
    | .error _ => throwError "stock rejected unrelated let metavariable"
