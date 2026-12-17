module
public meta import Lean.Elab.Command
public import Lean.Elab.Tactic.Simp
import all Lean.ExtraModUses
public section

open Lean Meta

simproc_decl recordSuccUse (Nat.succ _) := fun _ => do
  recordExtraModUse `Lean.Meta.Tactic.Simp.Rewrite (isMeta := false)
  return .continue

set_option Elab.async false in
theorem keepsCallbackUse (n : Nat) : Nat.succ n = n + 1 := by
  simp (config := { failIfUnchanged := false }) only [recordSuccUse]

run_meta do
  let uses := extraModUses.getEntries (asyncMode := .local) (← getEnv)
  unless uses.any (·.module == `Lean.Meta.Tactic.Simp.Rewrite) do
    throwError "missing the simproc's extra import dependency"
