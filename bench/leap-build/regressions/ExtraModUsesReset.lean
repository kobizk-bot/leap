module

import all Lean.ExtraModUses
public meta import Lean.Elab.Tactic.Basic

meta def resetExtraModUses : Lean.CoreM Unit := do
  Lean.modifyEnv (Lean.PersistentEnvExtension.setState Lean.extraModUses · ⟨[], ∅⟩)

meta def showExtraModUses : Lean.CoreM Unit := do
  Lean.logInfo m!"Entries: {toString <| (Lean.extraModUses.getEntries (← Lean.getEnv)).map (fun e => ({ e with } : Lean.Import))}"

#eval resetExtraModUses

/-- info: Entries: [] -/
#guard_msgs in #eval showExtraModUses
