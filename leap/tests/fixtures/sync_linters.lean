import Lean.Elab.BuiltinCommand
import Lean.Elab.ElabRules
import Lean.Elab.GuardMsgs
import Lean.Linter.PersistentLintLog

open Lean Elab Command

set_option Elab.async false

elab (name := observeCmd) "#observe" : command => logInfo "elaboration"
elab (name := caughtCmd) "#caught" : command => pure ()

#eval (addLinter { name := `writingLinter, run := fun stx => do
  if stx.isOfKind ``observeCmd || stx.isOfKind ``caughtCmd then
    modifyEnv (·.registerNamespace `LinterOnly)
    Lean.Linter.logCodeQualityEntry {
      name := "measure", source := .module (← getEnv).mainModule, value := .scalar 1 }
    logInfoAt stx "first linter"
    if stx.isOfKind ``caughtCmd then throwErrorAt stx "diagnostic" } : IO Unit)

#eval (addLinter { name := `readingLinter, run := fun stx => do
  if stx.isOfKind ``observeCmd || stx.isOfKind ``caughtCmd then
    if (← getEnv).isNamespace `LinterOnly then throwError "leaked namespace"
    let entries := Lean.Linter.codeQualityLogExt.getState (← getEnv)
    if entries.any (·.entry.name == "measure") then throwError "leaked entry"
    logInfoAt stx "second linter"
  if stx.isOfKind ``Lean.guardMsgsCmd then throwError "guard linted twice" } : IO Unit)

#eval (addModuleLinter { name := `countingLinter, run := fun cmds => do
  let guards := cmds.filter (·.isOfKind ``Lean.guardMsgsCmd)
  logInfo m!"guards: {guards.size}" } : IO Unit)

#observe

/--
info: elaboration
---
info: first linter
---
info: second linter
-/
#guard_msgs in
#observe

#caught
