import Lean.Elab.Command

/-!
Lean code that copies a branch's constants with `Environment.replayConsts` (Aesop's proof extraction) copies their
extension entries as well (`replayKernel` runs each extension's `replay?`): the congruence theorem realized on the
branch keeps its argument kinds (`congrKindsExt`) in the module's export, with no later request for it.
-/

def replayedCongrBound (n : Nat) (_h : n < 10) : Nat := n

open Lean in
run_meta do
  let base ← getEnv
  executeReservedNameAction `replayedCongrBound.congr_simp
  let generated ← getEnv
  setEnv (← base.replayConsts base generated)
