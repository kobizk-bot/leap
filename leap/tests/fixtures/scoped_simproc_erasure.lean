import Lean.Elab.Tactic.BuiltinTactic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin

open Lean Meta

section

attribute [-simp] Fin.reduceFinMk

example : True := by
  run_tac do
    if (← Simp.getSimprocs).simprocNames.contains `Fin.reduceFinMk then
      throwError "simproc still active after erasure"
  trivial

section

attribute [local simp] Fin.reduceFinMk

example : True := by
  run_tac do
    unless (← Simp.getSimprocs).simprocNames.contains `Fin.reduceFinMk do
      throwError "simproc inactive after local registration"
  trivial

end

example : True := by
  run_tac do
    if (← Simp.getSimprocs).simprocNames.contains `Fin.reduceFinMk then
      throwError "local registration escaped its scope"
  trivial

end

example : True := by
  run_tac do
    unless (← Simp.getSimprocs).simprocNames.contains `Fin.reduceFinMk do
      throwError "erasure escaped its scope"
  trivial
