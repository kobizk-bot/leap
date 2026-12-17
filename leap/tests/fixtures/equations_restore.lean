module
public meta import Lean.Elab.Tactic.BuiltinTactic
public section

open Lean Elab Tactic

/-! Lean tactic code runs a native tactic that realizes a definition's equations, restores the state from before it
(`try?` runs its suggestions so), and runs a native tactic using the equations again: the realization is every
branch's, so the engine finds the unfolding equation the equations are stated from. -/

def eqnRestoreF : Nat → Nat
  | 0 => 0
  | n + 1 => eqnRestoreF n + 1

theorem eqnRestoreF_two : eqnRestoreF 2 = 2 := by
  run_tac do
    let saved ← saveState
    evalTactic (← `(tactic| simp only [eqnRestoreF]))
    saved.restore
    evalTactic (← `(tactic| simp [eqnRestoreF]))
