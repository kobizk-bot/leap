module
public meta import Lean.Meta.Tactic.Simp.Simproc
public meta section

/-! One command gives a simp set two simprocs, as Mathlib's `attribute [field] fieldEq fieldLe fieldLt` does: Lean's
handler runs once for each, and the second run finds the first one's entry, logged in the same command, among those
its environment already has. -/

open Lean Meta Simp

def twoSimprocsNone : Simproc := fun _ => return .continue

simproc_decl twoSimprocsSucc (Nat.succ _) := twoSimprocsNone
simproc_decl twoSimprocsPred (Nat.pred _) := twoSimprocsNone

attribute [simp] twoSimprocsSucc twoSimprocsPred

example : Nat.succ 1 = 2 := by simp
