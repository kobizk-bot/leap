module

public meta import Lean.Elab.Tactic.BuiltinTactic

public section

theorem hitOmega (n : Nat) (h : n < 1) : n = 0 := by omega

private def forceOmega (n : Nat) (h : n < 1) : n = 0 := by omega
