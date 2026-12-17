module

public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Eqns
public meta import Lean.Elab.Command

@[expose] public section

irreducible_def registeredEquation (n : Nat) : Nat := n + 1

theorem useRegisteredEquation (n : Nat) : registeredEquation n = n + 1 := by
  simp only [registeredEquation]

open Lean in
run_meta do
  guard ((← getEnv).contains `registeredEquation_def)
