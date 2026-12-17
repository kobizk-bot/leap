module

public meta import Lean.Elab.Command

@[expose] public section

def heldFixtureBound (n : Nat) (_h : n < 10) : Nat := n

-- Lean code realizes the congruence lemma in an environment it then leaves.
open Lean in
run_meta withoutModifyingEnv <| executeReservedNameAction `heldFixtureBound.congr_simp

-- The kept theorem's `simp` finds the realization memoized: the module's environment, and its export, have it.
theorem heldFixtureBoundCongr (a b : Nat) (h : a < 10) (e : a = b) :
    heldFixtureBound a h = heldFixtureBound b (e ▸ h) := by
  simp only [e]
