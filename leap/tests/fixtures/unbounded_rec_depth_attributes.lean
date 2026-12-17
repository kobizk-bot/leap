import Lean.Elab.Tactic.Basic

set_option maxRecDepth 0

@[simp] theorem recDepthZeroSuccessor : Nat.succ 0 = 1 := rfl

def recDepthZeroMatch (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => k + 1

example : recDepthZeroMatch 1 = 1 := by simp [recDepthZeroMatch]
