module
public import Mathlib.Algebra.Ring.Defs
public import Aesop
@[expose] public section

namespace ScopeCheckpoint

class Choice (α : Type) where
  value : α

scoped instance : Choice Nat := ⟨7⟩

def identityNat (n : Nat) := n

@[scoped simp] theorem identityNat_eq (n : Nat) : identityNat n = n := rfl

end ScopeCheckpoint

open scoped ScopeCheckpoint

example (n : Nat) : ScopeCheckpoint.identityNat n = n := by
  first
  | have : ScopeCheckpoint.Choice Nat := inferInstance
    simp
    fail
  | have : ScopeCheckpoint.Choice Nat := inferInstance
    simp
