module

public import Mathlib.Data.ENat.Basic

@[expose] public section
namespace LeapProjectionRegress

structure PredicateField where
  predicate : Nat → Prop
  holds : ∀ n, predicate n

class CanonicalRemainder where
  remainder : Nat → Nat
  canonical : Nat → Prop
  remainder_is_canonical : ∀ n, canonical (remainder n)

structure DependentType where
  carrier : Type
  predicate : carrier → Prop
  value : carrier
  holds : predicate value

structure ProofField where
  statement : Prop
  proof : statement

structure DataField where
  carrier : Type
  value : carrier

def proofField : ProofField := ⟨True, True.intro⟩

theorem proofField_holds : proofField.statement := proofField.proof

def dataField : DataField := ⟨Nat, 7⟩

theorem dataField_value : dataField.value = (7 : Nat) := rfl

end LeapProjectionRegress
end
