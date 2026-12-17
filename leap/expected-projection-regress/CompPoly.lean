module
public import Mathlib.Data.ENat.Basic
@[expose] public section
namespace LeapExpectedProjection

class Base (F : Type) where
  marker : Nat
class Extra (F : Type) [Base F] where
  marker : Nat
structure Backend (F : Type) where
  Out : Type
  read : Nat → Out
  chunks : List Out

@[reducible] def backend {F : Type} [Base F] [Extra F] (E : Type) [Membership F E] : Backend F where
  Out := Nat
  read := fun _ => 0
  chunks := [0]

theorem chunks {F : Type} [Base F] [Extra F] (E : Type) [Membership F E] :
    (backend E).chunks = (List.range 1).map fun c => (backend E).read c := rfl

end LeapExpectedProjection
