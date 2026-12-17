module

public import Lean.DocString.Extension
public meta import Lean.DocString.Extension
public meta import Lean.Data.DeclarationRange

public meta section

open Lean

-- `cmd₁ in cmd₂` must run `cmd₁`'s deriving handler commands before elaborating `cmd₂`,
-- so `cmd₂`'s own `deriving` clause sees instances derived by `cmd₁`.
deriving instance Repr for ModuleDoc in
inductive Content where
  | modDoc : ModuleDoc → Content
deriving Repr

-- Verify `local` scoping across `cmd₁ in cmd₂` is preserved:
-- `cmd₁`'s local instance is visible to `cmd₂` and gone afterwards;
-- `cmd₂`'s local instance escapes into the enclosing scope.
class Marker (α : Type) : Prop where
  ok : True

theorem markerNat : Marker Nat := ⟨trivial⟩

attribute [local instance] markerNat in
example : Marker Nat := inferInstance

/--
error: failed to synthesize instance of type class
  Marker Nat

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Marker Nat := inferInstance

theorem markerBool : Marker Bool := ⟨trivial⟩

section LocalEscape
set_option pp.all false in
attribute [local instance] markerBool

example : Marker Bool := inferInstance
end LocalEscape

-- Verify a `mutual` block with a preamble runs its deriving handlers inside the preamble's scope.
namespace MutualScope
structure Leaf where
  n : Nat
deriving Repr
end MutualScope

mutual
  open MutualScope
  inductive TreeA where
    | leaf : Leaf → TreeA
    | branch : TreeB → TreeA
  deriving Repr

  inductive TreeB where
    | node : TreeA → TreeB
  deriving Repr
end

end
