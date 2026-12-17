module
public import Mathlib.Tactic.MkIffOfInductiveProp
public section

/-! A structure named `A.B` is elaborated inside namespace `A` from its header to its last attribute
(`expandNamespacedDeclaration`): `mk_iff`, applied after type checking, names its theorem in the current namespace
(`Mathlib.Algebra.Field.Subfield.Basic`'s `Field.fg_iff`). -/

/-- A class in a namespace. -/
@[mk_iff fg_iff]
protected class NsAttr.FG : Prop where
  finitely_generated : ∃ n : Nat, n = n

@[mk_iff]
structure NsAttr.Pair (n : Nat) : Prop where
  pos : 0 < n

example : NsAttr.FG ↔ ∃ n : Nat, n = n := NsAttr.fg_iff
example (n : Nat) : NsAttr.Pair n ↔ 0 < n := NsAttr.pair_iff n
