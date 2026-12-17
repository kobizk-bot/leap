module
public section

/-! `tryPostponeIfMVar` postpones a term whose expected type's reducible weak head normal form is a metavariable
application: `same h ⟨⟩` elaborates `⟨⟩` at `Car X`, which unfolds to `?CC X` until `Carrier`'s instance is
synthesized (Mathlib's `ToType X` in `congr_hom h ⟨⟩`, `Mathlib.CategoryTheory.Limits.Types.Limits`'s
`isLimit_iff`). -/

/-- A carrier for the objects of `C`, an output of the instance. -/
class Carrier (C : Type 1) (CC : outParam (C → Type)) : Prop where

instance : Carrier Type (fun X => X) := ⟨⟩

/-- The carrier of `X`. -/
abbrev Car {C : Type 1} {CC : C → Type} [Carrier C CC] (X : C) : Type := CC X

theorem same {C : Type 1} {CC : C → Type} [Carrier C CC] {X Y : C} (_ : X = Y) (x : Car X) : x = x := rfl

example : (⟨⟩ : Unit) = ⟨⟩ := same (rfl : Unit = Unit) ⟨⟩
