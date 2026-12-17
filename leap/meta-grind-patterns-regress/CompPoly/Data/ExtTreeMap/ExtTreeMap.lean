module
public import Std.Data.ExtTreeMap.Lemmas
public import Mathlib.Tactic.Lemma
@[expose] public section
namespace LeapZeroFixture
universe u
set_option allowUnsafeReducibility true in
attribute [local reducible] instDecidableEqOfLawfulBEq
attribute [local instance 5] instDecidableEqOfLawfulBEq
abbrev Map (R : Type u) := Std.ExtTreeMap Nat R compare
variable {R : Type u}
instance sourceEmpty : EmptyCollection (Map R) := ⟨(∅ : Std.ExtTreeMap Nat R compare)⟩
instance sourceMembership : Membership Nat (Map R) :=
  inferInstanceAs (Membership Nat (Std.ExtTreeMap Nat R compare))
instance sourceGetElem : GetElem? (Map R) Nat R (fun p m => m ∈ p) :=
  inferInstanceAs (GetElem? (Std.ExtTreeMap Nat R compare) Nat R (fun p m => m ∈ p))
@[grind =] def C [BEq R] [LawfulBEq R] [Zero R] (c : R) : Map R :=
  if c = 0 then ∅ else Std.ExtTreeMap.ofList [(0,c)] compare
instance sourceZero [Zero R] [BEq R] [LawfulBEq R] : OfNat (Map R) 0 := ⟨C 0⟩
@[simp, grind =] theorem C_zero [Zero R] [BEq R] [LawfulBEq R] : C (0 : R) = (0 : Map R) := rfl

theorem importedEmpty (m : Nat) : (∅ : Std.ExtTreeMap Nat R compare)[m]? = none := by grind
theorem sourceEmptyLookup (m : Nat) : (∅ : Map R)[m]? = none := by grind
theorem sourceCLookup [Zero R] [BEq R] [LawfulBEq R] (m : Nat) : (C (0 : R))[m]? = none := by grind
@[simp, grind .] theorem not_mem_C_zero [Zero R] [BEq R] [LawfulBEq R] (m : Nat) : m ∉ C (0 : R) := by grind
@[simp, grind .] theorem not_mem_zero [Zero R] [BEq R] [LawfulBEq R] (m : Nat) : m ∉ (0 : Map R) := by rw [← C_zero]; grind
abbrev noZero [Zero R] (p : Map R) := ∀ (m : Nat), p[m]? ≠ some (0 : R)
@[simp, grind .] theorem noZero_zero [Zero R] [BEq R] [LawfulBEq R] : noZero (0 : Map R) := by rw [← C_zero]; grind
theorem sourceZeroLookup [Zero R] [BEq R] [LawfulBEq R] (m : Nat) : (0 : Map R)[m]? = none := by grind
theorem sourceCValid [Zero R] [BEq R] [LawfulBEq R] (c : R) : noZero (C c) := by grind
end LeapZeroFixture
end
