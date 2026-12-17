module
public import CompPoly.Data.ExtTreeMap.ExtTreeMap
@[expose] public section
namespace LeapZeroFixture
universe u
variable {R : Type u} [Zero R] [BEq R] [LawfulBEq R]

theorem importedZeroLookup (m : Nat) : (0 : Map R)[m]? = none := by grind
theorem importedCValid (c : R) : noZero (C c) := by grind
end LeapZeroFixture
end
