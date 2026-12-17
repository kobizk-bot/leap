module
public import Mathlib.Algebra.Ring.Defs
public import Aesop
@[expose] public section
namespace LeapAesopX
@[irreducible] def Good (n : Nat) : Prop := True
@[aesop safe apply]
theorem good (n : Nat) : Good n := by with_unfolding_all exact True.intro
end LeapAesopX
end
