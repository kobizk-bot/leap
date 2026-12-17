module
@[expose] public section

/-! `dsimp`'s post-step reduces the root until nothing changes (`Simp.reduce`) before visiting it again: unfolding
`F` and reducing the projection of the reducible structure `s Unit` in one go, it never visits `s Unit` itself, so it
does not unfold `s` (`Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives`'s
`dsimp [singleFunctor, singleFunctors]`, whose rewrites inside the structure's other fields recorded their modules). -/

structure S (α : Type) where
  f : Nat → Nat
  g : Nat

class C (α : Type) where c : Nat

abbrev s (α : Type) [C α] : S α where
  f n := n + C.c α
  g := 5 + 0

instance : C Unit := ⟨0⟩

abbrev F (n : Nat) : Nat := (s Unit).f n

/-- trace: [Meta.Tactic.simp.rewrite] unfold F, F n ==> (s Unit).f n -/
#guard_msgs in
set_option trace.Meta.Tactic.simp.rewrite true in
example (n : Nat) : F n = n + C.c Unit := by dsimp [F, s]
