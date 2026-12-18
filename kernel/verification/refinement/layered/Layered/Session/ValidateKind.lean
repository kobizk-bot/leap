import Layered.Builtins.Validate
import Layered.Check.InstallFrame
import Layered.Session.Spelling
import SessionTheory.World

/-!
# Reserved names of constant records

`builtins::validate` (`builtins.rs:68-137`) accepts a declaration with a quotient name only as a quotient, and one with the name of a reserved inductive or constructor only with that shape. An axiom, definition or opaque declaration it accepts therefore carries none of the eleven names `Nat`, `Nat.zero`, `Nat.succ`, `Bool`, `Bool.true`, `Bool.false`, `Eq`, `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`: its name text is none of their spellings, and a slot denoting one of them has that spelling as its text.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Layered.Terms Layered.Check

namespace Layered.Session

/-- Their spellings. -/
def constReservedStrings : List String :=
  ["Nat", "Nat.zero", "Nat.succ", "Bool", "Bool.true", "Bool.false", "Eq", "Quot", "Quot.mk", "Quot.lift",
   "Quot.ind"]

theorem constReserved_cases {P : String → Prop} (h1 : P "Nat") (h2 : P "Nat.zero") (h3 : P "Nat.succ")
    (h4 : P "Bool") (h5 : P "Bool.true") (h6 : P "Bool.false") (h7 : P "Eq") (h8 : P "Quot") (h9 : P "Quot.mk")
    (h10 : P "Quot.lift") (h11 : P "Quot.ind") : ∀ s ∈ constReservedStrings, P s := by
  intro s hs
  simp only [constReservedStrings, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem constReserved_short : ∀ s ∈ constReservedStrings, s.length ≤ 1000 :=
  constReserved_cases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

def asciiB (s : String) : Bool := s.toList.all fun c => decide (c.toNat < 128)

theorem constReserved_asciiB : constReservedStrings.all asciiB = true := by decide

theorem constReserved_ascii : ∀ s ∈ constReservedStrings, ∀ c ∈ s.toList, c.toNat < 128 := by
  intro s hs c hc
  have h := List.all_eq_true.mp constReserved_asciiB s hs
  simp only [asciiB, List.all_eq_true, decide_eq_true_eq] at h
  exact h c hc

theorem bv_inj {x y : Str} (h : bv x = bv y) : x = y := by
  apply Slice.ext
  exact List.map_injective_iff.mpr (fun _ _ hv => UScalar.eq_of_val_eq hv) h

end Layered.Session
