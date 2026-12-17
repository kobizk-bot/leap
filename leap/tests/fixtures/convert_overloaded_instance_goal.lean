module
public import Mathlib.Tactic.Convert
public section

/-! `convert` makes the instance it could not synthesize a new goal when its term's function is an overloaded name:
the chosen alternative's metavariables are new to `withCollectingNewGoalsFrom` (`Mathlib.RingTheory.SimpleModule.Basic`'s
`isSimpleModule_iff_quot_maximal`, where `open IsSimpleModule` overloads `congr`). -/

class Foo (n : Nat) : Prop where

namespace Baz
theorem bar (p : Nat × Nat) [Foo p.1] : p = p := rfl
end Baz

theorem bar (_ : 1 = 2) : True := trivial

open Baz in
example (e : Nat × Nat) : e = e := by
  convert bar e
  exact ⟨⟩
