module
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Tactic.Simps.Basic
public meta import Mathlib.Tactic.Simps.Basic
@[expose] public section

/-! `attribute [-simp]` erases the theorem from the simp extension's state that Lean code reads (`getSimpTheorems`):
`simps!` simplifies its right-hand sides with that set and keeps `a • b` (`Mathlib.RingTheory.AdicCompletion.Algebra`). -/

attribute [-simp] smul_eq_mul

/-- info: erased true lemma false -/
#guard_msgs in
open Lean Meta in
run_meta do
  let s ← getSimpTheorems
  logInfo m!"erased {s.erased.contains (.decl ``smul_eq_mul)} lemma {s.isLemma (.decl ``smul_eq_mul)}"

structure Box (α : Type) where
  val : α

@[simps!]
def Box.smulMk {α : Type} [Mul α] (a b : α) : Box α := ⟨a • b⟩
