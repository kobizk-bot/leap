import Lean.Elab.Tactic.SolveByElim

-- 1. Misspelled lemma term logs stock's unknown-identifier error (via `errToSorry` fallback).
/-- error: Unknown identifier `noSuchLemma` -/
#guard_msgs in
example (P : Prop) : P := by
  solve_by_elim [noSuchLemma]

-- 2a. Lean 4.36's `declare_config_elab ... where omit ...` rejects `(config := ...)`.
/--
error: Invalid configuration option `config` for `Lean.Meta.SolveByElim.SolveByElimConfig`
---
error: failed
-/
#guard_msgs in
example {a b : Nat} (h : b = a) : a = b := by
  solve_by_elim -symm (config := { maxDepth := 3 })

-- 2b. `ConfigEval` resolves bare enum names in `TransparencyMode`, while partial qualified names
-- depend on open namespaces.
@[irreducible] def SbeIrredTrue : Prop := True

example : SbeIrredTrue := by
  fail_if_success solve_by_elim (transparency := default) only [trivial]
  solve_by_elim (transparency := all) only [trivial]

example (h : Nat) : Nat := by
  solve_by_elim (transparency := reducible)

/-- error: Unknown constant `TransparencyMode.reducible` -/
#guard_msgs in
example (h : Nat) : Nat := by
  solve_by_elim (transparency := TransparencyMode.reducible)

-- 3. Two `@[symm]` lemmas on the same relation preserve stock's candidate order.
inductive SbeSymmRel : Nat → Nat → Type where
  | flip1 {a b : Nat} : SbeSymmRel a b → SbeSymmRel b a
  | flip2 {a b : Nat} : SbeSymmRel a b → SbeSymmRel b a

@[symm] def SbeSymmRel.symm1 {a b : Nat} (h : SbeSymmRel a b) : SbeSymmRel b a := .flip1 h
@[symm] def SbeSymmRel.symm2 {a b : Nat} (h : SbeSymmRel a b) : SbeSymmRel b a := .flip2 h

def sbePickSymm {a b : Nat} (h : SbeSymmRel a b) : SbeSymmRel b a := by
  solve_by_elim

example {a b : Nat} (h : SbeSymmRel a b) : sbePickSymm h = .flip1 h := rfl
