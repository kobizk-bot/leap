import Lean.Elab.Tactic.SolveByElim

-- 1. Misspelled lemma term logs stock's unknown-identifier error (via `errToSorry` fallback).
/-- error: Unknown identifier `noSuchLemma` -/
#guard_msgs in
example (P : Prop) : P := by
  solve_by_elim [noSuchLemma]

-- 2a. `(config := { ... })` replaces earlier options (`-symm` is reset back to `true`).
attribute [symm] Eq.symm

example {a b : Nat} (h : b = a) : a = b := by
  solve_by_elim -symm (config := { maxDepth := 3 })

example {a b : Nat} (h : b = a) : a = b := by
  fail_if_success solve_by_elim (config := { maxDepth := 3 }) -symm
  solve_by_elim

-- 2b. Bare `default` is `Inhabited.default : TransparencyMode` (`.all`), not `.default`;
-- bare `reducible` is an unknown identifier unless the namespace is open.
@[irreducible] def SbeIrredTrue : Prop := True

example : SbeIrredTrue := by
  fail_if_success solve_by_elim (transparency := .default) only [trivial]
  solve_by_elim (transparency := default) only [trivial]

/-- error: Unknown identifier `reducible` -/
#guard_msgs in
example (h : Nat) : Nat := by
  solve_by_elim (transparency := reducible)

-- 3. Two `@[symm]` lemmas on the same relation preserve stock's candidate order.
inductive SbeSymmRel : Nat → Nat → Type where
  | flip1 {a b : Nat} : SbeSymmRel a b → SbeSymmRel b a
  | flip2 {a b : Nat} : SbeSymmRel a b → SbeSymmRel b a

@[symm] def SbeSymmRel.symm1 {a b : Nat} (h : SbeSymmRel a b) : SbeSymmRel b a := .flip1 h
@[symm] def SbeSymmRel.symm2 {a b : Nat} (h : SbeSymmRel a b) : SbeSymmRel b a := .flip2 h

def sbePickSymm {a b : Nat} (h : SbeSymmRel a b) : SbeSymmRel b a := by
  solve_by_elim

example {a b : Nat} (h : SbeSymmRel a b) : sbePickSymm h = .flip1 h := rfl
