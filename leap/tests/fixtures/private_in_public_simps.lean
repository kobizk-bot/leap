module
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.Simps.Basic
public import Aesop
@[expose] public section

/-! Lean code's `addDecl` of a private declaration under `backward.privateInPublic` exports it as is: `simps` lemmas of
a private definition, and the equations of its matchers, are visible where public declarations use them
(`Mathlib.CategoryTheory.WithTerminal.Basic`'s `widePullbackShapeEquivObj_apply`). -/

set_option backward.privateInPublic true in
/-- A private definition with a `simps` lemma. -/
@[simps]
private def privPair : Nat × Nat := (1, 2)

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- An exposed body using the private `simps` lemma. -/
@[expose] def pubFst : privPair.1 = 1 := privPair_fst

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- A `simps!` lemma of a public definition, simplified by the private `simps` lemma. -/
@[simps!]
def pubPair : Nat × Nat := (privPair.1, 3)

set_option backward.privateInPublic true in
/-- A private equivalence by pattern matching with a `simps` lemma. -/
@[simps apply]
private def privSwap : Bool ≃ Bool where
  toFun
  | true => false
  | false => true
  invFun
  | true => false
  | false => true
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- An exposed body whose proof unfolds the private matcher by its equations. -/
def pubSwap : {b : Bool // b = false} := ⟨privSwap true, by simp⟩

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- An exposed proof by cases and `simp` through the private matcher. -/
def pubRoundTrip (x : Bool) : privSwap (privSwap x) = x := by cases x <;> simp

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The same by `aesop`. -/
def pubRoundTrip' (x : Bool) : privSwap (privSwap x) = x := by aesop
