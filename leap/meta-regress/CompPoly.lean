/-
meta-regress.sh's file-build case, built in place of CompPoly's root module: a dependency attribute runs through the meta layer, grind uses local and imported public registrations while private registrations stay in their module, lift and congr! synchronize metavariables at their declared depths before converting local contexts, `@[extern]` (command 31) carries no record, and grind's hash-consing identifies a constant of the environment with the goal's (command 33).
Apply and rewrite retry instances after out-parameters resolve; array patterns split lengths and expose elements for nested, polymorphic and dependent matches; a failed rewrite restores implicit-variable errors.
-/
module

public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Data.ENat.Basic
public import Mathlib.Tactic.Lift
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Hom
public import CompPoly.Data.Option.Lemmas

@[expose] public section
namespace LeapRegress

irreducible_def leapMax (n : Nat) : Nat := Nat.sub (Nat.pow 2 n) 1

opaque leapDouble : Nat → Nat

@[grind .] axiom leapDouble_eq (n : Nat) : @Eq Nat (leapDouble n) (Nat.add n n)

theorem leapDouble_three : @Eq Nat (leapDouble 3) 6 := by grind

theorem leapLift (x : ENat) (h : x ≠ ⊤) : x.toNat = x.toNat := by
  lift x to ℕ using h
  rfl

theorem leapMapProd {Fq : Type*} [Field Fq] [Fintype Fq]
    {L : Type*} [CommRing L] [Algebra Fq L] :
    (∏ c ∈ (Finset.univ : Finset Fq), (Polynomial.X - Polynomial.C (algebraMap Fq L c))) =
      Polynomial.map (algebraMap Fq L) (∏ c ∈ (Finset.univ : Finset Fq), (Polynomial.X - Polynomial.C c)) := by
  rw [Polynomial.map_prod]
  congr! with c
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

namespace InstanceRetry

axiom marker {F M N X Y : Type} {φ : M → N} [SMul M X] [SMul N Y]
    [FunLike F X Y] [MulActionSemiHomClass F φ X Y] (f : F) : f = f

variable {F M N X Y : Type} {φ : M → N} [SMul M X] [SMul N Y]
    [FunLike F X Y] [MulActionSemiHomClass F φ X Y]

include M N X Y φ in
theorem applyMarker (f : F) : f = f := by
  apply marker

theorem rewriteSmul (f : F) (c : M) (x : X) : f (c • x) = φ c • f x := by
  rw [@map_smulₛₗ]

end InstanceRetry

def arrayCases (a : Array Nat) : Nat :=
  match a with
  | #[] => 0
  | #[x] => x
  | #[0, y] => y
  | #[x, 0] => x
  | _ => 42

theorem arrayEmpty : arrayCases #[] = 0 := by rfl
theorem arraySingle : arrayCases #[7] = 7 := by rfl
theorem arrayFirstZero : arrayCases #[0, 9] = 9 := by rfl
theorem arraySecondZero : arrayCases #[9, 0] = 9 := by rfl
theorem arrayFallback : arrayCases #[2, 3] = 42 := by rfl

def arrayPoly {α : Type} (a : Array α) : Option α :=
  match a with
  | #[x] => some x
  | _ => none

theorem arrayPolySingle {α : Type} (x : α) : arrayPoly #[x] = some x := by rfl

def arrayDependent (a : Array Nat) : a.size = a.size :=
  match a with
  | #[] => rfl
  | #[x] => rfl
  | _ => rfl

theorem failedRewrite : (0 : Nat) = 0 := by
  try rw [Unknown.foo]
  rfl

theorem leapPublicRecord : Records.publicValue 3 = 6 := by
  grind

opaque Scalar : Type

@[instance] axiom scalarZero : Zero Scalar

abbrev scalarZeroAlias : Zero Scalar := scalarZero

opaque scalarValue : Scalar → Nat

@[grind .] axiom scalarValue_zero : scalarValue (@Zero.zero Scalar scalarZero) = 1

theorem scalarValue_alias : scalarValue (@Zero.zero Scalar scalarZeroAlias) = 1 := by
  grind

@[extern "leap_regress_extern"] opaque leapExtern : Nat → Nat

def leapZero (n : Nat) : Nat := n + 0

theorem leapZero_three (n : Nat) (h : n = 3) : leapZero n = 3 := by
  grind [leapZero]

end LeapRegress
end
