import Mathlib.Tactic.Simps.Basic

/-! `dsimp` takes the goal's target with its assigned metavariables uninstantiated (`dsimpGoal`): the head `?U` of
`?U i` reduces to the lambda `refine` assigned it after its visit, so `dsimp` rewrites that lambda's binder domain
before its body, where a `@[simps!]` equation whose variable has the projection's reduced type then applies
(`Mathlib.AlgebraicGeometry.Morphisms.Basic`'s `IsZariskiLocalAtSource.mk'`). -/

structure Cov (X : Type) where
  I : Type
  f : I → X

@[simps!]
def Cov.lift {X : Type} (_c : Cov X) : Cov X where
  I := X
  f x := x

def Holds {ι : Type} (_U : ι → Prop) : Prop := True

theorem Holds.mk {ι : Type} (U : ι → Prop) : Holds U := trivial

theorem of_holds {ι : Type} (U : ι → Prop) (_ : Holds U) (_ : ∀ i, U i) : True := trivial

set_option backward.defeqAttrib.useBackward true in
example {X : Type} (c : Cov X) (P : X → Prop) (hP : ∀ x, P x) : True := by
  refine of_holds _ (Holds.mk fun j => P (c.lift.f j)) fun i ↦ ?_
  dsimp
  guard_target =ₛ P i
  exact hP i
