module
public import Mathlib.SetTheory.Cardinal.Basic
public section

/-! `simp` refuses a rewrite whose proof keeps an assignable universe metavariable (Lean's `hasAssignableMVar` counts
universe metavariables): `lift_umax` at `lift.{v', v}` leaves `max v ?v =?= v'` postponed
(`Mathlib.LinearAlgebra.Dimension.Constructions`'s `rank_prod`). -/

universe v v'

example (a : Cardinal.{v}) :
    Cardinal.lift.{v'} a + Cardinal.lift.{max v v', v} a = Cardinal.lift.{v', v} a + Cardinal.lift.{v'} a := by
  fail_if_success simp only [Cardinal.lift_umax]
  rw [Cardinal.lift_umax.{v, v'}]
