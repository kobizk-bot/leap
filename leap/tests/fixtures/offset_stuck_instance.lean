import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! `AddCommMonoid (E →L[𝕜] ↥U)` tries `IsSemitopologicalSemiring.toContinuousAdd` for `ContinuousAdd ↥U`, whose
`NonUnitalNonAssocSemiring ↥U` instance cannot be found; unifying the `Add` instances compares `Add.add` bodies, and the
offset check must not look at the side whose instance waits on it (`Mathlib.Analysis.InnerProductSpace.PiL2`,
`Mathlib.Analysis.Normed.Module.Multilinear.Basic`). -/

open InnerProductSpace

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

example {U : Submodule 𝕜 E} [U.HasOrthogonalProjection] (v : ι → U) :
    U.orthogonalProjectionOnto = ∑ i, InnerProductSpace.rankOne 𝕜 (v i) (v i : E) := by
  sorry
