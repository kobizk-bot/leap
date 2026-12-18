module

public import SessionTheory.Tables

/-!
# The projection-motive invariant across steps

The decorated motive invariant holds at the seed (no decorated head), moves
across a step that adds an undecorated head (`TWorld.snoc`), and is unchanged by a step that
keeps the environment and decorations.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

/-- `EnvMap` for the inclusion `E ↪ E.snoc e`. -/
theorem envMap_step {ζ : Sigs} {sig : Sig} (E : Env ζ) (e : Entry ζ sig) :
    EnvMap E (E.snoc e) (Sigs.Prefix.step (sig := sig) .refl).toHeadRen := by
  intro sig' η
  change (E.get η).map (.step .refl) = entryMapHead (Sigs.Prefix.step (sig := sig) .refl).toHeadRen (E.get η)
  exact entry_map_eq_mapHead (.step .refl) (E.get η)

/-- A decoration mapped along a prefix and then a head renaming is the decoration mapped along
the composite renaming. -/
theorem decor_map_mapHead {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₀.as ⟶ E₁.as) (r : HeadRen ζ₁ ζ₂) {ι : IndSig} {η : Head ζ₀ (.inductive ι)}
    (d : IndBlockDecor E₀ η) :
    (d.map pre).mapHead (E₂ := E₂) r = d.mapHead (E₂ := E₂) (r.comp pre.sigs.toHeadRen) := by
  simp only [IndBlockDecor.mapHead, IndBlockDecor.map, Ctx.map_eq_mapHead, Ctx.mapHead_comp]
  rfl

/-- At the seed: a world without decorated heads satisfies the invariant. -/
theorem propProj_none {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as)
    (indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η))
    (hnone : ∀ {ι} (η : Head ζ (.inductive ι)), indDecor η = none) :
    PropProjMotiveOKStable E pre indDecor := by
  intro ι η dec hd
  have h2 : indDecor η = some dec := hd
  rw [hnone η] at h2
  cases h2

end Leap.SessionTheory
