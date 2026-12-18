module

public import LeapRefinement.Session.Diagram

/-!
# The world of a fresh input

A new input's cut `.fresh i` is realized by the private `PUnit` seed with empty bindings.
-/

@[expose] public section

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value

namespace Leap.EndStatement

/-- The private seed with no public bindings at any scope. -/
noncomputable def freshWorld : World where
  ζseed := punitSigs
  ζ := punitSigs
  seedEnv := punitEnv
  E := punitEnv
  seedFromPUnit := .refl
  aboveSeed := .refl
  atScope := fun _ =>
    { resolve := fun _ => none
      coord := fun _ => none
      indDecor := fun _ => none
      coordInj := fun _ _ _ h => by cases h
      seedPriv := fun _ _ h => by cases h
      support := fun _ => none }

theorem cutOK_fresh (fullInd : Bool) (D : Diagram) (i : Leap.Statement.InputId) (hh : D.inDom (.fresh i))
    (hw : D.world (.fresh i) hh = freshWorld) : CutOKCore fullInd D (.fresh i) hh := by
  unfold CutOKCore RealizesCore CatalogueEq AxiomLedger
  revert hw
  generalize D.world (.fresh i) hh = W
  intro hw
  subst hw
  refine ⟨⟨rfl, rfl, HEq.rfl, HEq.rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩⟩, punitEnv_wf, ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro sc _
    refine ⟨fun slot occ => ?_, fun k occ => ?_⟩
    · simp [freshWorld, cutNamedRows]
    · simp [freshWorld, cutNamedRows]
  · intro sc o
    simp [freshWorld, safeOccurrences]
  · intro sc sig η
    cases η with
    | here => simp [freshWorld, Head.position]
    | there η' => cases η'
  · intro entry hm
    simp [safeAxiomOccurrences] at hm
  · intro nl η
    cases η with
    | there η' => cases η'

end Leap.EndStatement
