import LeapRefinement.Statement.NonVacuous
import LeapRefinement.Host.SessionRefinement
import Layered.Stateful.PureSim

/-!
# The session soundness assembly

`kernel_sound_assembled` composes `non_vacuous_of_host` (`Statement/NonVacuous.lean`), Layer (B)
`kernel_refines_simple` (`Host/SessionRefinement.lean`), and Layer (A) `pure_kernel_sound`
(`Layered.Stateful.PureSim`).
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement

/-- End-to-end M5 assembly: combines `non_vacuous_of_host` (`Statement/NonVacuous.lean`),
`kernel_refines_simple` (`Host/SessionRefinement.lean`), and `pure_kernel_sound`
(`Layered.Stateful.PureSim`) to prove the conclusion `Layered.Theorem` exports as `kernel_sound`. -/
theorem kernel_sound_assembled (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    AdmitsAcceptingAndRejectingRuns (Runs b) ∧ ∀ (tr : Transcript), Runs b tr → SoundTranscript tr := by
  refine ⟨non_vacuous_of_host host, ?_⟩
  rintro tr ⟨H, hH, r, -, hc, rfl⟩
  exact pure_kernel_sound (kernel_refines_simple hH r hc)

/-- Composes `kernel_refines_simple` (`Host/SessionRefinement.lean`) and `pure_kernel_consistent`
(`Layered.Stateful.PureSim`) to prove the conclusion `Layered.Theorem` exports as `kernel_consistent`. -/
theorem kernel_consistent_assembled (b : BuildIdentity) :
    ∀ (tr : Transcript), Runs b tr → ConsistentTranscript tr := by
  rintro tr ⟨H, hH, r, -, hc, rfl⟩
  exact pure_kernel_consistent (kernel_refines_simple hH r hc)

end Layered.Stateful
