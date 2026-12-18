import LeapRefinement.Statement.BuildPremises
import LeapRefinement.Statement.MultiProcessSoundness
import Layered.Stateful.DagSim

/-!
# The multi-process kernel soundness theorem

For every build `b` compiled from the extracted kernel and run under the standard-library and image
premises:
- single-session runs of `b` admit both an accepting and a rejecting run
  (`AdmitsAcceptingAndRejectingRuns`);
- every acyclic wired family `F` of concurrent multi-process runs of `b` either exhibits a BLAKE3
  collision between two distinct committed module sections (`HasBlake3Collision`) or admits a
  family-wide handle interpretation and per-import renamings under which every process transcript
  is sound (`SoundProcessTranscript`).

The public interface is in `LeapRefinement.Statement.MultiProcessAPI`, the concurrent host in
`LeapRefinement.Statement.MultiProcessHost`, and the soundness notions in
`LeapRefinement.Statement.MultiProcessSoundness`. The proof is assembled in
`Layered.Stateful.DagSim`.
-/

namespace Leap.Statement.MultiProcess

/-- Main multi-process soundness theorem: under `StdLibAndImagePremises b`,
`KernelSoundConclusion b` holds. -/
theorem kernel_sound (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    KernelSoundConclusion b :=
  Layered.Stateful.kernel_sound_multi_process_assembled b host

end Leap.Statement.MultiProcess
