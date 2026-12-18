import Layered.Theorem
import ReleaseAudit.Check
import ReleaseAudit.StatementCheck

/-! The kernel soundness theorem as built: its contract, the declarations and imports of the files that state it, and
the elaborated type and definition graph of everything its statement reaches. -/

namespace ReleaseAudit.StatementAudit

open Leap.Statement

#audit_export Leap.Statement.kernel_sound :
    ∀ (b : BuildIdentity), auditArg% host (StdLibAndImagePremises b) →
      AdmitsAcceptingAndRejectingRuns (Runs b) ∧ ∀ (tr : Transcript), Runs b tr → SoundTranscript tr

#audit_export Leap.Statement.kernel_consistent :
    ∀ (b : BuildIdentity), ∀ (tr : Transcript), Runs b tr → ConsistentTranscript tr

#audit_statement_files "audit/contracts/statement-declarations.tsv"
  Leap.Statement.kernel_sound := Layered.Stateful.kernel_sound_assembled,
  Leap.Statement.kernel_consistent := Layered.Stateful.kernel_consistent_assembled
  Layered.Theorem LeapRefinement.Statement.KernelAPI LeapRefinement.Statement.BuildPremises
  LeapRefinement.Statement.Reads LeapRefinement.Statement.Realizes LeapRefinement.Statement.Reading
  LeapRefinement.Statement.AnswerHolds LeapRefinement.Statement.Soundness
  LeapRefinement.Statement.Runs LeapRefinement.Statement.Host

#audit_contracts "audit/contracts/statement.tsv"

end ReleaseAudit.StatementAudit
