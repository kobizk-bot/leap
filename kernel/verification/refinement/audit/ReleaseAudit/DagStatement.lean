import Layered.MultiProcessTheorem
import ReleaseAudit.Check
import ReleaseAudit.StatementCheck

/-! The multi-process soundness theorem as built: its contract, the declarations and imports
of the pure statement modules that state it plus its reached statement declarations, and the
elaborated type and definition graph of everything its statement reaches.

The pure multi-process statement files (`Layered/MultiProcessTheorem.lean`, `BuildPremises.lean`,
`MultiProcessAPI.lean`, `MultiProcessHost.lean`, `MultiProcessSoundness.lean`) are also checked by
`statement-files.tsv` and `check-statement-files.py`. This root additionally audits every
project-root declaration reached by the statement (`dag-statement-declarations.tsv`) and the
semantic contract manifest (`dag-statement.tsv`). -/

namespace ReleaseAudit.DagStatementAudit

open Leap.Statement

#audit_export Leap.Statement.MultiProcess.kernel_sound :
    ∀ (b : BuildIdentity), auditArg% host (StdLibAndImagePremises b) →
      MultiProcess.KernelSoundConclusion b

#audit_export Leap.Statement.MultiProcess.kernel_consistent :
    ∀ (b : BuildIdentity), auditArg% host (StdLibAndImagePremises b) →
      ∀ (F : List MultiProcess.Transcript) (W : MultiProcess.ArtifactProvenance F),
        (∀ (k : Nat) tr, F[k]? = some tr → MultiProcess.Runs b (MultiProcess.UsedSnapshotWrite W k) tr) →
          MultiProcess.ConsistentFamily F W

#audit_reached_declarations "audit/contracts/dag-statement-declarations.tsv"
  Leap.Statement.MultiProcess.kernel_sound
  Layered.MultiProcessTheorem LeapRefinement.Statement.BuildPremises
  LeapRefinement.Statement.MultiProcessAPI LeapRefinement.Statement.MultiProcessHost
  LeapRefinement.Statement.MultiProcessSoundness

#audit_contracts "audit/contracts/dag-statement.tsv"

end ReleaseAudit.DagStatementAudit
