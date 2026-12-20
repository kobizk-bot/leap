module

public import Lean.Environment
import all Lean.Util.CollectAxioms

open Lean

namespace ReleaseAudit

/-- Look up a theorem in its own module's exported axiom summaries. The
extension stores entries in the order used by `Lean.collectAxioms`. -/
public def moduleAxioms (env : Environment) (idx : ModuleIdx) (name : Name) : Option (Array Name) :=
  let entries := exportedAxiomsExt.getModuleEntries env idx
  (entries.binSearch (name, #[]) (fun a b => Name.quickLt a.1 b.1)).map Prod.snd

end ReleaseAudit
