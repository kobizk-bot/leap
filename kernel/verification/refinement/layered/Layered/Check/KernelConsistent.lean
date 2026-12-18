import LeapRefinement.EndStatement.Statement
import Metalean.SetSemantics.Consistency.RelativeSoundness

namespace Layered.Check

/-- **End-Statement Consistency Theorem (`Leap.EndStatement.KernelConsistentStmt`):**
the Metalean model-soundness corollary of `FamilyOK D` + `ModeledPrefix`: for any selected
required cut `h` of a `WorldFamily` whose retained prefix above its seed carries a `ModeledPrefix`
witness, the cut's realized `Metalean` environment is consistent (`E.Con`) and cannot derive a
closed proof of `Expr.falseTy`. (Constructing `∃ D, FamilyOK D` from a full `RustPrefix` is
`KernelEntryPointsSoundInterimStmt`.) -/
theorem kernel_consistent : Leap.EndStatement.KernelConsistentStmt := by
  intro p J D hD h hh S ext m₀ ⟨⟨m, _⟩⟩
  have hms := Metalean.model_sound (hD.2.1 h hh).2.1 m
  exact ⟨hms.1, hms.2.1⟩


end Layered.Check
