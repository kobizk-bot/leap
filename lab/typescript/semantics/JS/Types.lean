import JS.Types.Ty
import JS.Types.Summary
import JS.Types.Context
import JS.Types.Library
import JS.Types.Judgment
import JS.Types.Annot
import JS.Types.Check
import JS.Types.Json
import JS.Types.Import
import JS.Types.Semantics
import JS.Types.Soundness
import JS.Types.Metatheory
import JS.Types.Safety

/-!
# The typing layer

A sound, flow-sensitive type system for TypeScript's annotations over the untyped syntax:
types and subtyping (`JS.Types.Ty`), contexts and flow facts (`JS.Types.Context`), library
types (`JS.Types.Library`), the declarative judgments (`JS.Types.Judgment`), the annotation
format (`JS.Types.Annot`, `JS.Types.Json`, `JS.Types.Import`), the checker with its soundness
theorem (`JS.Types.Check`), value and store typing (`JS.Types.Semantics`), the safety
statements (`JS.Types.Soundness`), the metatheory of types and flow facts
(`JS.Types.Metatheory`), and the safety proofs by induction on fuel (`JS.Types.Safety`).
-/
