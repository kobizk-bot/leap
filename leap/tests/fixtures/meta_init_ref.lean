module

public meta import Lean.Linter.Basic

public meta section

namespace ProbeA

initialize kindsRef : IO.Ref (Array Lean.Name) ← IO.mkRef #[`a]

def addKind (k : Lean.Name) : IO Unit := kindsRef.modify (·.push k)

end ProbeA
