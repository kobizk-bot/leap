module

public import SessionTheory.Rows

/-!
# Quotient primitive names
-/

@[expose] public section

namespace Leap.SessionTheory

/-- The name of the quotient primitive of a submitted kind. -/
def quotName : Metalean.Export.QuotKind → Lean.Name
  | .type => `Quot
  | .ctor => `Quot.mk
  | .lift => `Quot.lift
  | .ind => `Quot.ind

end Leap.SessionTheory
