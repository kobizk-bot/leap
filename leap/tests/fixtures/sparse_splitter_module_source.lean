module

/-! A module's function whose match has a catch-all, which another module unfolds through `import all` (Strata's
`ObligationExtraction.extractLinkedDecl`). -/

public section

inductive FixtureShape where
  | a | b | c | d | e

def fixtureClassify : FixtureShape → Nat
  | .a => 1
  | .b => 2
  | _ => 0

end
