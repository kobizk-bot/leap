/-! A function whose match has a catch-all, which another module splits on (Strata's `extractLinkedDecl`). -/

inductive FixtureShape where
  | a | b | c | d | e

def fixtureClassify : FixtureShape → Nat
  | .a => 1
  | .b => 2
  | _ => 0
