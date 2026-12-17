module

/-! A module's function whose first case matches a constructor of its second argument and whose catch-all
destructures the first, with an inner match (Strata's `ObligationExtraction.extractLinkedDecl`). -/

public section

inductive FixtureDecl where
  | lemma (n : Nat)
  | proc (n : Nat)
  | func (n : Nat)
  | block (ns : List Nat)
  | other

def fixtureStep : Nat × Nat → FixtureDecl → Except String (Nat × Nat)
  | _, .lemma _ => .error "a lemma"
  | (a, b), d => do
    let extra ← match d with
      | .proc n => pure n
      | _ => pure 0
    pure (a + extra, b)

end
