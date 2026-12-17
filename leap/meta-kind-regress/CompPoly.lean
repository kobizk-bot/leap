module

public import CompPoly.Data.Option.Lemmas

@[expose] public section

attribute [grind =] OriginalKindFixture.twice_eq

theorem OriginalKindFixture.imported_rule (n : Nat) : twice n = n + n := by grind

end
