module

meta import CompPoly.Bivariate.Bytes

public section

/-! A double-quoted name in an exported declaration names a constant only meta-imported: Lean resolves it outside the
exporting scope (`elabDoubleQuotedName`'s `withoutExporting`). -/

def quotedNameFixture : Lean.Name := ``quotedNameFixtureTarget

structure QuotedNameFixture where
  name : Lean.Name := ``quotedNameFixtureTarget
