module

public import Mix.ModA

/-! Taken: a `module` that imports `Mix.ModA` at the exported level, so its view of `Mix.ModA`'s IR is bodiless externs,
and calls `boxMap._redArg`, whose kept parameters leap's own IR of `Mix.ModA` shows. -/

public def useBox (s : Box Nat) : Box Nat := boxMap (· + 1) s

-- Both proofs in the stock .olean use the simp lemmas generated in leap's build of ModA.
public theorem useEitherLt (a b : Nat) : (a < b ∨ b < a) = (a ≠ b) := by simp
public theorem useEitherEq (a b : Nat) : (a = b ∨ b = a) = (a = b) := by simp

-- The asynchronous check of the simp lemma also advances the generator.
public theorem useCompanion : True := eitherEq._extra_3
