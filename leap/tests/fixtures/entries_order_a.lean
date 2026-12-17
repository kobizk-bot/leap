import CompPoly.Bivariate.Bytes

/-- A `cases` eliminator for `Nat` whose alternatives are `zeroA` and `succA`. -/
@[cases_eliminator]
def natCasesA {motive : Nat → Sort u} (zeroA : motive 0) (succA : ∀ n, motive (n + 1)) : (t : Nat) → motive t
  | 0 => zeroA
  | n + 1 => succA n

@[default_instance] instance dfltNat : Dflt Nat := ⟨1⟩

namespace AliasA
def target : Nat := 1
end AliasA
export AliasA (target)

@[ext] theorem Pt.extA {p q : Pt} (h : p.x = q.x) : p = q := by cases p; cases q; cases h; rfl
