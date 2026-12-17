import CompPoly.Bivariate.Bytes

/-- A `cases` eliminator for `Nat` whose alternatives are `zeroB` and `succB`. -/
@[cases_eliminator]
def natCasesB {motive : Nat → Sort u} (zeroB : motive 0) (succB : ∀ n, motive (n + 1)) : (t : Nat) → motive t
  | 0 => zeroB
  | n + 1 => succB n

@[default_instance] instance dfltInt : Dflt Int := ⟨2⟩

namespace AliasB
def target : Nat := 2
end AliasB
export AliasB (target)

@[ext] theorem Pt.extB {p q : Pt} (_ : True) (h : p.x = q.x) : p = q := by cases p; cases q; cases h; rfl
