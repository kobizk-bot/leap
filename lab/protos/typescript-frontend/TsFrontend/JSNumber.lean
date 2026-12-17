namespace TsFrontend

/-- A JavaScript `number`, an IEEE 754 binary64 value, as far as comparisons see it: NaN, the
two infinities and the finite values as exact rationals. `-0` and `+0` are one value, as they
are for `<`, `<=` and `===`. Arithmetic is not modelled. -/
inductive JSNumber where
  | nan
  | negInf
  | posInf
  | finite (q : Rat)
  deriving DecidableEq, Repr, Inhabited

namespace JSNumber

def ofNat (n : Nat) : JSNumber := finite n

/-- `a <= b`: false whenever either side is NaN. -/
def le : JSNumber → JSNumber → Bool
  | nan, _ | _, nan => false
  | negInf, _ | _, posInf => true
  | posInf, _ | _, negInf => false
  | finite a, finite b => decide (a ≤ b)

/-- `a < b`: false whenever either side is NaN. -/
def lt : JSNumber → JSNumber → Bool
  | nan, _ | _, nan => false
  | negInf, negInf | posInf, posInf => false
  | negInf, _ | _, posInf => true
  | posInf, _ | _, negInf => false
  | finite a, finite b => decide (a < b)

/-- `a === b`: NaN equals nothing, not even itself. -/
def strictEq : JSNumber → JSNumber → Bool
  | nan, _ | _, nan => false
  | a, b => a == b

theorem le_refl {a : JSNumber} (h : a ≠ nan) : a.le a := by
  cases a <;> simp_all [le]

theorem le_trans {a b c : JSNumber} (hab : a.le b) (hbc : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> simp_all [le]
  exact Rat.le_trans hab hbc

theorem le_total {a b : JSNumber} (ha : a ≠ nan) (hb : b ≠ nan) : a.le b ∨ b.le a := by
  cases a <;> cases b <;> simp_all [le, Rat.le_total]

end JSNumber

end TsFrontend
