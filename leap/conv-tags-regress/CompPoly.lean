module
public import Mathlib.Data.ENat.Basic
@[expose] public section
namespace LeapConvTags

def value (x y : Nat) : Nat := x + y

theorem right (x y z : Nat) (h : y = z) : value x y = value x z := by
  conv => lhs; congr; case y => rw [h]

theorem index (p : Array Nat) (i j : Nat) (hi : i < p.size) (hj : j < p.size)
    (h : i = j) : p[i] = p[j] := by
  conv => lhs; congr; case i => rw [h]

theorem both (x y z w : Nat) (hx : x = z) (hy : y = w) : value x y = value z w := by
  conv =>
    lhs
    congr
    case y => rw [hy]
    case x => rw [hx]

theorem nested (x y z : Nat) (h : y = z) : value x (value y x) = value x (value z x) := by
  conv =>
    lhs
    congr
    case y =>
      congr
      case x => rw [h]

end LeapConvTags
