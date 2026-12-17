module
public import Mathlib.Data.ENat.Basic
@[expose] public section
namespace LeapConvTags

def value (x y : Nat) : Nat := x + y

theorem invalid (x y : Nat) : value x y = value x y := by
  conv => lhs; congr; case y => tactic => exact True.intro

end LeapConvTags
