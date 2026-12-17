module
public import Mathlib.Data.ENat.Basic
@[expose] public section
namespace LeapOptionsFixture

def baseline : Nat → Nat
  | 0 => 0
  | n + 1 => baseline n + 1

def sourceScope : Nat → Nat
  | 0 => 0
  | n + 1 => sourceScope n + 1

def commandScope : Nat → Nat
  | 0 => 0
  | n + 1 => commandScope n + 1

def tacticScope : Nat → Nat
  | 0 => 0
  | n + 1 => tacticScope n + 1

def recovery : Nat → Nat
  | 0 => 0
  | n + 1 => recovery n + 1

end LeapOptionsFixture
end
