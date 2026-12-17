module
public import Mathlib.Data.ENat.Basic
@[expose] public section
namespace LeapFunIndMetadata
universe u

def count {α : Sort u} (_unused : α) (base : Nat) : Nat → Nat
  | 0 => base
  | n + 1 => count _unused base n + 1

def remaining (limit i : Nat) : Nat :=
  if i < limit then remaining limit (i + 1) + 1 else 0
termination_by limit - i

def countdown (n acc : Nat) : Nat :=
  if n = 0 then acc else countdown (n - 1) (acc + 1)
termination_by n

def countdownSync (n acc : Nat) : Nat :=
  if n = 0 then acc else countdownSync (n - 1) (acc + 1)
termination_by n

def choose (n : Nat) : Nat := if n = 0 then 0 else n

end LeapFunIndMetadata
end
