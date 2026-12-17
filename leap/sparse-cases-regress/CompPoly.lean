module

public import Mathlib.Data.ENat.Basic

@[expose] public section
namespace LeapSparseCasesRegress

def select : Nat → List Nat → Option Nat
  | 0, [x] => some x
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [x] => some x
  | n + 1, xs => select n xs.tail

def optionTail (xs : List Nat) (x : Option Nat) : Option Nat := do
  let mut sum := 0
  for y in xs do
    sum := sum + y
  if let some y := x then
    sum := sum + y
  return sum

set_option Elab.async false in
private def synchronous : Nat → List Nat → Option Nat
  | 0, [x] => some x
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [x] => some x
  | n + 1, xs => synchronous n xs.tail

def publicReuse (x : Option Nat) : Nat :=
  if let some y := x then y else 0

private def privateSelect : Nat → List Nat → Option Nat
  | 0, [x] => some x
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [x] => some x
  | n + 1, xs => privateSelect n xs.tail

theorem select_one : select 1 [7] = some 7 := rfl
theorem select_empty : select 2 [] = none := rfl
theorem optionTail_some : optionTail [2, 3] (some 4) = some 9 := rfl
theorem publicReuse_none : publicReuse none = 0 := rfl
private theorem synchronous_one : synchronous 2 [8] = some 8 := rfl

end LeapSparseCasesRegress
end
