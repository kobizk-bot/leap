/--
info: fun x =>
  match x with
  | (a, b) => a + b : Nat × Nat → Nat
-/
#guard_msgs in
#check fun ((a : Nat), (b : Nat)) => a + b

/--
info: fun x x_1 =>
  match x, x_1 with
  | some a, some b => some (a + b)
  | x, x_2 => none : Option Nat → Option Nat → Option Nat
-/
#guard_msgs in
#check fun
  | some a, some b => some (a + b : Nat)
  | _,      _      => none
