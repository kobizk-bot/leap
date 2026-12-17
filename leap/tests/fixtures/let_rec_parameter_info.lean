import Lean.Elab.Command

#guard_msgs in
def foo : Nat :=
  let rec fact (n : Nat) : Nat :=
    match n with
    | 0 => 1
    | n' + 1 => n * fact n'
  fact 5
