module

@[expose] public section

def funIndFixtureLoop (n acc : Nat) : Nat :=
  if n = 0 then acc else funIndFixtureLoop (n - 1) (acc + n)
termination_by n
decreasing_by omega

def funIndFixtureSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + funIndFixtureSum xs
