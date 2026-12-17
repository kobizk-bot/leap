module

@[expose] public section

def peel : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, n+1 => x :: peel xs n
  | xs, _ => xs

private theorem peel_cons (x : Nat) (xs : List Nat) (n : Nat) :
    peel (x :: xs) (n+1) = x :: peel xs n := by
  simp only [peel]
