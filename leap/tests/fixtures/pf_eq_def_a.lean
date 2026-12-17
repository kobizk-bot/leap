def pfNonPrefix (a : Nat) (x : Nat) (b : Nat) : Option Nat :=
  if x == a then some b else pfNonPrefix a (x + 1) b
partial_fixpoint

mutual
def pfEven (limit : Nat) (n : Nat) : Option Bool :=
  if n == 0 then some true else if n > limit then none else pfOdd limit (n - 1)
partial_fixpoint

def pfOdd (limit : Nat) (n : Nat) : Option Bool :=
  if n == 0 then some false else if n > limit then none else pfEven limit (n - 1)
partial_fixpoint
end
