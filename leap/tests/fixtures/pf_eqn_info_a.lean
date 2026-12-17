def pfLoop (k n : Nat) : Option Nat := if n = k then some n else pfLoop k (n + 1)
partial_fixpoint
