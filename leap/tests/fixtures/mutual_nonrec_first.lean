module

public section

/-! A mutual block of non-recursive declarations, each its own clique: the first is in the environment when the next
one's body, which mentions it, is processed (`abstractNestedProofs` infers its type). -/

mutual
  private partial def probeBase (n : Nat) : Nat := n + 1

  private partial def probeTop (n : Nat) : Nat := probeBase n + 1
end
