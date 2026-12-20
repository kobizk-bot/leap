def downList : List Nat → Nat
  | [] => 0
  | x :: xs => x + downList xs

def downNat (n : Nat) : Nat := if h : n = 0 then 0 else downNat (n / 2) + 1
termination_by n
decreasing_by omega

inductive BranchTag where
  | left (n : Nat)
  | right
  deriving BEq
