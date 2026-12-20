inductive ZBranchTag where
  | left (n : Nat)
  | right
  deriving BEq, Ord

inductive BranchTag where
  | left (n : Nat)
  | right
  deriving BEq
