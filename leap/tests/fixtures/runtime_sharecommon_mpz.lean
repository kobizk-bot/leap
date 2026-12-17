import Lean

open Lean

@[noinline] def bigSuccessor : Nat := 1000000000000000000000000000 + 1

unsafe def sharedBigLiteral : Bool :=
  let a := mkNatLit bigSuccessor
  let b := mkNatLit 1000000000000000000000000001
  let (a, b) := ShareCommon.shareCommon' (a, b)
  ptrAddrUnsafe a == ptrAddrUnsafe b

/-- info: true -/
#guard_msgs in #eval sharedBigLiteral
