import Lean

open Lean

#guard_msgs in
def branchCount (s : Syntax) : Nat :=
  match s with
  | `(doElem|if $_:doIfProp then $_ else $_) => 0
  | `(doElem|if $_:doIfCond then $_ $[else if%$tks $conds:doIfCond then $ts]* $[else $_]?) =>
    conds.size + ts.size
  | _ => 0
