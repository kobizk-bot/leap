/-! GuessLex's tactic runs on a recursive call's goal after `MVarId.cleanup`: the context keeps only what the goal
uses, not the packed argument of the unary definition. -/

def dup2 (x : Nat) (a : Nat) (_b : x ≠ x → Nat := fun _ => a) := a

/--
trace: n : Nat
⊢ n < n.succ
n m : Nat
⊢ n < n.succ
-/
#guard_msgs in
def rec : Nat → Nat → Nat
 | 0, _m => 1
 | n+1, m => dup2 n (rec n (m + 1))
decreasing_by
  trace_state
  decreasing_tactic
