import Init
set_option maxHeartbeats 20000

-- Converting the Option recursor must evaluate the bounded digit test in its major premise.
def readZero (n : Nat) : Option Nat :=
  if Nat.all n (fun i _ => decide (i < n)) then some 0 else none

theorem resolve_max_zero :
    Option.rec 1 (fun i => max i i) (readZero 128) = 0 := by rfl
