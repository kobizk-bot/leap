/-! Lean's `Nat` options have no bound: limits larger than any machine word are limits no search or count reaches. -/

set_option synthInstance.maxSize 1000000000000000000000000
set_option maxHeartbeats 100000000000000000000000
set_option maxRecDepth 100000000000000

example : Inhabited (Nat × List Nat) := inferInstance

set_option synthInstance.maxSize 1000000000000000 in
example : Inhabited (List (Nat × Nat)) := inferInstance
