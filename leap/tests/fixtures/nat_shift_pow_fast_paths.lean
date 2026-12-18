/-! `Nat.shiftLeft` with base `0` and `Nat.pow` with base `0`/`1` or exponent `0` must not
overflow `usize` or OOM on huge `BigInt` shift/exponent operands. -/

/-- info: 0 -/
#guard_msgs in
#eval (0 : Nat) <<< (2 ^ 100)

/-- info: 1 -/
#guard_msgs in
#eval (1 : Nat) ^ (2 ^ 100)

/-- info: 0 -/
#guard_msgs in
#eval (0 : Nat) ^ (2 ^ 100)

/-- info: 1 -/
#guard_msgs in
#eval (0 : Nat) ^ 0

/-- info: 1 -/
#guard_msgs in
#eval (2 ^ 100 : Nat) ^ 0
