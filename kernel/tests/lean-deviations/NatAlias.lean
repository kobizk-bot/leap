/- At `LEAN_NAT_MAX_SIZE` below 8 (such as 0 or 7), stock Lean 4.36.0 refuses `t` because `lazy_delta_reduction` calls `reduce_nat` before delta-unfolding `oneAlias` (`type_checker.cpp:1051–1064`), hitting the numeral-size limit on `Nat.succ Nat.zero`. Leap unfolds `oneAlias` to `Nat.succ Nat.zero` and compares structurally without numeral reduction (`nbe.rs:6166–6236`), so Leap accepts `t` at limits 0, 7, 8, and the default 128 MiB. -/
def oneAlias : Nat := Nat.succ Nat.zero
axiom P : Nat → Prop
axiom p : P oneAlias
theorem t : P (Nat.succ Nat.zero) := p
