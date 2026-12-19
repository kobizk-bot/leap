/- At the default 128 MiB `LEAN_NAT_MAX_SIZE`, stock Lean 4.36.0 (`lean` and `leanchecker`) refuses `t` because `lazy_delta_reduction` calls `reduce_nat` before delta-unfolding `big` (`type_checker.cpp:1051–1064`), hitting the `Nat.pow` size estimate (`8 * 16777217 > 128 MiB`, `type_checker.cpp:636–639`). Leap unfolds `big` to structurally identical `2 ^ 16777217` without numeral reduction (`nbe.rs:6166–6236`), so Leap accepts `t` at the default 128 MiB limit (and at any limit >= 8 that permits the 8-byte literals `2` and `16777217`). -/
def big : Nat := 2 ^ 16777217
axiom P : Nat → Prop
axiom p : P big
theorem t : P (2 ^ 16777217) := p
