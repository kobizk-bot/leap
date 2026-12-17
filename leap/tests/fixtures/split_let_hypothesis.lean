module

/-! `split`'s discharger proves a nested condition by a hypothesis about a let variable, the condition about its
value: its unifications run in the caller's configuration, which unfolds let variables, not in simp's. The second
branch's nested `if` is gone after the split, so `rfl` closes it. -/

public theorem split_reduces_by_let_hypothesis (n : Nat) :
    let m := n + 1
    m = 2 → (if n = 0 then 0 else if n + 1 = 2 then 1 else 2) = 1 := by
  intro m hm
  split
  · omega
  · exact rfl
