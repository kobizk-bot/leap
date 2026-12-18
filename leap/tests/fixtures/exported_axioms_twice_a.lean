module

public section

def probeCast {α β : Sort u} (h : α = β) (a : α) : β := h ▸ a

theorem probeCast_test1 (h : Nat = Nat) (x : Nat) : probeCast h (x + 0) = probeCast h x := by simp

theorem probeCast_test2 (h : Nat = Nat) (x : Nat) : probeCast h (x + 0) = probeCast h x := by simp
