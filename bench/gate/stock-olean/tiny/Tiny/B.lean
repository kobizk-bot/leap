import Tiny.A

theorem fib_two : fib 2 = 1 := by decide

example (p q : Point) : (p ⊕⊕ q).x = p.x + q.x := by simp [Point.add]

theorem add_x' (p q : Point) : (p + q).x = p.x + q.x := by simp

def twice (p : Point) : Point := p + p

theorem ack_zero (n : Nat) : ack 0 n = n + 1 := by simp [ack]

#eval fib 10

example : (2 : Point).x = 2 := by simp only [Point.ofNat_x]

open scoped Last in
example {n : Nat} (i : Fin (n + 1)) : i = Fin.last n ∨ ∃ j : Fin n, i = j.castSucc := by
  cases i with
  | last => exact Or.inl rfl
  | cast j => exact Or.inr ⟨j, rfl⟩
