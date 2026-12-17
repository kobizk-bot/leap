/-- A structure with a recursive function, an instance, a simp lemma and notation. -/
structure Point where
  x : Nat
  y : Nat
deriving Repr, DecidableEq

def Point.add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩

instance : Add Point := ⟨Point.add⟩

@[simp] theorem Point.add_x (p q : Point) : (p + q).x = p.x + q.x := rfl

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

notation:65 a " ⊕⊕ " b => Point.add a b

instance (n : Nat) : OfNat Point n := ⟨⟨n, 0⟩⟩

theorem Point.ofNat_x (n : Nat) : Point.x (no_index (OfNat.ofNat n)) = n := rfl

namespace Last
attribute [scoped cases_eliminator] Fin.lastCases
end Last
