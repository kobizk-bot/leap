inductive Marked (f : Nat → Nat) : Nat → Prop where
  | mk (h : f 0 = 1) : Marked f 0

theorem simp_all_keeps_explicit_local_hyp (f g : Nat → Nat)
    (nodes : ∀ x, f x = g x) (h : g 0 = 1) : Marked f 0 := by
  try simp_all [nodes]
  exact .mk (by simpa only [nodes] using h)

theorem simp_all_keeps_explicit_local_hyp_with_progress (f g : Nat → Nat)
    (nodes : ∀ x, f x = g x) (h : g 0 = 1) (h2 : 1 + 1 = 2) : Marked f 0 := by
  simp_all [nodes]
  exact .mk (by simpa only [nodes] using h)
