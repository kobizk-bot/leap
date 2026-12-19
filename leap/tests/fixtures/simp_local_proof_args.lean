/- The lets explicitly passed to simp share most of their fields. The local proof's argument
is a wildcard in the discrimination tree, so indexing it need not expand any of these updates. -/
structure Fields where
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  d : Nat := 0
  e : Nat := 0
  f : Nat := 0
  g : Nat := 0
  h : Nat := 0
  i : Nat := 0
  j : Nat := 0
  k : Nat := 0
  l : Nat := 0
  m : Nat := 0
  n : Nat := 0
  o : Nat := 0
  p : Nat := 0

example (f : Fields → Nat) (h : ∀ s, f s = 0) : ∃ s, f s = 0 := by
  let a : Fields := { a := 1 }
  let b := { a with b := 2 }
  let c := { b with c := 3 }
  let d := { c with d := 4 }
  let e := { d with e := 5 }
  let u := { e with f := 6 }
  let v := { u with g := 7 }
  have hx := h v
  refine ⟨v, ?_⟩
  simp only [hx, a, b, c, d, e, u, v]
