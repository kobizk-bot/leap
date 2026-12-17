/-! `generalize … at h` finds the occurrence in `h` up to instance unfolding, as Strata's
`StructuredToUnstructuredCorrect` does after `simp only [bind, StateT.bind, pure, StateT.pure] at h_gen`: the pattern's
`do` block (`bind`, `pure`, a `match` on the pair) against `simp`'s `StateT.bind`, `StateT.pure` and projections. -/

def f (l : List (String × Nat)) : StateM Nat (List Nat) :=
  l.mapM (fun (s, i) => do
    let a ← if s.isEmpty then pure 0 else pure 1
    pure (a + i))

example (l : List (String × Nat)) (n : Nat) (r : List Nat) (m : Nat) (h : f l n = (r, m)) : True := by
  simp only [f, bind, pure] at h
  generalize hq : ((l.mapM (fun (s, i) => do
      let a ← if s.isEmpty then pure 0 else pure 1
      pure (a + i))) : StateM Nat (List Nat)) n = q at h
  have : q = (r, m) := h
  trivial
