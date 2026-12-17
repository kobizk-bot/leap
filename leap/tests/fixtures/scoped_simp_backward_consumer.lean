import CompPoly.Bivariate.Bytes

-- The namespace is closed: the forward lemma stays a simp lemma.
example (n : Nat) : scopedSimpF n = n + 1 := by simp

-- Open, the backward lemma is in force and the forward one erased.
section
open ScopedSimpBackward
example (n : Nat) : n + 1 = scopedSimpF n := by simp
end

-- Closed again.
example (n : Nat) : scopedSimpF (n + 1) = n + 2 := by simp
