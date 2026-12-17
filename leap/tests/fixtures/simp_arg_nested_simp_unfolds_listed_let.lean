/-! A `simp` elaborated within another `simp`'s arguments runs with the let variables those arguments name in its
`zetaDeltaSet` (`elabSimpArgs`' `withTrackingZetaDeltaSet`), and keeps them when its own arguments name none: the
nested `simp [M]` unfolds `C` (grh-compact's `BranchingVector`, `(Matrix.ext (by simp [comulMatrix]) : Cᴴ = Cᵀ)` among
the arguments of a `simpa` naming `C`). -/

def M (i : Nat) : Nat := i + 1

example (P : Nat → Prop) (h : P 1) : P 1 := let C := M; by
  simpa [(funext (by simp [M]) : C = fun i => i + 1), C] using id h
