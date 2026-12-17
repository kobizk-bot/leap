/-! A `simp` nested in another `simp`'s arguments, which name the let variable `U`, unfolds `U` where it is an argument
(here of `S.p`, for the discrimination tree lookup of `S.p_of`), though the nested tactic block's context declares
`U` anew (an alias): it is the same free variable as the set's member (grh-compact's `HeckeContinuation`,
`fun x _ ↦ by simpa using congr(‖$(h.2 x)‖)` proving `principalIdele x ∈ U` among the arguments of `simpa [U, …]`). -/
structure S where
  p : Nat → Prop

def S.of (q : Nat → Prop) : S := ⟨q⟩

@[simp] theorem S.p_of (q : Nat → Prop) (x : Nat) : (S.of q).p x ↔ q x := Iff.rfl

example (P : Nat → Prop) (h : P 1) : P 1 := by
  let U := S.of fun x => x = x
  simpa [(fun x => by simp : ∀ x, U.p x), U] using id h
