/-! `simp` builds the congruence proof of an argument applied beyond a local function's parameters in its caller's
configuration, where the function's type, headed by a let variable the simp set does not name, unfolds to a `∀`, as
Lean's `simpAppUsingCongr` does outside `withSimpMetaConfig`. -/

theorem letFamilyCongr (v : Fin 3 → Nat) (j : Fin 3) : True := by
  let F : Nat → Type := fun n => Fin n → Nat
  have key : ∀ (c : Nat → F 3), c = (fun _ => v) → c 7 j = v j := by
    intro c h
    simp only [h]
  trivial
