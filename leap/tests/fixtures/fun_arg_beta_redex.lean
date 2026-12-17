module

/-! Expected type propagation instantiates the function type's metavariables once the arguments before the next
explicit one are elaborated: a function argument's expected type then unfolds with the earlier argument substituted
as a lambda, so its goal keeps the beta redex `dsimp only` reduces (as Mathlib's `IntegrableOn.congr_fun`). -/

def BetaRedexP (f : Nat → Nat) (s : Nat → Prop) : Prop := ∀ x, s x → f x = f x

def BetaRedexEqOn (f g : Nat → Nat) (s : Nat → Prop) : Prop := ∀ ⦃x⦄, s x → f x = g x

theorem BetaRedexP.congr_fun {f g : Nat → Nat} {s : Nat → Prop} (_h : BetaRedexP f s) (_e : BetaRedexEqOn f g s)
    (_hs : True) : BetaRedexP g s := fun _ _ => rfl

theorem betaRedexKept (m : BetaRedexP (fun x => x + 1) (fun _ => True)) :
    BetaRedexP (fun x => 1 + x) (fun _ => True) := by
  refine m.congr_fun (fun x _ => ?_) trivial
  dsimp only
  exact Nat.add_comm x 1
