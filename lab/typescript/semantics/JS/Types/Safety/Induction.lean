import JS.Types.Safety.Tests

/-!
# Recursion over derivations

The typing judgments are one mutual inductive family; `has_type_rec` applies its recursor with a
property of expression derivations and `True` for the others, so a proof by recursion over an
expression derivation handles `subsume` with the property for its premise.
-/

namespace JS.Types

/-- Recursion over the typing judgments with a property of expression derivations only. -/
macro "has_type_rec " P:term " using " hd:term : tactic => `(tactic|
  apply HasType.rec (motive_1 := $P)
    (motive_2 := fun _ _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ => True) (motive_5 := fun _ _ _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ _ _ _ => True) (motive_7 := fun _ _ _ _ _ _ _ _ => True)
    (motive_8 := fun _ _ _ _ _ _ _ => True) (motive_9 := fun _ _ _ _ _ _ _ _ _ => True)
    (motive_10 := fun _ _ _ _ _ _ => True) (motive_11 := fun _ _ _ _ _ _ => True)
    (motive_12 := fun _ _ _ _ _ _ => True) (motive_13 := fun _ _ _ _ _ _ => True)
    (motive_14 := fun _ _ _ _ => True) (motive_15 := fun _ _ _ _ _ _ => True)
    (motive_16 := fun _ _ _ _ _ _ => True) (motive_17 := fun _ _ _ _ _ _ _ => True)
    (motive_18 := fun _ _ _ _ _ _ _ _ => True) (motive_19 := fun _ _ _ _ _ _ _ => True)
    (motive_20 := fun _ _ _ _ _ _ => True) (motive_21 := fun _ _ _ _ _ => True)
    (motive_22 := fun _ _ _ _ _ _ => True) (motive_23 := fun _ _ _ _ _ _ => True)
    (motive_24 := fun _ _ _ _ _ _ => True) (motive_25 := fun _ _ _ _ _ _ _ => True)
    (motive_26 := fun _ _ _ _ _ _ => True) (t := $hd))

set_option maxHeartbeats 4000000 in
theorem HasType.ident_inv {Γ : Ctx} {Φ : Fl} {e : Expr} {τ : Ty} {t f : Fl}
    (hd : HasType Γ Φ e τ t f) : ∀ y, e = .ident y → Φ.isSome = true → (Γ.lookup y).isSome = true := by
  has_type_rec (fun Γ Φ e _ _ _ _ => ∀ y, e = .ident y → Φ.isSome = true → (Γ.lookup y).isSome = true) using hd
  case subsume => intro _ _ _ _ _ _ _ _ _ ih; exact ih
  case ident => intro _ _ _ _ _ hx _ _ y he _; cases he; simp [hx]
  all_goals intros
  all_goals first
    | trivial
    | (rename_i he _; cases he; done)

end JS.Types
