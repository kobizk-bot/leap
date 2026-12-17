-- Instance retrieval reduces the goal under the current `zetaDelta`: inside `simp`'s unification (`zetaDelta :=
-- false`) `M W` finds no candidates, as the let-bound `W` stays folded, and afterwards, with the same local
-- instances, `inferInstance` (`zetaDelta := true`) unfolds `W` to `Base` and finds `instMBase`.

def Base := Nat
class N (α : Type) where n : α
class M (α : Type) extends N α
instance : M Base := { n := (0 : Nat) }
abbrev Wrap := Base

def k {α : Type} [N α] (x : α) : α := x
theorem k_eq {α : Type} [M α] (x : α) : k x = x := rfl

#guard_msgs in
example : True := by
  let W : Type := Wrap
  let i : N W := ⟨(0 : Nat)⟩
  have : ∀ x : W, @k W i x = x := by
    intro x
    simp only [k_eq]
  trivial
