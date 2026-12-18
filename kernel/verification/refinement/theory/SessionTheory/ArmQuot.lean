module

public import SessionTheory.QuotSig

/-!
# Quotient head specifications and types
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-! ### Universe instances of a quotient head's type -/

theorem quotHeadSpec_instL {ζ : Sigs} {ℓ ℓ' : Nat} (E : Env ζ) (η : Head ζ .quot) (kq : KQuotKind)
    (ls : List (Level ℓ)) (σ : Param ℓ → Level ℓ') {Hs : HeadSpec ζ ℓ}
    (h : quotHeadSpec E η kq ls = some Hs) :
    quotHeadSpec E η kq (ls.map (·{σ})) = some (Hs.instL σ) := by
  cases kq <;> rcases ls with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp only [quotHeadSpec, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp [quotHeadSpec, HeadSpec.instL]

/-- From the conversion at the record's own universe parameters, the conversion at every
universe instance. -/
theorem quotHeadTy {ζ : Sigs} {E : Env ζ} {η : Head ζ .quot} {kq : KQuotKind} {n : Nat}
    {Hs₀ : HeadSpec ζ n} {A : Expr ζ n 0}
    (hH : quotHeadSpec E η kq ((List.finRange n).map Level.param) = some Hs₀)
    (hc : E[.nil] ⊢ A ≡ Hs₀.type typ) {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = n) :
    ∃ Hs : HeadSpec ζ ℓ, quotHeadSpec E η kq ls = some Hs ∧
      E[.nil] ⊢ Hs.type ≡ A{fun i : Param n => ls[i.val]'(by have := i.isLt; omega)} typ := by
  let σ : Param n → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
  have hls : ((List.finRange n).map Level.param).map (·{σ}) = ls := by
    apply List.ext_getElem (by simp [hlen])
    intro i h₁ h₂
    simp [σ]
  refine ⟨Hs₀.instL σ, hls ▸ quotHeadSpec_instL E η kq _ σ hH, ?_⟩
  rw [HeadSpec.type_instL]
  simpa using TypeEqR.instLevel σ hc.symm

end Leap.SessionTheory
