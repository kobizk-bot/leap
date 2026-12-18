module

public import SessionTheory.Inductive.Slots

@[expose] public section

/-!
# Readings That Depend Only on Family Slots

An expression of the extension with no constructor or recursor node at the new head
(`Expr.NoSelfCtorRecr`) reads the same behind two slot assignments that agree on family slots up to a
renaming of the slot context.
-/

namespace Leap.SessionTheory

open Metalean

variable {ζ₀ : Sigs} {ι : IndSig}

section Agree

variable {ℓ' ℓ N₁ N₂ : Nat} (lv : Param ℓ' → Level ℓ)

/-- Rename the slot context and keep the local variables after it. -/
def prefRen (ρ : Ren N₁ N₂) (n : Nat) : Ren (N₁ + n) (N₂ + n) := fun v =>
  if h : v.val < N₁ then ⟨(ρ ⟨v.val, h⟩).val, by have := (ρ ⟨v.val, h⟩).isLt; omega⟩
  else ⟨N₂ + (v.val - N₁), by omega⟩

theorem prefRen_natAdd (ρ : Ren N₁ N₂) {n : Nat} (v : Var n) :
    prefRen ρ n (Fin.natAdd N₁ v) = Fin.natAdd N₂ v := by
  apply Fin.ext
  simp [prefRen]

theorem prefRen_lift (ρ : Ren N₁ N₂) {n : Nat} : prefRen ρ (n + 1) = (prefRen ρ n).lift := by
  funext v
  apply Fin.ext
  simp only [prefRen, Ren.lift]
  by_cases h₁ : v.val < N₁
  · simp [h₁, show v.val < N₁ + n by omega]
  · by_cases h₂ : v.val < N₁ + n
    · simp [h₁, h₂]
    · simp [h₁, h₂]; omega

theorem wkN_rename_prefRen (ρ : Ren N₁ N₂) {n : Nat} (e : Expr ζ₀ ℓ N₁) :
    (e.wkN n).rename (prefRen ρ n) = (e.rename ρ).wkN n := by
  rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename]
  congr 1
  funext v
  apply Fin.ext
  simp [prefRen, Ren.comp, Ren.wkN]

end Agree

end Leap.SessionTheory
