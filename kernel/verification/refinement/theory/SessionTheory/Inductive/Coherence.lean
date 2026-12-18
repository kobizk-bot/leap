module

public import SessionTheory.DiscoverRun
public import SessionTheory.World
public import SessionTheory.Inductive.StageInj

@[expose] public section

/-!
# Coherence of readings at a stage

At a stage rule set `K` of a block (`stageFRules`, `stageCRules`, `stageR0Rules`) the successor world is
not known to be well formed, so the convertibility of two readings of one tree cannot come from the
successor's metatheory. It comes from the predecessor's, through the slot interpretation of the stage
metatheory (inductive theory, section 10, L1–L7): any reading of a tree is convertible at `K` to a chosen
reading whose projections carry their predecessor certificates (`ExprDenotesC`). This is L8, the stage
form of `exprDenotes_unique_defeq_gen`.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

section Equiv

variable {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ : Nat}

theorem app_typed_congr_at (hQ : K.QuotRegular) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {f₁ f₂ a₁ a₂ D : Expr ζ ℓ n}
    {B : Expr ζ ℓ (n + 1)} (hf : E[Γ] ⊢[K] f₁ ≡ f₂ : .forallE D B) (ha : E[Γ] ⊢[K] a₁ ≡ a₂ : D) :
    E[Γ] ⊢[K] .app f₁ a₁ ≡ .app f₂ a₂ : B.inst a₁ := by
  have ⟨_, hπTy⟩ := hf.regular hQ
  have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := DefeqR.forallE_inv hπTy
  exact DefeqR.appDF hD hB hf ha (DefeqR.inst_congr hB ha hQ)

end Equiv

section Proj

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι} {ℓ : Nat}
  (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
  (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
include hE₀ hI hK

/-- The parameters and major premise of a typed projection at a stage rule set are typed. -/
theorem canonicalProjTerm_typing_inv_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {ι' : IndSig}
    {η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')} {ηU : Head (ζ₀.snoc (.inductive ι)) (.inductive PUnit.sig)}
    {s : Fin ι'.nsorts} {c : Fin (ι'.nctors s)} {hi : IsEmpty (Fin (ι'.nindices s))}
    {ls : Fin ι'.nlevels → Level ℓ} {v : Level ℓ} {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {fieldIdx : Fin (ι'.ctors s c).nfields ⊕ Fin (ι'.ctors s c).nrecFields} {maj T : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (ht : (E₀.snoc (.inductive I))[Γ] ⊢[K]
      canonicalProjTerm (E₀.snoc (.inductive I)) η ηU s c hi ls v ps fieldIdx maj : T) :
    (∀ p, (E₀.snoc (.inductive I))[Γ] ⊢[K] ps p : ((E₀.snoc (.inductive I)).get η).block.paramType ls ps p) ∧
    ((E₀.snoc (.inductive I))[Γ] ⊢[K] maj : .ind η s ls ps hi.elim) := by
  have hB := inductiveWF_stage hE₀ hI hK η
  unfold canonicalProjTerm derivedProjTerm at ht
  obtain ⟨ps₁, _, _, is₁, maj₁, _, hps, _, _, _, hmaj, _, _⟩ := DefeqR.recr_inv ht
  have hps_r : ∀ p, (E₀.snoc (.inductive I))[Γ] ⊢[K] ps p :
      ((E₀.snoc (.inductive I)).get η).block.paramType ls ps p := fun p =>
    (hB.paramType_congr p hps).conv (hps p).right
  have hindEq : (E₀.snoc (.inductive I))[Γ] ⊢[K] .ind η s ls ps₁ is₁ ≡ .ind η s ls ps hi.elim :
      .sort ((E₀.snoc (.inductive I)).get η).block.level{ls} :=
    DefeqR.indDF hps (fun i => hi.elim i) hB.indDF_allow
  have hsortEq : ((E₀.snoc (.inductive I)).get η).block.sortType η (.inl s) ls ps₁ is₁ = .ind η s ls ps₁ is₁ := rfl
  rw [hsortEq] at hmaj
  exact ⟨hps_r, DefeqR.defeqDF hindEq hmaj.right⟩

/-- Projection congruence at a stage rule set. -/
theorem canonicalProjTerm_congr_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok) {ι' : IndSig}
    {η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')} {ηU : Head (ζ₀.snoc (.inductive ι)) (.inductive PUnit.sig)}
    {s : Fin ι'.nsorts} {c : Fin (ι'.nctors s)} {hi : IsEmpty (Fin (ι'.nindices s))}
    {ls : Fin ι'.nlevels → Level ℓ} {v : Level ℓ} {ps₁ ps₂ : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {fieldIdx : Fin (ι'.ctors s c).nfields ⊕ Fin (ι'.ctors s c).nrecFields}
    {maj₁ maj₂ T : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hps : ∀ p, ∃ T', (E₀.snoc (.inductive I))[Γ] ⊢[K] ps₁ p ≡ ps₂ p : T')
    (hmaj : ∃ T', (E₀.snoc (.inductive I))[Γ] ⊢[K] maj₁ ≡ maj₂ : T')
    (ht : (E₀.snoc (.inductive I))[Γ] ⊢[K]
      canonicalProjTerm (E₀.snoc (.inductive I)) η ηU s c hi ls v ps₁ fieldIdx maj₁ : T) :
    (E₀.snoc (.inductive I))[Γ] ⊢[K]
      canonicalProjTerm (E₀.snoc (.inductive I)) η ηU s c hi ls v ps₁ fieldIdx maj₁ ≡
      canonicalProjTerm (E₀.snoc (.inductive I)) η ηU s c hi ls v ps₂ fieldIdx maj₂ : T := by
  have hσ : ∀ (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (maj : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
      (canonicalProjTerm (E₀.snoc (.inductive I)) η ηU s c hi ls v (fun p => .var p.castSucc) fieldIdx
        (.var (Fin.last _))).subst (Fin.snoc (α := fun _ => Expr (ζ₀.snoc (.inductive ι)) ℓ n) ps maj) =
      canonicalProjTerm (E₀.snoc (.inductive I)) η ηU s c hi ls v ps fieldIdx maj := by
    intro ps maj
    rw [canonicalProjTerm_subst]
    simp
  have h := subst_congr_or_eq_at hE₀ hI hK
    (σ₁ := Fin.snoc (α := fun _ => Expr (ζ₀.snoc (.inductive ι)) ℓ n) ps₁ maj₁)
    (σ₂ := Fin.snoc (α := fun _ => Expr (ζ₀.snoc (.inductive ι)) ℓ n) ps₂ maj₂) hΓ
    (fun w => by
      refine Fin.lastCases ?_ (fun p => ?_) w
      · simp only [Fin.snoc_last]; exact .inr hmaj
      · simp only [Fin.snoc_castSucc]; exact .inr (hps p))
    (by rw [hσ]; exact ht)
  rwa [hσ, hσ] at h

end Proj

end Leap.SessionTheory
