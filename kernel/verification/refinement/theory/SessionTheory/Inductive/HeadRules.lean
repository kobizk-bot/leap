module

public import SessionTheory.Inductive.SlotsTyped
public import SessionTheory.Inductive.SlotsBack
public import SessionTheory.Heads

@[expose] public section

/-!
# The Rule Set at Which a Role's Head Type Is Formed

A family's head type is formed without any rule at the new head, a constructor's with the family rule, a
recursor's with the family and constructor rules (`headRules`). Each rule set permits only roles of lower
rank (`permitted_headRules_rank`), and every role's head telescope and return type are well formed at it
(`headType_wf`).
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value Leap.EndStatement

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}

/-- All rules at older heads and none at the new head. -/
def olderRules : HeadRuleSet (ζ₀.snoc (.inductive ι)) :=
  ⟨fun η _ =>
    match η with
    | .there _ => True
    | .here => False⟩

/-- The rule set at which a role's head type is formed. -/
def headRules : Slot ι ℓ → HeadRuleSet (ζ₀.snoc (.inductive ι))
  | .fam .. => olderRules
  | .ctor .. => HeadRuleSet.noRec
  | .recr .. => stageCRules

theorem headRules_formation (x : Slot ι ℓ) :
    ∀ k, (headRules (ζ₀ := ζ₀) x).allow .here k → k = .indDF ∨ k = .ctorDF ∨ k = .recrDF := by
  intro k hk
  cases x with
  | fam => exact hk.elim
  | ctor => exact .inl hk
  | recr =>
    rcases hk with hk | hk
    · exact .inl hk
    · exact .inr (.inl hk)

theorem permitted_headRules_rank {x y : Slot ι ℓ} (h : Permitted (headRules (ζ₀ := ζ₀) x) I y) :
    y.rank < x.rank := by
  cases x <;> cases y <;> simp_all [Permitted, headRules, olderRules, HeadRuleSet.noRec, stageCRules, Slot.rank]

theorem noRec_le_stageC : (HeadRuleSet.noRec (ζ₀ := ζ₀) (ι := ι)).Le stageCRules := by
  intro _ η k hk
  cases η with
  | here => exact .inl hk
  | there _ => trivial

theorem stageC_quotRegular : (stageCRules (ζ₀ := ζ₀) (ι := ι)).QuotRegular := by
  intro η _
  cases η with
  | there _ => trivial

/-- Every role's head telescope and return type are well formed at its rule set. -/
theorem headType_wf (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) (x : Slot ι ℓ) :
    (E₀.snoc (.inductive I))[(slotSpec E₀ I x).tele] ⊢[headRules x] ok ∧
    ∃ u, (E₀.snoc (.inductive I))[(slotSpec E₀ I x).tele] ⊢[headRules x] (slotSpec E₀ I x).ret : .sort u := by
  cases x with
  | fam s ls =>
    have hT : TeleWF E₀ (fun _ => True) .nil (I.params ++ I.indices s) :=
      hI.params.append (by simpa using hI.indices s)
    have hTl := hT.instLevel (Q := fun _ => True) ls fun _ => trivial
    have hmap := TeleWFR.map (Env.Prefix.step (entry := .inductive I) .refl) (K₂ := olderRules)
      (fun η _ _ => by cases η <;> trivial) hTl
    refine ⟨?_, ⟨_, .sortDF⟩⟩
    change CtxWFR (E₀.snoc (.inductive I)) olderRules ((((E₀.snoc (.inductive I)).get .here).block.argTele s){ls})
    simp only [Inductive.argTele, Ctx.instL_append]
    have hok := hmap.appendCtxWF .nil
    exact (by simpa [Ctx.instL_append, Ctx.map_append] using hok :
      CtxWFR (E₀.snoc (.inductive I)) olderRules
        ((Ctx.map (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs I.params){ls} ++
          (Ctx.map (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs (I.indices s)){ls}))
  | ctor s c ls =>
    have hB := inductiveWF_here (K := HeadRuleSet.noRec) hE₀ hI (fun _ _ h => h) HeadRuleSet.noRec_quotRegular
    have htele := (ctorCanonVarsR (s := s) (c := c) (ls := ls) hB).1
    exact ⟨htele, ⟨_, ctorHeadSpec_ret_of_substR (p := Perm.id _) hB
      (Perm.toSubst_wf (Perm.id _) htele (Perm.teleMatch_id _))⟩⟩
  | recr s ls l =>
    have hB := inductiveWF_here (K := stageCRules) hE₀ hI noRec_le_stageC stageC_quotRegular
    obtain ⟨htele, hret⟩ := recrHeadSpec_ret_wfR (s := s) (ls := ls) (l := l) hB (.inr rfl)
    exact ⟨htele, ⟨_, hret⟩⟩

end Leap.SessionTheory
