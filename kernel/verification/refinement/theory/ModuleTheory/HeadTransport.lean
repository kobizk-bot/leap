module

public import SessionTheory.Heads
public import SessionTheory.SigsEmb

/-! # Head renaming of constructor, recursor, and projection syntax -/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement

namespace Layered.Check

/-! ### 1. `mapHead` on `RoleCoord`, `IndBlockDecor`, `LocalTele`, and `mentions` -/

section EndSyntaxMapHead

variable {ζ ζ₁ ζ₂ ζ₃ : Sigs} {ℓ n m : Nat} {ι : IndSig}

/-- Head-renaming action on `RoleCoord`. -/
def roleCoordMapHead (r : HeadRen ζ₁ ζ₂) : RoleCoord (ζ := ζ₁) → RoleCoord (ζ := ζ₂)
  | .const k nl η => .const k nl (r.apply η)
  | .ind η s => .ind (r.apply η) s
  | .ctor η s c => .ctor (r.apply η) s c
  | .recr η s => .recr (r.apply η) s
  | .quotTy η => .quotTy (r.apply η)
  | .quotMk η => .quotMk (r.apply η)
  | .quotLift η => .quotLift (r.apply η)
  | .quotInd η => .quotInd (r.apply η)

/-- Head-renaming action on `IndBlockDecor`. -/
def indBlockDecorMapHead {E₁ : Env ζ₁} {E₂ : Env ζ₂} {η : Head ζ₁ (.inductive ι)}
    (r : HeadRen ζ₁ ζ₂) (d : IndBlockDecor E₁ η) : IndBlockDecor E₂ (r.apply η) where
  ctorPerm := d.ctorPerm
  srcFields s c := (d.srcFields s c).mapHead r
  onlyProp := d.onlyProp

/-- Head-renaming action on `LocalTele`. -/
def localTeleMapHead (r : HeadRen ζ₁ ζ₂) : {n m : Nat} → LocalContext ζ₁ ℓ n m → LocalContext ζ₂ ℓ n m
  | _, _, .nil => .nil
  | _, _, .snocVar Ξ A => .snocVar (localTeleMapHead r Ξ) (A.mapHead r)
  | _, _, .snocLet Ξ A v => .snocLet (localTeleMapHead r Ξ) (A.mapHead r) (v.mapHead r)

@[simp] theorem localTeleMapHead_letSubst (r : HeadRen ζ₁ ζ₂) (Ξ : LocalContext ζ₁ ℓ n m) (v : Var n) :
    (localTeleMapHead r Ξ).letSubst v = (Ξ.letSubst v).mapHead r := by
  induction Ξ with
  | nil => exact Fin.elim0 v
  | snocVar Ξ A ih =>
    cases v using Fin.lastCases with
    | last => simp [LocalContext.letSubst, localTeleMapHead]
    | cast v => simp [LocalContext.letSubst, localTeleMapHead, ih v]
  | snocLet Ξ A val ih =>
    cases v using Fin.lastCases with
    | last =>
      simp only [LocalContext.letSubst, localTeleMapHead, Subst.extend_last, Expr.mapHead_subst]
      congr 1; funext w; exact ih w
    | cast v => simp [LocalContext.letSubst, localTeleMapHead, ih v]

@[simp] theorem localTeleMapHead_toCtx (r : HeadRen ζ₁ ζ₂) (Ξ : LocalContext ζ₁ ℓ n m) :
    (localTeleMapHead r Ξ).toCtx = Ξ.toCtx.mapHead r := by
  induction Ξ with
  | nil => rfl
  | snocVar Ξ A ih =>
    simp only [LocalContext.toCtx, localTeleMapHead, Ctx.mapHead_snoc, ih, Expr.mapHead_subst]
    congr 2; funext v; exact localTeleMapHead_letSubst r Ξ v
  | snocLet Ξ A val ih =>
    exact ih

@[simp] theorem expr_mentions_mapHead (r : HeadRen ζ₁ ζ₂) {n : Nat} (e : Expr ζ₁ ℓ n) (v : Var n) :
    (e.mapHead r).mentions v = e.mentions v := by
  induction e with
  | var w => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | ind _ _ _ ps is ihps ihis =>
    simp only [Expr.mapHead, Expr.mentions]
    congr 1
    · congr 1; funext i; exact ihps i v
    · congr 1; funext i; exact ihis i v
  | ctor _ _ _ _ ps fds recFds ihps ihf ihr =>
    simp only [Expr.mapHead, Expr.mentions]
    congr 1
    · congr 1
      · congr 1; funext i; exact ihps i v
      · congr 1; funext i; exact ihf i v
    · congr 1; funext i; exact ihr i v
  | recr _ _ _ _ ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    simp [Expr.mapHead, Expr.mentions, ihps, ihms, ihmins, ihis, ihmaj]
  | quot _ _ α r' ihα ihr => simp [Expr.mapHead, Expr.mentions, ihα, ihr]
  | quotMk _ _ α r' a ihα ihr iha => simp [Expr.mapHead, Expr.mentions, ihα, ihr, iha]
  | quotLift _ _ _ α r' β f h a ihα ihr ihβ ihf ihh iha =>
    simp [Expr.mapHead, Expr.mentions, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd _ _ α r' β f a ihα ihr ihβ ihf iha =>
    simp [Expr.mapHead, Expr.mentions, ihα, ihr, ihβ, ihf, iha]
  | app f a ihf iha => simp [Expr.mapHead, Expr.mentions, ihf, iha]
  | lam t b iht ihb => simp [Expr.mapHead, Expr.mentions, iht, ihb]
  | forallE t b iht ihb => simp [Expr.mapHead, Expr.mentions, iht, ihb]
  | letE t val b iht ihv ihb => simp [Expr.mapHead, Expr.mentions, iht, ihv, ihb]

theorem punit_block_mapHead (r : HeadRen ζ₁ ζ₂) :
    inductiveMapHead r (PUnit.block (ζ := ζ₁)) = PUnit.block (ζ := ζ₂) := by
  simp only [PUnit.block, inductiveMapHead, Inductive.mk.injEq]
  refine ⟨rfl, funext fun s => rfl, trivial, funext fun s => funext fun c => ?_,
    funext fun a => Fin.elim0 a⟩
  rcases s with ⟨s, hs⟩
  rcases c with ⟨c, hc⟩
  have hs0 : s = 0 := by omega
  have hc0 : c = 0 := by subst hs0; simp at hc; omega
  subst hs0; subst hc0
  simp only [PUnit.ctorDecl, ctorMapHead, Ctor.mk.injEq]
  exact ⟨funext fun f => Fin.elim0 f, funext fun f => Fin.elim0 f, funext fun i => Fin.elim0 i⟩

@[simp] theorem punit_type_mapHead (r : HeadRen ζ₁ ζ₂) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (v : Level ℓ) :
    (PUnit.type ηU v (n := n)).mapHead r = PUnit.type (r.apply ηU) v := by
  simp only [PUnit.type, Expr.mapHead]
  congr 1 <;> funext i <;> exact Fin.elim0 i

@[simp] theorem punit_unit_mapHead (r : HeadRen ζ₁ ζ₂) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (v : Level ℓ) :
    (Checker.Value.PUnit.unit ηU v (n := n)).mapHead r = Checker.Value.PUnit.unit (r.apply ηU) v := by
  simp only [Checker.Value.PUnit.unit, Expr.mapHead]
  congr 1 <;> funext i <;> exact Fin.elim0 i

end EndSyntaxMapHead

/-! ### 2. Derived Projections, `GenericProjOK`, and `TelescopeProjOK` under `EnvMap` -/

section ProjMapHead

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ℓ n : Nat} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

theorem derivedProjMotives_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (hi : IsEmpty (Fin (ι.nindices s))) (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (motiveBody : Expr ζ₁ ℓ (n + 1)) (t : ι.SortIdx) :
    (derivedProjMotives E₁ η ηU s hi ls v ps motiveBody t).mapHead r =
      derivedProjMotives E₂ (r.apply η) (r.apply ηU) s hi ls v
        (fun p => (ps p).mapHead r) (motiveBody.mapHead r) t := by
  by_cases ht : t = .inl s
  · subst ht
    simp only [derivedProjMotives, ↓reduceIte, Expr.mapHead]
    congr 2; funext i; exact hi.elim i
  · simp only [derivedProjMotives, ht, ↓reduceIte, ctx_lam_mapHead, punit_type_mapHead,
      env_allMotiveTele_mapHead hE]

theorem derivedProjMinors_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (hi : IsEmpty (Fin (ι.nindices s))) (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (motiveBody : Expr ζ₁ ℓ (n + 1))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (t : ι.SortIdx) (d : Fin (ι.allNctors t)) :
    (derivedProjMinors E₁ η ηU s c hi ls v ps motiveBody fieldIdx t d).mapHead r =
      derivedProjMinors E₂ (r.apply η) (r.apply ηU) s c hi ls v
        (fun p => (ps p).mapHead r) (motiveBody.mapHead r) fieldIdx t d := by
  have hm : (fun t' => (derivedProjMotives E₁ η ηU s hi ls v ps motiveBody t').mapHead r) =
      derivedProjMotives E₂ (r.apply η) (r.apply ηU) s hi ls v
        (fun p => (ps p).mapHead r) (motiveBody.mapHead r) :=
    funext fun t' => derivedProjMotives_mapHead hE η ηU hi ls v ps motiveBody t'
  cases t with
  | inr a =>
    simp only [derivedProjMinors, ctx_lam_mapHead, punit_unit_mapHead, env_allCaseTele_mapHead hE, hm]
  | inl s' =>
    by_cases hs : s' = s
    · subst hs
      by_cases hd : d = c
      · subst hd
        simp only [derivedProjMinors, ↓reduceDIte, ctx_lam_mapHead, hE.get_block η,
          inductive_caseTele_mapHead, hm]
        congr 1
        cases fieldIdx <;> simp [projCaseVar, CtorSig.caseOrdinary, CtorSig.caseRecursive,
          CtorSig.fieldOrdinary, CtorSig.fieldRecursive]
      · simp only [derivedProjMinors, ↓reduceDIte, hd, ctx_lam_mapHead, punit_unit_mapHead,
          env_allCaseTele_mapHead hE, hm]
    · simp only [derivedProjMinors, hs, ↓reduceDIte, ctx_lam_mapHead, punit_unit_mapHead,
        env_allCaseTele_mapHead hE, hm]

theorem derivedProjTerm_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (hi : IsEmpty (Fin (ι.nindices s))) (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (motiveBody : Expr ζ₁ ℓ (n + 1))
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ₁ ℓ n) :
    (derivedProjTerm E₁ η ηU s c hi ls v ps motiveBody fieldIdx maj).mapHead r =
      derivedProjTerm E₂ (r.apply η) (r.apply ηU) s c hi ls v
        (fun p => (ps p).mapHead r) (motiveBody.mapHead r) fieldIdx (maj.mapHead r) := by
  simp only [derivedProjTerm, Expr.mapHead]
  congr 1
  · funext t; exact derivedProjMotives_mapHead hE η ηU hi ls v ps motiveBody t
  · funext t d; exact derivedProjMinors_mapHead hE η ηU hi ls v ps motiveBody fieldIdx t d
  · funext i; exact hi.elim i

theorem canonicalOrdProjMotive_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (hi : IsEmpty (Fin (ι.nindices s))) (ls : Fin ι.nlevels → Level ℓ)
    {n : Nat} (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (f : Fin (ι.ctors s c).nfields) :
    (canonicalOrdProjMotive E₁ η ηU s c hi ls ps f).mapHead r =
      canonicalOrdProjMotive E₂ (r.apply η) (r.apply ηU) s c hi ls
        (fun p => (ps p).mapHead r) f := by
  have hblk := hE.get_block η
  unfold canonicalOrdProjMotive
  dsimp only
  rw [Expr.mapHead_subst, Expr.mapHead_instL]
  have hty : (((E₂.get (r.apply η)).block.ctors s c).ordinary f).type =
      ((((E₁.get η).block.ctors s c).ordinary f).type).mapHead r := by
    rw [hblk]; rfl
  rw [hty]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left p =>
    simp only [Fin.append_left, Expr.mapHead_wk]
  | right j =>
    simp only [Fin.append_right, expr_mentions_mapHead]
    split
    · have ih := canonicalOrdProjMotive_mapHead hE η ηU hi ls (fun p => (ps p).wk) ⟨j.val, by omega⟩
      have hlv : (((E₂.get (r.apply η)).block.ctors s c).ordinary ⟨j.val, by omega⟩).level =
          (((E₁.get η).block.ctors s c).ordinary ⟨j.val, by omega⟩).level := by
        rw [hblk]; rfl
      have hpw : (fun p => ((ps p).wk).mapHead r) = fun p => ((ps p).mapHead r).wk :=
        funext fun p => Expr.mapHead_wk r (ps p)
      rw [derivedProjTerm_mapHead hE, ih, hpw, hlv]; rfl
    · rfl
termination_by f.val

theorem recFieldBaseType_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (rf : Fin (ι.ctors s c).nrecFields) :
    (recFieldBaseType E₁ η s c rf).mapHead r = recFieldBaseType E₂ (r.apply η) s c rf := by
  have hblk := hE.get_block η
  unfold recFieldBaseType
  rw [hblk]
  simp [inductiveMapHead, ctorMapHead, recField_instantiatedType_mapHead]
  rfl

theorem canonicalRecProjMotive_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (hi : IsEmpty (Fin (ι.nindices s))) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (rf : Fin (ι.ctors s c).nrecFields) :
    (canonicalRecProjMotive E₁ η ηU s c hi ls ps rf).mapHead r =
      canonicalRecProjMotive E₂ (r.apply η) (r.apply ηU) s c hi ls
        (fun p => (ps p).mapHead r) rf := by
  have hblk := hE.get_block η
  unfold canonicalRecProjMotive
  dsimp only
  rw [Expr.mapHead_subst, Expr.mapHead_instL, recFieldBaseType_mapHead hE]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left p =>
    simp only [Fin.append_left, Expr.mapHead_wk]
  | right j =>
    simp only [Fin.append_right, ← recFieldBaseType_mapHead hE, expr_mentions_mapHead]
    split
    · have ih := canonicalOrdProjMotive_mapHead hE η ηU hi ls (fun p => (ps p).wk) j
      have hlv : (((E₂.get (r.apply η)).block.ctors s c).ordinary j).level =
          (((E₁.get η).block.ctors s c).ordinary j).level := by
        rw [hblk]; rfl
      have hpw : (fun p => ((ps p).wk).mapHead r) = fun p => ((ps p).mapHead r).wk :=
        funext fun p => Expr.mapHead_wk r (ps p)
      rw [derivedProjTerm_mapHead hE, ih, hpw, hlv]; rfl
    · rfl

theorem canonicalProjMotive_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (hi : IsEmpty (Fin (ι.nindices s))) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) :
    (canonicalProjMotive E₁ η ηU s c hi ls ps fieldIdx).mapHead r =
      canonicalProjMotive E₂ (r.apply η) (r.apply ηU) s c hi ls
        (fun p => (ps p).mapHead r) fieldIdx := by
  cases fieldIdx with
  | inl f => exact canonicalOrdProjMotive_mapHead hE η ηU hi ls ps f
  | inr rf => exact canonicalRecProjMotive_mapHead hE η ηU hi ls ps rf

theorem canonicalProjTerm_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ηU : Head ζ₁ (.inductive PUnit.sig))
    (hi : IsEmpty (Fin (ι.nindices s))) (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ₁ ℓ n) :
    (canonicalProjTerm E₁ η ηU s c hi ls v ps fieldIdx maj).mapHead r =
      canonicalProjTerm E₂ (r.apply η) (r.apply ηU) s c hi ls v
        (fun p => (ps p).mapHead r) fieldIdx (maj.mapHead r) := by
  unfold canonicalProjTerm
  rw [derivedProjTerm_mapHead hE, canonicalProjMotive_mapHead hE]

theorem projCaseMotiveInst_mapHead {r : HeadRen ζ₁ ζ₂}
    (η : Head ζ₁ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (motiveBody : Expr ζ₁ ℓ (n + 1)) :
    (projCaseMotiveInst η s c ls ps motiveBody).mapHead r =
      projCaseMotiveInst (r.apply η) s c ls (fun p => (ps p).mapHead r) (motiveBody.mapHead r) := by
  unfold projCaseMotiveInst
  rw [expr_inst_mapHead, Expr.mapHead_subst]
  congr 1
  · congr 1; funext v
    cases v using Fin.lastCases <;> simp [Subst.lift, Expr.mapHead]
  · simp only [projCaseMajor, Expr.mapHead]
    congr 1
    · funext p; simp [CtorSig.caseParams, CtorSig.fieldParams]
    · funext f; simp [CtorSig.caseOrdinary, CtorSig.fieldOrdinary]
    · funext f; simp [CtorSig.caseRecursive, CtorSig.fieldRecursive]

theorem projCaseFieldType_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields) :
    (projCaseFieldType E₁ η s c ls ps fieldIdx).mapHead r =
      projCaseFieldType E₂ (r.apply η) s c ls (fun p => (ps p).mapHead r) fieldIdx := by
  unfold projCaseFieldType
  cases fieldIdx with
  | inl f =>
    simp only [hE.get_block η, inductiveMapHead, ctorMapHead, fieldMapHead,
      Expr.mapHead_subst, Expr.mapHead_instL]
    congr 1; funext v
    cases v using Fin.addCases <;> simp [Fin.append, CtorSig.caseParams, CtorSig.fieldParams,
      CtorSig.caseOrdinary, CtorSig.fieldOrdinary]
  | inr rf =>
    simp only [hE.get_block η, inductiveMapHead, ctorMapHead, recField_instantiatedType_mapHead]
    congr 1
    · funext p; simp [CtorSig.caseParams, CtorSig.fieldParams]
    · funext v
      cases v using Fin.addCases <;> simp [Fin.append, CtorSig.caseParams, CtorSig.fieldParams,
        CtorSig.caseOrdinary, CtorSig.fieldOrdinary]

theorem genericProjOK_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {η : Head ζ₁ (.inductive ι)} {ηU : Head ζ₁ (.inductive PUnit.sig)}
    {hi : IsEmpty (Fin (ι.nindices s))} {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    (h : GenericProjOK E₁ η ηU s c hi ls v fieldIdx) :
    GenericProjOK E₂ (r.apply η) (r.apply ηU) s c hi ls v fieldIdx := by
  induction h with
  | @inl v' f hpunit hcun hrec hmt hce hearlier ih =>
    have hpunit' : (E₂.get (r.apply ηU)).block = PUnit.block := by
      rw [hE.get_block, hpunit, punit_block_mapHead]
    have hrec' := (inductive_recAllowed_mapHead (E₁.get η).block r ls v').mpr hrec
    rw [← hE.get_block η] at hrec'
    have hmt' := defeq_mapHead hE hmt
    have hce' := defeq_mapHead hE hce
    have hSubstId : (fun p : Fin ι.nparams => (Subst.id p : Expr ζ₁ ℓ ι.nparams).mapHead r) = Subst.id := rfl
    have hΓm : (((E₁.get η).block.params{ls}).snoc (.ind η s ls Subst.id hi.elim)).mapHead r =
        ((E₂.get (r.apply η)).block.params{ls}).snoc (.ind (r.apply η) s ls Subst.id hi.elim) := by
      simp only [Ctx.mapHead_snoc, Ctx.mapHead_instL, hE.get_block η, inductiveMapHead, Expr.mapHead]
      congr 2; funext i; exact hi.elim i
    rw [hΓm, canonicalProjMotive_mapHead hE, hSubstId] at hmt'
    have hΓc : ((E₁.get η).block.params{ls} ++ (E₁.get η).block.caseTele η ls Subst.id
          (derivedProjMotives E₁ η ηU s hi ls v' Subst.id
            (canonicalProjMotive E₁ η ηU s c hi ls Subst.id (.inl f))) s c).mapHead r =
        (E₂.get (r.apply η)).block.params{ls} ++ (E₂.get (r.apply η)).block.caseTele (r.apply η) ls Subst.id
          (derivedProjMotives E₂ (r.apply η) (r.apply ηU) s hi ls v' Subst.id
            (canonicalProjMotive E₂ (r.apply η) (r.apply ηU) s c hi ls Subst.id (.inl f))) s c := by
      rw [Ctx.mapHead_append, Ctx.mapHead_instL, hE.get_block η, inductive_caseTele_mapHead]
      congr 1
      congr 1
      funext t
      rw [derivedProjMotives_mapHead hE, canonicalProjMotive_mapHead hE, hSubstId]
    rw [hΓc, projCaseMotiveInst_mapHead, canonicalProjMotive_mapHead hE,
      projCaseFieldType_mapHead hE, hSubstId] at hce'
    refine .inl hpunit' hcun hrec' hmt' hce' fun j hlt hm => ?_
    have hblk := hE.get_block η
    have hm1 : ((((E₁.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩) = true := by
      rw [hblk] at hm
      simpa [inductiveMapHead, ctorMapHead, fieldMapHead] using hm
    have hlv : (((E₂.get (r.apply η)).block.ctors s c).ordinary j).level =
        (((E₁.get η).block.ctors s c).ordinary j).level := by
      rw [hblk]; rfl
    rw [hlv]
    exact ih j hlt hm1
  | @inr v' rf hpunit hcun hrec hmt hce hearlier ih =>
    have hpunit' : (E₂.get (r.apply ηU)).block = PUnit.block := by
      rw [hE.get_block, hpunit, punit_block_mapHead]
    have hrec' := (inductive_recAllowed_mapHead (E₁.get η).block r ls v').mpr hrec
    rw [← hE.get_block η] at hrec'
    have hmt' := defeq_mapHead hE hmt
    have hce' := defeq_mapHead hE hce
    have hSubstId : (fun p : Fin ι.nparams => (Subst.id p : Expr ζ₁ ℓ ι.nparams).mapHead r) = Subst.id := rfl
    have hΓm : (((E₁.get η).block.params{ls}).snoc (.ind η s ls Subst.id hi.elim)).mapHead r =
        ((E₂.get (r.apply η)).block.params{ls}).snoc (.ind (r.apply η) s ls Subst.id hi.elim) := by
      simp only [Ctx.mapHead_snoc, Ctx.mapHead_instL, hE.get_block η, inductiveMapHead, Expr.mapHead]
      congr 2; funext i; exact hi.elim i
    rw [hΓm, canonicalProjMotive_mapHead hE, hSubstId] at hmt'
    have hΓc : ((E₁.get η).block.params{ls} ++ (E₁.get η).block.caseTele η ls Subst.id
          (derivedProjMotives E₁ η ηU s hi ls v' Subst.id
            (canonicalProjMotive E₁ η ηU s c hi ls Subst.id (.inr rf))) s c).mapHead r =
        (E₂.get (r.apply η)).block.params{ls} ++ (E₂.get (r.apply η)).block.caseTele (r.apply η) ls Subst.id
          (derivedProjMotives E₂ (r.apply η) (r.apply ηU) s hi ls v' Subst.id
            (canonicalProjMotive E₂ (r.apply η) (r.apply ηU) s c hi ls Subst.id (.inr rf))) s c := by
      rw [Ctx.mapHead_append, Ctx.mapHead_instL, hE.get_block η, inductive_caseTele_mapHead]
      congr 1
      congr 1
      funext t
      rw [derivedProjMotives_mapHead hE, canonicalProjMotive_mapHead hE, hSubstId]
    rw [hΓc, projCaseMotiveInst_mapHead, canonicalProjMotive_mapHead hE,
      projCaseFieldType_mapHead hE, hSubstId] at hce'
    refine .inr hpunit' hcun hrec' hmt' hce' fun j hm => ?_
    have hblk := hE.get_block η
    have hm1 : (recFieldBaseType E₁ η s c rf).mentions ⟨ι.nparams + j.val, by omega⟩ = true := by
      rw [← recFieldBaseType_mapHead hE, expr_mentions_mapHead] at hm
      exact hm
    have hlv : (((E₂.get (r.apply η)).block.ctors s c).ordinary j).level =
        (((E₁.get η).block.ctors s c).ordinary j).level := by
      rw [hblk]; rfl
    rw [hlv]
    exact ih j hm1

theorem srcFieldMentioned_mapHead {r : HeadRen ζ₁ ζ₂}
    {srcFields : Ctx ζ₁ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity (.inl s) c)} {f : Nat} :
    SrcFieldMentioned (srcFields.mapHead r) f ↔ SrcFieldMentioned srcFields f := by
  constructor <;> rintro ⟨k, hk, hfk, hm⟩
  · exact ⟨k, hk, hfk, by rw [ctx_entry_mapHead, expr_mentions_mapHead] at hm; exact hm⟩
  · exact ⟨k, hk, hfk, by rw [ctx_entry_mapHead, expr_mentions_mapHead]; exact hm⟩

theorem telescopeProjOK_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {η : Head ζ₁ (.inductive ι)} {ηU : Head ζ₁ (.inductive PUnit.sig)}
    {hi : IsEmpty (Fin (ι.nindices s))} {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {perm : Perm (ι.allCtorArity (.inl s) c)}
    {srcFields : Ctx ζ₁ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity (.inl s) c)}
    {idx : Fin (ι.allCtorArity (.inl s) c)}
    (h : TelescopeProjOK E₁ η ηU s c hi ls v perm srcFields idx) :
    TelescopeProjOK E₂ (r.apply η) (r.apply ηU) s c hi ls v perm (srcFields.mapHead r) idx :=
  ⟨genericProjOK_mapHead hE h.1, fun f hfi hft hm =>
    let ⟨vf, hgp⟩ := h.2 f hfi hft (srcFieldMentioned_mapHead.mp hm)
    ⟨vf, genericProjOK_mapHead hE hgp⟩⟩

end ProjMapHead

section HeadSpecMapHead

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ℓ : Nat} {ι : IndSig}

theorem headSpec_term_mapHead (r : HeadRen ζ₁ ζ₂) (H₁ : HeadSpec ζ₁ ℓ) (H₂ : HeadSpec ζ₂ ℓ)
    (ha : H₁.arity = H₂.arity)
    (ht : H₁.tele.mapHead r = H₂.tele.castEnd ha.symm)
    (hb : H₁.body.mapHead r = cast (by rw [ha]) H₂.body) :
    H₁.term.mapHead r = H₂.term := by
  cases H₁ with | mk a₁ t₁ b₁ r₁ =>
  cases H₂ with | mk a₂ t₂ b₂ r₂ =>
  dsimp only at ha ht hb
  subst ha
  simp only [HeadSpec.term, ctx_lam_mapHead, ht, hb, Tele.castEnd, cast_eq]

private theorem allIhType_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) {n : Nat}
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (t : ι.SortIdx) (c : Fin (ι.allNctors t)) (f : Fin (ι.allCtorNIhs t c)) :
    (allIhType E₁ η ls ps ms t c f).mapHead r =
      allIhType E₂ (r.apply η) ls (fun p => (ps p).mapHead r) (fun t' => (ms t').mapHead r) t c f := by
  cases t with
  | inl s => simp [allIhType, hE.get_block η, inductiveMapHead]
  | inr a => simp [allIhType, hE.get_block η, inductiveMapHead, auxSortMapHead]

private theorem publicCaseTele_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) {n : Nat}
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicCaseTele E₁ η ls ps ms d t c).mapHead r =
      publicCaseTele E₂ (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t' => (ms t').mapHead r) (indBlockDecorMapHead r d) t c := by
  have hihOrd : publicIhOrder (indBlockDecorMapHead (E₂ := E₂) r d) t c = publicIhOrder d t c := rfl
  have hihIdx : ∀ k, publicIhCoreIdx (indBlockDecorMapHead (E₂ := E₂) r d) t c k =
      publicIhCoreIdx d t c k := fun _ => rfl
  unfold publicCaseTele
  simp only [Ctx.mapHead_append, Ctx.mapHead_substN, Ctx.mapHead_instL, ctx_ofTypes_mapHead,
    Expr.mapHead_subst, allIhType_mapHead hE, indBlockDecorMapHead]
  congr 1
  congr 1
  funext k
  congr 1
  funext v
  split <;> rfl

private theorem publicCaseType_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) {n : Nat}
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicCaseType E₁ η ls ps ms d t c).mapHead r =
      publicCaseType E₂ (r.apply η) ls (fun p => (ps p).mapHead r)
        (fun t' => (ms t').mapHead r) (indBlockDecorMapHead r d) t c := by
  unfold publicCaseType
  rw [ctx_pi_mapHead, publicCaseTele_mapHead hE]
  congr 1
  dsimp only
  rw [Expr.mapHead, expr_apps_mapHead, Expr.mapHead_wkN, Expr.mapHead_wkN]
  congr 1
  · congr 1
    funext i
    rw [env_allTargetIndex_mapHead hE]
    congr 1; funext _; simp
  · cases t with
    | inl s =>
      simp only [Expr.mapHead]
      congr 1; funext _; simp
    | inr a =>
      dsimp only
      have haux : ∀ (I₂ : Inductive ζ₂ ι) (hI : I₂ = inductiveMapHead r (E₁.get η).block),
          Expr.mapHead r
            (let aux := (E₁.get η).block.auxSorts a
             let c' := Fin.cast aux.nctors_eq.symm c
             Expr.ctor aux.head aux.sort c'
              ((E₁.get η).block.auxLevels a ls)
              ((E₁.get η).block.auxParams η a ls fun q =>
                ((ps q).wkN (ι.allCtorArity (.inr a) c)).wkN (ι.allCtorNIhs (.inr a) c))
              (fun f =>
                let idx : Fin (ι.allCtorArity (.inr a) c) :=
                  ⟨↑(Fin.cast (aux.ctorArity_eq c).1 f), by
                    have := (Fin.cast (aux.ctorArity_eq c).1 f).isLt
                    simp [IndSig.allCtorArity, IndSig.allCtorNfields] at *; omega⟩
                Expr.var ⟨n + ↑((d.ctorPerm (.inr a) c).toLean idx), by
                  have := ((d.ctorPerm (.inr a) c).toLean idx).isLt; omega⟩)
              (fun rf =>
                let idx : Fin (ι.allCtorArity (.inr a) c) :=
                  ⟨ι.allCtorNfields (.inr a) c + ↑(Fin.cast (aux.ctorArity_eq c).2 rf), by
                    have := (Fin.cast (aux.ctorArity_eq c).2 rf).isLt
                    simp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega⟩
                Expr.var ⟨n + ↑((d.ctorPerm (.inr a) c).toLean idx), by
                  have := ((d.ctorPerm (.inr a) c).toLean idx).isLt; omega⟩)) =
          (let aux := I₂.auxSorts a
           let c' := Fin.cast aux.nctors_eq.symm c
           Expr.ctor aux.head aux.sort c'
            (I₂.auxLevels a ls)
            (I₂.auxParams (r.apply η) a ls fun q =>
              ((Expr.mapHead r (ps q)).wkN (ι.allCtorArity (.inr a) c)).wkN (ι.allCtorNIhs (.inr a) c))
            (fun f =>
              let idx : Fin (ι.allCtorArity (.inr a) c) :=
                ⟨↑(Fin.cast (aux.ctorArity_eq c).1 f), by
                  have := (Fin.cast (aux.ctorArity_eq c).1 f).isLt
                  simp [IndSig.allCtorArity, IndSig.allCtorNfields] at *; omega⟩
              Expr.var ⟨n + ↑(((indBlockDecorMapHead (E₂ := E₂) r d).ctorPerm (.inr a) c).toLean idx), by
                have := (((indBlockDecorMapHead (E₂ := E₂) r d).ctorPerm (.inr a) c).toLean idx).isLt; omega⟩)
            (fun rf =>
              let idx : Fin (ι.allCtorArity (.inr a) c) :=
                ⟨ι.allCtorNfields (.inr a) c + ↑(Fin.cast (aux.ctorArity_eq c).2 rf), by
                  have := (Fin.cast (aux.ctorArity_eq c).2 rf).isLt
                  simp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at *; omega⟩
              Expr.var ⟨n + ↑(((indBlockDecorMapHead (E₂ := E₂) r d).ctorPerm (.inr a) c).toLean idx), by
                have := (((indBlockDecorMapHead (E₂ := E₂) r d).ctorPerm (.inr a) c).toLean idx).isLt; omega⟩)) := by
        intro I₂ hI
        subst hI
        simp only [inductiveMapHead, auxSortMapHead, Expr.mapHead]
        congr 1
        · funext q
          have h1 := inductive_auxParams_mapHead (E₁.get η).block r η a ls
            (fun p => ((ps p).wkN (ι.allCtorArity (.inr a) c)).wkN (ι.allCtorNIhs (.inr a) c)) q
          simpa only [inductiveMapHead, auxSortMapHead, Expr.mapHead_wkN] using h1
      exact haux (E₂.get (r.apply η)).block (hE.get_block η)

theorem primaryMotiveBinders_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    (E₁.primaryMotiveBinders η ls l).mapHead r =
      E₂.primaryMotiveBinders (r.apply η) ls l := by
  simp only [Env.primaryMotiveBinders, ctx_ofTypes_mapHead, env_allMotiveType_mapHead hE]
  rfl

theorem auxMotiveBinders_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    (E₁.auxMotiveBinders η ls l).mapHead r =
      E₂.auxMotiveBinders (r.apply η) ls l := by
  simp only [Env.auxMotiveBinders, ctx_ofTypes_mapHead, env_allMotiveType_mapHead hE]
  rfl

theorem publicPrimaryCaseBinders_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (d : IndBlockDecor E₁ η) :
    (publicPrimaryCaseBinders E₁ η ls d).mapHead r =
      publicPrimaryCaseBinders E₂ (r.apply η) ls (indBlockDecorMapHead r d) := by
  simp only [publicPrimaryCaseBinders, ctx_ofTypes_mapHead]
  congr 1; funext i
  rw [publicCaseType_mapHead hE]
  congr 1
  funext x; cases x <;> rfl

theorem publicAuxCaseBinders_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (d : IndBlockDecor E₁ η) :
    (publicAuxCaseBinders E₁ η ls d).mapHead r =
      publicAuxCaseBinders E₂ (r.apply η) ls (indBlockDecorMapHead r d) := by
  simp only [publicAuxCaseBinders, ctx_ofTypes_mapHead]
  congr 1; funext i
  rw [publicCaseType_mapHead hE]
  congr 1
  funext x; cases x <;> rfl

theorem publicRecrTele_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (η : Head ζ₁ (.inductive ι)) (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) :
    (publicRecrTele E₁ η s ls l d).mapHead r =
      publicRecrTele E₂ (r.apply η) s ls l (indBlockDecorMapHead r d) := by
  unfold publicRecrTele
  simp only [Ctx.mapHead_snoc, Ctx.mapHead_append, Ctx.mapHead_instL,
    primaryMotiveBinders_mapHead hE, auxMotiveBinders_mapHead hE,
    publicPrimaryCaseBinders_mapHead hE, publicAuxCaseBinders_mapHead hE,
    env_allIndexTele_mapHead hE, hE.get_block η, inductiveMapHead, inductive_sortType_mapHead]
  congr 1
  congr 1; funext _; simp


end HeadSpecMapHead

end Layered.Check
