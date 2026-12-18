module

public import SessionTheory.Heads

/-!
# Slot-independent syntax along environment prefixes

Head specifications, public case and recursor telescopes, rule redexes and local telescopes
mapped along an environment prefix.
-/

@[expose] public section

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

namespace Layered.Check

theorem indHeadSpec_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    (s : Fin ι.nsorts) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    (indHeadSpec E₁ η s ls).map pre.sigs = indHeadSpec E₂ (η.map pre.sigs) s ls := by
  unfold HeadSpec.map indHeadSpec Inductive.argTele
  simp only [Ctx.map_instL, Ctx.map_append, Expr.map.ind, Expr.map.var, Expr.map.sort,
    Env.get_map pre, Entry.block_map, Inductive.map]

theorem ctorHeadSpec_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (p : Perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))
    (fields : Metalean.Ctx ζ₁ ℓ ι.nparams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))) :
    (ctorHeadSpec E₁ η s c ls p fields).map pre.sigs =
      ctorHeadSpec E₂ (η.map pre.sigs) s c ls p (fields.map pre.sigs) := by
  unfold HeadSpec.map ctorHeadSpec
  simp only [Ctx.map_append, Ctx.map_instL, Expr.map.ctor, Expr.map.ind, Expr.map.var,
    Ctor.targetIndex_map, Env.get_map pre, Entry.block_map, Inductive.map]

theorem allIhType_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    (Leap.EndStatement.allIhType E₁ η ls ps ms s c f).map pre.sigs =
      Leap.EndStatement.allIhType E₂ (η.map pre.sigs) ls
        (fun p => (ps p).map pre.sigs) (fun t => (ms t).map pre.sigs) s c f := by
  cases s with
  | inl s₀ =>
    simp only [Leap.EndStatement.allIhType, Ctor.ihType_map, Env.get_map pre, Entry.block_map,
      Inductive.map]
  | inr a =>
    simp only [Leap.EndStatement.allIhType, AuxCtor.ihType_map, Env.get_map pre, Entry.block_map,
      Inductive.map, AuxSort.map]

theorem publicIhCoreIdx_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    (d : IndBlockDecor E₁ η) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (k : Fin (ι.allCtorNIhs s c)) :
    Leap.EndStatement.publicIhCoreIdx (d.map pre) s c k =
      Leap.EndStatement.publicIhCoreIdx d s c k := rfl

theorem head_map_trans {ζ₁ ζ₂ ζ₃ : Sigs} {s : Sig}
    (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃) (η : Head ζ₁ s) :
    (η.map p₁).map p₂ = η.map (Sigs.Prefix.trans p₁ p₂) := by
  induction p₂ with
  | refl => rfl
  | step _ ih => exact congrArg Head.there ih

theorem ctx_map_substN {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ n m : Nat}
    (ps : Fin m → Expr ζ₁ ℓ n) (k : Nat) (Δ : Metalean.Ctx ζ₁ ℓ m (m + k)) :
    (Metalean.Ctx.substN ps k Δ).map pre =
      Metalean.Ctx.substN (fun p => (ps p).map pre) k (Δ.map pre) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases Δ with
    | snoc Δ' B =>
      simp only [Metalean.Ctx.substN, Metalean.Ctx.map, Tele.map]
      congr 1
      · exact ih Δ'
      · rw [Expr.map_subst]
        congr 1
        funext v
        cases v using Fin.addCases with
        | left p => simp [Subst.map, Expr.map_wkN]
        | right j => simp [Subst.map]

theorem ctx_map_ofTypes {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ n k : Nat}
    (ts : Fin k → Expr ζ₁ ℓ n) :
    (Metalean.Ctx.ofTypes ts).map pre = Metalean.Ctx.ofTypes (fun i => (ts i).map pre) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Metalean.Ctx.ofTypes, Metalean.Ctx.map, Tele.map]
    congr 1
    · exact ih (fun i => ts i.castSucc)
    · exact Expr.map_wkN pre _ _

theorem publicCaseTele_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicCaseTele E₁ η ls ps ms d t c).map pre.sigs =
      Leap.EndStatement.publicCaseTele E₂ (η.map pre.sigs) ls
        (fun p => (ps p).map pre.sigs) (fun s => (ms s).map pre.sigs) (d.map pre) t c := by
  unfold Leap.EndStatement.publicCaseTele
  rw [Ctx.map_append, ctx_map_substN, Ctx.map_instL, ctx_map_ofTypes]
  congr 1
  congr 1
  funext k
  rw [Expr.map_subst, allIhType_map pre, publicIhCoreIdx_map]
  congr 1
  funext v
  simp only [Subst.map]
  split <;> rfl

theorem auxCtorExpr_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ n : Nat} (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (fds : Fin (ι.allCtorNfields (.inr a) c) → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.allCtorNrecFields (.inr a) c) → Expr ζ₁ ℓ n) :
    let I₁ := (E₁.get η).block; let aux₁ := I₁.auxSorts a; let h₁ := aux₁.ctorArity_eq c
    let I₂ := (E₂.get (η.map pre.sigs)).block; let aux₂ := I₂.auxSorts a; let h₂ := aux₂.ctorArity_eq c
    (Expr.ctor aux₁.head aux₁.sort (c.cast aux₁.nctors_eq.symm)
      (I₁.auxLevels a ls) (I₁.auxParams η a ls ps)
      (fun f => fds (f.cast h₁.1)) (fun r => recFds (r.cast h₁.2))).map pre.sigs =
    Expr.ctor aux₂.head aux₂.sort (c.cast aux₂.nctors_eq.symm)
      (I₂.auxLevels a ls) (I₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
      (fun f => (fds (f.cast h₂.1)).map pre.sigs) (fun r => (recFds (r.cast h₂.2)).map pre.sigs) := by
  have hblk : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
    rw [Env.get_map pre]; cases E₁.get η; rfl
  have hAux : ∀ (B₂ : Inductive ζ₂ ι), B₂ = (E₁.get η).block.map pre.sigs →
      let I₁ := (E₁.get η).block; let aux₁ := I₁.auxSorts a; let h₁ := aux₁.ctorArity_eq c
      let aux₂ := B₂.auxSorts a; let h₂ := aux₂.ctorArity_eq c
      (Expr.ctor aux₁.head aux₁.sort (c.cast aux₁.nctors_eq.symm)
        (I₁.auxLevels a ls) (I₁.auxParams η a ls ps)
        (fun f => fds (f.cast h₁.1)) (fun r => recFds (r.cast h₁.2))).map pre.sigs =
      Expr.ctor aux₂.head aux₂.sort (c.cast aux₂.nctors_eq.symm)
        (B₂.auxLevels a ls) (B₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
        (fun f => (fds (f.cast h₂.1)).map pre.sigs) (fun r => (recFds (r.cast h₂.2)).map pre.sigs) := by
    intro B₂ hB₂; subst hB₂
    dsimp only
    rw [Expr.map.ctor]
    simp only [Inductive.auxParams_map]; rfl
  exact hAux (E₂.get (η.map pre.sigs)).block hblk

theorem publicCaseType_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicCaseType E₁ η ls ps ms d t c).map pre.sigs =
      Leap.EndStatement.publicCaseType E₂ (η.map pre.sigs) ls
        (fun p => (ps p).map pre.sigs) (fun s => (ms s).map pre.sigs) (d.map pre) t c := by
  unfold Leap.EndStatement.publicCaseType
  rw [Ctx.map_pi, publicCaseTele_map pre]
  congr 1
  simp only [Expr.map.app, Expr.map_apps, Expr.map_wkN, Env.allTargetIndex_map pre, Expr.map.var]
  congr 1
  cases t with
  | inl s₀ =>
    rw [Expr.map.ctor]
    simp only [Expr.map_wkN, Expr.map.var]
    rfl
  | inr a =>
    have h := auxCtorExpr_map pre η a c ls
      (fun q => ((ps q).wkN (ι.allCtorArity (.inr a) c)).wkN (ι.allCtorNIhs (.inr a) c))
      (fun f => .var ⟨n + ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩).val,
        by have := ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩).isLt; omega⟩)
      (fun r => .var ⟨n + ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp [IndSig.allCtorArity]; omega⟩).val,
        by have := ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp [IndSig.allCtorArity]; omega⟩).isLt; omega⟩)
    simpa only [Expr.map_wkN, Expr.map.var, IndBlockDecor.map] using h

theorem publicPrimaryCaseBinders_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (d : IndBlockDecor E₁ η) :
    (Leap.EndStatement.publicPrimaryCaseBinders E₁ η ls d).map pre.sigs =
      Leap.EndStatement.publicPrimaryCaseBinders E₂ (η.map pre.sigs) ls (d.map pre) := by
  unfold Leap.EndStatement.publicPrimaryCaseBinders
  rw [ctx_map_ofTypes]
  congr 1
  funext tag
  rw [publicCaseType_map pre]
  congr 1
  funext t
  cases t <;> rfl

theorem publicAuxCaseBinders_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (d : IndBlockDecor E₁ η) :
    (Leap.EndStatement.publicAuxCaseBinders E₁ η ls d).map pre.sigs =
      Leap.EndStatement.publicAuxCaseBinders E₂ (η.map pre.sigs) ls (d.map pre) := by
  unfold Leap.EndStatement.publicAuxCaseBinders
  rw [ctx_map_ofTypes]
  congr 1
  funext tag
  rw [publicCaseType_map pre]
  congr 1
  funext t
  cases t <;> rfl

theorem primaryMotiveBinders_map' {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    (E₁.primaryMotiveBinders η ls l).map pre.sigs =
      E₂.primaryMotiveBinders (η.map pre.sigs) ls l := by
  unfold Env.primaryMotiveBinders
  rw [ctx_map_ofTypes]
  congr 1
  funext s₀
  exact E₁.allMotiveType_map pre η ls Expr.var l (.inl s₀)

theorem auxMotiveBinders_map' {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    (E₁.auxMotiveBinders η ls l).map pre.sigs =
      E₂.auxMotiveBinders (η.map pre.sigs) ls l := by
  unfold Env.auxMotiveBinders
  rw [ctx_map_ofTypes]
  congr 1
  funext a
  exact E₁.allMotiveType_map pre η ls _ l (.inr a)

theorem publicRecrTele_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) :
    (Leap.EndStatement.publicRecrTele E₁ η s ls l d).map pre.sigs =
      Leap.EndStatement.publicRecrTele E₂ (η.map pre.sigs) s ls l (d.map pre) := by
  unfold Leap.EndStatement.publicRecrTele
  have hblk : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
    rw [Env.get_map pre]; cases E₁.get η; rfl
  simp only [Metalean.Ctx.map, Tele.map, Ctx.map_append, Ctx.map_instL,
    primaryMotiveBinders_map' pre, auxMotiveBinders_map' pre,
    publicPrimaryCaseBinders_map pre, publicAuxCaseBinders_map pre,
    Env.allIndexTele_map pre, hblk, Inductive.map, Inductive.sortType_map, Expr.map_wkN]
  rfl

theorem recrHeadSpecWithPerm_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) :
    (Leap.EndStatement.recrHeadSpecWithPerm E₁ η s ls l d).map pre.sigs =
      Leap.EndStatement.recrHeadSpecWithPerm E₂ (η.map pre.sigs) s ls l (d.map pre) := by
  unfold HeadSpec.map Leap.EndStatement.recrHeadSpecWithPerm
  dsimp only
  rw [publicRecrTele_map pre]
  congr 1
  · rw [Expr.map.recr]
    congr 1
    · funext t c
      rw [Ctx.map_lam, Env.allCaseTele_map pre, Expr.map_apps, Expr.map_apps]
      rfl
  · dsimp only [IndSig.recrBody]
    rw [Inductive.motiveResult_map]
    rfl

theorem quotHeadSpec_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ .quot) (kind : KQuotKind) {ℓ : Nat}
    (ls : List (Level ℓ)) {H : HeadSpec ζ₁ ℓ}
    (hH : quotHeadSpec E₁ η kind ls = some H) :
    quotHeadSpec E₂ (η.map pre.sigs) kind ls = some (H.map pre.sigs) := by
  cases kind with
  | type =>
    cases ls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
        subst hH
        rfl
  | mk =>
    cases ls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
        subst hH
        rfl
  | lift =>
    cases ls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | nil => cases hH
      | cons v rest2 =>
        cases rest2 with
        | cons _ _ => cases hH
        | nil =>
          simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
          subst hH
          have heqHead : (E₂.get (η.map pre.sigs)).eqHead = (E₁.get η).eqHead.map pre.sigs := by
            rw [Env.get_map pre]; cases E₁.get η; rfl
          have hempty : (fun i : Fin 0 => Expr.map pre.sigs (![] i : Expr ζ₁ ℓ (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1))) =
              (![] : Fin 0 → Expr ζ₂ ℓ (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) :=
            funext fun i => i.elim0
          simp only [HeadSpec.map, Ctx.map, Tele.map, Quot.relType, Quot.compatType,
            Quot.eqApp, Expr.appList, List.foldl, Expr.map.forallE, Expr.map.app, Expr.map.ind,
            Expr.map.var, Expr.map.sort, Expr.map_wk, Expr.prop, heqHead, Fin.fun_vecCons, hempty]
          rfl
  | ind =>
    cases ls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
        subst hH
        rfl

theorem publicRuleRedexCtx_map_env {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicRuleRedexCtx E₁ η ls l d t c).map pre.sigs =
      Leap.EndStatement.publicRuleRedexCtx E₂ (η.map pre.sigs) ls l (d.map pre) t c := by
  unfold Leap.EndStatement.publicRuleRedexCtx
  have hblk : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
    rw [Env.get_map pre]; cases E₁.get η; rfl
  simp only [Ctx.map_append, Ctx.map_instL, primaryMotiveBinders_map' pre,
    auxMotiveBinders_map' pre, publicPrimaryCaseBinders_map pre, publicAuxCaseBinders_map pre,
    ctx_map_substN, hblk, Inductive.map]
  rfl

theorem publicRuleRedexRet_map_env {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicRuleRedexRet E₁ η ls d t c).map pre.sigs =
      Leap.EndStatement.publicRuleRedexRet E₂ (η.map pre.sigs) ls (d.map pre) t c := by
  unfold Leap.EndStatement.publicRuleRedexRet
  simp only [Expr.map.app, Expr.map_apps, Env.allTargetIndex_map pre, Expr.map.var]
  congr 1
  · cases t <;> rfl
  · cases t with
    | inl s₀ => rfl
    | inr a =>
      have h := auxCtorExpr_map (n := ι.casesEnd + ι.allCtorArity (.inr a) c) pre η a c ls
        (fun q => .var ⟨q.val, by dsimp only [IndSig.casesEnd, IndSig.motivesEnd]; have := q.isLt; omega⟩)
        (fun f => .var ⟨ι.casesEnd + ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp only [IndSig.allCtorArity]; omega⟩).val,
          by have := ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp only [IndSig.allCtorArity]; omega⟩).isLt; omega⟩)
        (fun r => .var ⟨ι.casesEnd + ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp only [IndSig.allCtorArity]; omega⟩).val,
          by have := ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp only [IndSig.allCtorArity]; omega⟩).isLt; omega⟩)
      simpa only [Expr.map.var, IndBlockDecor.map] using h

theorem publicRuleRedexPiType_map_env {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicRuleRedexPiType E₁ η ls l d t c).map pre.sigs =
      Leap.EndStatement.publicRuleRedexPiType E₂ (η.map pre.sigs) ls l (d.map pre) t c := by
  unfold Leap.EndStatement.publicRuleRedexPiType
  rw [Ctx.map_pi, publicRuleRedexCtx_map_env pre, publicRuleRedexRet_map_env pre]

theorem publicRuleSaturatedRedex_map_env {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicRuleSaturatedRedex E₁ η ls l d t c).map pre.sigs =
      Leap.EndStatement.publicRuleSaturatedRedex E₂ (η.map pre.sigs) ls l (d.map pre) t c := by
  unfold Leap.EndStatement.publicRuleSaturatedRedex
  simp only [Expr.map.app, Expr.map_apps, Expr.map_wkClosed, ← HeadSpec.term_map,
    recrHeadSpecWithPerm_map pre, Env.allTargetIndex_map pre, Expr.map.var]
  congr 1
  cases t with
  | inl s₀ => rfl
  | inr a =>
    have h := auxCtorExpr_map (n := ι.casesEnd + ι.allCtorArity (.inr a) c) pre η a c ls
      (fun q => .var ⟨q.val, by dsimp only [IndSig.casesEnd, IndSig.motivesEnd]; have := q.isLt; omega⟩)
      (fun f => .var ⟨ι.casesEnd + ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp only [IndSig.allCtorArity]; omega⟩).val,
        by have := ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp only [IndSig.allCtorArity]; omega⟩).isLt; omega⟩)
      (fun r => .var ⟨ι.casesEnd + ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp only [IndSig.allCtorArity]; omega⟩).val,
        by have := ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp only [IndSig.allCtorArity]; omega⟩).isLt; omega⟩)
    simpa only [Expr.map.var, IndBlockDecor.map] using h

/-- Map a `LocalTele` along a signature prefix `pre : ζ₀ ⟶ ζ₁`. -/
def localTeleMap {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ : Nat} :
    {n m : Nat} → LocalContext ζ₀ ℓ n m → LocalContext ζ₁ ℓ n m
  | _, _, .nil => .nil
  | _, _, .snocVar Ξ A => (localTeleMap pre Ξ).snocVar (A.map pre)
  | _, _, .snocLet Ξ A v => (localTeleMap pre Ξ).snocLet (A.map pre) (v.map pre)

theorem localTeleMap_letSubst {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalContext ζ₀ ℓ n m) :
    (localTeleMap pre Ξ).letSubst = fun v => (Ξ.letSubst v).map pre := by
  induction Ξ with
  | nil => funext v; exact v.elim0
  | snocVar Ξ' _ ih =>
    funext v; cases v using Fin.lastCases with
    | last => simp [localTeleMap, LocalContext.letSubst, Subst.lift]
    | cast j =>
      simp only [localTeleMap, LocalContext.letSubst, Subst.lift, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
      rw [congrFun ih j, ← Expr.map_wk]
  | snocLet Ξ' _ v' ih =>
    funext v; cases v using Fin.lastCases with
    | last =>
      simp only [localTeleMap, LocalContext.letSubst, Subst.extend, Fin.snoc, Fin.val_last, Nat.lt_irrefl,
        ↓reduceDIte, cast_eq]
      rw [ih]
      exact (Expr.map_subst pre Ξ'.letSubst v').symm
    | cast j =>
      simp only [localTeleMap, LocalContext.letSubst, Subst.extend, Fin.snoc, Fin.val_castSucc, Fin.is_lt,
        ↓reduceDIte, cast_eq]
      exact congrFun ih j

theorem localTeleMap_toCtx {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalContext ζ₀ ℓ n m) :
    (localTeleMap pre Ξ).toCtx = Ξ.toCtx.map pre := by
  induction Ξ with
  | nil => rfl
  | snocVar Ξ A ih =>
    simp only [localTeleMap, LocalContext.toCtx, Metalean.Ctx.map, Tele.map]
    congr 1
    rw [Expr.map_subst, localTeleMap_letSubst]; rfl
  | snocLet _ _ _ ih => exact ih

theorem tele_entry_map {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ a b p : Nat}
    (Δ : Metalean.Ctx ζ₀ ℓ a b) (hap : a ≤ p) (hpb : p < b) :
    Metalean.Ctx.entry (Δ.map pre) hap hpb = (Metalean.Ctx.entry Δ hap hpb).map pre := by
  induction Δ with
  | nil => omega
  | snoc Δ' B ih =>
    unfold Metalean.Ctx.entry
    simp only [Metalean.Ctx.map, Tele.map]
    split
    · rename_i heq; subst heq; rfl
    · exact ih (by omega)

theorem head_position_lt {ζ : Sigs} {sig : Sig} (η : Head ζ sig) : η.position < ζ.length := by
  induction η with
  | here => simp [Head.position, Sigs.length]
  | there η ih => exact Nat.lt_trans ih (by simp [Sigs.length])

theorem roleCoord_entryIndex_lt {ζ : Sigs} (rc : RoleCoord (ζ := ζ)) :
    rc.entryIndex < ζ.length := by
  cases rc <;> exact head_position_lt _

@[simp] theorem roleCoord_entryIndex_map {ζ₀ ζ₁ : Sigs} (p : ζ₀ ⟶ ζ₁) (rc : RoleCoord (ζ := ζ₀)) :
    (rc.map p).entryIndex = rc.entryIndex := by
  have hpos : ∀ {sig : Sig} (η : Head ζ₀ sig), (η.map p).position = η.position := by
    intro sig η
    induction p with
    | refl => rfl
    | step p ih => exact ih
  cases rc <;> exact hpos _

@[simp] theorem roleCoord_map_refl {ζ : Sigs} (rc : RoleCoord (ζ := ζ)) :
    rc.map .refl = rc := by
  cases rc <;> rfl

theorem roleCoord_map_step_inj {ζ : Sigs} {sig : Sig} {rc₁ rc₂ : RoleCoord (ζ := ζ)}
    (h : rc₁.map (Sigs.Prefix.step (sig := sig) .refl) =
      rc₂.map (Sigs.Prefix.step (sig := sig) .refl)) : rc₁ = rc₂ := by
  cases rc₁ <;> cases rc₂ <;> simp [RoleCoord.map, Head.map] at h
  · obtain ⟨rfl, rfl, h1⟩ := h; cases h1; rfl
  · obtain ⟨rfl, h1, h2⟩ := h; cases h1; cases h2; rfl
  · obtain ⟨rfl, h1, h2, h3⟩ := h; cases h1; cases h2; cases h3; rfl
  · obtain ⟨rfl, h1, h2⟩ := h; cases h1; cases h2; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl

end Layered.Check
