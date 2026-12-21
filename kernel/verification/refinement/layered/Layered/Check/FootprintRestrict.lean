import Layered.Check.RowClausesMapHead
import SessionTheory.HeadsMap
import Layered.Check.SigsEmbSyntax
import Layered.Check.FootprintClosure
import Layered.Check.DeclStreamSoundness
import Layered.Check.InductiveSoundness
import Layered.Check.CheckSoundness

/-!
# M4 Part II: Abstract-World Bridges & Structural Footprint Restriction (Theorem II.A)

Proves structural footprint restriction and abstract-world transport:

1. **`ExprProjTeleOK` / `RowReadsAsC` forward transport along `EnvMap` (`exprProjTeleOK_mapHead`,
   `rowReadsAsC_mapHead`):** pushes restricted-world readings, projection telescopes, and
   `RowReadsAsC` proofs (including mutual and nested inductive blocks) syntactically forward along
   any `EnvMap` + `BindingTableMap`.
2. **Map-stable `Prop`-projection motive obligation (`PropProjMotiveOKStable`):** holds vacuously
   on `punitEnv`, lifts in 3 lines across `.axiom`/`.def`/`.opaque`/`.quot` steps without old-head
   `GenericProjOK` reflection, and pushes forward along `EnvSub.keep` for inductive blocks.
3. **Constructive `BindingTable` extensions & conditional open-frame strengthening:**
   `extendBindingSnocSingle`, `extendBindingRoleOnly`, `extendBindingSnocInd`, plus
   usage-conditional open-frame inductive-block strengthening (`stage1_strengthen_infer_full_cond`,
   `stage1_strengthen_infer_term_cond`) directly on `maskEnv`/`maskVal`/`maskCtx`.
4. **Unfiltered `RawOpTrace`, occurrence-indexed `Keep`, `PreErasureClosed`, and
   `footprint_structural_restriction` (Theorem II.A):**
   jointly constructs the full world `(E, pre, B)` and restricted world `(E', pre', ι, B')` from
   a raw unfiltered operational trace (which may contain `sorryAx`, unmodeled axioms,
   unsafe/partial rows, `Quot` `.quot ηEq` + role-only steps, and ordinary/nested inductive
   blocks) by reading kept steps in `E'` first and pushing forward via `mapHead` to form `E`
   (establishing `EnvSub.keep` literally while comparing alternative full-world readings by
   `Defeq`), returning exact forward & reverse coverage of `Keep` and pre-erasure body transport.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std CategoryTheory Kernel Metalean Metalean.Checker.Value
open Layered.Nbe Layered.Nbe.Sound
open Leap.EndStatement hiding World
open Leap.SessionTheory (CtxEquiv SubstEquiv)

namespace Layered.Check

/-! ### 1. `PropProjTelescopeOK`, `ExprProjTeleOK`, and `RowReadsAsC` Forward Transport -/

section MapHeadWorld

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {pre₁ : punitEnv.as ⟶ E₁.as} {pre₂ : punitEnv.as ⟶ E₂.as}

theorem srcFieldUsed_mapHead_iff (r : HeadRen ζ₁ ζ₂) {ι : IndSig}
    {η : Head ζ₁ (.inductive ι)} (dec : IndBlockDecor E₁ η)
    (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (j : Nat) :
    SrcFieldUsed (indBlockDecorMapHead (E₂ := E₂) r dec) sSort c j ↔
      SrcFieldUsed dec sSort c j := by
  constructor <;> rintro ⟨k, hk, hjk, hm⟩
  · refine ⟨k, hk, hjk, ?_⟩
    simp only [indBlockDecorMapHead] at hm
    rwa [ctx_entry_mapHead, expr_mentions_mapHead] at hm
  · refine ⟨k, hk, hjk, ?_⟩
    simp only [indBlockDecorMapHead]
    rwa [ctx_entry_mapHead, expr_mentions_mapHead]

theorem propProjTelescopeOK_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    (hpunit : r.apply (Head.here.map pre₁.sigs) = Head.here.map pre₂.sigs)
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} {sSort : Fin ι.nsorts}
    {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
    {ℓ : Nat} {ls : Fin ι.nlevels → Level ℓ} {dec : IndBlockDecor E₁ η} {field : Nat}
    (hok : PropProjTelescopeOK E₁ (pre := pre₁) η sSort c hi ls dec field) :
    PropProjTelescopeOK E₂ (pre := pre₂) (r.apply η) sSort c hi ls
      (indBlockDecorMapHead (E₂ := E₂) r dec) field := by
  intro j hjf hjt hused
  have hused₁ := (srcFieldUsed_mapHead_iff (E₂ := E₂) r dec sSort c j).mp hused
  obtain ⟨v_j, hgp⟩ := hok j hjf hjt hused₁
  refine ⟨v_j, ?_⟩
  rw [← hpunit]
  exact genericProjOK_mapHead hE hgp

theorem exprProjTeleOK_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {B₁ : BindingTable E₁ pre₁} {B₂ : BindingTable E₂ pre₂} (hB : BindingTableMap B₁ B₂ r)
    {nodes : Nat → Option expr_ast.Node}
    {ℓ n : Nat} {e : U32} {t : Expr ζ₁ ℓ n}
    (h : ExprProjTeleOK E₁ B₁ nodes e t) :
    ExprProjTeleOK E₂ B₂ nodes e (t.mapHead r) := by
  induction h with
  | bound hn => exact .bound hn
  | free hn => exact .free hn
  | sort hn => exact .sort hn
  | const hn => exact .const hn
  | natLit hn => exact .natLit hn
  | strLit hn => exact .strLit hn
  | app hn _ _ ihf iha => exact .app hn ihf iha
  | lam hn _ _ iht ihb => exact .lam hn iht ihb
  | pi hn _ _ iht ihb => exact .pi hn iht ihb
  | letE hn _ _ _ iht ihv ihb => exact .letE hn iht ihv ihb
  | @proj ι η ℓ n e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hn hres hco hdec hcun hlt hfi _ hpt ihs =>
    obtain ⟨occ₂, hres₂, hco₂⟩ := hB.2.1 owner occ (.ind η sSort) hres hco
    have hdec₂ := hB.2.2.1 η dec hdec
    have hpt₂ := propProjTelescopeOK_mapHead hE hB.1 hpt
    have hcan := canonicalProjTerm_mapHead hE η (Head.here.map pre₁.sigs) hi ls v ps_raw fieldIdx s'
    rw [hB.1] at hcan
    rw [hcan]
    exact .proj hn hres₂ hco₂ hdec₂ hcun hlt hfi ihs hpt₂


theorem publicRuleRedexCtx_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicRuleRedexCtx E₁ η ls l d t c).mapHead r =
      publicRuleRedexCtx E₂ (r.apply η) ls l (indBlockDecorMapHead r d) t c := by
  unfold publicRuleRedexCtx
  simp only [Ctx.mapHead_append, Ctx.mapHead_instL, hE.get_block η, inductiveMapHead,
    primaryMotiveBinders_mapHead hE, auxMotiveBinders_mapHead hE,
    publicPrimaryCaseBinders_mapHead hE, publicAuxCaseBinders_mapHead hE,
    Ctx.mapHead_substN, indBlockDecorMapHead]
  rfl

theorem recrHeadSpecWithPerm_term_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} (η : Head ζ₁ (.inductive ι)) (s : ι.SortIdx)
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) :
    (recrHeadSpecWithPerm E₁ η s ls l d).term.mapHead r =
      (recrHeadSpecWithPerm E₂ (r.apply η) s ls l (indBlockDecorMapHead r d)).term := by
  apply headSpec_term_mapHead r _ _ rfl
  · simpa [recrHeadSpecWithPerm, Tele.castEnd] using publicRecrTele_mapHead hE η s ls l d
  · simp only [recrHeadSpecWithPerm, Expr.mapHead]
    congr 1
    funext t c
    simp only [ctx_lam_mapHead, env_allCaseTele_mapHead hE, expr_apps_mapHead, Expr.mapHead]
    rfl

private theorem auxCtorApp_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (d : IndBlockDecor E₁ η) (a : Fin ι.nnested) (c : Fin (ι.allNctors (.inr a))) :
    let arity := ι.allCtorArity (.inr a) c
    let p := d.ctorPerm (.inr a) c
    let ps' : Fin ι.nparams → Expr ζ₁ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.allCtorNfields (.inr a) c) → Expr ζ₁ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.allCtorNrecFields (.inr a) c) → Expr ζ₁ ℓ (ι.casesEnd + arity) := fun rf =>
      .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields (.inr a) c + rf.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields (.inr a) c + rf.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let ps₂' : Fin ι.nparams → Expr ζ₂ ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds₂ : Fin (ι.allCtorNfields (.inr a) c) → Expr ζ₂ ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds₂ : Fin (ι.allCtorNrecFields (.inr a) c) → Expr ζ₂ ℓ (ι.casesEnd + arity) := fun rf =>
      .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields (.inr a) c + rf.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields (.inr a) c + rf.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let I₁ := (E₁.get η).block
    let aux₁ := I₁.auxSorts a
    let h₁ := aux₁.ctorArity_eq c
    let I₂ := (E₂.get (r.apply η)).block
    let aux₂ := I₂.auxSorts a
    let h₂ := aux₂.ctorArity_eq c
    (Expr.ctor aux₁.head aux₁.sort (c.cast aux₁.nctors_eq.symm)
      (I₁.auxLevels a ls) (I₁.auxParams η a ls ps')
      (fun f => fds (f.cast h₁.1)) (fun rf => recFds (rf.cast h₁.2))).mapHead r =
    Expr.ctor aux₂.head aux₂.sort (c.cast aux₂.nctors_eq.symm)
      (I₂.auxLevels a ls) (I₂.auxParams (r.apply η) a ls ps₂')
      (fun f => fds₂ (f.cast h₂.1)) (fun rf => recFds₂ (rf.cast h₂.2)) := by
  intro arity p ps' fds recFds ps₂' fds₂ recFds₂ I₁ aux₁ h₁ I₂ aux₂ h₂
  have hAux : ∀ (B₂ : Inductive ζ₂ ι), B₂ = inductiveMapHead r I₁ →
      (Expr.ctor aux₁.head aux₁.sort (c.cast aux₁.nctors_eq.symm)
        (I₁.auxLevels a ls) (I₁.auxParams η a ls ps')
        (fun f => fds (f.cast h₁.1)) (fun rf => recFds (rf.cast h₁.2))).mapHead r =
      Expr.ctor (B₂.auxSorts a).head (B₂.auxSorts a).sort (c.cast (B₂.auxSorts a).nctors_eq.symm)
        (B₂.auxLevels a ls) (B₂.auxParams (r.apply η) a ls ps₂')
        (fun f => fds₂ (f.cast ((B₂.auxSorts a).ctorArity_eq c).1))
        (fun rf => recFds₂ (rf.cast ((B₂.auxSorts a).ctorArity_eq c).2)) := by
    intro B₂ hB₂; subst hB₂
    simp only [Expr.mapHead, inductiveMapHead, auxSortMapHead]
    congr 1
    funext q
    exact inductive_auxParams_mapHead I₁ r η a ls ps' q
  exact hAux I₂ (hE.get_block η)

theorem publicRuleRedexRet_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicRuleRedexRet E₁ η ls d t c).mapHead r =
      publicRuleRedexRet E₂ (r.apply η) ls (indBlockDecorMapHead r d) t c := by
  unfold publicRuleRedexRet
  cases t with
  | inl s₀ =>
    simp only [Expr.mapHead, expr_apps_mapHead, env_allTargetIndex_mapHead hE]; rfl
  | inr a =>
    simp only [Expr.mapHead, expr_apps_mapHead, env_allTargetIndex_mapHead hE]
    congr 1
    exact auxCtorApp_mapHead hE η ls d a c

theorem publicRuleRedexPiType_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicRuleRedexPiType E₁ η ls l d t c).mapHead r =
      publicRuleRedexPiType E₂ (r.apply η) ls l (indBlockDecorMapHead r d) t c := by
  unfold publicRuleRedexPiType
  rw [ctx_pi_mapHead, publicRuleRedexCtx_mapHead hE, publicRuleRedexRet_mapHead hE]

theorem publicRuleSaturatedRedex_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (publicRuleSaturatedRedex E₁ η ls l d t c).mapHead r =
      publicRuleSaturatedRedex E₂ (r.apply η) ls l (indBlockDecorMapHead r d) t c := by
  unfold publicRuleSaturatedRedex
  cases t with
  | inl s₀ =>
    simp only [Expr.mapHead, expr_apps_mapHead, expr_wkClosed_mapHead,
      env_allTargetIndex_mapHead hE, recrHeadSpecWithPerm_term_mapHead hE]
    rfl
  | inr a =>
    simp only [Expr.mapHead, expr_apps_mapHead, expr_wkClosed_mapHead,
      env_allTargetIndex_mapHead hE, recrHeadSpecWithPerm_term_mapHead hE]
    congr 1
    exact auxCtorApp_mapHead hE η ls d a c

/-- **Forward transport of `RowReadsAsC` along an arbitrary `EnvMap` + `BindingTableMap`**
(preserving exact occurrences, nodes, source levels, and `indDecor` injectivity on the image). -/
theorem rowReadsAsC_mapHead {L₁ L₂ : LogicalWorld} {r : HeadRen L₁.ζ L₂.ζ}
    (hE : EnvMap L₁.E L₂.E r)
    (hB : BindingTableMap L₁.B L₂.B r)
    (hresSame : ∀ n occ, L₁.B.resolve n = some occ → L₂.B.resolve n = some occ)
    (hcoSame : ∀ occ rc₁, L₁.B.coord occ = some rc₁ → L₂.B.coord occ = some (roleCoordMapHead r rc₁))
    (hnd : L₁.nodes = L₂.nodes)
    (hlev : L₁.srcLevels = L₂.srcLevels)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₁.ζ (.inductive ι))
      (dec₂ : IndBlockDecor L₂.E (r.apply η)),
      L₂.B.indDecor (r.apply η) = some dec₂ →
      ∃ dec₁ : IndBlockDecor L₁.E η, L₁.B.indDecor η = some dec₁ ∧
        dec₂ = indBlockDecorMapHead r dec₁)
    {d : DeclInfo} {occ : Occurrence}
    (hRow : RowReadsAsC L₁ d occ) :
    RowReadsAsC L₂ d occ := by
  obtain ⟨rc, hndP, ty₀, u, hco, htyD, htyP, htyTy, hden, hdef, hind, hctor, hrec, hquot⟩ := hRow
  refine ⟨roleCoordMapHead r rc, hndP, ty₀.mapHead r, u, hcoSame occ rc hco, ?_, ?_,
    by simpa [Expr.mapHead] using defeq_mapHead hE htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hnd, ← hlev]
    exact exprDenotes_mapHead hE (MapsToHeadRen.all_right .all r) hB htyD
  · rw [← hnd]
    exact exprProjTeleOK_mapHead hE hB htyP
  · intro ℓ ls hlen
    obtain ⟨t, hdt, htty⟩ := hden ls hlen
    refine ⟨t.mapHead r, denoteCoord_mapHead hE hB hdt, ?_⟩
    have htty' := defeq_mapHead hE htty
    simpa [Expr.mapHead_instL] using htty'
  · intro val hints hk hsafe
    obtain ⟨v₀, hvD, hvP, hvTy, hunf⟩ := hdef val hints hk hsafe
    refine ⟨v₀.mapHead r, ?_, ?_, defeq_mapHead hE hvTy, ?_⟩
    · rw [← hnd, ← hlev]; exact exprDenotes_mapHead hE (MapsToHeadRen.all_right .all r) hB hvD
    · rw [← hnd]; exact exprProjTeleOK_mapHead hE hB hvP
    · intro ℓ ls hlen t lsFun hdt₂
      obtain ⟨t₀, hdt₀, _⟩ := hden ls hlen
      have hdt' := denoteCoord_mapHead hE hB hdt₀
      rw [hdt'] at hdt₂; cases hdt₂
      have hEq := defeq_mapHead hE (hunf ls hlen t₀ hdt₀)
      simpa [Expr.mapHead_instL] using hEq
  · intro np ni ctors rec refl nst all res idx hk
    obtain ⟨ι, η, sSort, dec, rfl, hdec, hnp, hni, hall, ⟨hct, hctors⟩, hnorec, htm, hnonprop,
      ⟨u_res, hEq, hraw, hlvD⟩⟩ := hind np ni ctors rec refl nst all res idx hk
    have hblk := hE.get_block η
    refine ⟨ι, r.apply η, sSort, indBlockDecorMapHead r dec, rfl, hB.2.2.1 η dec hdec,
      hnp, hni, hall, ⟨hct, ?_⟩, hnorec, ?_, ?_,
      ⟨u_res, hEq, by rwa [← hlev], by simpa [hblk, inductiveMapHead] using hlvD⟩⟩
    · intro j hj
      obtain ⟨occC, hresC, hcoC⟩ := hctors j hj
      exact ⟨occC, hresSame _ _ hresC, hcoSame _ _ hcoC⟩
    · intro c
      exact rowFieldExchange_mapHead hE (htm c)
    · intro hne0
      have hne0' : (L₁.E.get η).block.level ≠ .zero := by
        simpa [hblk, inductiveMapHead] using hne0
      obtain ⟨hord, hrecf⟩ := hnonprop hne0'
      refine ⟨fun s' c f => by simpa [hblk, inductiveMapHead, ctorMapHead, fieldMapHead] using hord s' c f,
        fun s' c rf => ?_⟩
      obtain ⟨u_r, hty_r, hle_r⟩ := hrecf s' c rf
      have hty_r' := defeq_mapHead hE hty_r
      refine ⟨u_r, ?_, by simpa [hblk, inductiveMapHead] using hle_r⟩
      rw [recFieldBaseType_mapHead (hE := hE)] at hty_r'
      simpa [hblk, inductiveMapHead, ctorMapHead, ctor_ordinaryTele_mapHead, Ctx.mapHead_append] using hty_r'
  · intro ind np nf hk
    obtain ⟨ι, η, sSort, c, occInd, rfl, hresInd, hcoInd, hnp, hnf, hprop⟩ := hctor ind np nf hk
    have hblk := hE.get_block η
    refine ⟨ι, r.apply η, sSort, c, occInd, rfl,
      hresSame _ _ hresInd, hcoSame _ _ hcoInd, hnp, hnf, ?_⟩
    intro hl0 huniq hi dec₂ hdec₂
    obtain ⟨dec₁, hdec₁, rfl⟩ := hdecInj η dec₂ hdec₂
    obtain ⟨hEq, hwct⟩ :=
      hprop (by simpa [hblk, inductiveMapHead] using hl0) huniq hi dec₁ hdec₁
    refine ⟨hEq, ?_⟩
    rw [← hnd]
    have key : ∀ (n : Nat) (h' : ι.nlevels = n) (e : Expr L₁.ζ n 0),
        Leap.SessionTheory.WrittenCtorTele Layered.Session.index L₁.E η (Layered.Session.tableT L₁.B)
          (Layered.Session.nodesV L₁.nodes) d.ty sSort c hi dec₁ (h' ▸ e : Expr L₁.ζ ι.nlevels 0) →
        Leap.SessionTheory.WrittenCtorTele Layered.Session.index L₂.E (r.apply η) (Layered.Session.tableT L₂.B)
          (Layered.Session.nodesV L₁.nodes) d.ty sSort c hi (indBlockDecorMapHead r dec₁)
          (h' ▸ e.mapHead r : Expr L₂.ζ ι.nlevels 0) := by
      intro n h' e hw
      subst h'
      exact writtenCtorTele_mapHead Layered.Session.index hE hw
    exact key _ hEq ty₀ hwct
  · intro np ni nm nmin rules k ind hk
    obtain ⟨ι, η, sSort, dec, occInd, hpsLen, rfl, hdec, hresInd, hcoInd, hnp, hni, hnm, hnmin,
      hkProp, hrules⟩ := hrec np ni nm nmin rules k ind hk
    have hblk := hE.get_block η
    refine ⟨ι, r.apply η, sSort, indBlockDecorMapHead r dec, occInd, hpsLen, rfl,
      hB.2.2.1 η dec hdec, hresSame _ _ hresInd, ?_, hnp, hni, hnm, hnmin,
      by simpa [hblk, inductiveMapHead] using hkProp, ?_⟩
    · cases sSort with
      | inl s => exact hcoSame _ _ hcoInd
      | inr a =>
        have hco' := hcoSame _ _ hcoInd
        change L₂.B.coord occInd = some (.ind ((L₂.E.get (r.apply η)).block.auxSorts a).head
          ((L₂.E.get (r.apply η)).block.auxSorts a).sort)
        rw [hblk]; exact hco'
    · dsimp only
      intro rule hr_mem
      obtain ⟨c, occC, rhs₀, hnf, hresC, hcoC, hrhsD, hrhsP, hrhsTy, hrhsEq⟩ := hrules rule hr_mem
      refine ⟨c, occC, rhs₀.mapHead r, hnf, hresSame _ _ hresC, ?_, ?_, ?_, ?_, ?_⟩
      · cases sSort with
        | inl s => exact hcoSame _ _ hcoC
        | inr a =>
          obtain ⟨hcoC1, haux⟩ := hcoC
          have hcoC1' := hcoSame _ _ hcoC1
          have hAuxLift : ∀ (B₂ : Inductive L₂.ζ ι),
              B₂ = inductiveMapHead r (L₁.E.get η).block →
              let aux := B₂.auxSorts a
              let c_aux := c.cast aux.nctors_eq.symm
              L₂.B.coord occC = some (.ctor aux.head aux.sort c_aux) ∧
              ∀ dec_aux, L₂.B.indDecor aux.head = some dec_aux →
                (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
                  (((indBlockDecorMapHead (E₂ := L₂.E) r dec).ctorPerm (.inr a) c).toMeta j).val =
                    ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                      have hj := j.isLt; have h := aux.ctorArity_eq c
                      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                      omega⟩).val) ∧
                ((indBlockDecorMapHead (E₂ := L₂.E) r dec).srcFields (.inr a) c =
                  (Ctx.substN (B₂.auxParams (r.apply η) a Level.param .var)
                    (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
                    ((dec_aux.srcFields (.inl aux.sort) c_aux){B₂.auxLevels a Level.param})).castEnd
                    (by
                      have h := aux.ctorArity_eq c
                      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                      omega)) := by
            intro B₂ hB₂; subst hB₂
            refine ⟨hcoC1', fun dec_aux₂ hdec_aux₂ => ?_⟩
            obtain ⟨dec_aux₁, hdec_aux₁, rfl⟩ :=
              hdecInj ((L₁.E.get η).block.auxSorts a).head dec_aux₂ hdec_aux₂
            obtain ⟨hperm, hsrc⟩ := haux dec_aux₁ hdec_aux₁
            refine ⟨fun j => hperm j, ?_⟩
            simp only [indBlockDecorMapHead, hsrc, ctx_castEnd_mapHead]
            congr 1
            rw [Ctx.mapHead_substN, Ctx.mapHead_instL]
            congr 1
            funext p
            exact inductive_auxParams_mapHead ((L₁.E.get η).block) r η a Level.param .var p
          exact hAuxLift (L₂.E.get (r.apply η)).block hblk
      · rw [← hnd, ← hlev]; exact exprDenotes_mapHead hE (MapsToHeadRen.all_right .all r) hB hrhsD
      · rw [← hnd]; exact exprProjTeleOK_mapHead hE hB hrhsP
      · have hty' := defeq_mapHead hE hrhsTy
        rwa [publicRuleRedexPiType_mapHead hE] at hty'
      · have hEq' := defeq_mapHead hE hrhsEq
        rw [publicRuleRedexCtx_mapHead hE, publicRuleRedexRet_mapHead hE,
          publicRuleSaturatedRedex_mapHead hE, expr_apps_mapHead, expr_wkClosed_mapHead] at hEq'
        exact hEq'
  · intro q hk
    obtain ⟨η, h1, h2, h3, h4⟩ := hquot q hk
    exact ⟨r.apply η, fun h => by rw [h1 h]; rfl, fun h => by rw [h2 h]; rfl,
      fun h => by rw [h3 h]; rfl, fun h => by rw [h4 h]; rfl⟩

end MapHeadWorld

/-! ### 2. Map-Stable `PropProjMotiveOK` (`PropProjMotiveOKStable`) -/

section PropProjStable

/-- Single-head `Prop`-projection motive obligation in `E` at head `η`, at every decoration of it. -/
def PropProjMotiveOKForHead {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as)
    {ι : IndSig} (η : Head ζ (.inductive ι)) : Prop :=
  ∀ dec : IndBlockDecor E η, Leap.SessionTheory.PropProjMotiveOKForDecor E pre η dec

/-- Map-stable single-head `Prop`-projection motive obligation: holds for every `EnvWF` target
`E₁` receiving an `EnvMap` preserving the private `punitEnv` head. -/
def PropProjMotiveOKMapStable {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as)
    {ι : IndSig} (η : Head ζ (.inductive ι)) : Prop :=
  ∀ {ζ₁ : Sigs} {E₁ : Env ζ₁}, EnvWF E₁ → ∀ (pre₁ : punitEnv.as ⟶ E₁.as) (r : HeadRen ζ ζ₁),
    EnvMap E E₁ r →
    r.apply (Head.here.map pre.sigs) = Head.here.map pre₁.sigs →
    PropProjMotiveOKForHead E₁ pre₁ (r.apply η)

/-- Whole-environment map-stable `Prop`-projection motive invariant. -/
def PropProjMotiveOKStable {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as) : Prop :=
  ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), PropProjMotiveOKMapStable E pre η

theorem PropProjMotiveOKStable.to_propProjMotiveOK {L : LogicalWorld}
    (h : PropProjMotiveOKStable L.E L.pre) : PropProjMotiveOK L := by
  intro ι η dec _
  exact h η L.hE L.pre HeadRen.id EnvMap.id rfl dec

theorem propProjMotiveOKStable_punit : PropProjMotiveOKStable punitEnv .refl := by
  intro ι η ζ₁ E₁ _ pre₁ r hM _ dec sSort c hi ℓ ls g hlv _
  cases η with
  | here =>
    exfalso
    have hblk := hM.get_block .here
    have hlv1 : (E₁.get (r.apply .here)).block.level = Level.param ⟨0, by decide⟩ := by
      rw [hblk]; rfl
    have h1 : (Level.param (⟨0, by decide⟩ : Param 1)).eval (fun _ => 1) =
        (Level.zero : Level 1).eval (fun _ => 1) := by
      rw [← hlv1, hlv]
    simp at h1
  | there η' => cases η'

/-- Helper: `EnvMap` for a single `snoc` inclusion `E ↪ E.snoc e`. -/
theorem envMap_step {ζ : Sigs} {sig : Sig} (E : Env ζ) (e : Entry ζ sig) :
    EnvMap E (E.snoc e) (Sigs.Prefix.step (sig := sig) .refl).toHeadRen := by
  intro sig' η
  change (E.get η).map (.step .refl) = entryMapHead (Sigs.Prefix.step (sig := sig) .refl).toHeadRen (E.get η)
  exact entry_map_eq_mapHead (.step .refl) (E.get η)

theorem propProjMotiveOKStable_snoc_nonInd {ζ : Sigs} {sig : Sig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} (e : Entry ζ sig)
    (hNotInd : ∀ ι, sig ≠ .inductive ι)
    (h : PropProjMotiveOKStable E pre) :
    PropProjMotiveOKStable (E.snoc e) pre.step := by
  intro ι η ζ₁ E₁ hE₁ pre₁ r hM hpunit
  cases η with
  | here => exact (hNotInd ι rfl).elim
  | there η₀ =>
    have hM' : EnvMap E E₁ (r.comp (Sigs.Prefix.step (sig := sig) .refl).toHeadRen) :=
      hM.comp (envMap_step E e)
    exact h η₀ hE₁ pre₁ _ hM' (by exact hpunit)

theorem propProjMotiveOKStable_snoc_ind {ζ : Sigs} {ι₀ : IndSig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} (I : Inductive ζ ι₀)
    (h : PropProjMotiveOKStable E pre)
    (hHere : PropProjMotiveOKMapStable (E.snoc (.inductive I)) pre.step .here) :
    PropProjMotiveOKStable (E.snoc (.inductive I)) pre.step := by
  intro ι η ζ₁ E₁ hE₁ pre₁ r hM hpunit
  cases η with
  | here => exact hHere hE₁ pre₁ r hM hpunit
  | there η₀ =>
    have hM' : EnvMap E E₁ (r.comp (Sigs.Prefix.step (sig := .inductive ι₀) .refl).toHeadRen) :=
      hM.comp (envMap_step E (.inductive I))
    exact h η₀ hE₁ pre₁ _ hM' (by exact hpunit)

/-- Push `PropProjMotiveOKMapStable` on `.here` forward along `EnvSub.keep` (`I = I'.mapHead r`). -/
theorem propProjMotiveOKMapStable_here_mapHead {ζ' ζ : Sigs} {ι₀ : IndSig}
    {E' : Env ζ'} {E : Env ζ} {pre' : punitEnv.as ⟶ E'.as} {pre : punitEnv.as ⟶ E.as}
    {I' : Inductive ζ' ι₀} {r : HeadRen ζ' ζ} (hM : EnvMap E' E r)
    (hpunit : r.apply (Head.here.map pre'.sigs) = Head.here.map pre.sigs)
    (hHere' : PropProjMotiveOKMapStable (E'.snoc (.inductive I')) pre'.step .here) :
    PropProjMotiveOKMapStable (E.snoc (.inductive (inductiveMapHead r I'))) pre.step .here := by
  intro ζ₁ E₁ hE₁ pre₁ r₁ hM₁ hpunit₁
  have hSnoc : EnvMap (E'.snoc (.inductive I')) (E.snoc (.inductive (inductiveMapHead r I')))
      (r.liftSelf (.inductive ι₀)) :=
    EnvMap.snoc hM (rfl : Entry.inductive (inductiveMapHead r I') = entryMapHead r (.inductive I'))
  have hComp : EnvMap (E'.snoc (.inductive I')) E₁ (r₁.comp (r.liftSelf (.inductive ι₀))) :=
    EnvMap.comp hM₁ hSnoc
  have hpunitC : (r₁.comp (r.liftSelf (.inductive ι₀))).apply
      (Head.here.map (pre'.step (entry := .inductive I')).sigs) =
      Head.here.map pre₁.sigs := by
    simp only [HeadRen.comp_apply]
    have h1 : (r.liftSelf (.inductive ι₀)).apply
        (Head.here.map (pre'.step (entry := .inductive I')).sigs) =
        Head.here.map (pre.step (entry := .inductive (inductiveMapHead r I'))).sigs := by
      change (r.liftSelf (.inductive ι₀)).apply (.there (Head.here.map pre'.sigs)) =
        .there (Head.here.map pre.sigs)
      simp [HeadRen.liftSelf, hpunit]
    rw [h1, hpunit₁]
  simpa [HeadRen.comp_apply, HeadRen.liftSelf] using hHere' hE₁ pre₁ _ hComp hpunitC

/-- Vacuous `PropProjMotiveOKMapStable` whenever `I.level ≠ .zero` (e.g. `Bool`, `Nat`, `List`). -/
theorem propProjMotiveOKMapStable_of_level_ne_zero {ζ : Sigs} {ι₀ : IndSig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} (I : Inductive ζ ι₀) (hne : I.level ≠ .zero) :
    PropProjMotiveOKMapStable (E.snoc (.inductive I)) pre.step .here := by
  intro ζ₁ E₁ _ pre₁ r hM _ dec sSort c hi ℓ ls g hlv _
  exfalso
  have hblk := hM.get_block .here
  have hlvEq : (E₁.get (r.apply .here)).block.level = I.level := by
    rw [hblk]; rfl
  exact hne (hlvEq.symm.trans hlv)

/-- Vacuous `PropProjMotiveOKMapStable` whenever no sort is single-constructor unindexed
(e.g. `False`, `Eq`). -/
theorem propProjMotiveOKMapStable_of_not_single_unindexed {ζ : Sigs} {ι₀ : IndSig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} (I : Inductive ζ ι₀)
    (hNo : ∀ (sSort : Fin ι₀.nsorts) (c : Fin (ι₀.nctors sSort)),
      IsEmpty (Fin (ι₀.nindices sSort)) → (∀ c' : Fin (ι₀.nctors sSort), c' = c) → False) :
    PropProjMotiveOKMapStable (E.snoc (.inductive I)) pre.step .here := by
  intro _ _ _ _ _ _ _ _ sSort c hi _ _ _ _ huniq
  exact (hNo sSort c hi huniq).elim

end PropProjStable

/-! ### 3. Constructive `BindingTable` Extension Builders -/

section BindingBuilders


/-- Canonical support lookup derived directly from `(g, W, res)`. -/
def supportOf (g : GenContextC) (W : World) (res : U32 → Option Occurrence)
    (sp : Lean.Name) : Option Occurrence :=
  match g.resolve sp with
  | none => none
  | some n =>
    match W.decl n with
    | some d => if d.unsafe_ = false ∧ d.partial_ = false then res n else none
    | none => none

theorem supportOf_spellingsAgree (g : GenContextC) (W : World) (res : U32 → Option Occurrence)
    (hSafeRes : ∀ n d, W.decl n = some d → d.Safe → ∃ occ, res n = some occ) :
    ∀ sp ∈ fixedSpellings,
      match g.resolve sp with
      | none => supportOf g W res sp = none
      | some n =>
        match W.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, res n = some occ ∧ supportOf g W res sp = some occ
          else supportOf g W res sp = none
        | none => supportOf g W res sp = none := by
  intro sp _
  cases hg : g.resolve sp with
  | none => simp [supportOf, hg]
  | some n =>
    cases hd : W.decl n with
    | none => simp [supportOf, hg, hd]
    | some d =>
      simp only [hd]
      by_cases hs : d.unsafe_ = false ∧ d.partial_ = false
      · simp only [ite_eq_left hs]
        obtain ⟨occ, hocc⟩ := hSafeRes n d hd hs
        exact ⟨occ, hocc, by simp [supportOf, hg, hd, hs, hocc]⟩
      · simp [supportOf, hg, hd, hs]

theorem supportOf_mono {g₀ g₁ : GenContextC} {W₀ W₁ : World}
    {res₀ res₁ : U32 → Option Occurrence}
    (hg : ∀ sp n, g₀.resolve sp = some n → g₁.resolve sp = some n)
    (hW : ∀ n d, W₀.decl n = some d → W₁.decl n = some d)
    (hres : ∀ n occ, res₀ n = some occ → res₁ n = some occ) :
    ∀ sp occ, supportOf g₀ W₀ res₀ sp = some occ → supportOf g₁ W₁ res₁ sp = some occ := by
  intro sp occ h
  cases hg0 : g₀.resolve sp with
  | none => simp [supportOf, hg0] at h
  | some n =>
    cases hd0 : W₀.decl n with
    | none => simp [supportOf, hg0, hd0] at h
    | some d =>
      simp only [supportOf, hg0, hd0] at h
      by_cases hs : d.unsafe_ = false ∧ d.partial_ = false
      · simp only [ite_eq_left hs] at h
        simp [supportOf, hg sp n hg0, hW n d hd0, hs, hres n occ h]
      · simp only [ite_eq_right hs] at h; cases h

theorem supportOf_map_mask {g : GenContextC} {W : World} {S_drop : U32 → Bool}
    {res' res : U32 → Option Occurrence}
    (hres : ∀ n occ, res' n = some occ → res n = some occ) :
    ∀ sp occ, supportOf g (maskWorld W S_drop) res' sp = some occ →
      supportOf g W res sp = some occ := by
  intro sp occ h
  cases hg : g.resolve sp with
  | none => simp [supportOf, hg] at h
  | some n =>
    cases hsd : S_drop n with
    | true => simp [supportOf, hg, maskWorld, hsd] at h
    | false =>
      cases hd : W.decl n with
      | none => simp [supportOf, hg, maskWorld, hsd, hd] at h
      | some d =>
        simp only [supportOf, hg, maskWorld, hsd, Bool.false_eq_true, ↓reduceIte, hd] at h
        by_cases hs : d.unsafe_ = false ∧ d.partial_ = false
        · simp only [ite_eq_left hs] at h
          simp [supportOf, hg, hd, hs, hres n occ h]
        · simp only [ite_eq_right hs] at h; cases h

/-- Extend a `BindingTable` across `E.snoc e` with a single new entry at `Head.here`. -/
def extendBindingSnocSingle {ζ : Sigs} {sig : Sig} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (e : Entry ζ sig)
    (g₁ : GenContextC) (W₁ : World)
    (nNew : U32) (occNew : Occurrence) (rcNew : RoleCoord (ζ := ζ.snoc sig))
    (hrcIdx : rcNew.entryIndex = ζ.length) :
    BindingTable (E.snoc e) pre.step where
  resolve n := if n = nNew then some occNew else B.resolve n
  coord o := if o = occNew then some rcNew else (B.coord o).map (RoleCoord.map (.step .refl))
  indDecor := @fun ι η =>
    match sig, e, η with
    | _, _, .here => none
    | _, e', .there η₀ => (B.indDecor η₀).map (IndBlockDecor.map (E₁ := E) (E₂ := E.snoc e') (.step .refl))
  coordInj o₁ o₂ rc h₁ h₂ := by
    by_cases ho1 : o₁ = occNew <;> by_cases ho2 : o₂ = occNew
    · exact ho1.trans ho2.symm
    · simp only [ho1, ho2, ↓reduceIte, Option.some.injEq, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨rc₂, _, hEq⟩ := h₂
      have hlt : rc₂.entryIndex < ζ.length := roleCoord_entryIndex_lt rc₂
      have hIdx : rc.entryIndex = rc₂.entryIndex := by
        rw [← hEq, roleCoord_entryIndex_map]
      rw [← h₁, hrcIdx] at hIdx; omega
    · simp only [ho1, ho2, ↓reduceIte, Option.some.injEq, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨rc₁, _, hEq⟩ := h₁
      have hlt : rc₁.entryIndex < ζ.length := roleCoord_entryIndex_lt rc₁
      have hIdx : rc.entryIndex = rc₁.entryIndex := by
        rw [← hEq, roleCoord_entryIndex_map]
      rw [← h₂, hrcIdx] at hIdx; omega
    · simp only [ho1, ho2, ↓reduceIte, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨rc₁, hc₁, hEq₁⟩ := h₁
      obtain ⟨rc₂, hc₂, hEq₂⟩ := h₂
      have hrcEq : rc₁ = rc₂ := roleCoord_map_step_inj (hEq₁.trans hEq₂.symm)
      exact B.coordInj o₁ o₂ rc₁ hc₁ (hrcEq ▸ hc₂)
  seedPriv o rc h := by
    by_cases ho : o = occNew
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h
      rw [← h, hrcIdx]
      have hlt : (Head.here.map pre.sigs).position < ζ.length := head_position_lt _
      change ζ.length ≠ (Head.here.map pre.sigs).position
      omega
    · simp only [ho, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨rc₀, hc₀, rfl⟩ := h
      rw [roleCoord_entryIndex_map]
      exact B.seedPriv o rc₀ hc₀
  support := supportOf g₁ W₁ (fun n => if n = nNew then some occNew else B.resolve n)

/-- Role-only `BindingTable` extension (for `Quot.mk`, `Quot.lift`, `Quot.ind`) keeping `E` fixed. -/
def extendBindingRoleOnly {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (g₁ : GenContextC) (W₁ : World)
    (nNew : U32) (occNew : Occurrence) (rcNew : RoleCoord (ζ := ζ))
    (hFreshRc : ∀ o, B.coord o ≠ some rcNew)
    (hSeedPriv : rcNew.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position) :
    BindingTable E pre where
  resolve n := if n = nNew then some occNew else B.resolve n
  coord o := if o = occNew then some rcNew else B.coord o
  indDecor η := B.indDecor η
  coordInj o₁ o₂ rc h₁ h₂ := by
    by_cases ho1 : o₁ = occNew <;> by_cases ho2 : o₂ = occNew
    · exact ho1.trans ho2.symm
    · simp only [ho1, ho2, ↓reduceIte, Option.some.injEq] at h₁ h₂
      exact (hFreshRc o₂ (h₁ ▸ h₂)).elim
    · simp only [ho1, ho2, ↓reduceIte, Option.some.injEq] at h₁ h₂
      exact (hFreshRc o₁ (h₂ ▸ h₁)).elim
    · simp only [ho1, ho2, ↓reduceIte] at h₁ h₂
      exact B.coordInj o₁ o₂ rc h₁ h₂
  seedPriv o rc h := by
    by_cases ho : o = occNew
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hSeedPriv
    · simp only [ho, ↓reduceIte] at h
      exact B.seedPriv o rc h
  support := supportOf g₁ W₁ (fun n => if n = nNew then some occNew else B.resolve n)

/-- Logical role within a newly admitted inductive block of signature `ι`. -/
inductive IndBlockRole (ι : IndSig) where
  | ind (s : Fin ι.nsorts)
  | ctor (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
  | recr (s : ι.SortIdx)
  deriving DecidableEq

/-- Realize an `IndBlockRole ι` at `Head.here` in `ζ.snoc (.inductive ι)`. -/
def IndBlockRole.toRoleCoord {ζ : Sigs} {ι : IndSig} :
    IndBlockRole ι → RoleCoord (ζ := ζ.snoc (.inductive ι))
  | .ind s => .ind .here s
  | .ctor s c => .ctor .here s c
  | .recr s => .recr .here s

@[simp] theorem IndBlockRole.toRoleCoord_entryIndex {ζ : Sigs} {ι : IndSig} (r : IndBlockRole ι) :
    (r.toRoleCoord (ζ := ζ)).entryIndex = ζ.length := by
  cases r <;> rfl

theorem IndBlockRole.toRoleCoord_inj {ζ : Sigs} {ι : IndSig} {r₁ r₂ : IndBlockRole ι}
    (h : r₁.toRoleCoord (ζ := ζ) = r₂.toRoleCoord (ζ := ζ)) : r₁ = r₂ := by
  cases r₁ <;> cases r₂ <;> simp [IndBlockRole.toRoleCoord] at h
  all_goals first | subst h; rfl | (obtain ⟨rfl, rfl⟩ := h; rfl)

@[simp] theorem IndBlockRole.toRoleCoord_mapHead {ζ₁ ζ₂ : Sigs} {ι : IndSig}
    (r : HeadRen ζ₁ ζ₂) (role : IndBlockRole ι) :
    roleCoordMapHead (r.liftSelf (.inductive ι)) (role.toRoleCoord (ζ := ζ₁)) =
      role.toRoleCoord (ζ := ζ₂) := by
  cases role <;> rfl

/-- Look up a name in a list of new inductive-block row descriptors `(n, occ, role)`. -/
def lookupNewOcc {ι : IndSig} (rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι))
    (n : U32) : Option Occurrence :=
  (rows.find? fun r => r.1 == n).map (fun r => r.2.2.1)

/-- Look up an occurrence's role in a list of new inductive-block row descriptors. -/
def lookupNewRole {ι : IndSig} (rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι))
    (o : Occurrence) : Option (IndBlockRole ι) :=
  (rows.find? fun r => r.2.2.1 == o).map (fun r => r.2.2.2)

/-- Extend a `BindingTable` across `E.snoc (.inductive I)` with a block of new rows and `dec`. -/
def extendBindingSnocInd {ζ : Sigs} {ι : IndSig} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (I : Inductive ζ ι)
    (dec : IndBlockDecor (E.snoc (.inductive I)) .here)
    (g₁ : GenContextC) (W₁ : World)
    (rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι))
    (hRoleInj : ∀ o₁ o₂ r, lookupNewRole rows o₁ = some r → lookupNewRole rows o₂ = some r → o₁ = o₂) :
    BindingTable (E.snoc (.inductive I)) pre.step where
  resolve n := match lookupNewOcc rows n with | some o => some o | none => B.resolve n
  coord o :=
    match lookupNewRole rows o with
    | some role => some role.toRoleCoord
    | none => (B.coord o).map (RoleCoord.map (.step .refl))
  indDecor η :=
    match η with
    | .here => some dec
    | .there η₀ => (B.indDecor η₀).map (IndBlockDecor.map (E₁ := E) (E₂ := E.snoc (.inductive I)) (.step .refl))
  coordInj o₁ o₂ rc h₁ h₂ := by
    cases hl1 : lookupNewRole rows o₁ <;> cases hl2 : lookupNewRole rows o₂
    · simp only [hl1, hl2, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨rc₁, hc₁, hEq₁⟩ := h₁
      obtain ⟨rc₂, hc₂, hEq₂⟩ := h₂
      have hrcEq : rc₁ = rc₂ := roleCoord_map_step_inj (hEq₁.trans hEq₂.symm)
      exact B.coordInj o₁ o₂ rc₁ hc₁ (hrcEq ▸ hc₂)
    · rename_i r₂
      simp only [hl1, hl2, Option.some.injEq, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨rc₁, _, hEq₁⟩ := h₁
      have hlt : rc₁.entryIndex < ζ.length := roleCoord_entryIndex_lt rc₁
      have hIdx : rc.entryIndex = rc₁.entryIndex := by rw [← hEq₁, roleCoord_entryIndex_map]
      rw [← h₂, IndBlockRole.toRoleCoord_entryIndex] at hIdx; omega
    · rename_i r₁
      simp only [hl1, hl2, Option.some.injEq, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨rc₂, _, hEq₂⟩ := h₂
      have hlt : rc₂.entryIndex < ζ.length := roleCoord_entryIndex_lt rc₂
      have hIdx : rc.entryIndex = rc₂.entryIndex := by rw [← hEq₂, roleCoord_entryIndex_map]
      rw [← h₁, IndBlockRole.toRoleCoord_entryIndex] at hIdx; omega
    · rename_i r₁ r₂
      simp only [hl1, hl2, Option.some.injEq] at h₁ h₂
      have hrEq := IndBlockRole.toRoleCoord_inj (h₁.trans h₂.symm)
      exact hRoleInj o₁ o₂ r₁ hl1 (hrEq ▸ hl2)
  seedPriv o rc h := by
    cases hl : lookupNewRole rows o with
    | some role =>
      simp only [hl, Option.some.injEq] at h
      rw [← h, IndBlockRole.toRoleCoord_entryIndex]
      have hlt : (Head.here.map pre.sigs).position < ζ.length := head_position_lt _
      change ζ.length ≠ (Head.here.map pre.sigs).position
      omega
    | none =>
      simp only [hl, Option.map_eq_some_iff] at h
      obtain ⟨rc₀, hc₀, rfl⟩ := h
      rw [roleCoord_entryIndex_map]
      exact B.seedPriv o rc₀ hc₀
  support := supportOf g₁ W₁ (fun n => match lookupNewOcc rows n with | some o => some o | none => B.resolve n)

end BindingBuilders

/-! ### 4. Usage-Conditional Open-Frame Strengthening for Inductive-Block Certificates -/

section ConditionalOpenFrame

/-- **Usage-conditional Stage-1 open-`σ` full inference soundness in `W₀`** (mirroring
`InductiveSoundness.stage1_strengthen_infer_full_sound`, consuming `maskEnv`/`maskVal`/`maskCtx`
directly with `F_ok := fun _ => True` and conditional `KnownClean`). -/
theorem stage1_strengthen_infer_full_cond {W₀ W : World} {S_drop : U32 → Bool}
    (hSub : WorldSubClosed W₀ W S_drop)
    {g : GenContextC} {Δ : Ctx} {σ : CEnv} {e : U32} {τ : CVal}
    (hσClean : CleanEnvFor W₀ S_drop (fun _ => True) e σ)
    (he : CleanTerm W₀ S_drop (fun _ => True) e)
    (hLocTyClean : ∀ lid l, Δ.locals lid = some l → CleanVal W₀ S_drop (fun _ => True) l.ty)
    (hLocValClean : ∀ lid l ev, Δ.locals lid = some l → l.value = some ev →
      CleanTerm W₀ S_drop (fun _ => True) ev)
    (hkm : GenKnownMatch W₀ g)
    (hInf : Derives W Δ (.infer .full σ e τ))
    (hCond : KnownClean W₀ S_drop ∨
      (CleanNoNatWorld W S_drop ∧
       NoNatLocals W S_drop (fun _ => True) Δ ∧
       NoNatInputs W S_drop (fun _ => True) (.infer .full σ e τ) ∧
       ∀ lid l, (maskCtx W₀ S_drop (fun _ => True) Δ).locals lid = some l →
         NoNatVal W₀ S_drop (fun _ => True) l.ty ∧
         ∀ ev, l.value = some ev → CleanNoNatTerm W₀ S_drop (fun _ => True) ev))
    (huns : Δ.unsafe_ = false)
    (L₀ : LogicalWorld)
    (hL₀ : WorldAgreesC W₀ g
      (Form.inputNames W₀ (maskCtx W₀ S_drop (fun _ => True) Δ)
        (.infer .full (maskEnv W₀ S_drop (fun _ => True) σ) e
          (maskVal W₀ S_drop (fun _ => True) τ))) L₀)
    (hLps : L₀.ps = Δ.params) (hLu : L₀.unsafe_ = false)
    (d : Nat) {n k : Nat}
    (Γ : Ctx L₀.ζ L₀.ps.length 0 n) (ρ : VarMap L₀.ζ L₀.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L₀.ζ L₀.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L₀.ζ L₀.ps.length k n)
    (hΓ : L₀.E[Γ] ⊢ ok)
    (hCtxEq : CtxEquiv L₀.E Ξ.toCtx Γ)
    (hSubEq : SubstEquiv L₀.E Γ sub Ξ.letSubst)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsOK W₀ L₀ Γ ρ (maskCtx W₀ S_drop (fun _ => True) Δ).locals)
    (hσB : σ.Below d)
    (hσNoSub : σ.noSubst = true)
    (hFree : FreeMapAgrees ρ.loc φ sub)
    (hσRep : CEnvRepOn W₀ L₀ Γ ρ (maskEnv W₀ S_drop (fun _ => True) σ) L₀.ps L₀.hnodup k
      Level.param sub (fun i => ¬ Avoids W₀ e i)) :
    CleanVal W₀ S_drop (fun _ => True) τ ∧
    (maskVal W₀ S_drop (fun _ => True) τ).Below d ∧
    ∃ (e' : Expr L₀.ζ L₀.ps.length k) (T' : Expr L₀.ζ L₀.ps.length n),
      ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels L₀.ps L₀.hnodup Ξ φ e e' ∧
      ExprProjTeleOK L₀.E L₀.B L₀.nodes e e' ∧
      RepC W₀ L₀ Γ ρ (maskVal W₀ S_drop (fun _ => True) τ) T' ∧
      (L₀.E[Γ] ⊢ e'.subst sub : T') ∧
      (∀ e₂ : Expr L₀.ζ L₀.ps.length k,
        ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels L₀.ps L₀.hnodup Ξ φ e e₂ →
        L₀.E[Γ] ⊢ e'.subst sub ≡ e₂.subst sub : T') := by
  have hLocSub := localsSubClosed_maskCtx
    (fun lid l hl _ => hLocTyClean lid l hl)
    (fun lid l ev hl _ hev => hLocValClean lid l ev hl hev)
  have hCond' : KnownClean W₀ S_drop ∨
      (CleanNoNatWorld W S_drop ∧ NoNatLocals W S_drop (fun _ => True) Δ ∧
       NoNatInputs W S_drop (fun _ => True) (.infer .full σ e τ) ∧
       ∀ lid l, (maskCtx W₀ S_drop (fun _ => True) Δ).locals lid = some l → True →
         NoNatVal W₀ S_drop (fun _ => True) l.ty ∧
         ∀ ev, l.value = some ev → CleanNoNatTerm W₀ S_drop (fun _ => True) ev) :=
    hCond.imp id fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun lid l hl _ => h4 lid l hl⟩
  obtain ⟨cτ, hInf₀⟩ := derives_strengthen_cond hSub hInf hLocSub ⟨hσClean, he⟩ hCond'
  have hM : MotiveInferFull W₀ g (maskCtx W₀ S_drop (fun _ => True) Δ)
      (maskEnv W₀ S_drop (fun _ => True) σ) e (maskVal W₀ S_drop (fun _ => True) τ) :=
    derives_sound hkm hInf₀
  obtain ⟨hτB, e', T', hden, hpt, hTRep, heT, huniq⟩ :=
    hM.2 huns L₀ hL₀ hLps hLu d Γ ρ Ξ φ sub hΓ hCtxEq hSubEq hβ hLoc
      (mask_below.2.2 hσB) (by rw [maskEnv_noSubst]; exact hσNoSub) hFree hσRep
  exact ⟨cτ, hτB, e', T', hden, hpt, hTRep, heT, huniq⟩

/-- **Usage-conditional Stage-1 open-`σ` term-typing + conversion soundness in `W₀`** (mirroring
`InductiveSoundness.stage1_strengthen_infer_term_sound`, consuming `maskEnv`/`maskVal`/`maskCtx`
directly with `F_ok := fun _ => True` and conditional `KnownClean`). -/
theorem stage1_strengthen_infer_term_cond {W₀ W : World} {S_drop : U32 → Bool}
    (hSub : WorldSubClosed W₀ W S_drop)
    {g : GenContextC} {Δ : Ctx} {σ : CEnv} {e : U32} {D τ : CVal}
    (hσClean : CleanEnvFor W₀ S_drop (fun _ => True) e σ)
    (he : CleanTerm W₀ S_drop (fun _ => True) e)
    (hDClean : CleanVal W₀ S_drop (fun _ => True) D)
    (hLocTyClean : ∀ lid l, Δ.locals lid = some l → CleanVal W₀ S_drop (fun _ => True) l.ty)
    (hLocValClean : ∀ lid l ev, Δ.locals lid = some l → l.value = some ev →
      CleanTerm W₀ S_drop (fun _ => True) ev)
    (hkm : GenKnownMatch W₀ g)
    (hInf : Derives W Δ (.infer .full σ e τ))
    (hConv : Derives W Δ (.conv D τ) ∨ Derives W Δ (.conv τ D))
    (hCond : KnownClean W₀ S_drop ∨
      (CleanNoNatWorld W S_drop ∧
       NoNatLocals W S_drop (fun _ => True) Δ ∧
       NoNatInputs W S_drop (fun _ => True) (.infer .full σ e τ) ∧
       NoNatVal W S_drop (fun _ => True) D ∧
       ∀ lid l, (maskCtx W₀ S_drop (fun _ => True) Δ).locals lid = some l →
         NoNatVal W₀ S_drop (fun _ => True) l.ty ∧
         ∀ ev, l.value = some ev → CleanNoNatTerm W₀ S_drop (fun _ => True) ev))
    (huns : Δ.unsafe_ = false)
    (L₀ : LogicalWorld)
    (hL₀ : WorldAgreesC W₀ g
      (fun c =>
        Form.inputNames W₀ (maskCtx W₀ S_drop (fun _ => True) Δ)
          (.infer .full (maskEnv W₀ S_drop (fun _ => True) σ) e
            (maskVal W₀ S_drop (fun _ => True) τ)) c ∨
        CValNames W₀.node (maskVal W₀ S_drop (fun _ => True) D) c) L₀)
    (hLps : L₀.ps = Δ.params) (hLu : L₀.unsafe_ = false)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L₀.ζ L₀.ps.length 0 n) (ρ : VarMap L₀.ζ L₀.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L₀.ζ L₀.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L₀.ζ L₀.ps.length k n)
    (D' : Expr L₀.ζ L₀.ps.length n) (uD : Level L₀.ps.length)
    (hΓ : L₀.E[Γ] ⊢ ok)
    (hCtxEq : CtxEquiv L₀.E Ξ.toCtx Γ)
    (hSubEq : SubstEquiv L₀.E Γ sub Ξ.letSubst)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsOK W₀ L₀ Γ ρ (maskCtx W₀ S_drop (fun _ => True) Δ).locals)
    (hσB : σ.Below d)
    (hσNoSub : σ.noSubst = true)
    (hDB : D.Below d)
    (hDRep : RepC W₀ L₀ Γ ρ (maskVal W₀ S_drop (fun _ => True) D) D')
    (hDSort : L₀.E[Γ] ⊢ D' : .sort uD)
    (hFree : FreeMapAgrees ρ.loc φ sub)
    (hσRep : CEnvRepOn W₀ L₀ Γ ρ (maskEnv W₀ S_drop (fun _ => True) σ) L₀.ps L₀.hnodup k
      Level.param sub (fun i => ¬ Avoids W₀ e i)) :
    ∃ (e' : Expr L₀.ζ L₀.ps.length k),
      ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels L₀.ps L₀.hnodup Ξ φ e e' ∧
      ExprProjTeleOK L₀.E L₀.B L₀.nodes e e' ∧
      (L₀.E[Γ] ⊢ e'.subst sub : D') ∧
      (∀ e₂ : Expr L₀.ζ L₀.ps.length k,
        ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels L₀.ps L₀.hnodup Ξ φ e e₂ →
        L₀.E[Γ] ⊢ e'.subst sub ≡ e₂.subst sub : D') := by
  have hLocSub := localsSubClosed_maskCtx
    (fun lid l hl _ => hLocTyClean lid l hl)
    (fun lid l ev hl _ hev => hLocValClean lid l ev hl hev)
  have hCondInf : KnownClean W₀ S_drop ∨
      (CleanNoNatWorld W S_drop ∧ NoNatLocals W S_drop (fun _ => True) Δ ∧
       NoNatInputs W S_drop (fun _ => True) (.infer .full σ e τ) ∧
       ∀ lid l, (maskCtx W₀ S_drop (fun _ => True) Δ).locals lid = some l → True →
         NoNatVal W₀ S_drop (fun _ => True) l.ty ∧
         ∀ ev, l.value = some ev → CleanNoNatTerm W₀ S_drop (fun _ => True) ev) :=
    hCond.imp id fun ⟨h1, h2, h3, _, h5⟩ => ⟨h1, h2, h3, fun lid l hl _ => h5 lid l hl⟩
  obtain ⟨cτ, hInf₀⟩ := derives_strengthen_cond hSub hInf hLocSub ⟨hσClean, he⟩ hCondInf
  have hMInf : MotiveInferFull W₀ g (maskCtx W₀ S_drop (fun _ => True) Δ)
      (maskEnv W₀ S_drop (fun _ => True) σ) e (maskVal W₀ S_drop (fun _ => True) τ) :=
    derives_sound hkm hInf₀
  have hLInf : WorldAgreesC W₀ g
      (Form.inputNames W₀ (maskCtx W₀ S_drop (fun _ => True) Δ)
        (.infer .full (maskEnv W₀ S_drop (fun _ => True) σ) e
          (maskVal W₀ S_drop (fun _ => True) τ))) L₀ :=
    hL₀.of_sub (fun _ hc => .inl hc)
  obtain ⟨hτB, e', T', hden, hpt, hTRep, heT, huniq⟩ :=
    hMInf.2 huns L₀ hLInf hLps hLu d Γ ρ Ξ φ sub hΓ hCtxEq hSubEq hβ hLoc
      (mask_below.2.2 hσB) (by rw [maskEnv_noSubst]; exact hσNoSub) hFree hσRep
  obtain ⟨uT, huT⟩ := heT.regular
  have hNoNatτ : ∀ (hNW : CleanNoNatWorld W S_drop) (hNL : NoNatLocals W S_drop (fun _ => True) Δ)
      (hNI : NoNatInputs W S_drop (fun _ => True) (.infer .full σ e τ)),
      NoNatVal W S_drop (fun _ => True) τ := fun hNW hNL hNI =>
    (derives_swap_nat_known (W₁ := W) (W₂ := W) rfl rfl rfl rfl (fun _ _ => ⟨id, id, id⟩)
      hNW hInf hNL hNI).1
  have hTD : L₀.E[Γ] ⊢ T' ≡ D' : .sort uT := by
    rcases hConv with hDτ | hτD
    · have hCondC : KnownClean W₀ S_drop ∨
          (CleanNoNatWorld W S_drop ∧ NoNatLocals W S_drop (fun _ => True) Δ ∧
           NoNatInputs W S_drop (fun _ => True) (.conv D τ) ∧
           ∀ lid l, (maskCtx W₀ S_drop (fun _ => True) Δ).locals lid = some l → True →
             NoNatVal W₀ S_drop (fun _ => True) l.ty ∧
             ∀ ev, l.value = some ev → CleanNoNatTerm W₀ S_drop (fun _ => True) ev) :=
        hCond.imp id fun ⟨h1, h2, h3, h4, h5⟩ =>
          ⟨h1, h2, ⟨h4, hNoNatτ h1 h2 h3⟩, fun lid l hl _ => h5 lid l hl⟩
      have hC₀ := (derives_strengthen_cond hSub hDτ hLocSub ⟨hDClean, cτ⟩ hCondC).2
      have hMC : MotiveConv W₀ g (maskCtx W₀ S_drop (fun _ => True) Δ)
          (maskVal W₀ S_drop (fun _ => True) D) (maskVal W₀ S_drop (fun _ => True) τ) :=
        derives_sound hkm hC₀
      have hLC : WorldAgreesC W₀ g
          (Form.inputNames W₀ (maskCtx W₀ S_drop (fun _ => True) Δ)
            (.conv (maskVal W₀ S_drop (fun _ => True) D) (maskVal W₀ S_drop (fun _ => True) τ))) L₀ :=
        hL₀.mono (fun c hc => by
          rcases hc with hctx | hD | hτ
          · exact .ofKey (.inl (.inl hctx))
          · exact .ofKey (.inr hD)
          · exact CFootprint.mono (fun _ h => .ofKey (.inl h)) (hMInf.1.1 c hτ))
      have hDT : L₀.E[Γ] ⊢ D' ≡ T' : .sort uD :=
        hMC L₀ hLC d Γ ρ D' T' (.sort uD) (.sort uT) hΓ hβ hLoc.2 (mask_below.1 hDB) hτB
          hDRep hTRep hDSort huT
      exact Defeq.retype L₀.hE hΓ hDT.symm huT
    · have hCondC : KnownClean W₀ S_drop ∨
          (CleanNoNatWorld W S_drop ∧ NoNatLocals W S_drop (fun _ => True) Δ ∧
           NoNatInputs W S_drop (fun _ => True) (.conv τ D) ∧
           ∀ lid l, (maskCtx W₀ S_drop (fun _ => True) Δ).locals lid = some l → True →
             NoNatVal W₀ S_drop (fun _ => True) l.ty ∧
             ∀ ev, l.value = some ev → CleanNoNatTerm W₀ S_drop (fun _ => True) ev) :=
        hCond.imp id fun ⟨h1, h2, h3, h4, h5⟩ =>
          ⟨h1, h2, ⟨hNoNatτ h1 h2 h3, h4⟩, fun lid l hl _ => h5 lid l hl⟩
      have hC₀ := (derives_strengthen_cond hSub hτD hLocSub ⟨cτ, hDClean⟩ hCondC).2
      have hMC : MotiveConv W₀ g (maskCtx W₀ S_drop (fun _ => True) Δ)
          (maskVal W₀ S_drop (fun _ => True) τ) (maskVal W₀ S_drop (fun _ => True) D) :=
        derives_sound hkm hC₀
      have hLC : WorldAgreesC W₀ g
          (Form.inputNames W₀ (maskCtx W₀ S_drop (fun _ => True) Δ)
            (.conv (maskVal W₀ S_drop (fun _ => True) τ) (maskVal W₀ S_drop (fun _ => True) D))) L₀ :=
        hL₀.mono (fun c hc => by
          rcases hc with hctx | hτ | hD
          · exact .ofKey (.inl (.inl hctx))
          · exact CFootprint.mono (fun _ h => .ofKey (.inl h)) (hMInf.1.1 c hτ)
          · exact .ofKey (.inr hD))
      exact hMC L₀ hLC d Γ ρ T' D' (.sort uT) (.sort uD) hΓ hβ hLoc.2 hτB (mask_below.1 hDB)
        hTRep hDRep huT hDSort
  exact ⟨e', hden, hpt, Defeq.defeqDF hTD heT, fun e₂ hden₂ => Defeq.defeqDF hTD (huniq e₂ hden₂)⟩

end ConditionalOpenFrame

/-! ### 5. Unfiltered `RawOpTrace`, `RestrictedSeed`, `PreErasureClosed`, and Theorem II.A -/

/-- Physical operational state at a settled point in an unfiltered kernel trace (pure data,
independent of any `Metalean` signature `ζ` or environment `E`). -/
structure RawState where
  W : World
  g : GenContextC
  nodes : Nat → Option expr_ast.Node
  srcLevels : Nat → Option level_ast.Univ
  resOcc : U32 → Option Occurrence
  eqAt : U32 → Occurrence → Prop := fun _ _ => False
  quotAt : U32 → Occurrence → U32 → Occurrence → Prop := fun _ _ _ _ => False
  quotMkAt : U32 → Occurrence → U32 → Occurrence → Prop := fun _ _ _ _ => False

/-- Empty initial physical state (zero declarations, zero nodes, empty known builtins). -/
def RawState.empty (srcLevels : Nat → Option level_ast.Univ) (W : World) : RawState where
  W := W
  g := emptyGen
  nodes := fun _ => none
  srcLevels := srcLevels
  resOcc := fun _ => none
  eqAt := fun _ _ => False
  quotAt := fun _ _ _ _ => False
  quotMkAt := fun _ _ _ _ => False

/-- Preservation of `eqAt`/`quotAt`/`quotMkAt` metadata across steps that do not install `Eq`/`Quot`. -/
def RawMetaPreserved (S₁ S₂ : RawState) : Prop :=
  S₂.eqAt = S₁.eqAt ∧ S₂.quotAt = S₁.quotAt ∧ S₂.quotMkAt = S₁.quotMkAt

/-- World obtained by disabling the native-arithmetic shortcut on `nNew` alone, so `nNew` computes
purely via its Lean definition without circularity. -/
def _root_.Layered.Nbe.World.withoutAuth (W : World) (nNew : U32) : World :=
  { W with authorized := fun m => m ≠ nNew ∧ W.authorized m }

/-- Whether a `NatOp` returns `Bool` (`Beq`, `Ble`) rather than `Nat`. -/
def natOpReturnsBool : native.Op → Bool
  | .Beq | .Ble => true
  | _ => false

/-- An open-frame `Derives` certificate in `W` used during inductive-block checking (parameters,
indices, ordinary/recursive constructor fields, target indices). -/
structure IndOpenCert (W : World) where
  Δ : Ctx
  hnd : Δ.params.Nodup
  huns : Δ.unsafe_ = false
  σ : CEnv
  d : Nat
  hσB : σ.Below d
  hσNoSub : σ.noSubst = true
  e : U32
  τ : CVal
  hInf : Derives W Δ (.infer .full σ e τ)

/-- Cleanliness and conditional no-`Nat` premises for an open-frame inductive certificate under
mask `S_drop` at world `W₀ = maskWorld W S_drop`. -/
def IndOpenCertClean {W : World} (W₀ : World) (S_drop : U32 → Bool) (c : IndOpenCert W) : Prop :=
  CleanEnvFor W₀ S_drop (fun _ => True) c.e c.σ ∧
  CleanTerm W₀ S_drop (fun _ => True) c.e ∧
  (∀ lid l, c.Δ.locals lid = some l → CleanVal W₀ S_drop (fun _ => True) l.ty) ∧
  (∀ lid l ev, c.Δ.locals lid = some l → l.value = some ev → CleanTerm W₀ S_drop (fun _ => True) ev) ∧
  (KnownClean W₀ S_drop ∨
    (CleanNoNatWorld W S_drop ∧
     NoNatLocals W S_drop (fun _ => True) c.Δ ∧
     NoNatInputs W S_drop (fun _ => True) (.infer .full c.σ c.e c.τ) ∧
     ∀ lid l, (maskCtx W₀ S_drop (fun _ => True) c.Δ).locals lid = some l →
       NoNatVal W₀ S_drop (fun _ => True) l.ty ∧
       ∀ ev, l.value = some ev → CleanNoNatTerm W₀ S_drop (fun _ => True) ev))

/-- Strengthened open-frame typing output produced by `stage1_strengthen_infer_full_cond` on
`c : IndOpenCert W` at `(W₀, L₀)`, re-parameterizing `L₀` with `c.Δ.params` (matching
`closedDerives_metalean_sound` so universe-polymorphic open certificates are non-vacuous). -/
def IndOpenCertSound {W : World} (W₀ : World) (S_drop : U32 → Bool) (L₀ : LogicalWorld)
    (c : IndOpenCert W) : Prop :=
  let L_ps : LogicalWorld :=
    LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B L₀.nodes L₀.srcLevels c.Δ.params c.hnd false false
  ∀ {n k : Nat} (Γ : Metalean.Ctx L₀.ζ c.Δ.params.length 0 n) (ρ : VarMap L₀.ζ c.Δ.params.length n)
    (Ξ : Leap.EndStatement.LocalContext L₀.ζ c.Δ.params.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L₀.ζ c.Δ.params.length k n),
    L₀.E[Γ] ⊢ ok →
    CtxEquiv L₀.E Ξ.toCtx Γ →
    SubstEquiv L₀.E Γ sub Ξ.letSubst →
    RigidDomBelow ρ.rigid c.d →
    LocalsOK W₀ L_ps Γ ρ (maskCtx W₀ S_drop (fun _ => True) c.Δ).locals →
    FreeMapAgrees ρ.loc φ sub →
    CEnvRepOn W₀ L_ps Γ ρ (maskEnv W₀ S_drop (fun _ => True) c.σ) c.Δ.params c.hnd k
      Level.param sub (fun i => ¬ Avoids W₀ c.e i) →
    CleanVal W₀ S_drop (fun _ => True) c.τ ∧
    (maskVal W₀ S_drop (fun _ => True) c.τ).Below c.d ∧
    ∃ (e' : Expr L₀.ζ c.Δ.params.length k) (T' : Expr L₀.ζ c.Δ.params.length n),
      ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels c.Δ.params c.hnd Ξ φ c.e e' ∧
      ExprProjTeleOK L₀.E L₀.B L₀.nodes c.e e' ∧
      RepC W₀ L_ps Γ ρ (maskVal W₀ S_drop (fun _ => True) c.τ) T' ∧
      (L₀.E[Γ] ⊢ e'.subst sub : T') ∧
      (∀ e₂ : Expr L₀.ζ c.Δ.params.length k,
        ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels c.Δ.params c.hnd Ξ φ c.e e₂ →
        L₀.E[Γ] ⊢ e'.subst sub ≡ e₂.subst sub : T')

/-- Strengthened type-former denotation + typing output produced by `closedDeclDerives_strengthen_cond`
and `closedDerives_metalean_sound` at `L₀`. -/
def FormerDenoted (L₀ : LogicalWorld) (d : DeclInfo) (hnd : d.params.Nodup) : Prop :=
  ∃ (lv : Level d.params.length) (ty' : Expr L₀.ζ d.params.length 0),
    ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels d.params hnd .nil (fun _ => none) d.ty ty' ∧
    ExprProjTeleOK L₀.E L₀.B L₀.nodes d.ty ty' ∧
    (L₀.E[.nil] ⊢ ty' : .sort lv) ∧
    (∀ ty₂ : Expr L₀.ζ d.params.length 0,
      ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels d.params hnd .nil (fun _ => none) d.ty ty₂ →
      L₀.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv)

/-- Former-row postcondition for `snocInductive.hBuild`: given the lifted type-former denotation
from `FormerDenoted`, supplies head typing against `(ty₀.map (.step .refl)){lsFun}` and the
`.Inductive` metadata clause (`RowReadsAsC` itself is assembled inside `step_snocInductive`). -/
def IndFormerRowPost {S₂ : RawState} {ι : IndSig}
    (W₂_cur : World) (L₀ : LogicalWorld)
    (rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι))
    (hRowsSafe : ∀ r ∈ rows, r.2.1.Safe ∧ r.2.1.params.Nodup ∧
      S₂.W.decl r.1 = some r.2.1 ∧ S₂.resOcc r.1 = some r.2.2.1)
    (I : Inductive L₀.ζ ι) (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here)
    (hRoleInj : ∀ o₁ o₂ role, lookupNewRole rows o₁ = some role →
      lookupNewRole rows o₂ = some role → o₁ = o₂)
    (hBlock : InductiveBlockWF L₀.E I) : Prop :=
  let B₁ := extendBindingSnocInd L₀.B I dec S₂.g W₂_cur rows hRoleInj
  let L₁ := LogicalWorld.mk _ (L₀.E.snoc (.inductive I)) (.snoc L₀.hE (.inductive hBlock))
    L₀.pre.step B₁ S₂.nodes S₂.srcLevels List.nil List.nodup_nil false false
  ∀ r (hr : r ∈ rows) (s : Fin ι.nsorts), r.2.2.2 = .ind s →
    ∀ (lv : Level r.2.1.params.length) (ty₀ : Expr L₀.ζ r.2.1.params.length 0),
      ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels r.2.1.params (hRowsSafe r hr).2.1 .nil (fun _ => none) r.2.1.ty ty₀ →
      (L₀.E[.nil] ⊢ ty₀ : .sort lv) →
      (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = r.2.1.params.length),
        let lsFun : Param r.2.1.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) ℓ 0,
          denoteCoord L₁.E L₁.B (.ind .here s) ls = some t ∧
          (L₁.E[.nil] ⊢ t : (ty₀.map (.step .refl)){lsFun})) ∧
      (∀ np ni ctors rec refl nst all res idx,
        r.2.1.kind = .Inductive np ni ctors rec refl nst all res idx →
        np.val = ι.nparams ∧ ni.val = ι.nindices s ∧
        all.val.length = ι.nsorts ∧
        (∃ hct : ctors.val.length = ι.nctors s,
          ∀ (j : Nat) (hj : j < ctors.val.length),
            ∃ occC, B₁.resolve (ctors.val[j]'hj) = some occC ∧
              B₁.coord occC = some (.ctor .here s ⟨j, hct ▸ hj⟩)) ∧
        (rec = false →
          ι.nnested = 0 ∧
          ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')), (ι.ctors s' c).nrecFields = 0) ∧
        (∀ (c : Fin (ι.nctors s)), Leap.SessionTheory.RowFieldExchange L₁.E .here dec (.inl s) c) ∧
        ((L₁.E.get .here).block.level ≠ .zero →
          (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c).nfields),
            (((L₁.E.get .here).block.ctors s' c).ordinary f).level ≤ (L₁.E.get .here).block.level) ∧
          (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c).nrecFields),
            ∃ u_r : Level ι.nlevels,
              (L₁.E[(L₁.E.get .here).block.params ++ ((L₁.E.get .here).block.ctors s' c).ordinaryTele] ⊢
                Metalean.Checker.Value.recFieldBaseType L₁.E .here s' c r : .sort u_r) ∧
              u_r ≤ (L₁.E.get .here).block.level)) ∧
        (∃ (u_res : Lvl) (hEq : ι.nlevels = r.2.1.params.length),
          RawUnivEval L₁.srcLevels res u_res ∧
          LvlDenotes r.2.1.params u_res (hEq ▸ (L₁.E.get .here).block.level))) ∧
      (∀ ind np nf, r.2.1.kind ≠ .Constructor ind np nf) ∧
      (∀ np ni nm nmin rules k ind, r.2.1.kind ≠ .Recursor np ni nm nmin rules k ind) ∧
      (∀ q, r.2.1.kind ≠ .Quot q)

/-- Append-only operational monotonicity across a single settled step adding `newNames`. -/
def RawStepMono (S₀ S₁ : RawState) (newNames : U32 → Prop) : Prop :=
  (∀ n d, S₀.W.decl n = some d → S₁.W.decl n = some d) ∧
  (∀ n d, S₁.W.decl n = some d → S₀.W.decl n = some d ∨ newNames n) ∧
  (∀ n, newNames n → S₀.W.decl n = none ∧ S₀.resOcc n = none) ∧
  (∀ e nd, S₀.nodes e = some nd → S₁.nodes e = some nd) ∧
  (∀ l u, S₀.srcLevels l = some u → S₁.srcLevels l = some u) ∧
  (∀ e nd, S₁.W.node e = some nd ↔ S₁.nodes e.val = some nd) ∧
  (∀ l u, S₁.W.srcLevel l = some u → S₁.srcLevels l.val = some u) ∧
  (∀ l u, S₁.W.level l = some u → RawUnivEval S₁.srcLevels l u) ∧
  GenKnownMatch S₁.W S₁.g ∧
  (∀ sp n, S₀.g.resolve sp = some n → S₁.g.resolve sp = some n) ∧
  (∀ sp n, S₁.g.resolve sp = some n → S₀.g.resolve sp = none → S₀.W.decl n = none) ∧
  (∀ n d, S₀.W.decl n = some d →
    S₁.W.natOp n = S₀.W.natOp n ∧ (S₁.W.authorized n ↔ S₀.W.authorized n)) ∧
  (∀ n occ, S₀.resOcc n = some occ → S₁.resOcc n = some occ) ∧
  (∀ n, ¬ newNames n → S₁.resOcc n = S₀.resOcc n) ∧
  (∀ n, newNames n → ∀ m occ, S₀.resOcc m = some occ → S₁.resOcc n ≠ some occ) ∧
  (∀ n₁ n₂ occ, S₁.resOcc n₁ = some occ → S₁.resOcc n₂ = some occ → n₁ = n₂)

/-- Concrete initial logical seed `(ζ₀, E₀, preSeed, B₀)` for a `RawOpTrace`. -/
structure SeedData (S₀ : RawState) where
  ζ₀ : Sigs
  E₀ : Env ζ₀
  hE₀ : EnvWF E₀
  preSeed : punitEnv.as ⟶ E₀.as
  B₀ : BindingTable E₀ preSeed
  hAgrees : WorldAgreesC S₀.W S₀.g (fun _ => True)
    (LogicalWorld.mk ζ₀ E₀ hE₀ preSeed B₀ S₀.nodes S₀.srcLevels List.nil .nil false false)
  hPropStable : PropProjMotiveOKStable E₀ preSeed
  hSupportEq : B₀.support = supportOf S₀.g S₀.W B₀.resolve
  hResOcc : ∀ n occ, B₀.resolve n = some occ ↔
    S₀.resOcc n = some occ ∧ ∃ d, S₀.W.decl n = some d ∧ d.Safe
  hCoordDom : ∀ o rc, B₀.coord o = some rc → ∃ n, B₀.resolve n = some o
  hQuotCoord : ∀ o (η : Head ζ₀ .quot),
    (B₀.coord o = some (.quotMk η) → ∃ m dm, S₀.W.decl m = some dm ∧ dm.kind = .Quot "ctor") ∧
    (B₀.coord o = some (.quotLift η) → ∃ m dm, S₀.W.decl m = some dm ∧ dm.kind = .Quot "lift") ∧
    (B₀.coord o = some (.quotInd η) → ∃ m dm, S₀.W.decl m = some dm ∧ dm.kind = .Quot "ind")
  hEqAt : ∀ nEq occEq, S₀.eqAt nEq occEq →
    ∃ ηeq : Head ζ₀ (.inductive Eq.sig),
      B₀.resolve nEq = some occEq ∧ B₀.coord occEq = some (.ind ηeq ⟨0, by decide⟩) ∧
      (E₀.get ηeq).block = Eq.block
  hQuotAt : ∀ nQ occQ nEq occEq, S₀.quotAt nQ occQ nEq occEq →
    ∃ ηq : Head ζ₀ .quot,
      B₀.resolve nQ = some occQ ∧ B₀.coord occQ = some (.quotTy ηq) ∧
      B₀.resolve nEq = some occEq ∧ B₀.coord occEq = some (.ind (E₀.get ηq).eqHead ⟨0, by decide⟩)
  hQuotMkAt : ∀ nMk occMk nQ occQ, S₀.quotMkAt nMk occMk nQ occQ →
    ∃ ηq : Head ζ₀ .quot,
      B₀.resolve nQ = some occQ ∧ B₀.coord occQ = some (.quotTy ηq) ∧
      B₀.resolve nMk = some occMk ∧ B₀.coord occMk = some (.quotMk ηq)

/-- Fresh `punitEnv` seed with empty declarations and arbitrary initial `srcLevels`. -/
def SeedData.ofEmpty {srcLevels : Nat → Option level_ast.Univ} {W : World}
    (hDecl : ∀ n, W.decl n = none)
    (hNode : ∀ e, W.node e = none)
    (hSrc : ∀ l u, W.srcLevel l = some u → srcLevels l.val = some u)
    (hLvl : ∀ l u, W.level l = some u → RawUnivEval srcLevels l u)
    (hKnown : W.known = emptyKnown) :
    SeedData (RawState.empty srcLevels W) where
  ζ₀ := punitSigs
  E₀ := punitEnv
  hE₀ := punitEnv_wf
  preSeed := .refl
  B₀ := emptyBinding
  hAgrees := initWorld_worldAgreesC srcLevels hDecl hNode hSrc hLvl hKnown
  hPropStable := propProjMotiveOKStable_punit
  hSupportEq := by funext sp; simp [emptyBinding, supportOf, RawState.empty, emptyGen]
  hResOcc := fun n occ => by simp [emptyBinding, RawState.empty]
  hCoordDom := fun o rc h => by cases h
  hQuotCoord := fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  hEqAt := fun _ _ h => h.elim
  hQuotAt := fun _ _ _ _ h => h.elim
  hQuotMkAt := fun _ _ _ _ h => h.elim

/-- Structurally restricted seed `(ζ₀', E₀', preSeed', ι₀, B₀')` agreeing with `Keep` on the seed
(specializing to `E₀' = E₀ = punitEnv` on fresh runs, or dropping unrelated seed modules for
writer slices over loaded bases). -/
structure RestrictedSeed {S₀ : RawState} (seed : SeedData S₀) (Keep : Occurrence → Bool) where
  ζ₀' : Sigs
  E₀' : Env ζ₀'
  hE₀' : EnvWF E₀'
  preSeed' : punitEnv.as ⟶ E₀'.as
  ι₀ : SigsEmb ζ₀' seed.ζ₀
  B₀' : BindingTable E₀' preSeed'
  hSub₀ : EnvSub E₀' seed.E₀ ι₀
  hBMap₀ : BindingTableMap B₀' seed.B₀ ι₀.toHeadRen
  hAgrees' : WorldAgreesC (maskWorld S₀.W (dropOfKeep S₀.resOcc Keep)) S₀.g (fun _ => True)
    (LogicalWorld.mk ζ₀' E₀' hE₀' preSeed' B₀' S₀.nodes S₀.srcLevels List.nil .nil false false)
  hPropStable' : PropProjMotiveOKStable E₀' preSeed'
  hSupportEq' : B₀'.support =
    supportOf S₀.g (maskWorld S₀.W (dropOfKeep S₀.resOcc Keep)) B₀'.resolve
  hResKeep : ∀ n occ, B₀'.resolve n = some occ ↔ seed.B₀.resolve n = some occ ∧ Keep occ = true
  hCoordMap : ∀ occ rc', B₀'.coord occ = some rc' →
    seed.B₀.coord occ = some (roleCoordMapHead ι₀.toHeadRen rc')
  hCoordDom' : ∀ o rc', B₀'.coord o = some rc' → ∃ n, B₀'.resolve n = some o
  hDecorInj : ∀ {ι : IndSig} (η' : Head ζ₀' (.inductive ι))
    (dec : IndBlockDecor seed.E₀ (ι₀.toHeadRen.apply η')),
    seed.B₀.indDecor (ι₀.toHeadRen.apply η') = some dec →
    ∃ dec' : IndBlockDecor E₀' η', B₀'.indDecor η' = some dec' ∧
      dec = indBlockDecorMapHead ι₀.toHeadRen dec'
  hEqAt' : ∀ nEq occEq, S₀.eqAt nEq occEq → Keep occEq = true →
    ∃ ηeq' : Head ζ₀' (.inductive Eq.sig),
      B₀'.resolve nEq = some occEq ∧ B₀'.coord occEq = some (.ind ηeq' ⟨0, by decide⟩) ∧
      (E₀'.get ηeq').block = Eq.block
  hQuotAt' : ∀ nQ occQ nEq occEq, S₀.quotAt nQ occQ nEq occEq → Keep occQ = true →
    ∃ ηq' : Head ζ₀' .quot,
      B₀'.resolve nQ = some occQ ∧ B₀'.coord occQ = some (.quotTy ηq') ∧
      B₀'.resolve nEq = some occEq ∧ B₀'.coord occEq = some (.ind (E₀'.get ηq').eqHead ⟨0, by decide⟩)
  hQuotMkAt' : ∀ nMk occMk nQ occQ, S₀.quotMkAt nMk occMk nQ occQ → Keep occMk = true →
    ∃ ηq' : Head ζ₀' .quot,
      B₀'.resolve nQ = some occQ ∧ B₀'.coord occQ = some (.quotTy ηq') ∧
      B₀'.resolve nMk = some occMk ∧ B₀'.coord occMk = some (.quotMk ηq')

/-- Trivial restricted seed for fresh `punitEnv` runs (`E₀' = E₀ = punitEnv`). -/
def RestrictedSeed.ofEmpty {srcLevels : Nat → Option level_ast.Univ} {W : World}
    (hDecl : ∀ n, W.decl n = none)
    (hNode : ∀ e, W.node e = none)
    (hSrc : ∀ l u, W.srcLevel l = some u → srcLevels l.val = some u)
    (hLvl : ∀ l u, W.level l = some u → RawUnivEval srcLevels l u)
    (hKnown : W.known = emptyKnown)
    (Keep : Occurrence → Bool) :
    RestrictedSeed (SeedData.ofEmpty hDecl hNode hSrc hLvl hKnown) Keep where
  ζ₀' := punitSigs
  E₀' := punitEnv
  hE₀' := punitEnv_wf
  preSeed' := .refl
  ι₀ := .keep .nil
  B₀' := emptyBinding
  hSub₀ := .keep .nil (by simp [punit_block_mapHead, entryMapHead])
  hBMap₀ := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro _ _ _ h _; cases h
    · intro _ _ _ h; cases h
    · intro _ _ _ h _; cases h
  hAgrees' :=
    initWorld_worldAgreesC srcLevels
      (fun n => by simp only [maskWorld]; split <;> [rfl; exact hDecl n])
      hNode hSrc hLvl hKnown
  hPropStable' := propProjMotiveOKStable_punit
  hSupportEq' := by funext sp; simp [emptyBinding, supportOf, RawState.empty, emptyGen]
  hResKeep := fun _ _ => by simp [SeedData.ofEmpty, emptyBinding]
  hCoordMap := fun _ _ h => by cases h
  hCoordDom' := fun _ _ h => by cases h
  hDecorInj := fun _ _ h => by cases h
  hEqAt' := fun _ _ h _ => h.elim
  hQuotAt' := fun _ _ _ _ h _ => h.elim
  hQuotMkAt' := fun _ _ _ _ h _ => h.elim

/-- **Unfiltered operational trace (`RawOpTrace`):** a settled sequence of kernel admission steps
starting from `S₀ : RawState`, with:
- arbitrary safe axioms (NO `ClassicalAxiomOK` requirement — handles `sorryAx` and arbitrary
  unmodeled user axioms),
- safe definitions and pre-erasure theorems / opaques (retaining pre-erasure submitted value `val`
  and `thm` flag together with their `Derives` checking certificates; authorized `Nat` ops carry
  a non-circular `Derives (S₂.W.withoutAuth nNew)` conversion certificate strengthened via
  `derives_strengthen_cond`, and `String.ofList` carries its pure syntactic `Pi` shape),
- safe `Quot` type-former steps (appending `.quot ηEq` via `S₁.eqAt`) and role-only
  `Quot.{mk,lift,ind}` steps (keeping `E` unchanged, via `S₁.quotAt`/`S₁.quotMkAt`),
- safe ordinary and nested inductive blocks (carrying real `Derives` certificates + open-frame
  `IndOpenCert`s strengthened via `stage1_strengthen_infer_full_cond`, with NO `S_drop` /
  `WorldSubClosed` / `SetSupported` / `NestedSupported₀` premises), and
- flagged (`unsafe_` or `partial`) / physical-only steps (adding no logical entry). -/
inductive RawOpTrace : RawState → RawState → Type 1 where
  | nil (S : RawState) : RawOpTrace S S
  | snocAxiom {S₀ S₁ S₂ : RawState}
      (prev : RawOpTrace S₀ S₁)
      (nNew : U32) (dNew : DeclInfo) (occNew : Occurrence)
      (hndNew : dNew.params.Nodup) (hSafe : dNew.Safe) (hKind : dNew.kind = .Axiom)
      (hDeclNew : S₂.W.decl nNew = some dNew) (hResNew : S₂.resOcc nNew = some occNew)
      (hMono : RawStepMono S₁ S₂ (· = nNew))
      (hMeta : RawMetaPreserved S₁ S₂)
      (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
        S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
        S₂.g.resolve `Bool.true ≠ some nNew ∧ S₂.g.resolve `Bool.false ≠ some nNew ∧
        S₂.g.resolve `String.ofList ≠ some nNew)
      (Δ : Ctx) (hnl : NoLocals Δ) (huns : Δ.unsafe_ = false) (hΔps : Δ.params = dNew.params)
      (τ : CVal) (u : Lvl)
      (hInf : Derives S₁.W Δ (.infer .full CEnv.empty dNew.ty τ))
      (hWhnf : Derives S₁.W Δ (.whnf τ (.sort u))) :
      RawOpTrace S₀ S₂
  | snocOpaque {S₀ S₁ S₂ : RawState}
      (prev : RawOpTrace S₀ S₁)
      (nNew : U32) (dNew : DeclInfo) (occNew : Occurrence)
      (val : U32) (thm : Bool)
      (hndNew : dNew.params.Nodup) (hSafe : dNew.Safe) (hKind : dNew.kind = .Opaque)
      (hDeclNew : S₂.W.decl nNew = some dNew) (hResNew : S₂.resOcc nNew = some occNew)
      (hMono : RawStepMono S₁ S₂ (· = nNew))
      (hMeta : RawMetaPreserved S₁ S₂)
      (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
        S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
        S₂.g.resolve `Bool.true ≠ some nNew ∧ S₂.g.resolve `Bool.false ≠ some nNew ∧
        S₂.g.resolve `String.ofList ≠ some nNew)
      (Δ : Ctx) (hnl : NoLocals Δ) (huns : Δ.unsafe_ = false) (hΔps : Δ.params = dNew.params)
      (τ : CVal) (u : Lvl)
      (hInf : Derives S₁.W Δ (.infer .full CEnv.empty dNew.ty τ))
      (hWhnf : Derives S₁.W Δ (.whnf τ (.sort u)))
      (hthm : thm = true → u = .zero)
      (hCheck : Derives S₁.W Δ (.checkValue true CEnv.empty val dNew.ty)) :
      RawOpTrace S₀ S₂
  | snocDef {S₀ S₁ S₂ : RawState}
      (prev : RawOpTrace S₀ S₁)
      (nNew : U32) (dNew : DeclInfo) (occNew : Occurrence)
      (val : U32) (hints : env.Hints)
      (hndNew : dNew.params.Nodup) (hSafe : dNew.Safe) (hKind : dNew.kind = .Definition val hints)
      (hDeclNew : S₂.W.decl nNew = some dNew) (hResNew : S₂.resOcc nNew = some occNew)
      (hMono : RawStepMono S₁ S₂ (· = nNew))
      (hMeta : RawMetaPreserved S₁ S₂)
      (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
        S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
        S₂.g.resolve `Bool.true ≠ some nNew ∧ S₂.g.resolve `Bool.false ≠ some nNew)
      (Δ : Ctx) (hnl : NoLocals Δ) (huns : Δ.unsafe_ = false) (hΔps : Δ.params = dNew.params)
      (τ : CVal) (u : Lvl)
      (hInf : Derives S₁.W Δ (.infer .full CEnv.empty dNew.ty τ))
      (hWhnf : Derives S₁.W Δ (.whnf τ (.sort u)))
      (hCheck : Derives S₁.W Δ (.checkValue true CEnv.empty val dNew.ty))
      (hStrOfList : S₂.g.resolve `String.ofList = some nNew →
        ∃ (nStr : U32) (dStr : DeclInfo) (dom cod : U32) (us : expr_ast.universe_args.UniverseArgs),
          S₁.W.decl nStr = some dStr ∧ dStr.Safe ∧ dStr.params = List.nil ∧ dNew.params = List.nil ∧
          S₂.g.resolve `String = some nStr ∧
          S₁.nodes dNew.ty.val = some (.Pi dom cod) ∧
          S₁.nodes cod.val = some (.Const nStr us) ∧
          UniverseArgs.toList us = List.nil)
      (hNatAuth : S₂.W.authorized nNew →
        ∃ op, S₂.W.natOp nNew = some op ∧
          dNew.params = List.nil ∧
          (∃ (dom₁ cod₁ dom₂ cod₂ nNat nRet : U32) (dNat dRet : DeclInfo)
             (us₁ us₂ us₃ : expr_ast.universe_args.UniverseArgs),
             S₁.W.decl nNat = some dNat ∧ dNat.Safe ∧ dNat.params = List.nil ∧
             S₁.W.decl nRet = some dRet ∧ dRet.Safe ∧ dRet.params = List.nil ∧
             S₂.g.resolve `Nat = some nNat ∧
             (if natOpReturnsBool op then S₂.g.resolve `Bool = some nRet else nRet = nNat) ∧
             S₁.nodes dNew.ty.val = some (.Pi dom₁ cod₁) ∧
             S₁.nodes dom₁.val = some (.Const nNat us₁) ∧ UniverseArgs.toList us₁ = List.nil ∧
             S₁.nodes cod₁.val = some (.Pi dom₂ cod₂) ∧
             S₁.nodes dom₂.val = some (.Const nNat us₂) ∧ UniverseArgs.toList us₂ = List.nil ∧
             S₁.nodes cod₂.val = some (.Const nRet us₃) ∧ UniverseArgs.toList us₃ = List.nil) ∧
          (∀ x y r, NativeResult S₂.W op x y r →
            ∃ Δn : Ctx, NoLocals Δn ∧ Δn.unsafe_ = false ∧ Δn.params = List.nil ∧
              Derives (S₂.W.withoutAuth nNew) Δn
                (.conv (.neutral (.const nNew List.nil .Definition) (List.cons (.nat x) (List.cons (.nat y) List.nil))) r))) :
      RawOpTrace S₀ S₂
  | snocQuotTy {S₀ S₁ S₂ : RawState}
      (prev : RawOpTrace S₀ S₁)
      (nNew nEq : U32) (dNew : DeclInfo) (occNew occEq : Occurrence)
      (hndNew : dNew.params.Nodup) (hSafe : dNew.Safe) (hKind : dNew.kind = .Quot "type")
      (hDeclNew : S₂.W.decl nNew = some dNew) (hResNew : S₂.resOcc nNew = some occNew)
      (hEqRes : S₁.resOcc nEq = some occEq)
      (hEqDecl : ∃ deq, S₁.W.decl nEq = some deq ∧ deq.Safe)
      (hEqInstalled : S₁.eqAt nEq occEq)
      (hMono : RawStepMono S₁ S₂ (· = nNew))
      (hMeta : S₂.eqAt = S₁.eqAt ∧ S₂.quotMkAt = S₁.quotMkAt ∧
        ∀ nQ oQ nE oE, S₂.quotAt nQ oQ nE oE ↔
          S₁.quotAt nQ oQ nE oE ∨ (nQ = nNew ∧ oQ = occNew ∧ nE = nEq ∧ oE = occEq))
      (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
        S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
        S₂.g.resolve `Bool.true ≠ some nNew ∧ S₂.g.resolve `Bool.false ≠ some nNew ∧
        S₂.g.resolve `String.ofList ≠ some nNew)
      (Δ : Ctx) (hnl : NoLocals Δ) (huns : Δ.unsafe_ = false) (hΔps : Δ.params = dNew.params)
      (τ : CVal) (u : Lvl)
      (hInf : Derives S₁.W Δ (.infer .full CEnv.empty dNew.ty τ))
      (hWhnf : Derives S₁.W Δ (.whnf τ (.sort u)))
      (hHeadTy : ∀ (L₀ : LogicalWorld) (ηeq : Head L₀.ζ (.inductive Eq.sig)),
        L₀.nodes = S₁.nodes → L₀.srcLevels = S₁.srcLevels →
        L₀.B.resolve nEq = some occEq →
        L₀.B.coord occEq = some (.ind ηeq ⟨0, by decide⟩) →
        (L₀.E.get ηeq).block = Eq.block →
        ∀ (ty₀ : Expr L₀.ζ dNew.params.length 0) (lu : Level dNew.params.length),
        ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀ →
        (L₀.E[.nil] ⊢ ty₀ : .sort lu) →
        ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dNew.params.length),
          ∃ H : HeadSpec (L₀.ζ.snoc .quot) ℓ,
            quotHeadSpec (L₀.E.snoc (.quot ηeq)) .here .type ls = some H ∧
            ((L₀.E.snoc (.quot ηeq))[.nil] ⊢ H.type ≡
              (ty₀.map (.step .refl)){fun i : Param dNew.params.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
      RawOpTrace S₀ S₂
  | snocQuotRole {S₀ S₁ S₂ : RawState}
      (prev : RawOpTrace S₀ S₁)
      (nNew nQuot nEq : U32) (dNew : DeclInfo) (occNew occQuot occEq : Occurrence)
      (q : String) (qk : KQuotKind)
      (hqk : (q = "ctor" ∧ qk = .mk) ∨ (q = "lift" ∧ qk = .lift) ∨ (q = "ind" ∧ qk = .ind))
      (hndNew : dNew.params.Nodup) (hSafe : dNew.Safe) (hKind : dNew.kind = .Quot q)
      (hDeclNew : S₂.W.decl nNew = some dNew) (hResNew : S₂.resOcc nNew = some occNew)
      (hQuotRes : S₁.resOcc nQuot = some occQuot)
      (hQuotDecl : ∃ dq, S₁.W.decl nQuot = some dq ∧ dq.kind = .Quot "type" ∧ dq.Safe)
      (hQuotInstalled : S₁.quotAt nQuot occQuot nEq occEq)
      (hMkInstalled : (q = "lift" ∨ q = "ind") → ∃ nMk occMk, S₁.quotMkAt nMk occMk nQuot occQuot)
      (hFreshRole : ∀ m dm, S₁.W.decl m = some dm → dm.kind = .Quot q → False)
      (hMono : RawStepMono S₁ S₂ (· = nNew))
      (hMeta : S₂.eqAt = S₁.eqAt ∧ S₂.quotAt = S₁.quotAt ∧
        (∀ nMk oMk nQ oQ, S₂.quotMkAt nMk oMk nQ oQ ↔
          S₁.quotMkAt nMk oMk nQ oQ ∨ (q = "ctor" ∧ nMk = nNew ∧ oMk = occNew ∧ nQ = nQuot ∧ oQ = occQuot)))
      (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
        S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
        S₂.g.resolve `Bool.true ≠ some nNew ∧ S₂.g.resolve `Bool.false ≠ some nNew ∧
        S₂.g.resolve `String.ofList ≠ some nNew)
      (Δ : Ctx) (hnl : NoLocals Δ) (huns : Δ.unsafe_ = false) (hΔps : Δ.params = dNew.params)
      (τ : CVal) (u : Lvl)
      (hInf : Derives S₁.W Δ (.infer .full CEnv.empty dNew.ty τ))
      (hWhnf : Derives S₁.W Δ (.whnf τ (.sort u)))
      (hHeadTy : ∀ (L₀ : LogicalWorld) (ηq : Head L₀.ζ .quot)
        (ty₀ : Expr L₀.ζ dNew.params.length 0) (lu : Level dNew.params.length),
        L₀.nodes = S₁.nodes → L₀.srcLevels = S₁.srcLevels →
        L₀.B.resolve nQuot = some occQuot →
        L₀.B.coord occQuot = some (.quotTy ηq) →
        L₀.B.resolve nEq = some occEq →
        L₀.B.coord occEq = some (.ind (L₀.E.get ηq).eqHead ⟨0, by decide⟩) →
        ((q = "lift" ∨ q = "ind") → ∀ nMk occMk, S₁.quotMkAt nMk occMk nQuot occQuot →
          L₀.B.resolve nMk = some occMk ∧ L₀.B.coord occMk = some (.quotMk ηq)) →
        ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀ →
        (L₀.E[.nil] ⊢ ty₀ : .sort lu) →
        ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dNew.params.length),
          ∃ H : HeadSpec L₀.ζ ℓ,
            quotHeadSpec L₀.E ηq qk ls = some H ∧
            (L₀.E[.nil] ⊢ H.type ≡
              ty₀{fun i : Param dNew.params.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
      RawOpTrace S₀ S₂
  | snocInductive {S₀ S₁ S₂ : RawState}
      (prev : RawOpTrace S₀ S₁)
      (ι : IndSig)
      (rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι))
      (hNonEmpty : rows ≠ List.nil)
      (hNamesNodup : (rows.map Prod.fst).Nodup)
      (hOccsNodup : (rows.map (fun r => r.2.2.1)).Nodup)
      (hRolesNodup : (rows.map (fun r => r.2.2.2)).Nodup)
      (hRowsSafe : ∀ r ∈ rows, r.2.1.Safe ∧ r.2.1.params.Nodup ∧
        S₂.W.decl r.1 = some r.2.1 ∧ S₂.resOcc r.1 = some r.2.2.1)
      (hCtorKind : ∀ r ∈ rows, ∀ s c, r.2.2.2 = .ctor s c →
        ∃ ind np nf, r.2.1.kind = .Constructor ind np nf)
      (hNotDef : ∀ r ∈ rows, ∀ val hints, r.2.1.kind ≠ .Definition val hints)
      (hNotStrOfList : ∀ r ∈ rows, S₂.g.resolve `String.ofList ≠ some r.1)
      (hBoolBeforeNatCmp : ∀ cname op, S₁.W.ClassIs cname .Definition →
        S₁.W.natOp cname = some op → S₁.W.authorized cname →
        ∀ r ∈ rows, S₂.g.resolve `Bool.true ≠ some r.1 ∧ S₂.g.resolve `Bool.false ≠ some r.1)
      (hMono : RawStepMono S₁ S₂ (fun n => ∃ r ∈ rows, r.1 = n))
      (eqRow : Option (U32 × Occurrence))
      (hMeta : S₂.quotAt = S₁.quotAt ∧ S₂.quotMkAt = S₁.quotMkAt ∧
        ∀ nE oE, S₂.eqAt nE oE ↔ S₁.eqAt nE oE ∨ eqRow = some (nE, oE))
      -- Real `Derives` certificates for type formers and open-frame telescope checks in `S₁.W`
      -- (strengthened via `closedDeclDerives_strengthen_cond` and `stage1_strengthen_infer_full_cond`):
      (hFormerDerives : ∀ r ∈ rows, (∃ s, r.2.2.2 = .ind s) →
        ∃ (Δ : Ctx) (τ : CVal) (u : Lvl),
          NoLocals Δ ∧ Δ.unsafe_ = false ∧ Δ.params = r.2.1.params ∧
          Derives S₁.W Δ (.infer .full CEnv.empty r.2.1.ty τ) ∧
          Derives S₁.W Δ (.whnf τ (.sort u)))
      (openCerts : List (IndOpenCert S₁.W))
      -- Pure abstract-world inductive block builder (ZERO `S_drop`, ZERO `WorldSubClosed`,
      -- ZERO `maskWorld` — consumes the strengthened `FormerDenoted` and `IndOpenCertSound`
      -- outputs produced by `closedDeclDerives_strengthen_cond` and
      -- `stage1_strengthen_infer_full_cond` inside `footprint_structural_restriction`;
      -- former rows' `RowReadsAsC` `ExprDenotes`/`ExprProjTeleOK`/typing are assembled directly
      -- inside `step_snocInductive` from the lifted `FormerDenoted` outputs):
      (hBuild : ∀ (W₁_cur W₂_cur : World) (L₀ : LogicalWorld),
        WorldAgreesC W₁_cur S₁.g (fun _ => True) L₀ →
        PropProjMotiveOKStable L₀.E L₀.pre →
        L₀.nodes = S₁.nodes → L₀.srcLevels = S₁.srcLevels →
        (∀ r ∈ rows, W₂_cur.decl r.1 = some r.2.1) →
        (∀ n d, W₁_cur.decl n = some d → W₂_cur.decl n = some d) →
        (∀ n d, W₂_cur.decl n = some d → ¬ (∃ r ∈ rows, r.1 = n) → W₁_cur.decl n = some d) →
        (∀ r (hr : r ∈ rows), (∃ s, r.2.2.2 = .ind s) →
          FormerDenoted L₀ r.2.1 (hRowsSafe r hr).2.1) →
        (∃ S_d : U32 → Bool, ∀ c ∈ openCerts, IndOpenCertSound W₁_cur S_d L₀ c) →
        PSigma fun (I : Inductive L₀.ζ ι) =>
        PSigma fun (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here) =>
          InductiveBlockWF L₀.E I ∧
          PropProjMotiveOKMapStable (L₀.E.snoc (.inductive I)) L₀.pre.step .here ∧
          (∀ nE oE, eqRow = some (nE, oE) →
            ∃ (hSig : ι = Eq.sig) (dE : DeclInfo),
              (nE, dE, oE, .ind ⟨0, by rw [hSig]; decide⟩) ∈ rows ∧
              hSig ▸ I = Eq.block) ∧
          ∀ (hRoleInj : ∀ o₁ o₂ role, lookupNewRole rows o₁ = some role →
              lookupNewRole rows o₂ = some role → o₁ = o₂)
            (hBlock : InductiveBlockWF L₀.E I),
            let B₁ := extendBindingSnocInd L₀.B I dec S₂.g W₂_cur rows hRoleInj
            let L₁ := LogicalWorld.mk _ (L₀.E.snoc (.inductive I)) (.snoc L₀.hE (.inductive hBlock))
              L₀.pre.step B₁ S₂.nodes S₂.srcLevels List.nil List.nodup_nil false false
            IndFormerRowPost (S₂ := S₂) W₂_cur L₀ rows hRowsSafe I dec hRoleInj hBlock ∧
            (∀ r ∈ rows, (∀ s, r.2.2.2 ≠ .ind s) → RowReadsAsC L₁ r.2.1 r.2.2.1) ∧
            ((∀ n d, S₂.g.resolve `Nat = some n → (∃ r ∈ rows, r.1 = n) →
              W₂_cur.decl n = some d → d.Safe →
              ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
                (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                  litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧
                  ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT))) ∧
             (∀ n d, S₂.g.resolve `Nat.zero = some n → (∃ r ∈ rows, r.1 = n) →
              W₂_cur.decl n = some d → d.Safe →
              ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) ∧
             (∀ n d, S₂.g.resolve `Nat.succ = some n → (∃ r ∈ rows, r.1 = n) →
              W₂_cur.decl n = some d → d.Safe →
              ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) ∧
             (∀ n d, S₂.g.resolve `Bool = some n → (∃ r ∈ rows, r.1 = n) →
              W₂_cur.decl n = some d → d.Safe →
              ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
                litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
                litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
                ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧
                ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT)))) :
      RawOpTrace S₀ S₂
  | snocFlagged {S₀ S₁ S₂ : RawState}
      (prev : RawOpTrace S₀ S₁)
      (newNames : U32 → Prop)
      (hFlagged : ∀ n d, newNames n → S₂.W.decl n = some d → ¬ d.Safe)
      (hNoNewRes : ∀ n, S₂.resOcc n = S₁.resOcc n)
      (hMono : RawStepMono S₁ S₂ newNames)
      (hMeta : RawMetaPreserved S₁ S₂) :
      RawOpTrace S₀ S₂

/-- World-level pre-erasure closure of all kept declarations already present in `S`:
every kept name's `CRowEdge` neighbors, type/value/recursor-RHS terms (closed), and
`KnownClean`/`StringKnownClean` triggers when needed. -/
def StatePreErasureClosed (S : RawState) (Keep : Occurrence → Bool) : Prop :=
  let S_drop := dropOfKeep S.resOcc Keep
  (∀ n d, S.W.decl n = some d → S_drop n = false →
    (∀ m, CRowEdge S.W n m → S_drop m = false) ∧
    (∀ m, CTermNames S.W.node d.ty m → S_drop m = false) ∧
    (∀ k, CTermFrees S.W.node d.ty k → False) ∧
    (CTermHasStr S.W.node d.ty → StringKnownClean S.W S_drop) ∧
    (∀ v hints, d.kind = .Definition v hints →
      (∀ m, CTermNames S.W.node v m → S_drop m = false) ∧
      (∀ k, CTermFrees S.W.node v k → False) ∧
      (CTermHasStr S.W.node v → StringKnownClean S.W S_drop)) ∧
    (∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
      ∀ r ∈ rules.val,
        (∀ m, CTermNames S.W.node r.rhs m → S_drop m = false) ∧
        (∀ k', CTermFrees S.W.node r.rhs k' → False) ∧
        (CTermHasStr S.W.node r.rhs → StringKnownClean S.W S_drop)))

/-- **Pre-erasure closure `PreErasureClosed tr Keep`**:
enforces pre-erasure syntactic + `CRowEdge` closure, atomic inductive-block closure (with
predecessor-world checks for formers/openCerts and post-block checks for constructors/recursors
so constructors like `Bool.false : Bool` may reference their own block's kept names),
bidirectional atomic 4-row `Quot` package closure (`Keep occNew = Keep occQuot`, plus companion
`Eq`), and usage-conditional `KnownClean` / `StringKnownClean` + authorized native arithmetic
closure at every kept step of `tr`. -/
def PreErasureClosed {S₀ : RawState} : {S₁ : RawState} → RawOpTrace S₀ S₁ → (Occurrence → Bool) → Prop
  | _, .nil _, Keep => StatePreErasureClosed S₀ Keep
  | _, @RawOpTrace.snocAxiom _ S₁ _ prev _ dNew occNew .., Keep =>
    PreErasureClosed prev Keep ∧
    StatePreErasureClosed S₁ Keep ∧
    (Keep occNew = true →
      let S_drop := dropOfKeep S₁.resOcc Keep
      CleanTerm (maskWorld S₁.W S_drop) S_drop (fun _ => False) dNew.ty ∧
      (KnownClean (maskWorld S₁.W S_drop) S_drop ∨
        (CleanNoNatWorld S₁.W S_drop ∧ NoNatTerm S₁.W dNew.ty)))
  | _, @RawOpTrace.snocOpaque _ S₁ _ prev _ dNew occNew val .., Keep =>
    PreErasureClosed prev Keep ∧
    StatePreErasureClosed S₁ Keep ∧
    (Keep occNew = true →
      let S_drop := dropOfKeep S₁.resOcc Keep
      CleanTerm (maskWorld S₁.W S_drop) S_drop (fun _ => False) dNew.ty ∧
      CleanTerm (maskWorld S₁.W S_drop) S_drop (fun _ => False) val ∧
      (KnownClean (maskWorld S₁.W S_drop) S_drop ∨
        (CleanNoNatWorld S₁.W S_drop ∧ NoNatTerm S₁.W dNew.ty ∧ NoNatTerm S₁.W val)))
  | _, @RawOpTrace.snocDef _ S₁ S₂ prev nNew dNew occNew val .., Keep =>
    PreErasureClosed prev Keep ∧
    StatePreErasureClosed S₁ Keep ∧
    StatePreErasureClosed S₂ Keep ∧
    (Keep occNew = true →
      let S_drop := dropOfKeep S₁.resOcc Keep
      CleanTerm (maskWorld S₁.W S_drop) S_drop (fun _ => False) dNew.ty ∧
      CleanTerm (maskWorld S₁.W S_drop) S_drop (fun _ => False) val ∧
      (S₂.W.authorized nNew → KnownClean (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)) (dropOfKeep S₂.resOcc Keep)) ∧
      (KnownClean (maskWorld S₁.W S_drop) S_drop ∨
        (CleanNoNatWorld S₁.W S_drop ∧ NoNatTerm S₁.W dNew.ty ∧ NoNatTerm S₁.W val)))
  | _, @RawOpTrace.snocQuotTy _ S₁ _ prev _ _ dNew occNew occEq .., Keep =>
    PreErasureClosed prev Keep ∧
    StatePreErasureClosed S₁ Keep ∧
    (Keep occNew = true →
      let S_drop := dropOfKeep S₁.resOcc Keep
      Keep occEq = true ∧
      CleanTerm (maskWorld S₁.W S_drop) S_drop (fun _ => False) dNew.ty ∧
      (KnownClean (maskWorld S₁.W S_drop) S_drop ∨
        (CleanNoNatWorld S₁.W S_drop ∧ NoNatTerm S₁.W dNew.ty)))
  | _, @RawOpTrace.snocQuotRole _ S₁ _ prev _ nQuot _ dNew occNew occQuot occEq q .., Keep =>
    PreErasureClosed prev Keep ∧
    StatePreErasureClosed S₁ Keep ∧
    Keep occNew = Keep occQuot ∧
    (Keep occNew = true →
      let S_drop := dropOfKeep S₁.resOcc Keep
      Keep occEq = true ∧
      ((q = "lift" ∨ q = "ind") → ∀ nMk occMk, S₁.quotMkAt nMk occMk nQuot occQuot → Keep occMk = true) ∧
      CleanTerm (maskWorld S₁.W S_drop) S_drop (fun _ => False) dNew.ty ∧
      (KnownClean (maskWorld S₁.W S_drop) S_drop ∨
        (CleanNoNatWorld S₁.W S_drop ∧ NoNatTerm S₁.W dNew.ty)))
  | _, @RawOpTrace.snocInductive _ S₁ S₂ prev _ rows _ _ _ _ _ _ _ _ _ _ _ _ _ openCerts .., Keep =>
    PreErasureClosed prev Keep ∧
    StatePreErasureClosed S₁ Keep ∧
    StatePreErasureClosed S₂ Keep ∧
    (∀ r₁ ∈ rows, ∀ r₂ ∈ rows, Keep r₁.2.2.1 = Keep r₂.2.2.1) ∧
    (∀ r₀ ∈ rows, Keep r₀.2.2.1 = true →
      let S_drop₁ := dropOfKeep S₁.resOcc Keep
      -- Type formers checked in predecessor world `S₁.W` under `S_drop₁`:
      (∀ r ∈ rows, (∃ s, r.2.2.2 = .ind s) →
        CleanTerm (maskWorld S₁.W S_drop₁) S_drop₁ (fun _ => False) r.2.1.ty ∧
        (KnownClean (maskWorld S₁.W S_drop₁) S_drop₁ ∨
          (CleanNoNatWorld S₁.W S_drop₁ ∧ NoNatTerm S₁.W r.2.1.ty))) ∧
      -- Open-frame inductive certificates checked in `S₁.W` under `S_drop₁`:
      (∀ c ∈ openCerts, IndOpenCertClean (maskWorld S₁.W S_drop₁) S_drop₁ c))
  | _, .snocFlagged prev .., Keep =>
    PreErasureClosed prev Keep

/-- Records every declaration in `tr` that carried a pre-erasure submitted value `val`
(i.e. `snocDef` or `snocOpaque`, including theorems whose body is erased from `DeclInfo`). -/
def TraceHasPreBody {S₀ : RawState} : {S₁ : RawState} → RawOpTrace S₀ S₁ → U32 → DeclInfo → U32 → Prop
  | _, .nil _, _, _, _ => False
  | _, .snocAxiom prev .., n, d, v => TraceHasPreBody prev n d v
  | _, @RawOpTrace.snocOpaque _ _ _ prev nNew dNew _ val .., n, d, v =>
    (n = nNew ∧ d = dNew ∧ v = val) ∨ TraceHasPreBody prev n d v
  | _, @RawOpTrace.snocDef _ _ _ prev nNew dNew _ val .., n, d, v =>
    (n = nNew ∧ d = dNew ∧ v = val) ∨ TraceHasPreBody prev n d v
  | _, .snocQuotTy prev .., n, d, v => TraceHasPreBody prev n d v
  | _, .snocQuotRole prev .., n, d, v => TraceHasPreBody prev n d v
  | _, .snocInductive prev .., n, d, v => TraceHasPreBody prev n d v
  | _, .snocFlagged prev .., n, d, v => TraceHasPreBody prev n d v

/-- Exact declaring-step cut predicate: `TraceHasPreBodyAt tr S_pre n d val` holds iff `tr`
contains a `snocOpaque` or `snocDef` step declaring `(n, d, val)` whose immediate predecessor
state in `tr` is literally `S_pre`. -/
def TraceHasPreBodyAt {S₀ : RawState} :
    {S₁ : RawState} → RawOpTrace S₀ S₁ → RawState → U32 → DeclInfo → U32 → Prop
  | _, .nil _, _, _, _, _ => False
  | _, .snocAxiom prev .., S_pre, n, d, v => TraceHasPreBodyAt prev S_pre n d v
  | _, @RawOpTrace.snocOpaque _ S₁ _ prev nNew dNew _ val .., S_pre, n, d, v =>
    (S_pre = S₁ ∧ n = nNew ∧ d = dNew ∧ v = val) ∨ TraceHasPreBodyAt prev S_pre n d v
  | _, @RawOpTrace.snocDef _ S₁ _ prev nNew dNew _ val .., S_pre, n, d, v =>
    (S_pre = S₁ ∧ n = nNew ∧ d = dNew ∧ v = val) ∨ TraceHasPreBodyAt prev S_pre n d v
  | _, .snocQuotTy prev .., S_pre, n, d, v => TraceHasPreBodyAt prev S_pre n d v
  | _, .snocQuotRole prev .., S_pre, n, d, v => TraceHasPreBodyAt prev S_pre n d v
  | _, .snocInductive prev .., S_pre, n, d, v => TraceHasPreBodyAt prev S_pre n d v
  | _, .snocFlagged prev .., S_pre, n, d, v => TraceHasPreBodyAt prev S_pre n d v

/-- Records every `snocQuotRole` step in `tr` tying `(nRole, occRole)` with role `qRole`
(`"ctor"`, `"lift"`, `"ind"`) to its quotient type `(nQ, occQ)`. -/
def TraceHasQuotRole {S₀ : RawState} :
    {S₁ : RawState} → RawOpTrace S₀ S₁ → U32 → Occurrence → U32 → Occurrence → String → Prop
  | _, .nil _, _, _, _, _, _ => False
  | _, .snocAxiom prev .., nR, oR, nQ, oQ, qR => TraceHasQuotRole prev nR oR nQ oQ qR
  | _, .snocOpaque prev .., nR, oR, nQ, oQ, qR => TraceHasQuotRole prev nR oR nQ oQ qR
  | _, .snocDef prev .., nR, oR, nQ, oQ, qR => TraceHasQuotRole prev nR oR nQ oQ qR
  | _, .snocQuotTy prev .., nR, oR, nQ, oQ, qR => TraceHasQuotRole prev nR oR nQ oQ qR
  | _, @RawOpTrace.snocQuotRole _ _ _ prev nNew nQNew _ _ occNew occQNew _ qRole .., nR, oR, nQ, oQ, qR =>
    (nR = nNew ∧ oR = occNew ∧ nQ = nQNew ∧ oQ = occQNew ∧ qR = qRole) ∨
      TraceHasQuotRole prev nR oR nQ oQ qR
  | _, .snocInductive prev .., nR, oR, nQ, oQ, qR => TraceHasQuotRole prev nR oR nQ oQ qR
  | _, .snocFlagged prev .., nR, oR, nQ, oQ, qR => TraceHasQuotRole prev nR oR nQ oQ qR

/-- Declaring-predecessor body typing & forward transport witness for a kept safe `Definition`
or `Opaque`/`Theorem` `n` with pre-erasure body `val`, tied to the actual declaring
`snocDef`/`snocOpaque` cut `S_pre` in `tr` (`TraceHasPreBodyAt tr S_pre n d val`), and linked
to the final worlds `(E, B, E', B', ι)` and final expressions `(T', v')` by freshness at `S_pre`,
prefix extensions `(pFull, pRest)` commuting with `ι_pre → ι`, literal equalities
`T' = T'_pre.map pRest.sigs` and `v' = v'_pre.map pRest.sigs`, and `Defeq` comparison to
arbitrary alternative full-world `ExprDenotes` readings at `S_pre`. -/
def PreBodyAtPred {S₀ S_fin : RawState} {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'}
    {pre : punitEnv.as ⟶ E.as} {pre' : punitEnv.as ⟶ E'.as}
    (tr : RawOpTrace S₀ S_fin) (ι : SigsEmb ζ' ζ) (B : BindingTable E pre) (B' : BindingTable E' pre')
    (n : U32) (d : DeclInfo) (val : U32) (hnd : d.params.Nodup) (u : Level d.params.length)
    (T' v' : Expr ζ' d.params.length 0) : Prop :=
  ∃ (S_pre : RawState) (ζ_pre : Sigs) (E_pre : Env ζ_pre) (_hE_pre : EnvWF E_pre)
    (pre_p : punitEnv.as ⟶ E_pre.as) (B_pre : BindingTable E_pre pre_p)
    (ζ'_pre : Sigs) (E'_pre : Env ζ'_pre) (_hE'_pre : EnvWF E'_pre)
    (pre'_p : punitEnv.as ⟶ E'_pre.as) (ι_pre : SigsEmb ζ'_pre ζ_pre)
    (B'_pre : BindingTable E'_pre pre'_p)
    (pFull : E_pre.as ⟶ E.as) (pRest : E'_pre.as ⟶ E'.as)
    (T'_pre v'_pre : Expr ζ'_pre d.params.length 0),
    TraceHasPreBodyAt tr S_pre n d val ∧
    S_pre.W.decl n = none ∧
    B_pre.resolve n = none ∧
    B'_pre.resolve n = none ∧
    (∀ e nd, S_pre.nodes e = some nd → S_fin.nodes e = some nd) ∧
    (∀ l lv, S_pre.srcLevels l = some lv → S_fin.srcLevels l = some lv) ∧
    EnvSub E'_pre E_pre ι_pre ∧
    BindingTableExtends B_pre B pFull ∧
    BindingTableExtends B'_pre B' pRest ∧
    (∀ {sig : Sig} (η : Head ζ'_pre sig),
      ι.toHeadRen.apply (η.map pRest.sigs) = (ι_pre.toHeadRen.apply η).map pFull.sigs) ∧
    T' = T'_pre.map pRest.sigs ∧
    v' = v'_pre.map pRest.sigs ∧
    ExprDenotes E'_pre .all B'_pre S_pre.nodes S_pre.srcLevels d.params hnd .nil (fun _ => none) d.ty T'_pre ∧
    ExprDenotes E'_pre .all B'_pre S_pre.nodes S_pre.srcLevels d.params hnd .nil (fun _ => none) val v'_pre ∧
    (E'_pre[.nil] ⊢ T'_pre : .sort u) ∧
    (E'_pre[.nil] ⊢ v'_pre : T'_pre) ∧
    ExprDenotes E_pre .all B_pre S_pre.nodes S_pre.srcLevels d.params hnd .nil (fun _ => none) d.ty
      (T'_pre.mapHead ι_pre.toHeadRen) ∧
    ExprDenotes E_pre .all B_pre S_pre.nodes S_pre.srcLevels d.params hnd .nil (fun _ => none) val
      (v'_pre.mapHead ι_pre.toHeadRen) ∧
    (E_pre[.nil] ⊢ v'_pre.mapHead ι_pre.toHeadRen : T'_pre.mapHead ι_pre.toHeadRen) ∧
    (∀ T_alt : Expr ζ_pre d.params.length 0,
      ExprDenotes E_pre .all B_pre S_pre.nodes S_pre.srcLevels d.params hnd .nil (fun _ => none) d.ty T_alt →
      E_pre[.nil] ⊢ T'_pre.mapHead ι_pre.toHeadRen ≡ T_alt : .sort u) ∧
    (∀ v_alt : Expr ζ_pre d.params.length 0,
      ExprDenotes E_pre .all B_pre S_pre.nodes S_pre.srcLevels d.params hnd .nil (fun _ => none) val v_alt →
      E_pre[.nil] ⊢ v'_pre.mapHead ι_pre.toHeadRen ≡ v_alt : T'_pre.mapHead ι_pre.toHeadRen)

/-- Concrete result bundle returned by Theorem II.A (`footprint_structural_restriction`),
exposing the jointly realized `(E, pre, B)` and restricted `(E', pre', ι, B')` directly to
Theorem II.B and M4 artifact soundness. -/
structure FootprintRestriction {S₀ S₁ : RawState} (seed : SeedData S₀)
    (Keep : Occurrence → Bool) (seed' : RestrictedSeed seed Keep)
    (tr : RawOpTrace S₀ S₁) where
  ζ : Sigs
  E : Env ζ
  hE : EnvWF E
  pre : seed.E₀.as ⟶ E.as
  B : BindingTable E (seed.preSeed.trans pre)
  ζ' : Sigs
  E' : Env ζ'
  hE' : EnvWF E'
  pre' : seed'.E₀'.as ⟶ E'.as
  ι : SigsEmb ζ' ζ
  B' : BindingTable E' (seed'.preSeed'.trans pre')
  hSub : EnvSub E' E ι
  hEmbExt : ∀ {sig : Sig} (η₀' : Head seed'.ζ₀' sig),
    ι.toHeadRen.apply (η₀'.map pre'.sigs) = (seed'.ι₀.toHeadRen.apply η₀').map pre.sigs
  hBMap : BindingTableMap B' B ι.toHeadRen
  hAgrees : WorldAgreesC S₁.W S₁.g (fun _ => True)
    (LogicalWorld.mk ζ E hE (seed.preSeed.trans pre) B S₁.nodes S₁.srcLevels List.nil .nil false false)
  hAgrees' : WorldAgreesC (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)) S₁.g (fun _ => True)
    (LogicalWorld.mk ζ' E' hE' (seed'.preSeed'.trans pre') B' S₁.nodes S₁.srcLevels List.nil .nil false false)
  hPropStable : PropProjMotiveOKStable E (seed.preSeed.trans pre)
  hPropStable' : PropProjMotiveOKStable E' (seed'.preSeed'.trans pre')
  hSupportEq : B.support = supportOf S₁.g S₁.W B.resolve
  hSupportEq' : B'.support =
    supportOf S₁.g (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)) B'.resolve
  hResOcc : ∀ n occ, B.resolve n = some occ ↔
    S₁.resOcc n = some occ ∧ ∃ d, S₁.W.decl n = some d ∧ d.Safe
  hResKeep : ∀ n occ, B'.resolve n = some occ ↔ B.resolve n = some occ ∧ Keep occ = true
  hCoordMap : ∀ occ rc', B'.coord occ = some rc' →
    B.coord occ = some (roleCoordMapHead ι.toHeadRen rc')
  hCoordDom : ∀ o rc, B.coord o = some rc → ∃ n, B.resolve n = some o
  hCoordDom' : ∀ o rc', B'.coord o = some rc' → ∃ n, B'.resolve n = some o
  hQuotCoord : ∀ o (η : Head ζ .quot),
    (B.coord o = some (.quotMk η) → ∃ m dm, S₁.W.decl m = some dm ∧ dm.kind = .Quot "ctor") ∧
    (B.coord o = some (.quotLift η) → ∃ m dm, S₁.W.decl m = some dm ∧ dm.kind = .Quot "lift") ∧
    (B.coord o = some (.quotInd η) → ∃ m dm, S₁.W.decl m = some dm ∧ dm.kind = .Quot "ind")
  hEqAt : ∀ nEq occEq, S₁.eqAt nEq occEq →
    ∃ ηeq : Head ζ (.inductive Eq.sig),
      B.resolve nEq = some occEq ∧ B.coord occEq = some (.ind ηeq ⟨0, by decide⟩) ∧
      (E.get ηeq).block = Eq.block
  hEqAt' : ∀ nEq occEq, S₁.eqAt nEq occEq → Keep occEq = true →
    ∃ ηeq' : Head ζ' (.inductive Eq.sig),
      B'.resolve nEq = some occEq ∧ B'.coord occEq = some (.ind ηeq' ⟨0, by decide⟩) ∧
      (E'.get ηeq').block = Eq.block
  hQuotAt : ∀ nQ occQ nEq occEq, S₁.quotAt nQ occQ nEq occEq →
    ∃ ηq : Head ζ .quot,
      B.resolve nQ = some occQ ∧ B.coord occQ = some (.quotTy ηq) ∧
      B.resolve nEq = some occEq ∧ B.coord occEq = some (.ind (E.get ηq).eqHead ⟨0, by decide⟩)
  hQuotAt' : ∀ nQ occQ nEq occEq, S₁.quotAt nQ occQ nEq occEq → Keep occQ = true →
    ∃ ηq' : Head ζ' .quot,
      B'.resolve nQ = some occQ ∧ B'.coord occQ = some (.quotTy ηq') ∧
      B'.resolve nEq = some occEq ∧ B'.coord occEq = some (.ind (E'.get ηq').eqHead ⟨0, by decide⟩)
  hQuotMkAt : ∀ nMk occMk nQ occQ, S₁.quotMkAt nMk occMk nQ occQ →
    ∃ ηq : Head ζ .quot,
      B.resolve nQ = some occQ ∧ B.coord occQ = some (.quotTy ηq) ∧
      B.resolve nMk = some occMk ∧ B.coord occMk = some (.quotMk ηq)
  hQuotMkAt' : ∀ nMk occMk nQ occQ, S₁.quotMkAt nMk occMk nQ occQ → Keep occMk = true →
    ∃ ηq' : Head ζ' .quot,
      B'.resolve nQ = some occQ ∧ B'.coord occQ = some (.quotTy ηq') ∧
      B'.resolve nMk = some occMk ∧ B'.coord occMk = some (.quotMk ηq')
  hQuotRoleAt' : ∀ nRole occRole nQ occQ qRole,
    TraceHasQuotRole tr nRole occRole nQ occQ qRole → Keep occRole = true →
    ∃ ηq' : Head ζ' .quot,
      B'.resolve nQ = some occQ ∧ B'.coord occQ = some (.quotTy ηq') ∧
      B'.resolve nRole = some occRole ∧
      ((qRole = "ctor" ∧ B'.coord occRole = some (.quotMk ηq')) ∨
       (qRole = "lift" ∧ B'.coord occRole = some (.quotLift ηq')) ∨
       (qRole = "ind" ∧ B'.coord occRole = some (.quotInd ηq')))
  hDecorInj : ∀ {ι₀ : IndSig} (η' : Head ζ' (.inductive ι₀))
    (dec : IndBlockDecor E (ι.toHeadRen.apply η')),
    B.indDecor (ι.toHeadRen.apply η') = some dec →
    ∃ dec' : IndBlockDecor E' η', B'.indDecor η' = some dec' ∧
      dec = indBlockDecorMapHead ι.toHeadRen dec'
  /-- Reverse coverage on `E'` entries above `seed'.E₀'` (zero fabricated or unkept entries). -/
  hEntriesCovered : ∀ {sig : Sig} (η' : Head ζ' sig),
    (∃ η₀' : Head seed'.ζ₀' sig, η' = η₀'.map pre'.sigs) ∨
    (∃ n occ rc', B'.resolve n = some occ ∧ Keep occ = true ∧
      B'.coord occ = some rc' ∧ rc'.entryIndex = η'.position)
  /-- Pre-erasure body transport for every kept `snocDef` or `snocOpaque` (including theorems)
  in `tr`, both at the final `(E', E, ι)` (with literal equality to the installed `E'` entry)
  and linked to its declaring predecessor (`PreBodyAtPred`). -/
  hPreBody : ∀ n d val, TraceHasPreBody tr n d val →
    ∀ occ, B.resolve n = some occ → Keep occ = true →
      ∃ (hnd : d.params.Nodup) (u : Level d.params.length)
        (T' v' : Expr ζ' d.params.length 0),
        ExprDenotes E' .all B' S₁.nodes S₁.srcLevels d.params hnd .nil (fun _ => none) d.ty T' ∧
        ExprDenotes E' .all B' S₁.nodes S₁.srcLevels d.params hnd .nil (fun _ => none) val v' ∧
        (E'[.nil] ⊢ T' : .sort u) ∧
        (E'[.nil] ⊢ v' : T') ∧
        ExprDenotes E .all B S₁.nodes S₁.srcLevels d.params hnd .nil (fun _ => none) d.ty
          (T'.mapHead ι.toHeadRen) ∧
        ExprDenotes E .all B S₁.nodes S₁.srcLevels d.params hnd .nil (fun _ => none) val
          (v'.mapHead ι.toHeadRen) ∧
        (E[.nil] ⊢ v'.mapHead ι.toHeadRen : T'.mapHead ι.toHeadRen) ∧
        ((d.kind = .Opaque ∧ ∃ η' : Head ζ' (.const .opaque d.params.length),
            B'.coord occ = some (.const .opaque d.params.length η') ∧ E'.get η' = .opaque T') ∨
         ((∃ hints, d.kind = .Definition val hints) ∧ ∃ η' : Head ζ' (.const .def d.params.length),
            B'.coord occ = some (.const .def d.params.length η') ∧ E'.get η' = .def T' v')) ∧
        PreBodyAtPred tr ι B B' n d val hnd u T' v'

/-! #### Internal Helper Lemmas for Theorem II.A's Step Induction -/

section StepHelpers

private theorem rawStepMono_worldSubClosed {S : RawState} {Keep : Occurrence → Bool}
    (hCl : StatePreErasureClosed S Keep) :
    WorldSubClosed (maskWorld S.W (dropOfKeep S.resOcc Keep)) S.W (dropOfKeep S.resOcc Keep) :=
  preErasureClosed_worldSubClosed (W := S.W) (S_drop := dropOfKeep S.resOcc Keep)
    (fun n d m hd hfn hedge => (hCl n d hd hfn).1 m hedge)
    (fun n d hd hfn =>
      ⟨(hCl n d hd hfn).2.1, (hCl n d hd hfn).2.2.1, (hCl n d hd hfn).2.2.2.1⟩)
    (fun n d val hints hd hfn _ hk => (hCl n d hd hfn).2.2.2.2.1 val hints hk)
    (fun n d np ni nm nmin rules k ind r hd hfn hk hr =>
      (hCl n d hd hfn).2.2.2.2.2 np ni nm nmin rules k ind hk r hr)

private theorem nativeResult_step_back {S₁ S₂ : RawState} {newNames : U32 → Prop}
    {S_drop₁ S_drop₂ : U32 → Bool}
    (hMono : RawStepMono S₁ S₂ newNames)
    (hkm₁ : GenKnownMatch S₁.W S₁.g)
    (hDeclEq : ∀ n, (maskWorld S₂.W S_drop₂).decl n = (maskWorld S₁.W S_drop₁).decl n)
    {op : native.Op} {x y : Nat} {r : CVal}
    (hNR : NativeResult (maskWorld S₂.W S_drop₂) op x y r) :
    NativeResult (maskWorld S₁.W S_drop₁) op x y r := by
  have hResBack : ∀ {slot₂ slot₁ : Option U32} {sp : Lean.Name} {b : U32},
      slot₂ = S₂.g.resolve sp →
      slot₁ = S₁.g.resolve sp →
      (maskWorld S₂.W S_drop₂).ReservedSafe slot₂ b →
      (maskWorld S₁.W S_drop₁).ReservedSafe slot₁ b := by
    intro slot₂ slot₁ sp b h2 h1 ⟨hs2, d, hd2, hs⟩
    have hd1 : (maskWorld S₁.W S_drop₁).decl b = some d := (hDeclEq b).symm.trans hd2
    have hdW1 : S₁.W.decl b = some d := by
      simp only [maskWorld] at hd1; split at hd1 <;> [cases hd1; exact hd1]
    have hg2 : S₂.g.resolve sp = some b := h2.symm.trans hs2
    have hg1 : S₁.g.resolve sp = some b := by
      cases hg : S₁.g.resolve sp with
      | none =>
        have hnone := hMono.2.2.2.2.2.2.2.2.2.2.1 sp b hg2 hg
        rw [hnone] at hdW1; cases hdW1
      | some m =>
        have hm := hMono.2.2.2.2.2.2.2.2.2.1 sp m hg
        rw [hg2] at hm; cases hm; rfl
    exact ⟨h1.trans hg1, d, hd1, hs⟩
  have hNamedBack : ∀ {b : U32} {us : List Lvl} {r : CVal},
      (maskWorld S₂.W S_drop₂).Named b us r → (maskWorld S₁.W S_drop₁).Named b us r := by
    intro b us r hNm
    simpa only [World.Named, World.ClassFits, World.cls, hDeclEq b] using hNm
  have hkm₂ := hMono.2.2.2.2.2.2.2.2.1
  cases op <;> simp only [NativeResult] at hNR ⊢
  all_goals try exact hNR
  · by_cases hxy : (x == y) = true
    · simp only [ite_eq_left hxy] at hNR ⊢
      obtain ⟨b, hRS, hNm⟩ := hNR
      exact ⟨b, hResBack hkm₂.bool_true hkm₁.bool_true hRS, hNamedBack hNm⟩
    · simp only [ite_eq_right hxy] at hNR ⊢
      obtain ⟨b, hRS, hNm⟩ := hNR
      exact ⟨b, hResBack hkm₂.bool_false hkm₁.bool_false hRS, hNamedBack hNm⟩
  · by_cases hxy : x ≤ y
    · simp only [ite_eq_left hxy] at hNR ⊢
      obtain ⟨b, hRS, hNm⟩ := hNR
      exact ⟨b, hResBack hkm₂.bool_true hkm₁.bool_true hRS, hNamedBack hNm⟩
    · simp only [ite_eq_right hxy] at hNR ⊢
      obtain ⟨b, hRS, hNm⟩ := hNR
      exact ⟨b, hResBack hkm₂.bool_false hkm₁.bool_false hRS, hNamedBack hNm⟩

private theorem maskWorld_decl_eq_of_drop {S₁ S₂ : RawState} {Keep : Occurrence → Bool}
    {newNames : U32 → Prop}
    (hMono : RawStepMono S₁ S₂ newNames)
    (hNewDrop : ∀ n, newNames n → dropOfKeep S₂.resOcc Keep n = true)
    (hOldRes : ∀ n, ¬ newNames n → S₂.resOcc n = S₁.resOcc n) :
    ∀ n, (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl n =
      (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl n := by
  intro n
  by_cases hn : newNames n
  · have hd2 : dropOfKeep S₂.resOcc Keep n = true := hNewDrop n hn
    have hnone1 : S₁.W.decl n = none := (hMono.2.2.1 n hn).1
    simp [maskWorld, hd2, hnone1]
  · have hresEq : dropOfKeep S₂.resOcc Keep n = dropOfKeep S₁.resOcc Keep n := by
      simp [dropOfKeep, KeepName, hOldRes n hn]
    simp only [maskWorld, hresEq]
    split
    · rfl
    · cases hd1 : S₁.W.decl n with
      | some d => exact hMono.1 n d hd1
      | none =>
        cases hd2 : S₂.W.decl n with
        | none => rfl
        | some d =>
          rcases hMono.2.1 n d hd2 with h1 | hnew
          · rw [hd1] at h1; cases h1
          · exact (hn hnew).elim

private theorem genKnownMatch_maskWorld_iff {W : World} {S_drop : U32 → Bool} {g : GenContextC} :
    GenKnownMatch (maskWorld W S_drop) g ↔ GenKnownMatch W g :=
  ⟨fun h => ⟨h.nat, h.nat_zero, h.nat_succ, h.string, h.string_of_list, h.char_, h.char_of_nat,
     h.list, h.list_nil, h.list_cons, h.bool_true, h.bool_false, h.eager_reduce, h.and_⟩,
   fun h => ⟨h.nat, h.nat_zero, h.nat_succ, h.string, h.string_of_list, h.char_, h.char_of_nat,
     h.list, h.list_nil, h.list_cons, h.bool_true, h.bool_false, h.eager_reduce, h.and_⟩⟩

private theorem indBlockDecor_map_refl {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (d : IndBlockDecor E η) :
    d.map (Env.Prefix.refl (E := E)) = d := by
  cases d
  simp only [IndBlockDecor.map]
  congr 1
  funext s c
  exact (Ctx.functor _ _ _).map_id_apply ζ _

/-- Lift `WorldAgreesC` on the restricted world `L'` across a dropped or flagged step where
`maskWorld`'s `decl` table is completely unchanged and `E'`, `B'` stay identical. -/
private theorem worldAgrees_restricted_unchanged {S₁ S₂ : RawState} {Keep : Occurrence → Bool}
    {newNames : U32 → Prop} {L₀' : LogicalWorld}
    (hAgrees' : WorldAgreesC (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)) S₁.g (fun _ => True) L₀')
    (hSupportEq' : L₀'.B.support =
      supportOf S₁.g (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)) L₀'.B.resolve)
    (hLnd : L₀'.nodes = S₁.nodes) (hLlev : L₀'.srcLevels = S₁.srcLevels)
    (hMono : RawStepMono S₁ S₂ newNames)
    (hNewDrop : ∀ n, newNames n → dropOfKeep S₂.resOcc Keep n = true)
    (hOldRes : ∀ n, ¬ newNames n → S₂.resOcc n = S₁.resOcc n) :
    let W₂' := maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)
    let L₁' := LogicalWorld.mk L₀'.ζ L₀'.E L₀'.hE L₀'.pre L₀'.B S₂.nodes S₂.srcLevels List.nil .nil false false
    WorldAgreesC W₂' S₂.g (fun _ => True) L₁' ∧
    L₀'.B.support = supportOf S₂.g W₂' L₀'.B.resolve := by
  have hDeclEq := maskWorld_decl_eq_of_drop hMono hNewDrop hOldRes
  have hSupEq : L₀'.B.support =
      supportOf S₂.g (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)) L₀'.B.resolve := by
    rw [hSupportEq']
    funext sp
    cases hg1 : S₁.g.resolve sp with
    | some n =>
      simp only [supportOf, hg1, hMono.2.2.2.2.2.2.2.2.2.1 sp n hg1, hDeclEq n]
    | none =>
      cases hg2 : S₂.g.resolve sp with
      | none => simp only [supportOf, hg1, hg2]
      | some n =>
        have hnone := hMono.2.2.2.2.2.2.2.2.2.2.1 sp n hg2 hg1
        have hmnone : (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl n = none := by
          simp only [maskWorld]; split <;> [rfl; exact hnone]
        simp only [supportOf, hg1, hg2, hDeclEq n, hmnone]
  have hBExt : BindingTableExtends L₀'.B L₀'.B .refl :=
    ⟨rfl, fun _ _ h => h,
     fun _ rc h => by change L₀'.B.coord _ = some (rc.map .refl); rw [roleCoord_map_refl]; exact h,
     fun _ _ h => h, fun _ d h => by rw [indBlockDecor_map_refl]; exact h⟩
  have hndMono : ∀ e nd, L₀'.nodes e = some nd → S₂.nodes e = some nd := by
    rw [hLnd]; exact hMono.2.2.2.1
  have hlevMono : ∀ l u, L₀'.srcLevels l = some u → S₂.srcLevels l = some u := by
    rw [hLlev]; exact hMono.2.2.2.2.1
  have hdecInj : ∀ {ι : IndSig} (η : Head L₀'.ζ (.inductive ι))
      (dec₁ : IndBlockDecor L₀'.E (η.map .refl)),
      L₀'.B.indDecor (η.map .refl) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀'.E η, L₀'.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map .refl := by
    intro ι η dec₁ h
    exact ⟨dec₁, h, (indBlockDecor_map_refl dec₁).symm⟩
  have hResSafe : ∀ n occ, L₀'.B.resolve n = some occ →
      ∃ d, (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl n = some d ∧ d.Safe := by
    intro n occ hres
    rw [hDeclEq n]
    exact hAgrees'.resolveSafe n occ hres
  have hResFoot : ∀ n d, CFootprint (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)) S₂.g (fun _ => True) n →
      (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl n = some d → d.Safe →
      ∃ occ, L₀'.B.resolve n = some occ := by
    intro n d _ hd hs
    rw [hDeclEq n] at hd
    exact hAgrees'.resolvesSafeFoot n d (.ofKey trivial) hd hs
  refine ⟨worldAgrees_extend_step hAgrees' .refl hBExt hndMono hlevMono hdecInj
    (fun n d occ hd hres => .inl ⟨by rwa [← hDeclEq n], hres⟩)
    hResSafe hResFoot
    (by rw [hSupEq]; exact supportOf_spellingsAgree _ _ _ (fun n d hd hs => hResFoot n d (.ofKey trivial) hd hs))
    (genKnownMatch_maskWorld_iff.mpr hMono.2.2.2.2.2.2.2.2.1)
    (fun e nd h => (hMono.2.2.2.2.2.1 e nd).mp h)
    (fun e nd h => (hMono.2.2.2.2.2.1 e nd).mpr h)
    (fun n d occ ι η sSort c hd hres hco =>
      hAgrees'.ctorCoordKind n d occ η sSort c (by rwa [← hDeclEq n]) hres hco)
    hMono.2.2.2.2.2.2.1 hMono.2.2.2.2.2.2.2.1 ?_ ?_ hAgrees'.propProjMotiveOK, hSupEq⟩
  · have hOldSp : ∀ sp n d, S₂.g.resolve sp = some n →
        (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl n = some d → d.Safe →
        S₁.g.resolve sp = some n ∧ ∃ d₀, (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl n = some d₀ ∧ d₀.Safe := by
      intro sp n d hg2 hd2 hs
      have hd1 : (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl n = some d := by
        rwa [← hDeclEq n]
      have hdW1 : S₁.W.decl n = some d := by
        simp only [maskWorld] at hd1; split at hd1 <;> [cases hd1; exact hd1]
      cases hg1 : S₁.g.resolve sp with
      | none =>
        have hnone := hMono.2.2.2.2.2.2.2.2.2.2.1 sp n hg2 hg1
        rw [hnone] at hdW1; cases hdW1
      | some m =>
        have hm := hMono.2.2.2.2.2.2.2.2.2.1 sp m hg1
        rw [hg2] at hm; cases hm
        exact ⟨rfl, d, hd1, hs⟩
    exact reservedBuiltins_lift_step (L₁ := LogicalWorld.mk L₀'.ζ L₀'.E L₀'.hE L₀'.pre L₀'.B
        S₂.nodes S₂.srcLevels List.nil .nil false false) hAgrees' .refl hBExt
      (fun n d hg hd hs => .inl (hOldSp `Nat n d hg hd hs))
      (fun n d hg hd hs => .inl (hOldSp `Nat.zero n d hg hd hs))
      (fun n d hg hd hs => .inl (hOldSp `Nat.succ n d hg hd hs))
      (fun n d hg hd hs => .inl (hOldSp `Bool n d hg hd hs))
  · exact nativeSound_lift_step (L₁ := LogicalWorld.mk L₀'.ζ L₀'.E L₀'.hE L₀'.pre L₀'.B
        S₂.nodes S₂.srcLevels List.nil .nil false false) hAgrees' .refl hBExt
      (fun cname op x y r occ rc hcls hop hauth hnr hres hco => by
        have hcls1 : (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).ClassIs cname .Definition := by
          refine ⟨?_, hcls.2⟩
          change classOf ((maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl cname) = .Definition
          rw [← hDeclEq cname]; exact hcls.1
        obtain ⟨d, hd1, _⟩ := hAgrees'.resolveSafe cname occ hres
        have hdW1 : S₁.W.decl cname = some d := by
          simp only [maskWorld] at hd1; split at hd1 <;> [cases hd1; exact hd1]
        have ⟨hop1, hauth1⟩ := hMono.2.2.2.2.2.2.2.2.2.2.2.1 cname d hdW1
        have hnr1 := nativeResult_step_back hMono
          (genKnownMatch_maskWorld_iff.mp hAgrees'.knownMatch) hDeclEq hnr
        exact .inl ⟨rc, hcls1, hop1.symm.trans hop, hauth1.mp hauth, hnr1, hres, hco,
          (roleCoord_map_refl rc).symm⟩)

private theorem bindingTableExtends_snocSingle {ζ : Sigs} {sig : Sig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable E pre) (e : Entry ζ sig)
    (g₀ g₁ : GenContextC) (W₀ W₁ : World)
    (nNew : U32) (occNew : Occurrence) (rcNew : RoleCoord (ζ := ζ.snoc sig))
    (hrcIdx : rcNew.entryIndex = ζ.length) (hFreshOcc : B.coord occNew = none)
    (hFreshRes : B.resolve nNew = none)
    (hSupEq : B.support = supportOf g₀ W₀ B.resolve)
    (hgMono : ∀ sp n, g₀.resolve sp = some n → g₁.resolve sp = some n)
    (hWMono : ∀ n d, W₀.decl n = some d → W₁.decl n = some d) :
    BindingTableExtends B
      (extendBindingSnocSingle B e g₁ W₁ nNew occNew rcNew hrcIdx) (.step .refl) where
  pre_sigs := rfl
  resolve_mono n occ h := by
    change (if n = nNew then some occNew else B.resolve n) = some occ
    by_cases hn : n = nNew
    · subst hn; rw [hFreshRes] at h; cases h
    · simp [hn, h]
  coord_mono o rc h := by
    change (if o = occNew then some rcNew else (B.coord o).map (RoleCoord.map (.step .refl))) =
      some (rc.map (.step .refl))
    by_cases ho : o = occNew
    · subst ho; rw [hFreshOcc] at h; cases h
    · simp [ho, h]
  support_mono sp occ h := by
    rw [hSupEq] at h
    exact supportOf_mono hgMono hWMono (fun n o hr => by
      by_cases hn : n = nNew
      · subst hn; rw [hFreshRes] at hr; cases hr
      · simp [hn, hr]) sp occ h
  indDecor_mono η d h := by
    change (B.indDecor η).map (IndBlockDecor.map (E₁ := E) (E₂ := E.snoc e) (.step .refl)) =
      some (d.map (.step .refl))
    simp [h]

private theorem bindingTableExtends_roleOnly {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable E pre)
    (g₀ g₁ : GenContextC) (W₀ W₁ : World)
    (nNew : U32) (occNew : Occurrence) (rcNew : RoleCoord (ζ := ζ))
    (hFreshRc : ∀ o, B.coord o ≠ some rcNew)
    (hSeedPriv : rcNew.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position)
    (hFreshOcc : B.coord occNew = none)
    (hFreshRes : B.resolve nNew = none)
    (hSupEq : B.support = supportOf g₀ W₀ B.resolve)
    (hgMono : ∀ sp n, g₀.resolve sp = some n → g₁.resolve sp = some n)
    (hWMono : ∀ n d, W₀.decl n = some d → W₁.decl n = some d) :
    BindingTableExtends B
      (extendBindingRoleOnly B g₁ W₁ nNew occNew rcNew hFreshRc hSeedPriv) .refl where
  pre_sigs := rfl
  resolve_mono n occ h := by
    change (if n = nNew then some occNew else B.resolve n) = some occ
    by_cases hn : n = nNew
    · subst hn; rw [hFreshRes] at h; cases h
    · simp [hn, h]
  coord_mono o rc h := by
    change (if o = occNew then some rcNew else B.coord o) = some (rc.map .refl)
    by_cases ho : o = occNew
    · subst ho; rw [hFreshOcc] at h; cases h
    · simp [ho, h, roleCoord_map_refl]
  support_mono sp occ h := by
    rw [hSupEq] at h
    exact supportOf_mono hgMono hWMono (fun n o hr => by
      by_cases hn : n = nNew
      · subst hn; rw [hFreshRes] at hr; cases hr
      · simp [hn, hr]) sp occ h
  indDecor_mono η d h := by
    change B.indDecor η = some (d.map (Env.Prefix.refl (E := E)))
    rw [indBlockDecor_map_refl]; exact h

private theorem bindingTableMap_skip {ζ' ζ : Sigs} {sig : Sig} {E' : Env ζ'} {E : Env ζ}
    {pre' : punitEnv.as ⟶ E'.as} {pre : punitEnv.as ⟶ E.as}
    {B' : BindingTable E' pre'} {B : BindingTable E pre}
    {ι : SigsEmb ζ' ζ} (e : Entry ζ sig)
    (B₁ : BindingTable (E.snoc e) pre.step)
    (hBM : BindingTableMap B' B ι.toHeadRen)
    (hext : BindingTableExtends B B₁ (.step .refl)) :
    BindingTableMap B' B₁ (SigsEmb.skip (sig := sig) ι).toHeadRen := by
  have hRcStep : ∀ rc' : RoleCoord (ζ := ζ'),
      roleCoordMapHead (SigsEmb.skip (sig := sig) ι).toHeadRen rc' =
      (roleCoordMapHead ι.toHeadRen rc').map (.step .refl) := by
    intro rc'; cases rc' <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Head.there (ι.toHeadRen.apply (Head.here.map pre'.sigs)) =
      Head.there (Head.here.map pre.sigs)
    exact congrArg Head.there hBM.1
  · intro n occ rc' hres hco
    obtain ⟨occ₂, hres₂, hco₂⟩ := hBM.2.1 n occ rc' hres hco
    exact ⟨occ₂, hext.resolve_mono _ _ hres₂, by rw [hRcStep]; exact hext.coord_mono _ _ hco₂⟩
  · intro ι₀ η' dec' hdec
    have hdec₂ := hext.indDecor_mono _ _ (hBM.2.2.1 η' dec' hdec)
    have hEq : indBlockDecorMapHead (SigsEmb.skip (sig := sig) ι).toHeadRen dec' =
        (indBlockDecorMapHead ι.toHeadRen dec').map (E₁ := E) (E₂ := E.snoc e) (.step .refl) := by
      cases dec'
      simp only [IndBlockDecor.map, indBlockDecorMapHead]
      congr 1; funext s c
      rw [Ctx.map_eq_mapHead, Ctx.mapHead_comp]; rfl
    rw [hEq]
    exact hdec₂
  · intro sp occ rc' hsup hco
    obtain ⟨occ₂, hsup₂, hco₂⟩ := hBM.2.2.2 sp occ rc' hsup hco
    exact ⟨occ₂, hext.support_mono _ _ hsup₂, by rw [hRcStep]; exact hext.coord_mono _ _ hco₂⟩

private theorem bindingTableMap_keep_snocSingle {ζ' ζ : Sigs} {sig : Sig} {E' : Env ζ'} {E : Env ζ}
    {pre' : punitEnv.as ⟶ E'.as} {pre : punitEnv.as ⟶ E.as}
    {B' : BindingTable E' pre'} {B : BindingTable E pre}
    {ι : SigsEmb ζ' ζ} (e' : Entry ζ' sig) (e : Entry ζ sig)
    (g₁ : GenContextC) (W₁ : World) (S_drop : U32 → Bool)
    (nNew : U32) (occNew : Occurrence)
    (rcNew' : RoleCoord (ζ := ζ'.snoc sig)) (rcNew : RoleCoord (ζ := ζ.snoc sig))
    (hrcIdx' : rcNew'.entryIndex = ζ'.length) (hrcIdx : rcNew.entryIndex = ζ.length)
    (hRcEq : roleCoordMapHead (SigsEmb.keep (sig := sig) ι).toHeadRen rcNew' = rcNew)
    (hBM : BindingTableMap B' B ι.toHeadRen)
    (hResSame : ∀ n occ, B'.resolve n = some occ → B.resolve n = some occ)
    (hCoSame : ∀ occ rc', B'.coord occ = some rc' →
      B.coord occ = some (roleCoordMapHead ι.toHeadRen rc')) :
    let B₁' := extendBindingSnocSingle B' e' g₁ (maskWorld W₁ S_drop) nNew occNew rcNew' hrcIdx'
    let B₁ := extendBindingSnocSingle B e g₁ W₁ nNew occNew rcNew hrcIdx
    BindingTableMap B₁' B₁ (SigsEmb.keep (sig := sig) ι).toHeadRen ∧
    (∀ occ rc', B₁'.coord occ = some rc' →
      B₁.coord occ = some (roleCoordMapHead (SigsEmb.keep (sig := sig) ι).toHeadRen rc')) := by
  have hRcThere : ∀ rc' : RoleCoord (ζ := ζ'),
      roleCoordMapHead (SigsEmb.keep (sig := sig) ι).toHeadRen (rc'.map (.step .refl)) =
      (roleCoordMapHead ι.toHeadRen rc').map (.step .refl) := by
    intro rc'; cases rc' <;> rfl
  have hCoMap : ∀ occ rc',
      (extendBindingSnocSingle B' e' g₁ (maskWorld W₁ S_drop) nNew occNew rcNew' hrcIdx').coord occ = some rc' →
      (extendBindingSnocSingle B e g₁ W₁ nNew occNew rcNew hrcIdx).coord occ =
        some (roleCoordMapHead (SigsEmb.keep (sig := sig) ι).toHeadRen rc') := by
    intro occ rc' h
    change (if occ = occNew then some rcNew' else (B'.coord occ).map (RoleCoord.map (.step .refl))) = some rc' at h
    change (if occ = occNew then some rcNew else (B.coord occ).map (RoleCoord.map (.step .refl))) = _
    by_cases ho : occ = occNew
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h; exact hRcEq.symm
    · simp only [ho, ↓reduceIte, Option.map_eq_some_iff] at h ⊢
      obtain ⟨rc₀', hco₀', rfl⟩ := h
      exact ⟨roleCoordMapHead ι.toHeadRen rc₀', hCoSame occ rc₀' hco₀', (hRcThere rc₀').symm⟩
  have hResMap : ∀ n occ,
      (extendBindingSnocSingle B' e' g₁ (maskWorld W₁ S_drop) nNew occNew rcNew' hrcIdx').resolve n = some occ →
      (extendBindingSnocSingle B e g₁ W₁ nNew occNew rcNew hrcIdx).resolve n = some occ := by
    intro n occ h
    change (if n = nNew then some occNew else B'.resolve n) = some occ at h
    change (if n = nNew then some occNew else B.resolve n) = some occ
    by_cases hn : n = nNew
    · simpa [hn] using h
    · simp only [hn, ↓reduceIte] at h ⊢; exact hResSame n occ h
  refine ⟨⟨?_, fun n occ rc' hres hco => ⟨occ, hResMap n occ hres, hCoMap occ rc' hco⟩, ?_,
    fun sp occ rc' hsup hco =>
      ⟨occ, supportOf_map_mask hResMap sp occ hsup, hCoMap occ rc' hco⟩⟩, hCoMap⟩
  · change Head.there (ι.toHeadRen.apply (Head.here.map pre'.sigs)) =
      Head.there (Head.here.map pre.sigs)
    exact congrArg Head.there hBM.1
  · intro ι₀ η' dec' hdec
    cases η' with
    | here => simp [extendBindingSnocSingle] at hdec
    | there η₀' =>
      change (B'.indDecor η₀').map (IndBlockDecor.map (E₁ := E') (E₂ := E'.snoc e') (.step .refl)) = some dec' at hdec
      change (B.indDecor (ι.toHeadRen.apply η₀')).map (IndBlockDecor.map (E₁ := E) (E₂ := E.snoc e) (.step .refl)) = _
      cases h0 : B'.indDecor η₀' with
      | none => rw [h0] at hdec; cases hdec
      | some dec₀' =>
        rw [h0] at hdec; cases hdec
        rw [hBM.2.2.1 η₀' dec₀' h0]
        change some ((indBlockDecorMapHead ι.toHeadRen dec₀').map (E₁ := E) (E₂ := E.snoc e) (.step .refl)) = _
        congr 1
        cases dec₀'
        simp only [IndBlockDecor.map, indBlockDecorMapHead]
        congr 1; funext s c
        rw [Ctx.map_eq_mapHead, Ctx.map_eq_mapHead, Ctx.mapHead_comp, Ctx.mapHead_comp]; rfl

private theorem reservedBuiltins_old_only {S₁ S₂ : RawState} {newNames : U32 → Prop}
    (hMono : RawStepMono S₁ S₂ newNames)
    (sp : Lean.Name) (hNotNew : ∀ n, newNames n → S₂.g.resolve sp ≠ some n) :
    ∀ n d, S₂.g.resolve sp = some n → S₂.W.decl n = some d → d.Safe →
      S₁.g.resolve sp = some n ∧ S₁.W.decl n = some d := by
  intro n d hg2 hd2 _
  have hd1 : S₁.W.decl n = some d := by
    rcases hMono.2.1 n d hd2 with h1 | hnew
    · exact h1
    · exact (hNotNew n hnew hg2).elim
  cases hg1 : S₁.g.resolve sp with
  | none =>
    have hnone := hMono.2.2.2.2.2.2.2.2.2.2.1 sp n hg2 hg1
    rw [hnone] at hd1; cases hd1
  | some m =>
    have hm := hMono.2.2.2.2.2.2.2.2.2.1 sp m hg1
    rw [hg2] at hm; cases hm
    exact ⟨rfl, hd1⟩

private theorem reservedBuiltins_old_only_mask {S₁ S₂ : RawState} {Keep : Occurrence → Bool}
    {newNames : U32 → Prop}
    (hMono : RawStepMono S₁ S₂ newNames)
    (hOldRes : ∀ n, ¬ newNames n → S₂.resOcc n = S₁.resOcc n)
    (sp : Lean.Name) (hNotNew : ∀ n, newNames n → S₂.g.resolve sp ≠ some n) :
    ∀ n d, S₂.g.resolve sp = some n →
      (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl n = some d → d.Safe →
      S₁.g.resolve sp = some n ∧
      (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl n = some d := by
  intro n d hg2 hd2 hs
  have hNotN : ¬ newNames n := fun hnew => hNotNew n hnew hg2
  have hDropEq : dropOfKeep S₂.resOcc Keep n = dropOfKeep S₁.resOcc Keep n := by
    simp [dropOfKeep, KeepName, hOldRes n hNotN]
  by_cases hsd : dropOfKeep S₁.resOcc Keep n = true
  · simp [maskWorld, hDropEq, hsd] at hd2
  · simp only [maskWorld, hDropEq, ite_eq_right hsd] at hd2 ⊢
    exact reservedBuiltins_old_only hMono sp hNotNew n d hg2 hd2 hs

/-- Closed-declaration `Derives` → Metalean typing helper (wrapping `declCertificate_metalean_sound`
directly on `NoLocals Δ` without needing `ScopeFrame`). -/
private theorem closedDerives_metalean_sound {W : World} {g : GenContextC}
    {Δ : Ctx} {d : DeclInfo} {hnd : d.params.Nodup} {value : Option U32} {thm : Bool}
    {τ : CVal} {u : Lvl}
    (hkm : GenKnownMatch W g)
    (hnl : NoLocals Δ) (huns : Δ.unsafe_ = false) (hΔps : Δ.params = d.params)
    (hInf : Derives W Δ (.infer .full CEnv.empty d.ty τ))
    (hWhnf : Derives W Δ (.whnf τ (.sort u)))
    (hthm : thm = true → u = .zero)
    (hCheck : ∀ v, value = some v → Derives W Δ (.checkValue true CEnv.empty v d.ty))
    (L : LogicalWorld)
    (hL : WorldAgreesC W g (fun _ => True) L) :
    ∃ (lv : Level d.params.length) (ty' : Expr L.ζ d.params.length 0),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) d.ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
      (L.E[.nil] ⊢ ty' : .sort lv) ∧
      (thm = true → lv = .zero) ∧
      (∀ ty₂ : Expr L.ζ d.params.length 0,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) d.ty ty₂ →
        L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) ∧
      (∀ v, value = some v →
        ∃ v' : Expr L.ζ d.params.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) v v' ∧
          ExprProjTeleOK L.E L.B L.nodes v v' ∧
          (L.E[.nil] ⊢ v' : ty') ∧
          (∀ v₂ : Expr L.ζ d.params.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) v v₂ →
            L.E[.nil] ⊢ v' ≡ v₂ : ty')) := by
  let L_ps : LogicalWorld :=
    LogicalWorld.mk L.ζ L.E L.hE L.pre L.B L.nodes L.srcLevels d.params hnd false false
  have hL_ps : WorldAgreesC W g (fun _ => True) L_ps := hL.withPs d.params hnd false false
  have hMInf : MotiveInferFull W g Δ CEnv.empty d.ty τ := derives_sound hkm hInf
  have hMWh : MotiveWhnf W g Δ τ (.sort u) := derives_sound hkm hWhnf
  have hL_inf : WorldAgreesC W g (Form.inputNames W Δ (.infer .full CEnv.empty d.ty τ)) L_ps :=
    hL_ps.of_sub (fun _ _ => trivial)
  let ρ₀ : VarMap L.ζ d.params.length 0 := VarMap.empty
  have hβ₀ : RigidDomBelow ρ₀.rigid 0 := fun _ h => (h rfl).elim
  have hSubElim : ∀ e : Expr L.ζ d.params.length 0, e.subst Fin.elim0 = e := fun e => by
    have hEq : (Fin.elim0 : Subst L.ζ d.params.length 0 0) = Subst.id := funext fun v => v.elim0
    rw [hEq, Expr.subst_id]
  have hEmptyRep : ∀ P : Nat → Prop,
      CEnvRepOn W L_ps .nil ρ₀ CEnv.empty d.params hnd 0 Level.param Fin.elim0 P := fun _ => by
    refine ⟨fun _ _ hm i => ?_, fun v => v.elim0, fun _ _ h => ?_, fun _ hi _ => (Nat.not_lt_zero _ hi).elim⟩
    · dsimp only [CEnv.empty, CEnv.subst]; rw [Level.eval_param]; exact hm i
    · simp [CEnv.empty, CEnv.cell, CEnv.cells] at h
  have hEmptyBelow : CEnv.empty.Below 0 := CEnv.Below.mk fun _ h => nomatch h
  obtain ⟨hτB, ty', T', hdenTy, hptTy, hTRep, htyT, huniqTy⟩ :=
    hMInf.2 huns L_ps hL_inf hΔps.symm rfl
      0 .nil ρ₀ .nil (fun _ => none) Fin.elim0 .nil CtxEquiv.nil (fun v => v.elim0)
      hβ₀ (LocalsOK.of_noLocals hnl) hEmptyBelow rfl FreeMapAgrees.empty (hEmptyRep _)
  have hL_wh : WorldAgreesC W g (Form.inputNames W Δ (.whnf τ (.sort u))) L_ps :=
    hL_ps.of_sub (fun _ _ => trivial)
  obtain ⟨uT, hTsort⟩ := htyT.regular
  obtain ⟨_, s', hsRep, hsEq⟩ :=
    hMWh.2 L_ps hL_wh 0 .nil ρ₀ T' .nil hβ₀ (LocalsPartialOK.of_noLocals hnl) hτB hTRep ⟨.sort uT, hTsort⟩
  cases hsRep with
  | @sort _ lv hlv =>
    have hTsEq := hsEq (.sort uT) hTsort
    have htySort : L.E[.nil] ⊢ ty' : .sort lv := by
      rw [← hSubElim ty']
      exact Defeq.defeqDF hTsEq htyT
    have hthmLv : thm = true → lv = .zero := fun ht => by
      rw [hthm ht] at hlv
      exact lvlDenotes_zero_eq hnd hlv
    have huniqTy' : ∀ ty₂ : Expr L.ζ d.params.length 0,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) d.ty ty₂ →
        L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv := fun ty₂ hden₂ => by
      have h := Defeq.defeqDF hTsEq (huniqTy ty₂ hden₂)
      rwa [hSubElim, hSubElim] at h
    refine ⟨lv, ty', hdenTy, hptTy, htySort, hthmLv, huniqTy', fun v hv => ?_⟩
    have hMCV : MotiveCheckValue W g Δ true CEnv.empty v d.ty := derives_sound hkm (hCheck v hv)
    have hL_cv : WorldAgreesC W g (Form.inputNames W Δ (.checkValue true CEnv.empty v d.ty)) L_ps :=
      hL_ps.of_sub (fun _ _ => trivial)
    obtain ⟨v', hdenV, hptV, hvTy, huniqV⟩ :=
      hMCV huns L_ps hL_cv hΔps.symm rfl
        0 .nil ρ₀ .nil .nil (fun _ => none) Fin.elim0 ty' lv .nil CtxEquiv.nil (fun w => w.elim0)
        hβ₀ (LocalsOK.of_noLocals hnl) hEmptyBelow rfl FreeMapAgrees.empty (hEmptyRep _)
        hdenTy hptTy (by rwa [hSubElim])
    rw [hSubElim, hSubElim] at hvTy
    refine ⟨v', hdenV, hptV, hvTy, fun v₂ hden₂ => ?_⟩
    have h := huniqV v₂ hden₂
    rwa [hSubElim, hSubElim, hSubElim] at h

private theorem freshOcc_of_rawStepMono {S₁ S₂ : RawState} {newNames : U32 → Prop}
    {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    (hMono : RawStepMono S₁ S₂ newNames)
    (hResSub : ∀ n occ, B.resolve n = some occ → S₁.resOcc n = some occ)
    (hCoordDom : ∀ o rc, B.coord o = some rc → ∃ n, B.resolve n = some o)
    {nNew : U32} {occNew : Occurrence}
    (hNew : newNames nNew) (hResNew : S₂.resOcc nNew = some occNew) :
    B.resolve nNew = none ∧ (∀ m, B.resolve m ≠ some occNew) ∧ B.coord occNew = none := by
  have h1 : B.resolve nNew = none := by
    cases hr : B.resolve nNew with
    | none => rfl
    | some o =>
      have hro := hResSub nNew o hr
      rw [(hMono.2.2.1 nNew hNew).2] at hro; cases hro
  have h2 : ∀ m, B.resolve m ≠ some occNew := by
    intro m hm
    have hro := hResSub m occNew hm
    exact hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 nNew hNew m occNew hro hResNew
  have h3 : B.coord occNew = none := by
    cases hc : B.coord occNew with
    | none => rfl
    | some rc =>
      obtain ⟨m, hm⟩ := hCoordDom occNew rc hc
      exact (h2 m hm).elim
  exact ⟨h1, h2, h3⟩

private theorem expr_map_refl {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    e.map Sigs.Prefix.refl = e := by
  rw [Expr.map_eq_mapHead]
  have hid : Sigs.Prefix.refl.toHeadRen = HeadRen.id (ζ := ζ) := rfl
  rw [hid]; exact Expr.mapHead_id e

private theorem sigsPrefix_trans_assoc {ζ₀ ζ₁ ζ₂ ζ₃ : Sigs}
    (p₁ : ζ₀ ⟶ ζ₁) (p₂ : ζ₁ ⟶ ζ₂) (p₃ : ζ₂ ⟶ ζ₃) :
    Sigs.Prefix.trans (Sigs.Prefix.trans p₁ p₂) p₃ = Sigs.Prefix.trans p₁ (Sigs.Prefix.trans p₂ p₃) := by
  induction p₃ with
  | refl => rfl
  | step p ih => simp only [Sigs.Prefix.trans, ih]

private theorem envPrefix_sigs_trans {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (p₁ : E₀.as ⟶ E₁.as) (p₂ : E₁.as ⟶ E₂.as) :
    (p₁.trans p₂).sigs = Sigs.Prefix.trans p₁.sigs p₂.sigs := by
  induction p₂ with
  | refl => rfl
  | step p ih => simp only [Env.Prefix.trans, Env.Prefix.sigs, Sigs.Prefix.trans, ih]

private theorem prefix_toHeadRen_comp {ζ₀ ζ₁ ζ₂ : Sigs} (p₁ : ζ₀ ⟶ ζ₁) (p₂ : ζ₁ ⟶ ζ₂) :
    p₂.toHeadRen.comp p₁.toHeadRen = (Sigs.Prefix.trans p₁ p₂).toHeadRen := by
  cases p₁ <;> cases p₂ <;> simp only [HeadRen.comp, Sigs.Prefix.toHeadRen] <;>
    exact congrArg HeadRen.mk (funext fun _ => funext fun η => head_map_trans _ _ η)

private theorem bindingTableExtends_trans {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as} {pre₂ : punitEnv.as ⟶ E₂.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁} {B₂ : BindingTable E₂ pre₂}
    {p₁ : E₀.as ⟶ E₁.as} {p₂ : E₁.as ⟶ E₂.as}
    (h₁ : BindingTableExtends B₀ B₁ p₁) (h₂ : BindingTableExtends B₁ B₂ p₂) :
    BindingTableExtends B₀ B₂ (p₁.trans p₂) where
  pre_sigs := by
    rw [h₂.pre_sigs, h₁.pre_sigs, envPrefix_sigs_trans]
    exact sigsPrefix_trans_assoc _ _ _
  resolve_mono n occ h := h₂.resolve_mono n occ (h₁.resolve_mono n occ h)
  coord_mono occ rc₀ h := by
    have h1 := h₂.coord_mono occ _ (h₁.coord_mono occ rc₀ h)
    have hcomp : (rc₀.map p₁.sigs).map p₂.sigs = rc₀.map (p₁.trans p₂).sigs := by
      rw [envPrefix_sigs_trans]
      cases rc₀ <;> simp only [RoleCoord.map] <;> congr 1 <;> exact head_map_trans _ _ _
    rwa [hcomp] at h1
  support_mono sp occ h := h₂.support_mono sp occ (h₁.support_mono sp occ h)
  indDecor_mono {ι} η d h := by
    have h1 := h₂.indDecor_mono _ _ (h₁.indDecor_mono η d h)
    have hη : (η.map p₁.sigs).map p₂.sigs = η.map (p₁.trans p₂).sigs := by
      rw [envPrefix_sigs_trans]; exact head_map_trans _ _ _
    have hEq : ∀ (η₁ η₂ : Head ζ₂ (.inductive ι)) (heq : η₁ = η₂)
        (d₁ : IndBlockDecor E₂ η₁) (d₂ : IndBlockDecor E₂ η₂),
        B₂.indDecor η₁ = some d₁ →
        (∀ s c, d₁.ctorPerm s c = d₂.ctorPerm s c) →
        (∀ s c, d₁.srcFields s c = d₂.srcFields s c) →
        d₁.onlyProp = d₂.onlyProp →
        B₂.indDecor η₂ = some d₂ := by
      rintro η₁ _ rfl ⟨p1, s1, o1⟩ ⟨p2, s2, o2⟩ hb hp hs ho
      have h1' : p1 = p2 := funext fun s => funext fun c => hp s c
      have h2' : s1 = s2 := funext fun s => funext fun c => hs s c
      subst h1'; subst h2'; subst ho; exact hb
    exact hEq _ _ hη ((d.map p₁).map p₂) (d.map (p₁.trans p₂)) h1
      (fun _ _ => rfl)
      (fun s c => by
        simp only [IndBlockDecor.map]
        rw [Ctx.map_eq_mapHead, Ctx.map_eq_mapHead, Ctx.mapHead_comp, Ctx.map_eq_mapHead,
          envPrefix_sigs_trans, prefix_toHeadRen_comp])
      rfl

private theorem preBodyAtPred_lift
    {S₀ S₁ S₂ : RawState} {tr₁ : RawOpTrace S₀ S₁} {tr₂ : RawOpTrace S₀ S₂}
    {ζ₀ ζ₁ ζ₀' ζ₁' : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₀' : Env ζ₀'} {E₁' : Env ζ₁'}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {pre₀' : punitEnv.as ⟶ E₀'.as} {pre₁' : punitEnv.as ⟶ E₁'.as}
    {ι₀ : SigsEmb ζ₀' ζ₀} {ι₁ : SigsEmb ζ₁' ζ₁}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {B₀' : BindingTable E₀' pre₀'} {B₁' : BindingTable E₁' pre₁'}
    {n : U32} {d : DeclInfo} {val : U32} {hnd : d.params.Nodup} {u : Level d.params.length}
    {T' v' : Expr ζ₀' d.params.length 0}
    (stepFull : E₀.as ⟶ E₁.as) (stepRest : E₀'.as ⟶ E₁'.as)
    (hext : BindingTableExtends B₀ B₁ stepFull) (hext' : BindingTableExtends B₀' B₁' stepRest)
    (hComm : ∀ {sig : Sig} (η : Head ζ₀' sig),
      ι₁.toHeadRen.apply (η.map stepRest.sigs) = (ι₀.toHeadRen.apply η).map stepFull.sigs)
    (hndMono : ∀ e nd, S₁.nodes e = some nd → S₂.nodes e = some nd)
    (hlevMono : ∀ l lv, S₁.srcLevels l = some lv → S₂.srcLevels l = some lv)
    (hCutStep : ∀ S_pre, TraceHasPreBodyAt tr₁ S_pre n d val → TraceHasPreBodyAt tr₂ S_pre n d val)
    (hPred : PreBodyAtPred tr₁ ι₀ B₀ B₀' n d val hnd u T' v') :
    PreBodyAtPred tr₂ ι₁ B₁ B₁' n d val hnd u (T'.map stepRest.sigs) (v'.map stepRest.sigs) := by
  obtain ⟨S_pre, ζ_pre, E_pre, hE_pre, pre_p, B_pre, ζ'_pre, E'_pre, hE'_pre, pre'_p, ι_pre, B'_pre,
    pFull, pRest, T'_pre, v'_pre, hCutPre, hDeclNone, hResNone, hResNone', hNdPre, hLevPre,
    hSubPre, hExtFull, hExtRest, hCommPre, hTEq, hVEq, hRest⟩ := hPred
  refine ⟨S_pre, ζ_pre, E_pre, hE_pre, pre_p, B_pre, ζ'_pre, E'_pre, hE'_pre, pre'_p, ι_pre, B'_pre,
    pFull.trans stepFull, pRest.trans stepRest, T'_pre, v'_pre,
    hCutStep S_pre hCutPre, hDeclNone, hResNone, hResNone',
    fun e nd h => hndMono e nd (hNdPre e nd h),
    fun l lv h => hlevMono l lv (hLevPre l lv h),
    hSubPre, bindingTableExtends_trans hExtFull hext, bindingTableExtends_trans hExtRest hext',
    fun η => by
      rw [envPrefix_sigs_trans, envPrefix_sigs_trans, ← head_map_trans, hComm, hCommPre, head_map_trans],
    by rw [hTEq, Expr.map_eq_mapHead, Expr.map_eq_mapHead, Expr.mapHead_comp, Expr.map_eq_mapHead,
      envPrefix_sigs_trans, prefix_toHeadRen_comp],
    by rw [hVEq, Expr.map_eq_mapHead, Expr.map_eq_mapHead, Expr.mapHead_comp, Expr.map_eq_mapHead,
      envPrefix_sigs_trans, prefix_toHeadRen_comp],
    hRest⟩

/-- Lift `hPreBody` across any step where `E'`, `B'`, `E`, `B` extend along `stepPre'`, `stepPre`
commuting with `ι` (`ι₁.toHeadRen.apply (η.map stepPre'.sigs) = (ι₀.toHeadRen.apply η).map stepPre.sigs`). -/
private theorem lift_preBody_step
    {ζ₁ ζ₀' ζ₁' : Sigs} {E₁ : Env ζ₁} {E₀' : Env ζ₀'} {E₁' : Env ζ₁'}
    {pre₁ : punitEnv.as ⟶ E₁.as}
    {pre₀' : punitEnv.as ⟶ E₀'.as} {pre₁' : punitEnv.as ⟶ E₁'.as}
    {B₁ : BindingTable E₁ pre₁}
    {B₀' : BindingTable E₀' pre₀'} {B₁' : BindingTable E₁' pre₁'}
    {ι₁ : SigsEmb ζ₁' ζ₁}
    (stepPre' : E₀'.as ⟶ E₁'.as)
    (hext' : BindingTableExtends B₀' B₁' stepPre')
    (hSub₁ : EnvSub E₁' E₁ ι₁) (hBM₁ : BindingTableMap B₁' B₁ ι₁.toHeadRen)
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    {srcLevels₀ srcLevels₁ : Nat → Option level_ast.Univ}
    (hndMono : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    (hlevMono : ∀ l u, srcLevels₀ l = some u → srcLevels₁ l = some u)
    {d : DeclInfo} {val : U32} {hnd : d.params.Nodup} {u : Level d.params.length}
    {T' v' : Expr ζ₀' d.params.length 0}
    (hdenT' : ExprDenotes E₀' .all B₀' nodes₀ srcLevels₀ d.params hnd .nil (fun _ => none) d.ty T')
    (hdenV' : ExprDenotes E₀' .all B₀' nodes₀ srcLevels₀ d.params hnd .nil (fun _ => none) val v')
    (hTy' : E₀'[.nil] ⊢ T' : .sort u)
    (hV' : E₀'[.nil] ⊢ v' : T') :
    ExprDenotes E₁' .all B₁' nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty (T'.map stepPre'.sigs) ∧
    ExprDenotes E₁' .all B₁' nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) val (v'.map stepPre'.sigs) ∧
    (E₁'[.nil] ⊢ T'.map stepPre'.sigs : .sort u) ∧
    (E₁'[.nil] ⊢ v'.map stepPre'.sigs : T'.map stepPre'.sigs) ∧
    ExprDenotes E₁ .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty
      ((T'.map stepPre'.sigs).mapHead ι₁.toHeadRen) ∧
    ExprDenotes E₁ .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) val
      ((v'.map stepPre'.sigs).mapHead ι₁.toHeadRen) ∧
    (E₁[.nil] ⊢ (v'.map stepPre'.sigs).mapHead ι₁.toHeadRen : (T'.map stepPre'.sigs).mapHead ι₁.toHeadRen) := by
  let T₁' := T'.map stepPre'.sigs
  let v₁' := v'.map stepPre'.sigs
  have hdenT₁' := exprDenotes_map_env hext' hndMono hlevMono hdenT'
  have hdenV₁' := exprDenotes_map_env hext' hndMono hlevMono hdenV'
  have hTy₁' : E₁'[.nil] ⊢ T₁' : .sort u := hTy'.map stepPre'
  have hV₁' : E₁'[.nil] ⊢ v₁' : T₁' := hV'.map stepPre'
  exact ⟨hdenT₁', hdenV₁', hTy₁', hV₁',
    exprDenotes_mapHead hSub₁.toEnvMap (MapsToHeadRen.all_right .all _) hBM₁ hdenT₁',
    exprDenotes_mapHead hSub₁.toEnvMap (MapsToHeadRen.all_right .all _) hBM₁ hdenV₁',
    defeq_mapHead hSub₁.toEnvMap hV₁'⟩

private theorem lookupNewOcc_some_iff {ι : IndSig}
    {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)}
    (hNodup : (rows.map Prod.fst).Nodup) {n : U32} {o : Occurrence} :
    lookupNewOcc rows n = some o ↔ ∃ d role, (n, d, o, role) ∈ rows := by
  unfold lookupNewOcc
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨n', d, o', role⟩, hf, rfl⟩
    have hmem := List.mem_of_find?_eq_some hf
    have heq := List.find?_some hf
    simp only [beq_iff_eq] at heq
    subst heq
    exact ⟨d, role, hmem⟩
  · rintro ⟨d, role, hmem⟩
    induction rows with
    | nil => cases hmem
    | cons r rs ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨(n, d, o, role), by simp, rfl⟩
      · have hne : (r.1 == n) = false := by
          apply beq_false_of_ne
          intro hEq; subst hEq
          exact hNodup.1 (List.mem_map.mpr ⟨(r.1, d, o, role), hmem', rfl⟩)
        obtain ⟨x, hx, hxo⟩ := ih hNodup.2 hmem'
        exact ⟨x, by simp [List.find?, hne, hx], hxo⟩

private theorem lookupNewRole_some_iff {ι : IndSig}
    {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)}
    (hNodup : (rows.map (fun r => r.2.2.1)).Nodup) {o : Occurrence} {role : IndBlockRole ι} :
    lookupNewRole rows o = some role ↔ ∃ n d, (n, d, o, role) ∈ rows := by
  unfold lookupNewRole
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨n, d, o', role'⟩, hf, rfl⟩
    have hmem := List.mem_of_find?_eq_some hf
    have heq := List.find?_some hf
    simp only [beq_iff_eq] at heq
    subst heq
    exact ⟨n, d, hmem⟩
  · rintro ⟨n, d, hmem⟩
    induction rows with
    | nil => cases hmem
    | cons r rs ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨(n, d, o, role), by simp, rfl⟩
      · have hne : (r.2.2.1 == o) = false := by
          apply beq_false_of_ne
          intro hEq; subst hEq
          exact hNodup.1 (List.mem_map.mpr ⟨(n, d, r.2.2.1, role), hmem', rfl⟩)
        obtain ⟨x, hx, hxr⟩ := ih hNodup.2 hmem'
        exact ⟨x, by simp [List.find?, hne, hx], hxr⟩

private theorem lookupNewRole_inj {ι : IndSig}
    {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)}
    (hOccNodup : (rows.map (fun r => r.2.2.1)).Nodup)
    (hRoleNodup : (rows.map (fun r => r.2.2.2)).Nodup) :
    ∀ o₁ o₂ role, lookupNewRole rows o₁ = some role → lookupNewRole rows o₂ = some role → o₁ = o₂ := by
  intro o₁ o₂ role h1 h2
  obtain ⟨n₁, d₁, hm1⟩ := (lookupNewRole_some_iff hOccNodup).mp h1
  obtain ⟨n₂, d₂, hm2⟩ := (lookupNewRole_some_iff hOccNodup).mp h2
  clear h1 h2
  induction rows with
  | nil => cases hm1
  | cons r rs ih =>
    simp only [List.map_cons, List.nodup_cons] at hOccNodup hRoleNodup
    rcases List.mem_cons.mp hm1 with rfl | hm1' <;> rcases List.mem_cons.mp hm2 with h2' | hm2'
    · cases h2'; rfl
    · exfalso; exact hRoleNodup.1 (List.mem_map.mpr ⟨(n₂, d₂, o₂, role), hm2', rfl⟩)
    · subst h2'; exfalso; exact hRoleNodup.1 (List.mem_map.mpr ⟨(n₁, d₁, o₁, role), hm1', rfl⟩)
    · exact ih hOccNodup.2 hRoleNodup.2 hm1' hm2'

private theorem bindingTableExtends_snocInd {ζ : Sigs} {ι : IndSig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable E pre) (I : Inductive ζ ι)
    (dec : IndBlockDecor (E.snoc (.inductive I)) .here)
    (g₀ g₁ : GenContextC) (W₀ W₁ : World)
    (rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι))
    (hNamesNodup : (rows.map Prod.fst).Nodup)
    (hOccNodup : (rows.map (fun r => r.2.2.1)).Nodup)
    (hRoleInj : ∀ o₁ o₂ r, lookupNewRole rows o₁ = some r → lookupNewRole rows o₂ = some r → o₁ = o₂)
    (hFreshRes : ∀ r ∈ rows, B.resolve r.1 = none)
    (hFreshOcc : ∀ r ∈ rows, B.coord r.2.2.1 = none)
    (hSupEq : B.support = supportOf g₀ W₀ B.resolve)
    (hgMono : ∀ sp n, g₀.resolve sp = some n → g₁.resolve sp = some n)
    (hWMono : ∀ n d, W₀.decl n = some d → W₁.decl n = some d) :
    BindingTableExtends B (extendBindingSnocInd B I dec g₁ W₁ rows hRoleInj) (.step .refl) where
  pre_sigs := rfl
  resolve_mono n occ h := by
    change (match lookupNewOcc rows n with | some o => some o | none => B.resolve n) = some occ
    cases hl : lookupNewOcc rows n with
    | none => exact h
    | some o =>
      obtain ⟨d, role, hmem⟩ := (lookupNewOcc_some_iff hNamesNodup).mp hl
      rw [hFreshRes _ hmem] at h; cases h
  coord_mono o rc h := by
    change (match lookupNewRole rows o with
      | some role => some role.toRoleCoord
      | none => (B.coord o).map (RoleCoord.map (.step .refl))) = some (rc.map (.step .refl))
    cases hl : lookupNewRole rows o with
    | none => simp [h]
    | some role =>
      obtain ⟨n, d, hmem⟩ := (lookupNewRole_some_iff hOccNodup).mp hl
      rw [hFreshOcc _ hmem] at h; cases h
  support_mono sp occ h := by
    rw [hSupEq] at h
    exact supportOf_mono hgMono hWMono (fun n o hr => by
      cases hl : lookupNewOcc rows n with
      | none => exact hr
      | some o' =>
        obtain ⟨d, role, hmem⟩ := (lookupNewOcc_some_iff hNamesNodup).mp hl
        rw [hFreshRes _ hmem] at hr; cases hr) sp occ h
  indDecor_mono η d h := by
    change (B.indDecor η).map (IndBlockDecor.map (E₁ := E) (E₂ := E.snoc (.inductive I)) (.step .refl)) =
      some (d.map (.step .refl))
    simp [h]

private theorem bindingTableMap_keep_snocInd {ζ' ζ : Sigs} {ι₀ : IndSig}
    {E' : Env ζ'} {E : Env ζ} {pre' : punitEnv.as ⟶ E'.as} {pre : punitEnv.as ⟶ E.as}
    {B' : BindingTable E' pre'} {B : BindingTable E pre}
    {ι : SigsEmb ζ' ζ} (I' : Inductive ζ' ι₀)
    (dec' : IndBlockDecor (E'.snoc (.inductive I')) .here)
    (g₁ : GenContextC) (W₁ : World) (S_drop : U32 → Bool)
    (rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι₀))
    (hRoleInj : ∀ o₁ o₂ r, lookupNewRole rows o₁ = some r → lookupNewRole rows o₂ = some r → o₁ = o₂)
    (hBM : BindingTableMap B' B ι.toHeadRen)
    (hResSame : ∀ n occ, B'.resolve n = some occ → B.resolve n = some occ)
    (hCoSame : ∀ occ rc', B'.coord occ = some rc' →
      B.coord occ = some (roleCoordMapHead ι.toHeadRen rc')) :
    let I := inductiveMapHead ι.toHeadRen I'
    let dec : IndBlockDecor (E.snoc (.inductive I)) .here :=
      indBlockDecorMapHead (E₂ := E.snoc (.inductive I)) (SigsEmb.keep (sig := .inductive ι₀) ι).toHeadRen dec'
    let B₁' := extendBindingSnocInd B' I' dec' g₁ (maskWorld W₁ S_drop) rows hRoleInj
    let B₁ := extendBindingSnocInd B I dec g₁ W₁ rows hRoleInj
    BindingTableMap B₁' B₁ (SigsEmb.keep (sig := .inductive ι₀) ι).toHeadRen ∧
    (∀ occ rc', B₁'.coord occ = some rc' →
      B₁.coord occ = some (roleCoordMapHead (SigsEmb.keep (sig := .inductive ι₀) ι).toHeadRen rc')) := by
  have hRcThere : ∀ rc' : RoleCoord (ζ := ζ'),
      roleCoordMapHead (SigsEmb.keep (sig := .inductive ι₀) ι).toHeadRen (rc'.map (.step .refl)) =
      (roleCoordMapHead ι.toHeadRen rc').map (.step .refl) := by
    intro rc'; cases rc' <;> rfl
  have hResMap : ∀ n occ,
      (extendBindingSnocInd B' I' dec' g₁ (maskWorld W₁ S_drop) rows hRoleInj).resolve n = some occ →
      (extendBindingSnocInd B (inductiveMapHead ι.toHeadRen I')
        (indBlockDecorMapHead (E₂ := E.snoc (.inductive (inductiveMapHead ι.toHeadRen I')))
          (SigsEmb.keep (sig := .inductive ι₀) ι).toHeadRen dec')
        g₁ W₁ rows hRoleInj).resolve n = some occ := by
    intro n occ h
    change (match lookupNewOcc rows n with | some o => some o | none => B'.resolve n) = some occ at h
    change (match lookupNewOcc rows n with | some o => some o | none => B.resolve n) = some occ
    cases hl : lookupNewOcc rows n with
    | some o => rw [hl] at h; exact h
    | none => rw [hl] at h; exact hResSame n occ h
  have hCoMap : ∀ occ rc',
      (extendBindingSnocInd B' I' dec' g₁ (maskWorld W₁ S_drop) rows hRoleInj).coord occ = some rc' →
      (extendBindingSnocInd B (inductiveMapHead ι.toHeadRen I')
        (indBlockDecorMapHead (E₂ := E.snoc (.inductive (inductiveMapHead ι.toHeadRen I')))
          (SigsEmb.keep (sig := .inductive ι₀) ι).toHeadRen dec')
        g₁ W₁ rows hRoleInj).coord occ =
        some (roleCoordMapHead (SigsEmb.keep (sig := .inductive ι₀) ι).toHeadRen rc') := by
    intro occ rc' h
    change (match lookupNewRole rows occ with
      | some role => some role.toRoleCoord
      | none => (B'.coord occ).map (RoleCoord.map (.step .refl))) = some rc' at h
    change (match lookupNewRole rows occ with
      | some role => some role.toRoleCoord
      | none => (B.coord occ).map (RoleCoord.map (.step .refl))) = _
    cases hl : lookupNewRole rows occ with
    | some role =>
      rw [hl] at h; cases h
      simp only [SigsEmb.toHeadRen_keep, IndBlockRole.toRoleCoord_mapHead]
    | none =>
      rw [hl] at h
      simp only [Option.map_eq_some_iff] at h ⊢
      obtain ⟨rc₀', hco₀', rfl⟩ := h
      exact ⟨roleCoordMapHead ι.toHeadRen rc₀', hCoSame occ rc₀' hco₀', (hRcThere rc₀').symm⟩
  refine ⟨⟨?_, fun n occ rc' hres hco => ⟨occ, hResMap n occ hres, hCoMap occ rc' hco⟩, ?_,
    fun sp occ rc' hsup hco =>
      ⟨occ, supportOf_map_mask hResMap sp occ hsup, hCoMap occ rc' hco⟩⟩, hCoMap⟩
  · change Head.there (ι.toHeadRen.apply (Head.here.map pre'.sigs)) =
      Head.there (Head.here.map pre.sigs)
    exact congrArg Head.there hBM.1
  · intro ι₁ η' d' hdec
    cases η' with
    | here =>
      change some dec' = some d' at hdec
      cases hdec; rfl
    | there η₀' =>
      change (B'.indDecor η₀').map (IndBlockDecor.map (E₁ := E') (E₂ := E'.snoc (.inductive I')) (.step .refl)) = some d' at hdec
      change (B.indDecor (ι.toHeadRen.apply η₀')).map
        (IndBlockDecor.map (E₁ := E) (E₂ := E.snoc (.inductive (inductiveMapHead ι.toHeadRen I'))) (.step .refl)) = _
      cases h0 : B'.indDecor η₀' with
      | none => rw [h0] at hdec; cases hdec
      | some dec₀' =>
        rw [h0] at hdec; cases hdec
        rw [hBM.2.2.1 η₀' dec₀' h0]
        change some ((indBlockDecorMapHead ι.toHeadRen dec₀').map
          (E₁ := E) (E₂ := E.snoc (.inductive (inductiveMapHead ι.toHeadRen I'))) (.step .refl)) = _
        congr 1
        cases dec₀'
        simp only [IndBlockDecor.map, indBlockDecorMapHead]
        congr 1; funext s c
        rw [Ctx.map_eq_mapHead, Ctx.map_eq_mapHead, Ctx.mapHead_comp, Ctx.mapHead_comp]; rfl

/-- Lift `WorldAgreesC` on the full world `L` across a flagged / physical-only step where
every newly added row is unsafe/partial and `E`, `B` stay unchanged. -/
private theorem worldAgrees_full_unchanged {S₁ S₂ : RawState} {newNames : U32 → Prop}
    {L₀ : LogicalWorld}
    (hAgrees : WorldAgreesC S₁.W S₁.g (fun _ => True) L₀)
    (hSupportEq : L₀.B.support = supportOf S₁.g S₁.W L₀.B.resolve)
    (hLnd : L₀.nodes = S₁.nodes) (hLlev : L₀.srcLevels = S₁.srcLevels)
    (hMono : RawStepMono S₁ S₂ newNames)
    (hFlagged : ∀ n d, newNames n → S₂.W.decl n = some d → ¬ d.Safe) :
    let L₁ := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B S₂.nodes S₂.srcLevels List.nil .nil false false
    WorldAgreesC S₂.W S₂.g (fun _ => True) L₁ ∧
    L₀.B.support = supportOf S₂.g S₂.W L₀.B.resolve := by
  have hSafeBack : ∀ n d, S₂.W.decl n = some d → d.Safe → S₁.W.decl n = some d := by
    intro n d hd hs
    rcases hMono.2.1 n d hd with h1 | hnew
    · exact h1
    · exact (hFlagged n d hnew hd hs).elim
  have hSupEq : L₀.B.support = supportOf S₂.g S₂.W L₀.B.resolve := by
    rw [hSupportEq]
    funext sp
    cases hg1 : S₁.g.resolve sp with
    | some n =>
      have hg2 := hMono.2.2.2.2.2.2.2.2.2.1 sp n hg1
      cases hd1 : S₁.W.decl n with
      | some d =>
        simp only [supportOf, hg1, hg2, hd1, hMono.1 n d hd1]
      | none =>
        cases hd2 : S₂.W.decl n with
        | none => simp only [supportOf, hg1, hg2, hd1, hd2]
        | some d =>
          have hnew : newNames n := by
            rcases hMono.2.1 n d hd2 with h1 | hnew
            · rw [hd1] at h1; cases h1
            · exact hnew
          have hns : ¬ (d.unsafe_ = false ∧ d.partial_ = false) := hFlagged n d hnew hd2
          simp only [supportOf, hg1, hg2, hd1, hd2, ite_eq_right hns]
    | none =>
      cases hg2 : S₂.g.resolve sp with
      | none => simp only [supportOf, hg1, hg2]
      | some n =>
        have hnone := hMono.2.2.2.2.2.2.2.2.2.2.1 sp n hg2 hg1
        cases hd2 : S₂.W.decl n with
        | none => simp only [supportOf, hg1, hg2, hd2]
        | some d =>
          have hnew : newNames n := by
            rcases hMono.2.1 n d hd2 with h1 | hnew
            · rw [hnone] at h1; cases h1
            · exact hnew
          have hns : ¬ (d.unsafe_ = false ∧ d.partial_ = false) := hFlagged n d hnew hd2
          simp only [supportOf, hg1, hg2, hd2, ite_eq_right hns]
  have hBExt : BindingTableExtends L₀.B L₀.B .refl :=
    ⟨rfl, fun _ _ h => h,
     fun _ rc h => by change L₀.B.coord _ = some (rc.map .refl); rw [roleCoord_map_refl]; exact h,
     fun _ _ h => h, fun _ d h => by rw [indBlockDecor_map_refl]; exact h⟩
  have hndMono : ∀ e nd, L₀.nodes e = some nd → S₂.nodes e = some nd := by
    rw [hLnd]; exact hMono.2.2.2.1
  have hlevMono : ∀ l u, L₀.srcLevels l = some u → S₂.srcLevels l = some u := by
    rw [hLlev]; exact hMono.2.2.2.2.1
  have hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι))
      (dec₁ : IndBlockDecor L₀.E (η.map .refl)),
      L₀.B.indDecor (η.map .refl) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map .refl := by
    intro ι η dec₁ h
    exact ⟨dec₁, h, (indBlockDecor_map_refl dec₁).symm⟩
  have hResSafe : ∀ n occ, L₀.B.resolve n = some occ → ∃ d, S₂.W.decl n = some d ∧ d.Safe := by
    intro n occ hres
    obtain ⟨d, hd1, hs⟩ := hAgrees.resolveSafe n occ hres
    exact ⟨d, hMono.1 n d hd1, hs⟩
  have hResFoot : ∀ n d, CFootprint S₂.W S₂.g (fun _ => True) n → S₂.W.decl n = some d → d.Safe →
      ∃ occ, L₀.B.resolve n = some occ := by
    intro n d _ hd hs
    exact hAgrees.resolvesSafeFoot n d (.ofKey trivial) (hSafeBack n d hd hs) hs
  have hOldSafe : ∀ n d occ, S₂.W.decl n = some d → L₀.B.resolve n = some occ →
      S₁.W.decl n = some d := by
    intro n d occ hd hres
    obtain ⟨d₁, hd1, _⟩ := hAgrees.resolveSafe n occ hres
    have hd2 := hMono.1 n d₁ hd1
    rw [hd] at hd2; cases hd2; exact hd1
  refine ⟨worldAgrees_extend_step hAgrees .refl hBExt hndMono hlevMono hdecInj
    (fun n d occ hd hres => .inl ⟨hOldSafe n d occ hd hres, hres⟩)
    hResSafe hResFoot
    (by rw [hSupEq]; exact supportOf_spellingsAgree _ _ _ (fun n d hd hs => hResFoot n d (.ofKey trivial) hd hs))
    hMono.2.2.2.2.2.2.2.2.1
    (fun e nd h => (hMono.2.2.2.2.2.1 e nd).mp h)
    (fun e nd h => (hMono.2.2.2.2.2.1 e nd).mpr h)
    (fun n d occ ι η sSort c hd hres hco =>
      hAgrees.ctorCoordKind n d occ η sSort c (hOldSafe n d occ hd hres) hres hco)
    hMono.2.2.2.2.2.2.1 hMono.2.2.2.2.2.2.2.1 ?_ ?_ hAgrees.propProjMotiveOK, hSupEq⟩
  · have hOldSp : ∀ sp n d, S₂.g.resolve sp = some n → S₂.W.decl n = some d → d.Safe →
        S₁.g.resolve sp = some n ∧ ∃ d₀, S₁.W.decl n = some d₀ ∧ d₀.Safe := by
      intro sp n d hg2 hd2 hs
      have hd1 := hSafeBack n d hd2 hs
      cases hg1 : S₁.g.resolve sp with
      | none =>
        have hnone := hMono.2.2.2.2.2.2.2.2.2.2.1 sp n hg2 hg1
        rw [hnone] at hd1; cases hd1
      | some m =>
        have hm := hMono.2.2.2.2.2.2.2.2.2.1 sp m hg1
        rw [hg2] at hm; cases hm; exact ⟨rfl, d, hd1, hs⟩
    exact reservedBuiltins_lift_step (L₁ := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
        S₂.nodes S₂.srcLevels List.nil .nil false false) hAgrees .refl hBExt
      (fun n d hg hd hs => .inl (hOldSp `Nat n d hg hd hs))
      (fun n d hg hd hs => .inl (hOldSp `Nat.zero n d hg hd hs))
      (fun n d hg hd hs => .inl (hOldSp `Nat.succ n d hg hd hs))
      (fun n d hg hd hs => .inl (hOldSp `Bool n d hg hd hs))
  · exact nativeSound_lift_step (L₁ := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
        S₂.nodes S₂.srcLevels List.nil .nil false false) hAgrees .refl hBExt
      (fun cname op x y r occ rc hcls hop hauth hnr hres hco => by
        obtain ⟨d, hd1, _⟩ := hAgrees.resolveSafe cname occ hres
        have hd2 := hMono.1 cname d hd1
        have hcls1 : S₁.W.ClassIs cname .Definition := by
          refine ⟨?_, hcls.2⟩
          have h1 := hcls.1
          simp only [World.cls, hd2] at h1
          simp only [World.cls, hd1, h1]
        have ⟨hop1, hauth1⟩ := hMono.2.2.2.2.2.2.2.2.2.2.2.1 cname d hd1
        have hnr1 : NativeResult S₁.W op x y r := by
          have hResBack : ∀ {slot₂ slot₁ : Option U32} {sp : Lean.Name} {b : U32},
              slot₂ = S₂.g.resolve sp → slot₁ = S₁.g.resolve sp →
              S₂.W.ReservedSafe slot₂ b → S₁.W.ReservedSafe slot₁ b := by
            intro slot₂ slot₁ sp b h2 h1 ⟨hs2, db, hdb2, hsb⟩
            have hdb1 := hSafeBack b db hdb2 hsb
            have hg2 : S₂.g.resolve sp = some b := h2.symm.trans hs2
            have hg1 : S₁.g.resolve sp = some b := by
              cases hg : S₁.g.resolve sp with
              | none =>
                have hnone := hMono.2.2.2.2.2.2.2.2.2.2.1 sp b hg2 hg
                rw [hnone] at hdb1; cases hdb1
              | some m =>
                have hm := hMono.2.2.2.2.2.2.2.2.2.1 sp m hg
                rw [hg2] at hm; cases hm; rfl
            exact ⟨h1.trans hg1, db, hdb1, hsb⟩
          have hNamedBack : ∀ {b : U32} {db : DeclInfo}, S₁.W.decl b = some db →
              ∀ {us r}, S₂.W.Named b us r → S₁.W.Named b us r := by
            intro b db hdb1 us r hNm
            have hdb2 := hMono.1 b db hdb1
            simpa only [World.Named, World.ClassFits, World.cls, hdb1, hdb2] using hNm
          have hkm₁ := hAgrees.knownMatch
          have hkm₂ := hMono.2.2.2.2.2.2.2.2.1
          cases op <;> simp only [NativeResult] at hnr ⊢
          all_goals try exact hnr
          · by_cases hxy : (x == y) = true
            · simp only [ite_eq_left hxy] at hnr ⊢
              obtain ⟨b, hRS, hNm⟩ := hnr
              have hRS1 := hResBack hkm₂.bool_true hkm₁.bool_true hRS
              have ⟨_, db, hdb1, _⟩ := hRS1
              exact ⟨b, hRS1, hNamedBack hdb1 hNm⟩
            · simp only [ite_eq_right hxy] at hnr ⊢
              obtain ⟨b, hRS, hNm⟩ := hnr
              have hRS1 := hResBack hkm₂.bool_false hkm₁.bool_false hRS
              have ⟨_, db, hdb1, _⟩ := hRS1
              exact ⟨b, hRS1, hNamedBack hdb1 hNm⟩
          · by_cases hxy : x ≤ y
            · simp only [ite_eq_left hxy] at hnr ⊢
              obtain ⟨b, hRS, hNm⟩ := hnr
              have hRS1 := hResBack hkm₂.bool_true hkm₁.bool_true hRS
              have ⟨_, db, hdb1, _⟩ := hRS1
              exact ⟨b, hRS1, hNamedBack hdb1 hNm⟩
            · simp only [ite_eq_right hxy] at hnr ⊢
              obtain ⟨b, hRS, hNm⟩ := hnr
              have hRS1 := hResBack hkm₂.bool_false hkm₁.bool_false hRS
              have ⟨_, db, hdb1, _⟩ := hRS1
              exact ⟨b, hRS1, hNamedBack hdb1 hNm⟩
        exact .inl ⟨rc, hcls1, hop1.symm.trans hop, hauth1.mp hauth, hnr1, hres, hco,
          (roleCoord_map_refl rc).symm⟩)

private theorem nativeResult_full_step_back {S₁ S₂ : RawState}
    {newNames : U32 → Prop}
    (hMono : RawStepMono S₁ S₂ newNames)
    (hkm₁ : GenKnownMatch S₁.W S₁.g)
    (hNotBool : ∀ n, newNames n → S₂.g.resolve `Bool.true ≠ some n ∧ S₂.g.resolve `Bool.false ≠ some n)
    {op : native.Op} {x y : Nat} {r : CVal}
    (hNR : NativeResult S₂.W op x y r) :
    NativeResult S₁.W op x y r := by
  have hResBack : ∀ {slot₂ slot₁ : Option U32} {sp : Lean.Name} {b : U32},
      (∀ n, newNames n → S₂.g.resolve sp ≠ some n) →
      slot₂ = S₂.g.resolve sp → slot₁ = S₁.g.resolve sp →
      S₂.W.ReservedSafe slot₂ b → S₁.W.ReservedSafe slot₁ b := by
    intro slot₂ slot₁ sp b hnot h2 h1 ⟨hs2, db, hdb2, hsb⟩
    have hg2 : S₂.g.resolve sp = some b := h2.symm.trans hs2
    have hdb1 : S₁.W.decl b = some db := by
      rcases hMono.2.1 b db hdb2 with h1' | hnew
      · exact h1'
      · exact (hnot b hnew hg2).elim
    have hg1 : S₁.g.resolve sp = some b := by
      cases hg : S₁.g.resolve sp with
      | none =>
        have hnone := hMono.2.2.2.2.2.2.2.2.2.2.1 sp b hg2 hg
        rw [hnone] at hdb1; cases hdb1
      | some m =>
        have hm := hMono.2.2.2.2.2.2.2.2.2.1 sp m hg
        rw [hg2] at hm; cases hm; rfl
    exact ⟨h1.trans hg1, db, hdb1, hsb⟩
  have hNamedBack : ∀ {b : U32} {db : DeclInfo}, S₁.W.decl b = some db →
      ∀ {us r}, S₂.W.Named b us r → S₁.W.Named b us r := by
    intro b db hdb1 us r hNm
    have hdb2 := hMono.1 b db hdb1
    simpa only [World.Named, World.ClassFits, World.cls, hdb1, hdb2] using hNm
  have hkm₂ := hMono.2.2.2.2.2.2.2.2.1
  cases op <;> simp only [NativeResult] at hNR ⊢
  all_goals try exact hNR
  · by_cases hxy : (x == y) = true
    · simp only [ite_eq_left hxy] at hNR ⊢
      obtain ⟨b, hRS, hNm⟩ := hNR
      have hRS1 := hResBack (fun n hn => (hNotBool n hn).1) hkm₂.bool_true hkm₁.bool_true hRS
      have ⟨_, db, hdb1, _⟩ := hRS1
      exact ⟨b, hRS1, hNamedBack hdb1 hNm⟩
    · simp only [ite_eq_right hxy] at hNR ⊢
      obtain ⟨b, hRS, hNm⟩ := hNR
      have hRS1 := hResBack (fun n hn => (hNotBool n hn).2) hkm₂.bool_false hkm₁.bool_false hRS
      have ⟨_, db, hdb1, _⟩ := hRS1
      exact ⟨b, hRS1, hNamedBack hdb1 hNm⟩
  · by_cases hxy : x ≤ y
    · simp only [ite_eq_left hxy] at hNR ⊢
      obtain ⟨b, hRS, hNm⟩ := hNR
      have hRS1 := hResBack (fun n hn => (hNotBool n hn).1) hkm₂.bool_true hkm₁.bool_true hRS
      have ⟨_, db, hdb1, _⟩ := hRS1
      exact ⟨b, hRS1, hNamedBack hdb1 hNm⟩
    · simp only [ite_eq_right hxy] at hNR ⊢
      obtain ⟨b, hRS, hNm⟩ := hNR
      have hRS1 := hResBack (fun n hn => (hNotBool n hn).2) hkm₂.bool_false hkm₁.bool_false hRS
      have ⟨_, db, hdb1, _⟩ := hRS1
      exact ⟨b, hRS1, hNamedBack hdb1 hNm⟩

private theorem nativeResult_mask_step_back {S₁ S₂ : RawState} {Keep : Occurrence → Bool}
    {newNames : U32 → Prop}
    (hMono : RawStepMono S₁ S₂ newNames)
    (hkm₁ : GenKnownMatch S₁.W S₁.g)
    (hNotBool : ∀ n, newNames n → S₂.g.resolve `Bool.true ≠ some n ∧ S₂.g.resolve `Bool.false ≠ some n)
    {op : native.Op} {x y : Nat} {r : CVal}
    (hNR : NativeResult (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)) op x y r) :
    NativeResult (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)) op x y r := by
  have hResBack : ∀ {slot₂ slot₁ : Option U32} {sp : Lean.Name} {b : U32},
      (∀ n, newNames n → S₂.g.resolve sp ≠ some n) →
      slot₂ = S₂.g.resolve sp → slot₁ = S₁.g.resolve sp →
      (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).ReservedSafe slot₂ b →
      (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).ReservedSafe slot₁ b := by
    intro slot₂ slot₁ sp b hnot h2 h1 ⟨hs2, db, hdb2, hsb⟩
    have hg2 : S₂.g.resolve sp = some b := h2.symm.trans hs2
    have hNotNew : ¬ newNames b := fun hn => hnot b hn hg2
    have hDropEq : dropOfKeep S₂.resOcc Keep b = dropOfKeep S₁.resOcc Keep b := by
      simp [dropOfKeep, KeepName, hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b hNotNew]
    by_cases hsd : dropOfKeep S₁.resOcc Keep b = true
    · simp [maskWorld, hDropEq, hsd] at hdb2
    · simp only [maskWorld, hDropEq, ite_eq_right hsd] at hdb2
      have hdb1 : S₁.W.decl b = some db := by
        rcases hMono.2.1 b db hdb2 with h1' | hnew
        · exact h1'
        · exact (hNotNew hnew).elim
      have hg1 : S₁.g.resolve sp = some b := by
        cases hg : S₁.g.resolve sp with
        | none =>
          have hnone := hMono.2.2.2.2.2.2.2.2.2.2.1 sp b hg2 hg
          rw [hnone] at hdb1; cases hdb1
        | some m =>
          have hm := hMono.2.2.2.2.2.2.2.2.2.1 sp m hg
          rw [hg2] at hm; cases hm; rfl
      exact ⟨h1.trans hg1, db, by simp [maskWorld, ite_eq_right hsd, hdb1], hsb⟩
  have hNamedBack : ∀ {b : U32} {db : DeclInfo},
      (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl b = some db →
      ¬ newNames b →
      ∀ {us r}, (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).Named b us r →
        (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).Named b us r := by
    intro b db hdb1 hNotNew us r hNm
    have hDropEq : dropOfKeep S₂.resOcc Keep b = dropOfKeep S₁.resOcc Keep b := by
      simp [dropOfKeep, KeepName, hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b hNotNew]
    have hdb2 : (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl b = some db := by
      by_cases hsd : dropOfKeep S₁.resOcc Keep b = true
      · simp [maskWorld, hsd] at hdb1
      · simp only [maskWorld, ite_eq_right hsd] at hdb1
        simp only [maskWorld, hDropEq, ite_eq_right hsd]
        exact hMono.1 b db hdb1
    simpa only [World.Named, World.ClassFits, World.cls, hdb1, hdb2] using hNm
  have hkm₂ := hMono.2.2.2.2.2.2.2.2.1
  cases op <;> simp only [NativeResult] at hNR ⊢
  all_goals try exact hNR
  · by_cases hxy : (x == y) = true
    · simp only [ite_eq_left hxy] at hNR ⊢
      obtain ⟨b, hRS, hNm⟩ := hNR
      have hRS1 := hResBack (fun n hn => (hNotBool n hn).1) hkm₂.bool_true hkm₁.bool_true hRS
      have ⟨_, db, hdb1, _⟩ := hRS1
      have hnb : ¬ newNames b := fun hn => (hNotBool b hn).1 (hkm₂.bool_true.symm.trans hRS.1)
      exact ⟨b, hRS1, hNamedBack hdb1 hnb hNm⟩
    · simp only [ite_eq_right hxy] at hNR ⊢
      obtain ⟨b, hRS, hNm⟩ := hNR
      have hRS1 := hResBack (fun n hn => (hNotBool n hn).2) hkm₂.bool_false hkm₁.bool_false hRS
      have ⟨_, db, hdb1, _⟩ := hRS1
      have hnb : ¬ newNames b := fun hn => (hNotBool b hn).2 (hkm₂.bool_false.symm.trans hRS.1)
      exact ⟨b, hRS1, hNamedBack hdb1 hnb hNm⟩
  · by_cases hxy : x ≤ y
    · simp only [ite_eq_left hxy] at hNR ⊢
      obtain ⟨b, hRS, hNm⟩ := hNR
      have hRS1 := hResBack (fun n hn => (hNotBool n hn).1) hkm₂.bool_true hkm₁.bool_true hRS
      have ⟨_, db, hdb1, _⟩ := hRS1
      have hnb : ¬ newNames b := fun hn => (hNotBool b hn).1 (hkm₂.bool_true.symm.trans hRS.1)
      exact ⟨b, hRS1, hNamedBack hdb1 hnb hNm⟩
    · simp only [ite_eq_right hxy] at hNR ⊢
      obtain ⟨b, hRS, hNm⟩ := hNR
      have hRS1 := hResBack (fun n hn => (hNotBool n hn).2) hkm₂.bool_false hkm₁.bool_false hRS
      have ⟨_, db, hdb1, _⟩ := hRS1
      have hnb : ¬ newNames b := fun hn => (hNotBool b hn).2 (hkm₂.bool_false.symm.trans hRS.1)
      exact ⟨b, hRS1, hNamedBack hdb1 hnb hNm⟩

private theorem exprDenotes_unique_defeq_closed {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {e : U32} {e₁ e₂ T : Expr ζ ps.length 0}
    (h1 : ExprDenotes E .all B nodes srcLevels ps hnd .nil (fun _ => none) e e₁)
    (h2 : ExprDenotes E .all B nodes srcLevels ps hnd .nil (fun _ => none) e e₂)
    (hty : E[.nil] ⊢ e₁ : T) :
    E[.nil] ⊢ e₁ ≡ e₂ : T := by
  let L := LogicalWorld.mk ζ E hE pre B nodes srcLevels ps hnd false false
  have hSubElim : ∀ x : Expr ζ ps.length 0, x.subst Fin.elim0 = x := fun x => by
    have hEq : (Fin.elim0 : Subst ζ ps.length 0 0) = Subst.id := funext fun v => v.elim0
    rw [hEq, Expr.subst_id]
  have h := exprDenotes_unique_defeq (L := L) (Γ := .nil) (Ξ := .nil) (sub := Fin.elim0)
    .nil CtxEquiv.nil (fun v => v.elim0) h1 h2 (by rwa [hSubElim])
  rwa [hSubElim, hSubElim] at h

private theorem lift_eqAt_snoc {ζ : Sigs} {sig : Sig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre} {e : Entry ζ sig}
    {B₁ : BindingTable (E.snoc e) pre.step}
    (hext : BindingTableExtends B B₁ (.step .refl))
    {S₁ S₂ : RawState} (hEq : S₂.eqAt = S₁.eqAt)
    (hOld : ∀ nEq occEq, S₁.eqAt nEq occEq →
      ∃ ηeq : Head ζ (.inductive Eq.sig),
        B.resolve nEq = some occEq ∧ B.coord occEq = some (.ind ηeq ⟨0, by decide⟩) ∧
        (E.get ηeq).block = Eq.block) :
    ∀ nEq occEq, S₂.eqAt nEq occEq →
      ∃ ηeq : Head (ζ.snoc sig) (.inductive Eq.sig),
        B₁.resolve nEq = some occEq ∧ B₁.coord occEq = some (.ind ηeq ⟨0, by decide⟩) ∧
        ((E.snoc e).get ηeq).block = Eq.block := by
  intro nEq occEq h
  rw [hEq] at h
  obtain ⟨ηeq, hres, hco, hblk⟩ := hOld nEq occEq h
  refine ⟨.there ηeq, hext.resolve_mono _ _ hres, hext.coord_mono _ _ hco, ?_⟩
  cases hget : E.get ηeq with
  | «inductive» I =>
    rw [hget] at hblk; dsimp only [Entry.block] at hblk; subst hblk
    simp only [Env.get, hget, Entry.map, Entry.block, inductive_map_eq_mapHead, eq_block_mapHead]

private theorem lift_quotAt_snoc {ζ : Sigs} {sig : Sig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre} {e : Entry ζ sig}
    {B₁ : BindingTable (E.snoc e) pre.step}
    (hext : BindingTableExtends B B₁ (.step .refl))
    {S₁ S₂ : RawState} (hEq : S₂.quotAt = S₁.quotAt)
    (hOld : ∀ nQ occQ nEq occEq, S₁.quotAt nQ occQ nEq occEq →
      ∃ ηq : Head ζ .quot,
        B.resolve nQ = some occQ ∧ B.coord occQ = some (.quotTy ηq) ∧
        B.resolve nEq = some occEq ∧ B.coord occEq = some (.ind (E.get ηq).eqHead ⟨0, by decide⟩)) :
    ∀ nQ occQ nEq occEq, S₂.quotAt nQ occQ nEq occEq →
      ∃ ηq : Head (ζ.snoc sig) .quot,
        B₁.resolve nQ = some occQ ∧ B₁.coord occQ = some (.quotTy ηq) ∧
        B₁.resolve nEq = some occEq ∧ B₁.coord occEq = some (.ind ((E.snoc e).get ηq).eqHead ⟨0, by decide⟩) := by
  intro nQ occQ nEq occEq h
  rw [hEq] at h
  obtain ⟨ηq, h1, h2, h3, h4⟩ := hOld nQ occQ nEq occEq h
  refine ⟨.there ηq, hext.resolve_mono _ _ h1, hext.coord_mono _ _ h2,
    hext.resolve_mono _ _ h3, ?_⟩
  have hco := hext.coord_mono _ _ h4
  cases hget : E.get ηq with
  | quot ηeq =>
    rw [hget] at hco
    have hMapEq : Head.map (Env.Prefix.step (E₁ := E) (entry := e) Env.Prefix.refl).sigs ηeq = .there ηeq := rfl
    simpa only [Env.get, hget, Entry.map, Entry.eqHead, RoleCoord.map, Head.map, id_eq, hMapEq] using hco

private theorem lift_quotMkAt_snoc {ζ : Sigs} {sig : Sig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre} {e : Entry ζ sig}
    {B₁ : BindingTable (E.snoc e) pre.step}
    (hext : BindingTableExtends B B₁ (.step .refl))
    {S₁ S₂ : RawState} (hEq : S₂.quotMkAt = S₁.quotMkAt)
    (hOld : ∀ nMk occMk nQ occQ, S₁.quotMkAt nMk occMk nQ occQ →
      ∃ ηq : Head ζ .quot,
        B.resolve nQ = some occQ ∧ B.coord occQ = some (.quotTy ηq) ∧
        B.resolve nMk = some occMk ∧ B.coord occMk = some (.quotMk ηq)) :
    ∀ nMk occMk nQ occQ, S₂.quotMkAt nMk occMk nQ occQ →
      ∃ ηq : Head (ζ.snoc sig) .quot,
        B₁.resolve nQ = some occQ ∧ B₁.coord occQ = some (.quotTy ηq) ∧
        B₁.resolve nMk = some occMk ∧ B₁.coord occMk = some (.quotMk ηq) := by
  intro nMk occMk nQ occQ h
  rw [hEq] at h
  obtain ⟨ηq, h1, h2, h3, h4⟩ := hOld nMk occMk nQ occQ h
  exact ⟨.there ηq, hext.resolve_mono _ _ h1, hext.coord_mono _ _ h2,
    hext.resolve_mono _ _ h3, hext.coord_mono _ _ h4⟩

private theorem lift_eqAt_snoc_keep {ζ : Sigs} {sig : Sig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre} {e : Entry ζ sig}
    {B₁ : BindingTable (E.snoc e) pre.step}
    (hext : BindingTableExtends B B₁ (.step .refl))
    {S₁ S₂ : RawState} {Keep : Occurrence → Bool} (hEq : S₂.eqAt = S₁.eqAt)
    (hOld : ∀ nEq occEq, S₁.eqAt nEq occEq → Keep occEq = true →
      ∃ ηeq : Head ζ (.inductive Eq.sig),
        B.resolve nEq = some occEq ∧ B.coord occEq = some (.ind ηeq ⟨0, by decide⟩) ∧
        (E.get ηeq).block = Eq.block) :
    ∀ nEq occEq, S₂.eqAt nEq occEq → Keep occEq = true →
      ∃ ηeq : Head (ζ.snoc sig) (.inductive Eq.sig),
        B₁.resolve nEq = some occEq ∧ B₁.coord occEq = some (.ind ηeq ⟨0, by decide⟩) ∧
        ((E.snoc e).get ηeq).block = Eq.block := by
  intro nEq occEq h hk
  rw [hEq] at h
  obtain ⟨ηeq, hres, hco, hblk⟩ := hOld nEq occEq h hk
  refine ⟨.there ηeq, hext.resolve_mono _ _ hres, hext.coord_mono _ _ hco, ?_⟩
  cases hget : E.get ηeq with
  | «inductive» I =>
    rw [hget] at hblk; dsimp only [Entry.block] at hblk; subst hblk
    simp only [Env.get, hget, Entry.map, Entry.block, inductive_map_eq_mapHead, eq_block_mapHead]

private theorem lift_quotAt_snoc_keep {ζ : Sigs} {sig : Sig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre} {e : Entry ζ sig}
    {B₁ : BindingTable (E.snoc e) pre.step}
    (hext : BindingTableExtends B B₁ (.step .refl))
    {S₁ S₂ : RawState} {Keep : Occurrence → Bool} (hEq : S₂.quotAt = S₁.quotAt)
    (hOld : ∀ nQ occQ nEq occEq, S₁.quotAt nQ occQ nEq occEq → Keep occQ = true →
      ∃ ηq : Head ζ .quot,
        B.resolve nQ = some occQ ∧ B.coord occQ = some (.quotTy ηq) ∧
        B.resolve nEq = some occEq ∧ B.coord occEq = some (.ind (E.get ηq).eqHead ⟨0, by decide⟩)) :
    ∀ nQ occQ nEq occEq, S₂.quotAt nQ occQ nEq occEq → Keep occQ = true →
      ∃ ηq : Head (ζ.snoc sig) .quot,
        B₁.resolve nQ = some occQ ∧ B₁.coord occQ = some (.quotTy ηq) ∧
        B₁.resolve nEq = some occEq ∧ B₁.coord occEq = some (.ind ((E.snoc e).get ηq).eqHead ⟨0, by decide⟩) := by
  intro nQ occQ nEq occEq h hk
  rw [hEq] at h
  obtain ⟨ηq, h1, h2, h3, h4⟩ := hOld nQ occQ nEq occEq h hk
  refine ⟨.there ηq, hext.resolve_mono _ _ h1, hext.coord_mono _ _ h2,
    hext.resolve_mono _ _ h3, ?_⟩
  have hco := hext.coord_mono _ _ h4
  cases hget : E.get ηq with
  | quot ηeq =>
    rw [hget] at hco
    have hMapEq : Head.map (Env.Prefix.step (E₁ := E) (entry := e) Env.Prefix.refl).sigs ηeq = .there ηeq := rfl
    simpa only [Env.get, hget, Entry.map, Entry.eqHead, RoleCoord.map, Head.map, id_eq, hMapEq] using hco

private theorem lift_quotMkAt_snoc_keep {ζ : Sigs} {sig : Sig} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre} {e : Entry ζ sig}
    {B₁ : BindingTable (E.snoc e) pre.step}
    (hext : BindingTableExtends B B₁ (.step .refl))
    {S₁ S₂ : RawState} {Keep : Occurrence → Bool} (hEq : S₂.quotMkAt = S₁.quotMkAt)
    (hOld : ∀ nMk occMk nQ occQ, S₁.quotMkAt nMk occMk nQ occQ → Keep occMk = true →
      ∃ ηq : Head ζ .quot,
        B.resolve nQ = some occQ ∧ B.coord occQ = some (.quotTy ηq) ∧
        B.resolve nMk = some occMk ∧ B.coord occMk = some (.quotMk ηq)) :
    ∀ nMk occMk nQ occQ, S₂.quotMkAt nMk occMk nQ occQ → Keep occMk = true →
      ∃ ηq : Head (ζ.snoc sig) .quot,
        B₁.resolve nQ = some occQ ∧ B₁.coord occQ = some (.quotTy ηq) ∧
        B₁.resolve nMk = some occMk ∧ B₁.coord occMk = some (.quotMk ηq) := by
  intro nMk occMk nQ occQ h hk
  rw [hEq] at h
  obtain ⟨ηq, h1, h2, h3, h4⟩ := hOld nMk occMk nQ occQ h hk
  exact ⟨.there ηq, hext.resolve_mono _ _ h1, hext.coord_mono _ _ h2,
    hext.resolve_mono _ _ h3, hext.coord_mono _ _ h4⟩

theorem exprDenotes_const_nil_inv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e cname : U32} {us : expr_ast.universe_args.UniverseArgs}
    {t : Expr ζ ps.length n}
    (hNode : nodes e.val = some (.Const cname us))
    (hUs : UniverseArgs.toList us = List.nil)
    (h : ExprDenotes E .all B nodes srcLevels ps hnd Ξ φ e t) :
    ∃ (occ : Occurrence) (rc : RoleCoord (ζ := ζ)) (t₀ : Expr ζ ps.length 0),
      B.resolve cname = some occ ∧ B.coord occ = some rc ∧
      denoteCoord E B rc List.nil = some t₀ ∧ t = t₀.wkClosed := by
  cases h with
  | const h1 hres hco hus hden =>
    rw [hNode] at h1; cases h1
    rw [hUs] at hus; cases hus
    exact ⟨_, _, _, hres, hco, hden, rfl⟩
  | _ => simp_all

private theorem nativeResult_lift_from_mask {W : World} {S_drop : U32 → Bool}
    {op : native.Op} {x y : Nat} {r : CVal}
    (h : NativeResult (maskWorld W S_drop) op x y r) :
    NativeResult W op x y r := by
  have hDeclSub : ∀ n d, (maskWorld W S_drop).decl n = some d → W.decl n = some d := by
    intro n d hd; simp only [maskWorld] at hd; split at hd <;> [cases hd; exact hd]
  have hRes : ∀ {slot : Option U32} {b : U32},
      (maskWorld W S_drop).ReservedSafe slot b → W.ReservedSafe slot b := by
    rintro slot b ⟨h1, d, hd, hs⟩; exact ⟨h1, d, hDeclSub b d hd, hs⟩
  have hNm : ∀ {b : U32} {d : DeclInfo}, (maskWorld W S_drop).decl b = some d →
      ∀ {us r}, (maskWorld W S_drop).Named b us r → W.Named b us r := by
    intro b d hd us r hnm
    have hdW := hDeclSub b d hd
    simpa only [World.Named, World.ClassFits, World.cls, hd, hdW] using hnm
  cases op <;> simp only [NativeResult] at h ⊢
  all_goals try exact h
  · by_cases hxy : (x == y) = true
    · simp only [ite_eq_left hxy] at h ⊢
      obtain ⟨b, hRS, hN⟩ := h; have ⟨_, d, hd, _⟩ := hRS
      exact ⟨b, hRes hRS, hNm hd hN⟩
    · simp only [ite_eq_right hxy] at h ⊢
      obtain ⟨b, hRS, hN⟩ := h; have ⟨_, d, hd, _⟩ := hRS
      exact ⟨b, hRes hRS, hNm hd hN⟩
  · by_cases hxy : x ≤ y
    · simp only [ite_eq_left hxy] at h ⊢
      obtain ⟨b, hRS, hN⟩ := h; have ⟨_, d, hd, _⟩ := hRS
      exact ⟨b, hRes hRS, hNm hd hN⟩
    · simp only [ite_eq_right hxy] at h ⊢
      obtain ⟨b, hRS, hN⟩ := h; have ⟨_, d, hd, _⟩ := hRS
      exact ⟨b, hRes hRS, hNm hd hN⟩

private theorem cRowEdge_withoutAuth {W : World} {S_drop : U32 → Bool} {nNew n m : U32}
    (h : CRowEdge (maskWorld (W.withoutAuth nNew) S_drop) n m) :
    CRowEdge (maskWorld W S_drop) n m := by
  cases h with
  | ty hd hc => exact .ty hd hc
  | defVal hd hs hk hc => exact .defVal hd hs hk hc
  | recRuleCtor hd hk hr => exact .recRuleCtor hd hk hr
  | recRuleRhs hd hk hr hc => exact .recRuleRhs hd hk hr hc
  | ctorInduct hd hk => exact .ctorInduct hd hk
  | recInduct hd hk => exact .recInduct hd hk
  | indCtor hd hk hc => exact .indCtor hd hk hc
  | indAll hd hk hm => exact .indAll hd hk hm

private theorem worldSubClosed_withoutAuth {W : World} {S_drop : U32 → Bool} {nNew : U32}
    (h : WorldSubClosed (maskWorld W S_drop) W S_drop) :
    WorldSubClosed (maskWorld (W.withoutAuth nNew) S_drop) (W.withoutAuth nNew) S_drop where
  node_eq := h.node_eq
  srcLevel_eq := h.srcLevel_eq
  level_eq := h.level_eq
  known_eq := h.known_eq
  natOp_eq := h.natOp_eq
  authorized_clean := fun _ _ => Iff.rfl
  decl_clean := h.decl_clean
  decl_new := h.decl_new
  row_closed n d m hd hce := h.row_closed n d m hd (cRowEdge_withoutAuth hce)
  decl_ty_clean n d hd := h.decl_ty_clean n d hd
  decl_def_clean n d val hints hd hs hk := h.decl_def_clean n d val hints hd hs hk
  decl_rec_clean n d np ni nm nmin rules k ind r hd hk hr :=
    h.decl_rec_clean n d np ni nm nmin rules k ind r hd hk hr

private theorem genKnownMatch_withoutAuth {W : World} {g : GenContextC} {nNew : U32}
    (h : GenKnownMatch W g) : GenKnownMatch (W.withoutAuth nNew) g :=
  ⟨h.nat, h.nat_zero, h.nat_succ, h.string, h.string_of_list, h.char_, h.char_of_nat,
   h.list, h.list_nil, h.list_cons, h.bool_true, h.bool_false, h.eager_reduce, h.and_⟩

private theorem cleanTerm_false (W : World) (e : U32) : CleanTerm W (fun _ => false) (fun _ => True) e :=
  ⟨fun _ _ => rfl, fun _ _ => trivial,
   fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

mutual
private theorem cleanVal_false (W : World) :
    ∀ v : CVal, CleanVal W (fun _ => false) (fun _ => True) v
  | .neutral h args => ⟨cleanHead_false W h, cleanSpine_false W args⟩
  | .lam d (.mk _ cs) b =>
    ⟨cleanTerm_false W d, cleanTerm_false W b,
     cleanCells_false W _ 0 cs, cleanCells_false W _ 0 cs⟩
  | .pi d (.mk _ cs) b =>
    ⟨cleanTerm_false W d, cleanTerm_false W b,
     cleanCells_false W _ 0 cs, cleanCells_false W _ 0 cs⟩
  | .lamType d (.mk _ cs) b =>
    ⟨cleanVal_false W d, cleanTerm_false W b, cleanCells_false W _ 0 cs⟩
  | .sort _ => trivial
  | .nat _ => trivial
  | .str _ =>
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | .unused => trivial

private theorem cleanHead_false (W : World) :
    ∀ h : CHead, CleanHead W (fun _ => false) (fun _ => True) h
  | .rigid _ ty => cleanVal_false W ty
  | .loc _ _ ty _val => ⟨trivial, cleanVal_false W ty, fun e _ => cleanTerm_false W e⟩
  | .const _ _ _ => rfl
  | .proj _ _ recv => ⟨rfl, cleanVal_false W recv⟩
  | .stuck fn => cleanVal_false W fn
  | .letVal v ty => ⟨cleanVal_false W v, cleanVal_false W ty⟩

private theorem cleanSpine_false (W : World) :
    ∀ sp : List CVal, CleanSpine W (fun _ => false) (fun _ => True) sp
  | List.nil => trivial
  | a :: rest => ⟨cleanVal_false W a, cleanSpine_false W rest⟩

private theorem cleanCells_false (W : World) (P : Nat → Prop) (k : Nat) :
    ∀ cs : List (Option CVal), CleanCellsFor W (fun _ => false) (fun _ => True) P k cs
  | List.nil => trivial
  | none :: rest => cleanCells_false W P (k + 1) rest
  | some a :: rest => ⟨fun _ => cleanVal_false W a, cleanCells_false W P (k + 1) rest⟩
end

mutual
private theorem maskVal_false_eq (W : World) :
    ∀ v : CVal, maskVal W (fun _ => false) (fun _ => True) v = v
  | .neutral h args => by simp [maskVal, maskHead_false_eq W h, maskSpine_false_eq W args]
  | .lam d (.mk s cs) b => by simp [maskVal, maskEnv, maskCells_false_eq W cs]
  | .pi d (.mk s cs) b => by simp [maskVal, maskEnv, maskCells_false_eq W cs]
  | .lamType d (.mk s cs) b => by simp [maskVal, maskEnv, maskVal_false_eq W d, maskCells_false_eq W cs]
  | .sort _ => rfl
  | .nat _ => rfl
  | .str _ => rfl
  | .unused => rfl

private theorem maskHead_false_eq (W : World) :
    ∀ h : CHead, maskHead W (fun _ => false) (fun _ => True) h = h
  | .rigid _ ty => by simp [maskHead, maskVal_false_eq W ty]
  | .loc _ _ ty _ => by simp [maskHead, maskVal_false_eq W ty]
  | .const _ _ _ => rfl
  | .proj _ _ recv => by simp [maskHead, maskVal_false_eq W recv]
  | .stuck fn => by simp [maskHead, maskVal_false_eq W fn]
  | .letVal v ty => by simp [maskHead, maskVal_false_eq W v, maskVal_false_eq W ty]

private theorem maskSpine_false_eq (W : World) :
    ∀ sp : List CVal, maskSpine W (fun _ => false) (fun _ => True) sp = sp
  | List.nil => rfl
  | a :: rest => by simp [maskSpine, maskVal_false_eq W a, maskSpine_false_eq W rest]

private theorem maskCells_false_eq (W : World) :
    ∀ cs : List (Option CVal), maskCells W (fun _ => false) (fun _ => True) cs = cs
  | List.nil => rfl
  | none :: rest => by simp [maskCells, maskCells_false_eq W rest]
  | some a :: rest => by simp [maskCells, cleanVal_false W a, maskVal_false_eq W a, maskCells_false_eq W rest]
end

private theorem maskEnv_false_eq (W : World) (σ : CEnv) :
    maskEnv W (fun _ => false) (fun _ => True) σ = σ := by
  cases σ with | mk s cs => simp [maskEnv, maskCells_false_eq W cs]

private theorem maskCtx_false_eq (W : World) (Δ : Ctx) :
    maskCtx W (fun _ => false) (fun _ => True) Δ = Δ := by
  cases Δ with
  | mk d ps sc uns part loc ctx =>
    simp only [maskCtx, Ctx.mk.injEq, true_and, and_true]
    funext lid
    cases h : loc lid with
    | none => rfl
    | some l =>
      cases l with
      | mk idx ty val =>
        simp [maskLocal, maskVal_false_eq W ty]

/-- Direct full-world `IndOpenCertSound` at `S_drop = fun _ => false` (no strengthening needed),
re-parameterizing `L₀` with `c.Δ.params` via `WorldAgreesC.withPs`. -/
private theorem indOpenCertSound_full {W : World} {g : GenContextC} {L₀ : LogicalWorld}
    (hAg : WorldAgreesC W g (fun _ => True) L₀) (c : IndOpenCert W) :
    IndOpenCertSound W (fun _ => false) L₀ c := by
  intro n k Γ ρ Ξ φ sub hΓ hctx hsub hβ hLoc hfm hRep
  let L_ps : LogicalWorld :=
    LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B L₀.nodes L₀.srcLevels c.Δ.params c.hnd false false
  have hAg_ps : WorldAgreesC W g (fun _ => True) L_ps := hAg.withPs c.Δ.params c.hnd false false
  rw [maskCtx_false_eq] at hLoc
  rw [maskEnv_false_eq] at hRep
  rw [maskVal_false_eq]
  have hM : MotiveInferFull W g c.Δ c.σ c.e c.τ := derives_sound hAg.knownMatch c.hInf
  obtain ⟨hτB, e', T', hden, hpt, hTRep, heT, huniq⟩ :=
    hM.2 c.huns L_ps (hAg_ps.of_sub (fun _ _ => trivial)) rfl rfl c.d Γ ρ Ξ φ sub
      hΓ hctx hsub hβ hLoc c.hσB c.hσNoSub hfm hRep
  exact ⟨cleanVal_false W c.τ, hτB, e', T', hden, hpt, hTRep, heT, huniq⟩

/-- Strengthens any open-frame `IndOpenCert W` to `IndOpenCertSound W₀ S_drop L₀ c` via
`stage1_strengthen_infer_full_cond`, re-parameterizing `L₀` with `c.Δ.params` via `WorldAgreesC.withPs`. -/
private theorem indOpenCertSound_of_clean {W W₀ : World} {S_drop : U32 → Bool}
    {g : GenContextC} {L₀ : LogicalWorld}
    (hSub : WorldSubClosed W₀ W S_drop)
    (hAg : WorldAgreesC W₀ g (fun _ => True) L₀)
    {c : IndOpenCert W} (hCl : IndOpenCertClean W₀ S_drop c) :
    IndOpenCertSound W₀ S_drop L₀ c :=
  fun {_ _} Γ ρ Ξ φ sub hΓ hctx hsub hβ hLoc hfm hRep =>
    let L_ps : LogicalWorld :=
      LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B L₀.nodes L₀.srcLevels c.Δ.params c.hnd false false
    let hAg_ps : WorldAgreesC W₀ g (fun _ => True) L_ps := hAg.withPs c.Δ.params c.hnd false false
    stage1_strengthen_infer_full_cond hSub hCl.1 hCl.2.1 hCl.2.2.1 hCl.2.2.2.1
      hAg.knownMatch c.hInf hCl.2.2.2.2 c.huns L_ps (hAg_ps.of_sub (fun _ _ => trivial))
      rfl rfl c.d Γ ρ Ξ φ sub hΓ hctx hsub hβ hLoc c.hσB c.hσNoSub hfm hRep

private theorem map_binary_arrow {ζ ζ' : Sigs} {ℓ : Nat} (pre : ζ ⟶ ζ')
    (domain result : Expr ζ ℓ 0) :
    (Expr.forallE domain (.forallE domain.wk result.wk.wk)).map pre =
      .forallE (domain.map pre) (.forallE (domain.map pre).wk (result.map pre).wk.wk) := by
  change Expr.forallE (domain.map pre) (.forallE (domain.wk.map pre) (result.wk.wk.map pre)) = _
  rw [Expr.map_wk, Expr.map_wk, Expr.map_wk]

private theorem inst_binary_codomain {ζ : Sigs} {ℓ : Nat} (domain result argument : Expr ζ ℓ 0) :
    (Expr.forallE domain.wk result.wk.wk).inst argument = .forallE domain result.wk := by
  change Expr.forallE (domain.wk.inst argument)
    (result.wk.wk.subst (Subst.id.extend argument).lift) = _
  rw [Expr.wk_subst_lift]
  exact congrArg₂ Expr.forallE (Expr.inst_wk domain argument)
    (congrArg Expr.wk (Expr.inst_wk result argument))

/-- Non-circular derivation of the `nativeSound` obligation for a newly authorized `Nat` op
definition `nNew`: when masked, strengthens `Derives (S₂.W.withoutAuth nNew) Δn (.conv ...)` into
`maskWorld (S₂.W.withoutAuth nNew) S_drop₂` via `derives_strengthen_cond`; then applies
`derives_sound` (`MotiveConv`) against the already-constructed `WorldAgreesC` for
`W₂_cur.withoutAuth nNew`. -/
private theorem nativeSound_of_derives_conv {S₁ S₂ : RawState}
    {S_drop₂ : U32 → Bool} {W₁_cur : World} {L₀ : LogicalWorld}
    {nNew : U32} {dNew : DeclInfo} {occNew : Occurrence}
    {hndNew : dNew.params.Nodup}
    {ty₀ v₀ : Expr L₀.ζ dNew.params.length 0} {lu : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₁_cur S₁.g (fun _ => True) L₀)
    (hLnd : L₀.nodes = S₁.nodes)
    (hSupEq : L₀.B.support = supportOf S₁.g W₁_cur L₀.B.resolve)
    (hDropNew : S_drop₂ nNew = false)
    (hWMono : ∀ n d, W₁_cur.decl n = some d → (maskWorld S₂.W S_drop₂).decl n = some d)
    (hFreshRes : L₀.B.resolve nNew = none)
    (hFreshOcc : L₀.B.coord occNew = none)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hSubOrFull : S_drop₂ = (fun _ => false) ∨
      (WorldSubClosed (maskWorld S₂.W S_drop₂) S₂.W S_drop₂ ∧
       (S₂.W.authorized nNew → KnownClean (maskWorld S₂.W S_drop₂) S_drop₂)))
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort lu)
    (hvTy : L₀.E[.nil] ⊢ v₀ : ty₀)
    (hAgNoAuth : WorldAgreesC ((maskWorld S₂.W S_drop₂).withoutAuth nNew) S₂.g (fun _ => True)
      (LogicalWorld.mk _ (L₀.E.snoc (.def ty₀ v₀)) (.snoc L₀.hE (.def ⟨lu, htyTy⟩ hvTy))
        L₀.pre.step
        (extendBindingSnocSingle L₀.B (.def ty₀ v₀) S₂.g (maskWorld S₂.W S_drop₂) nNew occNew
          (.const .def dNew.params.length .here) rfl)
        S₂.nodes S₂.srcLevels List.nil .nil false false))
    (hNatAuth : S₂.W.authorized nNew →
      ∃ op, S₂.W.natOp nNew = some op ∧
        dNew.params = List.nil ∧
        (∃ (dom₁ cod₁ dom₂ cod₂ nNat nRet : U32) (dNat dRet : DeclInfo)
           (us₁ us₂ us₃ : expr_ast.universe_args.UniverseArgs),
           S₁.W.decl nNat = some dNat ∧ dNat.Safe ∧ dNat.params = List.nil ∧
           S₁.W.decl nRet = some dRet ∧ dRet.Safe ∧ dRet.params = List.nil ∧
           S₂.g.resolve `Nat = some nNat ∧
           (if natOpReturnsBool op then S₂.g.resolve `Bool = some nRet else nRet = nNat) ∧
           S₁.nodes dNew.ty.val = some (.Pi dom₁ cod₁) ∧
           S₁.nodes dom₁.val = some (.Const nNat us₁) ∧ UniverseArgs.toList us₁ = List.nil ∧
           S₁.nodes cod₁.val = some (.Pi dom₂ cod₂) ∧
           S₁.nodes dom₂.val = some (.Const nNat us₂) ∧ UniverseArgs.toList us₂ = List.nil ∧
           S₁.nodes cod₂.val = some (.Const nRet us₃) ∧ UniverseArgs.toList us₃ = List.nil) ∧
        (∀ x y r, NativeResult S₂.W op x y r →
          ∃ Δn : Ctx, NoLocals Δn ∧ Δn.unsafe_ = false ∧ Δn.params = List.nil ∧
            Derives (S₂.W.withoutAuth nNew) Δn
              (.conv (.neutral (.const nNew List.nil .Definition) (List.cons (.nat x) (List.cons (.nat y) List.nil))) r))) :
    ∀ op x y r,
      (maskWorld S₂.W S_drop₂).natOp nNew = some op →
      (maskWorld S₂.W S_drop₂).authorized nNew →
      NativeResult (maskWorld S₂.W S_drop₂) op x y r →
      let E₁ := L₀.E.snoc (.def ty₀ v₀)
      let B₁ := extendBindingSnocSingle L₀.B (.def ty₀ v₀) S₂.g (maskWorld S₂.W S_drop₂) nNew occNew
        (.const .def dNew.params.length .here) rfl
      ∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.const .def dNew.params.length)) 0 0),
        denoteCoord E₁ B₁ (.const .def dNew.params.length .here) List.nil = some h' ∧
        litN E₁ B₁ x = some a' ∧ litN E₁ B₁ y = some b' ∧
        (∀ z, r = .nat z → litN E₁ B₁ z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
            denoteCoord E₁ B₁ brc List.nil = some r') ∧
        (E₁[.nil] ⊢ .app (.app h' a') b' ≡ r' : T) := by
  intro op x y r hop hauth hNR
  have hauth₂ : S₂.W.authorized nNew := hauth
  obtain ⟨op₀, hop₀, hParams, hSyn, hConvAll⟩ := hNatAuth hauth₂
  have hopEq : op₀ = op := by
    have h1 : S₂.W.natOp nNew = some op := hop
    rw [hop₀] at h1; exact Option.some.inj h1
  subst hopEq
  obtain ⟨dom₁, cod₁, dom₂, cod₂, nNat, nRet, dNat, dRet, us₁, us₂, us₃,
    _, _, _, _, _, _, hgNat, hgRet, hPi1, hDom1, hUs1, hPi2, hDom2, hUs2, hCod2, hUs3⟩ := hSyn
  have hNRfull : NativeResult S₂.W op₀ x y r := nativeResult_lift_from_mask hNR
  obtain ⟨Δn, hnlN, hunsN, hΔpsN, hDerConv⟩ := hConvAll x y r hNRfull
  generalize hps : dNew.params = ps at hndNew ty₀ v₀ lu htyD htyTy hvTy hAgNoAuth hParams
  subst hParams
  dsimp only [List.length_nil] at ty₀ v₀ lu htyD htyTy hvTy hAgNoAuth ⊢
  let W₂_cur := maskWorld S₂.W S_drop₂
  let W₂_noAuth := W₂_cur.withoutAuth nNew
  let E₁ := L₀.E.snoc (.def ty₀ v₀)
  let hE₁ : EnvWF E₁ := .snoc L₀.hE (.def ⟨lu, htyTy⟩ hvTy)
  let B₁ := extendBindingSnocSingle L₀.B (.def ty₀ v₀) S₂.g W₂_cur nNew occNew (.const .def 0 .here) rfl
  let L₁ := LogicalWorld.mk _ E₁ hE₁ L₀.pre.step B₁ S₂.nodes S₂.srcLevels List.nil .nil false false
  have hext := bindingTableExtends_snocSingle L₀.B (.def ty₀ v₀) S₁.g S₂.g W₁_cur W₂_cur
    nNew occNew (.const .def 0 .here) rfl hFreshOcc hFreshRes hSupEq
    hMono.2.2.2.2.2.2.2.2.2.1 hWMono
  -- Invert `dNew.ty` = `Nat → Nat → Ret` from `htyD`:
  have hTyShape : ∃ (natT₀ retT₀ : Expr L₀.ζ 0 0),
      ty₀ = .forallE natT₀ (.forallE natT₀.wk retT₀.wk.wk) ∧
      litC E₁ B₁ `Nat List.nil = some (natT₀.map (.step .refl)) ∧
      (if natOpReturnsBool op₀ then litC E₁ B₁ `Bool List.nil = some (retT₀.map (.step .refl))
       else retT₀ = natT₀) := by
    obtain ⟨natT₀, c1', rfl, hD1, hC1⟩ := exprDenotes_pi_inv (hLnd ▸ hPi1) htyD
    obtain ⟨occN1, rcN1, natT₁, hResNat1, hCoNat1, hDenNat1, hd1Eq⟩ := exprDenotes_const_nil_inv (hLnd ▸ hDom1) hUs1 hD1
    have hd1 : natT₀ = natT₁ := hd1Eq
    subst hd1
    obtain ⟨d2', c2', rfl, hD2, hC2⟩ := exprDenotes_pi_inv (hLnd ▸ hPi2) hC1
    obtain ⟨occN2, rcN2, natT₂, hResNat2, hCoNat2, hDenNat2, rfl⟩ := exprDenotes_const_nil_inv (hLnd ▸ hDom2) hUs2 hD2
    obtain ⟨occR, rcR, retT₀, hResRet, hCoRet, hDenRet, rfl⟩ := exprDenotes_const_nil_inv (hLnd ▸ hCod2) hUs3 hC2
    rw [hResNat1] at hResNat2; cases hResNat2
    rw [hCoNat1] at hCoNat2; cases hCoNat2
    have hNatEq : natT₂ = natT₀ := Option.some.inj (hDenNat2.symm.trans hDenNat1)
    obtain ⟨dN1, hdN1, hsN1⟩ := hL₀.resolveSafe nNat occN1 hResNat1
    have hdN2 : W₂_cur.decl nNat = some dN1 := hWMono nNat dN1 hdN1
    have hResN1' : B₁.resolve nNat = some occN1 := hext.resolve_mono nNat occN1 hResNat1
    have hCoN1' : B₁.coord occN1 = some (rcN1.map (.step .refl)) := hext.coord_mono occN1 rcN1 hCoNat1
    have hDenN1' : denoteCoord E₁ B₁ (rcN1.map (.step .refl)) List.nil = some (Expr.map (.step .refl) natT₀) :=
      denoteCoord_map_env hext hDenNat1
    have hSupNat : B₁.support `Nat = some occN1 := by
      change supportOf S₂.g W₂_cur B₁.resolve `Nat = some occN1
      simp [supportOf, hgNat, hdN2, hsN1.1, hsN1.2, hResN1']
    have hLitNat : litC E₁ B₁ `Nat List.nil = some (Expr.map (.step .refl) natT₀) := by
      simp only [litC, Bind.bind, hSupNat, hCoN1', Option.bind_some]
      exact hDenN1'
    refine ⟨natT₀, retT₀, by rw [hNatEq]; rfl, hLitNat, ?_⟩
    split
    · next hbool =>
      simp only [hbool, ↓reduceIte] at hgRet
      obtain ⟨dR1, hdR1, hsR1⟩ := hL₀.resolveSafe nRet occR hResRet
      have hdR2 : W₂_cur.decl nRet = some dR1 := hWMono nRet dR1 hdR1
      have hResR1' : B₁.resolve nRet = some occR := hext.resolve_mono nRet occR hResRet
      have hCoR1' : B₁.coord occR = some (rcR.map (.step .refl)) := hext.coord_mono occR rcR hCoRet
      have hDenR1' : denoteCoord E₁ B₁ (rcR.map (.step .refl)) List.nil = some (Expr.map (.step .refl) retT₀) :=
        denoteCoord_map_env hext hDenRet
      have hSupBool : B₁.support `Bool = some occR := by
        change supportOf S₂.g W₂_cur B₁.resolve `Bool = some occR
        simp [supportOf, hgRet, hdR2, hsR1.1, hsR1.2, hResR1']
      simp only [litC, Bind.bind, hSupBool, hCoR1', Option.bind_some]
      exact hDenR1'
    · next hnb =>
      simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hgRet
      subst hgRet
      rw [hResNat1] at hResRet; cases hResRet
      rw [hCoNat1] at hCoRet; cases hCoRet
      rw [hDenNat1] at hDenRet; cases hDenRet
      rfl
  obtain ⟨natT₀, retT₀, hTyEq, hLitNat, hLitRet⟩ := hTyShape
  let natT : Expr (L₀.ζ.snoc (.const .def 0)) 0 0 := Expr.map (.step .refl) natT₀
  let retT : Expr (L₀.ζ.snoc (.const .def 0)) 0 0 := Expr.map (.step .refl) retT₀
  let h' : Expr (L₀.ζ.snoc (.const .def 0)) 0 0 := .const .here Fin.elim0
  have hDenH : denoteCoord E₁ B₁ (.const .def 0 .here) List.nil = some h' := by
    simp only [denoteCoord, Option.map_eq_some_iff]
    exact ⟨Fin.elim0, by unfold listToFinFun; simp; funext i; exact i.elim0, rfl⟩
  have hTyH : E₁[.nil] ⊢ h' : .forallE natT (.forallE natT.wk retT.wk.wk) := by
    have hEqFin : (Fin.elim0 : Param 0 → Level 0) = Level.param := funext fun i => i.elim0
    have hConstTy : E₁[.nil] ⊢ h' :
        Expr.wkClosed (((E₁.get (.here : Head _ (.const .def 0))).constType){(Fin.elim0 : Param 0 → Level 0)}) :=
      DefeqR.constDF (K := .all) (Γ := .nil) (η := .here) (ls := Fin.elim0) (l := lu) (by
        change E₁[.nil] ⊢ ((Expr.map (.step .refl) ty₀){Fin.elim0}) : .sort lu
        rw [hEqFin, Expr.instL_param]
        exact htyTy.map (.step .refl))
    have hInstId : Expr.wkClosed (((E₁.get (.here : Head _ (.const .def 0))).constType){(Fin.elim0 : Param 0 → Level 0)}) =
        .forallE natT (.forallE natT.wk retT.wk.wk) := by
      change (Expr.map (.step .refl) ty₀){Fin.elim0} = _
      rw [hEqFin, Expr.instL_param, hTyEq]
      exact map_binary_arrow (.step .refl) natT₀ retT₀
    rwa [hInstId] at hConstTy
  -- Obtain `nat_ok` literals for `x` and `y` in `E₁`:
  have hNatSafeW2 : ∃ dN, W₂_noAuth.decl nNat = some dN ∧ dN.Safe := by
    simp only [litC, Bind.bind, Option.bind_eq_some_iff] at hLitNat
    obtain ⟨_, ⟨occN, hsupN, _⟩, _⟩ := hLitNat
    change supportOf S₂.g W₂_cur B₁.resolve `Nat = some occN at hsupN
    cases hd : W₂_cur.decl nNat with
    | none => simp [supportOf, hgNat, hd] at hsupN
    | some dN =>
      simp only [supportOf, hgNat, hd] at hsupN
      by_cases hs : dN.unsafe_ = false ∧ dN.partial_ = false
      · exact ⟨dN, hd, hs⟩
      · simp [hs] at hsupN
  obtain ⟨dN2, hdN2, hsN2⟩ := hNatSafeW2
  obtain ⟨natT₁, hLitNat₁, hNatLitAll⟩ := hAgNoAuth.reservedBuiltins.1 nNat dN2 hgNat hdN2 hsN2
  rw [hLitNat] at hLitNat₁; cases hLitNat₁
  obtain ⟨a', haLit, haTy⟩ := hNatLitAll x
  obtain ⟨b', hbLit, hbTy⟩ := hNatLitAll y
  -- Type `.app (.app h' a') b' : retT`:
  have hAppTy : E₁[.nil] ⊢ .app (.app h' a') b' : retT := by
    obtain ⟨_, hForall1⟩ := hTyH.regular
    obtain ⟨⟨_, hNatSort⟩, ⟨_, hCod1Sort⟩⟩ := hForall1.forallE_inv
    have hApp1 : E₁[.nil] ⊢ .app h' a' : .forallE natT retT.wk := by
      have h1 := DefeqR.appDF hNatSort hCod1Sort hTyH haTy (hCod1Sort.inst_congr haTy)
      rwa [inst_binary_codomain natT retT a'] at h1
    obtain ⟨_, hForall2⟩ := hApp1.regular
    obtain ⟨⟨_, hNatSort2⟩, ⟨_, hCod2Sort⟩⟩ := hForall2.forallE_inv
    have hApp2 := DefeqR.appDF hNatSort2 hCod2Sort hApp1 hbTy (hCod2Sort.inst_congr hbTy)
    simpa [Expr.inst_wk] using hApp2
  -- Obtain `r'`, `RepC`, and typing of `r'` from `hNR`:
  let RGoal : Prop :=
    ∃ (r' Tr : Expr (L₀.ζ.snoc (.const .def 0)) 0 0),
      (∀ z, r = .nat z → litN E₁ B₁ z = some r') ∧
      (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
        ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
          denoteCoord E₁ B₁ brc List.nil = some r') ∧
      RepC W₂_noAuth L₁ .nil VarMap.empty r r' ∧
      (E₁[.nil] ⊢ r' : Tr) ∧
      r.Below 0 ∧
      CleanVal W₂_noAuth S_drop₂ (fun _ => True) r ∧
      maskVal W₂_noAuth S_drop₂ (fun _ => True) r = r
  have hRData : RGoal := by
    have hNatCase : ∀ z, r = .nat z → RGoal := fun z hr => by
      subst hr
      obtain ⟨r', hrLit, hrTy⟩ := hNatLitAll z
      refine ⟨r', natT, (fun z' hz' => by cases hz'; exact hrLit),
        (fun _ _ h => by cases h), RepC.nat hrLit, hrTy, CVal.Below.nat, trivial, rfl⟩
    -- Handle `Bool` result cases cleanly via `bool_ok`:
    have hBoolDirect : ∀ (sp : Lean.Name) (b : U32) (cls : nbe.Class),
        S₂.g.resolve sp = some b →
        (sp = `Bool.true ∨ sp = `Bool.false) →
        W₂_cur.ReservedSafe (S₂.g.resolve sp) b →
        litC E₁ B₁ `Bool List.nil = some retT →
        r = .neutral (.const b List.nil cls) List.nil → RGoal := fun sp b cls hgb hsp hRSb hBoolRet hr => by
      obtain ⟨_, db, hdb, hsb⟩ := hRSb
      subst hr
      have hDropB : S_drop₂ b = false := by
        cases hsb' : S_drop₂ b with
        | false => rfl
        | true => simp [W₂_cur, maskWorld, hsb'] at hdb
      obtain ⟨bocc, hresB⟩ := hAgNoAuth.resolvesSafeFoot b db (.ofKey trivial) hdb hsb
      obtain ⟨brc, _, _, _, hcoB, _⟩ := hAgNoAuth.declSound b db bocc hdb hresB
      have hresB' : B₁.resolve b = some bocc := hresB
      have hcoB' : B₁.coord bocc = some brc := hcoB
      have hSupB : B₁.support sp = some bocc := by
        change supportOf S₂.g W₂_cur B₁.resolve sp = some bocc
        simp [supportOf, hgb, hdb, hsb.1, hsb.2, hresB']
      simp only [litC, Bind.bind, Option.bind_eq_some_iff] at hBoolRet
      obtain ⟨_, ⟨occBool, hsupBool, _⟩, _⟩ := hBoolRet
      change supportOf S₂.g W₂_cur B₁.resolve `Bool = some occBool at hsupBool
      cases hgBool : S₂.g.resolve `Bool with
      | none => simp [supportOf, hgBool] at hsupBool
      | some nBool =>
        cases hdBool : W₂_cur.decl nBool with
        | none => simp [supportOf, hgBool, hdBool] at hsupBool
        | some dBool =>
          simp only [supportOf, hgBool, hdBool] at hsupBool
          by_cases hsBool : dBool.unsafe_ = false ∧ dBool.partial_ = false
          · obtain ⟨boolT, bt, bf, _, hbt, hbf, hbtTy, hbfTy⟩ :=
              hAgNoAuth.reservedBuiltins.2.2.2 nBool dBool hgBool hdBool hsBool
            have hbt' : litC E₁ B₁ `Bool.true List.nil = some bt := hbt
            have hbf' : litC E₁ B₁ `Bool.false List.nil = some bf := hbf
            rcases hsp with rfl | rfl
            · simp only [litC, Bind.bind, hSupB, hcoB', Option.bind_some] at hbt'
              refine ⟨bt, boolT, (fun _ h => by cases h),
                (fun bn c h => by cases h; exact ⟨bocc, brc, hresB', hcoB', hbt'⟩),
                RepC.neutral (args' := List.nil) (CHeadRep.const hresB' hcoB' .nil hbt') rfl (fun _ hi => by cases hi),
                hbtTy, CVal.Below.neutral CHead.Below.const (fun _ hi => by cases hi),
                ⟨hDropB, trivial⟩, rfl⟩
            · simp only [litC, Bind.bind, hSupB, hcoB', Option.bind_some] at hbf'
              refine ⟨bf, boolT, (fun _ h => by cases h),
                (fun bn c h => by cases h; exact ⟨bocc, brc, hresB', hcoB', hbf'⟩),
                RepC.neutral (args' := List.nil) (CHeadRep.const hresB' hcoB' .nil hbf') rfl (fun _ hi => by cases hi),
                hbfTy, CVal.Below.neutral CHead.Below.const (fun _ hi => by cases hi),
                ⟨hDropB, trivial⟩, rfl⟩
          · simp [hsBool] at hsupBool
    cases op₀ <;> simp only [NativeResult, natOpReturnsBool, ↓reduceIte, Bool.false_eq_true] at hNR hLitRet
    all_goals try exact hNatCase _ hNR
    · by_cases hxy : (x == y) = true
      · simp only [ite_eq_left hxy] at hNR
        obtain ⟨b, hRS, hN⟩ := hNR
        have hkm₂ := hMono.2.2.2.2.2.2.2.2.1
        obtain ⟨cls, _, rfl⟩ := hN
        exact hBoolDirect `Bool.true b cls (hkm₂.bool_true.symm.trans hRS.1) (.inl rfl)
          (by rwa [← hkm₂.bool_true]) hLitRet rfl
      · simp only [ite_eq_right hxy] at hNR
        obtain ⟨b, hRS, hN⟩ := hNR
        have hkm₂ := hMono.2.2.2.2.2.2.2.2.1
        obtain ⟨cls, _, rfl⟩ := hN
        exact hBoolDirect `Bool.false b cls (hkm₂.bool_false.symm.trans hRS.1) (.inr rfl)
          (by rwa [← hkm₂.bool_false]) hLitRet rfl
    · by_cases hxy : x ≤ y
      · simp only [ite_eq_left hxy] at hNR
        obtain ⟨b, hRS, hN⟩ := hNR
        have hkm₂ := hMono.2.2.2.2.2.2.2.2.1
        obtain ⟨cls, _, rfl⟩ := hN
        exact hBoolDirect `Bool.true b cls (hkm₂.bool_true.symm.trans hRS.1) (.inl rfl)
          (by rwa [← hkm₂.bool_true]) hLitRet rfl
      · simp only [ite_eq_right hxy] at hNR
        obtain ⟨b, hRS, hN⟩ := hNR
        have hkm₂ := hMono.2.2.2.2.2.2.2.2.1
        obtain ⟨cls, _, rfl⟩ := hN
        exact hBoolDirect `Bool.false b cls (hkm₂.bool_false.symm.trans hRS.1) (.inr rfl)
          (by rwa [← hkm₂.bool_false]) hLitRet rfl
  obtain ⟨r', Tr, hrNat, hrBool, hrRep, hrTy, hrB, hrClean, hrMask⟩ := hRData
  -- Obtain `hDerConv'` in `W₂_noAuth` (directly if `S_drop₂ = fun _ => false`, or via
  -- `derives_strengthen_cond` when masked):
  have hDerConv' : Derives W₂_noAuth Δn
      (.conv (.neutral (.const nNew List.nil .Definition) (List.cons (.nat x) (List.cons (.nat y) List.nil))) r) := by
    rcases hSubOrFull with rfl | ⟨hSubW₂, hKnownClean₂⟩
    · simpa only [W₂_noAuth, W₂_cur, maskWorld_false] using hDerConv
    · have hSubNoAuth : WorldSubClosed W₂_noAuth (S₂.W.withoutAuth nNew) S_drop₂ :=
        worldSubClosed_withoutAuth hSubW₂
      have hLocSub : LocalsSubClosed W₂_noAuth S_drop₂ (fun _ => True) Δn Δn :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl,
         (fun lid l hl _ => by rw [hnlN lid] at hl; cases hl),
         (fun lid l hl _ => by rw [hnlN lid] at hl; cases hl),
         (fun lid l _ hl _ _ => by rw [hnlN lid] at hl; cases hl)⟩
      have hCleanIn : CleanInputs W₂_noAuth S_drop₂ (fun _ => True)
          (.conv (.neutral (.const nNew List.nil .Definition) (List.cons (.nat x) (List.cons (.nat y) List.nil))) r) :=
        ⟨⟨hDropNew, trivial, trivial, trivial⟩, hrClean⟩
      have hKnownNoAuth : KnownClean W₂_noAuth S_drop₂ := hKnownClean₂ hauth₂
      have hD := (derives_strengthen_cond hSubNoAuth hDerConv hLocSub hCleanIn (.inl hKnownNoAuth)).2
      have hMaskLhs : maskVal W₂_noAuth S_drop₂ (fun _ => True)
          (.neutral (.const nNew List.nil .Definition) (List.cons (.nat x) (List.cons (.nat y) List.nil))) =
          .neutral (.const nNew List.nil .Definition) (List.cons (.nat x) (List.cons (.nat y) List.nil)) := rfl
      simpa only [maskForm, hMaskLhs, hrMask] using hD
  -- Apply `derives_sound` (`MotiveConv`) at `L₁`!
  have hMC : MotiveConv W₂_noAuth S₂.g Δn (.neutral (.const nNew List.nil .Definition) (List.cons (.nat x) (List.cons (.nat y) List.nil))) r :=
    derives_sound hAgNoAuth.knownMatch hDerConv'
  have hLhsRep : RepC W₂_noAuth L₁ .nil VarMap.empty
      (.neutral (.const nNew List.nil .Definition) (List.cons (.nat x) (List.cons (.nat y) List.nil))) (.app (.app h' a') b') := by
    have hResNew₁ : B₁.resolve nNew = some occNew := by
      change (if nNew = nNew then some occNew else _) = _
      simp
    have hCoNew₁ : B₁.coord occNew = some (.const .def 0 .here) := by
      change (if occNew = occNew then _ else _) = _
      simp
    have hHeadRep : CHeadRep W₂_noAuth L₁ .nil VarMap.empty (.const nNew List.nil .Definition) h' :=
      CHeadRep.const hResNew₁ hCoNew₁ .nil hDenH
    refine RepC.neutral (args' := List.cons a' (List.cons b' List.nil)) hHeadRep rfl (fun i hi => ?_)
    match i with
    | 0 => exact RepC.nat haLit
    | 1 => exact RepC.nat hbLit
    | _ + 2 => simp at hi
  have hLhsB : (CVal.neutral (.const nNew List.nil .Definition) (List.cons (.nat x) (List.cons (.nat y) List.nil))).Below 0 :=
    CVal.Below.neutral CHead.Below.const (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact CVal.Below.nat)
  have hConvEq : E₁[.nil] ⊢ .app (.app h' a') b' ≡ r' : retT :=
    hMC L₁ (hAgNoAuth.of_sub (fun _ _ => trivial)) 0 .nil VarMap.empty
      (.app (.app h' a') b') r' retT Tr .nil (fun _ h => (h rfl).elim)
      (fun lid l _ hl => by rw [hnlN lid] at hl; cases hl) hLhsB hrB hLhsRep hrRep hAppTy hrTy
  exact ⟨h', a', b', retT, r', hDenH, haLit, hbLit, hrNat, hrBool, hConvEq⟩

end StepHelpers

/-! ### 6. Step Combinators & Theorem II.A (`footprint_structural_restriction`) -/

section MainRestriction

/-- Shared combinator for any dropped single-entry non-inductive step (`snocAxiom`, `snocOpaque`,
`snocDef`, `snocQuotTy` with `Keep occNew = false`): extends `E` by `snoc e`, leaves `E'` and `B'`
unchanged, and extends `ι` by `SigsEmb.skip`. -/
private def step_snocSingle_drop {S₀ S₁ S₂ : RawState} {seed : SeedData S₀}
    {Keep : Occurrence → Bool} {seed' : RestrictedSeed seed Keep}
    {prev : RawOpTrace S₀ S₁} {tr : RawOpTrace S₀ S₂}
    (R : FootprintRestriction seed Keep seed' prev)
    {sig : Sig} (e : Entry R.ζ sig) (hE₁ : EnvWF (R.E.snoc e))
    (hNotInd : ∀ ι, sig ≠ .inductive ι)
    (nNew : U32) (dNew : DeclInfo) (occNew : Occurrence)
    (hSafe : dNew.Safe) (hDeclNew : S₂.W.decl nNew = some dNew) (hResNew : S₂.resOcc nNew = some occNew)
    (hDrop : Keep occNew = false)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (rcNew : RoleCoord (ζ := R.ζ.snoc sig)) (hrcIdx : rcNew.entryIndex = R.ζ.length)
    (hNotQuotRole : ∀ η : Head (R.ζ.snoc sig) .quot,
      rcNew ≠ .quotMk η ∧ rcNew ≠ .quotLift η ∧ rcNew ≠ .quotInd η)
    (hAgrees₁ : WorldAgreesC S₂.W S₂.g (fun _ => True)
      (LogicalWorld.mk _ (R.E.snoc e) hE₁ (seed.preSeed.trans R.pre).step
        (extendBindingSnocSingle R.B e S₂.g S₂.W nNew occNew rcNew hrcIdx)
        S₂.nodes S₂.srcLevels List.nil .nil false false))
    (hEqEq : S₂.eqAt = S₁.eqAt)
    (hQuotMkEq : S₂.quotMkAt = S₁.quotMkAt)
    (hQuotAt₁ : ∀ nQ occQ nEq occEq, S₂.quotAt nQ occQ nEq occEq →
      let B₁ := extendBindingSnocSingle R.B e S₂.g S₂.W nNew occNew rcNew hrcIdx
      ∃ ηq : Head (R.ζ.snoc sig) .quot,
        B₁.resolve nQ = some occQ ∧ B₁.coord occQ = some (.quotTy ηq) ∧
        B₁.resolve nEq = some occEq ∧ B₁.coord occEq = some (.ind ((R.E.snoc e).get ηq).eqHead ⟨0, by decide⟩))
    (hQuotAt₁' : ∀ nQ occQ nEq occEq, S₂.quotAt nQ occQ nEq occEq → Keep occQ = true →
      ∃ ηq' : Head R.ζ' .quot,
        R.B'.resolve nQ = some occQ ∧ R.B'.coord occQ = some (.quotTy ηq') ∧
        R.B'.resolve nEq = some occEq ∧ R.B'.coord occEq = some (.ind (R.E'.get ηq').eqHead ⟨0, by decide⟩))
    (hPreBodySub : ∀ n d val, TraceHasPreBody tr n d val →
      (n = nNew ∧ d = dNew) ∨ TraceHasPreBody prev n d val)
    (hCutSub : ∀ S_pre n d val, TraceHasPreBodyAt prev S_pre n d val →
      TraceHasPreBodyAt tr S_pre n d val)
    (hQuotRoleSub : ∀ nR oR nQ oQ qR, TraceHasQuotRole tr nR oR nQ oQ qR →
      TraceHasQuotRole prev nR oR nQ oQ qR) :
    FootprintRestriction seed Keep seed' tr := by
  have hResSub : ∀ n occ, R.B.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => ((R.hResOcc n occ).mp h).1
  have ⟨hFreshRes, _, hFreshOcc⟩ := freshOcc_of_rawStepMono hMono hResSub R.hCoordDom rfl hResNew
  let B₁ := extendBindingSnocSingle R.B e S₂.g S₂.W nNew occNew rcNew hrcIdx
  have hext : BindingTableExtends R.B B₁ (.step .refl) :=
    bindingTableExtends_snocSingle R.B e S₁.g S₂.g S₁.W S₂.W nNew occNew rcNew hrcIdx
      hFreshOcc hFreshRes R.hSupportEq hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
  have hNewDrop : ∀ n, n = nNew → dropOfKeep S₂.resOcc Keep n = true := by
    intro n hn; subst hn; simp [dropOfKeep, KeepName, hResNew, hDrop]
  have hOldRes : ∀ n, n ≠ nNew → S₂.resOcc n = S₁.resOcc n := hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ⟨hAgrees₁', hSup₁'⟩ :=
    worldAgrees_restricted_unchanged (L₀' := LogicalWorld.mk R.ζ' R.E' R.hE'
      (seed'.preSeed'.trans R.pre') R.B' S₁.nodes S₁.srcLevels List.nil .nil false false)
      R.hAgrees' R.hSupportEq' rfl rfl hMono hNewDrop hOldRes
  have hBMap₁ := bindingTableMap_skip e B₁ R.hBMap hext
  have hResOcc₁ : ∀ n occ, B₁.resolve n = some occ ↔
      S₂.resOcc n = some occ ∧ ∃ d, S₂.W.decl n = some d ∧ d.Safe := by
    intro n occ
    change (if n = nNew then some occNew else R.B.resolve n) = some occ ↔ _
    by_cases hn : n = nNew
    · subst hn
      simp only [↓reduceIte, Option.some.injEq, hResNew]
      exact ⟨fun h => ⟨h, dNew, hDeclNew, hSafe⟩, fun ⟨h, _⟩ => h⟩
    · simp only [ite_eq_right hn, R.hResOcc n occ, hOldRes n hn]
      constructor
      · rintro ⟨hro, d, hd1, hs⟩; exact ⟨hro, d, hMono.1 n d hd1, hs⟩
      · rintro ⟨hro, d, hd2, hs⟩
        rcases hMono.2.1 n d hd2 with hd1 | hEq
        · exact ⟨hro, d, hd1, hs⟩
        · exact (hn hEq).elim
  have hResKeep₁ : ∀ n occ, R.B'.resolve n = some occ ↔ B₁.resolve n = some occ ∧ Keep occ = true := by
    intro n occ
    change R.B'.resolve n = some occ ↔ (if n = nNew then some occNew else R.B.resolve n) = some occ ∧ Keep occ = true
    by_cases hn : n = nNew
    · subst hn
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · intro h; exfalso
        have h1 := ((R.hResKeep n occ).mp h).1
        rw [hFreshRes] at h1; cases h1
      · rintro ⟨rfl, hk⟩; rw [hDrop] at hk; cases hk
    · simp only [ite_eq_right hn, R.hResKeep n occ]
  have hCoordMap₁ : ∀ occ rc', R.B'.coord occ = some rc' →
      B₁.coord occ = some (roleCoordMapHead (SigsEmb.skip (sig := sig) R.ι).toHeadRen rc') := by
    intro occ rc' hco
    have hRcStep : roleCoordMapHead (SigsEmb.skip (sig := sig) R.ι).toHeadRen rc' =
        (roleCoordMapHead R.ι.toHeadRen rc').map (.step .refl) := by
      cases rc' <;> rfl
    rw [hRcStep]
    exact hext.coord_mono occ _ (R.hCoordMap occ rc' hco)
  have hCoordDom₁ : ∀ o rc, B₁.coord o = some rc → ∃ n, B₁.resolve n = some o := by
    intro o rc hco
    change (if o = occNew then some rcNew else (R.B.coord o).map (RoleCoord.map (.step .refl))) = some rc at hco
    by_cases ho : o = occNew
    · subst ho; exact ⟨nNew, by change (if nNew = nNew then some o else _) = _; simp⟩
    · simp only [ite_eq_right ho, Option.map_eq_some_iff] at hco
      obtain ⟨rc₀, hco₀, _⟩ := hco
      obtain ⟨n, hn⟩ := R.hCoordDom o rc₀ hco₀
      exact ⟨n, hext.resolve_mono n o hn⟩
  have hDecorInj₁ : ∀ {ι₀ : IndSig} (η' : Head R.ζ' (.inductive ι₀))
      (dec : IndBlockDecor (R.E.snoc e) ((SigsEmb.skip (sig := sig) R.ι).toHeadRen.apply η')),
      B₁.indDecor ((SigsEmb.skip (sig := sig) R.ι).toHeadRen.apply η') = some dec →
      ∃ dec' : IndBlockDecor R.E' η', R.B'.indDecor η' = some dec' ∧
        dec = indBlockDecorMapHead (SigsEmb.skip (sig := sig) R.ι).toHeadRen dec' := by
    intro ι₀ η' dec hdec
    change (R.B.indDecor (R.ι.toHeadRen.apply η')).map
      (IndBlockDecor.map (E₁ := R.E) (E₂ := R.E.snoc e) (.step .refl)) = some dec at hdec
    cases h0 : R.B.indDecor (R.ι.toHeadRen.apply η') with
    | none => rw [h0] at hdec; cases hdec
    | some dec₀ =>
      rw [h0] at hdec; cases hdec
      obtain ⟨dec', hdec', rfl⟩ := R.hDecorInj η' dec₀ h0
      refine ⟨dec', hdec', ?_⟩
      cases dec'
      simp only [IndBlockDecor.map, indBlockDecorMapHead]
      congr 1; funext s c
      rw [Ctx.map_eq_mapHead, Ctx.mapHead_comp]; rfl
  have hBExtRefl' : BindingTableExtends R.B' R.B' .refl :=
    ⟨rfl, fun _ _ h => h,
     fun _ rc h => by change R.B'.coord _ = some (rc.map .refl); rw [roleCoord_map_refl]; exact h,
     fun _ _ h => h, fun _ d h => by rw [indBlockDecor_map_refl]; exact h⟩
  refine
    { ζ := R.ζ.snoc sig
      E := R.E.snoc e
      hE := hE₁
      pre := R.pre.step
      B := B₁
      ζ' := R.ζ'
      E' := R.E'
      hE' := R.hE'
      pre' := R.pre'
      ι := .skip R.ι
      B' := R.B'
      hSub := .skip R.hSub
      hEmbExt := fun η₀' => congrArg Head.there (R.hEmbExt η₀')
      hBMap := hBMap₁
      hAgrees := hAgrees₁
      hAgrees' := hAgrees₁'
      hPropStable := propProjMotiveOKStable_snoc_nonInd e hNotInd R.hPropStable
      hPropStable' := R.hPropStable'
      hSupportEq := rfl
      hSupportEq' := hSup₁'
      hResOcc := hResOcc₁
      hResKeep := hResKeep₁
      hCoordMap := hCoordMap₁
      hCoordDom := hCoordDom₁
      hCoordDom' := R.hCoordDom'
      hQuotCoord := fun o η => by
        have hStep : ∀ (q : String) (mk : ∀ {ζ : Sigs}, Head ζ .quot → RoleCoord (ζ := ζ)),
            (∀ {ζ : Sigs} (η : Head ζ .quot), (mk η).map (Sigs.Prefix.step (sig := sig) .refl) = mk (.there η)) →
            (∀ {ζ : Sigs} {rc : RoleCoord (ζ := ζ)} {η : Head (ζ.snoc sig) .quot},
              rc.map (Sigs.Prefix.step (sig := sig) .refl) = mk η →
              ∃ η₀ : Head ζ .quot, η = .there η₀ ∧ rc = mk η₀) →
            rcNew ≠ mk η →
            (∀ o' (η₀ : Head R.ζ .quot), R.B.coord o' = some (mk η₀) →
              ∃ m dm, S₁.W.decl m = some dm ∧ dm.kind = .Quot q) →
            B₁.coord o = some (mk η) →
            ∃ m dm, S₂.W.decl m = some dm ∧ dm.kind = .Quot q := by
          intro q mk _ hinv hne hold hco
          change (if o = occNew then some rcNew else (R.B.coord o).map (RoleCoord.map (.step .refl))) =
            some (mk η) at hco
          by_cases ho : o = occNew
          · simp only [ho, ↓reduceIte, Option.some.injEq] at hco
            exact (hne hco).elim
          · simp only [ite_eq_right ho, Option.map_eq_some_iff] at hco
            obtain ⟨rc₀, hco₀, hEq⟩ := hco
            obtain ⟨η₀, _, rfl⟩ := hinv hEq
            obtain ⟨m, dm, hdm, hk⟩ := hold o η₀ hco₀
            exact ⟨m, dm, hMono.1 m dm hdm, hk⟩
        refine ⟨hStep "ctor" (fun η => .quotMk η) (fun _ => rfl)
            (fun {ζ rc η} h => by cases rc <;> simp [RoleCoord.map, Head.map] at h; exact ⟨_, h.symm, rfl⟩)
            (hNotQuotRole η).1 (fun o' η₀ => (R.hQuotCoord o' η₀).1),
          hStep "lift" (fun η => .quotLift η) (fun _ => rfl)
            (fun {ζ rc η} h => by cases rc <;> simp [RoleCoord.map, Head.map] at h; exact ⟨_, h.symm, rfl⟩)
            (hNotQuotRole η).2.1 (fun o' η₀ => (R.hQuotCoord o' η₀).2.1),
          hStep "ind" (fun η => .quotInd η) (fun _ => rfl)
            (fun {ζ rc η} h => by cases rc <;> simp [RoleCoord.map, Head.map] at h; exact ⟨_, h.symm, rfl⟩)
            (hNotQuotRole η).2.2 (fun o' η₀ => (R.hQuotCoord o' η₀).2.2)⟩
      hDecorInj := hDecorInj₁
      hEqAt := lift_eqAt_snoc hext hEqEq R.hEqAt
      hEqAt' := fun nEq occEq h hk => R.hEqAt' nEq occEq (hEqEq ▸ h) hk
      hQuotAt := hQuotAt₁
      hQuotAt' := hQuotAt₁'
      hQuotMkAt := lift_quotMkAt_snoc hext hQuotMkEq R.hQuotMkAt
      hQuotMkAt' := fun nMk occMk nQ occQ h hk => R.hQuotMkAt' nMk occMk nQ occQ (hQuotMkEq ▸ h) hk
      hQuotRoleAt' := fun nR oR nQ oQ qR h hkr => R.hQuotRoleAt' nR oR nQ oQ qR (hQuotRoleSub _ _ _ _ _ h) hkr
      hEntriesCovered := R.hEntriesCovered
      hPreBody := fun n d val hPB occ hres hk => by
        rcases hPreBodySub n d val hPB with ⟨rfl, rfl⟩ | hPBprev
        · exfalso
          have hro := ((hResOcc₁ n occ).mp hres).1
          rw [hResNew] at hro; cases hro
          rw [hDrop] at hk; cases hk
        · have hne : n ≠ nNew := by
            intro hEq; subst hEq
            have hro := ((hResOcc₁ n occ).mp hres).1
            rw [hResNew] at hro; cases hro
            rw [hDrop] at hk; cases hk
          have hres₀ : R.B.resolve n = some occ := by
            change (if n = nNew then some occNew else R.B.resolve n) = some occ at hres
            simpa [ite_eq_right hne] using hres
          obtain ⟨hnd, u, T', v', hdenT', hdenV', hTy', hV', _, _, _, hCoord', hPred⟩ :=
            R.hPreBody n d val hPBprev occ hres₀ hk
          have ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
            lift_preBody_step .refl hBExtRefl' (.skip R.hSub) hBMap₁
              hMono.2.2.2.1 hMono.2.2.2.2.1 hdenT' hdenV' hTy' hV'
          have hPred₁ := preBodyAtPred_lift (ι₁ := .skip R.ι) (.step .refl) .refl hext hBExtRefl'
            (fun _ => rfl) hMono.2.2.2.1 hMono.2.2.2.2.1 (fun S_pre => hCutSub S_pre n d val) hPred
          simp only [Env.Prefix.sigs, expr_map_refl] at h1 h2 h3 h4 h5 h6 h7 hPred₁
          exact ⟨hnd, u, T', v', h1, h2, h3, h4, h5, h6, h7, hCoord', hPred₁⟩ }

/-- Shared combinator for any kept single-entry non-inductive step (`snocAxiom`, `snocOpaque`,
`snocDef`, `snocQuotTy` with `Keep occNew = true`): extends `E'` by `snoc e'`, `E` by
`snoc (entryMapHead R.ι.toHeadRen e')`, and `ι` by `SigsEmb.keep`. -/
private def step_snocSingle_keep {S₀ S₁ S₂ : RawState} {seed : SeedData S₀}
    {Keep : Occurrence → Bool} {seed' : RestrictedSeed seed Keep}
    {prev : RawOpTrace S₀ S₁} {tr : RawOpTrace S₀ S₂}
    (R : FootprintRestriction seed Keep seed' prev)
    {sig : Sig} (e' : Entry R.ζ' sig) (hE₁' : EnvWF (R.E'.snoc e'))
    (hE₁ : EnvWF (R.E.snoc (entryMapHead R.ι.toHeadRen e')))
    (hNotInd : ∀ ι, sig ≠ .inductive ι)
    (nNew : U32) (dNew : DeclInfo) (occNew : Occurrence)
    (hSafe : dNew.Safe) (hDeclNew : S₂.W.decl nNew = some dNew) (hResNew : S₂.resOcc nNew = some occNew)
    (hKeep : Keep occNew = true)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (rcNew' : RoleCoord (ζ := R.ζ'.snoc sig)) (rcNew : RoleCoord (ζ := R.ζ.snoc sig))
    (hrcIdx' : rcNew'.entryIndex = R.ζ'.length) (hrcIdx : rcNew.entryIndex = R.ζ.length)
    (hRcEq : roleCoordMapHead (SigsEmb.keep (sig := sig) R.ι).toHeadRen rcNew' = rcNew)
    (hNotQuotRole : ∀ η : Head (R.ζ.snoc sig) .quot,
      rcNew ≠ .quotMk η ∧ rcNew ≠ .quotLift η ∧ rcNew ≠ .quotInd η)
    (hAgrees₁' : WorldAgreesC (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)) S₂.g (fun _ => True)
      (LogicalWorld.mk _ (R.E'.snoc e') hE₁' (seed'.preSeed'.trans R.pre').step
        (extendBindingSnocSingle R.B' e' S₂.g (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep))
          nNew occNew rcNew' hrcIdx')
        S₂.nodes S₂.srcLevels List.nil .nil false false))
    (hAgrees₁ : WorldAgreesC S₂.W S₂.g (fun _ => True)
      (LogicalWorld.mk _ (R.E.snoc (entryMapHead R.ι.toHeadRen e')) hE₁ (seed.preSeed.trans R.pre).step
        (extendBindingSnocSingle R.B (entryMapHead R.ι.toHeadRen e') S₂.g S₂.W nNew occNew rcNew hrcIdx)
        S₂.nodes S₂.srcLevels List.nil .nil false false))
    (hEqEq : S₂.eqAt = S₁.eqAt)
    (hQuotMkEq : S₂.quotMkAt = S₁.quotMkAt)
    (hQuotAt₁ : ∀ nQ occQ nEq occEq, S₂.quotAt nQ occQ nEq occEq →
      let e := entryMapHead R.ι.toHeadRen e'
      let B₁ := extendBindingSnocSingle R.B e S₂.g S₂.W nNew occNew rcNew hrcIdx
      ∃ ηq : Head (R.ζ.snoc sig) .quot,
        B₁.resolve nQ = some occQ ∧ B₁.coord occQ = some (.quotTy ηq) ∧
        B₁.resolve nEq = some occEq ∧ B₁.coord occEq = some (.ind ((R.E.snoc e).get ηq).eqHead ⟨0, by decide⟩))
    (hQuotAt₁' : ∀ nQ occQ nEq occEq, S₂.quotAt nQ occQ nEq occEq → Keep occQ = true →
      let B₁' := extendBindingSnocSingle R.B' e' S₂.g (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep))
        nNew occNew rcNew' hrcIdx'
      ∃ ηq' : Head (R.ζ'.snoc sig) .quot,
        B₁'.resolve nQ = some occQ ∧ B₁'.coord occQ = some (.quotTy ηq') ∧
        B₁'.resolve nEq = some occEq ∧ B₁'.coord occEq = some (.ind ((R.E'.snoc e').get ηq').eqHead ⟨0, by decide⟩))
    (hPreBodyNew : ∀ n d val, TraceHasPreBody tr n d val →
      (n = nNew ∧ d = dNew ∧ TraceHasPreBodyAt tr S₁ n d val ∧
        ∃ (hnd : d.params.Nodup) (u : Level d.params.length)
          (T' v' : Expr R.ζ' d.params.length 0),
          ExprDenotes R.E' .all R.B' S₁.nodes S₁.srcLevels d.params hnd .nil (fun _ => none) d.ty T' ∧
          ExprDenotes R.E' .all R.B' S₁.nodes S₁.srcLevels d.params hnd .nil (fun _ => none) val v' ∧
          (R.E'[.nil] ⊢ T' : .sort u) ∧ (R.E'[.nil] ⊢ v' : T') ∧
          ((d.kind = .Opaque ∧ ∃ η' : Head (R.ζ'.snoc sig) (.const .opaque d.params.length),
              rcNew' = .const .opaque d.params.length η' ∧
              (R.E'.snoc e').get η' = .opaque (T'.map (.step .refl))) ∨
           ((∃ hints, d.kind = .Definition val hints) ∧ ∃ η' : Head (R.ζ'.snoc sig) (.const .def d.params.length),
              rcNew' = .const .def d.params.length η' ∧
              (R.E'.snoc e').get η' = .def (T'.map (.step .refl)) (v'.map (.step .refl))))) ∨
      (n ≠ nNew ∧ TraceHasPreBody prev n d val))
    (hCutSub : ∀ S_pre n d val, TraceHasPreBodyAt prev S_pre n d val →
      TraceHasPreBodyAt tr S_pre n d val)
    (hQuotRoleSub : ∀ nR oR nQ oQ qR, TraceHasQuotRole tr nR oR nQ oQ qR →
      TraceHasQuotRole prev nR oR nQ oQ qR) :
    FootprintRestriction seed Keep seed' tr := by
  let e := entryMapHead R.ι.toHeadRen e'
  let W₂' := maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)
  have hResSub : ∀ n occ, R.B.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => ((R.hResOcc n occ).mp h).1
  have hResSub' : ∀ n occ, R.B'.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => hResSub n occ ((R.hResKeep n occ).mp h).1
  have ⟨hFreshRes, _, hFreshOcc⟩ := freshOcc_of_rawStepMono hMono hResSub R.hCoordDom rfl hResNew
  have ⟨hFreshRes', _, hFreshOcc'⟩ := freshOcc_of_rawStepMono hMono hResSub' R.hCoordDom' rfl hResNew
  let B₁' := extendBindingSnocSingle R.B' e' S₂.g W₂' nNew occNew rcNew' hrcIdx'
  let B₁ := extendBindingSnocSingle R.B e S₂.g S₂.W nNew occNew rcNew hrcIdx
  have hOldRes : ∀ n, n ≠ nNew → S₂.resOcc n = S₁.resOcc n := hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWMono' : ∀ n d, (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl n = some d →
      W₂'.decl n = some d := by
    intro n d h
    have hne : n ≠ nNew := by
      intro hEq; subst hEq
      have hnone := (hMono.2.2.1 n rfl).1
      simp only [maskWorld] at h; split at h <;> [cases h; (rw [hnone] at h; cases h)]
    have hDropEq : dropOfKeep S₂.resOcc Keep n = dropOfKeep S₁.resOcc Keep n := by
      simp [dropOfKeep, KeepName, hOldRes n hne]
    by_cases hsd : dropOfKeep S₁.resOcc Keep n = true
    · simp [maskWorld, hsd] at h
    · simp only [maskWorld, ite_eq_right hsd] at h
      simp only [W₂', maskWorld, hDropEq, ite_eq_right hsd]
      exact hMono.1 n d h
  have hext' : BindingTableExtends R.B' B₁' (.step .refl) :=
    bindingTableExtends_snocSingle R.B' e' S₁.g S₂.g (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep))
      W₂' nNew occNew rcNew' hrcIdx' hFreshOcc' hFreshRes' R.hSupportEq'
      hMono.2.2.2.2.2.2.2.2.2.1 hWMono'
  have hext : BindingTableExtends R.B B₁ (.step .refl) :=
    bindingTableExtends_snocSingle R.B e S₁.g S₂.g S₁.W S₂.W nNew occNew rcNew hrcIdx
      hFreshOcc hFreshRes R.hSupportEq hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
  have ⟨hBMap₁, hCoordMap₁⟩ :=
    bindingTableMap_keep_snocSingle e' e S₂.g S₂.W (dropOfKeep S₂.resOcc Keep) nNew occNew
      rcNew' rcNew hrcIdx' hrcIdx hRcEq R.hBMap
      (fun n occ h => ((R.hResKeep n occ).mp h).1) R.hCoordMap
  have hResOcc₁ : ∀ n occ, B₁.resolve n = some occ ↔
      S₂.resOcc n = some occ ∧ ∃ d, S₂.W.decl n = some d ∧ d.Safe := by
    intro n occ
    change (if n = nNew then some occNew else R.B.resolve n) = some occ ↔ _
    by_cases hn : n = nNew
    · subst hn
      simp only [↓reduceIte, Option.some.injEq, hResNew]
      exact ⟨fun h => ⟨h, dNew, hDeclNew, hSafe⟩, fun ⟨h, _⟩ => h⟩
    · simp only [ite_eq_right hn, R.hResOcc n occ, hOldRes n hn]
      constructor
      · rintro ⟨hro, d, hd1, hs⟩; exact ⟨hro, d, hMono.1 n d hd1, hs⟩
      · rintro ⟨hro, d, hd2, hs⟩
        rcases hMono.2.1 n d hd2 with hd1 | hEq
        · exact ⟨hro, d, hd1, hs⟩
        · exact (hn hEq).elim
  have hResKeep₁ : ∀ n occ, B₁'.resolve n = some occ ↔ B₁.resolve n = some occ ∧ Keep occ = true := by
    intro n occ
    change (if n = nNew then some occNew else R.B'.resolve n) = some occ ↔
      (if n = nNew then some occNew else R.B.resolve n) = some occ ∧ Keep occ = true
    by_cases hn : n = nNew
    · subst hn
      simp only [↓reduceIte, Option.some.injEq]
      exact ⟨fun h => ⟨h, h ▸ hKeep⟩, fun ⟨h, _⟩ => h⟩
    · simp only [ite_eq_right hn, R.hResKeep n occ]
  have hCoordDom₁ : ∀ o rc, B₁.coord o = some rc → ∃ n, B₁.resolve n = some o := by
    intro o rc hco
    change (if o = occNew then some rcNew else (R.B.coord o).map (RoleCoord.map (.step .refl))) = some rc at hco
    by_cases ho : o = occNew
    · subst ho; exact ⟨nNew, by change (if nNew = nNew then some o else _) = _; simp⟩
    · simp only [ite_eq_right ho, Option.map_eq_some_iff] at hco
      obtain ⟨rc₀, hco₀, _⟩ := hco
      obtain ⟨n, hn⟩ := R.hCoordDom o rc₀ hco₀
      exact ⟨n, hext.resolve_mono n o hn⟩
  have hCoordDom₁' : ∀ o rc', B₁'.coord o = some rc' → ∃ n, B₁'.resolve n = some o := by
    intro o rc' hco
    change (if o = occNew then some rcNew' else (R.B'.coord o).map (RoleCoord.map (.step .refl))) = some rc' at hco
    by_cases ho : o = occNew
    · subst ho; exact ⟨nNew, by change (if nNew = nNew then some o else _) = _; simp⟩
    · simp only [ite_eq_right ho, Option.map_eq_some_iff] at hco
      obtain ⟨rc₀', hco₀', _⟩ := hco
      obtain ⟨n, hn⟩ := R.hCoordDom' o rc₀' hco₀'
      exact ⟨n, hext'.resolve_mono n o hn⟩
  have hDecorInj₁ : ∀ {ι₀ : IndSig} (η' : Head (R.ζ'.snoc sig) (.inductive ι₀))
      (dec : IndBlockDecor (R.E.snoc e) ((SigsEmb.keep (sig := sig) R.ι).toHeadRen.apply η')),
      B₁.indDecor ((SigsEmb.keep (sig := sig) R.ι).toHeadRen.apply η') = some dec →
      ∃ dec' : IndBlockDecor (R.E'.snoc e') η', B₁'.indDecor η' = some dec' ∧
        dec = indBlockDecorMapHead (SigsEmb.keep (sig := sig) R.ι).toHeadRen dec' := by
    intro ι₀ η' dec hdec
    cases η' with
    | here => exact (hNotInd ι₀ rfl).elim
    | there η₀' =>
      change (R.B.indDecor (R.ι.toHeadRen.apply η₀')).map
        (IndBlockDecor.map (E₁ := R.E) (E₂ := R.E.snoc e) (.step .refl)) = some dec at hdec
      cases h0 : R.B.indDecor (R.ι.toHeadRen.apply η₀') with
      | none => rw [h0] at hdec; cases hdec
      | some dec₀ =>
        rw [h0] at hdec; cases hdec
        obtain ⟨dec₀', hdec₀', rfl⟩ := R.hDecorInj η₀' dec₀ h0
        refine ⟨dec₀'.map (E₁ := R.E') (E₂ := R.E'.snoc e') (.step .refl),
          by change (R.B'.indDecor η₀').map _ = _; rw [hdec₀']; rfl, ?_⟩
        cases dec₀'
        simp only [IndBlockDecor.map, indBlockDecorMapHead]
        congr 1; funext s c
        rw [Ctx.map_eq_mapHead, Ctx.map_eq_mapHead, Ctx.mapHead_comp, Ctx.mapHead_comp]; rfl
  have hEntriesCovered₁ : ∀ {sig₁ : Sig} (η' : Head (R.ζ'.snoc sig) sig₁),
      (∃ η₀' : Head seed'.ζ₀' sig₁, η' = η₀'.map (R.pre'.step (entry := e')).sigs) ∨
      (∃ n occ rc', B₁'.resolve n = some occ ∧ Keep occ = true ∧
        B₁'.coord occ = some rc' ∧ rc'.entryIndex = η'.position) := by
    intro sig₁ η'
    cases η' with
    | here =>
      right
      exact ⟨nNew, occNew, rcNew', by change (if nNew = nNew then _ else _) = _; simp,
        hKeep, by change (if occNew = occNew then _ else _) = _; simp, hrcIdx'⟩
    | there η₀' =>
      rcases R.hEntriesCovered η₀' with ⟨ηs, rfl⟩ | ⟨n, occ, rc', hres, hk, hco, hpos⟩
      · exact .inl ⟨ηs, rfl⟩
      · exact .inr ⟨n, occ, rc'.map (.step .refl), hext'.resolve_mono n occ hres, hk,
          hext'.coord_mono occ rc' hco, by rw [roleCoord_entryIndex_map]; exact hpos⟩
  have hSub₁ : EnvSub (R.E'.snoc e') (R.E.snoc e) (.keep R.ι) := EnvSub.keep R.hSub rfl
  refine
    { ζ := R.ζ.snoc sig
      E := R.E.snoc e
      hE := hE₁
      pre := R.pre.step
      B := B₁
      ζ' := R.ζ'.snoc sig
      E' := R.E'.snoc e'
      hE' := hE₁'
      pre' := R.pre'.step
      ι := .keep R.ι
      B' := B₁'
      hSub := hSub₁
      hEmbExt := fun η₀' => congrArg Head.there (R.hEmbExt η₀')
      hBMap := hBMap₁
      hAgrees := hAgrees₁
      hAgrees' := hAgrees₁'
      hPropStable := propProjMotiveOKStable_snoc_nonInd e hNotInd R.hPropStable
      hPropStable' := propProjMotiveOKStable_snoc_nonInd e' hNotInd R.hPropStable'
      hSupportEq := rfl
      hSupportEq' := rfl
      hResOcc := hResOcc₁
      hResKeep := hResKeep₁
      hCoordMap := hCoordMap₁
      hCoordDom := hCoordDom₁
      hCoordDom' := hCoordDom₁'
      hQuotCoord := fun o η => by
        have hStep : ∀ (q : String) (mk : ∀ {ζ : Sigs}, Head ζ .quot → RoleCoord (ζ := ζ)),
            (∀ {ζ : Sigs} {rc : RoleCoord (ζ := ζ)} {η : Head (ζ.snoc sig) .quot},
              rc.map (Sigs.Prefix.step (sig := sig) .refl) = mk η →
              ∃ η₀ : Head ζ .quot, η = .there η₀ ∧ rc = mk η₀) →
            rcNew ≠ mk η →
            (∀ o' (η₀ : Head R.ζ .quot), R.B.coord o' = some (mk η₀) →
              ∃ m dm, S₁.W.decl m = some dm ∧ dm.kind = .Quot q) →
            B₁.coord o = some (mk η) →
            ∃ m dm, S₂.W.decl m = some dm ∧ dm.kind = .Quot q := by
          intro q mk hinv hne hold hco
          change (if o = occNew then some rcNew else (R.B.coord o).map (RoleCoord.map (.step .refl))) =
            some (mk η) at hco
          by_cases ho : o = occNew
          · simp only [ho, ↓reduceIte, Option.some.injEq] at hco
            exact (hne hco).elim
          · simp only [ite_eq_right ho, Option.map_eq_some_iff] at hco
            obtain ⟨rc₀, hco₀, hEq⟩ := hco
            obtain ⟨η₀, _, rfl⟩ := hinv hEq
            obtain ⟨m, dm, hdm, hk⟩ := hold o η₀ hco₀
            exact ⟨m, dm, hMono.1 m dm hdm, hk⟩
        refine ⟨hStep "ctor" (fun η => .quotMk η)
            (fun {ζ rc η} h => by cases rc <;> simp [RoleCoord.map, Head.map] at h; exact ⟨_, h.symm, rfl⟩)
            (hNotQuotRole η).1 (fun o' η₀ => (R.hQuotCoord o' η₀).1),
          hStep "lift" (fun η => .quotLift η)
            (fun {ζ rc η} h => by cases rc <;> simp [RoleCoord.map, Head.map] at h; exact ⟨_, h.symm, rfl⟩)
            (hNotQuotRole η).2.1 (fun o' η₀ => (R.hQuotCoord o' η₀).2.1),
          hStep "ind" (fun η => .quotInd η)
            (fun {ζ rc η} h => by cases rc <;> simp [RoleCoord.map, Head.map] at h; exact ⟨_, h.symm, rfl⟩)
            (hNotQuotRole η).2.2 (fun o' η₀ => (R.hQuotCoord o' η₀).2.2)⟩
      hDecorInj := hDecorInj₁
      hEqAt := lift_eqAt_snoc hext hEqEq R.hEqAt
      hEqAt' := lift_eqAt_snoc_keep hext' hEqEq R.hEqAt'
      hQuotAt := hQuotAt₁
      hQuotAt' := hQuotAt₁'
      hQuotMkAt := lift_quotMkAt_snoc hext hQuotMkEq R.hQuotMkAt
      hQuotMkAt' := lift_quotMkAt_snoc_keep hext' hQuotMkEq R.hQuotMkAt'
      hQuotRoleAt' := fun nR oR nQ oQ qR h hkr => by
        obtain ⟨ηq', h1, h2, h3, h4⟩ := R.hQuotRoleAt' nR oR nQ oQ qR (hQuotRoleSub _ _ _ _ _ h) hkr
        refine ⟨.there ηq', hext'.resolve_mono _ _ h1, hext'.coord_mono _ _ h2, hext'.resolve_mono _ _ h3, ?_⟩
        rcases h4 with ⟨hq, hco⟩ | ⟨hq, hco⟩ | ⟨hq, hco⟩
        · exact .inl ⟨hq, hext'.coord_mono _ _ hco⟩
        · exact .inr (.inl ⟨hq, hext'.coord_mono _ _ hco⟩)
        · exact .inr (.inr ⟨hq, hext'.coord_mono _ _ hco⟩)
      hEntriesCovered := hEntriesCovered₁
      hPreBody := fun n d val hPB occ hres hk => by
        rcases hPreBodyNew n d val hPB with ⟨rfl, rfl, hCutHere, hnd, u, T', v', hdenT', hdenV', hTy', hV', hEntryNew⟩ | ⟨hne, hPBprev⟩
        · have ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
            lift_preBody_step (.step .refl) hext' hSub₁ hBMap₁
              hMono.2.2.2.1 hMono.2.2.2.2.1 hdenT' hdenV' hTy' hV'
          have hoccEq : occ = occNew := by
            change (if n = n then some occNew else R.B.resolve n) = some occ at hres
            simp only [↓reduceIte, Option.some.injEq] at hres
            exact hres.symm
          have hdenT_full := exprDenotes_mapHead R.hSub.toEnvMap (MapsToHeadRen.all_right .all _) R.hBMap hdenT'
          have hdenV_full := exprDenotes_mapHead R.hSub.toEnvMap (MapsToHeadRen.all_right .all _) R.hBMap hdenV'
          have hTy_full : R.E[.nil] ⊢ T'.mapHead R.ι.toHeadRen : .sort u := defeq_mapHead R.hSub.toEnvMap hTy'
          have hV_full : R.E[.nil] ⊢ v'.mapHead R.ι.toHeadRen : T'.mapHead R.ι.toHeadRen :=
            defeq_mapHead R.hSub.toEnvMap hV'
          have hPred : PreBodyAtPred tr (.keep R.ι) B₁ B₁' n d val hnd u (T'.map (.step .refl)) (v'.map (.step .refl)) :=
            ⟨S₁, R.ζ, R.E, R.hE, seed.preSeed.trans R.pre, R.B,
             R.ζ', R.E', R.hE', seed'.preSeed'.trans R.pre', R.ι, R.B',
             .step .refl, .step .refl, T', v',
             hCutHere, (hMono.2.2.1 n rfl).1, hFreshRes, hFreshRes',
             hMono.2.2.2.1, hMono.2.2.2.2.1,
             R.hSub, hext, hext', (fun _ => rfl), rfl, rfl,
             hdenT', hdenV', hTy', hV',
             hdenT_full, hdenV_full, hV_full,
             fun T_alt hAlt => exprDenotes_unique_defeq_closed R.hE hdenT_full hAlt hTy_full,
             fun v_alt hAlt => exprDenotes_unique_defeq_closed R.hE hdenV_full hAlt hV_full⟩
          have hEntry₁ :
              (d.kind = .Opaque ∧ ∃ η' : Head (R.ζ'.snoc sig) (.const .opaque d.params.length),
                B₁'.coord occ = some (.const .opaque d.params.length η') ∧
                (R.E'.snoc e').get η' = .opaque (T'.map (.step .refl))) ∨
              ((∃ hints, d.kind = .Definition val hints) ∧ ∃ η' : Head (R.ζ'.snoc sig) (.const .def d.params.length),
                B₁'.coord occ = some (.const .def d.params.length η') ∧
                (R.E'.snoc e').get η' = .def (T'.map (.step .refl)) (v'.map (.step .refl))) := by
            rcases hEntryNew with ⟨hknd, η', hrcEq, hget⟩ | ⟨hknd, η', hrcEq, hget⟩
            · exact .inl ⟨hknd, η', by change (if occ = occNew then some rcNew' else _) = _; simp only [hoccEq, ↓reduceIte, hrcEq], hget⟩
            · exact .inr ⟨hknd, η', by change (if occ = occNew then some rcNew' else _) = _; simp only [hoccEq, ↓reduceIte, hrcEq], hget⟩
          exact ⟨hnd, u, T'.map (.step .refl), v'.map (.step .refl), h1, h2, h3, h4, h5, h6, h7, hEntry₁, hPred⟩
        · have hres₀ : R.B.resolve n = some occ := by
            change (if n = nNew then some occNew else R.B.resolve n) = some occ at hres
            simpa [ite_eq_right hne] using hres
          obtain ⟨hnd, u, T', v', hdenT', hdenV', hTy', hV', _, _, _, hEntryEq, hPred⟩ :=
            R.hPreBody n d val hPBprev occ hres₀ hk
          have ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
            lift_preBody_step (.step .refl) hext' hSub₁ hBMap₁
              hMono.2.2.2.1 hMono.2.2.2.2.1 hdenT' hdenV' hTy' hV'
          have hEntryEq₁ :
              (d.kind = .Opaque ∧ ∃ η' : Head (R.ζ'.snoc sig) (.const .opaque d.params.length),
                B₁'.coord occ = some (.const .opaque d.params.length η') ∧
                (R.E'.snoc e').get η' = .opaque (T'.map (.step .refl))) ∨
              ((∃ hints, d.kind = .Definition val hints) ∧ ∃ η' : Head (R.ζ'.snoc sig) (.const .def d.params.length),
                B₁'.coord occ = some (.const .def d.params.length η') ∧
                (R.E'.snoc e').get η' = .def (T'.map (.step .refl)) (v'.map (.step .refl))) := by
            rcases hEntryEq with ⟨hknd, η', hco', hget⟩ | ⟨hknd, η', hco', hget⟩
            · exact .inl ⟨hknd, .there η', hext'.coord_mono occ (.const .opaque d.params.length η') hco',
                by simp [Env.get, hget, Entry.map]⟩
            · exact .inr ⟨hknd, .there η', hext'.coord_mono occ (.const .def d.params.length η') hco',
                by simp [Env.get, hget, Entry.map]⟩
          have hPred₁ := preBodyAtPred_lift (ι₁ := .keep R.ι) (.step .refl) (.step .refl) hext hext'
            (fun _ => rfl) hMono.2.2.2.1 hMono.2.2.2.2.1 (fun S_pre => hCutSub S_pre n d val) hPred
          exact ⟨hnd, u, T'.map (.step .refl), v'.map (.step .refl), h1, h2, h3, h4, h5, h6, h7, hEntryEq₁, hPred₁⟩ }

/-- Helper: build `WorldAgreesC` for `snocAxiom` on any `(W₀ → W₁)` world. -/
private theorem agrees_snocAxiom_world {S₁ S₂ : RawState}
    {W₁_cur W₂_cur : World} {L₀ : LogicalWorld}
    {nNew : U32} {dNew : DeclInfo} {occNew : Occurrence}
    {hndNew : dNew.params.Nodup} {hSafe : dNew.Safe} {hKind : dNew.kind = .Axiom}
    {ty₀ : Expr L₀.ζ dNew.params.length 0} {lu : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₁_cur S₁.g (fun _ => True) L₀)
    (hPropStable : PropProjMotiveOKStable L₀.E L₀.pre)
    (hSupEq : L₀.B.support = supportOf S₁.g W₁_cur L₀.B.resolve)
    (hLnd : L₀.nodes = S₁.nodes) (hLlev : L₀.srcLevels = S₁.srcLevels)
    (hDeclNew : W₂_cur.decl nNew = some dNew)
    (hWMono : ∀ n d, W₁_cur.decl n = some d → W₂_cur.decl n = some d)
    (hWBack : ∀ n d, W₂_cur.decl n = some d → n ≠ nNew → W₁_cur.decl n = some d)
    (_hW1Sub : ∀ n, S₁.W.decl n = none → W₁_cur.decl n = none)
    (hFreshRes : L₀.B.resolve nNew = none)
    (hFreshOccRes : ∀ m, L₀.B.resolve m ≠ some occNew)
    (hFreshOcc : L₀.B.coord occNew = none)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hNodeEq : W₂_cur.node = S₂.W.node)
    (hSrcEq : W₂_cur.srcLevel = S₂.W.srcLevel)
    (hLvlEq : W₂_cur.level = S₂.W.level)
    (hKnown : GenKnownMatch W₂_cur S₂.g)
    (hNatOpEq : ∀ n d, W₁_cur.decl n = some d → W₂_cur.natOp n = W₁_cur.natOp n ∧
      (W₂_cur.authorized n ↔ W₁_cur.authorized n))
    (hNatBack : ∀ op x y r, NativeResult W₂_cur op x y r → NativeResult W₁_cur op x y r)
    (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `String.ofList ≠ some nNew)
    (hResOldSp : ∀ sp n d, S₂.g.resolve sp = some n → W₂_cur.decl n = some d → d.Safe →
      S₂.g.resolve sp ≠ some nNew → S₁.g.resolve sp = some n ∧ W₁_cur.decl n = some d)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort lu) :
    let hE₁ : EnvWF (L₀.E.snoc (.axiom ty₀)) := .snoc L₀.hE (.axiom ⟨lu, htyTy⟩)
    let B₁ := extendBindingSnocSingle L₀.B (.axiom ty₀) S₂.g W₂_cur nNew occNew
      (.const .axiom dNew.params.length .here) rfl
    WorldAgreesC W₂_cur S₂.g (fun _ => True)
      (LogicalWorld.mk _ (L₀.E.snoc (.axiom ty₀)) hE₁ L₀.pre.step B₁
        S₂.nodes S₂.srcLevels List.nil .nil false false) := by
  let B₁ := extendBindingSnocSingle L₀.B (.axiom ty₀) S₂.g W₂_cur nNew occNew
    (.const .axiom dNew.params.length .here) rfl
  have hext := bindingTableExtends_snocSingle L₀.B (.axiom ty₀) S₁.g S₂.g W₁_cur W₂_cur
    nNew occNew (.const .axiom dNew.params.length .here) rfl hFreshOcc hFreshRes hSupEq
    hMono.2.2.2.2.2.2.2.2.2.1 hWMono
  have hResSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₂_cur.decl n = some d ∧ d.Safe := by
    intro n occ hr
    change (if n = nNew then some occNew else L₀.B.resolve n) = some occ at hr
    by_cases hn : n = nNew
    · subst hn; exact ⟨dNew, hDeclNew, hSafe⟩
    · simp only [ite_eq_right hn] at hr
      obtain ⟨d, hd1, hs⟩ := hL₀.resolveSafe n occ hr
      exact ⟨d, hWMono n d hd1, hs⟩
  have hResFoot : ∀ n d, CFootprint W₂_cur S₂.g (fun _ => True) n → W₂_cur.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ := by
    intro n d _ hd hs
    by_cases hn : n = nNew
    · subst hn; exact ⟨occNew, by change (if n = n then some occNew else _) = _; simp⟩
    · obtain ⟨occ, hocc⟩ := hL₀.resolvesSafeFoot n d (.ofKey trivial) (hWBack n d hd hn) hs
      exact ⟨occ, hext.resolve_mono n occ hocc⟩
  refine const_decl_step_axiom_sound hL₀ hKind htyD htyP htyTy
    S₂.nodes S₂.srcLevels List.nil .nil false false B₁ hext
    (by rw [hLnd]; exact hMono.2.2.2.1) (by rw [hLlev]; exact hMono.2.2.2.2.1)
    (fun η dec₁ h => by
      change (L₀.B.indDecor η).map _ = some dec₁ at h
      cases h0 : L₀.B.indDecor η with
      | none => rw [h0] at h; cases h
      | some dec₀ => rw [h0] at h; cases h; exact ⟨dec₀, rfl, rfl⟩)
    (by change (if occNew = occNew then _ else _) = _; simp)
    (fun n d occ hd hr => by
      change (if n = nNew then some occNew else L₀.B.resolve n) = some occ at hr
      by_cases hn : n = nNew
      · subst hn
        simp only [↓reduceIte, Option.some.injEq] at hr
        rw [hDeclNew] at hd; cases hd; exact .inr ⟨rfl, rfl, hr.symm⟩
      · simp only [ite_eq_right hn] at hr
        exact .inl ⟨hWBack n d hd hn, hr⟩)
    hResSafe hResFoot
    (supportOf_spellingsAgree S₂.g W₂_cur B₁.resolve (fun n d hd hs => hResFoot n d (.ofKey trivial) hd hs))
    hKnown
    (fun e nd h => (hMono.2.2.2.2.2.1 e nd).mp (hNodeEq ▸ h))
    (fun e nd h => hNodeEq.symm ▸ (hMono.2.2.2.2.2.1 e nd).mpr h)
    (fun l v h => hMono.2.2.2.2.2.2.1 l v (hSrcEq ▸ h))
    (fun l v h => hMono.2.2.2.2.2.2.2.1 l v (hLvlEq ▸ h))
    ⟨fun n d hg hd hs => hResOldSp `Nat n d hg hd hs hNotRes.1,
     fun n d hg hd hs => hResOldSp `Nat.zero n d hg hd hs hNotRes.2.1,
     fun n d hg hd hs => hResOldSp `Nat.succ n d hg hd hs hNotRes.2.2.1,
     fun n d hg hd hs => hResOldSp `Bool n d hg hd hs hNotRes.2.2.2.1⟩
    (fun cname op x y r occ rc hcls hop hauth hnr hres hco => by
      have hne : cname ≠ nNew := by
        intro hEq; subst hEq
        have h1 := hcls.1
        simp [World.cls, hDeclNew, classOf, hKind] at h1
      change (if cname = nNew then some occNew else L₀.B.resolve cname) = some occ at hres
      simp only [ite_eq_right hne] at hres
      obtain ⟨d, hd1, _⟩ := hL₀.resolveSafe cname occ hres
      have hd2 := hWMono cname d hd1
      have hneOcc : occ ≠ occNew := fun h => hFreshOccRes cname (h ▸ hres)
      change (if occ = occNew then _ else (L₀.B.coord occ).map _) = some rc at hco
      simp only [ite_eq_right hneOcc, Option.map_eq_some_iff] at hco
      obtain ⟨rc₀, hco₀, rfl⟩ := hco
      have hcls1 : W₁_cur.ClassIs cname .Definition := by
        refine ⟨?_, hcls.2⟩
        have h1 := hcls.1
        simp only [World.cls, hd2] at h1
        simp only [World.cls, hd1, h1]
      have ⟨hop1, hauth1⟩ := hNatOpEq cname d hd1
      exact ⟨rc₀, hcls1, hop1.symm.trans hop, hauth1.mp hauth, hNatBack op x y r hnr, hres, hco₀, rfl⟩)
    (PropProjMotiveOKStable.to_propProjMotiveOK (propProjMotiveOKStable_snoc_nonInd (.axiom ty₀) (fun _ h => by cases h) hPropStable))

/-- Helper: build `WorldAgreesC` for `snocOpaque` on any `(W₁_cur → W₂_cur)` world. -/
private theorem agrees_snocOpaque_world {S₁ S₂ : RawState}
    {W₁_cur W₂_cur : World} {L₀ : LogicalWorld}
    {nNew : U32} {dNew : DeclInfo} {occNew : Occurrence}
    {hndNew : dNew.params.Nodup} {hSafe : dNew.Safe} {hKind : dNew.kind = .Opaque}
    {ty₀ v₀ : Expr L₀.ζ dNew.params.length 0} {lu : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₁_cur S₁.g (fun _ => True) L₀)
    (hPropStable : PropProjMotiveOKStable L₀.E L₀.pre)
    (hSupEq : L₀.B.support = supportOf S₁.g W₁_cur L₀.B.resolve)
    (hLnd : L₀.nodes = S₁.nodes) (hLlev : L₀.srcLevels = S₁.srcLevels)
    (hDeclNew : W₂_cur.decl nNew = some dNew)
    (hWMono : ∀ n d, W₁_cur.decl n = some d → W₂_cur.decl n = some d)
    (hWBack : ∀ n d, W₂_cur.decl n = some d → n ≠ nNew → W₁_cur.decl n = some d)
    (_hW1Sub : ∀ n, S₁.W.decl n = none → W₁_cur.decl n = none)
    (hFreshRes : L₀.B.resolve nNew = none)
    (hFreshOccRes : ∀ m, L₀.B.resolve m ≠ some occNew)
    (hFreshOcc : L₀.B.coord occNew = none)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hNodeEq : W₂_cur.node = S₂.W.node) (hSrcEq : W₂_cur.srcLevel = S₂.W.srcLevel)
    (hLvlEq : W₂_cur.level = S₂.W.level) (hKnown : GenKnownMatch W₂_cur S₂.g)
    (hNatOpEq : ∀ n d, W₁_cur.decl n = some d → W₂_cur.natOp n = W₁_cur.natOp n ∧
      (W₂_cur.authorized n ↔ W₁_cur.authorized n))
    (hNatBack : ∀ op x y r, NativeResult W₂_cur op x y r → NativeResult W₁_cur op x y r)
    (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `String.ofList ≠ some nNew)
    (hResOldSp : ∀ sp n d, S₂.g.resolve sp = some n → W₂_cur.decl n = some d → d.Safe →
      S₂.g.resolve sp ≠ some nNew → S₁.g.resolve sp = some n ∧ W₁_cur.decl n = some d)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort lu)
    (hvTy : L₀.E[.nil] ⊢ v₀ : ty₀) :
    let hE₁ : EnvWF (L₀.E.snoc (.opaque ty₀)) := .snoc L₀.hE (.opaque hvTy ⟨lu, htyTy⟩)
    let B₁ := extendBindingSnocSingle L₀.B (.opaque ty₀) S₂.g W₂_cur nNew occNew
      (.const .opaque dNew.params.length .here) rfl
    WorldAgreesC W₂_cur S₂.g (fun _ => True)
      (LogicalWorld.mk _ (L₀.E.snoc (.opaque ty₀)) hE₁ L₀.pre.step B₁
        S₂.nodes S₂.srcLevels List.nil .nil false false) := by
  let B₁ := extendBindingSnocSingle L₀.B (.opaque ty₀) S₂.g W₂_cur nNew occNew
    (.const .opaque dNew.params.length .here) rfl
  have hext := bindingTableExtends_snocSingle L₀.B (.opaque ty₀) S₁.g S₂.g W₁_cur W₂_cur
    nNew occNew (.const .opaque dNew.params.length .here) rfl hFreshOcc hFreshRes hSupEq
    hMono.2.2.2.2.2.2.2.2.2.1 hWMono
  have hResSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₂_cur.decl n = some d ∧ d.Safe := by
    intro n occ hr
    change (if n = nNew then some occNew else L₀.B.resolve n) = some occ at hr
    by_cases hn : n = nNew
    · subst hn; exact ⟨dNew, hDeclNew, hSafe⟩
    · simp only [ite_eq_right hn] at hr
      obtain ⟨d, hd1, hs⟩ := hL₀.resolveSafe n occ hr
      exact ⟨d, hWMono n d hd1, hs⟩
  have hResFoot : ∀ n d, CFootprint W₂_cur S₂.g (fun _ => True) n → W₂_cur.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ := by
    intro n d _ hd hs
    by_cases hn : n = nNew
    · subst hn; exact ⟨occNew, by change (if n = n then some occNew else _) = _; simp⟩
    · obtain ⟨occ, hocc⟩ := hL₀.resolvesSafeFoot n d (.ofKey trivial) (hWBack n d hd hn) hs
      exact ⟨occ, hext.resolve_mono n occ hocc⟩
  refine const_decl_step_opaque_sound hL₀ hKind htyD htyP htyTy hvTy
    S₂.nodes S₂.srcLevels List.nil .nil false false B₁ hext
    (by rw [hLnd]; exact hMono.2.2.2.1) (by rw [hLlev]; exact hMono.2.2.2.2.1)
    (fun η dec₁ h => by
      change (L₀.B.indDecor η).map _ = some dec₁ at h
      cases h0 : L₀.B.indDecor η with
      | none => rw [h0] at h; cases h
      | some dec₀ => rw [h0] at h; cases h; exact ⟨dec₀, rfl, rfl⟩)
    (by change (if occNew = occNew then _ else _) = _; simp)
    (fun n d occ hd hr => by
      change (if n = nNew then some occNew else L₀.B.resolve n) = some occ at hr
      by_cases hn : n = nNew
      · subst hn
        simp only [↓reduceIte, Option.some.injEq] at hr
        rw [hDeclNew] at hd; cases hd; exact .inr ⟨rfl, rfl, hr.symm⟩
      · simp only [ite_eq_right hn] at hr
        exact .inl ⟨hWBack n d hd hn, hr⟩)
    hResSafe hResFoot
    (supportOf_spellingsAgree S₂.g W₂_cur B₁.resolve (fun n d hd hs => hResFoot n d (.ofKey trivial) hd hs))
    hKnown
    (fun e nd h => (hMono.2.2.2.2.2.1 e nd).mp (hNodeEq ▸ h))
    (fun e nd h => hNodeEq.symm ▸ (hMono.2.2.2.2.2.1 e nd).mpr h)
    (fun l v h => hMono.2.2.2.2.2.2.1 l v (hSrcEq ▸ h))
    (fun l v h => hMono.2.2.2.2.2.2.2.1 l v (hLvlEq ▸ h))
    ⟨fun n d hg hd hs => hResOldSp `Nat n d hg hd hs hNotRes.1,
     fun n d hg hd hs => hResOldSp `Nat.zero n d hg hd hs hNotRes.2.1,
     fun n d hg hd hs => hResOldSp `Nat.succ n d hg hd hs hNotRes.2.2.1,
     fun n d hg hd hs => hResOldSp `Bool n d hg hd hs hNotRes.2.2.2.1⟩
    (fun cname op x y r occ rc hcls hop hauth hnr hres hco => by
      have hne : cname ≠ nNew := by
        intro hEq; subst hEq
        have h1 := hcls.1
        simp [World.cls, hDeclNew, classOf, hKind] at h1
      change (if cname = nNew then some occNew else L₀.B.resolve cname) = some occ at hres
      simp only [ite_eq_right hne] at hres
      obtain ⟨d, hd1, _⟩ := hL₀.resolveSafe cname occ hres
      have hd2 := hWMono cname d hd1
      have hneOcc : occ ≠ occNew := fun h => hFreshOccRes cname (h ▸ hres)
      change (if occ = occNew then _ else (L₀.B.coord occ).map _) = some rc at hco
      simp only [ite_eq_right hneOcc, Option.map_eq_some_iff] at hco
      obtain ⟨rc₀, hco₀, rfl⟩ := hco
      have hcls1 : W₁_cur.ClassIs cname .Definition := by
        refine ⟨?_, hcls.2⟩
        have h1 := hcls.1
        simp only [World.cls, hd2] at h1
        simp only [World.cls, hd1, h1]
      have ⟨hop1, hauth1⟩ := hNatOpEq cname d hd1
      exact ⟨rc₀, hcls1, hop1.symm.trans hop, hauth1.mp hauth, hNatBack op x y r hnr, hres, hco₀, rfl⟩)
    (PropProjMotiveOKStable.to_propProjMotiveOK (propProjMotiveOKStable_snoc_nonInd (.opaque ty₀) (fun _ h => by cases h) hPropStable))

/-- Helper: build `WorldAgreesC` for `snocDef` on any `(W₁_cur → W₂_cur)` world. -/
private theorem agrees_snocDef_world {S₁ S₂ : RawState}
    {W₁_cur W₂_cur : World} {L₀ : LogicalWorld}
    {nNew : U32} {dNew : DeclInfo} {occNew : Occurrence} {val : U32} {hints : env.Hints}
    {hndNew : dNew.params.Nodup} {hSafe : dNew.Safe} {hKind : dNew.kind = .Definition val hints}
    {ty₀ v₀ : Expr L₀.ζ dNew.params.length 0} {lu : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₁_cur S₁.g (fun _ => True) L₀)
    (hPropStable : PropProjMotiveOKStable L₀.E L₀.pre)
    (hSupEq : L₀.B.support = supportOf S₁.g W₁_cur L₀.B.resolve)
    (hLnd : L₀.nodes = S₁.nodes) (hLlev : L₀.srcLevels = S₁.srcLevels)
    (hDeclNew : W₂_cur.decl nNew = some dNew)
    (hWMono : ∀ n d, W₁_cur.decl n = some d → W₂_cur.decl n = some d)
    (hWBack : ∀ n d, W₂_cur.decl n = some d → n ≠ nNew → W₁_cur.decl n = some d)
    (_hW1Sub : ∀ n, S₁.W.decl n = none → W₁_cur.decl n = none)
    (hFreshRes : L₀.B.resolve nNew = none)
    (hFreshOccRes : ∀ m, L₀.B.resolve m ≠ some occNew)
    (hFreshOcc : L₀.B.coord occNew = none)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hNodeEq : W₂_cur.node = S₂.W.node) (hSrcEq : W₂_cur.srcLevel = S₂.W.srcLevel)
    (hLvlEq : W₂_cur.level = S₂.W.level) (hKnown : GenKnownMatch W₂_cur S₂.g)
    (hNatOpEq : ∀ n d, W₁_cur.decl n = some d → W₂_cur.natOp n = W₁_cur.natOp n ∧
      (W₂_cur.authorized n ↔ W₁_cur.authorized n))
    (hNatBack : ∀ op x y r, NativeResult W₂_cur op x y r → NativeResult W₁_cur op x y r)
    (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew)
    (hResOldSp : ∀ sp n d, S₂.g.resolve sp = some n → W₂_cur.decl n = some d → d.Safe →
      S₂.g.resolve sp ≠ some nNew → S₁.g.resolve sp = some n ∧ W₁_cur.decl n = some d)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort lu)
    (hvD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) val v₀)
    (hvP : ExprProjTeleOK L₀.E L₀.B L₀.nodes val v₀)
    (hvTy : L₀.E[.nil] ⊢ v₀ : ty₀)
    (hNatNew : ∀ op x y r,
      W₂_cur.natOp nNew = some op → W₂_cur.authorized nNew → NativeResult W₂_cur op x y r →
      let E₁ := L₀.E.snoc (.def ty₀ v₀)
      let B₁ := extendBindingSnocSingle L₀.B (.def ty₀ v₀) S₂.g W₂_cur nNew occNew
        (.const .def dNew.params.length .here) rfl
      ∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.const .def dNew.params.length)) 0 0),
        denoteCoord E₁ B₁ (.const .def dNew.params.length .here) List.nil = some h' ∧
        litN E₁ B₁ x = some a' ∧ litN E₁ B₁ y = some b' ∧
        (∀ z, r = .nat z → litN E₁ B₁ z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
            denoteCoord E₁ B₁ brc List.nil = some r') ∧
        (E₁[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)) :
    let hE₁ : EnvWF (L₀.E.snoc (.def ty₀ v₀)) := .snoc L₀.hE (.def ⟨lu, htyTy⟩ hvTy)
    let B₁ := extendBindingSnocSingle L₀.B (.def ty₀ v₀) S₂.g W₂_cur nNew occNew
      (.const .def dNew.params.length .here) rfl
    WorldAgreesC W₂_cur S₂.g (fun _ => True)
      (LogicalWorld.mk _ (L₀.E.snoc (.def ty₀ v₀)) hE₁ L₀.pre.step B₁
        S₂.nodes S₂.srcLevels List.nil .nil false false) := by
  let B₁ := extendBindingSnocSingle L₀.B (.def ty₀ v₀) S₂.g W₂_cur nNew occNew
    (.const .def dNew.params.length .here) rfl
  have hext := bindingTableExtends_snocSingle L₀.B (.def ty₀ v₀) S₁.g S₂.g W₁_cur W₂_cur
    nNew occNew (.const .def dNew.params.length .here) rfl hFreshOcc hFreshRes hSupEq
    hMono.2.2.2.2.2.2.2.2.2.1 hWMono
  have hResSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₂_cur.decl n = some d ∧ d.Safe := by
    intro n occ hr
    change (if n = nNew then some occNew else L₀.B.resolve n) = some occ at hr
    by_cases hn : n = nNew
    · subst hn; exact ⟨dNew, hDeclNew, hSafe⟩
    · simp only [ite_eq_right hn] at hr
      obtain ⟨d, hd1, hs⟩ := hL₀.resolveSafe n occ hr
      exact ⟨d, hWMono n d hd1, hs⟩
  have hResFoot : ∀ n d, CFootprint W₂_cur S₂.g (fun _ => True) n → W₂_cur.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ := by
    intro n d _ hd hs
    by_cases hn : n = nNew
    · subst hn; exact ⟨occNew, by change (if n = n then some occNew else _) = _; simp⟩
    · obtain ⟨occ, hocc⟩ := hL₀.resolvesSafeFoot n d (.ofKey trivial) (hWBack n d hd hn) hs
      exact ⟨occ, hext.resolve_mono n occ hocc⟩
  refine const_decl_step_def_sound hL₀ hKind htyD htyP htyTy hvD hvP hvTy
    S₂.nodes S₂.srcLevels List.nil .nil false false B₁ hext
    (by rw [hLnd]; exact hMono.2.2.2.1) (by rw [hLlev]; exact hMono.2.2.2.2.1)
    (fun η dec₁ h => by
      change (L₀.B.indDecor η).map _ = some dec₁ at h
      cases h0 : L₀.B.indDecor η with
      | none => rw [h0] at h; cases h
      | some dec₀ => rw [h0] at h; cases h; exact ⟨dec₀, rfl, rfl⟩)
    (by change (if occNew = occNew then _ else _) = _; simp)
    (fun n d occ hd hr => by
      change (if n = nNew then some occNew else L₀.B.resolve n) = some occ at hr
      by_cases hn : n = nNew
      · subst hn
        simp only [↓reduceIte, Option.some.injEq] at hr
        rw [hDeclNew] at hd; cases hd; exact .inr ⟨rfl, rfl, hr.symm⟩
      · simp only [ite_eq_right hn] at hr
        exact .inl ⟨hWBack n d hd hn, hr⟩)
    hResSafe hResFoot
    (supportOf_spellingsAgree S₂.g W₂_cur B₁.resolve (fun n d hd hs => hResFoot n d (.ofKey trivial) hd hs))
    hKnown
    (fun e nd h => (hMono.2.2.2.2.2.1 e nd).mp (hNodeEq ▸ h))
    (fun e nd h => hNodeEq.symm ▸ (hMono.2.2.2.2.2.1 e nd).mpr h)
    (fun l v h => hMono.2.2.2.2.2.2.1 l v (hSrcEq ▸ h))
    (fun l v h => hMono.2.2.2.2.2.2.2.1 l v (hLvlEq ▸ h))
    ⟨fun n d hg hd hs => hResOldSp `Nat n d hg hd hs hNotRes.1,
     fun n d hg hd hs => hResOldSp `Nat.zero n d hg hd hs hNotRes.2.1,
     fun n d hg hd hs => hResOldSp `Nat.succ n d hg hd hs hNotRes.2.2.1,
     fun n d hg hd hs => hResOldSp `Bool n d hg hd hs hNotRes.2.2.2⟩
    (fun cname op x y r occ rc hcls hop hauth hnr hres hco => by
      by_cases hne : cname = nNew
      · subst hne
        change (if cname = cname then some occNew else _) = some occ at hres
        simp only [↓reduceIte, Option.some.injEq] at hres; subst hres
        change (if occNew = occNew then _ else _) = some rc at hco
        simp only [↓reduceIte, Option.some.injEq] at hco; subst hco
        exact .inr (hNatNew op x y r hop hauth hnr)
      · change (if cname = nNew then some occNew else L₀.B.resolve cname) = some occ at hres
        simp only [ite_eq_right hne] at hres
        obtain ⟨d, hd1, _⟩ := hL₀.resolveSafe cname occ hres
        have hd2 := hWMono cname d hd1
        have hneOcc : occ ≠ occNew := fun h => hFreshOccRes cname (h ▸ hres)
        change (if occ = occNew then _ else (L₀.B.coord occ).map _) = some rc at hco
        simp only [ite_eq_right hneOcc, Option.map_eq_some_iff] at hco
        obtain ⟨rc₀, hco₀, rfl⟩ := hco
        have hcls1 : W₁_cur.ClassIs cname .Definition := by
          refine ⟨?_, hcls.2⟩
          have h1 := hcls.1
          simp only [World.cls, hd2] at h1
          simp only [World.cls, hd1, h1]
        have ⟨hop1, hauth1⟩ := hNatOpEq cname d hd1
        exact .inl ⟨rc₀, hcls1, hop1.symm.trans hop, hauth1.mp hauth, hNatBack op x y r hnr, hres, hco₀, rfl⟩)
    (PropProjMotiveOKStable.to_propProjMotiveOK (propProjMotiveOKStable_snoc_nonInd (.def ty₀ v₀) (fun _ h => by cases h) hPropStable))

/-- Helper: build `WorldAgreesC` for `snocQuotTy` on any `(W₁_cur → W₂_cur)` world. -/
private theorem agrees_snocQuotTy_world {S₁ S₂ : RawState}
    {W₁_cur W₂_cur : World} {L₀ : LogicalWorld}
    {nNew : U32} {dNew : DeclInfo} {occNew : Occurrence}
    {ηeq : Head L₀.ζ (.inductive Eq.sig)}
    {hndNew : dNew.params.Nodup} {hSafe : dNew.Safe} {hKind : dNew.kind = .Quot "type"}
    {ty₀ : Expr L₀.ζ dNew.params.length 0} {lu : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₁_cur S₁.g (fun _ => True) L₀)
    (hEq : (L₀.E.get ηeq).block = Eq.block)
    (hPropStable : PropProjMotiveOKStable L₀.E L₀.pre)
    (hSupEq : L₀.B.support = supportOf S₁.g W₁_cur L₀.B.resolve)
    (hLnd : L₀.nodes = S₁.nodes) (hLlev : L₀.srcLevels = S₁.srcLevels)
    (hDeclNew : W₂_cur.decl nNew = some dNew)
    (hWMono : ∀ n d, W₁_cur.decl n = some d → W₂_cur.decl n = some d)
    (hWBack : ∀ n d, W₂_cur.decl n = some d → n ≠ nNew → W₁_cur.decl n = some d)
    (_hW1Sub : ∀ n, S₁.W.decl n = none → W₁_cur.decl n = none)
    (hFreshRes : L₀.B.resolve nNew = none)
    (hFreshOccRes : ∀ m, L₀.B.resolve m ≠ some occNew)
    (hFreshOcc : L₀.B.coord occNew = none)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hNodeEq : W₂_cur.node = S₂.W.node) (hSrcEq : W₂_cur.srcLevel = S₂.W.srcLevel)
    (hLvlEq : W₂_cur.level = S₂.W.level) (hKnown : GenKnownMatch W₂_cur S₂.g)
    (hNatOpEq : ∀ n d, W₁_cur.decl n = some d → W₂_cur.natOp n = W₁_cur.natOp n ∧
      (W₂_cur.authorized n ↔ W₁_cur.authorized n))
    (hNatBack : ∀ op x y r, NativeResult W₂_cur op x y r → NativeResult W₁_cur op x y r)
    (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `String.ofList ≠ some nNew)
    (hResOldSp : ∀ sp n d, S₂.g.resolve sp = some n → W₂_cur.decl n = some d → d.Safe →
      S₂.g.resolve sp ≠ some nNew → S₁.g.resolve sp = some n ∧ W₁_cur.decl n = some d)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort lu)
    (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dNew.params.length),
      ∃ H : HeadSpec (L₀.ζ.snoc .quot) ℓ,
        quotHeadSpec (L₀.E.snoc (.quot ηeq)) .here .type ls = some H ∧
        ((L₀.E.snoc (.quot ηeq))[.nil] ⊢ H.type ≡
          (ty₀.map (.step .refl)){fun i : Param dNew.params.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
    let hE₁ : EnvWF (L₀.E.snoc (.quot ηeq)) := .snoc L₀.hE (.quot hEq)
    let B₁ := extendBindingSnocSingle L₀.B (.quot ηeq) S₂.g W₂_cur nNew occNew (.quotTy .here) rfl
    WorldAgreesC W₂_cur S₂.g (fun _ => True)
      (LogicalWorld.mk _ (L₀.E.snoc (.quot ηeq)) hE₁ L₀.pre.step B₁
        S₂.nodes S₂.srcLevels List.nil .nil false false) := by
  let B₁ := extendBindingSnocSingle L₀.B (.quot ηeq) S₂.g W₂_cur nNew occNew (.quotTy .here) rfl
  have hext := bindingTableExtends_snocSingle L₀.B (.quot ηeq) S₁.g S₂.g W₁_cur W₂_cur
    nNew occNew (.quotTy .here) rfl hFreshOcc hFreshRes hSupEq hMono.2.2.2.2.2.2.2.2.2.1 hWMono
  have hResSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₂_cur.decl n = some d ∧ d.Safe := by
    intro n occ hr
    change (if n = nNew then some occNew else L₀.B.resolve n) = some occ at hr
    by_cases hn : n = nNew
    · subst hn; exact ⟨dNew, hDeclNew, hSafe⟩
    · simp only [ite_eq_right hn] at hr
      obtain ⟨d, hd1, hs⟩ := hL₀.resolveSafe n occ hr
      exact ⟨d, hWMono n d hd1, hs⟩
  have hResFoot : ∀ n d, CFootprint W₂_cur S₂.g (fun _ => True) n → W₂_cur.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ := by
    intro n d _ hd hs
    by_cases hn : n = nNew
    · subst hn; exact ⟨occNew, by change (if n = n then some occNew else _) = _; simp⟩
    · obtain ⟨occ, hocc⟩ := hL₀.resolvesSafeFoot n d (.ofKey trivial) (hWBack n d hd hn) hs
      exact ⟨occ, hext.resolve_mono n occ hocc⟩
  refine quot_decl_step_type_sound hL₀ hEq hKind htyD htyP htyTy
    S₂.nodes S₂.srcLevels List.nil .nil false false B₁ hext
    (by rw [hLnd]; exact hMono.2.2.2.1) (by rw [hLlev]; exact hMono.2.2.2.2.1)
    (fun η dec₁ h => by
      change (L₀.B.indDecor η).map _ = some dec₁ at h
      cases h0 : L₀.B.indDecor η with
      | none => rw [h0] at h; cases h
      | some dec₀ => rw [h0] at h; cases h; exact ⟨dec₀, rfl, rfl⟩)
    (by change (if occNew = occNew then _ else _) = _; simp)
    (fun n d occ hd hr => by
      change (if n = nNew then some occNew else L₀.B.resolve n) = some occ at hr
      by_cases hn : n = nNew
      · subst hn
        simp only [↓reduceIte, Option.some.injEq] at hr
        rw [hDeclNew] at hd; cases hd; exact .inr ⟨rfl, rfl, hr.symm⟩
      · simp only [ite_eq_right hn] at hr
        exact .inl ⟨hWBack n d hd hn, hr⟩)
    hResSafe hResFoot
    (supportOf_spellingsAgree S₂.g W₂_cur B₁.resolve (fun n d hd hs => hResFoot n d (.ofKey trivial) hd hs))
    hKnown
    (fun e nd h => (hMono.2.2.2.2.2.1 e nd).mp (hNodeEq ▸ h))
    (fun e nd h => hNodeEq.symm ▸ (hMono.2.2.2.2.2.1 e nd).mpr h)
    (fun l v h => hMono.2.2.2.2.2.2.1 l v (hSrcEq ▸ h))
    (fun l v h => hMono.2.2.2.2.2.2.2.1 l v (hLvlEq ▸ h))
    ⟨fun n d hg hd hs => hResOldSp `Nat n d hg hd hs hNotRes.1,
     fun n d hg hd hs => hResOldSp `Nat.zero n d hg hd hs hNotRes.2.1,
     fun n d hg hd hs => hResOldSp `Nat.succ n d hg hd hs hNotRes.2.2.1,
     fun n d hg hd hs => hResOldSp `Bool n d hg hd hs hNotRes.2.2.2.1⟩
    (fun cname op x y r occ rc hcls hop hauth hnr hres hco => by
      have hne : cname ≠ nNew := by
        intro hEq; subst hEq
        have h1 := hcls.1
        simp [World.cls, hDeclNew, classOf, hKind] at h1
      change (if cname = nNew then some occNew else L₀.B.resolve cname) = some occ at hres
      simp only [ite_eq_right hne] at hres
      obtain ⟨d, hd1, _⟩ := hL₀.resolveSafe cname occ hres
      have hd2 := hWMono cname d hd1
      have hneOcc : occ ≠ occNew := fun h => hFreshOccRes cname (h ▸ hres)
      change (if occ = occNew then _ else (L₀.B.coord occ).map _) = some rc at hco
      simp only [ite_eq_right hneOcc, Option.map_eq_some_iff] at hco
      obtain ⟨rc₀, hco₀, rfl⟩ := hco
      have hcls1 : W₁_cur.ClassIs cname .Definition := by
        refine ⟨?_, hcls.2⟩
        have h1 := hcls.1
        simp only [World.cls, hd2] at h1
        simp only [World.cls, hd1, h1]
      have ⟨hop1, hauth1⟩ := hNatOpEq cname d hd1
      exact ⟨rc₀, hcls1, hop1.symm.trans hop, hauth1.mp hauth, hNatBack op x y r hnr, hres, hco₀, rfl⟩)
    hHeadTy
    (PropProjMotiveOKStable.to_propProjMotiveOK (propProjMotiveOKStable_snoc_nonInd (.quot ηeq) (fun _ h => by cases h) hPropStable))

/-- Helper: build `WorldAgreesC` for role-only `snocQuotRole` on any `(W₁_cur → W₂_cur)` world. -/
private theorem agrees_snocQuotRole_world {S₁ S₂ : RawState}
    {W₁_cur W₂_cur : World} {L₀ : LogicalWorld}
    {nNew : U32} {dNew : DeclInfo} {occNew : Occurrence}
    {q : String} {qk : KQuotKind} {ηq : Head L₀.ζ .quot} {rcNew : RoleCoord (ζ := L₀.ζ)}
    {hndNew : dNew.params.Nodup} {hSafe : dNew.Safe} {hKind : dNew.kind = .Quot q}
    {ty₀ : Expr L₀.ζ dNew.params.length 0} {lu : Level dNew.params.length}
    (hL₀ : WorldAgreesC W₁_cur S₁.g (fun _ => True) L₀)
    (hqRole : (q = "type" → rcNew = .quotTy ηq) ∧ (q = "ctor" → rcNew = .quotMk ηq) ∧
      (q = "lift" → rcNew = .quotLift ηq) ∧ (q = "ind" → rcNew = .quotInd ηq))
    (hrcKind : (rcNew = .quotTy ηq ∧ qk = .type) ∨ (rcNew = .quotMk ηq ∧ qk = .mk) ∨
      (rcNew = .quotLift ηq ∧ qk = .lift) ∨ (rcNew = .quotInd ηq ∧ qk = .ind))
    (hFreshRc : ∀ o, L₀.B.coord o ≠ some rcNew)
    (hSeedPriv : rcNew.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map L₀.pre.sigs).position)
    (hSupEq : L₀.B.support = supportOf S₁.g W₁_cur L₀.B.resolve)
    (hLnd : L₀.nodes = S₁.nodes) (hLlev : L₀.srcLevels = S₁.srcLevels)
    (hDeclNew : W₂_cur.decl nNew = some dNew)
    (hWMono : ∀ n d, W₁_cur.decl n = some d → W₂_cur.decl n = some d)
    (hWBack : ∀ n d, W₂_cur.decl n = some d → n ≠ nNew → W₁_cur.decl n = some d)
    (_hW1Sub : ∀ n, S₁.W.decl n = none → W₁_cur.decl n = none)
    (hFreshRes : L₀.B.resolve nNew = none)
    (hFreshOccRes : ∀ m, L₀.B.resolve m ≠ some occNew)
    (hFreshOcc : L₀.B.coord occNew = none)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hNodeEq : W₂_cur.node = S₂.W.node) (hSrcEq : W₂_cur.srcLevel = S₂.W.srcLevel)
    (hLvlEq : W₂_cur.level = S₂.W.level) (hKnown : GenKnownMatch W₂_cur S₂.g)
    (hNatOpEq : ∀ n d, W₁_cur.decl n = some d → W₂_cur.natOp n = W₁_cur.natOp n ∧
      (W₂_cur.authorized n ↔ W₁_cur.authorized n))
    (hNatBack : ∀ op x y r, NativeResult W₂_cur op x y r → NativeResult W₁_cur op x y r)
    (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `String.ofList ≠ some nNew)
    (hResOldSp : ∀ sp n d, S₂.g.resolve sp = some n → W₂_cur.decl n = some d → d.Safe →
      S₂.g.resolve sp ≠ some nNew → S₁.g.resolve sp = some n ∧ W₁_cur.decl n = some d)
    (htyD : ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀)
    (htyP : ExprProjTeleOK L₀.E L₀.B L₀.nodes dNew.ty ty₀)
    (htyTy : L₀.E[.nil] ⊢ ty₀ : .sort lu)
    (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dNew.params.length),
      ∃ H : HeadSpec L₀.ζ ℓ,
        quotHeadSpec L₀.E ηq qk ls = some H ∧
        (L₀.E[.nil] ⊢ H.type ≡
          ty₀{fun i : Param dNew.params.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
    let B₁ := extendBindingRoleOnly L₀.B S₂.g W₂_cur nNew occNew rcNew hFreshRc hSeedPriv
    WorldAgreesC W₂_cur S₂.g (fun _ => True)
      (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre B₁ S₂.nodes S₂.srcLevels List.nil .nil false false) := by
  let B₁ := extendBindingRoleOnly L₀.B S₂.g W₂_cur nNew occNew rcNew hFreshRc hSeedPriv
  have hext := bindingTableExtends_roleOnly L₀.B S₁.g S₂.g W₁_cur W₂_cur nNew occNew rcNew
    hFreshRc hSeedPriv hFreshOcc hFreshRes hSupEq hMono.2.2.2.2.2.2.2.2.2.1 hWMono
  have hResSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₂_cur.decl n = some d ∧ d.Safe := by
    intro n occ hr
    change (if n = nNew then some occNew else L₀.B.resolve n) = some occ at hr
    by_cases hn : n = nNew
    · subst hn; exact ⟨dNew, hDeclNew, hSafe⟩
    · simp only [ite_eq_right hn] at hr
      obtain ⟨d, hd1, hs⟩ := hL₀.resolveSafe n occ hr
      exact ⟨d, hWMono n d hd1, hs⟩
  have hResFoot : ∀ n d, CFootprint W₂_cur S₂.g (fun _ => True) n → W₂_cur.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ := by
    intro n d _ hd hs
    by_cases hn : n = nNew
    · subst hn; exact ⟨occNew, by change (if n = n then some occNew else _) = _; simp⟩
    · obtain ⟨occ, hocc⟩ := hL₀.resolvesSafeFoot n d (.ofKey trivial) (hWBack n d hd hn) hs
      exact ⟨occ, hext.resolve_mono n occ hocc⟩
  refine quot_decl_step_member_sound hL₀ hKind hqRole ⟨qk, hrcKind⟩ htyD htyP htyTy
    S₂.nodes S₂.srcLevels List.nil .nil false false B₁ hext
    (by rw [hLnd]; exact hMono.2.2.2.1) (by rw [hLlev]; exact hMono.2.2.2.2.1)
    (fun ηi dec₁ h => ⟨dec₁, h, (indBlockDecor_map_refl dec₁).symm⟩)
    (by change (if occNew = occNew then _ else _) = _; simp)
    (fun n d occ hd hr => by
      change (if n = nNew then some occNew else L₀.B.resolve n) = some occ at hr
      by_cases hn : n = nNew
      · subst hn
        simp only [↓reduceIte, Option.some.injEq] at hr
        rw [hDeclNew] at hd; cases hd; exact .inr ⟨rfl, rfl, hr.symm⟩
      · simp only [ite_eq_right hn] at hr
        exact .inl ⟨hWBack n d hd hn, hr⟩)
    hResSafe hResFoot
    (supportOf_spellingsAgree S₂.g W₂_cur B₁.resolve (fun n d hd hs => hResFoot n d (.ofKey trivial) hd hs))
    hKnown
    (fun e nd h => (hMono.2.2.2.2.2.1 e nd).mp (hNodeEq ▸ h))
    (fun e nd h => hNodeEq.symm ▸ (hMono.2.2.2.2.2.1 e nd).mpr h)
    (fun l v h => hMono.2.2.2.2.2.2.1 l v (hSrcEq ▸ h))
    (fun l v h => hMono.2.2.2.2.2.2.2.1 l v (hLvlEq ▸ h))
    ⟨fun n d hg hd hs => hResOldSp `Nat n d hg hd hs hNotRes.1,
     fun n d hg hd hs => hResOldSp `Nat.zero n d hg hd hs hNotRes.2.1,
     fun n d hg hd hs => hResOldSp `Nat.succ n d hg hd hs hNotRes.2.2.1,
     fun n d hg hd hs => hResOldSp `Bool n d hg hd hs hNotRes.2.2.2.1⟩
    (fun cname op x y r occ rc hcls hop hauth hnr hres hco => by
      have hne : cname ≠ nNew := by
        intro hEq; subst hEq
        have h1 := hcls.1
        simp only [World.cls, hDeclNew, classOf, hKind] at h1
        split at h1 <;> [cases h1; split at h1 <;> [cases h1; split at h1 <;> cases h1]]
      change (if cname = nNew then some occNew else L₀.B.resolve cname) = some occ at hres
      simp only [ite_eq_right hne] at hres
      obtain ⟨d, hd1, _⟩ := hL₀.resolveSafe cname occ hres
      have hd2 := hWMono cname d hd1
      have hneOcc : occ ≠ occNew := fun h => hFreshOccRes cname (h ▸ hres)
      change (if occ = occNew then _ else L₀.B.coord occ) = some rc at hco
      simp only [ite_eq_right hneOcc] at hco
      have hcls1 : W₁_cur.ClassIs cname .Definition := by
        refine ⟨?_, hcls.2⟩
        have h1 := hcls.1
        simp only [World.cls, hd2] at h1
        simp only [World.cls, hd1, h1]
      have ⟨hop1, hauth1⟩ := hNatOpEq cname d hd1
      exact ⟨rc, hcls1, hop1.symm.trans hop, hauth1.mp hauth, hNatBack op x y r hnr, hres, hco,
        (roleCoord_map_refl rc).symm⟩)
    (fun ls hlen qk' hqk' => by
      have hEq : qk' = qk := by
        rcases hrcKind with ⟨r1, rfl⟩ | ⟨r1, rfl⟩ | ⟨r1, rfl⟩ | ⟨r1, rfl⟩ <;>
        rcases hqk' with ⟨r2, rfl⟩ | ⟨r2, rfl⟩ | ⟨r2, rfl⟩ | ⟨r2, rfl⟩ <;>
        first | rfl | (rw [r1] at r2; cases r2)
      subst hEq
      exact hHeadTy ls hlen)

private theorem traceHasPreBody_declared {S₀ S₁ : RawState} {tr : RawOpTrace S₀ S₁}
    {n : U32} {d : DeclInfo} {val : U32}
    (h : TraceHasPreBody tr n d val) : S₁.W.decl n = some d := by
  induction tr with
  | nil => exact False.elim h
  | snocAxiom prev _ _ _ _ _ _ _ _ hMono _ _ _ _ _ _ _ _ _ _ ih =>
    exact hMono.1 n d (ih h)
  | snocOpaque prev nNew dNew _ valNew _ _ _ _ hDeclNew _ hMono _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases h with ⟨rfl, rfl, rfl⟩ | h'
    · exact hDeclNew
    · exact hMono.1 n d (ih h')
  | snocDef prev nNew dNew _ valNew _ _ _ _ hDeclNew _ hMono _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases h with ⟨rfl, rfl, rfl⟩ | h'
    · exact hDeclNew
    · exact hMono.1 n d (ih h')
  | snocQuotTy prev _ _ _ _ _ _ _ _ _ _ _ _ _ hMono _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact hMono.1 n d (ih h)
  | snocQuotRole prev _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hMono _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact hMono.1 n d (ih h)
  | snocInductive prev _ _ _ _ _ _ _ _ _ _ _ hMono _ _ _ _ _ ih =>
    exact hMono.1 n d (ih h)
  | snocFlagged prev _ _ _ hMono _ ih =>
    exact hMono.1 n d (ih h)

private theorem mask_single_wMono {S₁ S₂ : RawState} {Keep : Occurrence → Bool} {nNew : U32}
    (hMono : RawStepMono S₁ S₂ (· = nNew)) :
    ∀ n d, (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl n = some d →
      (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl n = some d := by
  intro n d h
  have hne : n ≠ nNew := by
    intro hEq; subst hEq
    have hnone := (hMono.2.2.1 n rfl).1
    simp only [maskWorld] at h; split at h <;> [cases h; (rw [hnone] at h; cases h)]
  have hDropEq : dropOfKeep S₂.resOcc Keep n = dropOfKeep S₁.resOcc Keep n := by
    simp [dropOfKeep, KeepName, hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n hne]
  by_cases hsd : dropOfKeep S₁.resOcc Keep n = true
  · simp [maskWorld, hsd] at h
  · simp only [maskWorld, ite_eq_right hsd] at h
    simp only [maskWorld, hDropEq, ite_eq_right hsd]; exact hMono.1 n d h

private theorem mask_single_wBack {S₁ S₂ : RawState} {Keep : Occurrence → Bool} {nNew : U32}
    (hMono : RawStepMono S₁ S₂ (· = nNew)) :
    ∀ n d, (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl n = some d →
      n ≠ nNew → (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl n = some d := by
  intro n d h hne
  have hDropEq : dropOfKeep S₂.resOcc Keep n = dropOfKeep S₁.resOcc Keep n := by
    simp [dropOfKeep, KeepName, hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n hne]
  by_cases hsd : dropOfKeep S₁.resOcc Keep n = true
  · simp [maskWorld, hDropEq, hsd] at h
  · simp only [maskWorld, hDropEq, ite_eq_right hsd] at h
    simp only [maskWorld, ite_eq_right hsd]
    exact (hMono.2.1 n d h).resolve_right hne

private theorem mask_w1Sub {W : World} {S_drop : U32 → Bool} :
    ∀ n, W.decl n = none → (maskWorld W S_drop).decl n = none := by
  intro n hn; simp only [maskWorld]; split <;> [rfl; exact hn]

private theorem mask_natOpEq {S₁ S₂ : RawState} {S_drop : U32 → Bool} {newNames : U32 → Prop}
    (hMono : RawStepMono S₁ S₂ newNames) :
    ∀ n d, (maskWorld S₁.W S_drop).decl n = some d →
      S₂.W.natOp n = S₁.W.natOp n ∧ (S₂.W.authorized n ↔ S₁.W.authorized n) := by
  intro n d h
  have hdW : S₁.W.decl n = some d := by simp only [maskWorld] at h; split at h <;> [cases h; exact h]
  exact hMono.2.2.2.2.2.2.2.2.2.2.2.1 n d hdW

private theorem rowReadsAsC_of_indFormerRowPost
    {S₁ S₂ : RawState} {ι : IndSig} {W₂_cur : World} {L₀ : LogicalWorld}
    {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)}
    {hOccsNodup : (rows.map (fun r => r.2.2.1)).Nodup}
    {hRowsSafe : ∀ r ∈ rows, r.2.1.Safe ∧ r.2.1.params.Nodup ∧
      S₂.W.decl r.1 = some r.2.1 ∧ S₂.resOcc r.1 = some r.2.2.1}
    {hNotDef : ∀ r ∈ rows, ∀ val hints, r.2.1.kind ≠ .Definition val hints}
    {I : Inductive L₀.ζ ι} {dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here}
    {hRoleInj : ∀ o₁ o₂ role, lookupNewRole rows o₁ = some role →
      lookupNewRole rows o₂ = some role → o₁ = o₂}
    {hBlock : InductiveBlockWF L₀.E I}
    (hext : BindingTableExtends L₀.B (extendBindingSnocInd L₀.B I dec S₂.g W₂_cur rows hRoleInj) (.step .refl))
    (hLnd : L₀.nodes = S₁.nodes) (hLlev : L₀.srcLevels = S₁.srcLevels)
    (hndMono : ∀ e nd, S₁.nodes e = some nd → S₂.nodes e = some nd)
    (hlevMono : ∀ l lv, S₁.srcLevels l = some lv → S₂.srcLevels l = some lv)
    (hFormers : ∀ r (hr : r ∈ rows), (∃ s, r.2.2.2 = .ind s) →
      FormerDenoted L₀ r.2.1 (hRowsSafe r hr).2.1)
    (hFormerPost : IndFormerRowPost (S₂ := S₂) W₂_cur L₀ rows hRowsSafe I dec hRoleInj hBlock)
    (hNonFormer : ∀ r ∈ rows, (∀ s, r.2.2.2 ≠ .ind s) →
      RowReadsAsC (LogicalWorld.mk _ (L₀.E.snoc (.inductive I)) (.snoc L₀.hE (.inductive hBlock))
        L₀.pre.step (extendBindingSnocInd L₀.B I dec S₂.g W₂_cur rows hRoleInj)
        S₂.nodes S₂.srcLevels List.nil List.nodup_nil false false) r.2.1 r.2.2.1) :
    ∀ r ∈ rows,
      RowReadsAsC (LogicalWorld.mk _ (L₀.E.snoc (.inductive I)) (.snoc L₀.hE (.inductive hBlock))
        L₀.pre.step (extendBindingSnocInd L₀.B I dec S₂.g W₂_cur rows hRoleInj)
        S₂.nodes S₂.srcLevels List.nil List.nodup_nil false false) r.2.1 r.2.2.1 := by
  intro r hr
  cases hrl : r.2.2.2 with
  | ind s =>
    obtain ⟨lv, ty₀, hden₀, hpt₀, hty₀, _⟩ := hFormers r hr ⟨s, hrl⟩
    have ⟨hDenC, hIndMeta, hNotCtor, hNotRec, hNotQuot⟩ := hFormerPost r hr s hrl lv ty₀ hden₀ hty₀
    have hlr : lookupNewRole rows r.2.2.1 = some (.ind s) := by
      have := (lookupNewRole_some_iff hOccsNodup).mpr ⟨r.1, r.2.1, hr⟩
      rwa [hrl] at this
    have hCo : (extendBindingSnocInd L₀.B I dec S₂.g W₂_cur rows hRoleInj).coord r.2.2.1 = some (.ind .here s) := by
      change (match lookupNewRole rows r.2.2.1 with | some role => some role.toRoleCoord | none => _) = _
      rw [hlr]; rfl
    have hden₁ := exprDenotes_map_env hext (by rw [hLnd]; exact hndMono) (by rw [hLlev]; exact hlevMono) hden₀
    have hpt₁ := exprProjTeleOK_map_env hext (by rw [hLnd]; exact hndMono) hpt₀
    have hty₁ : (L₀.E.snoc (.inductive I))[.nil] ⊢ ty₀.map (.step .refl) : .sort lv :=
      hty₀.map (.step .refl)
    refine ⟨.ind .here s, (hRowsSafe r hr).2.1, ty₀.map (.step .refl), lv, hCo, hden₁, hpt₁, hty₁,
      hDenC, (fun val hints hk => (hNotDef r hr val hints hk).elim),
      (fun np ni ctors rec refl nst all res idx hk =>
        let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hIndMeta np ni ctors rec refl nst all res idx hk
        ⟨ι, .here, s, dec, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩),
      (fun ind np nf hk => (hNotCtor ind np nf hk).elim),
      (fun np ni nm nmin rules k ind hk => (hNotRec np ni nm nmin rules k ind hk).elim),
      (fun q hk => (hNotQuot q hk).elim)⟩
  | ctor s c => exact hNonFormer r hr (fun s' h => by rw [hrl] at h; cases h)
  | recr s => exact hNonFormer r hr (fun s' h => by rw [hrl] at h; cases h)

private theorem snocInductive_resOcc
    {S₀ S₁ S₂ : RawState} {seed : SeedData S₀} {Keep : Occurrence → Bool}
    {seed' : RestrictedSeed seed Keep} {prev : RawOpTrace S₀ S₁}
    (R : FootprintRestriction seed Keep seed' prev)
    {ι : IndSig} {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)}
    (hRoleInj : ∀ o₁ o₂ role, lookupNewRole rows o₁ = some role →
      lookupNewRole rows o₂ = some role → o₁ = o₂)
    (hNamesNodup : (rows.map Prod.fst).Nodup)
    (hRowsSafe : ∀ r ∈ rows, r.2.1.Safe ∧ r.2.1.params.Nodup ∧
      S₂.W.decl r.1 = some r.2.1 ∧ S₂.resOcc r.1 = some r.2.2.1)

    (hOldRes : ∀ n, ¬ (∃ r ∈ rows, r.1 = n) → S₂.resOcc n = S₁.resOcc n)
    (hMono : RawStepMono S₁ S₂ (fun n => ∃ r ∈ rows, r.1 = n)) :
    ∀ (I : Inductive R.ζ ι) (dec : IndBlockDecor (R.E.snoc (.inductive I)) .here),
      let B₁ := extendBindingSnocInd R.B I dec S₂.g S₂.W rows hRoleInj
      ∀ n occ, B₁.resolve n = some occ ↔ S₂.resOcc n = some occ ∧ ∃ d, S₂.W.decl n = some d ∧ d.Safe := by
  intro I dec B₁ n occ
  change (match lookupNewOcc rows n with | some o => some o | none => R.B.resolve n) = some occ ↔ _
  cases hl : lookupNewOcc rows n with
  | some o =>
    obtain ⟨d, role, hmem⟩ := (lookupNewOcc_some_iff hNamesNodup).mp hl
    have ⟨hs, _, hd2, hro2⟩ := hRowsSafe _ hmem
    simp only [Option.some.injEq, hro2]
    exact ⟨fun h => ⟨h, d, hd2, hs⟩, fun ⟨h, _⟩ => h⟩
  | none =>
    have hnot : ¬ (∃ r ∈ rows, r.1 = n) := by
      rintro ⟨⟨n', d, o, role⟩, hmem, rfl⟩
      have h1 := (lookupNewOcc_some_iff hNamesNodup).mpr ⟨d, role, hmem⟩
      rw [hl] at h1; cases h1
    rw [R.hResOcc n occ, hOldRes n hnot]
    constructor
    · rintro ⟨hro, d, hd1, hs⟩; exact ⟨hro, d, hMono.1 n d hd1, hs⟩
    · rintro ⟨hro, d, hd2, hs⟩; exact ⟨hro, d, (hMono.2.1 n d hd2).resolve_right hnot, hs⟩

private theorem snocInductive_quotCoord
    {S₀ S₁ S₂ : RawState} {seed : SeedData S₀} {Keep : Occurrence → Bool}
    {seed' : RestrictedSeed seed Keep} {prev : RawOpTrace S₀ S₁}
    (R : FootprintRestriction seed Keep seed' prev)
    {ι : IndSig} {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)}
    (hRoleInj : ∀ o₁ o₂ role, lookupNewRole rows o₁ = some role →
      lookupNewRole rows o₂ = some role → o₁ = o₂)
    (hMono : RawStepMono S₁ S₂ (fun n => ∃ r ∈ rows, r.1 = n)) :
    ∀ (I : Inductive R.ζ ι) (dec : IndBlockDecor (R.E.snoc (.inductive I)) .here),
      let B₁ := extendBindingSnocInd R.B I dec S₂.g S₂.W rows hRoleInj
      ∀ o (η : Head (R.ζ.snoc (.inductive ι)) .quot),
        (B₁.coord o = some (.quotMk η) → ∃ m dm, S₂.W.decl m = some dm ∧ dm.kind = .Quot "ctor") ∧
        (B₁.coord o = some (.quotLift η) → ∃ m dm, S₂.W.decl m = some dm ∧ dm.kind = .Quot "lift") ∧
        (B₁.coord o = some (.quotInd η) → ∃ m dm, S₂.W.decl m = some dm ∧ dm.kind = .Quot "ind") := by
  intro I dec B₁ o η
  have hStep : ∀ (q : String) (mk : ∀ {ζ : Sigs}, Head ζ .quot → RoleCoord (ζ := ζ)),
      (∀ {ζ : Sigs} {rc : RoleCoord (ζ := ζ)} {η : Head (ζ.snoc (.inductive ι)) .quot},
        rc.map (Sigs.Prefix.step (sig := .inductive ι) .refl) = mk η →
        ∃ η₀ : Head ζ .quot, η = .there η₀ ∧ rc = mk η₀) →
      (∀ role : IndBlockRole ι, role.toRoleCoord (ζ := R.ζ) ≠ mk η) →
      (∀ o' (η₀ : Head R.ζ .quot), R.B.coord o' = some (mk η₀) →
        ∃ m dm, S₁.W.decl m = some dm ∧ dm.kind = .Quot q) →
      B₁.coord o = some (mk η) → ∃ m dm, S₂.W.decl m = some dm ∧ dm.kind = .Quot q := by
    intro q mk hinv hne hold hco
    change (match lookupNewRole rows o with
      | some role => some role.toRoleCoord
      | none => (R.B.coord o).map (RoleCoord.map (.step .refl))) = some (mk η) at hco
    cases hl : lookupNewRole rows o with
    | some role =>
      simp only [hl, Option.some.injEq] at hco; exact (hne role hco).elim
    | none =>
      simp only [hl, Option.map_eq_some_iff] at hco
      obtain ⟨rc₀, hco₀, hEq⟩ := hco
      obtain ⟨η₀, _, rfl⟩ := hinv hEq
      obtain ⟨m, dm, hdm, hk⟩ := hold o η₀ hco₀
      exact ⟨m, dm, hMono.1 m dm hdm, hk⟩
  refine ⟨hStep "ctor" (fun η => .quotMk η)
      (fun {ζ rc η} h => by cases rc <;> simp [RoleCoord.map, Head.map] at h; exact ⟨_, h.symm, rfl⟩)
      (fun role h => by cases role <;> cases h) (fun o' η₀ => (R.hQuotCoord o' η₀).1),
    hStep "lift" (fun η => .quotLift η)
      (fun {ζ rc η} h => by cases rc <;> simp [RoleCoord.map, Head.map] at h; exact ⟨_, h.symm, rfl⟩)
      (fun role h => by cases role <;> cases h) (fun o' η₀ => (R.hQuotCoord o' η₀).2.1),
    hStep "ind" (fun η => .quotInd η)
      (fun {ζ rc η} h => by cases rc <;> simp [RoleCoord.map, Head.map] at h; exact ⟨_, h.symm, rfl⟩)
      (fun role h => by cases role <;> cases h) (fun o' η₀ => (R.hQuotCoord o' η₀).2.2)⟩

private theorem snocInductive_agrees
    {S₁ S₂ : RawState} {ι : IndSig} {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)}
    (hRoleInj : ∀ o₁ o₂ role, lookupNewRole rows o₁ = some role →
      lookupNewRole rows o₂ = some role → o₁ = o₂)
    (hNamesNodup : (rows.map Prod.fst).Nodup)
    (hOccsNodup : (rows.map (fun r => r.2.2.1)).Nodup)
    (hRowsSafe : ∀ r ∈ rows, r.2.1.Safe ∧ r.2.1.params.Nodup ∧
      S₂.W.decl r.1 = some r.2.1 ∧ S₂.resOcc r.1 = some r.2.2.1)
    (hCtorKind : ∀ r ∈ rows, ∀ sort ctor, r.2.2.2 = .ctor sort ctor →
      ∃ ind np nf, r.2.1.kind = .Constructor ind np nf)
    (hNotDef : ∀ r ∈ rows, ∀ val hints, r.2.1.kind ≠ .Definition val hints)
    (hMono : RawStepMono S₁ S₂ (fun n => ∃ r ∈ rows, r.1 = n))
    {W₁_cur W₂_cur : World} {L_cur : LogicalWorld}
    (hL₀ : WorldAgreesC W₁_cur S₁.g (fun _ => True) L_cur)
    (hPropSt : PropProjMotiveOKStable L_cur.E L_cur.pre)
    (hSupEq : L_cur.B.support = supportOf S₁.g W₁_cur L_cur.B.resolve)
    (hLnd : L_cur.nodes = S₁.nodes) (hLlev : L_cur.srcLevels = S₁.srcLevels)
    (hFreshR : ∀ r ∈ rows, L_cur.B.resolve r.1 = none ∧ (∀ m, L_cur.B.resolve m ≠ some r.2.2.1) ∧ L_cur.B.coord r.2.2.1 = none)
    (hRowsW2 : ∀ r ∈ rows, W₂_cur.decl r.1 = some r.2.1)
    (hWMono : ∀ n d, W₁_cur.decl n = some d → W₂_cur.decl n = some d)
    (hWBack : ∀ n d, W₂_cur.decl n = some d → ¬ (∃ r ∈ rows, r.1 = n) → W₁_cur.decl n = some d)
    (hNodeEq : W₂_cur.node = S₂.W.node) (hSrcEq : W₂_cur.srcLevel = S₂.W.srcLevel)
    (hLvlEq : W₂_cur.level = S₂.W.level) (hKnown : GenKnownMatch W₂_cur S₂.g)
    (hNatOpEq : ∀ n d, W₁_cur.decl n = some d → W₂_cur.natOp n = W₁_cur.natOp n ∧
      (W₂_cur.authorized n ↔ W₁_cur.authorized n))
    (hNatBack : ∀ cname op x y r, W₁_cur.ClassIs cname .Definition → W₁_cur.natOp cname = some op →
      W₁_cur.authorized cname → NativeResult W₂_cur op x y r → NativeResult W₁_cur op x y r)
    (I : Inductive L_cur.ζ ι) (dec : IndBlockDecor (L_cur.E.snoc (.inductive I)) .here)
    (hBlock : InductiveBlockWF L_cur.E I)
    (hPropHere : PropProjMotiveOKMapStable (L_cur.E.snoc (.inductive I)) L_cur.pre.step .here) :
      let B₁ := extendBindingSnocInd L_cur.B I dec S₂.g W₂_cur rows hRoleInj
      let L₁ := LogicalWorld.mk _ (L_cur.E.snoc (.inductive I)) (.snoc L_cur.hE (.inductive hBlock))
        L_cur.pre.step B₁ S₂.nodes S₂.srcLevels List.nil .nil false false
      (∀ r ∈ rows, RowReadsAsC L₁ r.2.1 r.2.2.1) →
      ((∀ n d, S₂.g.resolve `Nat = some n → W₂_cur.decl n = some d → d.Safe →
        ∃ natT : Expr (L_cur.ζ.snoc (.inductive ι)) 0 0,
          litC (L_cur.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
          (∀ k : Nat, ∃ t : Expr (L_cur.ζ.snoc (.inductive ι)) 0 0,
            litN (L_cur.E.snoc (.inductive I)) B₁ k = some t ∧
            ((L_cur.E.snoc (.inductive I))[.nil] ⊢ t : natT))) ∧
       (∀ n d, S₂.g.resolve `Nat.zero = some n → W₂_cur.decl n = some d → d.Safe →
        ∃ t : Expr (L_cur.ζ.snoc (.inductive ι)) 0 0,
          litC (L_cur.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) ∧
       (∀ n d, S₂.g.resolve `Nat.succ = some n → W₂_cur.decl n = some d → d.Safe →
        ∃ t : Expr (L_cur.ζ.snoc (.inductive ι)) 0 0,
          litC (L_cur.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) ∧
       (∀ n d, S₂.g.resolve `Bool = some n → W₂_cur.decl n = some d → d.Safe →
        ∃ boolT bt bf : Expr (L_cur.ζ.snoc (.inductive ι)) 0 0,
          litC (L_cur.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
          litC (L_cur.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
          litC (L_cur.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
          ((L_cur.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧
          ((L_cur.E.snoc (.inductive I))[.nil] ⊢ bf : boolT))) →
      WorldAgreesC W₂_cur S₂.g (fun _ => True) L₁ := by
  intro B₁ L₁ hNewRows hReserved
  have hext := bindingTableExtends_snocInd L_cur.B I dec S₁.g S₂.g W₁_cur W₂_cur rows
    hNamesNodup hOccsNodup hRoleInj (fun r hr => (hFreshR r hr).1) (fun r hr => (hFreshR r hr).2.2)
    hSupEq hMono.2.2.2.2.2.2.2.2.2.1 hWMono
  have hResSafe : ∀ n occ, B₁.resolve n = some occ → ∃ d, W₂_cur.decl n = some d ∧ d.Safe := by
    intro n occ hr
    change (match lookupNewOcc rows n with | some o => some o | none => L_cur.B.resolve n) = some occ at hr
    cases hl : lookupNewOcc rows n with
    | some o =>
      obtain ⟨d, role, hmem⟩ := (lookupNewOcc_some_iff hNamesNodup).mp hl
      exact ⟨d, hRowsW2 _ hmem, (hRowsSafe _ hmem).1⟩
    | none =>
      rw [hl] at hr
      obtain ⟨d, hd1, hs⟩ := hL₀.resolveSafe n occ hr
      exact ⟨d, hWMono n d hd1, hs⟩
  have hResFoot : ∀ n d, CFootprint W₂_cur S₂.g (fun _ => True) n → W₂_cur.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ := by
    intro n d _ hd hs
    cases hl : lookupNewOcc rows n with
    | some o => exact ⟨o, by change (match lookupNewOcc rows n with | some o => some o | none => _) = _; rw [hl]⟩
    | none =>
      have hnot : ¬ (∃ r ∈ rows, r.1 = n) := by
        rintro ⟨⟨n', d', o', role'⟩, hmem, rfl⟩
        have h1 := (lookupNewOcc_some_iff hNamesNodup).mpr ⟨d', role', hmem⟩
        rw [hl] at h1; cases h1
      obtain ⟨occ, hocc⟩ := hL₀.resolvesSafeFoot n d (.ofKey trivial) (hWBack n d hd hnot) hs
      exact ⟨occ, hext.resolve_mono n occ hocc⟩
  exact inductive_block_step_sound hL₀ hBlock S₂.nodes S₂.srcLevels List.nil .nil false false
    B₁ hext (by rw [hLnd]; exact hMono.2.2.2.1) (by rw [hLlev]; exact hMono.2.2.2.2.1)
    (fun η dec₁ h => by
      change (L_cur.B.indDecor η).map _ = some dec₁ at h
      cases h0 : L_cur.B.indDecor η with
      | none => rw [h0] at h; cases h
      | some dec₀ => rw [h0] at h; cases h; exact ⟨dec₀, rfl, rfl⟩)
    (fun n d occ hd hr => by
      change (match lookupNewOcc rows n with | some o => some o | none => L_cur.B.resolve n) = some occ at hr
      cases hl : lookupNewOcc rows n with
      | some o =>
        rw [hl] at hr; cases hr
        obtain ⟨d', role', hmem⟩ := (lookupNewOcc_some_iff hNamesNodup).mp hl
        have hEq := (hRowsW2 _ hmem).symm.trans hd; cases hEq
        exact .inr (hNewRows _ hmem)
      | none =>
        rw [hl] at hr
        have hnot : ¬ (∃ r ∈ rows, r.1 = n) := by
          rintro ⟨⟨n', d', o', role'⟩, hmem, rfl⟩
          have h1 := (lookupNewOcc_some_iff hNamesNodup).mpr ⟨d', role', hmem⟩
          rw [hl] at h1; cases h1
        exact .inl ⟨hWBack n d hd hnot, hr⟩)
    hResSafe hResFoot
    (supportOf_spellingsAgree S₂.g W₂_cur B₁.resolve (fun n d hd hs => hResFoot n d (.ofKey trivial) hd hs))
    hKnown
    (fun e nd h => (hMono.2.2.2.2.2.1 e nd).mp (hNodeEq ▸ h))
    (fun e nd h => hNodeEq.symm ▸ (hMono.2.2.2.2.2.1 e nd).mpr h)
    (fun n d occ ι' η sSort c hd hr hco hnotOld => by
      change (match lookupNewOcc rows n with | some o => some o | none => L_cur.B.resolve n) = some occ at hr
      cases hl : lookupNewOcc rows n with
      | some o =>
        rw [hl] at hr; cases hr
        obtain ⟨d', role', hmem⟩ := (lookupNewOcc_some_iff hNamesNodup).mp hl
        have hEq := (hRowsW2 _ hmem).symm.trans hd; cases hEq
        have hlr : lookupNewRole rows occ = some role' := (lookupNewRole_some_iff hOccsNodup).mpr ⟨n, d', hmem⟩
        change (match lookupNewRole rows occ with | some role => some role.toRoleCoord | none => _) =
          some (.ctor η sSort c) at hco
        rw [hlr] at hco
        cases role' with
        | ind s => cases hco
        | recr s => cases hco
        | ctor s c' => exact hCtorKind _ hmem s c' rfl
      | none =>
        rw [hl] at hr
        have hnot : ¬ (∃ r ∈ rows, r.1 = n) := by
          rintro ⟨⟨n', d', o', role'⟩, hmem, rfl⟩
          have h1 := (lookupNewOcc_some_iff hNamesNodup).mpr ⟨d', role', hmem⟩
          rw [hl] at h1; cases h1
        exact (hnotOld ⟨hWBack n d hd hnot, hr⟩).elim)
    (fun l v h => hMono.2.2.2.2.2.2.1 l v (hSrcEq ▸ h))
    (fun l v h => hMono.2.2.2.2.2.2.2.1 l v (hLvlEq ▸ h))
    hReserved
    (fun cname op x y r occ rc hcls hop hauth hnr hr hco => by
      change (match lookupNewOcc rows cname with | some o => some o | none => L_cur.B.resolve cname) = some occ at hr
      cases hl : lookupNewOcc rows cname with
      | some o =>
        exfalso
        obtain ⟨d', role', hmem⟩ := (lookupNewOcc_some_iff hNamesNodup).mp hl
        have h1 := hcls.1
        have hd2 := hRowsW2 _ hmem
        have hRow := hNewRows _ hmem
        obtain ⟨rc', _, _, _, hco', _, _, _, _, _, hind, hctor, hrec, _⟩ := hRow
        have hlr : lookupNewRole rows o = some role' := (lookupNewRole_some_iff hOccsNodup).mpr ⟨cname, d', hmem⟩
        rw [hl] at hr; cases hr
        change (match lookupNewRole rows occ with | some role => some role.toRoleCoord | none => _) = some rc' at hco'
        rw [hlr] at hco'; cases hco'
        -- Every row in an inductive block has kind Inductive/Constructor/Recursor (never Definition)
        -- Wait: let's check via hcls.1 = .Definition!
        cases hk : d'.kind with
        | Definition val hints =>
          exact hNotDef _ hmem val hints hk
        | Quot q =>
          simp only [World.cls, hd2, classOf, hk] at h1
          split at h1 <;> [cases h1; split at h1 <;> [cases h1; split at h1 <;> cases h1]]
        | _ => simp [World.cls, hd2, classOf, hk] at h1
      | none =>
        rw [hl] at hr
        obtain ⟨d, hd1, _⟩ := hL₀.resolveSafe cname occ hr
        have hd2 := hWMono cname d hd1
        have hlrNone : lookupNewRole rows occ = none := by
          cases hlr : lookupNewRole rows occ with
          | none => rfl
          | some role =>
            obtain ⟨n', d', hmem⟩ := (lookupNewRole_some_iff hOccsNodup).mp hlr
            exact ((hFreshR _ hmem).2.1 cname hr).elim
        change (match lookupNewRole rows occ with
          | some role => some role.toRoleCoord
          | none => (L_cur.B.coord occ).map (RoleCoord.map (.step .refl))) = some rc at hco
        rw [hlrNone] at hco
        simp only [Option.map_eq_some_iff] at hco
        obtain ⟨rc₀, hco₀, rfl⟩ := hco
        have hcls1 : W₁_cur.ClassIs cname .Definition := by
          refine ⟨?_, hcls.2⟩
          have h1 := hcls.1
          simp only [World.cls, hd2] at h1
          simp only [World.cls, hd1, h1]
        have ⟨hop1, hauth1⟩ := hNatOpEq cname d hd1
        exact ⟨rc₀, hcls1, hop1.symm.trans hop, hauth1.mp hauth,
          hNatBack cname op x y r hcls1 (hop1.symm.trans hop) (hauth1.mp hauth) hnr, hr, hco₀, rfl⟩)
    (PropProjMotiveOKStable.to_propProjMotiveOK (propProjMotiveOKStable_snoc_ind I hPropSt hPropHere))

private theorem nativeResult_inductive_mask_back {S₁ S₂ : RawState} {ι : IndSig}
    {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)} {Keep : Occurrence → Bool}
    (mono : RawStepMono S₁ S₂ (fun n => ∃ r ∈ rows, r.1 = n))
    (known : GenKnownMatch S₁.W S₁.g)
    (boolBeforeNatCmp : ∀ cname op, S₁.W.ClassIs cname .Definition →
      S₁.W.natOp cname = some op → S₁.W.authorized cname →
      ∀ r ∈ rows, S₂.g.resolve `Bool.true ≠ some r.1 ∧ S₂.g.resolve `Bool.false ≠ some r.1)
    {cname : U32} {op : native.Op} {x y : Nat} {r : CVal}
    (kind : (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).ClassIs cname .Definition)
    (allows : S₁.W.natOp cname = some op) (authorized : S₁.W.authorized cname)
    (result : NativeResult (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)) op x y r) :
    NativeResult (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)) op x y r := by
  have full : S₁.W.ClassIs cname .Definition := by
    have read := kind.1
    simp only [World.cls, maskWorld] at read
    split at read
    · simp [classOf] at read
    · exact ⟨read, kind.2⟩
  exact nativeResult_mask_step_back mono known
    (fun n ⟨row, member, eq⟩ => eq ▸ boolBeforeNatCmp cname op full allows authorized row member) result

private theorem preBody_extend {S₀ S₁ S₂ : RawState} {seed : SeedData S₀}
    {Keep : Occurrence → Bool} {seed' : RestrictedSeed seed Keep}
    {prev : RawOpTrace S₀ S₁} {tr : RawOpTrace S₀ S₂}
    (R : FootprintRestriction seed Keep seed' prev)
    {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {ι : SigsEmb ζ' ζ}
    {pre : punitEnv.as ⟶ E.as} {pre' : punitEnv.as ⟶ E'.as}
    {B₁ : BindingTable E pre} {B₁' : BindingTable E' pre'}
    (full : R.E.as ⟶ E.as) (rest : R.E'.as ⟶ E'.as)
    (hext : BindingTableExtends R.B B₁ full) (hext' : BindingTableExtends R.B' B₁' rest)
    (hSub : EnvSub E' E ι) (hMap : BindingTableMap B₁' B₁ ι.toHeadRen)
    (comm : ∀ {sig : Sig} (η : Head R.ζ' sig),
      ι.toHeadRen.apply (η.map rest.sigs) = (R.ι.toHeadRen.apply η).map full.sigs)
    (hNd : ∀ e nd, S₁.nodes e = some nd → S₂.nodes e = some nd)
    (hLev : ∀ l lv, S₁.srcLevels l = some lv → S₂.srcLevels l = some lv)
    (hCut : ∀ {n d v} state, TraceHasPreBodyAt prev state n d v → TraceHasPreBodyAt tr state n d v)
    (back : ∀ n d v occ, TraceHasPreBody tr n d v → B₁.resolve n = some occ →
      TraceHasPreBody prev n d v ∧ R.B.resolve n = some occ) :
    ∀ n d val, TraceHasPreBody tr n d val →
    ∀ occ, B₁.resolve n = some occ → Keep occ = true →
      ∃ (hnd : d.params.Nodup) (u : Level d.params.length)
        (T' v' : Expr ζ' d.params.length 0),
        ExprDenotes E' .all B₁' S₂.nodes S₂.srcLevels d.params hnd .nil (fun _ => none) d.ty T' ∧
        ExprDenotes E' .all B₁' S₂.nodes S₂.srcLevels d.params hnd .nil (fun _ => none) val v' ∧
        (E'[.nil] ⊢ T' : .sort u) ∧
        (E'[.nil] ⊢ v' : T') ∧
        ExprDenotes E .all B₁ S₂.nodes S₂.srcLevels d.params hnd .nil (fun _ => none) d.ty
          (T'.mapHead ι.toHeadRen) ∧
        ExprDenotes E .all B₁ S₂.nodes S₂.srcLevels d.params hnd .nil (fun _ => none) val
          (v'.mapHead ι.toHeadRen) ∧
        (E[.nil] ⊢ v'.mapHead ι.toHeadRen : T'.mapHead ι.toHeadRen) ∧
        ((d.kind = .Opaque ∧ ∃ η' : Head ζ' (.const .opaque d.params.length),
            B₁'.coord occ = some (.const .opaque d.params.length η') ∧ E'.get η' = .opaque T') ∨
         ((∃ hints, d.kind = .Definition val hints) ∧ ∃ η' : Head ζ' (.const .def d.params.length),
            B₁'.coord occ = some (.const .def d.params.length η') ∧ E'.get η' = .def T' v')) ∧
        PreBodyAtPred tr ι B₁ B₁' n d val hnd u T' v' := by
  intro n d v hPB occ hres kept
  obtain ⟨hPB₀, hres₀⟩ := back n d v occ hPB hres
  obtain ⟨hnd, u, T, V, hdenT, hdenV, hTy, hV, -, -, -, hEntryEq, hPred⟩ :=
    R.hPreBody n d v hPB₀ occ hres₀ kept
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    lift_preBody_step rest hext' hSub hMap hNd hLev hdenT hdenV hTy hV
  have entry :
      (d.kind = .Opaque ∧ ∃ η : Head ζ' (.const .opaque d.params.length),
        B₁'.coord occ = some (.const .opaque d.params.length η) ∧ E'.get η = .opaque (T.map rest.sigs)) ∨
      ((∃ hints, d.kind = .Definition v hints) ∧ ∃ η : Head ζ' (.const .def d.params.length),
        B₁'.coord occ = some (.const .def d.params.length η) ∧ E'.get η = .def (T.map rest.sigs) (V.map rest.sigs)) := by
    rcases hEntryEq with ⟨kind, head, atHead, value⟩ | ⟨kind, head, atHead, value⟩
    · exact .inl ⟨kind, head.map rest.sigs, hext'.coord_mono occ _ atHead,
        (Env.get_map rest head).trans (congrArg (fun e => e.map rest.sigs) value)⟩
    · exact .inr ⟨kind, head.map rest.sigs, hext'.coord_mono occ _ atHead,
        (Env.get_map rest head).trans (congrArg (fun e => e.map rest.sigs) value)⟩
  exact ⟨hnd, u, T.map rest.sigs, V.map rest.sigs, h1, h2, h3, h4, h5, h6, h7, entry,
    preBodyAtPred_lift full rest hext hext' comm hNd hLev hCut hPred⟩

private theorem snocInductive_preBody_resolve {S₀ S₁ S₂ : RawState} {prev : RawOpTrace S₀ S₁}
    {ι : IndSig} {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)}
    (names : (rows.map Prod.fst).Nodup)
    (mono : RawStepMono S₁ S₂ (fun key => ∃ r ∈ rows, r.1 = key))
    {resolve : U32 → Option Occurrence} {n : U32} {d : DeclInfo} {v : U32} {occ : Occurrence}
    (body : TraceHasPreBody prev n d v)
    (found : (match lookupNewOcc rows n with | some o => some o | none => resolve n) = some occ) :
    resolve n = some occ := by
  cases h : lookupNewOcc rows n with
  | none => simpa only [h] using found
  | some o =>
    obtain ⟨decl, role, member⟩ := (lookupNewOcc_some_iff names).mp h
    have old := traceHasPreBody_declared body
    rw [(mono.2.2.1 n ⟨(n, decl, o, role), member, rfl⟩).1] at old
    cases old

private theorem snocInductive_decor_inj
    {S₀ S₁ : RawState} {seed : SeedData S₀} {Keep : Occurrence → Bool}
    {seed' : RestrictedSeed seed Keep} {prev : RawOpTrace S₀ S₁}
    (R : FootprintRestriction seed Keep seed' prev)
    {ι : IndSig} (I' : Inductive R.ζ' ι)
    (dec' : IndBlockDecor (R.E'.snoc (.inductive I')) .here)
    (g : GenContextC) (full rest : World)
    (rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι))
    (inj : ∀ o₁ o₂ role, lookupNewRole rows o₁ = some role →
      lookupNewRole rows o₂ = some role → o₁ = o₂) :
    let I := inductiveMapHead R.ι.toHeadRen I'
    let dec := indBlockDecorMapHead (E₂ := R.E.snoc (.inductive I))
      (SigsEmb.keep (sig := .inductive ι) R.ι).toHeadRen dec'
    let B₁ := extendBindingSnocInd R.B I dec g full rows inj
    let B₁' := extendBindingSnocInd R.B' I' dec' g rest rows inj
    ∀ {ι₁ : IndSig} (η' : Head (R.ζ'.snoc (.inductive ι)) (.inductive ι₁))
      (dec₁ : IndBlockDecor (R.E.snoc (.inductive I)) ((SigsEmb.keep (sig := .inductive ι) R.ι).toHeadRen.apply η')),
      B₁.indDecor ((SigsEmb.keep (sig := .inductive ι) R.ι).toHeadRen.apply η') = some dec₁ →
      ∃ dec₁' : IndBlockDecor (R.E'.snoc (.inductive I')) η', B₁'.indDecor η' = some dec₁' ∧
        dec₁ = indBlockDecorMapHead (SigsEmb.keep (sig := .inductive ι) R.ι).toHeadRen dec₁' := by
  intro I dec B₁ B₁' ι₁ η' dec₁ hdec
  cases η' with
  | here =>
    change some dec = some dec₁ at hdec; cases hdec
    exact ⟨dec', rfl, rfl⟩
  | there η₀' =>
    change (R.B.indDecor (R.ι.toHeadRen.apply η₀')).map
      (IndBlockDecor.map (E₁ := R.E) (E₂ := R.E.snoc (.inductive I)) (.step .refl)) = some dec₁ at hdec
    cases h0 : R.B.indDecor (R.ι.toHeadRen.apply η₀') with
    | none => rw [h0] at hdec; cases hdec
    | some dec₀ =>
      rw [h0] at hdec; cases hdec
      obtain ⟨dec₀', hdec₀', rfl⟩ := R.hDecorInj η₀' dec₀ h0
      refine ⟨dec₀'.map (E₁ := R.E') (E₂ := R.E'.snoc (.inductive I')) (.step .refl),
        by change (R.B'.indDecor η₀').map _ = _; rw [hdec₀']; rfl, ?_⟩
      cases dec₀'; simp only [IndBlockDecor.map, indBlockDecorMapHead]
      congr 1; funext s c; rw [Ctx.map_eq_mapHead, Ctx.map_eq_mapHead, Ctx.mapHead_comp, Ctx.mapHead_comp]; rfl

private theorem snocInductive_coordDom {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) {ι : IndSig} (I : Inductive ζ ι)
    (dec : IndBlockDecor (E.snoc (.inductive I)) .here)
    (g : GenContextC) (world : World)
    {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)}
    (inj : ∀ o₁ o₂ role, lookupNewRole rows o₁ = some role →
      lookupNewRole rows o₂ = some role → o₁ = o₂)
    (names : (rows.map Prod.fst).Nodup) (occs : (rows.map (fun r => r.2.2.1)).Nodup)
    (ext : BindingTableExtends B (extendBindingSnocInd B I dec g world rows inj) (.step .refl))
    (old : ∀ o rc, B.coord o = some rc → ∃ n, B.resolve n = some o) :
    let B₁ := extendBindingSnocInd B I dec g world rows inj
    ∀ o rc, B₁.coord o = some rc → ∃ n, B₁.resolve n = some o := by
  intro B₁ o rc hco
  change (match lookupNewRole rows o with
    | some role => some role.toRoleCoord
    | none => (B.coord o).map (RoleCoord.map (.step .refl))) = some rc at hco
  cases lookup : lookupNewRole rows o with
  | some role =>
    obtain ⟨n, d, member⟩ := (lookupNewRole_some_iff occs).mp lookup
    have indexed := (lookupNewOcc_some_iff names).mpr ⟨d, role, member⟩
    exact ⟨n, by change (match lookupNewOcc rows n with | some o => some o | none => _) = _; rw [indexed]⟩
  | none =>
    rw [lookup] at hco
    obtain ⟨rc₀, hco₀, mapped⟩ := Option.map_eq_some_iff.mp hco
    obtain ⟨n, found⟩ := old o rc₀ hco₀
    exact ⟨n, ext.resolve_mono n o found⟩

private theorem reservedInductive_map_row {S₁ S₂ : RawState} {ι : IndSig}
    {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)} {W₂' : World}
    (mono : RawStepMono S₁ S₂ (fun n => ∃ r ∈ rows, r.1 = n))
    (full : ∀ r ∈ rows, S₂.W.decl r.1 = some r.2.1)
    (rest : ∀ r ∈ rows, W₂'.decl r.1 = some r.2.1)
    (spelling : Lean.Name) {post' post : Prop}
    (read : ∀ n d, S₂.g.resolve spelling = some n → (∃ r ∈ rows, r.1 = n) →
      W₂'.decl n = some d → d.Safe → post')
    (map : post' → post) :
    ∀ n d, S₂.g.resolve spelling = some n → S₂.W.decl n = some d → d.Safe →
      (S₁.g.resolve spelling = some n ∧ ∃ old, S₁.W.decl n = some old ∧ old.Safe) ∨ post := by
  intro n d resolved declared safe
  by_cases member : ∃ r ∈ rows, r.1 = n
  · obtain ⟨r, hr, rfl⟩ := member
    have rowEq := Option.some.inj ((full r hr).symm.trans declared)
    subst d
    exact .inr (map (read r.1 r.2.1 resolved ⟨r, hr, rfl⟩ (rest r hr) safe))
  · obtain ⟨resolved₁, declared₁⟩ := reservedBuiltins_old_only mono spelling
      (fun key inBlock eq => by rw [resolved] at eq; cases eq; exact member inBlock)
      n d resolved declared safe
    exact .inl ⟨resolved₁, d, declared₁, safe⟩

private theorem reservedNat_map_head {ζ ζ' : Sigs} {r : HeadRen ζ' ζ}
    {E : Env ζ} {E' : Env ζ'} {pre : punitEnv.as ⟶ E.as} {pre' : punitEnv.as ⟶ E'.as}
    {B : BindingTable E pre} {B' : BindingTable E' pre'}
    (envMap : EnvMap E' E r) (bindingMap : BindingTableMap B' B r)
    (read : ∃ natT : Expr ζ' 0 0, litC E' B' `Nat List.nil = some natT ∧
      ∀ k : Nat, ∃ t : Expr ζ' 0 0, litN E' B' k = some t ∧ (E'[.nil] ⊢ t : natT)) :
    ∃ natT : Expr ζ 0 0, litC E B `Nat List.nil = some natT ∧
      ∀ k : Nat, ∃ t : Expr ζ 0 0, litN E B k = some t ∧ (E[.nil] ⊢ t : natT) := by
  obtain ⟨natT, named, numerals⟩ := read
  refine ⟨natT.mapHead r, litC_mapHead envMap bindingMap named, fun k => ?_⟩
  obtain ⟨t, denoted, typed⟩ := numerals k
  exact ⟨t.mapHead r, litN_mapHead envMap bindingMap denoted, defeq_mapHead envMap typed⟩

private theorem reservedConst_map_head {ζ ζ' : Sigs} {r : HeadRen ζ' ζ}
    {E : Env ζ} {E' : Env ζ'} {pre : punitEnv.as ⟶ E.as} {pre' : punitEnv.as ⟶ E'.as}
    {B : BindingTable E pre} {B' : BindingTable E' pre'}
    (envMap : EnvMap E' E r) (bindingMap : BindingTableMap B' B r) {spelling : Lean.Name}
    (read : ∃ t : Expr ζ' 0 0, litC E' B' spelling List.nil = some t) :
    ∃ t : Expr ζ 0 0, litC E B spelling List.nil = some t := by
  obtain ⟨t, named⟩ := read
  exact ⟨t.mapHead r, litC_mapHead envMap bindingMap named⟩

private theorem reservedBool_map_head {ζ ζ' : Sigs} {r : HeadRen ζ' ζ}
    {E : Env ζ} {E' : Env ζ'} {pre : punitEnv.as ⟶ E.as} {pre' : punitEnv.as ⟶ E'.as}
    {B : BindingTable E pre} {B' : BindingTable E' pre'}
    (envMap : EnvMap E' E r) (bindingMap : BindingTableMap B' B r)
    (read : ∃ boolT bt bf : Expr ζ' 0 0, litC E' B' `Bool List.nil = some boolT ∧
      litC E' B' `Bool.true List.nil = some bt ∧ litC E' B' `Bool.false List.nil = some bf ∧
      (E'[.nil] ⊢ bt : boolT) ∧ (E'[.nil] ⊢ bf : boolT)) :
    ∃ boolT bt bf : Expr ζ 0 0, litC E B `Bool List.nil = some boolT ∧
      litC E B `Bool.true List.nil = some bt ∧ litC E B `Bool.false List.nil = some bf ∧
      (E[.nil] ⊢ bt : boolT) ∧ (E[.nil] ⊢ bf : boolT) := by
  obtain ⟨boolT, bt, bf, hBool, hTrue, hFalse, trueTy, falseTy⟩ := read
  exact ⟨boolT.mapHead r, bt.mapHead r, bf.mapHead r, litC_mapHead envMap bindingMap hBool,
    litC_mapHead envMap bindingMap hTrue, litC_mapHead envMap bindingMap hFalse,
    defeq_mapHead envMap trueTy, defeq_mapHead envMap falseTy⟩

private theorem snocInductive_new_eqAt {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) {ι : IndSig} (I : Inductive ζ ι)
    (dec : IndBlockDecor (E.snoc (.inductive I)) .here)
    (g : GenContextC) (world : World)
    {rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι)}
    (inj : ∀ o₁ o₂ role, lookupNewRole rows o₁ = some role →
      lookupNewRole rows o₂ = some role → o₁ = o₂)
    (names : (rows.map Prod.fst).Nodup) (occs : (rows.map (fun r => r.2.2.1)).Nodup)
    {n : U32} {occ : Occurrence} {d : DeclInfo} (sig : ι = Eq.sig)
    (member : (n, d, occ, .ind ⟨0, by rw [sig]; decide⟩) ∈ rows) (block : sig ▸ I = Eq.block) :
    let B₁ := extendBindingSnocInd B I dec g world rows inj
    ∃ η : Head (ζ.snoc (.inductive ι)) (.inductive Eq.sig),
      B₁.resolve n = some occ ∧ B₁.coord occ = some (.ind η ⟨0, by decide⟩) ∧
      ((E.snoc (.inductive I)).get η).block = Eq.block := by
  dsimp only
  have indexed := (lookupNewOcc_some_iff names).mpr ⟨d, _, member⟩
  have coord := (lookupNewRole_some_iff occs).mpr ⟨n, d, member⟩
  cases sig
  refine ⟨.here, ?_, ?_, ?_⟩
  · change (match lookupNewOcc rows n with | some o => some o | none => B.resolve n) = _
    rw [indexed]
  · dsimp only [extendBindingSnocInd]
    rw [coord]
    rfl
  · simp only [Env.get, Entry.map, Entry.block, block, inductive_map_eq_mapHead, eq_block_mapHead]

private theorem eqBlock_head_map {ζ ζ' : Sigs} (rename : HeadRen ζ' ζ)
    {ι : IndSig} (I : Inductive ζ' ι) (sig : ι = Eq.sig) (block : sig ▸ I = Eq.block) :
    sig ▸ inductiveMapHead rename I = Eq.block := by
  cases sig
  change I = Eq.block at block
  change inductiveMapHead rename I = Eq.block
  rw [block, eq_block_mapHead]

section InductiveFootprintStep

variable {S₀ S₁ S₂ : RawState} {seed : SeedData S₀}
variable {Keep : Occurrence → Bool} {seed' : RestrictedSeed seed Keep}
variable (prev : RawOpTrace S₀ S₁)
variable (R : FootprintRestriction seed Keep seed' prev)
variable (ι : IndSig)
variable (rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι))
variable (hNonEmpty : rows ≠ List.nil)
variable (hNamesNodup : (rows.map Prod.fst).Nodup)
variable (hOccsNodup : (rows.map (fun r => r.2.2.1)).Nodup)
variable (hRolesNodup : (rows.map (fun r => r.2.2.2)).Nodup)
variable (hRowsSafe : ∀ r ∈ rows, r.2.1.Safe ∧ r.2.1.params.Nodup ∧
      S₂.W.decl r.1 = some r.2.1 ∧ S₂.resOcc r.1 = some r.2.2.1)
variable (hCtorKind : ∀ r ∈ rows, ∀ s c, r.2.2.2 = .ctor s c →
      ∃ ind np nf, r.2.1.kind = .Constructor ind np nf)
variable (hNotDef : ∀ r ∈ rows, ∀ val hints, r.2.1.kind ≠ .Definition val hints)
variable (hNotStrOfList : ∀ r ∈ rows, S₂.g.resolve `String.ofList ≠ some r.1)
variable (hBoolBeforeNatCmp : ∀ cname op, S₁.W.ClassIs cname .Definition →
      S₁.W.natOp cname = some op → S₁.W.authorized cname →
      ∀ r ∈ rows, S₂.g.resolve `Bool.true ≠ some r.1 ∧ S₂.g.resolve `Bool.false ≠ some r.1)
variable (hMono : RawStepMono S₁ S₂ (fun n => ∃ r ∈ rows, r.1 = n))
variable (eqRow : Option (U32 × Occurrence))
variable (hMeta : S₂.quotAt = S₁.quotAt ∧ S₂.quotMkAt = S₁.quotMkAt ∧
      ∀ nE oE, S₂.eqAt nE oE ↔ S₁.eqAt nE oE ∨ eqRow = some (nE, oE))
variable (hFormerDerives : ∀ r ∈ rows, (∃ s, r.2.2.2 = .ind s) →
      ∃ (Δ : Ctx) (τ : CVal) (u : Lvl),
        NoLocals Δ ∧ Δ.unsafe_ = false ∧ Δ.params = r.2.1.params ∧
        Derives S₁.W Δ (.infer .full CEnv.empty r.2.1.ty τ) ∧
        Derives S₁.W Δ (.whnf τ (.sort u)))
variable (openCerts : List (IndOpenCert S₁.W))
variable (hBuild : ∀ (W₁_cur W₂_cur : World) (L₀ : LogicalWorld),
      WorldAgreesC W₁_cur S₁.g (fun _ => True) L₀ →
      PropProjMotiveOKStable L₀.E L₀.pre →
      L₀.nodes = S₁.nodes → L₀.srcLevels = S₁.srcLevels →
      (∀ r ∈ rows, W₂_cur.decl r.1 = some r.2.1) →
      (∀ n d, W₁_cur.decl n = some d → W₂_cur.decl n = some d) →
      (∀ n d, W₂_cur.decl n = some d → ¬ (∃ r ∈ rows, r.1 = n) → W₁_cur.decl n = some d) →
      (∀ r (hr : r ∈ rows), (∃ s, r.2.2.2 = .ind s) →
        FormerDenoted L₀ r.2.1 (hRowsSafe r hr).2.1) →
      (∃ S_d : U32 → Bool, ∀ c ∈ openCerts, IndOpenCertSound W₁_cur S_d L₀ c) →
      PSigma fun (I : Inductive L₀.ζ ι) =>
      PSigma fun (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here) =>
        InductiveBlockWF L₀.E I ∧
        PropProjMotiveOKMapStable (L₀.E.snoc (.inductive I)) L₀.pre.step .here ∧
        (∀ nE oE, eqRow = some (nE, oE) →
          ∃ (hSig : ι = Eq.sig) (dE : DeclInfo),
            (nE, dE, oE, .ind ⟨0, by rw [hSig]; decide⟩) ∈ rows ∧
            hSig ▸ I = Eq.block) ∧
        ∀ (hRoleInj : ∀ o₁ o₂ role, lookupNewRole rows o₁ = some role →
            lookupNewRole rows o₂ = some role → o₁ = o₂)
          (hBlock : InductiveBlockWF L₀.E I),
          let B₁ := extendBindingSnocInd L₀.B I dec S₂.g W₂_cur rows hRoleInj
          let L₁ := LogicalWorld.mk _ (L₀.E.snoc (.inductive I))
            (.snoc L₀.hE (.inductive hBlock)) L₀.pre.step B₁ S₂.nodes S₂.srcLevels List.nil .nil false false
          IndFormerRowPost (S₂ := S₂) W₂_cur L₀ rows hRowsSafe I dec hRoleInj hBlock ∧
          (∀ r ∈ rows, (∀ s, r.2.2.2 ≠ .ind s) → RowReadsAsC L₁ r.2.1 r.2.2.1) ∧
          (∀ n d, S₂.g.resolve `Nat = some n → (∃ r ∈ rows, r.1 = n) → W₂_cur.decl n = some d → d.Safe →
            ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
              litC L₁.E L₁.B `Nat List.nil = some natT ∧
              (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                litN L₁.E L₁.B k = some t ∧ (L₁.E[.nil] ⊢ t : natT))) ∧
          (∀ n d, S₂.g.resolve `Nat.zero = some n → (∃ r ∈ rows, r.1 = n) → W₂_cur.decl n = some d → d.Safe →
            ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0, litC L₁.E L₁.B `Nat.zero List.nil = some t) ∧
          (∀ n d, S₂.g.resolve `Nat.succ = some n → (∃ r ∈ rows, r.1 = n) → W₂_cur.decl n = some d → d.Safe →
            ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0, litC L₁.E L₁.B `Nat.succ List.nil = some t) ∧
          (∀ n d, S₂.g.resolve `Bool = some n → (∃ r ∈ rows, r.1 = n) → W₂_cur.decl n = some d → d.Safe →
            ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
              litC L₁.E L₁.B `Bool List.nil = some boolT ∧
              litC L₁.E L₁.B `Bool.true List.nil = some bt ∧
              litC L₁.E L₁.B `Bool.false List.nil = some bf ∧
              (L₁.E[.nil] ⊢ bt : boolT) ∧ (L₁.E[.nil] ⊢ bf : boolT)))

private noncomputable def step_snocInductive_drop
    (r₀ : U32 × DeclInfo × Occurrence × IndBlockRole ι) (hr₀ : r₀ ∈ rows) (hk : Keep r₀.2.2.1 = false)
    (hClosed : PreErasureClosed
      (RawOpTrace.snocInductive prev ι rows hNonEmpty hNamesNodup hOccsNodup hRolesNodup hRowsSafe
        hCtorKind hNotDef hNotStrOfList hBoolBeforeNatCmp hMono eqRow hMeta
        hFormerDerives openCerts hBuild) Keep) :
    FootprintRestriction seed Keep seed'
      (RawOpTrace.snocInductive prev ι rows hNonEmpty hNamesNodup hOccsNodup hRolesNodup hRowsSafe
        hCtorKind hNotDef hNotStrOfList hBoolBeforeNatCmp hMono eqRow hMeta
        hFormerDerives openCerts hBuild) := by
  dsimp only [PreErasureClosed] at hClosed
  let L₀ := LogicalWorld.mk R.ζ R.E R.hE (seed.preSeed.trans R.pre) R.B S₁.nodes S₁.srcLevels List.nil .nil false false
  let L₀' := LogicalWorld.mk R.ζ' R.E' R.hE' (seed'.preSeed'.trans R.pre') R.B' S₁.nodes S₁.srcLevels List.nil .nil false false
  have hRoleInj := lookupNewRole_inj hOccsNodup hRolesNodup
  have hResSub : ∀ n occ, R.B.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => ((R.hResOcc n occ).mp h).1
  have hResSub' : ∀ n occ, R.B'.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => hResSub n occ ((R.hResKeep n occ).mp h).1
  have hFreshFull : ∀ r ∈ rows, R.B.resolve r.1 = none ∧ (∀ m, R.B.resolve m ≠ some r.2.2.1) ∧ R.B.coord r.2.2.1 = none :=
    fun r hr => freshOcc_of_rawStepMono hMono hResSub R.hCoordDom ⟨r, hr, rfl⟩ (hRowsSafe r hr).2.2.2
  have hFreshRest : ∀ r ∈ rows, R.B'.resolve r.1 = none ∧ (∀ m, R.B'.resolve m ≠ some r.2.2.1) ∧ R.B'.coord r.2.2.1 = none :=
    fun r hr => freshOcc_of_rawStepMono hMono hResSub' R.hCoordDom' ⟨r, hr, rfl⟩ (hRowsSafe r hr).2.2.2
  have hAtomic : ∀ r ∈ rows, Keep r.2.2.1 = Keep r₀.2.2.1 := fun r hr => hClosed.2.2.2.1 r hr r₀ hr₀
  have hOldRes : ∀ n, ¬ (∃ r ∈ rows, r.1 = n) → S₂.resOcc n = S₁.resOcc n :=
    hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hResOccInd := snocInductive_resOcc R hRoleInj hNamesNodup hRowsSafe hOldRes hMono
  have hQuotCoordInd := snocInductive_quotCoord R hRoleInj hMono
  have hBuildIndAgrees := @snocInductive_agrees S₁ S₂ ι rows hRoleInj hNamesNodup hOccsNodup
    hRowsSafe hCtorKind hNotDef hMono
  have hFormersFull : ∀ r (hr : r ∈ rows), (∃ s, r.2.2.2 = .ind s) →
      FormerDenoted L₀ r.2.1 (hRowsSafe r hr).2.1 := by
    intro r hr hs
    obtain ⟨Δ, τ, u, hnl, huns, hΔps, hInf, hWhnf⟩ := hFormerDerives r hr hs
    obtain ⟨lv, ty', h1, h2, h3, _, h4, _⟩ :=
      closedDerives_metalean_sound (d := r.2.1) (hnd := (hRowsSafe r hr).2.1) (value := none) (thm := false)
        R.hAgrees.knownMatch hnl huns hΔps hInf hWhnf (fun h => by cases h) (fun _ h => by cases h) L₀ R.hAgrees
    exact ⟨lv, ty', h1, h2, h3, h4⟩
  have hOpenFull : ∃ S_d : U32 → Bool, ∀ c ∈ openCerts, IndOpenCertSound S₁.W S_d L₀ c :=
    ⟨fun _ => false, fun c _ => indOpenCertSound_full R.hAgrees c⟩
  have hRes := hBuild S₁.W S₂.W L₀ R.hAgrees R.hPropStable rfl rfl
    (fun r hr => (hRowsSafe r hr).2.2.1) hMono.1
    (fun n d hd hnot => (hMono.2.1 n d hd).resolve_right hnot) hFormersFull hOpenFull
  let I := hRes.1
  let dec := hRes.2.1
  have hBlock := hRes.2.2.1
  have hPropHere : PropProjMotiveOKMapStable (L₀.E.snoc (.inductive I)) L₀.pre.step .here := hRes.2.2.2.1
  have hEqRowFull := hRes.2.2.2.2.1
  have hPost := hRes.2.2.2.2.2 hRoleInj hBlock
  let B₁ := extendBindingSnocInd R.B I dec S₂.g S₂.W rows hRoleInj
  let L₁ := LogicalWorld.mk _ (R.E.snoc (.inductive I)) (.snoc R.hE (.inductive hBlock))
    (seed.preSeed.trans R.pre).step B₁ S₂.nodes S₂.srcLevels List.nil .nil false false
  have hext := bindingTableExtends_snocInd R.B I dec S₁.g S₂.g S₁.W S₂.W rows
    hNamesNodup hOccsNodup hRoleInj (fun r hr => (hFreshFull r hr).1) (fun r hr => (hFreshFull r hr).2.2)
    R.hSupportEq hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
  have hReservedFull := reservedBuiltins_lift_step (W₀ := S₁.W) (W₁ := S₂.W) (g₀ := S₁.g) (g₁ := S₂.g)
    (L₀ := L₀) (L₁ := L₁) R.hAgrees (.step .refl) hext
    (fun n d hg2 hd2 hs => by
      by_cases hmem : ∃ r ∈ rows, r.1 = n
      · exact .inr (hPost.2.2.1 n d hg2 hmem hd2 hs)
      · obtain ⟨hg1, hd1⟩ := reservedBuiltins_old_only hMono `Nat
          (fun m hm hEq => by rw [hg2] at hEq; cases hEq; exact hmem hm) n d hg2 hd2 hs
        exact .inl ⟨hg1, d, hd1, hs⟩)
    (fun n d hg2 hd2 hs => by
      by_cases hmem : ∃ r ∈ rows, r.1 = n
      · exact .inr (hPost.2.2.2.1 n d hg2 hmem hd2 hs)
      · obtain ⟨hg1, hd1⟩ := reservedBuiltins_old_only hMono `Nat.zero
          (fun m hm hEq => by rw [hg2] at hEq; cases hEq; exact hmem hm) n d hg2 hd2 hs
        exact .inl ⟨hg1, d, hd1, hs⟩)
    (fun n d hg2 hd2 hs => by
      by_cases hmem : ∃ r ∈ rows, r.1 = n
      · exact .inr (hPost.2.2.2.2.1 n d hg2 hmem hd2 hs)
      · obtain ⟨hg1, hd1⟩ := reservedBuiltins_old_only hMono `Nat.succ
          (fun m hm hEq => by rw [hg2] at hEq; cases hEq; exact hmem hm) n d hg2 hd2 hs
        exact .inl ⟨hg1, d, hd1, hs⟩)
    (fun n d hg2 hd2 hs => by
      by_cases hmem : ∃ r ∈ rows, r.1 = n
      · exact .inr (hPost.2.2.2.2.2 n d hg2 hmem hd2 hs)
      · obtain ⟨hg1, hd1⟩ := reservedBuiltins_old_only hMono `Bool
          (fun m hm hEq => by rw [hg2] at hEq; cases hEq; exact hmem hm) n d hg2 hd2 hs
        exact .inl ⟨hg1, d, hd1, hs⟩)
  have hNewRowsFull : ∀ r ∈ rows, RowReadsAsC L₁ r.2.1 r.2.2.1 :=
    rowReadsAsC_of_indFormerRowPost (L₀ := L₀) (W₂_cur := S₂.W) (hOccsNodup := hOccsNodup)
      (hRowsSafe := hRowsSafe) (hNotDef := hNotDef) hext rfl rfl
      hMono.2.2.2.1 hMono.2.2.2.2.1 hFormersFull hPost.1 hPost.2.1
  have hAg₁ := hBuildIndAgrees (W₁_cur := S₁.W) (W₂_cur := S₂.W) (L_cur := L₀)
    R.hAgrees R.hPropStable R.hSupportEq rfl rfl hFreshFull (fun r hr => (hRowsSafe r hr).2.2.1)
    hMono.1 (fun n d hd hnot => (hMono.2.1 n d hd).resolve_right hnot)
    rfl rfl rfl hMono.2.2.2.2.2.2.2.2.1 hMono.2.2.2.2.2.2.2.2.2.2.2.1
    (fun cname op x y r hcls hop hauth hnr =>
      nativeResult_full_step_back hMono R.hAgrees.knownMatch
        (fun n ⟨r, hr, hEq⟩ => hEq ▸ hBoolBeforeNatCmp cname op hcls hop hauth r hr) hnr)
    I dec hBlock hPropHere hNewRowsFull hReservedFull
  have hNewDrop : ∀ n, (∃ r ∈ rows, r.1 = n) → dropOfKeep S₂.resOcc Keep n = true := by
    rintro n ⟨r, hr, rfl⟩
    simp [dropOfKeep, KeepName, (hRowsSafe r hr).2.2.2, hAtomic r hr, hk]
  have ⟨hAg₁', hSup₁'⟩ := worldAgrees_restricted_unchanged (L₀' := L₀')
    R.hAgrees' R.hSupportEq' rfl rfl hMono hNewDrop hOldRes
  have hBMap₁ := bindingTableMap_skip (.inductive I) B₁ R.hBMap hext
  have hBExtRefl' : BindingTableExtends R.B' R.B' .refl :=
    ⟨rfl, fun _ _ h => h,
     fun _ rc h => by change R.B'.coord _ = some (rc.map .refl); rw [roleCoord_map_refl]; exact h,
     fun _ _ h => h, fun _ d h => by rw [indBlockDecor_map_refl]; exact h⟩
  exact
    { ζ := R.ζ.snoc (.inductive ι), E := R.E.snoc (.inductive I)
      hE := .snoc R.hE (.inductive hBlock), pre := R.pre.step, B := B₁
      ζ' := R.ζ', E' := R.E', hE' := R.hE', pre' := R.pre', ι := .skip R.ι, B' := R.B'
      hSub := .skip R.hSub
      hEmbExt := fun η₀' => congrArg Head.there (R.hEmbExt η₀')
      hBMap := hBMap₁
      hAgrees := hAg₁, hAgrees' := hAg₁'
      hPropStable := propProjMotiveOKStable_snoc_ind I R.hPropStable hPropHere
      hPropStable' := R.hPropStable'
      hSupportEq := rfl, hSupportEq' := hSup₁'
      hResOcc := hResOccInd I dec
      hResKeep := fun n occ => by
        change R.B'.resolve n = some occ ↔
          (match lookupNewOcc rows n with | some o => some o | none => R.B.resolve n) = some occ ∧ Keep occ = true
        cases hl : lookupNewOcc rows n with
        | some o =>
          obtain ⟨d, role, hmem⟩ := (lookupNewOcc_some_iff hNamesNodup).mp hl
          simp only [Option.some.injEq]
          exact ⟨(fun h => by rw [(hFreshRest _ hmem).1] at h; cases h),
                 (fun ⟨h, hko⟩ => by subst h; rw [hAtomic _ hmem, hk] at hko; cases hko)⟩
        | none => exact R.hResKeep n occ
      hCoordMap := fun occ rc' hco => by
        have hRcStep : roleCoordMapHead (SigsEmb.skip (sig := .inductive ι) R.ι).toHeadRen rc' =
            (roleCoordMapHead R.ι.toHeadRen rc').map (.step .refl) := by cases rc' <;> rfl
        rw [hRcStep]; exact hext.coord_mono occ _ (R.hCoordMap occ rc' hco)
      hCoordDom := snocInductive_coordDom R.B I dec S₂.g S₂.W hRoleInj
        hNamesNodup hOccsNodup hext R.hCoordDom
      hCoordDom' := R.hCoordDom'
      hQuotCoord := hQuotCoordInd I dec
      hEqAt := fun nE oE h => by
        rcases (hMeta.2.2 nE oE).mp h with hOld | hEqR
        · exact lift_eqAt_snoc hext (S₁ := S₁) (S₂ := S₁) rfl R.hEqAt nE oE hOld
        · obtain ⟨hSig, dE, hmem, hBlk⟩ := hEqRowFull nE oE hEqR
          exact snocInductive_new_eqAt R.B I dec S₂.g S₂.W hRoleInj hNamesNodup hOccsNodup
            hSig hmem hBlk
      hEqAt' := fun nE oE h hke => by
        rcases (hMeta.2.2 nE oE).mp h with hOld | hEqR
        · exact R.hEqAt' nE oE hOld hke
        · obtain ⟨hSig, dE, hmem, _⟩ := hEqRowFull nE oE hEqR
          have hke' := hAtomic _ hmem
          rw [hk] at hke'; rw [hke'] at hke; cases hke
      hQuotAt := lift_quotAt_snoc hext hMeta.1 R.hQuotAt
      hQuotAt' := fun nQ oQ nE oE h hkq => R.hQuotAt' nQ oQ nE oE (hMeta.1 ▸ h) hkq
      hQuotMkAt := lift_quotMkAt_snoc hext hMeta.2.1 R.hQuotMkAt
      hQuotMkAt' := fun nM oM nQ oQ h hkm => R.hQuotMkAt' nM oM nQ oQ (hMeta.2.1 ▸ h) hkm
      hQuotRoleAt' := fun nR oR nQ oQ qR h hkr => R.hQuotRoleAt' nR oR nQ oQ qR h hkr
      hDecorInj := fun η' dec₁ hdec => by
        change (R.B.indDecor (R.ι.toHeadRen.apply η')).map
          (IndBlockDecor.map (E₁ := R.E) (E₂ := R.E.snoc (.inductive I)) (.step .refl)) = some dec₁ at hdec
        cases h0 : R.B.indDecor (R.ι.toHeadRen.apply η') with
        | none => rw [h0] at hdec; cases hdec
        | some dec₀ =>
          rw [h0] at hdec; cases hdec
          obtain ⟨dec', hdec', rfl⟩ := R.hDecorInj η' dec₀ h0
          refine ⟨dec', hdec', ?_⟩
          cases dec'; simp only [IndBlockDecor.map, indBlockDecorMapHead]
          congr 1; funext s c; rw [Ctx.map_eq_mapHead, Ctx.mapHead_comp]; rfl
      hEntriesCovered := R.hEntriesCovered
      hPreBody := preBody_extend R (.step .refl) .refl hext hBExtRefl' (.skip R.hSub) hBMap₁
        (fun η => rfl) hMono.2.2.2.1 hMono.2.2.2.2.1 (fun state body => body)
        (fun n d v occ body found =>
          ⟨body, snocInductive_preBody_resolve hNamesNodup hMono body found⟩) }

private noncomputable def step_snocInductive_keep_finish
    (r₀ : U32 × DeclInfo × Occurrence × IndBlockRole ι) (hr₀ : r₀ ∈ rows) (hk : Keep r₀.2.2.1 = true)
    (hAtomic : ∀ r ∈ rows, Keep r.2.2.1 = Keep r₀.2.2.1)
    (hRowsW2' : ∀ r ∈ rows, (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl r.1 = some r.2.1)
    (hWMono' : ∀ n d, (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl n = some d →
      (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl n = some d)
    (hWBack' : ∀ n d, (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl n = some d →
      ¬ (∃ r ∈ rows, r.1 = n) → (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl n = some d)
    (hFormers' :
      let L₀' := LogicalWorld.mk R.ζ' R.E' R.hE' (seed'.preSeed'.trans R.pre') R.B' S₁.nodes S₁.srcLevels List.nil .nil false false
      ∀ r (hr : r ∈ rows), (∃ s, r.2.2.2 = .ind s) → FormerDenoted L₀' r.2.1 (hRowsSafe r hr).2.1)
    (hOpen' :
      let L₀' := LogicalWorld.mk R.ζ' R.E' R.hE' (seed'.preSeed'.trans R.pre') R.B' S₁.nodes S₁.srcLevels List.nil .nil false false
      ∃ S_d : U32 → Bool, ∀ c ∈ openCerts,
        IndOpenCertSound (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)) S_d L₀' c) :
    FootprintRestriction seed Keep seed'
      (RawOpTrace.snocInductive prev ι rows hNonEmpty hNamesNodup hOccsNodup hRolesNodup hRowsSafe
        hCtorKind hNotDef hNotStrOfList hBoolBeforeNatCmp hMono eqRow hMeta
        hFormerDerives openCerts hBuild) := by
  let W₁' := maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)
  let W₂' := maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)
  let L₀ := LogicalWorld.mk R.ζ R.E R.hE (seed.preSeed.trans R.pre) R.B S₁.nodes S₁.srcLevels List.nil .nil false false
  let L₀' := LogicalWorld.mk R.ζ' R.E' R.hE' (seed'.preSeed'.trans R.pre') R.B' S₁.nodes S₁.srcLevels List.nil .nil false false
  have hRoleInj := lookupNewRole_inj hOccsNodup hRolesNodup
  have hResSub : ∀ n occ, R.B.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => ((R.hResOcc n occ).mp h).1
  have hResSub' : ∀ n occ, R.B'.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => hResSub n occ ((R.hResKeep n occ).mp h).1
  have hFreshFull : ∀ r ∈ rows, R.B.resolve r.1 = none ∧ (∀ m, R.B.resolve m ≠ some r.2.2.1) ∧ R.B.coord r.2.2.1 = none :=
    fun r hr => freshOcc_of_rawStepMono hMono hResSub R.hCoordDom ⟨r, hr, rfl⟩ (hRowsSafe r hr).2.2.2
  have hFreshRest : ∀ r ∈ rows, R.B'.resolve r.1 = none ∧ (∀ m, R.B'.resolve m ≠ some r.2.2.1) ∧ R.B'.coord r.2.2.1 = none :=
    fun r hr => freshOcc_of_rawStepMono hMono hResSub' R.hCoordDom' ⟨r, hr, rfl⟩ (hRowsSafe r hr).2.2.2
  have hOldRes : ∀ n, ¬ (∃ r ∈ rows, r.1 = n) → S₂.resOcc n = S₁.resOcc n :=
    hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hResOccInd := snocInductive_resOcc R hRoleInj hNamesNodup hRowsSafe hOldRes hMono
  have hQuotCoordInd := snocInductive_quotCoord R hRoleInj hMono
  have hBuildIndAgrees := @snocInductive_agrees S₁ S₂ ι rows hRoleInj hNamesNodup hOccsNodup
    hRowsSafe hCtorKind hNotDef hMono
  have hRes' := hBuild W₁' W₂' L₀' R.hAgrees' R.hPropStable' rfl rfl
    hRowsW2' hWMono' hWBack' hFormers' hOpen'
  let I' := hRes'.1
  let dec' := hRes'.2.1
  have hBlock' := hRes'.2.2.1
  have hPropHere' : PropProjMotiveOKMapStable (L₀'.E.snoc (.inductive I')) L₀'.pre.step .here := hRes'.2.2.2.1
  have hEqRowRest := hRes'.2.2.2.2.1
  have hPost' := hRes'.2.2.2.2.2 hRoleInj hBlock'
  let I := inductiveMapHead R.ι.toHeadRen I'
  have hBlock : InductiveBlockWF R.E I := inductiveBlockWF_mapHead R.hSub.toEnvMap hBlock'
  let dec : IndBlockDecor (R.E.snoc (.inductive I)) .here :=
    indBlockDecorMapHead (E₂ := R.E.snoc (.inductive I)) (SigsEmb.keep (sig := .inductive ι) R.ι).toHeadRen dec'
  let B₁' := extendBindingSnocInd R.B' I' dec' S₂.g W₂' rows hRoleInj
  let B₁ := extendBindingSnocInd R.B I dec S₂.g S₂.W rows hRoleInj
  have hSub₁ : EnvSub (R.E'.snoc (.inductive I')) (R.E.snoc (.inductive I)) (.keep R.ι) :=
    EnvSub.keep R.hSub rfl
  have ⟨hBMap₁, hCoordMap₁⟩ :=
    bindingTableMap_keep_snocInd I' dec' S₂.g S₂.W (dropOfKeep S₂.resOcc Keep) rows hRoleInj R.hBMap
      (fun n occ h => ((R.hResKeep n occ).mp h).1) R.hCoordMap
  have hResSame₁ : ∀ n occ, B₁'.resolve n = some occ → B₁.resolve n = some occ := by
    intro n occ h
    change (match lookupNewOcc rows n with | some o => some o | none => R.B'.resolve n) = some occ at h
    change (match lookupNewOcc rows n with | some o => some o | none => R.B.resolve n) = some occ
    cases hl : lookupNewOcc rows n with
    | some o => rwa [hl] at h
    | none => rw [hl] at h; exact ((R.hResKeep n occ).mp h).1
  have hDecorInj₁ := @snocInductive_decor_inj S₀ S₁ seed Keep seed' prev R ι I' dec' S₂.g S₂.W W₂' rows hRoleInj
  have hPropHere : PropProjMotiveOKMapStable (R.E.snoc (.inductive I)) (seed.preSeed.trans R.pre).step .here :=
    propProjMotiveOKMapStable_here_mapHead R.hSub.toEnvMap R.hBMap.1 hPropHere'
  have hext := bindingTableExtends_snocInd R.B I dec S₁.g S₂.g S₁.W S₂.W rows
    hNamesNodup hOccsNodup hRoleInj (fun r hr => (hFreshFull r hr).1) (fun r hr => (hFreshFull r hr).2.2)
    R.hSupportEq hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
  have hext' := bindingTableExtends_snocInd R.B' I' dec' S₁.g S₂.g W₁' W₂' rows
    hNamesNodup hOccsNodup hRoleInj (fun r hr => (hFreshRest r hr).1) (fun r hr => (hFreshRest r hr).2.2)
    R.hSupportEq' hMono.2.2.2.2.2.2.2.2.2.1 hWMono'
  let L₁' := LogicalWorld.mk _ (R.E'.snoc (.inductive I')) (.snoc R.hE' (.inductive hBlock'))
    (seed'.preSeed'.trans R.pre').step B₁' S₂.nodes S₂.srcLevels List.nil .nil false false
  let L₁ := LogicalWorld.mk _ (R.E.snoc (.inductive I)) (.snoc R.hE (.inductive hBlock))
    (seed.preSeed.trans R.pre).step B₁ S₂.nodes S₂.srcLevels List.nil .nil false false
  have hReservedRest := reservedBuiltins_lift_step (W₀ := W₁') (W₁ := W₂') (g₀ := S₁.g) (g₁ := S₂.g)
    (L₀ := L₀') (L₁ := L₁') R.hAgrees' (.step .refl) hext'
    (fun n d hg2 hd2 hs => by
      by_cases hmem : ∃ r ∈ rows, r.1 = n
      · exact .inr (hPost'.2.2.1 n d hg2 hmem hd2 hs)
      · obtain ⟨hg1, hd1⟩ := reservedBuiltins_old_only_mask hMono hOldRes `Nat
          (fun m hm hEq => by rw [hg2] at hEq; cases hEq; exact hmem hm) n d hg2 hd2 hs
        exact .inl ⟨hg1, d, hd1, hs⟩)
    (fun n d hg2 hd2 hs => by
      by_cases hmem : ∃ r ∈ rows, r.1 = n
      · exact .inr (hPost'.2.2.2.1 n d hg2 hmem hd2 hs)
      · obtain ⟨hg1, hd1⟩ := reservedBuiltins_old_only_mask hMono hOldRes `Nat.zero
          (fun m hm hEq => by rw [hg2] at hEq; cases hEq; exact hmem hm) n d hg2 hd2 hs
        exact .inl ⟨hg1, d, hd1, hs⟩)
    (fun n d hg2 hd2 hs => by
      by_cases hmem : ∃ r ∈ rows, r.1 = n
      · exact .inr (hPost'.2.2.2.2.1 n d hg2 hmem hd2 hs)
      · obtain ⟨hg1, hd1⟩ := reservedBuiltins_old_only_mask hMono hOldRes `Nat.succ
          (fun m hm hEq => by rw [hg2] at hEq; cases hEq; exact hmem hm) n d hg2 hd2 hs
        exact .inl ⟨hg1, d, hd1, hs⟩)
    (fun n d hg2 hd2 hs => by
      by_cases hmem : ∃ r ∈ rows, r.1 = n
      · exact .inr (hPost'.2.2.2.2.2 n d hg2 hmem hd2 hs)
      · obtain ⟨hg1, hd1⟩ := reservedBuiltins_old_only_mask hMono hOldRes `Bool
          (fun m hm hEq => by rw [hg2] at hEq; cases hEq; exact hmem hm) n d hg2 hd2 hs
        exact .inl ⟨hg1, d, hd1, hs⟩)
  have hNewRowsRest : ∀ r ∈ rows, RowReadsAsC L₁' r.2.1 r.2.2.1 :=
    rowReadsAsC_of_indFormerRowPost (L₀ := L₀') (W₂_cur := W₂') (hOccsNodup := hOccsNodup)
      (hRowsSafe := hRowsSafe) (hNotDef := hNotDef) hext' rfl rfl
      hMono.2.2.2.1 hMono.2.2.2.2.1 hFormers' hPost'.1 hPost'.2.1
  have hAg₁' := hBuildIndAgrees (W₁_cur := W₁') (W₂_cur := W₂') (L_cur := L₀')
    R.hAgrees' R.hPropStable' R.hSupportEq' rfl rfl hFreshRest hRowsW2' hWMono' hWBack' rfl rfl rfl
    (genKnownMatch_maskWorld_iff.mpr hMono.2.2.2.2.2.2.2.2.1) (mask_natOpEq hMono)
    (fun cname op x y r kind allows auth result =>
      nativeResult_inductive_mask_back hMono
        (genKnownMatch_maskWorld_iff.mp R.hAgrees'.knownMatch)
        hBoolBeforeNatCmp kind allows auth result)
    I' dec' hBlock' hPropHere' hNewRowsRest hReservedRest
  have hNewRowsFull : ∀ r ∈ rows, RowReadsAsC L₁ r.2.1 r.2.2.1 := fun r hr =>
    rowReadsAsC_mapHead (L₁ := L₁') (L₂ := L₁) hSub₁.toEnvMap hBMap₁ hResSame₁ hCoordMap₁
      rfl rfl hDecorInj₁ (hNewRowsRest r hr)
  have rowDecls : ∀ r ∈ rows, S₂.W.decl r.1 = some r.2.1 :=
    fun r hr => (hRowsSafe r hr).2.2.1
  have hReservedFull := reservedBuiltins_lift_step (W₀ := S₁.W) (W₁ := S₂.W) (g₀ := S₁.g) (g₁ := S₂.g)
    (L₀ := L₀) (L₁ := L₁) R.hAgrees (.step .refl) hext
    (reservedInductive_map_row hMono rowDecls hRowsW2' `Nat hPost'.2.2.1
      (reservedNat_map_head hSub₁.toEnvMap hBMap₁))
    (reservedInductive_map_row hMono rowDecls hRowsW2' `Nat.zero hPost'.2.2.2.1
      (reservedConst_map_head hSub₁.toEnvMap hBMap₁))
    (reservedInductive_map_row hMono rowDecls hRowsW2' `Nat.succ hPost'.2.2.2.2.1
      (reservedConst_map_head hSub₁.toEnvMap hBMap₁))
    (reservedInductive_map_row hMono rowDecls hRowsW2' `Bool hPost'.2.2.2.2.2
      (reservedBool_map_head hSub₁.toEnvMap hBMap₁))
  have hAg₁ := hBuildIndAgrees (W₁_cur := S₁.W) (W₂_cur := S₂.W) (L_cur := L₀)
    R.hAgrees R.hPropStable R.hSupportEq rfl rfl hFreshFull (fun r hr => (hRowsSafe r hr).2.2.1)
    hMono.1 (fun n d hd hnot => (hMono.2.1 n d hd).resolve_right hnot)
    rfl rfl rfl hMono.2.2.2.2.2.2.2.2.1 hMono.2.2.2.2.2.2.2.2.2.2.2.1
    (fun cname op x y r hcls hop hauth hnr =>
      nativeResult_full_step_back hMono R.hAgrees.knownMatch
        (fun n ⟨r, hr, hEq⟩ => hEq ▸ hBoolBeforeNatCmp cname op hcls hop hauth r hr) hnr)
    I dec hBlock hPropHere hNewRowsFull hReservedFull
  exact
    { ζ := R.ζ.snoc (.inductive ι), E := R.E.snoc (.inductive I)
      hE := .snoc R.hE (.inductive hBlock), pre := R.pre.step, B := B₁
      ζ' := R.ζ'.snoc (.inductive ι), E' := R.E'.snoc (.inductive I')
      hE' := .snoc R.hE' (.inductive hBlock'), pre' := R.pre'.step, ι := .keep R.ι, B' := B₁'
      hSub := hSub₁
      hEmbExt := fun η₀' => congrArg Head.there (R.hEmbExt η₀')
      hBMap := hBMap₁
      hAgrees := hAg₁, hAgrees' := hAg₁'
      hPropStable := propProjMotiveOKStable_snoc_ind I R.hPropStable hPropHere
      hPropStable' := propProjMotiveOKStable_snoc_ind I' R.hPropStable' hPropHere'
      hSupportEq := rfl, hSupportEq' := rfl
      hResOcc := hResOccInd I dec
      hResKeep := fun n occ => by
        change (match lookupNewOcc rows n with | some o => some o | none => R.B'.resolve n) = some occ ↔
          (match lookupNewOcc rows n with | some o => some o | none => R.B.resolve n) = some occ ∧ Keep occ = true
        cases hl : lookupNewOcc rows n with
        | some o =>
          obtain ⟨d, role, hmem⟩ := (lookupNewOcc_some_iff hNamesNodup).mp hl
          simp only [Option.some.injEq]
          exact ⟨fun h => ⟨h, h ▸ (hAtomic _ hmem).trans hk⟩, fun ⟨h, _⟩ => h⟩
        | none => exact R.hResKeep n occ
      hCoordMap := hCoordMap₁
      hCoordDom := snocInductive_coordDom R.B I dec S₂.g S₂.W hRoleInj
        hNamesNodup hOccsNodup hext R.hCoordDom
      hCoordDom' := snocInductive_coordDom R.B' I' dec' S₂.g W₂' hRoleInj
        hNamesNodup hOccsNodup hext' R.hCoordDom'
      hQuotCoord := hQuotCoordInd I dec
      hEqAt := fun nE oE h => by
        rcases (hMeta.2.2 nE oE).mp h with hOld | hEqR
        · exact lift_eqAt_snoc hext (S₁ := S₁) (S₂ := S₁) rfl R.hEqAt nE oE hOld
        · obtain ⟨hSig, dE, hmem, hBlk⟩ := hEqRowRest nE oE hEqR
          exact snocInductive_new_eqAt R.B I dec S₂.g S₂.W hRoleInj hNamesNodup hOccsNodup
            hSig hmem (eqBlock_head_map R.ι.toHeadRen I' hSig hBlk)
      hEqAt' := fun nE oE h hke => by
        rcases (hMeta.2.2 nE oE).mp h with hOld | hEqR
        · exact lift_eqAt_snoc_keep hext' (S₁ := S₁) (S₂ := S₁) rfl R.hEqAt' nE oE hOld hke
        · obtain ⟨hSig, dE, hmem, hBlk⟩ := hEqRowRest nE oE hEqR
          exact snocInductive_new_eqAt R.B' I' dec' S₂.g W₂' hRoleInj hNamesNodup hOccsNodup
            hSig hmem hBlk
      hQuotAt := lift_quotAt_snoc hext hMeta.1 R.hQuotAt
      hQuotAt' := lift_quotAt_snoc_keep hext' hMeta.1 R.hQuotAt'
      hQuotMkAt := lift_quotMkAt_snoc hext hMeta.2.1 R.hQuotMkAt
      hQuotMkAt' := lift_quotMkAt_snoc_keep hext' hMeta.2.1 R.hQuotMkAt'
      hQuotRoleAt' := fun nR oR nQ oQ qR h hkr => by
        obtain ⟨ηq', h1, h2, h3, h4⟩ := R.hQuotRoleAt' nR oR nQ oQ qR h hkr
        refine ⟨.there ηq', hext'.resolve_mono _ _ h1, hext'.coord_mono _ _ h2, hext'.resolve_mono _ _ h3, ?_⟩
        rcases h4 with ⟨hq, hco⟩ | ⟨hq, hco⟩ | ⟨hq, hco⟩
        · exact .inl ⟨hq, hext'.coord_mono _ _ hco⟩
        · exact .inr (.inl ⟨hq, hext'.coord_mono _ _ hco⟩)
        · exact .inr (.inr ⟨hq, hext'.coord_mono _ _ hco⟩)
      hDecorInj := hDecorInj₁
      hEntriesCovered := fun η' => by
        cases η' with
        | here =>
          right
          have hlo : lookupNewOcc rows r₀.1 = some r₀.2.2.1 :=
            (lookupNewOcc_some_iff hNamesNodup).mpr ⟨r₀.2.1, r₀.2.2.2, hr₀⟩
          have hlr : lookupNewRole rows r₀.2.2.1 = some r₀.2.2.2 :=
            (lookupNewRole_some_iff hOccsNodup).mpr ⟨r₀.1, r₀.2.1, hr₀⟩
          exact ⟨r₀.1, r₀.2.2.1, r₀.2.2.2.toRoleCoord,
            by change (match lookupNewOcc rows r₀.1 with | some o => some o | none => R.B'.resolve r₀.1) = _; rw [hlo],
            hk,
            by change (match lookupNewRole rows r₀.2.2.1 with | some role => some role.toRoleCoord | none => _) = _; rw [hlr],
            IndBlockRole.toRoleCoord_entryIndex _⟩
        | there η₀' =>
          rcases R.hEntriesCovered η₀' with ⟨ηs, rfl⟩ | ⟨n, occ, rc', hres, hko, hco, hpos⟩
          · exact .inl ⟨ηs, rfl⟩
          · exact .inr ⟨n, occ, rc'.map (.step .refl), hext'.resolve_mono n occ hres, hko,
              hext'.coord_mono occ rc' hco, by rw [roleCoord_entryIndex_map]; exact hpos⟩
      hPreBody := preBody_extend R (.step .refl) (.step .refl) hext hext' hSub₁ hBMap₁
        (fun η => rfl) hMono.2.2.2.1 hMono.2.2.2.2.1 (fun state body => body)
        (fun n d v occ body found =>
          ⟨body, snocInductive_preBody_resolve hNamesNodup hMono body found⟩) }

private noncomputable def step_snocInductive_keep
    (r₀ : U32 × DeclInfo × Occurrence × IndBlockRole ι) (hr₀ : r₀ ∈ rows) (hk : Keep r₀.2.2.1 = true)
    (hClosed : PreErasureClosed
      (RawOpTrace.snocInductive prev ι rows hNonEmpty hNamesNodup hOccsNodup hRolesNodup hRowsSafe
        hCtorKind hNotDef hNotStrOfList hBoolBeforeNatCmp hMono eqRow hMeta
        hFormerDerives openCerts hBuild) Keep) :
    FootprintRestriction seed Keep seed'
      (RawOpTrace.snocInductive prev ι rows hNonEmpty hNamesNodup hOccsNodup hRolesNodup hRowsSafe
        hCtorKind hNotDef hNotStrOfList hBoolBeforeNatCmp hMono eqRow hMeta
        hFormerDerives openCerts hBuild) := by
  dsimp only [PreErasureClosed] at hClosed
  let L₀' := LogicalWorld.mk R.ζ' R.E' R.hE' (seed'.preSeed'.trans R.pre') R.B' S₁.nodes S₁.srcLevels List.nil .nil false false
  have hAtomic : ∀ r ∈ rows, Keep r.2.2.1 = Keep r₀.2.2.1 := fun r hr => hClosed.2.2.2.1 r hr r₀ hr₀
  have hOldRes : ∀ n, ¬ (∃ r ∈ rows, r.1 = n) → S₂.resOcc n = S₁.resOcc n :=
    hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSubW := rawStepMono_worldSubClosed hClosed.2.1
  have ⟨hFormerClean, hOpenClean⟩ := hClosed.2.2.2.2 r₀ hr₀ hk
  let W₁' := maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)
  let W₂' := maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)
  have hWMono' : ∀ n d, W₁'.decl n = some d → W₂'.decl n = some d := by
    intro n d h
    have hnot : ¬ (∃ r ∈ rows, r.1 = n) := by
      rintro ⟨r, hrm, rfl⟩
      have hnone := (hMono.2.2.1 r.1 ⟨r, hrm, rfl⟩).1
      simp only [W₁', maskWorld] at h; split at h <;> [cases h; (rw [hnone] at h; cases h)]
    have hDropEq : dropOfKeep S₂.resOcc Keep n = dropOfKeep S₁.resOcc Keep n := by
      simp [dropOfKeep, KeepName, hOldRes n hnot]
    by_cases hsd : dropOfKeep S₁.resOcc Keep n = true
    · simp [W₁', maskWorld, hsd] at h
    · simp only [W₁', maskWorld, ite_eq_right hsd] at h
      simp only [W₂', maskWorld, hDropEq, ite_eq_right hsd]; exact hMono.1 n d h
  have hWBack' : ∀ n d, W₂'.decl n = some d → ¬ (∃ r ∈ rows, r.1 = n) → W₁'.decl n = some d := by
    intro n d h hnot
    have hDropEq : dropOfKeep S₂.resOcc Keep n = dropOfKeep S₁.resOcc Keep n := by
      simp [dropOfKeep, KeepName, hOldRes n hnot]
    by_cases hsd : dropOfKeep S₁.resOcc Keep n = true
    · simp [W₂', maskWorld, hDropEq, hsd] at h
    · simp only [W₂', maskWorld, hDropEq, ite_eq_right hsd] at h
      simp only [W₁', maskWorld, ite_eq_right hsd]
      exact (hMono.2.1 n d h).resolve_right hnot
  have hRowsW2' : ∀ r ∈ rows, W₂'.decl r.1 = some r.2.1 := fun r hr => by
    simp [W₂', maskWorld, dropOfKeep, KeepName, (hRowsSafe r hr).2.2.2, hAtomic r hr, hk, (hRowsSafe r hr).2.2.1]
  -- Strengthen type formers via `closedDeclDerives_strengthen_cond` and open certificates
  -- via `stage1_strengthen_infer_full_cond`!
  have hFormers' : ∀ r (hr : r ∈ rows), (∃ s, r.2.2.2 = .ind s) →
      FormerDenoted L₀' r.2.1 (hRowsSafe r hr).2.1 := by
    intro r hr hs
    obtain ⟨Δ, τ, u, hnl, huns, hΔps, hInf, hWhnf⟩ := hFormerDerives r hr hs
    have ⟨hTyClean, hCond⟩ := hFormerClean r hr hs
    have ⟨hInf', hWhnf', _⟩ := closedDeclDerives_strengthen_cond hSubW hnl (val := none)
      hTyClean (fun _ h => by cases h) hInf hWhnf (fun _ h => by cases h)
      (hCond.imp id fun ⟨h1, h2⟩ => ⟨h1, h2, fun _ h => by cases h⟩)
    obtain ⟨lv, ty', h1, h2, h3, _, h4, _⟩ :=
      closedDerives_metalean_sound (d := r.2.1) (hnd := (hRowsSafe r hr).2.1) (value := none) (thm := false)
        R.hAgrees'.knownMatch hnl huns hΔps hInf' hWhnf' (fun h => by cases h) (fun _ h => by cases h) L₀' R.hAgrees'
    exact ⟨lv, ty', h1, h2, h3, h4⟩
  have hOpen' : ∃ S_d : U32 → Bool, ∀ c ∈ openCerts, IndOpenCertSound W₁' S_d L₀' c :=
    ⟨dropOfKeep S₁.resOcc Keep, fun c hc =>
      indOpenCertSound_of_clean hSubW R.hAgrees' (hOpenClean c hc)⟩
  exact step_snocInductive_keep_finish prev R ι rows hNonEmpty hNamesNodup hOccsNodup hRolesNodup hRowsSafe
    hCtorKind hNotDef hNotStrOfList hBoolBeforeNatCmp hMono eqRow hMeta
    hFormerDerives openCerts hBuild r₀ hr₀ hk hAtomic hRowsW2' hWMono' hWBack' hFormers' hOpen'

end InductiveFootprintStep

private noncomputable def step_snocInductive
    {S₀ S₁ S₂ : RawState} {seed : SeedData S₀}
    {Keep : Occurrence → Bool} {seed' : RestrictedSeed seed Keep}
    (prev : RawOpTrace S₀ S₁)
    (R : FootprintRestriction seed Keep seed' prev)
    (ι : IndSig)
    (rows : List (U32 × DeclInfo × Occurrence × IndBlockRole ι))
    (hNonEmpty : rows ≠ List.nil)
    (hNamesNodup : (rows.map Prod.fst).Nodup)
    (hOccsNodup : (rows.map (fun r => r.2.2.1)).Nodup)
    (hRolesNodup : (rows.map (fun r => r.2.2.2)).Nodup)
    (hRowsSafe : ∀ r ∈ rows, r.2.1.Safe ∧ r.2.1.params.Nodup ∧
      S₂.W.decl r.1 = some r.2.1 ∧ S₂.resOcc r.1 = some r.2.2.1)
    (hCtorKind : ∀ r ∈ rows, ∀ s c, r.2.2.2 = .ctor s c →
      ∃ ind np nf, r.2.1.kind = .Constructor ind np nf)
    (hNotDef : ∀ r ∈ rows, ∀ val hints, r.2.1.kind ≠ .Definition val hints)
    (hNotStrOfList : ∀ r ∈ rows, S₂.g.resolve `String.ofList ≠ some r.1)
    (hBoolBeforeNatCmp : ∀ cname op, S₁.W.ClassIs cname .Definition →
      S₁.W.natOp cname = some op → S₁.W.authorized cname →
      ∀ r ∈ rows, S₂.g.resolve `Bool.true ≠ some r.1 ∧ S₂.g.resolve `Bool.false ≠ some r.1)
    (hMono : RawStepMono S₁ S₂ (fun n => ∃ r ∈ rows, r.1 = n))
    (eqRow : Option (U32 × Occurrence))
    (hMeta : S₂.quotAt = S₁.quotAt ∧ S₂.quotMkAt = S₁.quotMkAt ∧
      ∀ nE oE, S₂.eqAt nE oE ↔ S₁.eqAt nE oE ∨ eqRow = some (nE, oE))
    (hFormerDerives : ∀ r ∈ rows, (∃ s, r.2.2.2 = .ind s) →
      ∃ (Δ : Ctx) (τ : CVal) (u : Lvl),
        NoLocals Δ ∧ Δ.unsafe_ = false ∧ Δ.params = r.2.1.params ∧
        Derives S₁.W Δ (.infer .full CEnv.empty r.2.1.ty τ) ∧
        Derives S₁.W Δ (.whnf τ (.sort u)))
    (openCerts : List (IndOpenCert S₁.W))
    (hBuild : ∀ (W₁_cur W₂_cur : World) (L₀ : LogicalWorld),
      WorldAgreesC W₁_cur S₁.g (fun _ => True) L₀ →
      PropProjMotiveOKStable L₀.E L₀.pre →
      L₀.nodes = S₁.nodes → L₀.srcLevels = S₁.srcLevels →
      (∀ r ∈ rows, W₂_cur.decl r.1 = some r.2.1) →
      (∀ n d, W₁_cur.decl n = some d → W₂_cur.decl n = some d) →
      (∀ n d, W₂_cur.decl n = some d → ¬ (∃ r ∈ rows, r.1 = n) → W₁_cur.decl n = some d) →
      (∀ r (hr : r ∈ rows), (∃ s, r.2.2.2 = .ind s) →
        FormerDenoted L₀ r.2.1 (hRowsSafe r hr).2.1) →
      (∃ S_d : U32 → Bool, ∀ c ∈ openCerts, IndOpenCertSound W₁_cur S_d L₀ c) →
      PSigma fun (I : Inductive L₀.ζ ι) =>
      PSigma fun (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here) =>
        InductiveBlockWF L₀.E I ∧
        PropProjMotiveOKMapStable (L₀.E.snoc (.inductive I)) L₀.pre.step .here ∧
        (∀ nE oE, eqRow = some (nE, oE) →
          ∃ (hSig : ι = Eq.sig) (dE : DeclInfo),
            (nE, dE, oE, .ind ⟨0, by rw [hSig]; decide⟩) ∈ rows ∧
            hSig ▸ I = Eq.block) ∧
        ∀ (hRoleInj : ∀ o₁ o₂ role, lookupNewRole rows o₁ = some role →
            lookupNewRole rows o₂ = some role → o₁ = o₂)
          (hBlock : InductiveBlockWF L₀.E I),
          let B₁ := extendBindingSnocInd L₀.B I dec S₂.g W₂_cur rows hRoleInj
          let L₁ := LogicalWorld.mk _ (L₀.E.snoc (.inductive I))
            (.snoc L₀.hE (.inductive hBlock)) L₀.pre.step B₁ S₂.nodes S₂.srcLevels List.nil .nil false false
          IndFormerRowPost (S₂ := S₂) W₂_cur L₀ rows hRowsSafe I dec hRoleInj hBlock ∧
          (∀ r ∈ rows, (∀ s, r.2.2.2 ≠ .ind s) → RowReadsAsC L₁ r.2.1 r.2.2.1) ∧
          (∀ n d, S₂.g.resolve `Nat = some n → (∃ r ∈ rows, r.1 = n) → W₂_cur.decl n = some d → d.Safe →
            ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
              litC L₁.E L₁.B `Nat List.nil = some natT ∧
              (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                litN L₁.E L₁.B k = some t ∧ (L₁.E[.nil] ⊢ t : natT))) ∧
          (∀ n d, S₂.g.resolve `Nat.zero = some n → (∃ r ∈ rows, r.1 = n) → W₂_cur.decl n = some d → d.Safe →
            ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0, litC L₁.E L₁.B `Nat.zero List.nil = some t) ∧
          (∀ n d, S₂.g.resolve `Nat.succ = some n → (∃ r ∈ rows, r.1 = n) → W₂_cur.decl n = some d → d.Safe →
            ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0, litC L₁.E L₁.B `Nat.succ List.nil = some t) ∧
          (∀ n d, S₂.g.resolve `Bool = some n → (∃ r ∈ rows, r.1 = n) → W₂_cur.decl n = some d → d.Safe →
            ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
              litC L₁.E L₁.B `Bool List.nil = some boolT ∧
              litC L₁.E L₁.B `Bool.true List.nil = some bt ∧
              litC L₁.E L₁.B `Bool.false List.nil = some bf ∧
              (L₁.E[.nil] ⊢ bt : boolT) ∧ (L₁.E[.nil] ⊢ bf : boolT)))
    (hClosed : PreErasureClosed
      (RawOpTrace.snocInductive prev ι rows hNonEmpty hNamesNodup hOccsNodup hRolesNodup hRowsSafe
        hCtorKind hNotDef hNotStrOfList hBoolBeforeNatCmp hMono eqRow hMeta
        hFormerDerives openCerts hBuild) Keep) :
    FootprintRestriction seed Keep seed'
      (RawOpTrace.snocInductive prev ι rows hNonEmpty hNamesNodup hOccsNodup hRolesNodup hRowsSafe
        hCtorKind hNotDef hNotStrOfList hBoolBeforeNatCmp hMono eqRow hMeta
        hFormerDerives openCerts hBuild) := by
  have inhabitedRows : ∃ r₀, r₀ ∈ rows := match rows, hNonEmpty with
    | rHead :: tail, nonempty => ⟨rHead, List.mem_cons_self⟩
  let r₀ := Classical.choose inhabitedRows
  have hr₀ := Classical.choose_spec inhabitedRows
  cases hk : Keep r₀.2.2.1 with
  | false =>
    exact step_snocInductive_drop prev R ι rows hNonEmpty hNamesNodup hOccsNodup hRolesNodup hRowsSafe
      hCtorKind hNotDef hNotStrOfList hBoolBeforeNatCmp hMono eqRow hMeta
      hFormerDerives openCerts hBuild r₀ hr₀ hk hClosed
  | true =>
    exact step_snocInductive_keep prev R ι rows hNonEmpty hNamesNodup hOccsNodup hRolesNodup hRowsSafe
      hCtorKind hNotDef hNotStrOfList hBoolBeforeNatCmp hMono eqRow hMeta
      hFormerDerives openCerts hBuild r₀ hr₀ hk hClosed

private noncomputable def footprint_snocDef
    {S₀ S₁ S₂ : RawState} {seed : SeedData S₀}
    {Keep : Occurrence → Bool} {seed' : RestrictedSeed seed Keep}
    (prev : RawOpTrace S₀ S₁)
    (nNew : U32) (dNew : DeclInfo) (occNew : Occurrence)
    (val : U32) (hints : env.Hints)
    (hndNew : dNew.params.Nodup) (hSafe : dNew.Safe) (hKind : dNew.kind = .Definition val hints)
    (hDeclNew : S₂.W.decl nNew = some dNew) (hResNew : S₂.resOcc nNew = some occNew)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hMeta : RawMetaPreserved S₁ S₂)
    (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `Bool.true ≠ some nNew ∧ S₂.g.resolve `Bool.false ≠ some nNew)
    (Δ : Ctx) (hnl : NoLocals Δ) (huns : Δ.unsafe_ = false) (hΔps : Δ.params = dNew.params)
    (τ : CVal) (u : Lvl)
    (hInf : Derives S₁.W Δ (.infer .full CEnv.empty dNew.ty τ))
    (hWhnf : Derives S₁.W Δ (.whnf τ (.sort u)))
    (hCheck : Derives S₁.W Δ (.checkValue true CEnv.empty val dNew.ty))
    (hStrOfList : S₂.g.resolve `String.ofList = some nNew →
      ∃ (nStr : U32) (dStr : DeclInfo) (dom cod : U32) (us : expr_ast.universe_args.UniverseArgs),
        S₁.W.decl nStr = some dStr ∧ dStr.Safe ∧ dStr.params = List.nil ∧ dNew.params = List.nil ∧
        S₂.g.resolve `String = some nStr ∧
        S₁.nodes dNew.ty.val = some (.Pi dom cod) ∧
        S₁.nodes cod.val = some (.Const nStr us) ∧
        UniverseArgs.toList us = List.nil)
    (hNatAuth : S₂.W.authorized nNew →
      ∃ op, S₂.W.natOp nNew = some op ∧
        dNew.params = List.nil ∧
        (∃ (dom₁ cod₁ dom₂ cod₂ nNat nRet : U32) (dNat dRet : DeclInfo)
           (us₁ us₂ us₃ : expr_ast.universe_args.UniverseArgs),
           S₁.W.decl nNat = some dNat ∧ dNat.Safe ∧ dNat.params = List.nil ∧
           S₁.W.decl nRet = some dRet ∧ dRet.Safe ∧ dRet.params = List.nil ∧
           S₂.g.resolve `Nat = some nNat ∧
           (if natOpReturnsBool op then S₂.g.resolve `Bool = some nRet else nRet = nNat) ∧
           S₁.nodes dNew.ty.val = some (.Pi dom₁ cod₁) ∧
           S₁.nodes dom₁.val = some (.Const nNat us₁) ∧ UniverseArgs.toList us₁ = List.nil ∧
           S₁.nodes cod₁.val = some (.Pi dom₂ cod₂) ∧
           S₁.nodes dom₂.val = some (.Const nNat us₂) ∧ UniverseArgs.toList us₂ = List.nil ∧
           S₁.nodes cod₂.val = some (.Const nRet us₃) ∧ UniverseArgs.toList us₃ = List.nil) ∧
        (∀ x y r, NativeResult S₂.W op x y r →
          ∃ Δn : Ctx, NoLocals Δn ∧ Δn.unsafe_ = false ∧ Δn.params = List.nil ∧
            Derives (S₂.W.withoutAuth nNew) Δn
              (.conv (.neutral (.const nNew List.nil .Definition) (List.cons (.nat x) (List.cons (.nat y) List.nil))) r)))
    (R : FootprintRestriction seed Keep seed' prev)
    (hClosed : PreErasureClosed (RawOpTrace.snocDef prev nNew dNew occNew val hints hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes Δ hnl huns hΔps τ u hInf hWhnf hCheck hStrOfList hNatAuth) Keep) :
    FootprintRestriction seed Keep seed' (RawOpTrace.snocDef prev nNew dNew occNew val hints hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes Δ hnl huns hΔps τ u hInf hWhnf hCheck hStrOfList hNatAuth) := by
  let L₀ := LogicalWorld.mk R.ζ R.E R.hE (seed.preSeed.trans R.pre) R.B S₁.nodes S₁.srcLevels List.nil .nil false false
  let L₀' := LogicalWorld.mk R.ζ' R.E' R.hE' (seed'.preSeed'.trans R.pre') R.B' S₁.nodes S₁.srcLevels List.nil .nil false false
  have hResSub : ∀ n occ, R.B.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => ((R.hResOcc n occ).mp h).1
  have hResSub' : ∀ n occ, R.B'.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => hResSub n occ ((R.hResKeep n occ).mp h).1
  have ⟨hFreshRes, hFreshOccRes, hFreshOcc⟩ := freshOcc_of_rawStepMono hMono hResSub R.hCoordDom rfl hResNew
  have ⟨hFreshRes', hFreshOccRes', hFreshOcc'⟩ := freshOcc_of_rawStepMono hMono hResSub' R.hCoordDom' rfl hResNew
  have hNotBool : ∀ n, n = nNew → S₂.g.resolve `Bool.true ≠ some n ∧ S₂.g.resolve `Bool.false ≠ some n := by
    intro n hn; subst hn; exact ⟨hNotRes.2.2.2.2.1, hNotRes.2.2.2.2.2⟩
  have hNotRes4 : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew :=
    ⟨hNotRes.1, hNotRes.2.1, hNotRes.2.2.1, hNotRes.2.2.2.1⟩
  have hNatOpNoAuthFull : ∀ n d, S₁.W.decl n = some d →
      (S₂.W.withoutAuth nNew).natOp n = S₁.W.natOp n ∧
      ((S₂.W.withoutAuth nNew).authorized n ↔ S₁.W.authorized n) := by
    intro n d hd1
    have hne : n ≠ nNew := fun hEq => by subst hEq; rw [(hMono.2.2.1 n rfl).1] at hd1; cases hd1
    have ⟨h1, h2⟩ := hMono.2.2.2.2.2.2.2.2.2.2.2.1 n d hd1
    exact ⟨h1, ⟨fun h => h2.mp h.2, fun h => ⟨hne, h2.mpr h⟩⟩⟩
  cases hk : Keep occNew with
  | false =>
    have hEx := closedDerives_metalean_sound (d := dNew) (hnd := hndNew) (value := some val) (thm := false)
      R.hAgrees.knownMatch hnl huns hΔps hInf hWhnf (fun h => by cases h)
      (fun v hv => by cases hv; exact hCheck) L₀ R.hAgrees
    let lu := Classical.choose hEx
    let ty₀ := Classical.choose (Classical.choose_spec hEx)
    have hSpec := Classical.choose_spec (Classical.choose_spec hEx)
    have hVEx := hSpec.2.2.2.2.2 val rfl
    let v₀ := Classical.choose hVEx
    have hVSpec := Classical.choose_spec hVEx
    have hext := bindingTableExtends_snocSingle R.B (.def ty₀ v₀) S₁.g S₂.g S₁.W S₂.W
      nNew occNew (.const .def dNew.params.length .here) rfl hFreshOcc hFreshRes R.hSupportEq
      hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
    have hAgNoAuth := agrees_snocDef_world (L₀ := L₀) (W₁_cur := S₁.W) (W₂_cur := S₂.W.withoutAuth nNew)
      (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees R.hPropStable R.hSupportEq rfl rfl hDeclNew hMono.1
      (fun n d hd hne => (hMono.2.1 n d hd).resolve_right hne) (fun _ h => h)
      hFreshRes hFreshOccRes hFreshOcc hMono rfl rfl rfl (genKnownMatch_withoutAuth hMono.2.2.2.2.2.2.2.2.1)
      hNatOpNoAuthFull
      (fun op x y r hnr => nativeResult_full_step_back hMono R.hAgrees.knownMatch hNotBool hnr)
      hNotRes4
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only hMono sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      hSpec.1 hSpec.2.1 hSpec.2.2.1 hVSpec.1 hVSpec.2.1 hVSpec.2.2.1
      (fun _ _ _ _ _ hauth _ => (hauth.1 rfl).elim)
    have hNatFull := nativeSound_of_derives_conv (S_drop₂ := fun _ => false) (W₁_cur := S₁.W) (L₀ := L₀)
      (hndNew := hndNew)
      R.hAgrees rfl R.hSupportEq rfl
      (fun n d hd => by rw [maskWorld_false]; exact hMono.1 n d hd)
      hFreshRes hFreshOcc hMono (.inl rfl)
      hSpec.1 hSpec.2.2.1 hVSpec.2.2.1
      (by rw [maskWorld_false]; exact hAgNoAuth) hNatAuth
    have hAg₁ := agrees_snocDef_world (L₀ := L₀) (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees R.hPropStable R.hSupportEq rfl rfl hDeclNew hMono.1
      (fun n d hd hne => (hMono.2.1 n d hd).resolve_right hne) (fun _ h => h)
      hFreshRes hFreshOccRes hFreshOcc hMono rfl rfl rfl hMono.2.2.2.2.2.2.2.2.1
      hMono.2.2.2.2.2.2.2.2.2.2.2.1
      (fun op x y r hnr => nativeResult_full_step_back hMono R.hAgrees.knownMatch hNotBool hnr)
      hNotRes4
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only hMono sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      hSpec.1 hSpec.2.1 hSpec.2.2.1 hVSpec.1 hVSpec.2.1 hVSpec.2.2.1
      (fun op x y r hop hauth hnr => by
        have h := hNatFull op x y r (by rw [maskWorld_false]; exact hop)
          (by rw [maskWorld_false]; exact hauth) (by rw [maskWorld_false]; exact hnr)
        rwa [maskWorld_false] at h)
    exact step_snocSingle_drop R (.def ty₀ v₀) (.snoc R.hE (.def ⟨lu, hSpec.2.2.1⟩ hVSpec.2.2.1))
      (fun _ h => by cases h) nNew dNew occNew hSafe hDeclNew hResNew hk hMono
      (.const .def dNew.params.length .here) rfl
      (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
      hAg₁ hMeta.1 hMeta.2.2
      (lift_quotAt_snoc hext hMeta.2.1 R.hQuotAt)
      (fun nQ oQ nE oE h hkq => R.hQuotAt' nQ oQ nE oE (hMeta.2.1 ▸ h) hkq)
      (fun n d v h => by rcases h with ⟨rfl, rfl, rfl⟩ | h'; exact .inl ⟨rfl, rfl⟩; exact .inr h')
      (fun _ _ _ _ h => .inr h) (fun _ _ _ _ _ h => h)
  | true =>
    have hSubW := rawStepMono_worldSubClosed hClosed.2.1
    have hSubW₂ := rawStepMono_worldSubClosed hClosed.2.2.1
    have ⟨hTyClean, hValClean, hAuthKnown, hCond⟩ := hClosed.2.2.2 hk
    have ⟨hInf', hWhnf', hCheck'⟩ := closedDeclDerives_strengthen_cond hSubW hnl (val := some val)
      hTyClean (fun v hv => by cases hv; exact hValClean) hInf hWhnf (fun v hv => by cases hv; exact hCheck)
      (hCond.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun v hv => by cases hv; exact h3⟩)
    have hEx' := closedDerives_metalean_sound (d := dNew) (hnd := hndNew) (value := some val) (thm := false)
      R.hAgrees'.knownMatch hnl huns hΔps hInf' hWhnf' (fun h => by cases h) hCheck' L₀' R.hAgrees'
    let lu := Classical.choose hEx'
    let ty₀' := Classical.choose (Classical.choose_spec hEx')
    have hSpec' := Classical.choose_spec (Classical.choose_spec hEx')
    have hVEx' := hSpec'.2.2.2.2.2 val rfl
    let v₀' := Classical.choose hVEx'
    have hVSpec' := Classical.choose_spec hVEx'
    let ty₀ := ty₀'.mapHead R.ι.toHeadRen
    let v₀ := v₀'.mapHead R.ι.toHeadRen
    have htyD := exprDenotes_mapHead R.hSub.toEnvMap (MapsToHeadRen.all_right .all _) R.hBMap hSpec'.1
    have htyP := exprProjTeleOK_mapHead R.hSub.toEnvMap R.hBMap hSpec'.2.1
    have htyTy : R.E[.nil] ⊢ ty₀ : .sort lu := defeq_mapHead R.hSub.toEnvMap hSpec'.2.2.1
    have hvD := exprDenotes_mapHead R.hSub.toEnvMap (MapsToHeadRen.all_right .all _) R.hBMap hVSpec'.1
    have hvP := exprProjTeleOK_mapHead R.hSub.toEnvMap R.hBMap hVSpec'.2.1
    have hvTy : R.E[.nil] ⊢ v₀ : ty₀ := defeq_mapHead R.hSub.toEnvMap hVSpec'.2.2.1
    have hOldRes : ∀ n, n ≠ nNew → S₂.resOcc n = S₁.resOcc n := hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hDeclNew' : (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl nNew = some dNew := by
      simp [maskWorld, dropOfKeep, KeepName, hResNew, hk, hDeclNew]
    have hDropNewFalse : dropOfKeep S₂.resOcc Keep nNew = false := by
      simp [dropOfKeep, KeepName, hResNew, hk]
    have hext := bindingTableExtends_snocSingle R.B (.def ty₀ v₀) S₁.g S₂.g S₁.W S₂.W
      nNew occNew (.const .def dNew.params.length .here) rfl hFreshOcc hFreshRes R.hSupportEq
      hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
    have hext' := bindingTableExtends_snocSingle R.B' (.def ty₀' v₀') S₁.g S₂.g
      (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)) (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep))
      nNew occNew (.const .def dNew.params.length .here) rfl hFreshOcc' hFreshRes' R.hSupportEq'
      hMono.2.2.2.2.2.2.2.2.2.1 (mask_single_wMono hMono)
    have hNatOpNoAuthRest : ∀ n d, (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl n = some d →
        ((maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).withoutAuth nNew).natOp n =
          (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).natOp n ∧
        (((maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).withoutAuth nNew).authorized n ↔
          (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).authorized n) := by
      intro n d hd1
      have hdW1 : S₁.W.decl n = some d := by simp only [maskWorld] at hd1; split at hd1 <;> [cases hd1; exact hd1]
      exact hNatOpNoAuthFull n d hdW1
    have hAgNoAuth' := agrees_snocDef_world (L₀ := L₀')
      (W₁_cur := maskWorld S₁.W (dropOfKeep S₁.resOcc Keep))
      (W₂_cur := (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).withoutAuth nNew)
      (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees' R.hPropStable' R.hSupportEq' rfl rfl hDeclNew'
      (mask_single_wMono hMono) (mask_single_wBack hMono) mask_w1Sub
      hFreshRes' hFreshOccRes' hFreshOcc' hMono rfl rfl rfl
      (genKnownMatch_withoutAuth (genKnownMatch_maskWorld_iff.mpr hMono.2.2.2.2.2.2.2.2.1)) hNatOpNoAuthRest
      (fun op x y r hnr => nativeResult_mask_step_back hMono
        (genKnownMatch_maskWorld_iff.mp R.hAgrees'.knownMatch) hNotBool hnr)
      hNotRes4
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only_mask hMono hOldRes sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      hSpec'.1 hSpec'.2.1 hSpec'.2.2.1 hVSpec'.1 hVSpec'.2.1 hVSpec'.2.2.1
      (fun _ _ _ _ _ hauth _ => (hauth.1 rfl).elim)
    have hNatRest := nativeSound_of_derives_conv (S_drop₂ := dropOfKeep S₂.resOcc Keep)
      (W₁_cur := maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)) (L₀ := L₀')
      (hndNew := hndNew)
      R.hAgrees' rfl R.hSupportEq' hDropNewFalse (mask_single_wMono hMono)
      hFreshRes' hFreshOcc' hMono (.inr ⟨hSubW₂, hAuthKnown⟩)
      hSpec'.1 hSpec'.2.2.1 hVSpec'.2.2.1 hAgNoAuth' hNatAuth
    have hAg₁' := agrees_snocDef_world (L₀ := L₀') (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees' R.hPropStable' R.hSupportEq' rfl rfl hDeclNew'
      (mask_single_wMono hMono) (mask_single_wBack hMono) mask_w1Sub
      hFreshRes' hFreshOccRes' hFreshOcc' hMono rfl rfl rfl
      (genKnownMatch_maskWorld_iff.mpr hMono.2.2.2.2.2.2.2.2.1) (mask_natOpEq hMono)
      (fun op x y r hnr => nativeResult_mask_step_back hMono
        (genKnownMatch_maskWorld_iff.mp R.hAgrees'.knownMatch) hNotBool hnr)
      hNotRes4
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only_mask hMono hOldRes sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      hSpec'.1 hSpec'.2.1 hSpec'.2.2.1 hVSpec'.1 hVSpec'.2.1 hVSpec'.2.2.1
      hNatRest
    have hAgNoAuth := agrees_snocDef_world (L₀ := L₀) (W₁_cur := S₁.W) (W₂_cur := S₂.W.withoutAuth nNew)
      (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees R.hPropStable R.hSupportEq rfl rfl hDeclNew hMono.1
      (fun n d hd hne => (hMono.2.1 n d hd).resolve_right hne) (fun _ h => h)
      hFreshRes hFreshOccRes hFreshOcc hMono rfl rfl rfl (genKnownMatch_withoutAuth hMono.2.2.2.2.2.2.2.2.1)
      hNatOpNoAuthFull
      (fun op x y r hnr => nativeResult_full_step_back hMono R.hAgrees.knownMatch hNotBool hnr)
      hNotRes4
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only hMono sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      htyD htyP htyTy hvD hvP hvTy
      (fun _ _ _ _ _ hauth _ => (hauth.1 rfl).elim)
    have hNatFull := nativeSound_of_derives_conv (S_drop₂ := fun _ => false) (W₁_cur := S₁.W) (L₀ := L₀)
      (hndNew := hndNew)
      R.hAgrees rfl R.hSupportEq rfl
      (fun n d hd => by rw [maskWorld_false]; exact hMono.1 n d hd)
      hFreshRes hFreshOcc hMono (.inl rfl)
      htyD htyTy hvTy
      (by rw [maskWorld_false]; exact hAgNoAuth) hNatAuth
    have hAg₁ := agrees_snocDef_world (L₀ := L₀) (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees R.hPropStable R.hSupportEq rfl rfl hDeclNew hMono.1
      (fun n d hd hne => (hMono.2.1 n d hd).resolve_right hne) (fun _ h => h)
      hFreshRes hFreshOccRes hFreshOcc hMono rfl rfl rfl hMono.2.2.2.2.2.2.2.2.1
      hMono.2.2.2.2.2.2.2.2.2.2.2.1
      (fun op x y r hnr => nativeResult_full_step_back hMono R.hAgrees.knownMatch hNotBool hnr)
      hNotRes4
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only hMono sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      htyD htyP htyTy hvD hvP hvTy
      (fun op x y r hop hauth hnr => by
        have h := hNatFull op x y r (by rw [maskWorld_false]; exact hop)
          (by rw [maskWorld_false]; exact hauth) (by rw [maskWorld_false]; exact hnr)
        rwa [maskWorld_false] at h)
    exact step_snocSingle_keep R (.def ty₀' v₀') (.snoc R.hE' (.def ⟨lu, hSpec'.2.2.1⟩ hVSpec'.2.2.1))
      (.snoc R.hE (.def ⟨lu, htyTy⟩ hvTy)) (fun _ h => by cases h)
      nNew dNew occNew hSafe hDeclNew hResNew hk hMono
      (.const .def dNew.params.length .here) (.const .def dNew.params.length .here)
      rfl rfl rfl
      (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
      hAg₁' hAg₁ hMeta.1 hMeta.2.2
      (lift_quotAt_snoc hext hMeta.2.1 R.hQuotAt)
      (lift_quotAt_snoc_keep hext' hMeta.2.1 R.hQuotAt')
      (fun n d v h => by
        rcases h with ⟨rfl, rfl, rfl⟩ | h'
        · exact .inl ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩, hndNew, lu, ty₀', v₀', hSpec'.1, hVSpec'.1, hSpec'.2.2.1, hVSpec'.2.2.1,
            .inr ⟨⟨hints, hKind⟩, .here, rfl, rfl⟩⟩
        · exact .inr ⟨(fun hEq => by
            subst hEq; have hd := traceHasPreBody_declared (tr := prev) h'
            rw [(hMono.2.2.1 n rfl).1] at hd; cases hd), h'⟩)
      (fun _ _ _ _ h => .inr h) (fun _ _ _ _ _ h => h)

private def quotRole_coord (qk : KQuotKind) {ζ : Sigs} (η : Head ζ .quot) : RoleCoord (ζ := ζ) :=
  match qk with
  | .type => .quotTy η
  | .mk => .quotMk η
  | .lift => .quotLift η
  | .ind => .quotInd η

private theorem quotRole_coord_cases
    {q : String} {qk : KQuotKind}
    (hqk : (q = "ctor" ∧ qk = .mk) ∨ (q = "lift" ∧ qk = .lift) ∨ (q = "ind" ∧ qk = .ind)) :
    ∀ {ζ : Sigs} (η : Head ζ .quot),
      (q = "type" → quotRole_coord qk η = .quotTy η) ∧ (q = "ctor" → quotRole_coord qk η = .quotMk η) ∧
      (q = "lift" → quotRole_coord qk η = .quotLift η) ∧ (q = "ind" → quotRole_coord qk η = .quotInd η) := fun η => by
    rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(fun h => by simp at h), (fun _ => rfl), (fun h => by simp at h), (fun h => by simp at h)⟩
    · exact ⟨(fun h => by simp at h), (fun h => by simp at h), (fun _ => rfl), (fun h => by simp at h)⟩
    · exact ⟨(fun h => by simp at h), (fun h => by simp at h), (fun h => by simp at h), (fun _ => rfl)⟩

private theorem quotRole_coord_kind
    {q : String} {qk : KQuotKind}
    (hqk : (q = "ctor" ∧ qk = .mk) ∨ (q = "lift" ∧ qk = .lift) ∨ (q = "ind" ∧ qk = .ind)) :
    ∀ {ζ : Sigs} (η : Head ζ .quot),
      (quotRole_coord qk η = .quotTy η ∧ qk = .type) ∨ (quotRole_coord qk η = .quotMk η ∧ qk = .mk) ∨
      (quotRole_coord qk η = .quotLift η ∧ qk = .lift) ∨ (quotRole_coord qk η = .quotInd η ∧ qk = .ind) := fun η => by
    rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

private theorem quotRole_coord_fresh
    {S₀ S₁ : RawState} {seed : SeedData S₀} {Keep : Occurrence → Bool}
    {seed' : RestrictedSeed seed Keep} {prev : RawOpTrace S₀ S₁}
    (R : FootprintRestriction seed Keep seed' prev)
    {q : String} {qk : KQuotKind}
    (hqk : (q = "ctor" ∧ qk = .mk) ∨ (q = "lift" ∧ qk = .lift) ∨ (q = "ind" ∧ qk = .ind))
    (hFreshRole : ∀ m dm, S₁.W.decl m = some dm → dm.kind = .Quot q → False) :
    ∀ (η : Head R.ζ .quot) (o : Occurrence), R.B.coord o ≠ some (quotRole_coord qk η) := by
    intro η o hco
    rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨m, dm, hdm, hk⟩ := (R.hQuotCoord o η).1 hco; exact hFreshRole m dm hdm hk
    · obtain ⟨m, dm, hdm, hk⟩ := (R.hQuotCoord o η).2.1 hco; exact hFreshRole m dm hdm hk
    · obtain ⟨m, dm, hdm, hk⟩ := (R.hQuotCoord o η).2.2 hco; exact hFreshRole m dm hdm hk

private theorem quotRole_seed_private
    {q : String} {qk : KQuotKind} {occQuot : Occurrence}
    (hqk : (q = "ctor" ∧ qk = .mk) ∨ (q = "lift" ∧ qk = .lift) ∨ (q = "ind" ∧ qk = .ind)) :
    ∀ {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} (B : BindingTable E pre)
      (η : Head ζ .quot), B.coord occQuot = some (.quotTy η) →
      (quotRole_coord qk η).entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position := by
  intro ζ E pre B η hco
  have hsp := B.seedPriv occQuot (.quotTy η) hco
  rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hsp

private theorem quotRole_resOcc
    {S₀ S₁ S₂ : RawState} {seed : SeedData S₀} {Keep : Occurrence → Bool}
    {seed' : RestrictedSeed seed Keep} {prev : RawOpTrace S₀ S₁}
    (R : FootprintRestriction seed Keep seed' prev)
    {nNew : U32} {occNew : Occurrence} {dNew : DeclInfo}
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hDeclNew : S₂.W.decl nNew = some dNew)
    {qk : KQuotKind}
    (hResNew : S₂.resOcc nNew = some occNew) (hSafe : dNew.Safe)
    (hOldRes : ∀ n, n ≠ nNew → S₂.resOcc n = S₁.resOcc n) :
    ∀ (ηq : Head R.ζ .quot) (hFreshRc : ∀ o, R.B.coord o ≠ some (quotRole_coord qk ηq))
      (hSP : (quotRole_coord qk ηq).entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map (seed.preSeed.trans R.pre).sigs).position),
      let B₁ := extendBindingRoleOnly R.B S₂.g S₂.W nNew occNew (quotRole_coord qk ηq) hFreshRc hSP
      ∀ n occ, B₁.resolve n = some occ ↔ S₂.resOcc n = some occ ∧ ∃ d, S₂.W.decl n = some d ∧ d.Safe := by
  intro ηq hFreshRc hSP B₁ n occ
  change (if n = nNew then some occNew else R.B.resolve n) = some occ ↔ _
  by_cases hn : n = nNew
  · subst hn; simp only [↓reduceIte, Option.some.injEq, hResNew]
    exact ⟨fun h => ⟨h, dNew, hDeclNew, hSafe⟩, fun ⟨h, _⟩ => h⟩
  · simp only [ite_eq_right hn, R.hResOcc n occ, hOldRes n hn]
    constructor
    · rintro ⟨hro, d, hd1, hs⟩; exact ⟨hro, d, hMono.1 n d hd1, hs⟩
    · rintro ⟨hro, d, hd2, hs⟩; exact ⟨hro, d, (hMono.2.1 n d hd2).resolve_right hn, hs⟩

private theorem quotRole_quotCoord
    {S₀ S₁ S₂ : RawState} {seed : SeedData S₀} {Keep : Occurrence → Bool}
    {seed' : RestrictedSeed seed Keep} {prev : RawOpTrace S₀ S₁}
    (R : FootprintRestriction seed Keep seed' prev)
    {nNew : U32} {occNew : Occurrence} {dNew : DeclInfo}
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hDeclNew : S₂.W.decl nNew = some dNew)
    {q : String} {qk : KQuotKind}
    (hKind : dNew.kind = .Quot q)
    (hqk : (q = "ctor" ∧ qk = .mk) ∨ (q = "lift" ∧ qk = .lift) ∨ (q = "ind" ∧ qk = .ind)) :
    ∀ (ηq : Head R.ζ .quot) (hFreshRc : ∀ o, R.B.coord o ≠ some (quotRole_coord qk ηq))
      (hSP : (quotRole_coord qk ηq).entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map (seed.preSeed.trans R.pre).sigs).position),
      let B₁ := extendBindingRoleOnly R.B S₂.g S₂.W nNew occNew (quotRole_coord qk ηq) hFreshRc hSP
      ∀ o (η : Head R.ζ .quot),
        (B₁.coord o = some (.quotMk η) → ∃ m dm, S₂.W.decl m = some dm ∧ dm.kind = .Quot "ctor") ∧
        (B₁.coord o = some (.quotLift η) → ∃ m dm, S₂.W.decl m = some dm ∧ dm.kind = .Quot "lift") ∧
        (B₁.coord o = some (.quotInd η) → ∃ m dm, S₂.W.decl m = some dm ∧ dm.kind = .Quot "ind") := by
  intro ηq hFreshRc hSP B₁ o η
  refine ⟨?_, ?_, ?_⟩
  · intro h; change (if o = occNew then some (quotRole_coord qk ηq) else R.B.coord o) = some (.quotMk η) at h
    by_cases ho : o = occNew
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h
      rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨nNew, dNew, hDeclNew, hKind⟩
      · cases h
      · cases h
    · simp only [ite_eq_right ho] at h
      obtain ⟨m, dm, hdm, hk⟩ := (R.hQuotCoord o η).1 h; exact ⟨m, dm, hMono.1 m dm hdm, hk⟩
  · intro h; change (if o = occNew then some (quotRole_coord qk ηq) else R.B.coord o) = some (.quotLift η) at h
    by_cases ho : o = occNew
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h
      rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases h
      · exact ⟨nNew, dNew, hDeclNew, hKind⟩
      · cases h
    · simp only [ite_eq_right ho] at h
      obtain ⟨m, dm, hdm, hk⟩ := (R.hQuotCoord o η).2.1 h; exact ⟨m, dm, hMono.1 m dm hdm, hk⟩
  · intro h; change (if o = occNew then some (quotRole_coord qk ηq) else R.B.coord o) = some (.quotInd η) at h
    by_cases ho : o = occNew
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h
      rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases h
      · cases h
      · exact ⟨nNew, dNew, hDeclNew, hKind⟩
    · simp only [ite_eq_right ho] at h
      obtain ⟨m, dm, hdm, hk⟩ := (R.hQuotCoord o η).2.2 h; exact ⟨m, dm, hMono.1 m dm hdm, hk⟩

private noncomputable def footprint_snocQuotRole
    {S₀ S₁ S₂ : RawState} {seed : SeedData S₀}
    {Keep : Occurrence → Bool} {seed' : RestrictedSeed seed Keep}
    (prev : RawOpTrace S₀ S₁)
    (nNew nQuot nEq : U32) (dNew : DeclInfo) (occNew occQuot occEq : Occurrence)
    (q : String) (qk : KQuotKind)
    (hqk : (q = "ctor" ∧ qk = .mk) ∨ (q = "lift" ∧ qk = .lift) ∨ (q = "ind" ∧ qk = .ind))
    (hndNew : dNew.params.Nodup) (hSafe : dNew.Safe) (hKind : dNew.kind = .Quot q)
    (hDeclNew : S₂.W.decl nNew = some dNew) (hResNew : S₂.resOcc nNew = some occNew)
    (hQuotRes : S₁.resOcc nQuot = some occQuot)
    (hQuotDecl : ∃ dq, S₁.W.decl nQuot = some dq ∧ dq.kind = .Quot "type" ∧ dq.Safe)
    (hQuotInstalled : S₁.quotAt nQuot occQuot nEq occEq)
    (hMkInstalled : (q = "lift" ∨ q = "ind") → ∃ nMk occMk, S₁.quotMkAt nMk occMk nQuot occQuot)
    (hFreshRole : ∀ m dm, S₁.W.decl m = some dm → dm.kind = .Quot q → False)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hMeta : S₂.eqAt = S₁.eqAt ∧ S₂.quotAt = S₁.quotAt ∧
      (∀ nMk oMk nQ oQ, S₂.quotMkAt nMk oMk nQ oQ ↔
        S₁.quotMkAt nMk oMk nQ oQ ∨ (q = "ctor" ∧ nMk = nNew ∧ oMk = occNew ∧ nQ = nQuot ∧ oQ = occQuot)))
    (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `Bool.true ≠ some nNew ∧ S₂.g.resolve `Bool.false ≠ some nNew ∧
      S₂.g.resolve `String.ofList ≠ some nNew)
    (Δ : Ctx) (hnl : NoLocals Δ) (huns : Δ.unsafe_ = false) (hΔps : Δ.params = dNew.params)
    (τ : CVal) (u : Lvl)
    (hInf : Derives S₁.W Δ (.infer .full CEnv.empty dNew.ty τ))
    (hWhnf : Derives S₁.W Δ (.whnf τ (.sort u)))
    (hHeadTy : ∀ (L₀ : LogicalWorld) (ηq : Head L₀.ζ .quot)
      (ty₀ : Expr L₀.ζ dNew.params.length 0) (lu : Level dNew.params.length),
      L₀.nodes = S₁.nodes → L₀.srcLevels = S₁.srcLevels →
      L₀.B.resolve nQuot = some occQuot →
      L₀.B.coord occQuot = some (.quotTy ηq) →
      L₀.B.resolve nEq = some occEq →
      L₀.B.coord occEq = some (.ind (L₀.E.get ηq).eqHead ⟨0, by decide⟩) →
      ((q = "lift" ∨ q = "ind") → ∀ nMk occMk, S₁.quotMkAt nMk occMk nQuot occQuot →
        L₀.B.resolve nMk = some occMk ∧ L₀.B.coord occMk = some (.quotMk ηq)) →
      ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀ →
      (L₀.E[.nil] ⊢ ty₀ : .sort lu) →
      ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dNew.params.length),
        ∃ H : HeadSpec L₀.ζ ℓ,
          quotHeadSpec L₀.E ηq qk ls = some H ∧
          (L₀.E[.nil] ⊢ H.type ≡
            ty₀{fun i : Param dNew.params.length => ls[i.val]'(by have := i.isLt; omega)} typ))
    (R : FootprintRestriction seed Keep seed' prev)
    (hClosed : PreErasureClosed (RawOpTrace.snocQuotRole prev nNew nQuot nEq dNew occNew occQuot occEq q qk hqk hndNew hSafe hKind hDeclNew hResNew hQuotRes hQuotDecl hQuotInstalled hMkInstalled hFreshRole hMono hMeta hNotRes Δ hnl huns hΔps τ u hInf hWhnf hHeadTy) Keep) :
    FootprintRestriction seed Keep seed' (RawOpTrace.snocQuotRole prev nNew nQuot nEq dNew occNew occQuot occEq q qk hqk hndNew hSafe hKind hDeclNew hResNew hQuotRes hQuotDecl hQuotInstalled hMkInstalled hFreshRole hMono hMeta hNotRes Δ hnl huns hΔps τ u hInf hWhnf hHeadTy) := by
  let L₀ := LogicalWorld.mk R.ζ R.E R.hE (seed.preSeed.trans R.pre) R.B S₁.nodes S₁.srcLevels List.nil .nil false false
  let L₀' := LogicalWorld.mk R.ζ' R.E' R.hE' (seed'.preSeed'.trans R.pre') R.B' S₁.nodes S₁.srcLevels List.nil .nil false false
  have hResSub : ∀ n occ, R.B.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => ((R.hResOcc n occ).mp h).1
  have hResSub' : ∀ n occ, R.B'.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => hResSub n occ ((R.hResKeep n occ).mp h).1
  have ⟨hFreshRes, hFreshOccRes, hFreshOcc⟩ := freshOcc_of_rawStepMono hMono hResSub R.hCoordDom rfl hResNew
  have ⟨hFreshRes', hFreshOccRes', hFreshOcc'⟩ := freshOcc_of_rawStepMono hMono hResSub' R.hCoordDom' rfl hResNew
  have hNotBool : ∀ n, n = nNew → S₂.g.resolve `Bool.true ≠ some n ∧ S₂.g.resolve `Bool.false ≠ some n := by
    intro n hn; subst hn; exact ⟨hNotRes.2.2.2.2.1, hNotRes.2.2.2.2.2.1⟩
  have hNotRes5 : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `String.ofList ≠ some nNew :=
    ⟨hNotRes.1, hNotRes.2.1, hNotRes.2.2.1, hNotRes.2.2.2.1, hNotRes.2.2.2.2.2.2⟩
  have hOldRes : ∀ n, n ≠ nNew → S₂.resOcc n = S₁.resOcc n := hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBi : Keep occNew = Keep occQuot := hClosed.2.2.1
  have hqRoleAll := @quotRole_coord_cases q qk hqk
  have hrcKindAll := @quotRole_coord_kind q qk hqk
  have hFreshRcFull := quotRole_coord_fresh R hqk hFreshRole
  have hSeedPrivOf := @quotRole_seed_private q qk occQuot hqk
  have hResOcc1Of := quotRole_resOcc R hMono hDeclNew (qk := qk) hResNew hSafe hOldRes
  have hQuotCoord1Of := quotRole_quotCoord R (occNew := occNew) hMono hDeclNew hKind hqk
  cases hk : Keep occNew with
  | false =>
    have hQEx := R.hQuotAt nQuot occQuot nEq occEq hQuotInstalled
    let ηq := Classical.choose hQEx
    have hQSpec := Classical.choose_spec hQEx
    have hQResB : R.B.resolve nQuot = some occQuot := hQSpec.1
    have hQCo : R.B.coord occQuot = some (.quotTy ηq) := hQSpec.2.1
    have hEqResB : R.B.resolve nEq = some occEq := hQSpec.2.2.1
    have hEqCo : R.B.coord occEq = some (.ind (R.E.get ηq).eqHead ⟨0, by decide⟩) := hQSpec.2.2.2
    have hMkFull : (q = "lift" ∨ q = "ind") → ∀ nMk occMk, S₁.quotMkAt nMk occMk nQuot occQuot →
        R.B.resolve nMk = some occMk ∧ R.B.coord occMk = some (.quotMk ηq) := by
      intro _ nMk occMk hmk
      obtain ⟨ηq₂, _, hco₂, hresM, hcoM⟩ := R.hQuotMkAt nMk occMk nQuot occQuot hmk
      rw [hQCo] at hco₂; cases hco₂
      exact ⟨hresM, hcoM⟩
    have hEx := closedDerives_metalean_sound (d := dNew) (hnd := hndNew) (value := none) (thm := false)
      R.hAgrees.knownMatch hnl huns hΔps hInf hWhnf (fun h => by cases h) (fun _ h => by cases h) L₀ R.hAgrees
    let lu := Classical.choose hEx
    let ty₀ := Classical.choose (Classical.choose_spec hEx)
    have hSpec := Classical.choose_spec (Classical.choose_spec hEx)
    have hSP := hSeedPrivOf R.B ηq hQCo
    let B₁ := extendBindingRoleOnly R.B S₂.g S₂.W nNew occNew (quotRole_coord qk ηq) (hFreshRcFull ηq) hSP
    have hext := bindingTableExtends_roleOnly R.B S₁.g S₂.g S₁.W S₂.W nNew occNew (quotRole_coord qk ηq)
      (hFreshRcFull ηq) hSP hFreshOcc hFreshRes R.hSupportEq hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
    have hCoExt : ∀ {o rc}, R.B.coord o = some rc → B₁.coord o = some rc := fun hco => by
      have h := hext.coord_mono _ _ hco
      rwa [show Env.Prefix.refl.sigs = Sigs.Prefix.refl from rfl, roleCoord_map_refl] at h
    have hAg₁ := agrees_snocQuotRole_world (L₀ := L₀) (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees (hqRoleAll ηq) (hrcKindAll ηq) (hFreshRcFull ηq) hSP R.hSupportEq rfl rfl hDeclNew hMono.1
      (fun n d hd hne => (hMono.2.1 n d hd).resolve_right hne) (fun _ h => h)
      hFreshRes hFreshOccRes hFreshOcc hMono rfl rfl rfl hMono.2.2.2.2.2.2.2.2.1
      hMono.2.2.2.2.2.2.2.2.2.2.2.1
      (fun op x y r hnr => nativeResult_full_step_back hMono R.hAgrees.knownMatch hNotBool hnr)
      hNotRes5
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only hMono sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      hSpec.1 hSpec.2.1 hSpec.2.2.1
      (hHeadTy L₀ ηq ty₀ lu rfl rfl hQResB hQCo hEqResB hEqCo hMkFull hSpec.1 hSpec.2.2.1)
    have hNewDrop : ∀ n, n = nNew → dropOfKeep S₂.resOcc Keep n = true := by
      intro n hn; subst hn; simp [dropOfKeep, KeepName, hResNew, hk]
    have ⟨hAg₁', hSup₁'⟩ := worldAgrees_restricted_unchanged (L₀' := L₀')
      R.hAgrees' R.hSupportEq' rfl rfl hMono hNewDrop hOldRes
    have hBMap₁ : BindingTableMap R.B' B₁ R.ι.toHeadRen :=
      ⟨R.hBMap.1,
       fun n occ rc' hres hco => let ⟨o₂, hr₂, hc₂⟩ := R.hBMap.2.1 n occ rc' hres hco
         ⟨o₂, hext.resolve_mono _ _ hr₂, hCoExt hc₂⟩,
       fun η' d' hd => R.hBMap.2.2.1 η' d' hd,
       fun sp occ rc' hsup hco => let ⟨o₂, hs₂, hc₂⟩ := R.hBMap.2.2.2 sp occ rc' hsup hco
         ⟨o₂, hext.support_mono _ _ hs₂, hCoExt hc₂⟩⟩
    have hBExtRefl' : BindingTableExtends R.B' R.B' .refl :=
      ⟨rfl, fun _ _ h => h,
       fun _ rc h => by change R.B'.coord _ = some (rc.map .refl); rw [roleCoord_map_refl]; exact h,
       fun _ _ h => h, fun _ d h => by rw [indBlockDecor_map_refl]; exact h⟩
    exact
      { ζ := R.ζ, E := R.E, hE := R.hE, pre := R.pre, B := B₁
        ζ' := R.ζ', E' := R.E', hE' := R.hE', pre' := R.pre', ι := R.ι, B' := R.B'
        hSub := R.hSub, hEmbExt := R.hEmbExt, hBMap := hBMap₁
        hAgrees := hAg₁, hAgrees' := hAg₁'
        hPropStable := R.hPropStable, hPropStable' := R.hPropStable'
        hSupportEq := rfl, hSupportEq' := hSup₁'
        hResOcc := hResOcc1Of ηq (hFreshRcFull ηq) hSP
        hResKeep := fun n occ => by
          change R.B'.resolve n = some occ ↔ (if n = nNew then some occNew else R.B.resolve n) = some occ ∧ Keep occ = true
          by_cases hn : n = nNew
          · subst hn; simp only [↓reduceIte, Option.some.injEq]
            exact ⟨(fun h => by have h1 := ((R.hResKeep n occ).mp h).1; rw [hFreshRes] at h1; cases h1),
                   (fun ⟨h, hko⟩ => by subst h; rw [hk] at hko; cases hko)⟩
          · simp only [ite_eq_right hn, R.hResKeep n occ]
        hCoordMap := fun occ rc' hco => hCoExt (R.hCoordMap occ rc' hco)
        hCoordDom := fun o rc hco => by
          change (if o = occNew then some (quotRole_coord qk ηq) else R.B.coord o) = some rc at hco
          by_cases ho : o = occNew
          · subst ho; exact ⟨nNew, by change (if nNew = nNew then some o else _) = _; simp⟩
          · simp only [ite_eq_right ho] at hco
            obtain ⟨n, hn⟩ := R.hCoordDom o rc hco; exact ⟨n, hext.resolve_mono n o hn⟩
        hCoordDom' := R.hCoordDom'
        hQuotCoord := hQuotCoord1Of ηq (hFreshRcFull ηq) hSP
        hEqAt := fun nE oE h => by
          obtain ⟨ηe, h1, h2, h3⟩ := R.hEqAt nE oE (hMeta.1 ▸ h)
          exact ⟨ηe, hext.resolve_mono _ _ h1, hCoExt h2, h3⟩
        hEqAt' := fun nE oE h hke => R.hEqAt' nE oE (hMeta.1 ▸ h) hke
        hQuotAt := fun nQ oQ nE oE h => by
          obtain ⟨η, h1, h2, h3, h4⟩ := R.hQuotAt nQ oQ nE oE (hMeta.2.1 ▸ h)
          exact ⟨η, hext.resolve_mono _ _ h1, hCoExt h2, hext.resolve_mono _ _ h3, hCoExt h4⟩
        hQuotAt' := fun nQ oQ nE oE h hkq => R.hQuotAt' nQ oQ nE oE (hMeta.2.1 ▸ h) hkq
        hQuotMkAt := fun nMk oMk nQ oQ h => by
          rcases (hMeta.2.2 nMk oMk nQ oQ).mp h with hOld | ⟨hqCtor, rfl, rfl, rfl, rfl⟩
          · obtain ⟨η, h1, h2, h3, h4⟩ := R.hQuotMkAt nMk oMk nQ oQ hOld
            exact ⟨η, hext.resolve_mono _ _ h1, hCoExt h2, hext.resolve_mono _ _ h3, hCoExt h4⟩
          · refine ⟨ηq, hext.resolve_mono _ _ hQResB, hCoExt hQCo,
              by change (if nMk = nMk then _ else _) = _; simp,
              by change (if oMk = oMk then _ else _) = _; simp [(hqRoleAll ηq).2.1 hqCtor]⟩
        hQuotMkAt' := fun nMk oMk nQ oQ h hkm => by
          rcases (hMeta.2.2 nMk oMk nQ oQ).mp h with hOld | ⟨_, rfl, rfl, rfl, rfl⟩
          · exact R.hQuotMkAt' nMk oMk nQ oQ hOld hkm
          · rw [hk] at hkm; cases hkm
        hQuotRoleAt' := fun nR oR nQ oQ qR h hkr => by
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | hOld
          · rw [hk] at hkr; cases hkr
          · exact R.hQuotRoleAt' nR oR nQ oQ qR hOld hkr
        hDecorInj := R.hDecorInj
        hEntriesCovered := R.hEntriesCovered
        hPreBody := preBody_extend R .refl .refl hext hBExtRefl' R.hSub hBMap₁ (fun η => rfl)
          hMono.2.2.2.1 hMono.2.2.2.2.1 (fun state h => h)
          (fun n d v occ hPB hres => by
            have hne : n ≠ nNew := fun eq => by
              subst eq
              have hd := traceHasPreBody_declared (tr := prev) hPB
              rw [(hMono.2.2.1 n rfl).1] at hd
              cases hd
            change (if n = nNew then some occNew else R.B.resolve n) = some occ at hres
            rw [ite_eq_right hne] at hres
            exact ⟨hPB, hres⟩) }
  | true =>
    have hSubW := rawStepMono_worldSubClosed hClosed.2.1
    have hkQ : Keep occQuot = true := hBi.symm.trans hk
    have ⟨_, hMkKeep, hTyClean, hCond⟩ := hClosed.2.2.2 hk
    have ⟨hInf', hWhnf', _⟩ := closedDeclDerives_strengthen_cond hSubW hnl (val := none)
      hTyClean (fun _ h => by cases h) hInf hWhnf (fun _ h => by cases h)
      (hCond.imp id fun ⟨h1, h2⟩ => ⟨h1, h2, fun _ h => by cases h⟩)
    have hEx' := closedDerives_metalean_sound (d := dNew) (hnd := hndNew) (value := none) (thm := false)
      R.hAgrees'.knownMatch hnl huns hΔps hInf' hWhnf' (fun h => by cases h) (fun _ h => by cases h) L₀' R.hAgrees'
    let lu := Classical.choose hEx'
    let ty₀' := Classical.choose (Classical.choose_spec hEx')
    have hSpec' := Classical.choose_spec (Classical.choose_spec hEx')
    have hQEx' := R.hQuotAt' nQuot occQuot nEq occEq hQuotInstalled hkQ
    let ηq' := Classical.choose hQEx'
    have hQSpec' := Classical.choose_spec hQEx'
    have hQResB' : R.B'.resolve nQuot = some occQuot := hQSpec'.1
    have hQCo' : R.B'.coord occQuot = some (.quotTy ηq') := hQSpec'.2.1
    have hEqResB' : R.B'.resolve nEq = some occEq := hQSpec'.2.2.1
    have hEqCo' : R.B'.coord occEq = some (.ind (R.E'.get ηq').eqHead ⟨0, by decide⟩) := hQSpec'.2.2.2
    let ηq := R.ι.toHeadRen.apply ηq'
    have hQResB : R.B.resolve nQuot = some occQuot := ((R.hResKeep nQuot occQuot).mp hQResB').1
    have hQCo : R.B.coord occQuot = some (.quotTy ηq) := R.hCoordMap occQuot (.quotTy ηq') hQCo'
    have hEqResB : R.B.resolve nEq = some occEq := ((R.hResKeep nEq occEq).mp hEqResB').1
    have hEqCo : R.B.coord occEq = some (.ind (R.E.get ηq).eqHead ⟨0, by decide⟩) := by
      have h := R.hCoordMap occEq (.ind (R.E'.get ηq').eqHead ⟨0, by decide⟩) hEqCo'
      have hEqHead : (R.E.get ηq).eqHead = R.ι.toHeadRen.apply (R.E'.get ηq').eqHead := by
        have hget := R.hSub.toEnvMap ηq'
        cases h1 : R.E'.get ηq' with
        | quot ηe' => rw [h1] at hget; simp [ηq, hget, entryMapHead, Entry.eqHead]
      simpa only [roleCoordMapHead, ← hEqHead] using h
    have hMkRest : (q = "lift" ∨ q = "ind") → ∀ nMk occMk, S₁.quotMkAt nMk occMk nQuot occQuot →
        R.B'.resolve nMk = some occMk ∧ R.B'.coord occMk = some (.quotMk ηq') := by
      intro hq nMk occMk hmk
      obtain ⟨ηq₂', _, hco₂', hresM', hcoM'⟩ :=
        R.hQuotMkAt' nMk occMk nQuot occQuot hmk (hMkKeep hq nMk occMk hmk)
      rw [hQCo'] at hco₂'; cases hco₂'
      exact ⟨hresM', hcoM'⟩
    have hMkFull : (q = "lift" ∨ q = "ind") → ∀ nMk occMk, S₁.quotMkAt nMk occMk nQuot occQuot →
        R.B.resolve nMk = some occMk ∧ R.B.coord occMk = some (.quotMk ηq) := by
      intro hq nMk occMk hmk
      obtain ⟨hresM', hcoM'⟩ := hMkRest hq nMk occMk hmk
      exact ⟨((R.hResKeep nMk occMk).mp hresM').1, R.hCoordMap occMk (.quotMk ηq') hcoM'⟩
    have hMkMap : roleCoordMapHead R.ι.toHeadRen (quotRole_coord qk ηq') = quotRole_coord qk ηq := by
      rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hFreshRc' : ∀ o, R.B'.coord o ≠ some (quotRole_coord qk ηq') := fun o hco' =>
      hFreshRcFull ηq o
        ((R.hCoordMap o (quotRole_coord qk ηq') hco').trans (congrArg some hMkMap))
    have hSP' := hSeedPrivOf R.B' ηq' hQCo'
    have hSP := hSeedPrivOf R.B ηq hQCo
    let ty₀ := ty₀'.mapHead R.ι.toHeadRen
    have htyD := exprDenotes_mapHead R.hSub.toEnvMap (MapsToHeadRen.all_right .all _) R.hBMap hSpec'.1
    have htyP := exprProjTeleOK_mapHead R.hSub.toEnvMap R.hBMap hSpec'.2.1
    have htyTy : R.E[.nil] ⊢ ty₀ : .sort lu := defeq_mapHead R.hSub.toEnvMap hSpec'.2.2.1
    have hDeclNew' : (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl nNew = some dNew := by
      simp [maskWorld, dropOfKeep, KeepName, hResNew, hk, hDeclNew]
    let W₂' := maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)
    let B₁' := extendBindingRoleOnly R.B' S₂.g W₂' nNew occNew (quotRole_coord qk ηq') hFreshRc' hSP'
    let B₁ := extendBindingRoleOnly R.B S₂.g S₂.W nNew occNew (quotRole_coord qk ηq) (hFreshRcFull ηq) hSP
    have hext' := bindingTableExtends_roleOnly R.B' S₁.g S₂.g (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep))
      W₂' nNew occNew (quotRole_coord qk ηq') hFreshRc' hSP' hFreshOcc' hFreshRes' R.hSupportEq'
      hMono.2.2.2.2.2.2.2.2.2.1 (mask_single_wMono hMono)
    have hext := bindingTableExtends_roleOnly R.B S₁.g S₂.g S₁.W S₂.W nNew occNew (quotRole_coord qk ηq)
      (hFreshRcFull ηq) hSP hFreshOcc hFreshRes R.hSupportEq hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
    have hCoExt : ∀ {o rc}, R.B.coord o = some rc → B₁.coord o = some rc := fun hco => by
      have h := hext.coord_mono _ _ hco
      rwa [show Env.Prefix.refl.sigs = Sigs.Prefix.refl from rfl, roleCoord_map_refl] at h
    have hCoExt' : ∀ {o rc'}, R.B'.coord o = some rc' → B₁'.coord o = some rc' := fun hco => by
      have h := hext'.coord_mono _ _ hco
      rwa [show Env.Prefix.refl.sigs = Sigs.Prefix.refl from rfl, roleCoord_map_refl] at h
    have hAg₁' := agrees_snocQuotRole_world (L₀ := L₀') (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees' (hqRoleAll ηq') (hrcKindAll ηq') hFreshRc' hSP' R.hSupportEq' rfl rfl hDeclNew'
      (mask_single_wMono hMono) (mask_single_wBack hMono) mask_w1Sub
      hFreshRes' hFreshOccRes' hFreshOcc' hMono rfl rfl rfl
      (genKnownMatch_maskWorld_iff.mpr hMono.2.2.2.2.2.2.2.2.1) (mask_natOpEq hMono)
      (fun op x y r hnr => nativeResult_mask_step_back hMono
        (genKnownMatch_maskWorld_iff.mp R.hAgrees'.knownMatch) hNotBool hnr)
      hNotRes5
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only_mask hMono hOldRes sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      hSpec'.1 hSpec'.2.1 hSpec'.2.2.1
      (hHeadTy L₀' ηq' ty₀' lu rfl rfl hQResB' hQCo' hEqResB' hEqCo' hMkRest hSpec'.1 hSpec'.2.2.1)
    have hAg₁ := agrees_snocQuotRole_world (L₀ := L₀) (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees (hqRoleAll ηq) (hrcKindAll ηq) (hFreshRcFull ηq) hSP R.hSupportEq rfl rfl hDeclNew hMono.1
      (fun n d hd hne => (hMono.2.1 n d hd).resolve_right hne) (fun _ h => h)
      hFreshRes hFreshOccRes hFreshOcc hMono rfl rfl rfl hMono.2.2.2.2.2.2.2.2.1
      hMono.2.2.2.2.2.2.2.2.2.2.2.1
      (fun op x y r hnr => nativeResult_full_step_back hMono R.hAgrees.knownMatch hNotBool hnr)
      hNotRes5
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only hMono sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      htyD htyP htyTy (hHeadTy L₀ ηq ty₀ lu rfl rfl hQResB hQCo hEqResB hEqCo hMkFull htyD htyTy)
    have hResMap₁ : ∀ n occ, B₁'.resolve n = some occ → B₁.resolve n = some occ := by
      intro n occ h
      change (if n = nNew then some occNew else R.B'.resolve n) = some occ at h
      change (if n = nNew then some occNew else R.B.resolve n) = some occ
      by_cases hn : n = nNew
      · simpa [hn] using h
      · simp only [ite_eq_right hn] at h ⊢; exact ((R.hResKeep n occ).mp h).1
    have hCoordMap₁ : ∀ occ rc', B₁'.coord occ = some rc' →
        B₁.coord occ = some (roleCoordMapHead R.ι.toHeadRen rc') := by
      intro occ rc' h
      change (if occ = occNew then some (quotRole_coord qk ηq') else R.B'.coord occ) = some rc' at h
      change (if occ = occNew then some (quotRole_coord qk ηq) else R.B.coord occ) = _
      by_cases ho : occ = occNew
      · simp only [ho, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; exact hMkMap.symm
      · simp only [ite_eq_right ho] at h ⊢; exact R.hCoordMap occ rc' h
    have hBMap₁ : BindingTableMap B₁' B₁ R.ι.toHeadRen :=
      ⟨R.hBMap.1,
       fun n occ rc' hres hco => ⟨occ, hResMap₁ n occ hres, hCoordMap₁ occ rc' hco⟩,
       fun η' d' hd => R.hBMap.2.2.1 η' d' hd,
       fun sp occ rc' hsup hco => ⟨occ, supportOf_map_mask hResMap₁ sp occ hsup, hCoordMap₁ occ rc' hco⟩⟩
    exact
      { ζ := R.ζ, E := R.E, hE := R.hE, pre := R.pre, B := B₁
        ζ' := R.ζ', E' := R.E', hE' := R.hE', pre' := R.pre', ι := R.ι, B' := B₁'
        hSub := R.hSub, hEmbExt := R.hEmbExt, hBMap := hBMap₁
        hAgrees := hAg₁, hAgrees' := hAg₁'
        hPropStable := R.hPropStable, hPropStable' := R.hPropStable'
        hSupportEq := rfl, hSupportEq' := rfl
        hResOcc := hResOcc1Of ηq (hFreshRcFull ηq) hSP
        hResKeep := fun n occ => by
          change (if n = nNew then some occNew else R.B'.resolve n) = some occ ↔
            (if n = nNew then some occNew else R.B.resolve n) = some occ ∧ Keep occ = true
          by_cases hn : n = nNew
          · subst hn; simp only [↓reduceIte, Option.some.injEq]
            exact ⟨fun h => ⟨h, h ▸ hk⟩, fun ⟨h, _⟩ => h⟩
          · simp only [ite_eq_right hn, R.hResKeep n occ]
        hCoordMap := hCoordMap₁
        hCoordDom := fun o rc hco => by
          change (if o = occNew then some (quotRole_coord qk ηq) else R.B.coord o) = some rc at hco
          by_cases ho : o = occNew
          · subst ho; exact ⟨nNew, by change (if nNew = nNew then some o else _) = _; simp⟩
          · simp only [ite_eq_right ho] at hco
            obtain ⟨n, hn⟩ := R.hCoordDom o rc hco; exact ⟨n, hext.resolve_mono n o hn⟩
        hCoordDom' := fun o rc' hco => by
          change (if o = occNew then some (quotRole_coord qk ηq') else R.B'.coord o) = some rc' at hco
          by_cases ho : o = occNew
          · subst ho; exact ⟨nNew, by change (if nNew = nNew then some o else _) = _; simp⟩
          · simp only [ite_eq_right ho] at hco
            obtain ⟨n, hn⟩ := R.hCoordDom' o rc' hco; exact ⟨n, hext'.resolve_mono n o hn⟩
        hQuotCoord := hQuotCoord1Of ηq (hFreshRcFull ηq) hSP
        hEqAt := fun nE oE h => by
          obtain ⟨ηe, h1, h2, h3⟩ := R.hEqAt nE oE (hMeta.1 ▸ h)
          exact ⟨ηe, hext.resolve_mono _ _ h1, hCoExt h2, h3⟩
        hEqAt' := fun nE oE h hke => by
          obtain ⟨ηe', h1, h2, h3⟩ := R.hEqAt' nE oE (hMeta.1 ▸ h) hke
          exact ⟨ηe', hext'.resolve_mono _ _ h1, hCoExt' h2, h3⟩
        hQuotAt := fun nQ oQ nE oE h => by
          obtain ⟨η, h1, h2, h3, h4⟩ := R.hQuotAt nQ oQ nE oE (hMeta.2.1 ▸ h)
          exact ⟨η, hext.resolve_mono _ _ h1, hCoExt h2, hext.resolve_mono _ _ h3, hCoExt h4⟩
        hQuotAt' := fun nQ oQ nE oE h hkq => by
          obtain ⟨η', h1, h2, h3, h4⟩ := R.hQuotAt' nQ oQ nE oE (hMeta.2.1 ▸ h) hkq
          exact ⟨η', hext'.resolve_mono _ _ h1, hCoExt' h2, hext'.resolve_mono _ _ h3, hCoExt' h4⟩
        hQuotMkAt := fun nMk oMk nQ oQ h => by
          rcases (hMeta.2.2 nMk oMk nQ oQ).mp h with hOld | ⟨hqCtor, rfl, rfl, rfl, rfl⟩
          · obtain ⟨η, h1, h2, h3, h4⟩ := R.hQuotMkAt nMk oMk nQ oQ hOld
            exact ⟨η, hext.resolve_mono _ _ h1, hCoExt h2, hext.resolve_mono _ _ h3, hCoExt h4⟩
          · refine ⟨ηq, hext.resolve_mono _ _ hQResB, hCoExt hQCo,
              by change (if nMk = nMk then _ else _) = _; simp,
              by change (if oMk = oMk then _ else _) = _; simp [(hqRoleAll ηq).2.1 hqCtor]⟩
        hQuotMkAt' := fun nMk oMk nQ oQ h hkm => by
          rcases (hMeta.2.2 nMk oMk nQ oQ).mp h with hOld | ⟨hqCtor, rfl, rfl, rfl, rfl⟩
          · obtain ⟨η', h1, h2, h3, h4⟩ := R.hQuotMkAt' nMk oMk nQ oQ hOld hkm
            exact ⟨η', hext'.resolve_mono _ _ h1, hCoExt' h2, hext'.resolve_mono _ _ h3, hCoExt' h4⟩
          · refine ⟨ηq', hext'.resolve_mono _ _ hQResB', hCoExt' hQCo',
              by change (if nMk = nMk then _ else _) = _; simp,
              by change (if oMk = oMk then _ else _) = _; simp [(hqRoleAll ηq').2.1 hqCtor]⟩
        hQuotRoleAt' := fun nR oR nQ oQ qR h hkr => by
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | hOld
          · refine ⟨ηq', hext'.resolve_mono _ _ hQResB', hCoExt' hQCo',
              by change (if nR = nR then _ else _) = _; simp, ?_⟩
            rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact .inl ⟨rfl, by change (if oR = oR then _ else _) = _; simp only [↓reduceIte, quotRole_coord]⟩
            · exact .inr (.inl ⟨rfl, by change (if oR = oR then _ else _) = _; simp only [↓reduceIte, quotRole_coord]⟩)
            · exact .inr (.inr ⟨rfl, by change (if oR = oR then _ else _) = _; simp only [↓reduceIte, quotRole_coord]⟩)
          · obtain ⟨η', h1, h2, h3, h4⟩ := R.hQuotRoleAt' nR oR nQ oQ qR hOld hkr
            refine ⟨η', hext'.resolve_mono _ _ h1, hCoExt' h2, hext'.resolve_mono _ _ h3, ?_⟩
            rcases h4 with ⟨hq, hco⟩ | ⟨hq, hco⟩ | ⟨hq, hco⟩
            · exact .inl ⟨hq, hCoExt' hco⟩
            · exact .inr (.inl ⟨hq, hCoExt' hco⟩)
            · exact .inr (.inr ⟨hq, hCoExt' hco⟩)
        hDecorInj := R.hDecorInj
        hEntriesCovered := fun η' => by
          rcases R.hEntriesCovered η' with hseed | ⟨n, occ, rc', hres, hko, hco, hpos⟩
          · exact .inl hseed
          · exact .inr ⟨n, occ, rc', hext'.resolve_mono n occ hres, hko, hCoExt' hco, hpos⟩
        hPreBody := preBody_extend R .refl .refl hext hext' R.hSub hBMap₁ (fun η => rfl)
          hMono.2.2.2.1 hMono.2.2.2.2.1 (fun state h => h)
          (fun n d v occ hPB hres => by
            have hne : n ≠ nNew := fun eq => by
              subst eq
              have hd := traceHasPreBody_declared (tr := prev) hPB
              rw [(hMono.2.2.1 n rfl).1] at hd
              cases hd
            change (if n = nNew then some occNew else R.B.resolve n) = some occ at hres
            rw [ite_eq_right hne] at hres
            exact ⟨hPB, hres⟩) }

private noncomputable def footprint_snocAxiom
    {S₀ S₁ S₂ : RawState} {seed : SeedData S₀}
    {Keep : Occurrence → Bool} {seed' : RestrictedSeed seed Keep}
    (prev : RawOpTrace S₀ S₁)
    (nNew : U32) (dNew : DeclInfo) (occNew : Occurrence)
    (hndNew : dNew.params.Nodup) (hSafe : dNew.Safe) (hKind : dNew.kind = .Axiom)
    (hDeclNew : S₂.W.decl nNew = some dNew) (hResNew : S₂.resOcc nNew = some occNew)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hMeta : RawMetaPreserved S₁ S₂)
    (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `Bool.true ≠ some nNew ∧ S₂.g.resolve `Bool.false ≠ some nNew ∧
      S₂.g.resolve `String.ofList ≠ some nNew)
    (Δ : Ctx) (hnl : NoLocals Δ) (huns : Δ.unsafe_ = false) (hΔps : Δ.params = dNew.params)
    (τ : CVal) (u : Lvl)
    (hInf : Derives S₁.W Δ (.infer .full CEnv.empty dNew.ty τ))
    (hWhnf : Derives S₁.W Δ (.whnf τ (.sort u)))
    (R : FootprintRestriction seed Keep seed' prev)
    (hClosed : PreErasureClosed (RawOpTrace.snocAxiom prev nNew dNew occNew hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes Δ hnl huns hΔps τ u hInf hWhnf) Keep) :
    FootprintRestriction seed Keep seed' (RawOpTrace.snocAxiom prev nNew dNew occNew hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes Δ hnl huns hΔps τ u hInf hWhnf) := by
  let L₀ := LogicalWorld.mk R.ζ R.E R.hE (seed.preSeed.trans R.pre) R.B S₁.nodes S₁.srcLevels List.nil .nil false false
  let L₀' := LogicalWorld.mk R.ζ' R.E' R.hE' (seed'.preSeed'.trans R.pre') R.B' S₁.nodes S₁.srcLevels List.nil .nil false false
  have hResSub : ∀ n occ, R.B.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => ((R.hResOcc n occ).mp h).1
  have hResSub' : ∀ n occ, R.B'.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => hResSub n occ ((R.hResKeep n occ).mp h).1
  have ⟨hFreshRes, hFreshOccRes, hFreshOcc⟩ := freshOcc_of_rawStepMono hMono hResSub R.hCoordDom rfl hResNew
  have ⟨hFreshRes', hFreshOccRes', hFreshOcc'⟩ := freshOcc_of_rawStepMono hMono hResSub' R.hCoordDom' rfl hResNew
  have hNotBool : ∀ n, n = nNew → S₂.g.resolve `Bool.true ≠ some n ∧ S₂.g.resolve `Bool.false ≠ some n := by
    intro n hn; subst hn; exact ⟨hNotRes.2.2.2.2.1, hNotRes.2.2.2.2.2.1⟩
  have hNotRes5 : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `String.ofList ≠ some nNew :=
    ⟨hNotRes.1, hNotRes.2.1, hNotRes.2.2.1, hNotRes.2.2.2.1, hNotRes.2.2.2.2.2.2⟩
  cases hk : Keep occNew with
  | false =>
    have hEx := closedDerives_metalean_sound (d := dNew) (hnd := hndNew) (value := none) (thm := false)
      R.hAgrees.knownMatch hnl huns hΔps hInf hWhnf (fun h => by cases h) (fun _ h => by cases h) L₀ R.hAgrees
    let lu := Classical.choose hEx
    let ty₀ := Classical.choose (Classical.choose_spec hEx)
    have hSpec := Classical.choose_spec (Classical.choose_spec hEx)
    have hext := bindingTableExtends_snocSingle R.B (.axiom ty₀) S₁.g S₂.g S₁.W S₂.W
      nNew occNew (.const .axiom dNew.params.length .here) rfl hFreshOcc hFreshRes R.hSupportEq
      hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
    have hAg₁ := agrees_snocAxiom_world (L₀ := L₀) (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees R.hPropStable R.hSupportEq rfl rfl hDeclNew hMono.1
      (fun n d hd hne => (hMono.2.1 n d hd).resolve_right hne) (fun _ h => h)
      hFreshRes hFreshOccRes hFreshOcc hMono rfl rfl rfl hMono.2.2.2.2.2.2.2.2.1
      hMono.2.2.2.2.2.2.2.2.2.2.2.1
      (fun op x y r hnr => nativeResult_full_step_back hMono R.hAgrees.knownMatch hNotBool hnr)
      hNotRes5
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only hMono sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      hSpec.1 hSpec.2.1 hSpec.2.2.1
    exact step_snocSingle_drop R (.axiom ty₀) (.snoc R.hE (.axiom ⟨lu, hSpec.2.2.1⟩))
      (fun _ h => by cases h) nNew dNew occNew hSafe hDeclNew hResNew hk hMono
      (.const .axiom dNew.params.length .here) rfl
      (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
      hAg₁ hMeta.1 hMeta.2.2
      (lift_quotAt_snoc hext hMeta.2.1 R.hQuotAt)
      (fun nQ oQ nE oE h hkq => R.hQuotAt' nQ oQ nE oE (hMeta.2.1 ▸ h) hkq)
      (fun _ _ _ h => .inr h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
  | true =>
    have hSubW := rawStepMono_worldSubClosed hClosed.2.1
    have ⟨hTyClean, hCond⟩ := hClosed.2.2 hk
    have ⟨hInf', hWhnf', _⟩ := closedDeclDerives_strengthen_cond hSubW hnl (val := none)
      hTyClean (fun _ h => by cases h) hInf hWhnf (fun _ h => by cases h)
      (hCond.imp id fun ⟨h1, h2⟩ => ⟨h1, h2, fun _ h => by cases h⟩)
    have hEx' := closedDerives_metalean_sound (d := dNew) (hnd := hndNew) (value := none) (thm := false)
      R.hAgrees'.knownMatch hnl huns hΔps hInf' hWhnf' (fun h => by cases h) (fun _ h => by cases h) L₀' R.hAgrees'
    let lu := Classical.choose hEx'
    let ty₀' := Classical.choose (Classical.choose_spec hEx')
    have hSpec' := Classical.choose_spec (Classical.choose_spec hEx')
    let ty₀ := ty₀'.mapHead R.ι.toHeadRen
    have htyD : ExprDenotes R.E .all R.B S₁.nodes S₁.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀ :=
      exprDenotes_mapHead R.hSub.toEnvMap (MapsToHeadRen.all_right .all _) R.hBMap hSpec'.1
    have htyP : ExprProjTeleOK R.E R.B S₁.nodes dNew.ty ty₀ :=
      exprProjTeleOK_mapHead R.hSub.toEnvMap R.hBMap hSpec'.2.1
    have htyTy : R.E[.nil] ⊢ ty₀ : .sort lu := defeq_mapHead R.hSub.toEnvMap hSpec'.2.2.1
    have hOldRes : ∀ n, n ≠ nNew → S₂.resOcc n = S₁.resOcc n := hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hDeclNew' : (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl nNew = some dNew := by
      simp [maskWorld, dropOfKeep, KeepName, hResNew, hk, hDeclNew]
    have hext := bindingTableExtends_snocSingle R.B (.axiom ty₀) S₁.g S₂.g S₁.W S₂.W
      nNew occNew (.const .axiom dNew.params.length .here) rfl hFreshOcc hFreshRes R.hSupportEq
      hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
    have hext' := bindingTableExtends_snocSingle R.B' (.axiom ty₀') S₁.g S₂.g
      (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)) (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep))
      nNew occNew (.const .axiom dNew.params.length .here) rfl hFreshOcc' hFreshRes' R.hSupportEq'
      hMono.2.2.2.2.2.2.2.2.2.1 (mask_single_wMono hMono)
    have hAg₁' := agrees_snocAxiom_world (L₀ := L₀') (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees' R.hPropStable' R.hSupportEq' rfl rfl hDeclNew'
      (mask_single_wMono hMono) (mask_single_wBack hMono) mask_w1Sub
      hFreshRes' hFreshOccRes' hFreshOcc' hMono rfl rfl rfl
      (genKnownMatch_maskWorld_iff.mpr hMono.2.2.2.2.2.2.2.2.1)
      (mask_natOpEq hMono)
      (fun op x y r hnr => nativeResult_mask_step_back hMono
        (genKnownMatch_maskWorld_iff.mp R.hAgrees'.knownMatch) hNotBool hnr)
      hNotRes5
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only_mask hMono hOldRes sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      hSpec'.1 hSpec'.2.1 hSpec'.2.2.1
    have hAg₁ := agrees_snocAxiom_world (L₀ := L₀) (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees R.hPropStable R.hSupportEq rfl rfl hDeclNew hMono.1
      (fun n d hd hne => (hMono.2.1 n d hd).resolve_right hne) (fun _ h => h)
      hFreshRes hFreshOccRes hFreshOcc hMono rfl rfl rfl hMono.2.2.2.2.2.2.2.2.1
      hMono.2.2.2.2.2.2.2.2.2.2.2.1
      (fun op x y r hnr => nativeResult_full_step_back hMono R.hAgrees.knownMatch hNotBool hnr)
      hNotRes5
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only hMono sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      htyD htyP htyTy
    exact step_snocSingle_keep R (.axiom ty₀') (.snoc R.hE' (.axiom ⟨lu, hSpec'.2.2.1⟩))
      (.snoc R.hE (.axiom ⟨lu, htyTy⟩)) (fun _ h => by cases h)
      nNew dNew occNew hSafe hDeclNew hResNew hk hMono
      (.const .axiom dNew.params.length .here) (.const .axiom dNew.params.length .here)
      rfl rfl rfl
      (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
      hAg₁' hAg₁ hMeta.1 hMeta.2.2
      (lift_quotAt_snoc hext hMeta.2.1 R.hQuotAt)
      (lift_quotAt_snoc_keep hext' hMeta.2.1 R.hQuotAt')
      (fun n d val h => .inr ⟨(fun hEq => by
        subst hEq
        have hd := traceHasPreBody_declared (tr := prev) h
        rw [(hMono.2.2.1 n rfl).1] at hd; cases hd), h⟩)
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)

private noncomputable def footprint_snocOpaque
    {S₀ S₁ S₂ : RawState} {seed : SeedData S₀}
    {Keep : Occurrence → Bool} {seed' : RestrictedSeed seed Keep}
    (prev : RawOpTrace S₀ S₁)
    (nNew : U32) (dNew : DeclInfo) (occNew : Occurrence)
    (val : U32) (thm : Bool)
    (hndNew : dNew.params.Nodup) (hSafe : dNew.Safe) (hKind : dNew.kind = .Opaque)
    (hDeclNew : S₂.W.decl nNew = some dNew) (hResNew : S₂.resOcc nNew = some occNew)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hMeta : RawMetaPreserved S₁ S₂)
    (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `Bool.true ≠ some nNew ∧ S₂.g.resolve `Bool.false ≠ some nNew ∧
      S₂.g.resolve `String.ofList ≠ some nNew)
    (Δ : Ctx) (hnl : NoLocals Δ) (huns : Δ.unsafe_ = false) (hΔps : Δ.params = dNew.params)
    (τ : CVal) (u : Lvl)
    (hInf : Derives S₁.W Δ (.infer .full CEnv.empty dNew.ty τ))
    (hWhnf : Derives S₁.W Δ (.whnf τ (.sort u)))
    (hthm : thm = true → u = .zero)
    (hCheck : Derives S₁.W Δ (.checkValue true CEnv.empty val dNew.ty))
    (R : FootprintRestriction seed Keep seed' prev)
    (hClosed : PreErasureClosed (RawOpTrace.snocOpaque prev nNew dNew occNew val thm hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes Δ hnl huns hΔps τ u hInf hWhnf hthm hCheck) Keep) :
    FootprintRestriction seed Keep seed' (RawOpTrace.snocOpaque prev nNew dNew occNew val thm hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes Δ hnl huns hΔps τ u hInf hWhnf hthm hCheck) := by
  let L₀ := LogicalWorld.mk R.ζ R.E R.hE (seed.preSeed.trans R.pre) R.B S₁.nodes S₁.srcLevels List.nil .nil false false
  let L₀' := LogicalWorld.mk R.ζ' R.E' R.hE' (seed'.preSeed'.trans R.pre') R.B' S₁.nodes S₁.srcLevels List.nil .nil false false
  have hResSub : ∀ n occ, R.B.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => ((R.hResOcc n occ).mp h).1
  have hResSub' : ∀ n occ, R.B'.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => hResSub n occ ((R.hResKeep n occ).mp h).1
  have ⟨hFreshRes, hFreshOccRes, hFreshOcc⟩ := freshOcc_of_rawStepMono hMono hResSub R.hCoordDom rfl hResNew
  have ⟨hFreshRes', hFreshOccRes', hFreshOcc'⟩ := freshOcc_of_rawStepMono hMono hResSub' R.hCoordDom' rfl hResNew
  have hNotBool : ∀ n, n = nNew → S₂.g.resolve `Bool.true ≠ some n ∧ S₂.g.resolve `Bool.false ≠ some n := by
    intro n hn; subst hn; exact ⟨hNotRes.2.2.2.2.1, hNotRes.2.2.2.2.2.1⟩
  have hNotRes5 : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `String.ofList ≠ some nNew :=
    ⟨hNotRes.1, hNotRes.2.1, hNotRes.2.2.1, hNotRes.2.2.2.1, hNotRes.2.2.2.2.2.2⟩
  cases hk : Keep occNew with
  | false =>
    have hEx := closedDerives_metalean_sound (d := dNew) (hnd := hndNew) (value := some val) (thm := thm)
      R.hAgrees.knownMatch hnl huns hΔps hInf hWhnf hthm (fun v hv => by cases hv; exact hCheck) L₀ R.hAgrees
    let lu := Classical.choose hEx
    let ty₀ := Classical.choose (Classical.choose_spec hEx)
    have hSpec := Classical.choose_spec (Classical.choose_spec hEx)
    have hVEx := hSpec.2.2.2.2.2 val rfl
    let v₀ := Classical.choose hVEx
    have hVSpec := Classical.choose_spec hVEx
    have hext := bindingTableExtends_snocSingle R.B (.opaque ty₀) S₁.g S₂.g S₁.W S₂.W
      nNew occNew (.const .opaque dNew.params.length .here) rfl hFreshOcc hFreshRes R.hSupportEq
      hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
    have hAg₁ := agrees_snocOpaque_world (L₀ := L₀) (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees R.hPropStable R.hSupportEq rfl rfl hDeclNew hMono.1
      (fun n d hd hne => (hMono.2.1 n d hd).resolve_right hne) (fun _ h => h)
      hFreshRes hFreshOccRes hFreshOcc hMono rfl rfl rfl hMono.2.2.2.2.2.2.2.2.1
      hMono.2.2.2.2.2.2.2.2.2.2.2.1
      (fun op x y r hnr => nativeResult_full_step_back hMono R.hAgrees.knownMatch hNotBool hnr)
      hNotRes5
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only hMono sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      hSpec.1 hSpec.2.1 hSpec.2.2.1 hVSpec.2.2.1
    exact step_snocSingle_drop R (.opaque ty₀) (.snoc R.hE (.opaque hVSpec.2.2.1 ⟨lu, hSpec.2.2.1⟩))
      (fun _ h => by cases h) nNew dNew occNew hSafe hDeclNew hResNew hk hMono
      (.const .opaque dNew.params.length .here) rfl
      (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
      hAg₁ hMeta.1 hMeta.2.2
      (lift_quotAt_snoc hext hMeta.2.1 R.hQuotAt)
      (fun nQ oQ nE oE h hkq => R.hQuotAt' nQ oQ nE oE (hMeta.2.1 ▸ h) hkq)
      (fun n d v h => by rcases h with ⟨rfl, rfl, rfl⟩ | h'; exact .inl ⟨rfl, rfl⟩; exact .inr h')
      (fun _ _ _ _ h => .inr h) (fun _ _ _ _ _ h => h)
  | true =>
    have hSubW := rawStepMono_worldSubClosed hClosed.2.1
    have ⟨hTyClean, hValClean, hCond⟩ := hClosed.2.2 hk
    have ⟨hInf', hWhnf', hCheck'⟩ := closedDeclDerives_strengthen_cond hSubW hnl (val := some val)
      hTyClean (fun v hv => by cases hv; exact hValClean) hInf hWhnf (fun v hv => by cases hv; exact hCheck)
      (hCond.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun v hv => by cases hv; exact h3⟩)
    have hEx' := closedDerives_metalean_sound (d := dNew) (hnd := hndNew) (value := some val) (thm := thm)
      R.hAgrees'.knownMatch hnl huns hΔps hInf' hWhnf' hthm hCheck' L₀' R.hAgrees'
    let lu := Classical.choose hEx'
    let ty₀' := Classical.choose (Classical.choose_spec hEx')
    have hSpec' := Classical.choose_spec (Classical.choose_spec hEx')
    have hVEx' := hSpec'.2.2.2.2.2 val rfl
    let v₀' := Classical.choose hVEx'
    have hVSpec' := Classical.choose_spec hVEx'
    let ty₀ := ty₀'.mapHead R.ι.toHeadRen
    let v₀ := v₀'.mapHead R.ι.toHeadRen
    have htyD := exprDenotes_mapHead R.hSub.toEnvMap (MapsToHeadRen.all_right .all _) R.hBMap hSpec'.1
    have htyP := exprProjTeleOK_mapHead R.hSub.toEnvMap R.hBMap hSpec'.2.1
    have htyTy : R.E[.nil] ⊢ ty₀ : .sort lu := defeq_mapHead R.hSub.toEnvMap hSpec'.2.2.1
    have hvTy : R.E[.nil] ⊢ v₀ : ty₀ := defeq_mapHead R.hSub.toEnvMap hVSpec'.2.2.1
    have hOldRes : ∀ n, n ≠ nNew → S₂.resOcc n = S₁.resOcc n := hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hDeclNew' : (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl nNew = some dNew := by
      simp [maskWorld, dropOfKeep, KeepName, hResNew, hk, hDeclNew]
    have hext := bindingTableExtends_snocSingle R.B (.opaque ty₀) S₁.g S₂.g S₁.W S₂.W
      nNew occNew (.const .opaque dNew.params.length .here) rfl hFreshOcc hFreshRes R.hSupportEq
      hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
    have hext' := bindingTableExtends_snocSingle R.B' (.opaque ty₀') S₁.g S₂.g
      (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)) (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep))
      nNew occNew (.const .opaque dNew.params.length .here) rfl hFreshOcc' hFreshRes' R.hSupportEq'
      hMono.2.2.2.2.2.2.2.2.2.1 (mask_single_wMono hMono)
    have hAg₁' := agrees_snocOpaque_world (L₀ := L₀') (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees' R.hPropStable' R.hSupportEq' rfl rfl hDeclNew'
      (mask_single_wMono hMono) (mask_single_wBack hMono) mask_w1Sub
      hFreshRes' hFreshOccRes' hFreshOcc' hMono rfl rfl rfl
      (genKnownMatch_maskWorld_iff.mpr hMono.2.2.2.2.2.2.2.2.1) (mask_natOpEq hMono)
      (fun op x y r hnr => nativeResult_mask_step_back hMono
        (genKnownMatch_maskWorld_iff.mp R.hAgrees'.knownMatch) hNotBool hnr)
      hNotRes5
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only_mask hMono hOldRes sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      hSpec'.1 hSpec'.2.1 hSpec'.2.2.1 hVSpec'.2.2.1
    have hAg₁ := agrees_snocOpaque_world (L₀ := L₀) (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees R.hPropStable R.hSupportEq rfl rfl hDeclNew hMono.1
      (fun n d hd hne => (hMono.2.1 n d hd).resolve_right hne) (fun _ h => h)
      hFreshRes hFreshOccRes hFreshOcc hMono rfl rfl rfl hMono.2.2.2.2.2.2.2.2.1
      hMono.2.2.2.2.2.2.2.2.2.2.2.1
      (fun op x y r hnr => nativeResult_full_step_back hMono R.hAgrees.knownMatch hNotBool hnr)
      hNotRes5
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only hMono sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      htyD htyP htyTy hvTy
    exact step_snocSingle_keep R (.opaque ty₀') (.snoc R.hE' (.opaque hVSpec'.2.2.1 ⟨lu, hSpec'.2.2.1⟩))
      (.snoc R.hE (.opaque hvTy ⟨lu, htyTy⟩)) (fun _ h => by cases h)
      nNew dNew occNew hSafe hDeclNew hResNew hk hMono
      (.const .opaque dNew.params.length .here) (.const .opaque dNew.params.length .here)
      rfl rfl rfl
      (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
      hAg₁' hAg₁ hMeta.1 hMeta.2.2
      (lift_quotAt_snoc hext hMeta.2.1 R.hQuotAt)
      (lift_quotAt_snoc_keep hext' hMeta.2.1 R.hQuotAt')
      (fun n d v h => by
        rcases h with ⟨rfl, rfl, rfl⟩ | h'
        · exact .inl ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩, hndNew, lu, ty₀', v₀', hSpec'.1, hVSpec'.1, hSpec'.2.2.1, hVSpec'.2.2.1,
            .inl ⟨hKind, .here, rfl, rfl⟩⟩
        · exact .inr ⟨(fun hEq => by
            subst hEq; have hd := traceHasPreBody_declared (tr := prev) h'
            rw [(hMono.2.2.1 n rfl).1] at hd; cases hd), h'⟩)
      (fun _ _ _ _ h => .inr h) (fun _ _ _ _ _ h => h)

private noncomputable def footprint_snocQuotTy
    {S₀ S₁ S₂ : RawState} {seed : SeedData S₀}
    {Keep : Occurrence → Bool} {seed' : RestrictedSeed seed Keep}
    (prev : RawOpTrace S₀ S₁)
    (nNew nEq : U32) (dNew : DeclInfo) (occNew occEq : Occurrence)
    (hndNew : dNew.params.Nodup) (hSafe : dNew.Safe) (hKind : dNew.kind = .Quot "type")
    (hDeclNew : S₂.W.decl nNew = some dNew) (hResNew : S₂.resOcc nNew = some occNew)
    (hEqRes : S₁.resOcc nEq = some occEq)
    (hEqDecl : ∃ deq, S₁.W.decl nEq = some deq ∧ deq.Safe)
    (hEqInstalled : S₁.eqAt nEq occEq)
    (hMono : RawStepMono S₁ S₂ (· = nNew))
    (hMeta : S₂.eqAt = S₁.eqAt ∧ S₂.quotMkAt = S₁.quotMkAt ∧
      ∀ nQ oQ nE oE, S₂.quotAt nQ oQ nE oE ↔
        S₁.quotAt nQ oQ nE oE ∨ (nQ = nNew ∧ oQ = occNew ∧ nE = nEq ∧ oE = occEq))
    (hNotRes : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `Bool.true ≠ some nNew ∧ S₂.g.resolve `Bool.false ≠ some nNew ∧
      S₂.g.resolve `String.ofList ≠ some nNew)
    (Δ : Ctx) (hnl : NoLocals Δ) (huns : Δ.unsafe_ = false) (hΔps : Δ.params = dNew.params)
    (τ : CVal) (u : Lvl)
    (hInf : Derives S₁.W Δ (.infer .full CEnv.empty dNew.ty τ))
    (hWhnf : Derives S₁.W Δ (.whnf τ (.sort u)))
    (hHeadTy : ∀ (L₀ : LogicalWorld) (ηeq : Head L₀.ζ (.inductive Eq.sig)),
      L₀.nodes = S₁.nodes → L₀.srcLevels = S₁.srcLevels →
      L₀.B.resolve nEq = some occEq →
      L₀.B.coord occEq = some (.ind ηeq ⟨0, by decide⟩) →
      (L₀.E.get ηeq).block = Eq.block →
      ∀ (ty₀ : Expr L₀.ζ dNew.params.length 0) (lu : Level dNew.params.length),
      ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels dNew.params hndNew .nil (fun _ => none) dNew.ty ty₀ →
      (L₀.E[.nil] ⊢ ty₀ : .sort lu) →
      ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dNew.params.length),
        ∃ H : HeadSpec (L₀.ζ.snoc .quot) ℓ,
          quotHeadSpec (L₀.E.snoc (.quot ηeq)) .here .type ls = some H ∧
          ((L₀.E.snoc (.quot ηeq))[.nil] ⊢ H.type ≡
            (ty₀.map (.step .refl)){fun i : Param dNew.params.length => ls[i.val]'(by have := i.isLt; omega)} typ))
    (R : FootprintRestriction seed Keep seed' prev)
    (hClosed : PreErasureClosed (RawOpTrace.snocQuotTy prev nNew nEq dNew occNew occEq hndNew hSafe hKind hDeclNew hResNew hEqRes hEqDecl hEqInstalled hMono hMeta hNotRes Δ hnl huns hΔps τ u hInf hWhnf hHeadTy) Keep) :
    FootprintRestriction seed Keep seed' (RawOpTrace.snocQuotTy prev nNew nEq dNew occNew occEq hndNew hSafe hKind hDeclNew hResNew hEqRes hEqDecl hEqInstalled hMono hMeta hNotRes Δ hnl huns hΔps τ u hInf hWhnf hHeadTy) := by
  let L₀ := LogicalWorld.mk R.ζ R.E R.hE (seed.preSeed.trans R.pre) R.B S₁.nodes S₁.srcLevels List.nil .nil false false
  let L₀' := LogicalWorld.mk R.ζ' R.E' R.hE' (seed'.preSeed'.trans R.pre') R.B' S₁.nodes S₁.srcLevels List.nil .nil false false
  have hResSub : ∀ n occ, R.B.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => ((R.hResOcc n occ).mp h).1
  have hResSub' : ∀ n occ, R.B'.resolve n = some occ → S₁.resOcc n = some occ :=
    fun n occ h => hResSub n occ ((R.hResKeep n occ).mp h).1
  have ⟨hFreshRes, hFreshOccRes, hFreshOcc⟩ := freshOcc_of_rawStepMono hMono hResSub R.hCoordDom rfl hResNew
  have ⟨hFreshRes', hFreshOccRes', hFreshOcc'⟩ := freshOcc_of_rawStepMono hMono hResSub' R.hCoordDom' rfl hResNew
  have hNotBool : ∀ n, n = nNew → S₂.g.resolve `Bool.true ≠ some n ∧ S₂.g.resolve `Bool.false ≠ some n := by
    intro n hn; subst hn; exact ⟨hNotRes.2.2.2.2.1, hNotRes.2.2.2.2.2.1⟩
  have hNotRes5 : S₂.g.resolve `Nat ≠ some nNew ∧ S₂.g.resolve `Nat.zero ≠ some nNew ∧
      S₂.g.resolve `Nat.succ ≠ some nNew ∧ S₂.g.resolve `Bool ≠ some nNew ∧
      S₂.g.resolve `String.ofList ≠ some nNew :=
    ⟨hNotRes.1, hNotRes.2.1, hNotRes.2.2.1, hNotRes.2.2.2.1, hNotRes.2.2.2.2.2.2⟩
  cases hk : Keep occNew with
  | false =>
    have hEx := closedDerives_metalean_sound (d := dNew) (hnd := hndNew) (value := none) (thm := false)
      R.hAgrees.knownMatch hnl huns hΔps hInf hWhnf (fun h => by cases h) (fun _ h => by cases h) L₀ R.hAgrees
    let lu := Classical.choose hEx
    let ty₀ := Classical.choose (Classical.choose_spec hEx)
    have hSpec := Classical.choose_spec (Classical.choose_spec hEx)
    have hEqEx := R.hEqAt nEq occEq hEqInstalled
    let ηeq := Classical.choose hEqEx
    have hEqSpec := Classical.choose_spec hEqEx
    have hext := bindingTableExtends_snocSingle R.B (.quot ηeq) S₁.g S₂.g S₁.W S₂.W
      nNew occNew (.quotTy .here) rfl hFreshOcc hFreshRes R.hSupportEq
      hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
    have hAg₁ := agrees_snocQuotTy_world (L₀ := L₀) (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees hEqSpec.2.2 R.hPropStable R.hSupportEq rfl rfl hDeclNew hMono.1
      (fun n d hd hne => (hMono.2.1 n d hd).resolve_right hne) (fun _ h => h)
      hFreshRes hFreshOccRes hFreshOcc hMono rfl rfl rfl hMono.2.2.2.2.2.2.2.2.1
      hMono.2.2.2.2.2.2.2.2.2.2.2.1
      (fun op x y r hnr => nativeResult_full_step_back hMono R.hAgrees.knownMatch hNotBool hnr)
      hNotRes5
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only hMono sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      hSpec.1 hSpec.2.1 hSpec.2.2.1
      (hHeadTy L₀ ηeq rfl rfl hEqSpec.1 hEqSpec.2.1 hEqSpec.2.2 ty₀ lu hSpec.1 hSpec.2.2.1)
    exact step_snocSingle_drop R (.quot ηeq) (.snoc R.hE (.quot hEqSpec.2.2))
      (fun _ h => by cases h) nNew dNew occNew hSafe hDeclNew hResNew hk hMono
      (.quotTy .here) rfl
      (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
      hAg₁ hMeta.1 hMeta.2.1
      (fun nQ oQ nE oE h => by
        rcases (hMeta.2.2 nQ oQ nE oE).mp h with hOld | ⟨rfl, rfl, rfl, rfl⟩
        · exact lift_quotAt_snoc hext (S₁ := S₁) (S₂ := S₁) rfl R.hQuotAt nQ oQ nE oE hOld
        · refine ⟨.here, by change (if nQ = nQ then _ else _) = _; simp,
            by change (if oQ = oQ then _ else _) = _; simp,
            hext.resolve_mono _ _ hEqSpec.1, hext.coord_mono _ _ hEqSpec.2.1⟩)
      (fun nQ oQ nE oE h hkq => by
        rcases (hMeta.2.2 nQ oQ nE oE).mp h with hOld | ⟨rfl, rfl, rfl, rfl⟩
        · exact R.hQuotAt' nQ oQ nE oE hOld hkq
        · rw [hk] at hkq; cases hkq)
      (fun _ _ _ h => .inr h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
  | true =>
    have hSubW := rawStepMono_worldSubClosed hClosed.2.1
    have ⟨hkEq, hTyClean, hCond⟩ := hClosed.2.2 hk
    have ⟨hInf', hWhnf', _⟩ := closedDeclDerives_strengthen_cond hSubW hnl (val := none)
      hTyClean (fun _ h => by cases h) hInf hWhnf (fun _ h => by cases h)
      (hCond.imp id fun ⟨h1, h2⟩ => ⟨h1, h2, fun _ h => by cases h⟩)
    have hEx' := closedDerives_metalean_sound (d := dNew) (hnd := hndNew) (value := none) (thm := false)
      R.hAgrees'.knownMatch hnl huns hΔps hInf' hWhnf' (fun h => by cases h) (fun _ h => by cases h) L₀' R.hAgrees'
    let lu := Classical.choose hEx'
    let ty₀' := Classical.choose (Classical.choose_spec hEx')
    have hSpec' := Classical.choose_spec (Classical.choose_spec hEx')
    have hEqEx' := R.hEqAt' nEq occEq hEqInstalled hkEq
    let ηeq' := Classical.choose hEqEx'
    have hEqSpec' := Classical.choose_spec hEqEx'
    let ηeq := R.ι.toHeadRen.apply ηeq'
    have hEqResB : R.B.resolve nEq = some occEq := ((R.hResKeep nEq occEq).mp hEqSpec'.1).1
    have hEqCo : R.B.coord occEq = some (.ind ηeq ⟨0, by decide⟩) :=
      R.hCoordMap occEq (.ind ηeq' ⟨0, by decide⟩) hEqSpec'.2.1
    have hEqBlk : (R.E.get ηeq).block = Eq.block := by
      rw [EnvMap.get_block R.hSub.toEnvMap, hEqSpec'.2.2, eq_block_mapHead]
    let ty₀ := ty₀'.mapHead R.ι.toHeadRen
    have htyD := exprDenotes_mapHead R.hSub.toEnvMap (MapsToHeadRen.all_right .all _) R.hBMap hSpec'.1
    have htyP := exprProjTeleOK_mapHead R.hSub.toEnvMap R.hBMap hSpec'.2.1
    have htyTy : R.E[.nil] ⊢ ty₀ : .sort lu := defeq_mapHead R.hSub.toEnvMap hSpec'.2.2.1
    have hOldRes : ∀ n, n ≠ nNew → S₂.resOcc n = S₁.resOcc n := hMono.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hDeclNew' : (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep)).decl nNew = some dNew := by
      simp [maskWorld, dropOfKeep, KeepName, hResNew, hk, hDeclNew]
    have hext := bindingTableExtends_snocSingle R.B (.quot ηeq) S₁.g S₂.g S₁.W S₂.W
      nNew occNew (.quotTy .here) rfl hFreshOcc hFreshRes R.hSupportEq
      hMono.2.2.2.2.2.2.2.2.2.1 hMono.1
    have hext' := bindingTableExtends_snocSingle R.B' (.quot ηeq') S₁.g S₂.g
      (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)) (maskWorld S₂.W (dropOfKeep S₂.resOcc Keep))
      nNew occNew (.quotTy .here) rfl hFreshOcc' hFreshRes' R.hSupportEq'
      hMono.2.2.2.2.2.2.2.2.2.1 (mask_single_wMono hMono)
    have hAg₁' := agrees_snocQuotTy_world (L₀ := L₀') (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees' hEqSpec'.2.2 R.hPropStable' R.hSupportEq' rfl rfl hDeclNew'
      (mask_single_wMono hMono) (mask_single_wBack hMono) mask_w1Sub
      hFreshRes' hFreshOccRes' hFreshOcc' hMono rfl rfl rfl
      (genKnownMatch_maskWorld_iff.mpr hMono.2.2.2.2.2.2.2.2.1) (mask_natOpEq hMono)
      (fun op x y r hnr => nativeResult_mask_step_back hMono
        (genKnownMatch_maskWorld_iff.mp R.hAgrees'.knownMatch) hNotBool hnr)
      hNotRes5
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only_mask hMono hOldRes sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      hSpec'.1 hSpec'.2.1 hSpec'.2.2.1
      (hHeadTy L₀' ηeq' rfl rfl hEqSpec'.1 hEqSpec'.2.1 hEqSpec'.2.2 ty₀' lu hSpec'.1 hSpec'.2.2.1)
    have hAg₁ := agrees_snocQuotTy_world (L₀ := L₀) (hndNew := hndNew) (hSafe := hSafe) (hKind := hKind)
      R.hAgrees hEqBlk R.hPropStable R.hSupportEq rfl rfl hDeclNew hMono.1
      (fun n d hd hne => (hMono.2.1 n d hd).resolve_right hne) (fun _ h => h)
      hFreshRes hFreshOccRes hFreshOcc hMono rfl rfl rfl hMono.2.2.2.2.2.2.2.2.1
      hMono.2.2.2.2.2.2.2.2.2.2.2.1
      (fun op x y r hnr => nativeResult_full_step_back hMono R.hAgrees.knownMatch hNotBool hnr)
      hNotRes5
      (fun sp n d hg hd hs hnot => reservedBuiltins_old_only hMono sp (fun m hm => hm ▸ hnot) n d hg hd hs)
      htyD htyP htyTy (hHeadTy L₀ ηeq rfl rfl hEqResB hEqCo hEqBlk ty₀ lu htyD htyTy)
    exact step_snocSingle_keep R (.quot ηeq') (.snoc R.hE' (.quot hEqSpec'.2.2))
      (.snoc R.hE (.quot hEqBlk)) (fun _ h => by cases h)
      nNew dNew occNew hSafe hDeclNew hResNew hk hMono
      (.quotTy .here) (.quotTy .here) rfl rfl rfl
      (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
      hAg₁' hAg₁ hMeta.1 hMeta.2.1
      (fun nQ oQ nE oE h => by
        rcases (hMeta.2.2 nQ oQ nE oE).mp h with hOld | ⟨rfl, rfl, rfl, rfl⟩
        · exact lift_quotAt_snoc hext (S₁ := S₁) (S₂ := S₁) rfl R.hQuotAt nQ oQ nE oE hOld
        · refine ⟨.here, by change (if nQ = nQ then _ else _) = _; simp,
            by change (if oQ = oQ then _ else _) = _; simp,
            hext.resolve_mono _ _ hEqResB, hext.coord_mono _ _ hEqCo⟩)
      (fun nQ oQ nE oE h hkq => by
        rcases (hMeta.2.2 nQ oQ nE oE).mp h with hOld | ⟨rfl, rfl, rfl, rfl⟩
        · exact lift_quotAt_snoc_keep hext' (S₁ := S₁) (S₂ := S₁) rfl R.hQuotAt' nQ oQ nE oE hOld hkq
        · refine ⟨.here, by change (if nQ = nQ then _ else _) = _; simp,
            by change (if oQ = oQ then _ else _) = _; simp,
            hext'.resolve_mono _ _ hEqSpec'.1, hext'.coord_mono _ _ hEqSpec'.2.1⟩)
      (fun n d v h => .inr ⟨(fun hEq => by
        subst hEq; have hd := traceHasPreBody_declared (tr := prev) h
        rw [(hMono.2.2.1 n rfl).1] at hd; cases hd), h⟩)
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)

/-- **Theorem II.A (Structural Footprint Restriction).**
Jointly constructs the full logical world `(ζ, E, pre, B)` and restricted logical world
`(ζ', E', pre', ι, B')` from an unfiltered operational trace `tr : RawOpTrace S₀ S₁`,
occurrence-indexed `Keep : Occurrence → Bool`, restricted seed `seed'`, and
`hClosed : PreErasureClosed tr Keep`:
- Kept steps are read in `E'` FIRST (using `closedDeclDerives_strengthen_cond` and
  `stage1_strengthen_infer_full_cond` on `maskWorld S₁.W S_drop`, with inductive blocks built
  via `hFormerDerives`/`openCerts`/`hBuild`) and pushed forward syntactically via `mapHead`
  along `EnvSub.toEnvMap` to form `E`, satisfying `EnvSub.keep` literally.
- Dropped steps (`Keep occ = false`) and flagged steps run only on `E`, extending `ι` with
  `SigsEmb.skip` (or keeping `E'`, `E`, `ι` unchanged for role-only `Quot` and flagged steps).
- Preserves `EnvWF E'`, `EnvWF E`, `EnvSub E' E ι`, exact forward & reverse coverage of `Keep`
  on both `B'` and `E'` entries above `seed'.E₀'`, and pre-erasure body transport. -/
noncomputable def footprint_structural_restriction
    {S₀ S₁ : RawState} {seed : SeedData S₀}
    (tr : RawOpTrace S₀ S₁)
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed seed Keep)
    (hClosed : PreErasureClosed tr Keep) :
    FootprintRestriction seed Keep seed' tr := by
  induction tr with
  | nil =>
    exact
      { ζ := seed.ζ₀
        E := seed.E₀
        hE := seed.hE₀
        pre := .refl
        B := seed.B₀
        ζ' := seed'.ζ₀'
        E' := seed'.E₀'
        hE' := seed'.hE₀'
        pre' := .refl
        ι := seed'.ι₀
        B' := seed'.B₀'
        hSub := seed'.hSub₀
        hEmbExt := fun _ => rfl
        hBMap := seed'.hBMap₀
        hAgrees := seed.hAgrees
        hAgrees' := seed'.hAgrees'
        hPropStable := seed.hPropStable
        hPropStable' := seed'.hPropStable'
        hSupportEq := seed.hSupportEq
        hSupportEq' := seed'.hSupportEq'
        hResOcc := seed.hResOcc
        hResKeep := seed'.hResKeep
        hCoordMap := seed'.hCoordMap
        hCoordDom := seed.hCoordDom
        hCoordDom' := seed'.hCoordDom'
        hQuotCoord := seed.hQuotCoord
        hEqAt := seed.hEqAt
        hEqAt' := seed'.hEqAt'
        hQuotAt := seed.hQuotAt
        hQuotAt' := seed'.hQuotAt'
        hQuotMkAt := seed.hQuotMkAt
        hQuotMkAt' := seed'.hQuotMkAt'
        hQuotRoleAt' := fun _ _ _ _ _ h _ => h.elim
        hDecorInj := seed'.hDecorInj
        hEntriesCovered := fun η' => .inl ⟨η', rfl⟩
        hPreBody := fun _ _ _ h => h.elim }
  | @snocFlagged S₁ S₂ prev newNames hFlagged hNoNewRes hMono hMeta ih =>
    dsimp only [PreErasureClosed] at hClosed
    let R := ih hClosed
    have hNewDrop : ∀ n, newNames n → dropOfKeep S₂.resOcc Keep n = true := by
      intro n hn
      simp [dropOfKeep, KeepName, hNoNewRes n, (hMono.2.2.1 n hn).2]
    have hOldRes : ∀ n, ¬ newNames n → S₂.resOcc n = S₁.resOcc n := fun n _ => hNoNewRes n
    have ⟨hAgrees₁, hSup₁⟩ :=
      worldAgrees_full_unchanged (L₀ := LogicalWorld.mk R.ζ R.E R.hE
        (seed.preSeed.trans R.pre) R.B S₁.nodes S₁.srcLevels List.nil .nil false false)
        R.hAgrees R.hSupportEq rfl rfl hMono hFlagged
    have ⟨hAgrees₁', hSup₁'⟩ :=
      worldAgrees_restricted_unchanged (L₀' := LogicalWorld.mk R.ζ' R.E' R.hE'
        (seed'.preSeed'.trans R.pre') R.B' S₁.nodes S₁.srcLevels List.nil .nil false false)
        R.hAgrees' R.hSupportEq' rfl rfl hMono hNewDrop hOldRes
    have hResOcc₁ : ∀ n occ, R.B.resolve n = some occ ↔
        S₂.resOcc n = some occ ∧ ∃ d, S₂.W.decl n = some d ∧ d.Safe := by
      intro n occ
      rw [R.hResOcc n occ, hNoNewRes n]
      constructor
      · rintro ⟨hro, d, hd1, hs⟩; exact ⟨hro, d, hMono.1 n d hd1, hs⟩
      · rintro ⟨hro, d, hd2, hs⟩
        rcases hMono.2.1 n d hd2 with hd1 | hnew
        · exact ⟨hro, d, hd1, hs⟩
        · exact (hFlagged n d hnew hd2 hs).elim
    have hBExtRefl' : BindingTableExtends R.B' R.B' .refl :=
      ⟨rfl, fun _ _ h => h,
       fun _ rc h => by change R.B'.coord _ = some (rc.map .refl); rw [roleCoord_map_refl]; exact h,
       fun _ _ h => h, fun _ d h => by rw [indBlockDecor_map_refl]; exact h⟩
    exact
      { ζ := R.ζ, E := R.E, hE := R.hE, pre := R.pre, B := R.B
        ζ' := R.ζ', E' := R.E', hE' := R.hE', pre' := R.pre', ι := R.ι, B' := R.B'
        hSub := R.hSub, hEmbExt := R.hEmbExt, hBMap := R.hBMap
        hAgrees := hAgrees₁, hAgrees' := hAgrees₁'
        hPropStable := R.hPropStable, hPropStable' := R.hPropStable'
        hSupportEq := hSup₁, hSupportEq' := hSup₁'
        hResOcc := hResOcc₁, hResKeep := R.hResKeep
        hCoordMap := R.hCoordMap, hCoordDom := R.hCoordDom, hCoordDom' := R.hCoordDom'
        hQuotCoord := fun o η =>
          ⟨fun h => let ⟨m, dm, hd, hk⟩ := (R.hQuotCoord o η).1 h; ⟨m, dm, hMono.1 m dm hd, hk⟩,
           fun h => let ⟨m, dm, hd, hk⟩ := (R.hQuotCoord o η).2.1 h; ⟨m, dm, hMono.1 m dm hd, hk⟩,
           fun h => let ⟨m, dm, hd, hk⟩ := (R.hQuotCoord o η).2.2 h; ⟨m, dm, hMono.1 m dm hd, hk⟩⟩
        hEqAt := fun nEq oEq h => R.hEqAt nEq oEq (hMeta.1 ▸ h)
        hEqAt' := fun nEq oEq h hk => R.hEqAt' nEq oEq (hMeta.1 ▸ h) hk
        hQuotAt := fun nQ oQ nE oE h => R.hQuotAt nQ oQ nE oE (hMeta.2.1 ▸ h)
        hQuotAt' := fun nQ oQ nE oE h hk => R.hQuotAt' nQ oQ nE oE (hMeta.2.1 ▸ h) hk
        hQuotMkAt := fun nM oM nQ oQ h => R.hQuotMkAt nM oM nQ oQ (hMeta.2.2 ▸ h)
        hQuotMkAt' := fun nM oM nQ oQ h hk => R.hQuotMkAt' nM oM nQ oQ (hMeta.2.2 ▸ h) hk
        hQuotRoleAt' := fun nR oR nQ oQ qR h hkr => R.hQuotRoleAt' nR oR nQ oQ qR h hkr
        hDecorInj := R.hDecorInj, hEntriesCovered := R.hEntriesCovered
        hPreBody := fun n d val hPB occ hres hk => by
          have hBExtRefl : BindingTableExtends R.B R.B .refl :=
            ⟨rfl, fun _ _ h => h,
             fun _ rc h => by change R.B.coord _ = some (rc.map .refl); rw [roleCoord_map_refl]; exact h,
             fun _ _ h => h, fun _ d h => by rw [indBlockDecor_map_refl]; exact h⟩
          obtain ⟨hnd, u, T', v', hdenT', hdenV', hTy', hV', _, _, _, hCoord', hPred⟩ :=
            R.hPreBody n d val hPB occ hres hk
          have ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
            lift_preBody_step .refl hBExtRefl' R.hSub R.hBMap
              hMono.2.2.2.1 hMono.2.2.2.2.1 hdenT' hdenV' hTy' hV'
          simp only [Env.Prefix.sigs, expr_map_refl] at h1 h2 h3 h4 h5 h6 h7
          refine ⟨hnd, u, T', v', h1, h2, h3, h4, h5, h6, h7, hCoord', ?_⟩
          rw [show T' = T'.map Env.Prefix.refl.sigs by simp [Env.Prefix.sigs, expr_map_refl],
            show v' = v'.map Env.Prefix.refl.sigs by simp [Env.Prefix.sigs, expr_map_refl]]
          exact preBodyAtPred_lift (ι₁ := R.ι) .refl .refl hBExtRefl hBExtRefl'
            (fun _ => rfl) hMono.2.2.2.1 hMono.2.2.2.2.1 (fun _ h => h) hPred }
  | @snocAxiom S₁ S₂ prev nNew dNew occNew hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes
      Δ hnl huns hΔps τ u hInf hWhnf ih =>
    exact footprint_snocAxiom prev nNew dNew occNew hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes Δ hnl
        huns hΔps τ u hInf hWhnf (ih hClosed.1) hClosed
  | @snocOpaque S₁ S₂ prev nNew dNew occNew val thm hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes
      Δ hnl huns hΔps τ u hInf hWhnf hthm hCheck ih =>
    exact footprint_snocOpaque prev nNew dNew occNew val thm hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes
        Δ hnl huns hΔps τ u hInf hWhnf hthm hCheck (ih hClosed.1) hClosed
  | @snocDef S₁ S₂ prev nNew dNew occNew val hints hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes
      Δ hnl huns hΔps τ u hInf hWhnf hCheck hStrOfList hNatAuth ih =>
    exact footprint_snocDef prev nNew dNew occNew val hints hndNew hSafe hKind hDeclNew hResNew hMono hMeta hNotRes Δ
        hnl huns hΔps τ u hInf hWhnf hCheck hStrOfList hNatAuth (ih hClosed.1) hClosed
  | @snocQuotTy S₁ S₂ prev nNew nEq dNew occNew occEq hndNew hSafe hKind hDeclNew hResNew hEqRes hEqDecl
      hEqInstalled hMono hMeta hNotRes Δ hnl huns hΔps τ u hInf hWhnf hHeadTy ih =>
    exact footprint_snocQuotTy prev nNew nEq dNew occNew occEq hndNew hSafe hKind hDeclNew hResNew hEqRes hEqDecl
        hEqInstalled hMono hMeta hNotRes Δ hnl huns hΔps τ u hInf hWhnf hHeadTy (ih hClosed.1) hClosed
  | @snocQuotRole S₁ S₂ prev nNew nQuot nEq dNew occNew occQuot occEq q qk hqk hndNew hSafe hKind
      hDeclNew hResNew hQuotRes hQuotDecl hQuotInstalled hMkInstalled hFreshRole hMono hMeta hNotRes
      Δ hnl huns hΔps τ u hInf hWhnf hHeadTy ih =>
    exact footprint_snocQuotRole prev nNew nQuot nEq dNew occNew occQuot occEq q qk hqk hndNew hSafe hKind hDeclNew
        hResNew hQuotRes hQuotDecl hQuotInstalled hMkInstalled hFreshRole hMono hMeta hNotRes Δ hnl huns hΔps τ u
        hInf hWhnf hHeadTy (ih hClosed.1) hClosed
  | @snocInductive S₁ S₂ prev ι rows hNonEmpty hNamesNodup hOccsNodup hRolesNodup hRowsSafe
      hCtorKind hNotDef hNotStrOfList hBoolBeforeNatCmp hMono eqRow hMeta
      hFormerDerives openCerts hBuild ih =>
    exact step_snocInductive prev (ih hClosed.1) ι rows hNonEmpty hNamesNodup hOccsNodup hRolesNodup hRowsSafe
      hCtorKind hNotDef hNotStrOfList hBoolBeforeNatCmp hMono eqRow hMeta
      hFormerDerives openCerts hBuild hClosed

/-! ### 7. Direct Corollaries of Theorem II.A (Exact Coverage & Target/Body Transport) -/


/-- **Target entry, transported type, arbitrary-reading `Defeq` comparison, and pre-erasure body
transport (both final-world and declaring-predecessor)** for every kept safe declaration `th` in `tr`. -/
theorem footprint_target_entry_and_body {S₀ S₁ : RawState} {seed : SeedData S₀}
    (tr : RawOpTrace S₀ S₁) (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed seed Keep) (hClosed : PreErasureClosed tr Keep)
    (th : U32) (d : DeclInfo) (occ : Occurrence)
    (hDecl : S₁.W.decl th = some d)
    (hRes : (footprint_structural_restriction tr Keep seed' hClosed).B.resolve th = some occ)
    (hKeep : Keep occ = true) :
    let R := footprint_structural_restriction tr Keep seed' hClosed
    ∃ (rc' : RoleCoord (ζ := R.ζ')) (rc : RoleCoord (ζ := R.ζ))
      (hnd : d.params.Nodup) (u : Level d.params.length)
      (T' e_th' : Expr R.ζ' d.params.length 0),
      R.B'.resolve th = some occ ∧
      R.B'.coord occ = some rc' ∧ R.B.coord occ = some rc ∧
      roleCoordMapHead R.ι.toHeadRen rc' = rc ∧
      ExprDenotes R.E' .all R.B' S₁.nodes S₁.srcLevels d.params hnd .nil (fun _ => none) d.ty T' ∧
      ExprDenotes R.E .all R.B S₁.nodes S₁.srcLevels d.params hnd .nil (fun _ => none) d.ty
        (T'.mapHead R.ι.toHeadRen) ∧
      (R.E'[.nil] ⊢ T' : .sort u) ∧
      (∀ T_alt : Expr R.ζ d.params.length 0,
        ExprDenotes R.E .all R.B S₁.nodes S₁.srcLevels d.params hnd .nil (fun _ => none) d.ty T_alt →
        R.E[.nil] ⊢ T'.mapHead R.ι.toHeadRen ≡ T_alt : .sort u) ∧
      denoteCoord R.E' R.B' rc' (List.ofFn Level.param) = some e_th' ∧
      (R.E'[.nil] ⊢ e_th' : T') ∧
      (∀ val, TraceHasPreBody tr th d val →
        ∃ (hnd₂ : d.params.Nodup) (u₂ : Level d.params.length)
          (T₂' v' : Expr R.ζ' d.params.length 0),
          ExprDenotes R.E' .all R.B' S₁.nodes S₁.srcLevels d.params hnd₂ .nil (fun _ => none) d.ty T₂' ∧
          ExprDenotes R.E' .all R.B' S₁.nodes S₁.srcLevels d.params hnd₂ .nil (fun _ => none) val v' ∧
          (R.E'[.nil] ⊢ T₂' : .sort u₂) ∧
          (R.E'[.nil] ⊢ v' : T₂') ∧
          (R.E'[.nil] ⊢ T₂' ≡ T' : .sort u) ∧
          (R.E'[.nil] ⊢ e_th' : T₂') ∧
          ExprDenotes R.E .all R.B S₁.nodes S₁.srcLevels d.params hnd₂ .nil (fun _ => none) val
            (v'.mapHead R.ι.toHeadRen) ∧
          (R.E[.nil] ⊢ v'.mapHead R.ι.toHeadRen : T₂'.mapHead R.ι.toHeadRen) ∧
          (∀ v_alt : Expr R.ζ d.params.length 0,
            ExprDenotes R.E .all R.B S₁.nodes S₁.srcLevels d.params hnd₂ .nil (fun _ => none) val v_alt →
            R.E[.nil] ⊢ v'.mapHead R.ι.toHeadRen ≡ v_alt : T₂'.mapHead R.ι.toHeadRen) ∧
          ((d.kind = .Opaque ∧ ∃ η' : Head R.ζ' (.const .opaque d.params.length),
              rc' = .const .opaque d.params.length η' ∧ R.E'.get η' = .opaque T₂') ∨
           ((∃ hints, d.kind = .Definition val hints) ∧ ∃ η' : Head R.ζ' (.const .def d.params.length),
              rc' = .const .def d.params.length η' ∧ R.E'.get η' = .def T₂' v')) ∧
          PreBodyAtPred tr R.ι R.B R.B' th d val hnd₂ u₂ T₂' v') := by
  intro R
  have hres' : R.B'.resolve th = some occ := (R.hResKeep th occ).mpr ⟨hRes, hKeep⟩
  have hro : S₁.resOcc th = some occ := ((R.hResOcc th occ).mp hRes).1
  have hd' : (maskWorld S₁.W (dropOfKeep S₁.resOcc Keep)).decl th = some d := by
    simp [maskWorld, dropOfKeep, KeepName, hro, hKeep, hDecl]
  obtain ⟨rc', hnd, T', u, hco', hdenT', _, hTy', hdenC', _⟩ := R.hAgrees'.declSound th d occ hd' hres'
  have hco : R.B.coord occ = some (roleCoordMapHead R.ι.toHeadRen rc') := R.hCoordMap occ rc' hco'
  have hlen : (List.ofFn (Level.param : Param d.params.length → Level d.params.length)).length = d.params.length :=
    List.length_ofFn
  obtain ⟨e_th', hdt', heTy'⟩ := hdenC' (List.ofFn Level.param) hlen
  have hInstId : T'{fun i : Param d.params.length =>
      (List.ofFn (Level.param : Param d.params.length → Level d.params.length))[i.val]'(by rw [hlen]; exact i.isLt)} = T' := by
    have hf : (fun i : Param d.params.length => (List.ofFn (Level.param : Param d.params.length → Level d.params.length))[i.val]'(by rw [hlen]; exact i.isLt)) = Level.param := by
      funext i; simp
    rw [hf, Expr.instL_param]
  rw [hInstId] at heTy'
  have hdenT_full := exprDenotes_mapHead R.hSub.toEnvMap (MapsToHeadRen.all_right .all _) R.hBMap hdenT'
  have hTy_full : R.E[.nil] ⊢ T'.mapHead R.ι.toHeadRen : .sort u := defeq_mapHead R.hSub.toEnvMap hTy'
  refine ⟨rc', roleCoordMapHead R.ι.toHeadRen rc', hnd, u, T', e_th',
    hres', hco', hco, rfl, hdenT', hdenT_full, hTy',
    fun T_alt hAlt => exprDenotes_unique_defeq_closed R.hE hdenT_full hAlt hTy_full,
    hdt', heTy', fun val hPB => ?_⟩
  obtain ⟨hnd₂, u₂, T₂', v', h1, h2, h3, h4, _, h6, h7, hEntryEq, hPred⟩ :=
    R.hPreBody th d val hPB occ hRes hKeep
  have hT2EqT : R.E'[.nil] ⊢ T₂' ≡ T' : .sort u :=
    (exprDenotes_unique_defeq_closed R.hE' hdenT' h1 hTy').symm
  have heTy2' : R.E'[.nil] ⊢ e_th' : T₂' := Defeq.defeqDF (Defeq.symm hT2EqT) heTy'
  have hEntry' :
      (d.kind = .Opaque ∧ ∃ η' : Head R.ζ' (.const .opaque d.params.length),
        rc' = .const .opaque d.params.length η' ∧ R.E'.get η' = .opaque T₂') ∨
      ((∃ hints, d.kind = .Definition val hints) ∧ ∃ η' : Head R.ζ' (.const .def d.params.length),
        rc' = .const .def d.params.length η' ∧ R.E'.get η' = .def T₂' v') := by
    rcases hEntryEq with ⟨hknd, η', hcoPB', hget⟩ | ⟨hknd, η', hcoPB', hget⟩
    · exact .inl ⟨hknd, η', by rw [hco'] at hcoPB'; cases hcoPB'; rfl, hget⟩
    · exact .inr ⟨hknd, η', by rw [hco'] at hcoPB'; cases hcoPB'; rfl, hget⟩
  exact ⟨hnd₂, u₂, T₂', v', h1, h2, h3, h4, hT2EqT, heTy2', h6, h7,
    fun v_alt hAlt => exprDenotes_unique_defeq_closed R.hE h6 hAlt h7, hEntry', hPred⟩

end MainRestriction


end Layered.Check

