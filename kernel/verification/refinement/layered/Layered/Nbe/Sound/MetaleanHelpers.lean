import Layered.Nbe.Sound.PreLemmas
import Metalean.Metatheory.SubjectReduction
import Metalean.Metatheory.Injectivity
import Metalean.Metatheory.Conversion
import Metalean.Typing.Inversion
import Metalean.Typing.InstLevel
import Metalean.Typing.TypeEq
import Metalean.Semantics.Inversion
import Metalean.Semantics.Interpretation
import Metalean.Semantics.Domain.Decoder.Stages

/-!
# Shared Metalean & Logical-World Helpers

Shared lemmas over `WorldAgreesC`, `Below`, `LvlDenotes`, `CEnvRepOn`, `RepC`, `ExprDenotes`,
and `Metalean.Defeq` / `TypeEq` used by the per-rule soundness proofs.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)
open Leap.SessionTheory (CtxEquiv SubstEquiv)

namespace Layered.Nbe

/-! ### 1. `WorldAgreesC` Monotonicity and `NoLocals` -/

theorem WorldAgreesC.mono {W : World} {g : GenContextC} {K₁ K₂ : Std.U32 → Prop} {L : LogicalWorld}
    (hsub : ∀ c, K₁ c → CFootprint W g K₂ c) (h : WorldAgreesC W g K₂ L) :
    WorldAgreesC W g K₁ L where
  declSound := h.declSound
  resolveSafe := h.resolveSafe
  resolvesSafeFoot := fun n d hfoot hd hs => h.resolvesSafeFoot n d (hfoot.mono hsub) hd hs
  spellingsAgree := h.spellingsAgree
  knownMatch := h.knownMatch
  nodesAgree := h.nodesAgree
  nodesAgreeInv := h.nodesAgreeInv
  ctorCoordKind := h.ctorCoordKind
  srcLevelsAgree := h.srcLevelsAgree
  levelsAgree := h.levelsAgree
  reservedBuiltins := h.reservedBuiltins
  nativeSound := h.nativeSound
  propProjMotiveOK := h.propProjMotiveOK

theorem WorldAgreesC.of_sub {W : World} {g : GenContextC} {K₁ K₂ : Std.U32 → Prop} {L : LogicalWorld}
    (hsub : ∀ c, K₁ c → K₂ c) (h : WorldAgreesC W g K₂ L) :
    WorldAgreesC W g K₁ L :=
  h.mono (fun _ hk => .ofKey (hsub _ hk))

/-- Change `L.ps` (and `L.unsafe_`, `L.partial_`) preserving `WorldAgreesC` (`M4`). -/
def LogicalWorld.withPs (L : LogicalWorld) (ps' : List Std.U32) (hnd' : ps'.Nodup)
    (u' p' : Bool) : LogicalWorld where
  ζ := L.ζ
  E := L.E
  hE := L.hE
  pre := L.pre
  B := L.B
  nodes := L.nodes
  srcLevels := L.srcLevels
  ps := ps'
  hnodup := hnd'
  unsafe_ := u'
  partial_ := p'

theorem WorldAgreesC.withPs {W : World} {g : GenContextC} {K : Std.U32 → Prop} {L : LogicalWorld}
    (h : WorldAgreesC W g K L) (ps' : List Std.U32) (hnd' : ps'.Nodup) (u' p' : Bool) :
    WorldAgreesC W g K (L.withPs ps' hnd' u' p') where
  declSound := h.declSound
  resolveSafe := h.resolveSafe
  resolvesSafeFoot := h.resolvesSafeFoot
  spellingsAgree := h.spellingsAgree
  knownMatch := h.knownMatch
  nodesAgree := h.nodesAgree
  nodesAgreeInv := h.nodesAgreeInv
  ctorCoordKind := h.ctorCoordKind
  srcLevelsAgree := h.srcLevelsAgree
  levelsAgree := h.levelsAgree
  reservedBuiltins := h.reservedBuiltins
  nativeSound := h.nativeSound
  propProjMotiveOK := h.propProjMotiveOK

/-- Every `LogicalWorld` embeds the canonical `PUnit` seed block via `L.pre`. -/
theorem LogicalWorld.punitBlock (L : LogicalWorld) :
    (L.E.get (Head.here.map L.pre.sigs)).block = Metalean.Checker.Value.PUnit.block := by
  have hget := Env.get_map L.pre (Head.here : Head Metalean.Checker.Value.punitSigs
    (.inductive Metalean.Checker.Value.PUnit.sig))
  have h1 : (L.E.get (Head.here.map L.pre.sigs)).block =
      (Metalean.Checker.Value.punitEnv.get Head.here).block.map L.pre.sigs := by
    cases he : Metalean.Checker.Value.punitEnv.get Head.here
    rw [he] at hget
    exact congrArg Entry.block hget
  rw [h1]
  have hp : (Metalean.Checker.Value.punitEnv.get Head.here).block =
      Metalean.Checker.Value.PUnit.block := by
    simp only [Metalean.Checker.Value.punitEnv, Env.get, Entry.map, Entry.block, Inductive.map,
      Metalean.Checker.Value.PUnit.block]
    congr 1
    · funext s₀ c₀
      cases s₀ with | mk sv hs => cases c₀ with | mk cv hc =>
      have : sv = 0 := by omega
      have : cv = 0 := by omega
      subst_vars
      simp only [Metalean.Checker.Value.PUnit.ctorDecl, Ctor.map]
      congr 1 <;> (funext f; exact f.elim0)
    · funext a; exact a.elim0
  rw [hp]
  simp only [Inductive.map, Metalean.Checker.Value.PUnit.block]
  congr 1
  · funext s₀ c₀
    cases s₀ with | mk sv hs => cases c₀ with | mk cv hc =>
    have : sv = 0 := by omega
    have : cv = 0 := by omega
    subst_vars
    simp only [Metalean.Checker.Value.PUnit.ctorDecl, Ctor.map]
    congr 1 <;> (funext f; exact f.elim0)
  · funext a; exact a.elim0

theorem NoLocals.rescope {Δ : Ctx} {ps sc u pa} (h : NoLocals Δ) :
    NoLocals (Δ.rescope ps sc u pa) := h

/-! ### 1b. `FreeMapSound`, `FreeMapAgrees`, `LocalsPartialOK`, and `LocalsOK` Helpers -/

theorem FreeMapSound.empty {ζ : Sigs} {ℓ k n : Nat}
    {γ : Nat → Option (Expr ζ ℓ n)} {sub : Subst ζ ℓ k n} :
    FreeMapSound γ (fun _ => none) sub :=
  fun _ _ h => by cases h

theorem FreeMapAgrees.empty {ζ : Sigs} {ℓ k n : Nat} {sub : Subst ζ ℓ k n} :
    FreeMapAgrees (fun _ : Nat => (none : Option (Expr ζ ℓ n))) (fun _ => none) sub :=
  ⟨FreeMapSound.empty, fun _ _ h => by cases h⟩

theorem FreeMapSound.mono_loc {ζ : Sigs} {ℓ k n : Nat}
    {γ₁ γ₂ : Nat → Option (Expr ζ ℓ n)} {φ : Std.U32 → Option (Var k)} {sub : Subst ζ ℓ k n}
    (hmono : ∀ idx e, γ₁ idx = some e → γ₂ idx = some e)
    (h : FreeMapSound γ₁ φ sub) :
    FreeMapSound γ₂ φ sub :=
  fun fv v hφ => hmono fv.val (sub v) (h fv v hφ)

theorem FreeMapSound.wk {ζ : Sigs} {ℓ k n : Nat}
    {γ : Nat → Option (Expr ζ ℓ n)} {φ : Std.U32 → Option (Var k)} {sub : Subst ζ ℓ k n}
    (h : FreeMapSound γ φ sub) :
    FreeMapSound (fun i => (γ i).map Expr.wk) φ (fun w => (sub w).wk) := by
  intro fv v hφ
  simp [h fv v hφ]

theorem FreeMapAgrees.wk {ζ : Sigs} {ℓ k n : Nat}
    {γ : Nat → Option (Expr ζ ℓ n)} {φ : Std.U32 → Option (Var k)} {sub : Subst ζ ℓ k n}
    (h : FreeMapAgrees γ φ sub) :
    FreeMapAgrees (fun i => (γ i).map Expr.wk) φ (fun w => (sub w).wk) := by
  refine ⟨h.1.wk, fun fv y hy => ?_⟩
  cases hγ : γ fv.val with
  | none => simp [hγ] at hy
  | some e =>
    simp [hγ] at hy; subst hy
    obtain ⟨v, hφ, hsub⟩ := h.2 fv e hγ
    exact ⟨v, hφ, by simp [hsub]⟩

theorem FreeMapSound.lift {ζ : Sigs} {ℓ k n : Nat}
    {γ : Nat → Option (Expr ζ ℓ n)} {φ : Std.U32 → Option (Var k)} {sub : Subst ζ ℓ k n}
    (h : FreeMapSound γ φ sub) :
    FreeMapSound (fun i => (γ i).map Expr.wk) (Leap.EndStatement.liftFree φ) sub.lift := by
  intro fv v hφ
  unfold Leap.EndStatement.liftFree at hφ
  cases hφ0 : φ fv with
  | none => simp [hφ0] at hφ
  | some w =>
    simp [hφ0] at hφ; subst hφ
    simp [Subst.lift_castSucc, h fv w hφ0]

theorem FreeMapAgrees.lift {ζ : Sigs} {ℓ k n : Nat}
    {γ : Nat → Option (Expr ζ ℓ n)} {φ : Std.U32 → Option (Var k)} {sub : Subst ζ ℓ k n}
    (h : FreeMapAgrees γ φ sub) :
    FreeMapAgrees (fun i => (γ i).map Expr.wk) (Leap.EndStatement.liftFree φ) sub.lift := by
  refine ⟨h.1.lift, fun fv y hy => ?_⟩
  cases hγ : γ fv.val with
  | none => simp [hγ] at hy
  | some e =>
    simp [hγ] at hy; subst hy
    obtain ⟨w, hφ, hsub⟩ := h.2 fv e hγ
    exact ⟨w.castSucc, by simp [Leap.EndStatement.liftFree, hφ], by rw [Subst.lift_castSucc, hsub]⟩

theorem FreeMapSound.extend {ζ : Sigs} {ℓ k n : Nat}
    {γ : Nat → Option (Expr ζ ℓ n)} {φ : Std.U32 → Option (Var k)} {sub : Subst ζ ℓ k n}
    (a' : Expr ζ ℓ n) (h : FreeMapSound γ φ sub) :
    FreeMapSound γ (Leap.EndStatement.liftFree φ) (sub.extend a') := by
  intro fv v hφ
  unfold Leap.EndStatement.liftFree at hφ
  cases hφ0 : φ fv with
  | none => simp [hφ0] at hφ
  | some w =>
    simp [hφ0] at hφ; subst hφ
    rw [Subst.extend_castSucc]
    exact h fv w hφ0

theorem FreeMapAgrees.extend {ζ : Sigs} {ℓ k n : Nat}
    {γ : Nat → Option (Expr ζ ℓ n)} {φ : Std.U32 → Option (Var k)} {sub : Subst ζ ℓ k n}
    (a' : Expr ζ ℓ n) (h : FreeMapAgrees γ φ sub) :
    FreeMapAgrees γ (Leap.EndStatement.liftFree φ) (sub.extend a') := by
  refine ⟨h.1.extend a', fun fv e he => ?_⟩
  obtain ⟨w, hφ, hsub⟩ := h.2 fv e he
  exact ⟨w.castSucc, by simp [Leap.EndStatement.liftFree, hφ], by rw [Subst.extend_castSucc, hsub]⟩

theorem LocalsPartialOK.of_noLocals {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} {Δ : Ctx}
    (hnl : NoLocals Δ) : LocalsPartialOK W L Γ ρ Δ.locals :=
  fun lid _ _ h => by rw [hnl lid] at h; cases h

theorem LocalsOK.of_noLocals {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} {Δ : Ctx}
    (hnl : NoLocals Δ) : LocalsOK W L Γ ρ Δ.locals :=
  ⟨fun lid _ h => (by rw [hnl lid] at h; cases h), LocalsPartialOK.of_noLocals hnl⟩

theorem LocalsPartialOK.of_empty_loc {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {β : Nat → Option (Var n)}
    {Lmap : Nat → Option LocalCode} :
    LocalsPartialOK W L Γ (VarMap.ofRigid (ζ := L.ζ) (ℓ := L.ps.length) β) Lmap :=
  fun _ _ _ _ h => by cases h

theorem LocalsPartialOK.withRigid {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ₁ ρ₂ : VarMap L.ζ L.ps.length n}
    {Lmap : Nat → Option LocalCode}
    (h : LocalsPartialOK W L Γ ρ₁ Lmap) (heq : ρ₁.loc = ρ₂.loc) :
    LocalsPartialOK W L Γ ρ₂ Lmap := by
  intro lid l e hL he
  obtain ⟨hb0, ⟨T, hrep, heT⟩, hval⟩ := h lid l e hL (heq.symm ▸ he)
  refine ⟨hb0, ⟨T, Sound.repC_frame L 0 Γ ρ₁ ρ₂ l.ty T hb0 heq (fun _ hlt => by omega) hrep, heT⟩,
    fun eVal hlv => ?_⟩
  obtain ⟨hav, k, m, Ξ, φ, sub, v', Tv, het, hfm, hden, hpt, hxeq⟩ := hval eVal hlv
  exact ⟨hav, k, m, Ξ, φ, sub, v', Tv, het, heq ▸ hfm, hden, hpt, hxeq⟩

theorem LocalsOK.withRigid {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ₁ ρ₂ : VarMap L.ζ L.ps.length n}
    {Lmap : Nat → Option LocalCode}
    (h : LocalsOK W L Γ ρ₁ Lmap) (heq : ρ₁.loc = ρ₂.loc) :
    LocalsOK W L Γ ρ₂ Lmap :=
  ⟨fun lid l hL => heq ▸ h.1 lid l hL, h.2.withRigid heq⟩

theorem LocalsPartialOK.wk {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {ρ : VarMap L.ζ L.ps.length n} {Lmap : Nat → Option LocalCode}
    (h : LocalsPartialOK W L Γ ρ Lmap) :
    LocalsPartialOK W L (Γ.snoc D) ρ.wk Lmap := by
  intro lid l e' hL he'
  simp only [VarMap.wk] at he'
  cases he : ρ.loc l.index with
  | none => simp [he] at he'
  | some e =>
    simp [he] at he'; subst he'
    obtain ⟨hb0, ⟨T, hrep, heT⟩, hval⟩ := h lid l e hL he
    refine ⟨hb0, ⟨T.wk, Sound.repC_wk L Γ D ρ l.ty T hrep, heT.wk D⟩, fun eVal hlv => ?_⟩
    obtain ⟨hav, k, m, Ξ, φ, sub, v', Tv, het, hfm, hden, hpt, hxeq⟩ := hval eVal hlv
    have het' : Metalean.Checker.Value.EnvTyped L.E (Γ.snoc D) (fun w => (sub w).wk) := fun w =>
      let ⟨Tw, hTw⟩ := het w; ⟨Tw.wk, Defeq.wk D hTw⟩
    have hxeq' : L.E[Γ.snoc D] ⊢ e.wk ≡ v'.subst (fun w => (sub w).wk) : Tv.wk := by
      have hsub_wk : (v'.subst sub).wk = v'.subst (fun w => (sub w).wk) := by
        rw [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
      rw [← hsub_wk]
      exact Defeq.wk D hxeq
    exact ⟨hav, k, m, Ξ, φ, (fun w => (sub w).wk), v', Tv.wk, het', hfm.wk, hden, hpt, hxeq'⟩

theorem LocalsOK.wk {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {ρ : VarMap L.ζ L.ps.length n} {Lmap : Nat → Option LocalCode}
    (h : LocalsOK W L Γ ρ Lmap) :
    LocalsOK W L (Γ.snoc D) ρ.wk Lmap :=
  ⟨fun lid l hL => let ⟨e, he⟩ := h.1 lid l hL; ⟨e.wk, by simp [VarMap.wk, he]⟩, h.2.wk⟩

theorem LocalsPartialOK.extendRigid {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {ρ : VarMap L.ζ L.ps.length n} {k : Nat} {Lmap : Nat → Option LocalCode}
    (h : LocalsPartialOK W L Γ ρ Lmap) :
    LocalsPartialOK W L (Γ.snoc D) (ρ.extendRigid k) Lmap :=
  (h.wk (D := D)).withRigid rfl

theorem LocalsOK.extendRigid {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {ρ : VarMap L.ζ L.ps.length n} {k : Nat} {Lmap : Nat → Option LocalCode}
    (h : LocalsOK W L Γ ρ Lmap) :
    LocalsOK W L (Γ.snoc D) (ρ.extendRigid k) Lmap :=
  (h.wk (D := D)).withRigid rfl

theorem LocalsPartialOK.restrictRigid {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} {k : Nat}
    {Lmap : Nat → Option LocalCode}
    (h : LocalsPartialOK W L Γ ρ Lmap) :
    LocalsPartialOK W L Γ (ρ.restrictRigid k) Lmap :=
  h.withRigid rfl

theorem LocalsOK.restrictRigid {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} {k : Nat}
    {Lmap : Nat → Option LocalCode}
    (h : LocalsOK W L Γ ρ Lmap) :
    LocalsOK W L Γ (ρ.restrictRigid k) Lmap :=
  h.withRigid rfl

/-- Extending a `LocalsPartialOK` telescope at a fresh local index `idx` (`ρ.loc idx = none`)
with a binder-only local `.var (Fin.last n)` in `Γ.snoc D`: every previously assigned local lifts
via `LocalsPartialOK.wk` + `repC_mono_loc`, and any slot at `idx` has its type `l.ty` read to some
`T` convertible to `D.wk` (`TypeEq`). -/
theorem LocalsPartialOK.snocVar {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {ρ : VarMap L.ζ L.ps.length n} {Lmap : Nat → Option LocalCode} {idx : Nat}
    (hΓD : L.E[Γ.snoc D] ⊢ ok)
    (hfresh : ρ.loc idx = none)
    (hprev : LocalsPartialOK W L Γ ρ Lmap)
    (hnew : ∀ lid l, Lmap lid = some l → l.index = idx →
      l.ty.Below 0 ∧ l.value = none ∧
      ∃ T, RepC W L (Γ.snoc D) (ρ.wk.extendLoc idx (.var (Fin.last n))) l.ty T ∧
        (L.E[Γ.snoc D] ⊢ D.wk ≡ T typ)) :
    LocalsPartialOK W L (Γ.snoc D) (ρ.wk.extendLoc idx (.var (Fin.last n))) Lmap := by
  have hmono : ∀ j e, ρ.wk.loc j = some e → (ρ.wk.extendLoc idx (.var (Fin.last n))).loc j = some e := by
    intro j e hj
    by_cases hji : j = idx
    · subst hji; simp [VarMap.wk, hfresh] at hj
    · simp [VarMap.extendLoc, hji, hj]
  intro lid l e hL he
  by_cases hli : l.index = idx
  · simp only [VarMap.extendLoc, hli, ↓reduceIte, Option.some.injEq] at he
    subst he
    obtain ⟨hb0, hnone, T, hrep, hteq⟩ := hnew lid l hL hli
    have hvar : L.E[Γ.snoc D] ⊢ .var (Fin.last n) : D.wk := by
      simpa [Ctx.get_last] using hΓD.var (Fin.last n)
    exact ⟨hb0, ⟨T, hrep, hteq.conv hvar⟩, fun _ hv => by rw [hnone] at hv; cases hv⟩
  · simp only [VarMap.extendLoc, hli, ↓reduceIte] at he
    obtain ⟨hb0, ⟨T, hrep, heT⟩, hval⟩ := (hprev.wk (D := D)) lid l e hL he
    refine ⟨hb0, ⟨T, Sound.repC_mono_loc (ρ₁ := ρ.wk) (ρ₂ := ρ.wk.extendLoc idx (.var (Fin.last n))) rfl hmono hrep, heT⟩, fun eVal hlv => ?_⟩
    obtain ⟨hav, k, m, Ξ, φ, sub, v', Tv, het, hfm, hden, hpt, hxeq⟩ := hval eVal hlv
    exact ⟨hav, k, m, Ξ, φ, sub, v', Tv, het, hfm.mono_loc hmono, hden, hpt, hxeq⟩

/-- Extending a `LocalsPartialOK` telescope at a fresh local index `idx` (`ρ.loc idx = none`)
with a let-bound local `e_val` in the same context `Γ` (mirroring `LocalTele.snocLet`, with no
extra context variable): every previously assigned local lifts via `repC_mono_loc`, and any slot
at `idx` carries its evaluated type `l.ty` typing `e_val` plus its denoting body `eVal` equal to
`e_val`. -/
theorem LocalsPartialOK.snocLet {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {ρ : VarMap L.ζ L.ps.length n} {Lmap : Nat → Option LocalCode} {idx : Nat}
    {e_val : Expr L.ζ L.ps.length n}
    (hfresh : ρ.loc idx = none)
    (hprev : LocalsPartialOK W L Γ ρ Lmap)
    (hnew : ∀ lid l, Lmap lid = some l → l.index = idx →
      l.ty.Below 0 ∧
      (∃ T, RepC W L Γ (ρ.extendLoc idx e_val) l.ty T ∧ (L.E[Γ] ⊢ e_val : T)) ∧
      ∀ eVal, l.value = some eVal →
        (∀ j, Avoids W eVal j) ∧
        ∃ (k m : Nat) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k m)
          (φ : Std.U32 → Option (Var k)) (sub : Subst L.ζ L.ps.length k n)
          (v' : Expr L.ζ L.ps.length k) (T : Expr L.ζ L.ps.length n),
          Metalean.Checker.Value.EnvTyped L.E Γ sub ∧
          FreeMapSound ρ.loc φ sub ∧
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ eVal v' ∧
          ExprProjTeleOK L.E L.B L.nodes eVal v' ∧
          (L.E[Γ] ⊢ e_val ≡ v'.subst sub : T)) :
    LocalsPartialOK W L Γ (ρ.extendLoc idx e_val) Lmap := by
  have hmono : ∀ j e, ρ.loc j = some e → (ρ.extendLoc idx e_val).loc j = some e := by
    intro j e hj
    by_cases hji : j = idx
    · subst hji; rw [hfresh] at hj; cases hj
    · simp [VarMap.extendLoc, hji, hj]
  intro lid l e hL he
  by_cases hli : l.index = idx
  · simp only [VarMap.extendLoc, hli, ↓reduceIte, Option.some.injEq] at he
    subst he
    obtain ⟨hb0, hty, hval⟩ := hnew lid l hL hli
    refine ⟨hb0, hty, fun eVal hlv => ?_⟩
    obtain ⟨hav, k, m, Ξ, φ, sub, v', Tv, het, hfm, hden, hpt, hxeq⟩ := hval eVal hlv
    exact ⟨hav, k, m, Ξ, φ, sub, v', Tv, het, hfm.mono_loc hmono, hden, hpt, hxeq⟩
  · simp only [VarMap.extendLoc, hli, ↓reduceIte] at he
    obtain ⟨hb0, ⟨T, hrep, heT⟩, hval⟩ := hprev lid l e hL he
    refine ⟨hb0, ⟨T, Sound.repC_mono_loc (ρ₁ := ρ) (ρ₂ := ρ.extendLoc idx e_val) rfl hmono hrep, heT⟩, fun eVal hlv => ?_⟩
    obtain ⟨hav, k, m, Ξ, φ, sub, v', Tv, het, hfm, hden, hpt, hxeq⟩ := hval eVal hlv
    exact ⟨hav, k, m, Ξ, φ, sub, v', Tv, het, hfm.mono_loc hmono, hden, hpt, hxeq⟩

/-! ### 2. `Below`, `RigidDomBelow`, and `extendRigid` -/

theorem CHead_and_CVal_Below_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    (∀ {v : CVal}, v.Below d₁ → v.Below d₂) ∧
    (∀ {h : CHead}, h.Below d₁ → h.Below d₂) ∧
    (∀ {σ : CEnv}, σ.Below d₁ → σ.Below d₂) := by
  have hv : ∀ {v : CVal}, v.Below d₁ → v.Below d₂ := by
    intro v hb
    refine @CVal.Below.rec d₁
      (fun v _ => v.Below d₂)
      (fun h _ => h.Below d₂)
      (fun σ _ => σ.Below d₂)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v hb
    · intro h args _ _ ihh iha; exact .neutral ihh (fun a ha => iha a ha)
    · intro dom σ body _ ih; exact .lam ih
    · intro dom σ body _ ih; exact .pi ih
    · intro dom σ body _ _ ihd ihσ; exact .lamType ihd ihσ
    · intro u; exact .sort
    · intro n; exact .nat
    · intro e; exact .str
    · exact .unused
    · intro lvl ty hlt _ ih; exact .rigid (Nat.lt_of_lt_of_le hlt hle) ih
    · intro id idx ty val _ ih; exact .loc ih
    · intro n us cls; exact .const
    · intro o f r _ ih; exact .proj ih
    · intro f _ ih; exact .stuck ih
    · intro v ty _ _ ihv iht; exact .letVal ihv iht
    · intro s cs _ ih; exact .mk (fun a ha => ih a ha)
  have hh : ∀ {h : CHead}, h.Below d₁ → h.Below d₂ := by
    intro h hb
    cases hb with
    | rigid hlt hty => exact .rigid (Nat.lt_of_lt_of_le hlt hle) (hv hty)
    | loc hty => exact .loc (hv hty)
    | const => exact .const
    | proj hr => exact .proj (hv hr)
    | stuck hf => exact .stuck (hv hf)
    | letVal hvv hty => exact .letVal (hv hvv) (hv hty)
  have hσ : ∀ {σ : CEnv}, σ.Below d₁ → σ.Below d₂ := by
    intro σ hb
    cases hb with
    | mk hc => exact .mk (fun a ha => hv (hc a ha))
  exact ⟨hv, hh, hσ⟩

theorem CVal.Below.mono {v : CVal} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) (h : v.Below d₁) : v.Below d₂ :=
  (CHead_and_CVal_Below_mono hle).1 h

theorem CHead.Below.mono {h : CHead} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) (hb : h.Below d₁) : h.Below d₂ :=
  (CHead_and_CVal_Below_mono hle).2.1 hb

theorem CEnv.Below.mono {σ : CEnv} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) (h : σ.Below d₁) : σ.Below d₂ :=
  (CHead_and_CVal_Below_mono hle).2.2 h

theorem CEnv.Below.push {σ : CEnv} {v : CVal} {d : Nat} (hσ : σ.Below d) (hv : v.Below d) :
    (σ.push v).Below d := by
  cases hσ with
  | mk hc =>
    refine .mk (fun a ha => ?_)
    rcases List.mem_cons.mp ha with h | h
    · cases h; exact hv
    · exact hc a h

theorem CEnv.Below.root {ps : List Std.U32} {us : List Lvl} {d : Nat} :
    (CEnv.root ps us).Below d :=
  .mk (fun _ ha => by cases ha)

theorem CEnv.Below.of_isRoot {σ : CEnv} {ps : List Std.U32} {us : List Lvl} {d : Nat}
    (hr : σ.IsRoot ps us) : σ.Below d := by
  cases σ with | mk s cs =>
  have hnil : cs = [] := hr.1
  subst hnil
  exact .mk (fun _ ha => by cases ha)

theorem CVal.Below.rigidVar {k : Nat} {ty : CVal} (hty : ty.Below k) :
    (CVal.rigidVar k ty).Below (k + 1) :=
  .neutral (.rigid (Nat.lt_succ_self k) (hty.mono (Nat.le_succ k))) (fun _ ha => by cases ha)

theorem CVal.Below.of_named {W : World} {n us v} (h : W.Named n us v) {d : Nat} : v.Below d := by
  rcases h with ⟨cls, _, rfl⟩
  exact .neutral .const (fun _ ha => by cases ha)

theorem RigidDomBelow.mono {n : Nat} {β : Nat → Option (Var n)} {d₁ d₂ : Nat}
    (hle : d₁ ≤ d₂) (h : RigidDomBelow β d₁) : RigidDomBelow β d₂ :=
  fun lvl hne => Nat.lt_of_lt_of_le (h lvl hne) hle

theorem RigidDomBelow.extend {n : Nat} {β : Nat → Option (Var n)} {d : Nat}
    (h : RigidDomBelow β d) : RigidDomBelow (extendRigid β d) (d + 1) := by
  intro lvl hne
  by_cases heq : lvl = d
  · omega
  · simp only [extendRigid, heq, ↓reduceIte] at hne
    have hne' : β lvl ≠ none := by
      intro hnone; simp [hnone] at hne
    exact Nat.lt_succ_of_lt (h lvl hne')

theorem RigidDomBelow.restrict {n : Nat} {β : Nat → Option (Var n)} {k : Nat} :
    RigidDomBelow (restrictRigid β k) k := by
  intro lvl hne
  by_cases hlt : lvl < k
  · exact hlt
  · simp [restrictRigid, hlt] at hne

theorem restrictRigid_agree {n : Nat} (β : Nat → Option (Var n)) (k : Nat) :
    ∀ lvl < k, β lvl = restrictRigid β k lvl := by
  intro lvl hlt; simp [restrictRigid, hlt]

theorem extendRigid_agree_map {n : Nat} (β : Nat → Option (Var n)) (k : Nat) :
    ∀ lvl < k, (β lvl).map Fin.castSucc = extendRigid β k lvl := by
  intro lvl hlt
  have hne : lvl ≠ k := by omega
  simp [extendRigid, hne]

/-! ### 3. `LvlDenotes`, `RawUnivEval`, `UnivDenotes`, and `SubstDenotesC` -/

theorem AssignMatches.exists_assign {ps : List Std.U32} (hnd : ps.Nodup) (ν : Param ps.length → Nat) :
    ∃ φ : Assign, AssignMatches ps φ ν := by
  refine ⟨fun p =>
    match ps.idxOf? p with
    | some i => if h : i < ps.length then ν ⟨i, h⟩ else 0
    | none => 0, ?_⟩
  intro i
  have hidx : ps.idxOf? ps[i.val] = some i.val := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨i.isLt, rfl, ?_⟩
    intro j hj
    have hne : j ≠ i.val := by omega
    intro heq
    exact hne (by
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, by omega⟩) (a₂ := i) heq
      exact congrArg Fin.val this)
  simp [hidx, i.isLt]

theorem LvlDenotes.unique {ps : List Std.U32} (hnd : ps.Nodup) {u : Lvl} {lv₁ lv₂ : Level ps.length}
    (h₁ : LvlDenotes ps u lv₁) (h₂ : LvlDenotes ps u lv₂) : lv₁ = lv₂ := by
  ext ν
  obtain ⟨φ, hφ⟩ := AssignMatches.exists_assign hnd ν
  rw [← h₁ ν φ hφ, h₂ ν φ hφ]

theorem LvlDenotes.eq_zero_of_zero {ps : List Std.U32} {u : Lvl}
    (h : LvlDenotes ps u .zero) : u = Lvl.zero := by
  funext φ
  have hm : AssignMatches ps φ (fun i => φ ps[i]) := fun _ => rfl
  simpa [Lvl.zero] using h (fun i => φ ps[i]) φ hm

theorem LvlDenotes.zero {ps : List Std.U32} : LvlDenotes ps Lvl.zero .zero :=
  fun _ _ _ => rfl

theorem LvlDenotes.succ {ps : List Std.U32} {u : Lvl} {lv : Level ps.length}
    (h : LvlDenotes ps u lv) : LvlDenotes ps u.succ lv.succ :=
  fun ν φ hφ => by simp [Lvl.succ, h ν φ hφ]

theorem LvlDenotes.max {ps : List Std.U32} {u v : Lvl} {lu lv : Level ps.length}
    (hu : LvlDenotes ps u lu) (hv : LvlDenotes ps v lv) : LvlDenotes ps (u.max v) (lu.max lv) :=
  fun ν φ hφ => by simp [Lvl.max, hu ν φ hφ, hv ν φ hφ]

theorem LvlDenotes.imax {ps : List Std.U32} {u v : Lvl} {lu lv : Level ps.length}
    (hu : LvlDenotes ps u lu) (hv : LvlDenotes ps v lv) : LvlDenotes ps (u.imax v) (lu.imax lv) := by
  intro ν φ hφ
  simp only [Lvl.imax, Level.eval_imax, Nat.imax, hu ν φ hφ, hv ν φ hφ]

theorem LvlDenotes.inst {ps₀ ps : List Std.U32} {u : Lvl} {s : Assign → Assign}
    {ls : Param ps₀.length → Level ps.length} {lv : Level ps₀.length}
    (hs : SubstDenotesC ps₀ ps s ls) (hu : LvlDenotes ps₀ u lv) :
    LvlDenotes ps (fun φ => u (s φ)) (lv{ls}) := by
  intro ν φ hφ
  rw [Level.eval_inst]
  exact hu (fun i => (ls i).eval ν) (s φ) (hs ν φ hφ)

theorem RawUnivEval.det {src : Nat → Option level_ast.Univ} {l : Std.U32} {u₁ u₂ : Lvl}
    (h₁ : RawUnivEval src l u₁) (h₂ : RawUnivEval src l u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | zero hz => cases h₂ with | zero _ => rfl | _ => simp_all
  | param hp => cases h₂ with | param hp' => rw [hp] at hp'; cases hp'; rfl | _ => simp_all
  | succ hs _ ih =>
    cases h₂ with | succ hs' ha' => rw [hs] at hs'; cases hs'; rw [ih ha'] | _ => simp_all
  | max hm _ _ iha ihb =>
    cases h₂ with | max hm' ha' hb' => rw [hm] at hm'; cases hm'; rw [iha ha', ihb hb'] | _ => simp_all
  | imax hm _ _ iha ihb =>
    cases h₂ with | imax hm' ha' hb' => rw [hm] at hm'; cases hm'; rw [iha ha', ihb hb'] | _ => simp_all

theorem RawUnivDenotes_lvlDenotes {src : Nat → Option level_ast.Univ} {ps : List Std.U32}
    {hnd : ps.Nodup} {l : Std.U32} {r : RawLevel ps.length} {u : Lvl}
    (hd : RawUnivDenotes src ps hnd l r) (he : RawUnivEval src l u) :
    LvlDenotes ps u ⟦r⟧ := by
  induction hd generalizing u with
  | zero hz =>
    cases he with | zero _ => exact LvlDenotes.zero | _ => simp_all
  | @param l p i hp hi =>
    cases he with
    | param hp' =>
      rw [hp] at hp'; cases hp'
      intro ν φ hφ; rw [← hi]; exact hφ i
    | _ => simp_all
  | succ hs _ ih =>
    cases he with
    | succ hs' ha' => rw [hs] at hs'; cases hs'; exact (ih ha').succ
    | _ => simp_all
  | max hm _ _ iha ihb =>
    cases he with
    | max hm' ha' hb' => rw [hm] at hm'; cases hm'; exact (iha ha').max (ihb hb')
    | _ => simp_all
  | imax hm _ _ iha ihb =>
    cases he with
    | imax hm' ha' hb' => rw [hm] at hm'; cases hm'; exact (iha ha').imax (ihb hb')
    | _ => simp_all

theorem UnivDenotes_lvlDenotes {src : Nat → Option level_ast.Univ} {ps : List Std.U32}
    {hnd : ps.Nodup} {l : Std.U32} {lv : Level ps.length} {u : Lvl}
    (hd : UnivDenotes src ps hnd l lv) (he : RawUnivEval src l u) :
    LvlDenotes ps u lv := by
  rcases hd with ⟨r, hr, rfl⟩
  exact RawUnivDenotes_lvlDenotes hr he

theorem SubstDenotesC.id {ps : List Std.U32} : SubstDenotesC ps ps _root_.id Level.param :=
  fun _ _ hφ => hφ

theorem SubstDenotesC.root {ps₀ ps : List Std.U32} (hnd₀ : ps₀.Nodup)
    {us : List Lvl} {ls : List (Level ps.length)}
    (hlen : ls.length = ps₀.length) (hden : List.Forall₂ (LvlDenotes ps) us ls) :
    SubstDenotesC ps₀ ps (CEnv.root ps₀ us).subst (fun i => ls[i.val]'(by omega)) := by
  intro ν φ hφ i
  have hus : us.length = ps₀.length := hden.length_eq.trans hlen
  have hzip : ∀ (xs : List Std.U32) (ys : List Lvl) (_ : xs.Nodup) (j : Nat) (hj : j < xs.length)
      (hbl : ys.length = xs.length),
      (xs.zip ys).find? (fun p => p.1 == xs[j]'hj) = some (xs[j]'hj, ys[j]'(by omega)) := by
    intro xs
    induction xs with
    | nil => intro _ _ j hj _; cases hj
    | cons a xs ih =>
      intro ys hnd j hj hbl
      cases ys with
      | nil => cases hbl
      | cons b ys =>
        cases j with
        | zero => simp
        | succ j' =>
          have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
          have hne : (a == xs[j']'(Nat.lt_of_succ_lt_succ hj)) = false := by
            rw [beq_eq_false_iff_ne]
            intro heq; exact hna (heq ▸ List.getElem_mem _)
          simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ, hne]
          exact ih ys hnd' j' (Nat.lt_of_succ_lt_succ hj) (Nat.succ.inj hbl)
  have hfound := hzip ps₀ us hnd₀ i.val i.isLt hus
  simp only [CEnv.root, CEnv.subst, CEnv.substOpt, Option.getD, substOf]
  have hfound' : (ps₀.zip us).find? (fun p => p.1 == ps₀[i]) = some (ps₀[i], us[i.val]'(by omega)) :=
    hfound
  rw [hfound']
  exact (List.forall₂_iff_get.mp hden).2 i.val (by omega) (by omega) ν φ hφ

/-! ### 4. `CEnvRepOn` and `RepC` Helpers -/

theorem CEnvRepOn.mono {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {σ : CEnv} {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup} {k : Nat}
    {ls : Param ps₀.length → Level L.ps.length} {sub : Subst L.ζ L.ps.length k n}
    {sup₁ sup₂ : Nat → Prop} (himp : ∀ i, sup₂ i → sup₁ i)
    (h : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub sup₁) :
    CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub sup₂ :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi hs => h.2.2.2 i hi (himp i hs)⟩

theorem CEnvRepOn.root {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {ps₀ : List Std.U32} (hnd₀ : ps₀.Nodup) {us : List Lvl} {ls : List (Level L.ps.length)}
    (hlen : ls.length = ps₀.length) (hden : List.Forall₂ (LvlDenotes L.ps) us ls)
    (sup : Nat → Prop) :
    CEnvRepOn W L Γ ρ (CEnv.root ps₀ us) ps₀ hnd₀ 0 (fun i => ls[i.val]'(by omega)) Fin.elim0 sup :=
  ⟨SubstDenotesC.root hnd₀ hlen hden, fun v => Fin.elim0 v,
   fun j v hc => by simp [CEnv.root, CEnv.cell, CEnv.cells] at hc,
   fun _ hi _ => by cases hi⟩

theorem CEnvRepOn.of_isRoot {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {σ : CEnv} {ps₀ : List Std.U32} (hnd₀ : ps₀.Nodup) {us : List Lvl}
    {ls : List (Level L.ps.length)} (hr : σ.IsRoot ps₀ us)
    (hlen : ls.length = ps₀.length) (hden : List.Forall₂ (LvlDenotes L.ps) us ls)
    (sup : Nat → Prop) :
    CEnvRepOn W L Γ ρ σ ps₀ hnd₀ 0 (fun i => ls[i.val]'(by omega)) Fin.elim0 sup := by
  refine ⟨?_, fun v => Fin.elim0 v, ?_, fun _ hi _ => by cases hi⟩
  · rw [hr.2]
    exact SubstDenotesC.root hnd₀ hlen hden
  · intro j v hc
    cases σ with | mk s cs =>
    have hnil : cs = [] := hr.1
    subst hnil
    simp [CEnv.cell, CEnv.cells] at hc

theorem CEnvRepOn.push {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {σ : CEnv} {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup} {k : Nat}
    {ls : Param ps₀.length → Level L.ps.length} {sub : Subst L.ζ L.ps.length k n}
    {sup : Nat → Prop} {a : CVal} {a' : Expr L.ζ L.ps.length n}
    (hσ : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => sup (i + 1)))
    (ha : RepC W L Γ ρ a a') (hty : ∃ T, L.E[Γ] ⊢ a' : T) :
    CEnvRepOn W L Γ ρ (σ.push a) ps₀ hnd₀ (k + 1) ls (sub.extend a') sup := by
  refine ⟨hσ.1, ?_, ?_, ?_⟩
  · intro v
    cases v using Fin.lastCases with
    | last => simpa [Subst.extend] using hty
    | cast w => simpa [Subst.extend] using hσ.2.1 w
  · intro j v hc
    cases j with
    | zero => exact Nat.zero_lt_succ k
    | succ j' => exact Nat.succ_lt_succ (hσ.2.2.1 j' v hc)
  · intro i hi hs
    cases i with
    | zero =>
      refine ⟨a, rfl, ?_⟩
      have hidx : (⟨k + 1 - 1 - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
      rw [hidx, Subst.extend_last]
      exact ha
    | succ j =>
      obtain ⟨v, hcell, hrep⟩ := hσ.2.2.2 j (Nat.lt_of_succ_lt_succ hi) hs
      refine ⟨v, hcell, ?_⟩
      have hidx : (⟨k + 1 - 1 - (j + 1), by omega⟩ : Fin (k + 1)) =
          Fin.castSucc ⟨k - 1 - j, by omega⟩ := by ext; simp; omega
      rw [hidx, Subst.extend_castSucc]
      exact hrep

theorem CEnvRepOn.push_unused {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {σ : CEnv} {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup} {k : Nat}
    {ls : Param ps₀.length → Level L.ps.length} {sub : Subst L.ζ L.ps.length k n}
    {sup : Nat → Prop} {a : CVal} {a' : Expr L.ζ L.ps.length n}
    (h0 : ¬ sup 0)
    (hσ : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => sup (i + 1)))
    (hty : ∃ T, L.E[Γ] ⊢ a' : T) :
    CEnvRepOn W L Γ ρ (σ.push a) ps₀ hnd₀ (k + 1) ls (sub.extend a') sup := by
  refine ⟨hσ.1, ?_, ?_, ?_⟩
  · intro v
    cases v using Fin.lastCases with
    | last => simpa [Subst.extend] using hty
    | cast w => simpa [Subst.extend] using hσ.2.1 w
  · intro j v hc
    cases j with
    | zero => exact Nat.zero_lt_succ k
    | succ j' => exact Nat.succ_lt_succ (hσ.2.2.1 j' v hc)
  · intro i hi hs
    cases i with
    | zero => exact (h0 hs).elim
    | succ j =>
      obtain ⟨v, hcell, hrep⟩ := hσ.2.2.2 j (Nat.lt_of_succ_lt_succ hi) hs
      refine ⟨v, hcell, ?_⟩
      have hidx : (⟨k + 1 - 1 - (j + 1), by omega⟩ : Fin (k + 1)) =
          Fin.castSucc ⟨k - 1 - j, by omega⟩ := by ext; simp; omega
      rw [hidx, Subst.extend_castSucc]
      exact hrep

theorem RepC.wk_extendRigid {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {ρ : VarMap L.ζ L.ps.length n} {k : Nat} {v : CVal} {e : Expr L.ζ L.ps.length n}
    (hb : v.Below k) (hr : RepC W L Γ ρ v e) :
    RepC W L (Γ.snoc D) (ρ.extendRigid k) v e.wk :=
  Sound.repC_frame L k (Γ.snoc D) ρ.wk (ρ.extendRigid k) v e.wk
    hb rfl (extendRigid_agree_map ρ.rigid k) (Sound.repC_wk L Γ D ρ v e hr)

theorem RepC.rigidVar {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {ρ : VarMap L.ζ L.ps.length n} {k : Nat} {dx : CVal}
    (hdxB : dx.Below k) (hdx : RepC W L Γ ρ dx D) :
    RepC W L (Γ.snoc D) (ρ.extendRigid k) (.rigidVar k dx) (.var (Fin.last n)) := by
  have hget : (Γ.snoc D).get (Fin.last n) = D.wk := by simp [Ctx.get]
  have hr : RepC W L (Γ.snoc D) (ρ.extendRigid k) dx ((Γ.snoc D).get (Fin.last n)) := by
    rw [hget]; exact hdx.wk_extendRigid hdxB
  exact RepC.neutral (args' := List.nil) (.rigid (by simp [VarMap.extendRigid, extendRigid]) hr) rfl (fun _ hi => by cases hi)

theorem CEnvRepOn.wk_snoc_rigid {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {ρ : VarMap L.ζ L.ps.length n} {σ : CEnv} {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup} {k : Nat}
    {ls : Param ps₀.length → Level L.ps.length} {sub : Subst L.ζ L.ps.length k n}
    {sup : Nat → Prop} {lvl : Nat} {dx : CVal}
    (hΓ : L.E[Γ.snoc D] ⊢ ok)
    (hσB : σ.Below lvl) (hdxB : dx.Below lvl) (hdx : RepC W L Γ ρ dx D)
    (hσ : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => sup (i + 1))) :
    CEnvRepOn W L (Γ.snoc D) (ρ.extendRigid lvl) (σ.push (.rigidVar lvl dx)) ps₀ hnd₀ (k + 1) ls
      sub.lift sup := by
  have hlift : sub.lift = Subst.extend (fun v => (sub v).wk) (.var (Fin.last n)) := by
    funext v
    cases v using Fin.lastCases with
    | last => simp [Subst.lift, Subst.extend]
    | cast w =>
      have hw : (w.castSucc : Fin (k + 1)).val < k := w.isLt
      simp [Subst.lift]
  rw [hlift]
  have hσw : CEnvRepOn W L (Γ.snoc D) (ρ.extendRigid lvl) σ ps₀ hnd₀ k ls (fun v => (sub v).wk)
      (fun i => sup (i + 1)) := by
    refine ⟨hσ.1, fun v => let ⟨T, hT⟩ := hσ.2.1 v; ⟨T.wk, Defeq.wk D hT⟩, hσ.2.2.1, fun i hi hs => ?_⟩
    obtain ⟨v, hcell, hrep⟩ := hσ.2.2.2 i hi hs
    have hvB : v.Below lvl := by
      cases hσB with
      | @mk s cs hc =>
        simp only [CEnv.cell, CEnv.cells] at hcell
        cases hget : cs[i]? with
        | none => simp [hget] at hcell
        | some opt => simp [hget] at hcell; subst hcell; exact hc v (List.mem_of_getElem? hget)
    exact ⟨v, hcell, hrep.wk_extendRigid hvB⟩
  have hvar : L.E[Γ.snoc D] ⊢ .var (Fin.last n) : (Γ.snoc D).get (Fin.last n) :=
    hΓ.var (Fin.last n)
  exact hσw.push (RepC.rigidVar hdxB hdx) ⟨_, hvar⟩

/-- `ExprDenotes` reads only cells of `nodes`, so it survives extending them. -/
theorem _root_.Leap.EndStatement.ExprDenotes.mono_nodes {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes nodes' : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List Std.U32} {hnodup : ps.Nodup}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x)
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : Std.U32 → Option (Var n)} {e : Std.U32}
    {t : Expr ζ ps.length n} (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e t) :
    ExprDenotes E K B nodes' levels ps hnodup Ξ φ e t := by
  induction h with
  | bound hlt hc => exact .bound hlt (hn _ _ hc)
  | free hc hv => exact .free (hn _ _ hc) hv
  | sort hc hu => exact .sort (hn _ _ hc) hu
  | const hc hr hco hus hd => exact .const (hn _ _ hc) hr hco hus hd
  | app hc _ _ ih1 ih2 => exact .app (hn _ _ hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (hn _ _ hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (hn _ _ hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (hn _ _ hc) ih1 ih2 ih3
  | natLit hc hl => exact .natLit (hn _ _ hc) hl
  | strLit hc hl => exact .strLit (hn _ _ hc) hl
  | proj hc hr hco hd hu hlt hf _ hty hst htp ih =>
    exact .proj (hn _ _ hc) hr hco hd hu hlt hf ih hty hst htp

/-- `ExprProjTeleOK` reads only cells of `nodes`, so it survives extending them. -/
theorem ExprProjTeleOK.mono_nodes {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes nodes' : Nat → Option expr_ast.Node}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x)
    {ℓ n : Nat} {e : Std.U32} {t : Expr ζ ℓ n} (h : ExprProjTeleOK E B nodes e t) :
    ExprProjTeleOK E B nodes' e t := by
  induction h with
  | bound hc => exact .bound (hn _ _ hc)
  | free hc => exact .free (hn _ _ hc)
  | sort hc => exact .sort (hn _ _ hc)
  | const hc => exact .const (hn _ _ hc)
  | natLit hc => exact .natLit (hn _ _ hc)
  | strLit hc => exact .strLit (hn _ _ hc)
  | app hc _ _ ih1 ih2 => exact .app (hn _ _ hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (hn _ _ hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (hn _ _ hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (hn _ _ hc) ih1 ih2 ih3
  | proj hc hr hco hd hu hlt hf _ hp ih => exact .proj (hn _ _ hc) hr hco hd hu hlt hf ih hp

end Layered.Nbe

namespace Layered.Nbe.Sound

/-! ### 5. `Metalean` Typing / Defeq Helpers -/

theorem Defeq.wkClosed_defeq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {e₁ e₂ T : Expr ζ ℓ 0} (hΓ : E[Γ] ⊢ ok) (h : E[.nil] ⊢ e₁ ≡ e₂ : T) :
    E[Γ] ⊢ e₁.wkClosed ≡ e₂.wkClosed : T.wkClosed := by
  induction n with
  | zero =>
    cases Γ; exact h
  | succ m ih =>
    cases Γ with
    | snoc Γ' D =>
      have hΓ' : E[Γ'] ⊢ ok := by cases hΓ with | snoc h1 _ => exact h1
      exact Defeq.wk D (ih hΓ')

open CoherentShape Presheaf in
theorem TypeEq_sort_ne_forallE {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {u : Level ℓ} {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (h : E[Γ] ⊢ .sort u ≡ .forallE D B typ) : False := by
  have ⟨_, hr⟩ := h.right
  have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := hr.forallE_inv
  have hp : piAtom (Ty.pairOfTyping (⟨Γ, hΓ⟩ : CtxCat E ℓ).as hD hB) ∈
      ((rawInterpret (CodeAssignment.piLimit E ℓ) (⟨Γ, hΓ⟩ : CtxCat E ℓ) (.forallE D B)).app _ (𝟙 _).op
        fun _ ↦ ⊥).app (𝟙 _) := by
    rw [rawInterpret_forallE _ hD hB, RawFamily.mem_piAtom_pi_value_iff]
    simp
  rw [← h.rawInterpret_eq hΓ hE, rawInterpret_sort, RawFamily.sort_value] at hp
  change piAtom _ ≤ sortAtom u at hp
  cases hp with
  | collapse hc => nomatch hc

theorem Defeq.not_lam_sort {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} {u : Level ℓ}
    (h : E[Γ] ⊢ .lam D B : .sort u) : False := by
  have ⟨_, _, hteq⟩ := h.lam_inv hΓ
  exact TypeEq_sort_ne_forallE hE hΓ hteq

open CoherentShape Presheaf in
theorem TypeEq.quot_head_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {η₁ η₂ : Head ζ .quot} {u₁ u₂ : Level ℓ} {α₁ α₂ r₁ r₂ : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ .quot η₁ u₁ α₁ r₁ ≡ .quot η₂ u₂ α₂ r₂ typ) : η₁ = η₂ := by
  have ⟨_, hl⟩ := h.left
  have ⟨_, hr⟩ := h.right
  have h₁ := QuotTyping.ofTyping ⟨Γ, hΓ⟩ hl
  have h₂ := QuotTyping.ofTyping ⟨Γ, hΓ⟩ hr
  have heq := h.rawInterpret_eq hΓ hE
  rw [rawInterpret_quot _ h₁, rawInterpret_quot _ h₂, RawFamily.quot_value,
    RawFamily.quot_value, QuotCode.map_hom_id, QuotCode.map_hom_id] at heq
  have hcode : h₁.code η₁ = h₂.code η₂ := quotAtom_le_iff.mp (by simpa using heq.le)
  exact congrArg QuotCode.η hcode

theorem PropProjTelescopeOK.instLevel {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))} {ℓ₁ ℓ₂ : Nat} {ls : Fin ι.nlevels → Level ℓ₁}
    {dec : IndBlockDecor E η} {field : Nat}
    (lsFun : Param ℓ₁ → Level ℓ₂)
    (h : PropProjTelescopeOK E (pre := pre) η sSort c hi ls dec field) :
    PropProjTelescopeOK E (pre := pre) η sSort c hi (fun i => (ls i){lsFun}) dec field := by
  intro j hjf hjt hused
  obtain ⟨v_j, hGP⟩ := h j hjf hjt hused
  exact ⟨v_j{lsFun}, hGP.instL lsFun⟩

theorem ExprProjTeleOK.instL {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {ℓ₁ ℓ₂ n : Nat}
    {e : Std.U32} {e' : Expr ζ ℓ₁ n} (lsFun : Param ℓ₁ → Level ℓ₂)
    (h : ExprProjTeleOK E B nodes e e') :
    ExprProjTeleOK E B nodes e (e'{lsFun}) := by
  induction h with
  | bound h => exact .bound h
  | free h => exact .free h
  | sort h => exact .sort h
  | const h => exact .const h
  | natLit h => exact .natLit h
  | strLit h => exact .strLit h
  | app h _ _ ih1 ih2 => exact .app h (ih1 lsFun) (ih2 lsFun)
  | lam h _ _ ih1 ih2 => exact .lam h (ih1 lsFun) (ih2 lsFun)
  | pi h _ _ ih1 ih2 => exact .pi h (ih1 lsFun) (ih2 lsFun)
  | letE h _ _ _ ih1 ih2 ih3 => exact .letE h (ih1 lsFun) (ih2 lsFun) (ih3 lsFun)
  | proj h hres hco hdec hc hlt hfi _ hpt ih =>
    rw [Metalean.Checker.Value.canonicalProjTerm_instL]
    exact .proj h hres hco hdec hc hlt hfi (ih lsFun) (PropProjTelescopeOK.instLevel lsFun hpt)

@[simp] theorem applyArgs_nil {ζ : Sigs} {ℓ n : Nat} (h : Expr ζ ℓ n) :
    applyArgs h List.nil = h := rfl

@[simp] theorem applyArgs_cons {ζ : Sigs} {ℓ n : Nat} (h a : Expr ζ ℓ n)
    (args : List (Expr ζ ℓ n)) :
    applyArgs h (a :: args) = applyArgs (.app h a) args := rfl

theorem applyArgs_append {ζ : Sigs} {ℓ n : Nat} (h : Expr ζ ℓ n)
    (xs ys : List (Expr ζ ℓ n)) :
    applyArgs h (xs ++ ys) = applyArgs (applyArgs h xs) ys := by
  simp [applyArgs, List.foldl_append]

@[simp] theorem applyArgs_snoc {ζ : Sigs} {ℓ n : Nat} (h a : Expr ζ ℓ n)
    (xs : List (Expr ζ ℓ n)) :
    applyArgs h (xs ++ [a]) = .app (applyArgs h xs) a := by
  simp [applyArgs]

theorem applyArgs_eq_applySpine_reverse {ζ : Sigs} {ℓ n : Nat} (h : Expr ζ ℓ n)
    (args : List (Expr ζ ℓ n)) :
    applyArgs h args = Metalean.Checker.Value.applySpine h args.reverse := by
  induction args generalizing h with
  | nil => rfl
  | cons a rest ih =>
    rw [applyArgs_cons, ih (.app h a), List.reverse_cons,
      Metalean.Checker.Value.applySpine_append]
    rfl

theorem Defeq.applyArgs_head_congr {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {h₁ h₂ T U : Expr ζ ℓ n} {sp : List (Expr ζ ℓ n)}
    (hh : E[Γ] ⊢ h₁ ≡ h₂ : T)
    (hty : E[Γ] ⊢ applyArgs h₁ sp : U) :
    E[Γ] ⊢ applyArgs h₁ sp ≡ applyArgs h₂ sp : U := by
  rw [applyArgs_eq_applySpine_reverse] at hty
  rw [applyArgs_eq_applySpine_reverse, applyArgs_eq_applySpine_reverse]
  exact Metalean.Checker.Value.applySpine_head_defeq hE hΓ (fun h => Defeq.retype hE hΓ hh h) hty

theorem Expr.inst_eq_subst_extend {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ (n + 1)) (a : Expr ζ ℓ n) :
    e.inst a = e.subst (Subst.id.extend a) := rfl

theorem Expr.subst_lift_inst {ζ : Sigs} {ℓ k n : Nat} (e : Expr ζ ℓ (k + 1))
    (sub : Subst ζ ℓ k n) (a : Expr ζ ℓ n) :
    (e.subst sub.lift).inst a = e.subst (sub.extend a) := by
  rw [Expr.inst_eq_subst_extend, Expr.subst_subst]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last => simp [Subst.comp, Subst.lift, Subst.extend]
  | cast w =>
    have hw : (w.castSucc : Fin (k + 1)).val < k := w.isLt
    simp only [Subst.comp, Subst.lift, hw, ↓reduceDIte, Expr.wk, Expr.wkFrom_subst,
      Subst.extend_castSucc]
    have hsub : (fun x : Var n => (Subst.id.extend a) (Ren.wkFrom n x)) = Subst.id := by
      funext x
      have hx : Ren.wkFrom n x = x.castSucc := by ext; simp [Ren.wkFrom, show x.val < n by omega]
      rw [hx, Subst.extend_castSucc]
    rw [hsub, Expr.subst_id]
    rfl

theorem Defeq.app_typed_congr {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {f₁ f₂ a₁ a₂ D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : .forallE D B) (ha : E[Γ] ⊢ a₁ ≡ a₂ : D) :
    E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : B.inst a₁ := by
  have ⟨_, hπTy⟩ := hf.regular
  have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := Defeq.forallE_inv hπTy
  exact Defeq.appDF hD hB hf ha (hB.inst_congr ha)

theorem Defeq.lam_eta_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {D f : Expr ζ ℓ n} {B TB : Expr ζ ℓ (n + 1)}
    (hD : ∃ u, E[Γ] ⊢ D : .sort u)
    (hf : E[Γ] ⊢ f : .forallE D TB)
    (hbody : E[Γ.snoc D] ⊢ B ≡ .app f.wk (.var (Fin.last n)) : TB) :
    E[Γ] ⊢ .lam D B ≡ f : .forallE D TB := by
  obtain ⟨u₁, hDu⟩ := hD
  have ⟨u₂, hTB⟩ := hbody.regular
  have hlam : E[Γ] ⊢ .lam D B ≡ .lam D (.app f.wk (.var (Fin.last n))) : .forallE D TB :=
    Defeq.lamDF hDu hTB hTB hbody hbody
  have hDw : E[Γ.snoc D] ⊢ D.wk : .sort u₁ := Defeq.wk D hDu
  have hfw : E[Γ.snoc D] ⊢ f.wk : .forallE D.wk (TB.wkFrom n) := by
    have hw := Defeq.wk D hf
    simpa [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] using hw
  have heta : E[Γ] ⊢ .lam D (.app f.wk (.var (Fin.last n))) ≡ f : .forallE D TB :=
    Defeq.eta hDu hTB hDw hfw hf
  exact hlam.trans heta

theorem Expr.wkClosed_instL_subst {ζ : Sigs} {ℓ₁ ℓ₂ k n : Nat}
    (t : Expr ζ ℓ₁ 0) (ls : Param ℓ₁ → Level ℓ₂) (sub : Subst ζ ℓ₂ k n) :
    ((t.wkClosed (n := k)){ls}).subst sub = (t{ls}).wkClosed (n := n) := by
  rw [Expr.wkClosed_instL, Expr.wkClosed_subst]

private theorem publicCaseTele_instL {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ₁ ℓ₂ n : Nat} (lsFun : Param ℓ₁ → Level ℓ₂)
    (ls : Fin ι.nlevels → Level ℓ₁)
    (ps : Fin ι.nparams → Expr ζ ℓ₁ n) (ms : ι.SortIdx → Expr ζ ℓ₁ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicCaseTele E η ls ps ms d t c){lsFun} =
      Leap.EndStatement.publicCaseTele E η (fun i => (ls i){lsFun})
        (fun p => (ps p){lsFun}) (fun s => (ms s){lsFun}) d t c := by
  unfold Leap.EndStatement.publicCaseTele
  simp only [Metalean.Ctx.instL_append]
  congr 1
  · rw [Metalean.Ctx.instL_substN, Metalean.Ctx.instL_instL]
    rfl
  · rw [Metalean.Ctx.ofTypes_instL]
    congr 1
    funext k
    simp only [InstLevel.inst_tuple, Expr.instL_subst]
    congr 1
    · funext v; split <;> rfl
    · unfold Leap.EndStatement.allIhType
      cases t with
      | inl s₀ => exact Ctor.ihType_instL _ _ _ _ _ _ _
      | inr a => exact AuxCtor.ihType_instL _ _ _ _ _ _ _

theorem publicCaseType_instL {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ₁ ℓ₂ n : Nat} (lsFun : Param ℓ₁ → Level ℓ₂)
    (ls : Fin ι.nlevels → Level ℓ₁)
    (ps : Fin ι.nparams → Expr ζ ℓ₁ n) (ms : ι.SortIdx → Expr ζ ℓ₁ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicCaseType E η ls ps ms d t c){lsFun} =
      Leap.EndStatement.publicCaseType E η (fun i => (ls i){lsFun})
        (fun p => (ps p){lsFun}) (fun s => (ms s){lsFun}) d t c := by
  unfold Leap.EndStatement.publicCaseType
  rw [Metalean.Ctx.pi_instL, publicCaseTele_instL]
  congr 1
  simp only [Expr.instL_app, Expr.instL_apps, Expr.wkN_instL]
  congr 1
  · congr 1
    funext i
    simp only [Env.allTargetIndex_instL, InstLevel.inst_tuple, Expr.wkN_instL, Expr.inst_var]
  · cases t with
    | inl s₀ =>
      simp only [Expr.inst_ctor, Expr.wkN_instL, Expr.inst_var, InstLevel.inst_tuple]
    | inr a =>
      simp only [Expr.inst_ctor, Expr.wkN_instL, Expr.inst_var, InstLevel.inst_tuple,
        Inductive.auxParams_instL]
      congr 1
      exact Inductive.auxLevels_instL (I := (E.get η).block) (a := a) (ls := ls) (ls' := lsFun)

theorem publicRecrTele_instL {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ₁ ℓ₂ : Nat} (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ₁) (l : Level ℓ₁) (d : IndBlockDecor E η)
    (lsFun : Param ℓ₁ → Level ℓ₂) :
    (Leap.EndStatement.publicRecrTele E η s ls l d){lsFun} =
      Leap.EndStatement.publicRecrTele E η s (fun i => (ls i){lsFun}) (l{lsFun}) d := by
  unfold Leap.EndStatement.publicRecrTele Env.primaryMotiveBinders Env.auxMotiveBinders
    Leap.EndStatement.publicPrimaryCaseBinders Leap.EndStatement.publicAuxCaseBinders
  change Tele.snoc (InstLevel.inst lsFun (_ : Metalean.Ctx ζ ℓ₁ 0 _)) _ = Tele.snoc _ _
  simp only [Metalean.Ctx.instL_append, Metalean.Ctx.instL_instL, Metalean.Ctx.ofTypes_instL,
    Env.allMotiveType_instL, Env.allIndexTele_instL, publicCaseType_instL,
    Inductive.sortType_instL, Expr.wkN_instL, Expr.inst_var, InstLevel.inst_tuple]
  refine congrArg (fun x => Tele.snoc x _) (congrArg (fun x => x ++ _) ?_)
  refine congrArg₂ (· ++ ·) (congrArg (fun x => _ ++ x) ?_) ?_
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl

theorem recrHeadSpecWithPerm_instL {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ₁ ℓ₂ : Nat} (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ₁) (l : Level ℓ₁) (d : IndBlockDecor E η)
    (lsFun : Param ℓ₁ → Level ℓ₂) :
    (Leap.EndStatement.recrHeadSpecWithPerm E η s ls l d).instL lsFun =
      Leap.EndStatement.recrHeadSpecWithPerm E η s (fun i => (ls i){lsFun}) (l{lsFun}) d := by
  unfold Metalean.Checker.Value.HeadSpec.instL Leap.EndStatement.recrHeadSpecWithPerm
  dsimp only
  rw [publicRecrTele_instL]
  congr 1
  · simp only [Expr.inst_recr, Expr.inst_var, InstLevel.inst_tuple]
    congr 1
    funext t' c'
    rw [Metalean.Ctx.lam_instL, Env.allCaseTele_instL]
    simp only [Expr.instL_apps, Expr.inst_var, InstLevel.inst_tuple]
    rfl
  · simp only [IndSig.recrBody, Inductive.motiveResult_instL, Expr.inst_var, InstLevel.inst_tuple]







theorem denoteCoord_instL {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ₁ ℓ₂ : Nat} {rc : RoleCoord (ζ := ζ)}
    {ls : List (Level ℓ₁)} {t : Expr ζ ℓ₁ 0} (lsFun : Param ℓ₁ → Level ℓ₂)
    (h : denoteCoord E B rc ls = some t) :
    denoteCoord E B rc (ls.map (·{lsFun})) = some (t{lsFun}) := by
  cases rc with
  | const kind nl η =>
    simp only [denoteCoord, Leap.EndStatement.listToFinFun] at h ⊢
    split at h
    · rename_i hlen
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp only [List.length_map, hlen, ↓reduceDIte, Option.map_some,
        Expr.inst_const, InstLevel.inst_tuple, List.getElem_map]
    · cases h
  | ind η s =>
    simp only [denoteCoord, Leap.EndStatement.listToFinFun] at h ⊢
    split at h
    · rename_i hlen
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp only [List.length_map, hlen, ↓reduceDIte, Option.map_some, Option.some.injEq]
      rw [← Metalean.Checker.Value.HeadSpec.term_instL]
      congr 1
      unfold Metalean.Checker.Value.HeadSpec.instL Metalean.Checker.Value.indHeadSpec
      simp only [Metalean.Ctx.instL_instL, Expr.inst_ind, Expr.inst_sort, Expr.inst_var,
        Level.inst_inst, InstLevel.inst_tuple, List.getElem_map]
    · cases h
  | @ctor ι η s c =>
    unfold denoteCoord at h ⊢
    dsimp only at h ⊢
    cases hd : B.indDecor η with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Bind.bind, Option.bind, Pure.pure, Leap.EndStatement.listToFinFun] at h ⊢
      by_cases hlen : ls.length = ι.nlevels
      · simp only [hlen, ↓reduceDIte, List.length_map, Option.some.injEq] at h ⊢
        subst h
        rw [← Metalean.Checker.Value.HeadSpec.term_instL]
        congr 1
        unfold Metalean.Checker.Value.HeadSpec.instL Metalean.Checker.Value.ctorHeadSpec
        simp only [Metalean.Ctx.instL_append, Metalean.Ctx.instL_instL, Expr.inst_ctor, Expr.inst_ind,
          Expr.inst_var, Ctor.targetIndex_instL, InstLevel.inst_tuple, List.getElem_map]
      · simp [hlen] at h
  | @recr ι η s =>
    unfold denoteCoord at h ⊢
    dsimp only at h ⊢
    cases hd : B.indDecor η with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Bind.bind, Option.bind, Pure.pure] at h ⊢
      by_cases hop : d.onlyProp = true
      · simp only [hop, ↓reduceIte, Leap.EndStatement.listToFinFun] at h ⊢
        by_cases hlen : ls.length = ι.nlevels
        · simp only [hlen, ↓reduceDIte, List.length_map, Option.some.injEq] at h ⊢
          subst h
          rw [← Metalean.Checker.Value.HeadSpec.term_instL, recrHeadSpecWithPerm_instL]
          simp only [Level.inst_zero, List.getElem_map]
        · simp [hlen] at h
      · simp only [hop, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases ls with
        | nil => cases h
        | cons l rest =>
          simp only [List.map_cons, Leap.EndStatement.listToFinFun] at h ⊢
          by_cases hlen : rest.length = ι.nlevels
          · simp only [hlen, ↓reduceDIte, List.length_map, Option.some.injEq] at h ⊢
            subst h
            rw [← Metalean.Checker.Value.HeadSpec.term_instL, recrHeadSpecWithPerm_instL]
            simp only [List.getElem_map]
          · simp [hlen] at h
  | quotTy η =>
    cases ls with
    | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
    | cons u rest =>
      cases rest with
      | cons _ _ => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
      | nil =>
        simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_some,
          Option.some.injEq, List.map] at h ⊢
        subst h
        rw [← Metalean.Checker.Value.HeadSpec.term_instL]
        rfl
  | quotMk η =>
    cases ls with
    | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
    | cons u rest =>
      cases rest with
      | cons _ _ => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
      | nil =>
        simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_some,
          Option.some.injEq, List.map] at h ⊢
        subst h
        rw [← Metalean.Checker.Value.HeadSpec.term_instL]
        rfl
  | quotLift η =>
    cases ls with
    | nil => cases h
    | cons u rest =>
      cases rest with
      | nil => cases h
      | cons v rest2 =>
        cases rest2 with
        | cons _ _ => cases h
        | nil =>
          simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_some,
            Option.some.injEq, List.map] at h ⊢
          subst h
          rw [← Metalean.Checker.Value.HeadSpec.term_instL]
          refine congrArg Metalean.Checker.Value.HeadSpec.term ?_
          simp [Metalean.Checker.Value.HeadSpec.instL, Quot.relType, Quot.compatType,
            Quot.eqApp, Expr.appList, Expr.prop]
  | quotInd η =>
    cases ls with
    | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
    | cons u rest =>
      cases rest with
      | cons _ _ => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
      | nil =>
        simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_some,
          Option.some.injEq, List.map] at h ⊢
        subst h
        rw [← Metalean.Checker.Value.HeadSpec.term_instL]
        rfl

/-! ### 8. `CtxEquiv`, `SubstEquiv`, `localTeleEmb`, and `World.LevelUsesOnly` Helpers -/

/-- Right-inverse renaming `emb : Ren m k` of `Ξ.letSubst : Subst ζ ℓ k m`:
maps each genuine variable in `Ξ.toCtx` back to its position in `Ξ`. -/
def localTeleEmb {ζ : Sigs} {ℓ : Nat} : {k m : Nat} → Leap.EndStatement.LocalContext ζ ℓ k m → Ren m k
  | _, _, .nil => Fin.elim0
  | _, _, .snocVar Ξ _ => Ren.lift (localTeleEmb Ξ)
  | _, _, .snocLet Ξ _ _ => fun v => (localTeleEmb Ξ v).castSucc

theorem localTele_letSubst_emb {ζ : Sigs} {ℓ : Nat} :
    ∀ {k m : Nat} (Ξ : Leap.EndStatement.LocalContext ζ ℓ k m) (v : Var m),
      Ξ.letSubst (localTeleEmb Ξ v) = .var v
  | _, _, .nil, v => v.elim0
  | _, _, .snocVar Ξ _, v => by
    cases v using Fin.lastCases with
    | last => simp [localTeleEmb, LocalContext.letSubst, Ren.lift, Subst.lift]
    | cast w =>
      simp only [localTeleEmb, LocalContext.letSubst, Ren.lift, Fin.val_castSucc]
      rw [dite_eq_left w.isLt, Subst.lift_castSucc, localTele_letSubst_emb Ξ w]
      simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, w.isLt]
  | _, _, .snocLet Ξ _ _, v => by
    simp only [localTeleEmb, LocalContext.letSubst, Subst.extend_castSucc,
      localTele_letSubst_emb Ξ v]

theorem localTele_subst_rename_emb {ζ : Sigs} {ℓ k m : Nat} (Ξ : Leap.EndStatement.LocalContext ζ ℓ k m)
    (e : Expr ζ ℓ m) : (e.rename (localTeleEmb Ξ)).subst Ξ.letSubst = e := by
  rw [Expr.rename_subst]
  have h : Ξ.letSubst.precomp (localTeleEmb Ξ) = Subst.id :=
    funext (localTele_letSubst_emb Ξ)
  rw [h, Expr.subst_id]

theorem levelUsesOnly_toRawUnivDenotes {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L) {ps : List Std.U32} (hnd : ps.Nodup)
    {j : Std.U32} (h : W.LevelUsesOnly j ps) :
    ∃ r : RawLevel ps.length, RawUnivDenotes L.srcLevels ps hnd j r := by
  induction h with
  | zero hz => exact ⟨.zero, .zero (hL.srcLevelsAgree _ _ hz)⟩
  | param hp hmem =>
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    exact ⟨.param ⟨i, hi⟩, .param (hL.srcLevelsAgree _ _ hp) heq⟩
  | succ hs _ ih =>
    obtain ⟨r, hr⟩ := ih hnd
    exact ⟨.succ r, .succ (hL.srcLevelsAgree _ _ hs) hr⟩
  | max hm _ _ ih1 ih2 =>
    obtain ⟨r1, hr1⟩ := ih1 hnd
    obtain ⟨r2, hr2⟩ := ih2 hnd
    exact ⟨.max r1 r2, .max (hL.srcLevelsAgree _ _ hm) hr1 hr2⟩
  | imax hm _ _ ih1 ih2 =>
    obtain ⟨r1, hr1⟩ := ih1 hnd
    obtain ⟨r2, hr2⟩ := ih2 hnd
    exact ⟨.imax r1 r2, .imax (hL.srcLevelsAgree _ _ hm) hr1 hr2⟩

theorem rawUnivDenotes_lvlDenotes {srcLevels : Nat → Option level_ast.Univ}
    {ps : List Std.U32} {hnd : ps.Nodup} {j : Std.U32} {r : RawLevel ps.length} {u : Lvl}
    (hden : RawUnivDenotes srcLevels ps hnd j r) (hev : RawUnivEval srcLevels j u) :
    LvlDenotes ps u ⟦r⟧ := by
  induction hden generalizing u with
  | zero h0 =>
    cases hev with
    | zero _ => intro _ _ _; rfl
    | _ => simp_all
  | @param l p i hp heq =>
    cases hev with
    | param hp' =>
      rw [hp] at hp'; cases hp'
      intro ν φ hmatch
      simpa [Lvl.param, Level.eval, RawLevel.eval, heq] using hmatch i
    | _ => simp_all
  | @succ l a ra hs _ ih =>
    cases hev with
    | @succ _ _ ua hs' ha =>
      rw [hs] at hs'; cases hs'
      intro ν φ hmatch
      have h1 := ih ha ν φ hmatch
      change ua φ + 1 = RawLevel.eval ν ra + 1
      simpa [Level.eval] using h1
    | _ => simp_all
  | @max l a b ra rb hm _ _ ih1 ih2 =>
    cases hev with
    | @max _ _ _ ua ub hm' ha hb =>
      rw [hm] at hm'; cases hm'
      intro ν φ hmatch
      have h1 := ih1 ha ν φ hmatch
      have h2 := ih2 hb ν φ hmatch
      change Nat.max (ua φ) (ub φ) = Nat.max (RawLevel.eval ν ra) (RawLevel.eval ν rb)
      simpa [Level.eval] using congrArg₂ Nat.max h1 h2
    | _ => simp_all
  | @imax l a b ra rb hm _ _ ih1 ih2 =>
    cases hev with
    | @imax _ _ _ ua ub hm' ha hb =>
      rw [hm] at hm'; cases hm'
      intro ν φ hmatch
      have h1 : ua φ = RawLevel.eval ν ra := ih1 ha ν φ hmatch
      have h2 : ub φ = RawLevel.eval ν rb := ih2 hb ν φ hmatch
      change (if ub φ = 0 then 0 else Nat.max (ua φ) (ub φ)) =
        Nat.imax (RawLevel.eval ν ra) (RawLevel.eval ν rb)
      rw [h1, h2]
      unfold Nat.imax
      rfl
    | _ => simp_all

theorem rawUnivDenotes_unique {srcLevels : Nat → Option level_ast.Univ}
    {ps : List Std.U32} {hnd : ps.Nodup} {j : Std.U32} {r₁ r₂ : RawLevel ps.length}
    (h1 : RawUnivDenotes srcLevels ps hnd j r₁) (h2 : RawUnivDenotes srcLevels ps hnd j r₂) :
    r₁ = r₂ := by
  induction h1 generalizing r₂ with
  | zero h0 => cases h2 <;> simp_all
  | @param l p i hp heq =>
    cases h2 with
    | @param _ p' i' hp' heq' =>
      rw [hp] at hp'; cases hp'
      have hidx : i = i' := by
        ext
        exact (List.Nodup.getElem_inj_iff hnd).mp (heq.trans heq'.symm)
      rw [hidx]
    | _ => simp_all
  | succ hs _ ih =>
    cases h2 with
    | succ hs' ha => rw [hs] at hs'; cases hs'; rw [ih ha]
    | _ => simp_all
  | max hm _ _ ih1 ih2 =>
    cases h2 with
    | max hm' ha hb => rw [hm] at hm'; cases hm'; rw [ih1 ha, ih2 hb]
    | _ => simp_all
  | imax hm _ _ ih1 ih2 =>
    cases h2 with
    | imax hm' ha hb => rw [hm] at hm'; cases hm'; rw [ih1 ha, ih2 hb]
    | _ => simp_all

theorem univDenotes_unique {srcLevels : Nat → Option level_ast.Univ}
    {ps : List Std.U32} {hnd : ps.Nodup} {j : Std.U32} {u₁ u₂ : Level ps.length}
    (h1 : UnivDenotes srcLevels ps hnd j u₁) (h2 : UnivDenotes srcLevels ps hnd j u₂) :
    u₁ = u₂ := by
  obtain ⟨r₁, hr₁, rfl⟩ := h1
  obtain ⟨r₂, hr₂, rfl⟩ := h2
  rw [rawUnivDenotes_unique hr₁ hr₂]

/-- Convert the type at position `m` under an arbitrary (not necessarily well-formed!) trailing
telescope `Δ`, using `SubstRen`. -/
theorem defeq_snocConv_append {ζ : Sigs} {E : Env ζ} {ℓ m p : Nat}
    {Γ₀ : Metalean.Ctx ζ ℓ 0 m} {t₁ t₂ : Expr ζ ℓ m} {u : Level ℓ}
    (ht : E[Γ₀] ⊢ t₁ ≡ t₂ : .sort u) (Δ : Metalean.Ctx ζ ℓ (m + 1) p)
    {e₁ e₂ T : Expr ζ ℓ p}
    (hd : E[(Γ₀.snoc t₁) ++ Δ] ⊢ e₁ ≡ e₂ : T) :
    E[(Γ₀.snoc t₂) ++ Δ] ⊢ e₁ ≡ e₂ : T := by
  have hle : m + 1 ≤ p := Δ.le
  have hσ : SubstRen E .all ((Γ₀.snoc t₁) ++ Δ) ((Γ₀.snoc t₂) ++ Δ) Subst.id := fun v => by
    by_cases hv : v.val < m + 1
    · by_cases hvm : v.val = m
      · refine .typed ?_
        rw [Expr.subst_id]
        have hv' : v = (Fin.last m).castLE hle := by ext; simp [hvm]
        rw [hv', Metalean.Checker.Value.Ctx.get_append_wkLE, Ctx.get_last]
        have hget₂ : ((Γ₀.snoc t₂) ++ Δ).get ((Fin.last m).castLE hle) =
            Metalean.Checker.Value.Expr.wkLE hle t₂.wk := by
          rw [Metalean.Checker.Value.Ctx.get_append_wkLE, Ctx.get_last]
        have hwk_eq : E[(Γ₀.snoc t₂) ++ Δ] ⊢
            Metalean.Checker.Value.Expr.wkLE hle t₂.wk ≡
            Metalean.Checker.Value.Expr.wkLE hle t₁.wk : .sort u := by
          simpa [Metalean.Checker.Value.Expr.wkLE_sort] using
            Metalean.Checker.Value.Defeq.wkLE hle Δ (ht.symm.wk t₂)
        have hvar : E[(Γ₀.snoc t₂) ++ Δ] ⊢ .var ((Fin.last m).castLE hle) :
            Metalean.Checker.Value.Expr.wkLE hle t₂.wk := by
          rw [← hget₂]
          refine .var (l := u) ?_
          rw [hget₂]
          exact hwk_eq.left
        exact .defeqDF hwk_eq hvar
      · refine .renamed v rfl ?_
        rw [Expr.subst_id]
        have hvlt : v.val < m := by omega
        have hv' : v = (Fin.castSucc ⟨v.val, hvlt⟩).castLE hle := by ext; simp
        rw [hv', Metalean.Checker.Value.Ctx.get_append_wkLE,
          Metalean.Checker.Value.Ctx.get_append_wkLE,
          Ctx.get_snoc Γ₀ t₁ _ (by simp; omega),
          Ctx.get_snoc Γ₀ t₂ _ (by simp; omega)]
    · refine .renamed v rfl ?_
      rw [Expr.subst_id]
      have hge : m + 1 ≤ v.val := by omega
      have hsame : ∀ {q : Nat} (Δ' : Metalean.Ctx ζ ℓ (m + 1) q) (w : Var q),
          m + 1 ≤ w.val → ((Γ₀.snoc t₁) ++ Δ').get w = ((Γ₀.snoc t₂) ++ Δ').get w := by
        intro q Δ'
        induction Δ' with
        | nil => intro w hw; exact absurd hw (Nat.not_le_of_lt w.isLt)
        | @snoc k' Δ₀ A ih =>
          intro w hw
          cases w using Fin.lastCases with
          | last => simp [Tele.append_snoc, Ctx.get_last]
          | cast w₀ =>
            have hne : w₀.castSucc.val ≠ k' := Nat.ne_of_lt w₀.isLt
            simp only [Tele.append_snoc, Ctx.get_snoc _ _ _ hne]
            exact congrArg Expr.wk (ih w₀ hw)
      exact (hsame Δ v hge).symm
  simpa using DefeqR.substRen hσ hd

/-- Transport `ExprDenotes` across a convertible `snocVar` binder (`d₁` → `d₂`) with identical
`letSubst` and no well-formedness assumption on nested local binders. -/
theorem exprDenotes_snocVar_conv {L : LogicalWorld} {k m : Nat}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k m} {d₁ d₂ : Expr L.ζ L.ps.length k}
    {u : Level L.ps.length}
    (hd : L.E[Ξ.toCtx] ⊢ d₁.subst Ξ.letSubst ≡ d₂.subst Ξ.letSubst : .sort u)
    {φ : Std.U32 → Option (Var (k + 1))} {e : Std.U32} {r : Expr L.ζ L.ps.length (k + 1)}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (Ξ.snocVar d₁) φ e r) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (Ξ.snocVar d₂) φ e r := by
  have hgen : ∀ {k' m' : Nat} {Ξ₁ Ξ₂ : Leap.EndStatement.LocalContext L.ζ L.ps.length k' m'}
      {φ' : Std.U32 → Option (Var k')} {e' : Std.U32} {r' : Expr L.ζ L.ps.length k'},
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ₁ φ' e' r' →
      Ξ₁.letSubst = Ξ₂.letSubst →
      (∃ Δ : Metalean.Ctx L.ζ L.ps.length (m + 1) m',
        Ξ₁.toCtx = (Ξ.toCtx.snoc (d₁.subst Ξ.letSubst)) ++ Δ ∧
        Ξ₂.toCtx = (Ξ.toCtx.snoc (d₂.subst Ξ.letSubst)) ++ Δ) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ₂ φ' e' r' := by
    intro k' m' Ξ₁ Ξ₂ φ' e' r' h
    induction h with
    | bound hlt h => intro _ _; exact .bound hlt h
    | free h hf => intro _ _; exact .free h hf
    | sort h hu => intro _ _; exact .sort h hu
    | const h h1 h2 h3 h4 => intro _ _; exact .const h h1 h2 h3 h4
    | app h _ _ ih1 ih2 => intro hl hc; exact .app h (ih1 hl hc) (ih2 hl hc)
    | @lam _ _ Ξ₁' _ _ _ _ t' _ h _ _ ih1 ih2 =>
      intro hl ⟨Δ, h1, h2⟩
      refine .lam h (ih1 hl ⟨Δ, h1, h2⟩) (ih2 (by simp [LocalContext.letSubst, hl]) ?_)
      refine ⟨Δ.snoc (t'.subst Ξ₁'.letSubst), ?_, ?_⟩
      · simp [LocalContext.toCtx, h1, Tele.append_snoc]
      · simp [LocalContext.toCtx, h2, hl, Tele.append_snoc]
    | @pi _ _ Ξ₁' _ _ _ _ t' _ h _ _ ih1 ih2 =>
      intro hl ⟨Δ, h1, h2⟩
      refine .pi h (ih1 hl ⟨Δ, h1, h2⟩) (ih2 (by simp [LocalContext.letSubst, hl]) ?_)
      refine ⟨Δ.snoc (t'.subst Ξ₁'.letSubst), ?_, ?_⟩
      · simp [LocalContext.toCtx, h1, Tele.append_snoc]
      · simp [LocalContext.toCtx, h2, hl, Tele.append_snoc]
    | letE h _ _ _ ih1 ih2 ih3 =>
      intro hl ⟨Δ, h1, h2⟩
      exact .letE h (ih1 hl ⟨Δ, h1, h2⟩) (ih2 hl ⟨Δ, h1, h2⟩)
        (ih3 (by simp [LocalContext.letSubst, hl]) ⟨Δ, h1, h2⟩)
    | natLit h h1 => intro _ _; exact .natLit h h1
    | strLit h h1 => intro _ _; exact .strLit h h1
    | proj h h1 h2 h3 h4 hlt h5 _ hs h6 h7 ih =>
      intro hl ⟨Δ, h1', h2'⟩
      refine .proj h h1 h2 h3 h4 hlt h5 (ih hl ⟨Δ, h1', h2'⟩) ?_ h6 h7
      rw [h2', ← hl]
      rw [h1'] at hs
      exact defeq_snocConv_append hd Δ hs
  exact hgen hden rfl ⟨.nil, rfl, rfl⟩

/-- Inversion of `ExprProjTeleOK` on a `.Proj` node without dependent-elimination unification
on `canonicalProjTerm`'s motive lambda. -/
theorem ExprProjTeleOK.proj_inv {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ℓ n : Nat}
    {e owner idx s : Std.U32} {s' : Expr ζ ℓ n}
    {occ : Occurrence} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps_raw : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors sSort c).nfields ⊕ Fin (ι.ctors sSort c).nrecFields}
    {dec : IndBlockDecor E η}
    (hnd : nodes e.val = some (.Proj owner idx s))
    (hres : B.resolve owner = some occ)
    (hco : B.coord occ = some (.ind η sSort))
    (hdec : B.indDecor η = some dec)
    (hc : ∀ c' : Fin (ι.nctors sSort), c' = c)
    (hpt : ExprProjTeleOK E B nodes e
      (Metalean.Checker.Value.canonicalProjTerm E η (Head.here.map pre.sigs)
        sSort c hi ls v ps_raw fieldIdx s')) :
    ExprProjTeleOK E B nodes s s' ∧
    PropProjTelescopeOK E (pre := pre) η sSort c hi ls dec idx.val := by
  generalize ht : Metalean.Checker.Value.canonicalProjTerm E η (Head.here.map pre.sigs)
      sSort c hi ls v ps_raw fieldIdx s' = t at hpt
  cases hpt with
  | @proj ι₂ η₂ _ _ _ _ _ _ s₂' occ₂ sSort₂ c₂ hi₂ ls₂ v₂ ps₂ fieldIdx₂ dec₂
      hnd₂ hres₂ hco₂ hdec₂ _ _ _ hs₂ hpt₂ =>
    rw [hnd] at hnd₂; cases hnd₂
    rw [hres] at hres₂; cases hres₂
    rw [hco] at hco₂; cases hco₂
    rw [hdec] at hdec₂; cases hdec₂
    obtain rfl : c = c₂ := (hc c₂).symm
    obtain rfl : hi = hi₂ := Subsingleton.elim hi hi₂
    simp only [Metalean.Checker.Value.canonicalProjTerm, Metalean.Checker.Value.derivedProjTerm,
      Expr.recr.injEq, heq_eq_eq, true_and] at ht
    obtain ⟨hls, _, _, _, _, hs'⟩ := ht
    subst hls; subst hs'
    exact ⟨hs₂, hpt₂⟩
  | bound hnd₂ | free hnd₂ | sort hnd₂ | const hnd₂ | natLit hnd₂ | strLit hnd₂
  | app hnd₂ _ _ | lam hnd₂ _ _ | pi hnd₂ _ _ | letE hnd₂ _ _ _ =>
    rw [hnd] at hnd₂; cases hnd₂

/-! ### 9. Syntactic Π-Chain (`NodesHasPis` / `ValHasPis`) and `Below 0` Substitution -/

theorem NodesHasPis.mono {nodes : Nat → Option expr_ast.Node} {k₁ k₂ : Nat} {e : Std.U32}
    (hle : k₁ ≤ k₂) (h : NodesHasPis nodes k₂ e) : NodesHasPis nodes k₁ e := by
  induction k₁ generalizing k₂ e with
  | zero => exact .zero
  | succ k₁ ih =>
    cases h with
    | zero => omega
    | succ hnd hb => exact .succ hnd (ih (Nat.le_of_succ_le_succ hle) hb)

private theorem ctx_lam_ne_forallE {ζ : Sigs} {ℓ a b : Nat}
    (Δ : Metalean.Ctx ζ ℓ a b) (body : Expr ζ ℓ b)
    (hbody : ∀ D B, body ≠ .forallE D B) (D : Expr ζ ℓ a) (B : Expr ζ ℓ (a + 1)) :
    Δ.lam body ≠ .forallE D B := by
  induction Δ with
  | nil => exact hbody D B
  | snoc _ t ih => exact ih (.lam t body) (fun _ _ h => by cases h)

private theorem denoteCoord_ne_forallE {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {ℓ : Nat} {rc : RoleCoord (ζ := ζ)} {us : List (Level ℓ)}
    {D : Expr ζ ℓ 0} {B' : Expr ζ ℓ 1}
    (h : denoteCoord E B rc us = some (.forallE D B')) : False := by
  cases rc with
  | const _ nl η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h
    obtain ⟨_, _, heq⟩ := h; cases heq
  | ind η s =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h
    obtain ⟨ls, _, heq⟩ := h
    exact ctx_lam_ne_forallE _ _ (fun _ _ hc => by cases hc) D B' heq
  | ctor η s c =>
    simp only [denoteCoord, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
    obtain ⟨d, _, ls, _, heq⟩ := h
    exact ctx_lam_ne_forallE _ _ (fun _ _ hc => by cases hc) D B' heq
  | recr η s =>
    simp only [denoteCoord, Bind.bind, Option.bind_eq_some_iff, Pure.pure] at h
    obtain ⟨d, _, hrest⟩ := h
    by_cases hop : d.onlyProp = true
    · simp only [hop, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at hrest
      obtain ⟨ls, _, heq⟩ := hrest
      exact ctx_lam_ne_forallE _ _ (fun _ _ hc => by cases hc) D B' heq
    · simp only [hop, Bool.false_eq_true, ↓reduceIte] at hrest
      cases us with
      | nil => cases hrest
      | cons l rest =>
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at hrest
        obtain ⟨ls, _, heq⟩ := hrest
        exact ctx_lam_ne_forallE _ _ (fun _ _ hc => by cases hc) D B' heq
  | quotTy η =>
    cases us with
    | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
    | cons u rest =>
      cases rest with
      | cons _ _ => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
      | nil =>
        simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_some,
          Option.some.injEq] at h
        exact ctx_lam_ne_forallE _ _ (fun _ _ hc => by cases hc) D B' h
  | quotMk η =>
    cases us with
    | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
    | cons u rest =>
      cases rest with
      | cons _ _ => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
      | nil =>
        simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_some,
          Option.some.injEq] at h
        exact ctx_lam_ne_forallE _ _ (fun _ _ hc => by cases hc) D B' h
  | quotLift η =>
    cases us with
    | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
    | cons u rest =>
      cases rest with
      | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
      | cons v rest2 =>
        cases rest2 with
        | cons _ _ => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
        | nil =>
          simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_some,
            Option.some.injEq] at h
          exact ctx_lam_ne_forallE _ _ (fun _ _ hc => by cases hc) D B' h
  | quotInd η =>
    cases us with
    | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
    | cons u rest =>
      cases rest with
      | cons _ _ => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
      | nil =>
        simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_some,
          Option.some.injEq] at h
        exact ctx_lam_ne_forallE _ _ (fun _ _ hc => by cases hc) D B' h

private theorem litC_ne_forallE {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {ℓ : Nat} {k : Lean.Name} {us : List (Level ℓ)} {D : Expr ζ ℓ 0} {B' : Expr ζ ℓ 1}
    (h : litC E B k us = some (.forallE D B')) : False := by
  unfold litC at h
  simp only [Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨rc, _, hden⟩ := h
  exact denoteCoord_ne_forallE hden

private theorem litN_ne_forallE {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {ℓ : Nat} {k : Nat} {D : Expr ζ ℓ 0} {B' : Expr ζ ℓ 1}
    (h : litN E B k = some (.forallE D B')) : False := by
  cases k with
  | zero => exact litC_ne_forallE h
  | succ k' =>
    simp only [litN, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
    obtain ⟨_, _, _, _, heq⟩ := h; cases heq

private theorem litS_ne_forallE {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {ℓ : Nat} {s : String} {D : Expr ζ ℓ 0} {B' : Expr ζ ℓ 1}
    (h : litS E B s = some (.forallE D B')) : False := by
  simp only [litS, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
  obtain ⟨_, _, _, _, heq⟩ := h; cases heq

private theorem wkClosed_eq_forallE {ζ : Sigs} {ℓ n : Nat}
    {t : Expr ζ ℓ 0} {D : Expr ζ ℓ n} {B' : Expr ζ ℓ (n + 1)}
    (h : (t.wkClosed : Expr ζ ℓ n) = .forallE D B') : ∃ D0 B0, t = .forallE D0 B0 := by
  rw [← Expr.subst_closed (σ := Fin.elim0) t] at h
  cases t with
  | forallE D0 B0 => exact ⟨D0, B0, rfl⟩
  | var v => exact v.elim0
  | sort _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | ind _ _ _ _ _ | ctor _ _ _ _ _ _ _
  | recr _ _ _ _ _ _ _ _ | quot _ _ _ | quotMk _ _ _ _ | quotLift _ _ _ _ _ _ _
  | quotInd _ _ _ _ _ _ =>
    simp at h

theorem exprDenotes_pi_node {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
    {ps : List Std.U32} {hnd : ps.Nodup} {k m : Nat}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length k m} {φ : Std.U32 → Option (Var k)}
    {e : Std.U32} {D : Expr ζ ps.length k} {B' : Expr ζ ps.length (k + 1)}
    (hden : ExprDenotes E .all B nodes srcLevels ps hnd Ξ φ e (.forallE D B')) :
    ∃ d b, nodes e.val = some (.Pi d b) ∧
      ExprDenotes E .all B nodes srcLevels ps hnd Ξ φ d D ∧
      ExprDenotes E .all B nodes srcLevels ps hnd (Ξ.snocVar D) (Leap.EndStatement.liftFree φ) b B' := by
  generalize hr : (Expr.forallE D B') = r at hden
  cases hden with
  | pi hndP hd hb =>
    cases hr
    exact ⟨_, _, hndP, hd, hb⟩
  | const _ _ _ _ hdc =>
    obtain ⟨D0, B0, rfl⟩ := wkClosed_eq_forallE hr.symm
    exact absurd hdc denoteCoord_ne_forallE
  | natLit _ hln =>
    obtain ⟨D0, B0, rfl⟩ := wkClosed_eq_forallE hr.symm
    exact absurd hln litN_ne_forallE
  | strLit _ hls =>
    obtain ⟨D0, B0, rfl⟩ := wkClosed_eq_forallE hr.symm
    exact absurd hls litS_ne_forallE
  | proj _ _ _ _ _ _ _ _ _ _ _ =>
    simp [Metalean.Checker.Value.canonicalProjTerm, Metalean.Checker.Value.derivedProjTerm] at hr
  | bound _ _ | free _ _ | sort _ _ | app _ _ _ | lam _ _ _ | letE _ _ _ _ =>
    cases hr

theorem exprDenotes_nodesHasPis_of_pi {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
    {ps : List Std.U32} {hnd : ps.Nodup} {k b : Nat}
    (Δ : Metalean.Ctx ζ ps.length k b) (ret : Expr ζ ps.length b) :
    ∀ {m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length k m} {φ : Std.U32 → Option (Var k)} {e : Std.U32},
      ExprDenotes E .all B nodes srcLevels ps hnd Ξ φ e (Δ.pi ret) →
      NodesHasPis nodes (b - k) e := by
  have hgen : ∀ {b : Nat} (Δ : Metalean.Ctx ζ ps.length k b) (ret : Expr ζ ps.length b) (r : Nat),
      (∀ {m' : Nat} {Ξ' : Leap.EndStatement.LocalContext ζ ps.length b m'} {φ' : Std.U32 → Option (Var b)} {e' : Std.U32},
        ExprDenotes E .all B nodes srcLevels ps hnd Ξ' φ' e' ret → NodesHasPis nodes r e') →
      ∀ {m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length k m} {φ : Std.U32 → Option (Var k)} {e : Std.U32},
        ExprDenotes E .all B nodes srcLevels ps hnd Ξ φ e (Δ.pi ret) →
        NodesHasPis nodes ((b - k) + r) e := by
    intro b Δ
    induction Δ with
    | nil =>
      intro ret r hret _ _ _ _ hden
      simpa using hret hden
    | @snoc n Δ₀ t ih =>
      intro ret r hret m Ξ φ e hden
      have hle : k ≤ n := Δ₀.le
      have h1 := ih (.forallE t ret) (r + 1) (fun {_ _ _ _} hd => by
        obtain ⟨d, b_nd, hndP, _, hb⟩ := exprDenotes_pi_node hd
        exact .succ hndP (hret hb)) hden
      have hEq : (n - k) + (r + 1) = (n + 1 - k) + r := by omega
      exact hEq ▸ h1
  intro m Ξ φ e hden
  simpa using hgen Δ ret 0 (fun _ => .zero) hden

theorem derives_eval_pi_L {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {Δ : Ctx} {σ : CEnv} {e d b : Std.U32} {v : CVal}
    (hL : WorldAgreesC W g K L) (hnd : L.nodes e.val = some (.Pi d b))
    (hev : Derives W Δ (.eval σ e v)) :
    ∃ σ', v = .pi d σ' b ∧ W.node e = some (.Pi d b) ∧ Agree W e σ σ' ∧ σ'.Restricts σ := by
  generalize hf : Form.eval σ e v = f at hev
  cases hev with
  | pi hndW ha hr =>
    cases hf
    have hL' := hL.nodesAgree _ _ hndW
    rw [hnd] at hL'; cases hL'
    exact ⟨_, rfl, hndW, ha, hr⟩
  | bound hndW _ | free hndW _ | sort hndW _ _ | const hndW _ _ _
  | nat hndW | str hndW | lam hndW _ _ | app hndW _ _ _ | letE hndW _ _ | proj hndW _ _ =>
    cases hf
    have hL' := hL.nodesAgree _ _ hndW
    rw [hnd] at hL'; cases hL'
  | _ => cases hf

theorem derives_whnf_pi {W : World} {Δ : Ctx} {d b : Std.U32} {σ : CEnv} {P : CVal}
    (hwh : Derives W Δ (.whnf (.pi d σ b) P)) : P = .pi d σ b := by
  generalize hf : Form.whnf (.pi d σ b) P = f at hwh
  cases hwh with
  | whnfRefl => cases hf; rfl
  | whnfStep hstep _ =>
    cases hf
    generalize hfs : Form.step (.pi d σ b) _ = fs at hstep
    cases hstep <;> cases hfs
  | _ => cases hf

theorem derives_inst_pi_L {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {Δ : Ctx} {d b : Std.U32} {σ : CEnv} {a τ : CVal} {k : Nat}
    (hL : WorldAgreesC W g K L) (hpis : NodesHasPis L.nodes k b)
    (hinst : Derives W Δ (.inst (.pi d σ b) a τ)) :
    ValHasPis L.nodes k τ := by
  cases k with
  | zero => trivial
  | succ k' =>
    cases hpis with
    | succ hndP hb =>
      generalize hf : Form.inst (.pi d σ b) a τ = f at hinst
      cases hinst with
      | instPi hev =>
        cases hf
        obtain ⟨σ', rfl, _⟩ := derives_eval_pi_L hL hndP hev
        exact hb
      | _ => cases hf

theorem derives_constType_hasPis {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {Δ : Ctx} {cname : Std.U32} {us : List Lvl} {T : CVal}
    {cd : DeclInfo} {k : Nat}
    (hL : WorldAgreesC W g K L) (hdecl : W.decl cname = some cd)
    (hpis : NodesHasPis L.nodes k cd.ty) (hCT : Derives W Δ (.constType cname us T)) :
    ValHasPis L.nodes k T := by
  cases k with
  | zero => trivial
  | succ k' =>
    cases hpis with
    | succ hndP hb =>
      generalize hf : Form.constType cname us T = f at hCT
      cases hCT with
      | constType hdecl' _ _ hev =>
        cases hf
        rw [hdecl] at hdecl'; cases hdecl'
        obtain ⟨σ', rfl, _⟩ := derives_eval_pi_L hL hndP hev
        exact hb
      | _ => cases hf

theorem derives_instMany_hasPis {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {Δ : Ctx} {T R : CVal} {xs : List CVal} {k : Nat}
    (hL : WorldAgreesC W g K L)
    (hIM : Derives W Δ (.instMany T xs R))
    (hpis : ValHasPis L.nodes (xs.length + k) T) :
    ValHasPis L.nodes k R := by
  induction xs generalizing T with
  | nil =>
    generalize hf : Form.instMany T List.nil R = f at hIM
    cases hIM with
    | instManyNil => cases hf; simpa using hpis
    | _ => cases hf
  | cons a rest ih =>
    generalize hf : Form.instMany T (a :: rest) R = f at hIM
    cases hIM with
    | instManyCons hwh _ hinst hrest =>
      cases hf
      have hlen : (a :: rest).length + k = (rest.length + k) + 1 := by simp; omega
      rw [hlen] at hpis
      cases T with
      | pi d σ b =>
        have hPeq := derives_whnf_pi hwh
        subst hPeq
        exact ih hrest (derives_inst_pi_L hL hpis hinst)
      | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | lamType _ _ _ | unused =>
        cases hpis
    | _ => cases hf

private theorem applyArgs_subst {ζ : Sigs} {ℓ n m : Nat}
    (h : Expr ζ ℓ n) (args : List (Expr ζ ℓ n)) (sub : Subst ζ ℓ n m) :
    (applyArgs h args).subst sub = applyArgs (h.subst sub) (args.map (Expr.subst sub)) := by
  induction args generalizing h with
  | nil => rfl
  | cons a rest ih => simpa [applyArgs, Expr.subst_app] using ih (.app h a)

private theorem cenv_below_cell {k : Nat} {σ : CEnv} (hσ : σ.Below k) {i : Nat} {v : CVal}
    (hc : σ.cell i = some v) : v.Below k := by
  cases hσ with
  | @mk s cells hcells =>
    simp only [CEnv.cell, CEnv.cells] at hc
    cases hget : cells[i]? with
    | none => simp [hget] at hc
    | some opt =>
      simp [hget] at hc
      subst hc
      exact hcells v (List.mem_of_getElem? hget)

/-- Substituting a well-typed `SubstWF` into a `RepC` value with `v.Below 0` (no rigid variables)
preserves `RepC` for any target assignment `ρ₂` matching `ρ₁.loc` under `sub` (used by
`sound_appFullLamClosed`). -/
theorem repC_subst_of_below_zero {W : World} {L : LogicalWorld}
    {n m : Nat} {Γ₁ : Metalean.Ctx L.ζ L.ps.length 0 n} {Γ₂ : Metalean.Ctx L.ζ L.ps.length 0 m}
    {ρ₁ : VarMap L.ζ L.ps.length n} {ρ₂ : VarMap L.ζ L.ps.length m}
    {sub : Subst L.ζ L.ps.length n m} (hsub : L.E[Γ₂] ⊢ sub ⊣ Γ₁)
    (hlocSub : ∀ idx e, ρ₁.loc idx = some e → ρ₂.loc idx = some (e.subst sub))
    {v : CVal} {e : Expr L.ζ L.ps.length n}
    (hb : v.Below 0) (hr : RepC W L Γ₁ ρ₁ v e) :
    RepC W L Γ₂ ρ₂ v (e.subst sub) := by
  have hLSR : SubstRen L.E .all Γ₁ Γ₂ sub := fun w => .typed (hsub w)
  have hfm_comp : ∀ {k} {φ : Std.U32 → Option (Var k)} {sub₀ : Subst L.ζ L.ps.length k n},
      FreeMapSound ρ₁.loc φ sub₀ → FreeMapSound ρ₂.loc φ (Subst.comp sub₀ sub) := by
    intro k φ sub₀ hfm fv w hφ
    exact hlocSub fv.val (sub₀ w) (hfm fv w hφ)
  refine (@RepC.rec W L n Γ₁ ρ₁
    (fun h e _ => h.Below 0 → CHeadRep W L Γ₂ ρ₂ h (e.subst sub))
    (fun v e _ => v.Below 0 → RepC W L Γ₂ ρ₂ v (e.subst sub))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v e hr) hb
  · intro lvl ty x _ _ _ hbh
    cases hbh with | rigid hlt _ => omega
  · intro lid idx ty val e₀ T₀ hγ _ heT ih hbh
    cases hbh with
    | loc hty =>
      exact .loc (hlocSub idx e₀ hγ) (ih hty) (heT.substitution hsub)
  · intro cname us cls occ rc ls t h1 h2 h3 h4 _
    rw [Expr.wkClosed_subst]
    exact CHeadRep.const h1 h2 h3 h4
  · intro ι η owner field recv recv' occ sSort c hi ls v_l ps_raw fieldIdx dec
      h1 h2 h3 h4 hlt h5 _ h6 h7 h8 h9 ih hbh
    cases hbh with
    | proj hbr =>
      rw [Metalean.Checker.Value.canonicalProjTerm_subst]
      have h6' : L.E[Γ₂] ⊢ recv'.subst sub : .ind η sSort ls (fun p => (ps_raw p).subst sub) hi.elim := by
        have hs := h6.substitution hsub
        have hind : (fun i => (hi.elim i : Expr L.ζ L.ps.length n).subst sub) = hi.elim :=
          funext fun i => hi.elim i
        simpa [Expr.subst_ind, hind] using hs
      exact .proj h1 h2 h3 h4 hlt h5 (ih hbr) h6' h7 h8 h9
  · intro fn e _ ih hbh
    cases hbh with | stuck hbf => exact .stuck (ih hbf)
  · intro v ty e T _ _ heT ihv iht hbh
    cases hbh with
    | letVal hbv hbt => exact .letVal (ihv hbv) (iht hbt) (heT.substitution hsub)
  · intro u lv h1 _; exact .sort h1
  · intro k t h1 _; rw [Expr.wkClosed_subst]; exact RepC.nat h1
  · intro e s t h1 h2 _; rw [Expr.wkClosed_subst]; exact RepC.str h1 h2
  · intro h args h' args' _ hlen _ ihh iha hbv
    cases hbv with
    | neutral hbh hba =>
      rw [applyArgs_subst]
      refine .neutral (ihh hbh) (by simpa using hlen) (fun i hi => ?_)
      simpa using iha i hi (hba _ (List.getElem_mem hi))
  · intro dom body σ ps₀ hnd₀ k m₀ Ξ φ ls sub₀ d' b vals h1 h2 hfm hcb h3 _ h5 hp5 h6 hp6 ih hbv
    cases hbv with
    | lam hσ =>
      have het : Metalean.Checker.Value.EnvTyped L.E Γ₂ (Subst.comp sub₀ sub) := fun w =>
        let ⟨T, hT⟩ := h2 w; ⟨T.subst sub, hT.substitution hsub⟩
      simp only [Expr.subst_lam, Expr.subst_subst, Subst.lift_comp]
      exact RepC.lam vals h1 het (hfm_comp hfm) hcb h3 (fun i hi hs => by
        simpa [Subst.comp] using ih i hi hs (cenv_below_cell hσ (h3 i hi hs))) h5 hp5 h6 hp6
  · intro dom body σ ps₀ hnd₀ k m₀ Ξ φ ls sub₀ d' b vals h1 h2 hfm hcb h3 _ h5 hp5 h6 hp6 ih hbv
    cases hbv with
    | pi hσ =>
      have het : Metalean.Checker.Value.EnvTyped L.E Γ₂ (Subst.comp sub₀ sub) := fun w =>
        let ⟨T, hT⟩ := h2 w; ⟨T.subst sub, hT.substitution hsub⟩
      simp only [Expr.subst_forallE, Expr.subst_subst, Subst.lift_comp]
      exact RepC.pi vals h1 het (hfm_comp hfm) hcb h3 (fun i hi hs => by
        simpa [Subst.comp] using ih i hi hs (cenv_below_cell hσ (h3 i hi hs))) h5 hp5 h6 hp6
  · intro dom body σ ps₀ hnd₀ k m' Ξ' φ ls sub₀ D₀ b B vals _ h1 h2 hfm hcb h3 _ h5 hp5 h6 ihd ih hbv
    cases hbv with
    | lamType hd hσ =>
      have het : Metalean.Checker.Value.EnvTyped L.E Γ₂ (Subst.comp sub₀ sub) := fun w =>
        let ⟨T, hT⟩ := h2 w; ⟨T.subst sub, hT.substitution hsub⟩
      have h6' : L.E[Γ₂.snoc (D₀.subst sub)] ⊢ (b{ls}).subst (Subst.comp sub₀ sub).lift : B.subst sub.lift := by
        simpa [Expr.subst_subst, Subst.lift_comp] using DefeqR.substRen hLSR.lift h6
      rw [Expr.subst_forallE]
      exact RepC.lamType vals (ihd hd) h1 het (hfm_comp hfm) hcb h3 (fun i hi hs => by
        simpa [Subst.comp] using ih i hi hs (cenv_below_cell hσ (h3 i hi hs))) h5 hp5 h6'

theorem repC_inst_of_below_zero {W : World} {L : LogicalWorld}
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D a' : Expr L.ζ L.ps.length n}
    {ρ₁ : VarMap L.ζ L.ps.length (n + 1)} {ρ₂ : VarMap L.ζ L.ps.length n}
    (hloc : ρ₁.loc = ρ₂.wk.loc)
    (hΓ : L.E[Γ] ⊢ ok) (ha' : L.E[Γ] ⊢ a' : D)
    {v : CVal} {e : Expr L.ζ L.ps.length (n + 1)}
    (hb : v.Below 0) (hr : RepC W L (Γ.snoc D) ρ₁ v e) :
    RepC W L Γ ρ₂ v (e.inst a') := by
  refine repC_subst_of_below_zero (SubstWF.inst hΓ ha') (fun idx e₀ he₀ => ?_) hb hr
  rw [hloc] at he₀
  simp only [VarMap.wk] at he₀
  cases hy : ρ₂.loc idx with
  | none => simp [hy] at he₀
  | some y =>
    simp [hy] at he₀; subst he₀
    change some y = some (y.wk.inst a')
    rw [Expr.inst_wk]

end Layered.Nbe.Sound
