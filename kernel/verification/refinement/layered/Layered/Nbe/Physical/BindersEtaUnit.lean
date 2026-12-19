import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesE
import Layered.Nbe.Physical.InvBatchE
import Layered.Nbe.Physical.PureHelpers
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L014_0
import SessionTheory.ListLemmas

/-!
# Batch E (3/4): Binders, Eta, Structure Eta, and Unit Conversion Step Proofs

Proves the `Proof.Core.body` step theorems for the 15 binder/eta/unit components of `Proof.Core`:
1. `conv_pis_loop_step` (`ConvPisLoopSpec`)
2. `conv_pis_closure_step` (`ConvPisClosureSpec`)
3. `conv_pis_step` (`ConvPisSpec`)
4. `body_type_step` (`BodyTypeSpec`)
5. `conv_lambdas_loop_step` (`ConvLambdasLoopSpec`)
6. `conv_lambdas_closure_step` (`ConvLambdasClosureSpec`)
7. `conv_lambdas_step` (`ConvLambdasSpec`)
8. `conv_eta_closure_step` (`ConvEtaClosureSpec`)
9. `conv_eta_step` (`ConvEtaSpec`)
10. `conv_structure_fields_loop_step` (`ConvStructureFieldsLoopSpec`)
11. `conv_structure_fields_step` (`ConvStructureFieldsSpec`)
12. `conv_structure_eta_loop_step` (`ConvStructureEtaLoopSpec`)
13. `conv_structure_eta_closure_step` (`ConvStructureEtaClosureSpec`)
14. `conv_structure_eta_step` (`ConvTypesSpec`)
15. `conv_unit_step` (`ConvTypesSpec`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

open Kernel.nbe
open Layered.Nbe

/-! ### Local Helpers -/

private theorem withD_rd (en : nbe.Engine) (d' : U32) :
    EngineRd { en with d := d' } = EngineRd en := rfl

private theorem failure_withD_be {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {f : nbe.Fail}
    (d : U32) (failure : FailureIn W G Δ en f) : FailureIn W G Δ { en with d := d } f :=
  FailureIn.of_rd_failure (u := f) (u' := f) rfl rfl failure

private theorem next_fresh_depth_be {e e' : nbe.Engine} {v x : nbe.V} {d : U32}
    (fresh : e.fresh e.d v = ok (x, e')) (depth : lift (e'.d.wrapping_add 1#u32) = ok d)
    (same : e'.d = e.d) : d.val = e.d.val + 1 := by
  rw [← Result.ok_injective depth]
  rw [same]
  exact Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits fresh)

private theorem EnginePost.trans_withD {W G Δ G1 G2} {en e1 e2 : nbe.Engine} {d1 : U32}
    (h1 : EnginePost W G Δ en e1 G1)
    (h2 : EnginePost W G1 Δ { e1 with d := d1 } e2 G2) :
    EnginePost W G Δ en { e2 with d := en.d } G2 :=
  { inv := Inv.withD h2.inv en.d
    ext := h1.ext.trans h2.ext
    ghost := h1.ghost.trans h2.ghost h1.ext
    sameEnv := h2.sameEnv.trans h1.sameEnv
    sameT := h2.sameT.trans h1.sameT
    samePacked := h2.samePacked.trans h1.samePacked
    sameExtra := h2.sameExtra.trans h1.sameExtra
    sameDeclMeta := h2.sameDeclMeta.trans h1.sameDeclMeta
    sameKnown := h2.sameKnown.trans h1.sameKnown
    sameLocalsVec := h2.sameLocalsVec.trans h1.sameLocalsVec
    sameContext := h2.sameContext.trans h1.sameContext
    sameGeneration := h2.sameGeneration.trans h1.sameGeneration
    sameParams := h2.sameParams.trans h1.sameParams
    sameScope := h2.sameScope.trans h1.sameScope
    sameUnsafe := h2.sameUnsafe.trans h1.sameUnsafe
    sameSynContext := h2.sameSynContext.trans h1.sameSynContext
    sameD := rfl
    sameNative := h2.sameNative.trans h1.sameNative
    sameVerdictKnown := h2.sameVerdictKnown.trans h1.sameVerdictKnown
    effect := h1.effect.trans
      ⟨h2.effect.idle, h2.effect.wasIdle, h2.effect.trial, h2.effect.active, h2.effect.fresh⟩ h1.ext h2.ext h2.ghost }

private theorem EnginePost.withD_self {W G Δ G1} {en e1 : nbe.Engine}
    (h1 : EnginePost W G Δ en e1 G1) :
    EnginePost W G Δ en { e1 with d := en.d } G1 := by
  have heq : { e1 with d := en.d } = e1 := by
    have hd := h1.sameD
    cases e1; simp_all
  rw [heq]; exact h1

private theorem usize_cast_u32_val_be (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  change (BitVec.setWidth System.Platform.numBits x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have h1 : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  have h2 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have h3 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) h2
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h3)

private theorem u32_cast_usize_val_be {f : Usize} (hf : f.val < 2 ^ 32) :
    (UScalar.cast .U32 f).val = f.val := by
  change (BitVec.setWidth 32 f.bv).toNat = f.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt hf

private theorem vec_index_usize_be {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i hget
    cases Result.ok_injective h
    simpa [alloc.vec.Vec.getElem?_Nat_eq] using hget

private theorem range_next_usize_be {iter iter1 : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter1)) :
    (o = none ∧ iter.start.val ≥ iter.«end».val) ∨
    (o = some iter.start ∧ iter.start.val < iter.«end».val ∧
      iter1.start.val = iter.start.val + 1 ∧ iter1.«end» = iter.«end») := by
  have hs := Leap.Refinement.Models.range_next_usize_spec h
  by_cases hlt : iter.start.val < iter.«end».val
  · obtain ⟨ho, hs', he'⟩ := hs.1 hlt
    exact .inr ⟨ho, hlt, hs', he'⟩
  · have hge : iter.«end».val ≤ iter.start.val := Nat.le_of_not_lt hlt
    obtain ⟨ho, _⟩ := hs.2 hge
    exact .inl ⟨ho, hge⟩

private theorem LocalTable.Grows.refl (L : LocalTable) : LocalTable.Grows L L :=
  fun _ _ _ h => h

private theorem LocalTable.Grows.trans {L1 L2 L3 : LocalTable}
    (h12 : LocalTable.Grows L1 L2) (h23 : LocalTable.Grows L2 L3) :
    LocalTable.Grows L1 L3 :=
  fun c i l h => h23 c i l (h12 c i l h)

private theorem origin_allows_rescope {o : LocalOrigin} {Δ : Ctx} {ps sc u pa}
    (h : o.Allows Δ) : o.Allows (Δ.rescope ps sc u pa) := by
  cases o <;> exact h

private theorem v_eq_iff_be {x y : nbe.V} {b : Bool}
    (h : nbe.V.Insts.CoreCmpPartialEqV.eq x y = ok b) : b = true ↔ x = y := by
  unfold nbe.V.Insts.CoreCmpPartialEqV.eq at h
  cases Result.ok_injective h
  exact decide_eq_true_iff

private theorem v_ne_iff_be {x y : nbe.V} {b : Bool}
    (h : core.cmp.PartialEq.ne.trait_default nbe.V.Insts.CoreCmpPartialEqV x y = ok b) :
    b = true ↔ x ≠ y := by
  unfold core.cmp.PartialEq.ne.trait_default at h
  obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hiff := v_eq_iff_be hb0
  cases b0 with
  | true =>
    have hEq : x = y := hiff.mp rfl
    subst hEq
    simp
  | false =>
    have hNe : x ≠ y := fun heq => by cases hiff.mpr heq
    simp [hNe]

private theorem evalOrigin_refines_join_be {W : World} {Δ : Ctx} {H : Handles}
    {f a : nbe.V} {env1 env2 : nbe.EnvId} {body : U32}
    (hallowF : (H.val f).Allows Δ) (hallowA : (H.val a).Allows Δ)
    (hlamUs : UsableBy (H.val f) (H.env env1))
    (hlamFree : HasFree W body → ∃ c, H.val f = .dependent c)
    (henv2 : UsableBy ((H.env env1).join (H.val a)) (H.env env2)) :
    (evalOrigin W Δ H env2 body).Refines ((H.val f).join (H.val a)) := by
  intro Δ' hΔ'
  have hfa := LocalOrigin.join_allows_refines hallowF hallowA
  have hF' : (H.val f).Allows Δ' := hfa.2.1 Δ' hΔ'
  have hA' : (H.val a).Allows Δ' := hfa.2.2 Δ' hΔ'
  unfold evalOrigin
  by_cases hfree : HasFree W body
  · simp only [hfree, ↓reduceIte]
    obtain ⟨c, hfc⟩ := hlamFree hfree
    have hcΔ : Δ.context = c := by rw [hfc] at hallowF; exact hallowF
    have hcΔ' : Δ'.context = c := by rw [hfc] at hF'; exact hF'
    change Δ'.context = Δ.context
    omega
  · simp only [hfree, ↓reduceIte]
    have he1A' : ((H.env env1).join (H.val a)).Allows Δ' :=
      (LocalOrigin.join_allows_refines (hlamUs Δ' hF') hA').1
    exact henv2 Δ' he1A'

private theorem neu_spine_info_be {W G Δ} {en : nbe.Engine} {v : nbe.V} {hd : nbe.Head}
    {sp : U32} {ch : CHead} {args : List CVal}
    (hinv : Inv W G Δ en) (hslot : (EngineRd en).slotVal v = some (.Neutral hd sp))
    (hr : ReadsVal (EngineRd en) v (.neutral ch args)) :
    ∃ vs, SpineHandles (EngineRd en) sp vs ∧
      List.Forall₂ (ReadsVal (EngineRd en)) vs args ∧
      (∀ u ∈ vs, UsableBy (G.handles.val v) (G.handles.val u)) ∧
      (∀ k, (CVal.neutral ch args).Below k → ∀ a ∈ args, a.Below k) := by
  cases hr with
  | neutral hsv _ hspR =>
    rw [hslot] at hsv; cases hsv
    obtain ⟨vs, hvsH, hfor⟩ := SpineHandles.of_reads hspR
    obtain ⟨_, huVs⟩ := hinv.neuOrigin v hd sp vs hslot hvsH
    refine ⟨vs, hvsH, hfor, huVs, fun k hB a ha => ?_⟩
    cases hB with | neutral _ hargs => exact hargs a ha

private theorem spine_handles_get_be {R : Rd} {sp : U32} {spRec : nbe.Spine} {vs : List nbe.V}
    (hsp : R.s.spines.val[sp.val]? = some spRec)
    (hH : SpineHandles R sp vs) :
    vs.length = spRec.len.val ∧
    ∀ j < spRec.len.val, R.s.spine_args.val[spRec.start.val + j]? = vs[j]? := by
  obtain ⟨nd', hsp', hlen, hget⟩ := hH
  rw [hsp] at hsp'; cases hsp'
  exact ⟨hlen, fun j hj => by
    have hj' : j < vs.length := hlen.symm ▸ hj
    rw [List.getElem?_eq_getElem hj']; exact hget j hj'⟩

private theorem forall₂_mem_reads_be {R : Rd} {vs : List nbe.V} {vals : List CVal}
    (hfor : List.Forall₂ (ReadsVal R) vs vals) {u : nbe.V} (hu : u ∈ vs) :
    ∃ a, ReadsVal R u a := by
  induction hfor with
  | nil => cases hu
  | cons hr _ ih =>
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨_, hr⟩
    · exact ih hu'

private theorem derives_lift_locals_be {W} {L1 L2 : LocalTable} {Δ : Ctx} {f : Form}
    (hL : LocalTable.Grows L1 L2) (hcur : FrameCurrent Δ L2)
    (hd : Derives W { Δ with locals := L1 Δ.context } f) :
    Derives W Δ f := by
  have h1 := hd.mono_locals (L' := Δ.locals) (fun i l hl => by rw [hcur i]; exact hL Δ.context i l hl)
  exact h1

private theorem conv_ev_mono_be {W} {L1 L2 : LocalTable} {o : LocalOrigin} {a b : CVal}
    (hL : LocalTable.Grows L1 L2) (hev : ConversionEvidence W L1 o a b) :
    ConversionEvidence W L2 o a b := fun Δ hcur hal => by
  have h0 := hev { Δ with locals := L1 Δ.context } (fun _ => rfl) (by cases o <;> exact hal)
  exact h0.imp (derives_lift_locals_be hL hcur) (derives_lift_locals_be hL hcur)

private theorem scoped_evidence_mono_be {W G1 G2} {o1 o2 : LocalOrigin} {sc : Nat} {f : Form}
    (hL : LocalTable.Grows G1.locals G2.locals)
    (hS : ∀ s info, G1.scopes s = some info → G2.scopes s = some info)
    (href : o1.Refines o2)
    (hev : ScopedEvidence W G1 o1 sc f) :
    ScopedEvidence W G2 o2 sc f := by
  obtain ⟨info, hinfo, hder⟩ := hev
  refine ⟨info, hS sc info hinfo, fun Δ hcur hp hsc hu hpa hal => ?_⟩
  have h0 := hder { Δ with locals := G1.locals Δ.context } (fun _ => rfl) hp hsc hu hpa
    (by have := href Δ hal; cases o1 <;> exact this)
  exact derives_lift_locals_be hL hcur h0

/-! ### 1. `conv_pis_loop` -/

private theorem convPi_finish {W : World} {Δ' : Ctx} {ax ay dx dy va bx by' : CVal} {k : Nat}
    (hvaCase : (va = .unused ∧ PiAvoids W ax ∧ PiAvoids W ay) ∨ va = .rigidVar k dx)
    (hpiX : IsPi ax) (hpiY : IsPi ay)
    (haxB : ax.Below k) (hayB : ay.Below k) (hdxB0 : dx.Below k) (hdyB0 : dy.Below k)
    (hdomX' : Derives W Δ' (.dom ax dx)) (hdomY' : Derives W Δ' (.dom ay dy))
    (hinstX' : Derives W Δ' (.inst ax va bx)) (hinstY' : Derives W Δ' (.inst ay va by'))
    (hdomC' : Derives W Δ' (.conv dx dy) ∨ Derives W Δ' (.conv dy dx))
    (hbodyC' : Derives W Δ' (.conv bx by') ∨ Derives W Δ' (.conv by' bx)) :
    Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax) := by
  rcases hvaCase with ⟨rfl, hAvX, hAvY⟩ | rfl
  · rcases hdomC' with hD | hD <;> rcases hbodyC' with hB | hB
    · exact .inl (.convPiUnused (dirD := true) (dirB := true)
        hpiX hpiY hAvX hAvY hdomX' hdomY' (fun _ => hD) (fun hc => by cases hc)
        hinstX' hinstY' (fun _ => hB) (fun hc => by cases hc))
    · exact .inl (.convPiUnused (dirD := true) (dirB := false)
        hpiX hpiY hAvX hAvY hdomX' hdomY' (fun _ => hD) (fun hc => by cases hc)
        hinstX' hinstY' (fun hc => by cases hc) (fun _ => hB))
    · exact .inl (.convPiUnused (dirD := false) (dirB := true)
        hpiX hpiY hAvX hAvY hdomX' hdomY' (fun hc => by cases hc) (fun _ => hD)
        hinstX' hinstY' (fun _ => hB) (fun hc => by cases hc))
    · exact .inl (.convPiUnused (dirD := false) (dirB := false)
        hpiX hpiY hAvX hAvY hdomX' hdomY' (fun hc => by cases hc) (fun _ => hD)
        hinstX' hinstY' (fun hc => by cases hc) (fun _ => hB))
  · rcases hdomC' with hD | hD <;> rcases hbodyC' with hB | hB
    · exact .inl (.convPi (dirD := true) (dirB := true)
        hpiX hpiY hdomX' hdomY' (fun _ => hD) (fun hc => by cases hc)
        haxB hayB hdxB0 hdyB0 hinstX' hinstY' (fun _ => hB) (fun hc => by cases hc))
    · exact .inl (.convPi (dirD := true) (dirB := false)
        hpiX hpiY hdomX' hdomY' (fun _ => hD) (fun hc => by cases hc)
        haxB hayB hdxB0 hdyB0 hinstX' hinstY' (fun hc => by cases hc) (fun _ => hB))
    · exact .inl (.convPi (dirD := false) (dirB := true)
        hpiX hpiY hdomX' hdomY' (fun hc => by cases hc) (fun _ => hD)
        haxB hayB hdxB0 hdyB0 hinstX' hinstY' (fun _ => hB) (fun hc => by cases hc))
    · exact .inl (.convPi (dirD := false) (dirB := false)
        hpiX hpiY hdomX' hdomY' (fun hc => by cases hc) (fun _ => hD)
        haxB hayB hdxB0 hdyB0 hinstX' hinstY' (fun hc => by cases hc) (fun _ => hB))

private theorem convLam_finish {W : World} {Δ : Ctx} {σ₁ σ₂ : CEnv} {d₁ d₂ b₁ b₂ : U32}
    {dx dy bx by' : CVal} {k : Nat}
    (domX : Derives W Δ (.dom (.lam d₁ σ₁ b₁) dx)) (domY : Derives W Δ (.dom (.lam d₂ σ₂ b₂) dy))
    (scopeX : σ₁.Below k) (scopeY : σ₂.Below k) (boundX : dx.Below k) (boundY : dy.Below k)
    (appX : Derives W Δ (.apply (.lam d₁ σ₁ b₁) (.rigidVar k dx) bx))
    (appY : Derives W Δ (.apply (.lam d₂ σ₂ b₂) (.rigidVar k dx) by'))
    (typed : Derives W Δ (.bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx))
    (domains : Derives W Δ (.conv dx dy) ∨ Derives W Δ (.conv dy dx))
    (bodies : Derives W Δ (.conv bx by') ∨ Derives W Δ (.conv by' bx)) :
    Derives W Δ (.conv (.lam d₁ σ₁ b₁) (.lam d₂ σ₂ b₂)) := by
  rcases domains with hD | hD <;> rcases bodies with hB | hB
  · exact .convLam (dirD := true) (dirB := true) domX domY (fun _ => hD) (fun h => nomatch h)
      scopeX scopeY boundX boundY appX appY typed (fun _ => hB) (fun h => nomatch h)
  · exact .convLam (dirD := true) (dirB := false) domX domY (fun _ => hD) (fun h => nomatch h)
      scopeX scopeY boundX boundY appX appY typed (fun h => nomatch h) (fun _ => hB)
  · exact .convLam (dirD := false) (dirB := true) domX domY (fun h => nomatch h) (fun _ => hD)
      scopeX scopeY boundX boundY appX appY typed (fun _ => hB) (fun h => nomatch h)
  · exact .convLam (dirD := false) (dirB := false) domX domY (fun h => nomatch h) (fun _ => hD)
      scopeX scopeY boundX boundY appX appY typed (fun h => nomatch h) (fun _ => hB)

private theorem convLamNested_finish {W : World} {Δ : Ctx} {σ₁ σ₂ : CEnv} {d₁ d₂ b₁ b₂ : U32}
    {dx dy bx by' : CVal} {k : Nat}
    (domX : Derives W Δ (.dom (.lam d₁ σ₁ b₁) dx)) (domY : Derives W Δ (.dom (.lam d₂ σ₂ b₂) dy))
    (scopeX : σ₁.Below k) (scopeY : σ₂.Below k) (boundX : dx.Below k) (boundY : dy.Below k)
    (appX : Derives W Δ (.apply (.lam d₁ σ₁ b₁) (.rigidVar k dx) bx))
    (appY : Derives W Δ (.apply (.lam d₂ σ₂ b₂) (.rigidVar k dx) by'))
    (lamX : IsLam bx) (lamY : IsLam by')
    (domains : Derives W Δ (.conv dx dy) ∨ Derives W Δ (.conv dy dx))
    (bodies : Derives W Δ (.conv bx by') ∨ Derives W Δ (.conv by' bx)) :
    Derives W Δ (.conv (.lam d₁ σ₁ b₁) (.lam d₂ σ₂ b₂)) := by
  rcases domains with hD | hD <;> rcases bodies with hB | hB
  · exact .convLamNested (dirD := true) (dirB := true) domX domY (fun _ => hD) (fun h => nomatch h)
      scopeX scopeY boundX boundY appX appY lamX lamY (fun _ => hB) (fun h => nomatch h)
  · exact .convLamNested (dirD := true) (dirB := false) domX domY (fun _ => hD) (fun h => nomatch h)
      scopeX scopeY boundX boundY appX appY lamX lamY (fun h => nomatch h) (fun _ => hB)
  · exact .convLamNested (dirD := false) (dirB := true) domX domY (fun h => nomatch h) (fun _ => hD)
      scopeX scopeY boundX boundY appX appY lamX lamY (fun _ => hB) (fun h => nomatch h)
  · exact .convLamNested (dirD := false) (dirB := false) domX domY (fun h => nomatch h) (fun _ => hD)
      scopeX scopeY boundX boundY appX appY lamX lamY (fun h => nomatch h) (fun _ => hB)

private theorem convStructureEta_finish {W : World} {Δ : Ctx} {x tx ty : CVal}
    {c induct : U32} {levels : List Lvl} {args : List CVal} {cd : DeclInfo} {params fields : Usize}
    (notType : ¬ IsTypeV x) (decl : W.decl c = some cd) (kind : cd.kind = .Constructor induct params fields)
    (nonrecFields : NonrecStructure W induct) (len : args.length = params.val + fields.val)
    (typeX : Derives W Δ (.vtype .io x tx))
    (typeY : Derives W Δ (.vtype .io (.neutral (.const c levels .Constructor) args) ty))
    (types : Derives W Δ (.conv tx ty) ∨ Derives W Δ (.conv ty tx))
    (convFields : Derives W Δ (.etaConvFields x induct 0 (args.drop params.val))) :
    Derives W Δ (.conv x (.neutral (.const c levels .Constructor) args)) := by
  rcases types with eq | eq
  · exact .convStructEta (.etaConv (dir := true) notType decl kind nonrecFields len typeX typeY
      (fun _ => eq) (fun h => nomatch h) convFields)
  · exact .convStructEta (.etaConv (dir := false) notType decl kind nonrecFields len typeX typeY
      (fun h => nomatch h) (fun _ => eq) convFields)

private theorem convStructureEtaPartial_finish {W : World} {Δ : Ctx} {x tx ty : CVal}
    {c induct : U32} {levels : List Lvl} {args : List CVal} {cd : DeclInfo} {params fields : Usize}
    (notType : ¬ IsTypeV x) (decl : W.decl c = some cd) (kind : cd.kind = .Constructor induct params fields)
    (nonrecFields : NonrecStructure W induct) (len : args.length < params.val + fields.val)
    (typeX : Derives W Δ (.vtype .io x tx))
    (typeY : Derives W Δ (.vtype .io (.neutral (.const c levels .Constructor) args) ty))
    (types : Derives W Δ (.conv tx ty) ∨ Derives W Δ (.conv ty tx))
    (under : Derives W Δ (.etaConvUnder x (.neutral (.const c levels .Constructor) args) ty)) :
    Derives W Δ (.conv x (.neutral (.const c levels .Constructor) args)) := by
  rcases types with eq | eq
  · exact .convStructEta (.etaConvPartial (dir := true) notType decl kind nonrecFields len typeX typeY
      (fun _ => eq) (fun h => nomatch h) under)
  · exact .convStructEta (.etaConvPartial (dir := false) notType decl kind nonrecFields len typeX typeY
      (fun h => nomatch h) (fun _ => eq) under)

private theorem convUnit_finish {W : World} {Δ : Ctx} {x y t ty : CVal} {i ctor : U32}
    {levels : List Lvl} {args : List CVal} {d cd : DeclInfo} {params indices cparams : Usize}
    {ctors all : alloc.vec.Vec U32} {rec refl : Bool} {nst : Usize} {res idx cparent : U32}
    (notTypeX : ¬ IsTypeV x) (notTypeY : ¬ IsTypeV y) (typeX : Derives W Δ (.vtype .io x t))
    (whnf : Derives W Δ (.whnf t (.neutral (.const i levels .Inductive) args)))
    (nonrecFields : NonrecStructure W i) (decl : W.decl i = some d)
    (kind : d.kind = .Inductive params indices ctors rec refl nst all res idx)
    (len : args.length = params.val) (pick : ctors.val[0]? = some ctor)
    (ctorDecl : W.decl ctor = some cd) (ctorKind : cd.kind = .Constructor cparent cparams 0#usize)
    (typeY : Derives W Δ (.vtype .io y ty))
    (types : Derives W Δ (.conv (.neutral (.const i levels .Inductive) args) ty) ∨
      Derives W Δ (.conv ty (.neutral (.const i levels .Inductive) args))) :
    Derives W Δ (.conv x y) := by
  rcases types with eq | eq
  · exact .convUnit (dir := true) notTypeX notTypeY typeX whnf nonrecFields decl kind len pick ctorDecl
      ctorKind typeY (fun _ => eq) (fun h => nomatch h)
  · exact .convUnit (dir := false) notTypeX notTypeY typeX whnf nonrecFields decl kind len pick ctorDecl
      ctorKind typeY (fun h => nomatch h) (fun _ => eq)

theorem conv_pis_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvPisLoopSpec W
      (Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
        (Proof.Core.body fs)) := by
  unfold ConvPisLoopSpec
  intro G Δ v v1 v' v1' en en' i ax ay r hinv hvR hv1R hpiX hpiY haxB hayB hvA hv1A h
  rw [Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.body] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hvv1 : v = v1 := (v_eq_iff_be hb).mp rfl
    subst hvv1
    have hEq : ax = ay := Reads.functional hvR hv1R
    subst hEq
    exact ⟨G, (EnginePost.refl hinv).withD_self, fun _ _ _ _ => .inl .convRefl⟩
  | false =>
    obtain ⟨⟨rSc, e1⟩, hsc, h2⟩ := bind_eq_ok h
    obtain ⟨hpSc, hokSc, hfiSc, hscSound⟩ := Inv.of_same_closure hinv hvR hv1R hsc
    cases rSc with
    | Err eSc =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
      exact ⟨G, hpSc.withD_self, failure_withD_be en.d (hfiSc eSc rfl)⟩
    | Ok bSc =>
      have he1Eq := hokSc bSc rfl
      subst e1
      cases bSc with
      | true =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
        have hSame : SameClosure W ax ay := hscSound rfl
        exact ⟨G, (EnginePost.refl hinv).withD_self, fun _ _ _ _ => .inl (.convCong (.congClosure hSame))⟩
      | false =>
        obtain ⟨i1, _, h2⟩ := bind_eq_ok h2
        obtain ⟨i2, _, h2⟩ := bind_eq_ok h2
        split at h2
        · obtain ⟨⟨_, e2f⟩, hfd, h2⟩ := bind_eq_ok h2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
          exact ⟨G, (EnginePost.of_fail_depth_limit hinv hfd).withD_self,
            FailureIn.of_rd_failure (en := en') (u := ()) (u' := ()) rfl rfl
        (FailureIn.of_plain (fail_depth_limit_plain hfd))⟩
        · obtain ⟨⟨r1, e2⟩, hld1, h2⟩ := bind_eq_ok h2
          obtain ⟨G2, hp2, hld1Post⟩ := ih.lam_domain hinv hvR (.inr hpiX) haxB hvA hld1
          cases r1 with
          | Err eErr =>
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
            exact ⟨G2, hp2.withD_self, failure_withD_be en.d hld1Post⟩
          | Ok val1 =>
            obtain ⟨dx, hdxR, hdxSc, hdxUs, hdxEv⟩ := hld1Post
            have hv1R2 : ReadsVal (EngineRd e2) v1 ay := hv1R.mono hp2.ext
            have hGv1_2 : G2.handles.val v1 = G.handles.val v1 := hp2.ghost.valOrigin hv1R
            obtain ⟨⟨r2, e3⟩, hld2, h2⟩ := bind_eq_ok h2
            obtain ⟨G3, hp3, hld2Post⟩ := ih.lam_domain hp2.inv hv1R2 (.inr hpiY)
              (hp2.sameD.symm ▸ hayB) (hGv1_2.symm ▸ hv1A) hld2
            have hp23 := hp2.trans hp3
            cases r2 with
            | Err eErr =>
              obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
              exact ⟨G3, hp23.withD_self, failure_withD_be en.d hld2Post⟩
            | Ok val2 =>
              obtain ⟨dy, hdyR, hdySc, hdyUs, hdyEv⟩ := hld2Post
              rw [hGv1_2] at hdyUs hdyEv
              obtain ⟨bNe, hbNe, h2⟩ := bind_eq_ok h2
              obtain ⟨s, hs, h2⟩ := bind_eq_ok h2
              let oJoin := (G.handles.val v).join (G.handles.val v1)
              obtain ⟨hoJoinA, huV, huV1⟩ := LocalOrigin.join_allows_refines hvA hv1A
              have hdxR3 : ReadsVal (EngineRd e3) val1 dx := hdxR.mono hp3.ext
              have hGval1_3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hdxR
              have hsSpec :
                  (∀ e4, s = .inl e4 →
                    ∃ G4, EnginePost W G3 Δ e3 e4 G4 ∧
                      ConversionEvidence W G4.locals oJoin dx dy) ∧
                  (∀ r' v'1 v'2 e4, s = .inr (r', v'1, v'2, e4) →
                    ∃ G4, EnginePost W G3 Δ e3 e4 G4 ∧ (∀ b', r' = .Ok b' → b' = false) ∧
                      ∀ f, r' = .Err f → FailureIn W G4 Δ e4 f) := by
                cases bNe with
                | false =>
                  cases Result.ok_injective hs
                  have hvalEq : val1 = val2 := by
                    by_contra hne
                    have := (v_ne_iff_be hbNe).mpr hne
                    cases this
                  subst hvalEq
                  have hdEq : dx = dy := Reads.functional hdxR3 hdyR
                  subst hdEq
                  exact ⟨(fun e4 hc => by cases hc; exact ⟨G3, EnginePost.refl hp3.inv, fun _ _ _ => .inl .convRefl⟩),
                    (fun _ _ _ _ hc => by cases hc)⟩
                | true =>
                  obtain ⟨⟨r3, e4⟩, hconv, hs⟩ := bind_eq_ok hs
                  obtain ⟨G4, hp4, hconvPost⟩ := ih.conv hp3.inv hdxR3 hdyR
                    (hp23.sameD.symm ▸ hdxSc en.d.val haxB)
                    (hp23.sameD.symm ▸ hdySc en.d.val hayB)
                    (hGval1_3.symm ▸ hdxUs Δ hvA) (hdyUs Δ hv1A) hconv
                  cases r3 with
                  | Err eErr =>
                    cases Result.ok_injective hs
                    exact ⟨(fun _ hc => by cases hc),
                      (fun _ _ _ _ hc => by cases hc; exact ⟨G4, hp4, (fun _ hok => by cases hok), (fun _ hf => by cases hf; exact hconvPost)⟩)⟩
                  | Ok b3 =>
                    cases b3 with
                    | false =>
                      cases Result.ok_injective hs
                      exact ⟨(fun _ hc => by cases hc),
                        (fun _ _ _ _ hc => by cases hc; exact ⟨G4, hp4, (fun _ hok => by cases hok; rfl), (fun _ hf => by cases hf)⟩)⟩
                    | true =>
                      cases Result.ok_injective hs
                      refine ⟨fun _ hc => ?_, (fun _ _ _ _ hc => by cases hc)⟩
                      cases hc
                      have hconvEv := hconvPost rfl
                      have hRef : ((G3.handles.val val1).join (G3.handles.val val2)).Refines oJoin := by
                        intro Δ' hal'
                        have hA1 : (G3.handles.val val1).Allows Δ' :=
                          hGval1_3.symm ▸ hdxUs Δ' (huV Δ' hal')
                        have hA2 : (G3.handles.val val2).Allows Δ' := hdyUs Δ' (huV1 Δ' hal')
                        exact (LocalOrigin.join_allows_refines hA1 hA2).1
                      exact ⟨G4, hp4, fun Δ' hcur hal' => hconvEv Δ' hcur (hRef Δ' hal')⟩
              cases s with
              | inr t =>
                rcases t with ⟨r', v'1, v'2, e4⟩
                obtain ⟨G4, hp4, hfalse, hferr⟩ := hsSpec.2 r' v'1 v'2 e4 rfl
                obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                refine ⟨G4, (hp23.trans hp4).withD_self, ?_⟩
                cases r' with
                | Err _ => exact failure_withD_be en.d (hferr _ rfl)
                | Ok b' => intro hb'; exact absurd (hfalse b' rfl) (by rw [hb']; decide)
              | inl e4 =>
                obtain ⟨G4, hp4, hdomConv⟩ := hsSpec.1 e4 rfl
                have hp14 := hp23.trans hp4
                have hvR4 : ReadsVal (EngineRd e4) v ax := hvR.mono hp14.ext
                have hv1R4 : ReadsVal (EngineRd e4) v1 ay := hv1R.mono hp14.ext
                have hdxR4 : ReadsVal (EngineRd e4) val1 dx := hdxR3.mono hp4.ext
                have hGv4 : G4.handles.val v = G.handles.val v := hp14.ghost.valOrigin hvR
                have hGv1_4 : G4.handles.val v1 = G.handles.val v1 := hp14.ghost.valOrigin hv1R
                have hGval1_4 : G4.handles.val val1 = G2.handles.val val1 :=
                  (hp4.ghost.valOrigin hdxR3).trans hGval1_3
                obtain ⟨⟨b2, e5⟩, hbu1, h2⟩ := bind_eq_ok h2
                obtain ⟨he5Eq, hbu1Av⟩ := binds_unused_spec hp14.inv hvR4 hbu1
                rw [he5Eq] at h2
                obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h2
                obtain ⟨⟨e6, v2⟩, he6v2, h2⟩ := bind_eq_ok h2
                have hs1Spec :
                    (∀ e7, s1 = .inl e7 → e7 = e4) ∧
                    (∀ e7 vU, s1 = .inr (e7, vU) → e7 = e4 ∧ vU = nbe.UNUSED ∧ PiAvoids W ax ∧ PiAvoids W ay) := by
                  cases b2 with
                  | false =>
                    cases Result.ok_injective hs1
                    exact ⟨fun _ hc => by cases hc; rfl, fun _ _ hc => by cases hc⟩
                  | true =>
                    obtain ⟨⟨b3, e5'⟩, hbu2, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨he5'Eq, hbu2Av⟩ := binds_unused_spec hp14.inv hv1R4 hbu2
                    rw [he5'Eq] at hs1
                    cases b3 with
                    | false =>
                      cases Result.ok_injective hs1
                      exact ⟨fun _ hc => by cases hc; rfl, fun _ _ hc => by cases hc⟩
                    | true =>
                      cases Result.ok_injective hs1
                      exact ⟨(fun _ hc => by cases hc),
                        (fun _ _ hc => by cases hc; exact ⟨rfl, rfl, hbu1Av rfl, hbu2Av rfl⟩)⟩
                -- Unify `e6` and `v2` into one shared post-setup statement!
                have hSetup :
                    ∃ G5 e5Base va,
                      EnginePost W G4 Δ e4 e5Base G5 ∧
                      e6 = { e5Base with d := e6.d } ∧
                      ReadsVal (EngineRd e6) v2 va ∧
                      ax.Below e6.d.val ∧ ay.Below e6.d.val ∧ va.Below e6.d.val ∧
                      UsableBy oJoin (G5.handles.val v2) ∧
                      ((va = .unused ∧ PiAvoids W ax ∧ PiAvoids W ay) ∨
                       va = .rigidVar en.d.val dx) := by
                  cases s1 with
                  | inr p =>
                    rcases p with ⟨e7, vU⟩
                    obtain ⟨he7Eq, rfl, hAvX, hAvY⟩ := hs1Spec.2 e7 vU rfl
                    rw [he7Eq] at he6v2
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective he6v2)
                    have hUnR : ReadsVal (EngineRd e4) nbe.UNUSED .unused :=
                      .unused hp14.inv.extra.unused0.1
                    refine ⟨G4, e4, .unused, EnginePost.refl hp14.inv, rfl, hUnR,
                      hp14.sameD.symm ▸ haxB, hp14.sameD.symm ▸ hayB, .unused, ?_, .inl ⟨rfl, hAvX, hAvY⟩⟩
                    rw [hp14.inv.extra.unused0.2]; intro _ _; trivial
                  | inl e7 =>
                    have he7Eq := hs1Spec.1 e7 rfl
                    subst he7Eq
                    obtain ⟨⟨v3, e8⟩, hfr, he6v2⟩ := bind_eq_ok he6v2
                    obtain ⟨G5, hp5, hv3R, hG5v3⟩ := Inv.of_fresh hp14.inv hdxR4 hfr
                    obtain ⟨i3, hi3, he6v2⟩ := bind_eq_ok he6v2
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective he6v2)
                    have hi3Val : i3.val = en.d.val + 1 :=
                      hp14.sameD ▸ next_fresh_depth_be hfr hi3 hp5.sameD
                    have hv3R' : ReadsVal (EngineRd { e8 with d := i3 }) v3 (.rigidVar en.d.val dx) := by
                      simpa [withD_rd, hp14.sameD] using hv3R
                    have hle : en.d.val ≤ i3.val := hi3Val ▸ Nat.le_succ _
                    have hdxB : dx.Below en.d.val := hdxSc en.d.val haxB
                    refine ⟨G5, e8, .rigidVar en.d.val dx, hp5, rfl, hv3R',
                      CVal.Below.mono hle haxB, CVal.Below.mono hle hayB,
                      .neutral (.rigid (show en.d.val < i3.val from hi3Val ▸ Nat.lt_succ_self _) (CVal.Below.mono hle hdxB))
                        (fun _ hm => by cases hm),
                      ?_, .inr rfl⟩
                    rw [hG5v3, hGval1_4]
                    exact hdxUs.trans huV
                obtain ⟨G5, e5Base, va, hp5, he6Eq, hv2R, haxB6, hayB6, hvaB6, hv2Us, hvaCase⟩ := hSetup
                have hp15 := hp14.trans hp5
                have hinv6 : Inv W G5 Δ e6 := by rw [he6Eq]; exact Inv.withD hp5.inv e6.d
                have hvR6 : ReadsVal (EngineRd e6) v ax := by
                  rw [he6Eq, withD_rd]; exact hvR.mono hp15.ext
                have hv1R6 : ReadsVal (EngineRd e6) v1 ay := by
                  rw [he6Eq, withD_rd]; exact hv1R.mono hp15.ext
                have hGv5 : G5.handles.val v = G.handles.val v := hp15.ghost.valOrigin hvR
                have hGv1_5 : G5.handles.val v1 = G.handles.val v1 := hp15.ghost.valOrigin hv1R
                have htrans_e6 : ∀ {G' eEnd},
                    EnginePost W G5 Δ e6 eEnd G' →
                    EnginePost W G Δ en { eEnd with d := en.d } G' := fun hpEnd => by
                  rw [he6Eq] at hpEnd
                  exact hp15.trans_withD hpEnd
                obtain ⟨⟨r3, e7⟩, hinst1, h2⟩ := bind_eq_ok h2
                obtain ⟨G6, hp6, hinst1Post⟩ := ih.instantiate hinv6 hvR6 hpiX hv2R
                  haxB6 hvaB6 (hGv5.symm ▸ hvA) (hv2Us Δ hoJoinA) hinst1
                cases r3 with
                | Err eErr =>
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                  exact ⟨G6, htrans_e6 hp6, failure_withD_be en.d hinst1Post⟩
                | Ok val3 =>
                  obtain ⟨bx, hbxR, hbxSc, hbxUs, hbxEv⟩ := hinst1Post
                  rw [hGv5] at hbxUs hbxEv
                  have hv1R7 : ReadsVal (EngineRd e7) v1 ay := hv1R6.mono hp6.ext
                  have hv2R7 : ReadsVal (EngineRd e7) v2 va := hv2R.mono hp6.ext
                  have hGv1_6 : G6.handles.val v1 = G.handles.val v1 :=
                    (hp6.ghost.valOrigin hv1R6).trans hGv1_5
                  have hGv2_6 : G6.handles.val v2 = G5.handles.val v2 := hp6.ghost.valOrigin hv2R
                  obtain ⟨⟨r4, e8⟩, hinst2, h2⟩ := bind_eq_ok h2
                  obtain ⟨G7, hp7, hinst2Post⟩ := ih.instantiate hp6.inv hv1R7 hpiY hv2R7
                    (hp6.sameD.symm ▸ hayB6) (hp6.sameD.symm ▸ hvaB6)
                    (hGv1_6.symm ▸ hv1A) (hGv2_6.symm ▸ hv2Us Δ hoJoinA) hinst2
                  have hp67 := hp6.trans hp7
                  cases r4 with
                  | Err eErr =>
                    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                    exact ⟨G7, htrans_e6 hp67, failure_withD_be en.d hinst2Post⟩
                  | Ok val4 =>
                    obtain ⟨by', hbyR, hbySc, hbyUs, hbyEv⟩ := hinst2Post
                    rw [hGv1_6, hGv2_6] at hbyUs hbyEv
                    have hbxR8 : ReadsVal (EngineRd e8) val3 bx := hbxR.mono hp7.ext
                    have hGval3_7 : G7.handles.val val3 = G6.handles.val val3 := hp7.ghost.valOrigin hbxR
                    have hval3Us : UsableBy oJoin (G7.handles.val val3) := by
                      rw [hGval3_7]
                      intro Δ' hal'
                      exact hbxUs Δ' (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
                    have hval4Us : UsableBy oJoin (G7.handles.val val4) := by
                      intro Δ' hal'
                      exact hbyUs Δ' (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
                    have hbxB8 : bx.Below e8.d.val := hp67.sameD.symm ▸ hbxSc e6.d.val ⟨haxB6, hvaB6⟩
                    have hbyB8 : by'.Below e8.d.val := hp67.sameD.symm ▸ hbySc e6.d.val ⟨hayB6, hvaB6⟩
                    obtain ⟨vw8, hvw8, h2⟩ := bind_eq_ok h2
                    simp only [hvw8, bind_ok] at h2
                    obtain ⟨b3, hb3, h2⟩ := bind_eq_ok h2
                    -- Both the recursive `conv_pis_loop` branch and the fallback `conv` branch yield the same postcondition!
                    have hBodyRes :
                        ∃ G', EnginePost W G7 Δ e8 { en' with d := e8.d } G' ∧
                          (r = .Ok true → ConversionEvidence W G'.locals oJoin bx by') ∧
                          ∀ f, r = .Err f → FailureIn W G' Δ { en' with d := e8.d } f := by
                      have hRefBody : ((G7.handles.val val3).join (G7.handles.val val4)).Refines oJoin := by
                        intro Δ' hal'
                        exact (LocalOrigin.join_allows_refines (hval3Us Δ' hal') (hval4Us Δ' hal')).1
                      have hConvCase :
                          ∀ (hconv : (do let (r5, e9) ← Proof.Core.conv fs e8 val3 val4; ok (r5, val3, val4, e9)) = ok (r, v', v1', en')),
                          ∃ G', EnginePost W G7 Δ e8 { en' with d := e8.d } G' ∧
                            (r = .Ok true → ConversionEvidence W G'.locals oJoin bx by') ∧
                            ∀ f, r = .Err f → FailureIn W G' Δ { en' with d := e8.d } f := fun hconv => by
                        obtain ⟨⟨r5, e9⟩, hcv, hrest⟩ := bind_eq_ok hconv
                        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrest)
                        obtain ⟨G8, hp8, hcvPost⟩ := ih.conv hp7.inv hbxR8 hbyR hbxB8 hbyB8
                          (hval3Us Δ hoJoinA) (hval4Us Δ hoJoinA) hcv
                        refine ⟨G8, hp8.withD_self, fun hok => ?_, fun f hf => by subst hf; exact failure_withD_be e8.d hcvPost⟩
                        subst hok
                        intro Δ' hcur hal'
                        exact hcvPost rfl Δ' hcur (hRefBody Δ' hal')
                      cases b3 with
                      | false => exact hConvCase h2
                      | true =>
                        obtain ⟨b4, hb4, h2⟩ := bind_eq_ok h2
                        cases b4 with
                        | false => exact hConvCase h2
                        | true =>
                          have hpiBx : IsPi bx := (view_is_pi_spec hvw8 hbxR8 hb3).mp rfl
                          have hpiBy : IsPi by' := (view_is_pi_spec hvw8 hbyR hb4).mp rfl
                          obtain ⟨G8, hp8, hrecPost⟩ := ih.conv_pis_loop hp7.inv hbxR8 hbyR
                            hpiBx hpiBy hbxB8 hbyB8 (hval3Us Δ hoJoinA) (hval4Us Δ hoJoinA) h2
                          refine ⟨G8, hp8, fun hok => ?_, fun f hf => by subst hf; exact hrecPost⟩
                          subst hok
                          intro Δ' hcur hal'
                          exact hrecPost rfl Δ' hcur (hRefBody Δ' hal')
                    obtain ⟨G8, hp8, hBodyConv, hBodyErr⟩ := hBodyRes
                    have hp68 : EnginePost W G5 Δ e6 { en' with d := e6.d } G8 := by
                      have hp68' := hp67.trans hp8
                      have hdeq2 : { en' with d := e8.d } = { en' with d := e6.d } := by
                        congr 1; exact hp67.sameD
                      rw [← hdeq2]; exact hp68'
                    have hpFinal : EnginePost W G Δ en { en' with d := en.d } G8 := by
                      have h1 := htrans_e6 hp68
                      simpa using h1
                    refine ⟨G8, hpFinal, ?_⟩
                    cases r with
                    | Err _ => exact failure_withD_be en.d (hBodyErr _ rfl)
                    | Ok bRes =>
                      intro hbRes Δ' hcur hal'
                      have hL4to8 : LocalTable.Grows G4.locals G8.locals :=
                        LocalTable.Grows.trans hp5.ghost.locals
                          (LocalTable.Grows.trans hp67.ghost.locals hp8.ghost.locals)
                      have hdomX' := (Evidence.mono_locals
                        (LocalTable.Grows.trans hp3.ghost.locals (LocalTable.Grows.trans hp4.ghost.locals hL4to8)) hdxEv)
                        Δ' hcur (huV Δ' hal')
                      have hdomY' := (Evidence.mono_locals (LocalTable.Grows.trans hp4.ghost.locals hL4to8) hdyEv)
                        Δ' hcur (huV1 Δ' hal')
                      have hdomC' := conv_ev_mono_be hL4to8 hdomConv Δ' hcur hal'
                      have hinstX' := (Evidence.mono_locals (LocalTable.Grows.trans hp7.ghost.locals hp8.ghost.locals) hbxEv)
                        Δ' hcur (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
                      have hinstY' := (Evidence.mono_locals hp8.ghost.locals hbyEv)
                        Δ' hcur (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
                      have hbodyC' := hBodyConv (by rw [hbRes]) Δ' hcur hal'
                      exact convPi_finish hvaCase hpiX hpiY haxB hayB (hdxSc en.d.val haxB)
                        (hdySc en.d.val hayB) hdomX' hdomY' hinstX' hinstY' hdomC' hbodyC'

/-! ### 2. `conv_pis.closure` -/

theorem conv_pis_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvPisClosureSpec W
      (Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
        (Proof.Core.body fs)) := by
  unfold ConvPisClosureSpec
  intro G Δ v v1 en i ax ay r c' b0 b1 b2 hinv hvR hv1R hpiX hpiY haxB hayB hvA hv1A h
  rw [Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.body] at h
  obtain ⟨⟨r1, v2, v3, e1⟩, hloop, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  refine ⟨fun c1 => rfl, ?_⟩
  exact ih.conv_pis_loop hinv hvR hv1R hpiX hpiY haxB hayB hvA hv1A hloop

/-! ### 3. `conv_pis` -/

theorem conv_pis_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvPisSpec W (Proof.Core.conv_pis (Proof.Core.body fs)) := by
  unfold ConvPisSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR hpiX hpiY haxB hayB hxA hyA h
  rw [Proof.Core.conv_pis.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_pis.body] at h
  obtain ⟨⟨res, c', _, _, b2⟩, hcall, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hb2, G', hp', hpost⟩ := ih.conv_pis_c hinv hxR hyR hpiX hpiY haxB hayB hxA hyA hcall
  have heq : (b2 c').2.2.1 = c'.2.2.1 := hb2 c'
  rw [heq]
  exact ⟨G', hp', hpost⟩

/-! ### 4. `body_type` -/

theorem body_type_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    BodyTypeSpec W (Proof.Core.body_type (Proof.Core.body fs)) := by
  unfold BodyTypeSpec
  intro G Δ en en' lam v d b σ a r hinv hlamR hvR hlamB haB hlamA hvA h
  rw [Proof.Core.body_type.eq_body] at h
  core_opaque dsimp only [Proof.Core.body_type.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  have hslot := view_val_slot hvw hv2
  cases hlamR with
  | lam hsv hrep =>
    rw [hslot] at hsv; cases hsv
    obtain ⟨henvUs, _, hbodyFree⟩ := hinv.closureOrigin.1 lam d _ b (.inl hslot)
    obtain ⟨⟨env2, self1⟩, hext, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hrep2, henv2Us⟩ :=
      Inv.of_extend hinv hrep hvR (henvUs Δ hlamA) hvA hext
    have hσB : σ.Below en.d.val := by cases hlamB; assumption
    have hσPushB : (σ.push a).Below self1.d.val :=
      hp1.sameD.symm ▸ CEnv.Below.push hσB haB
    have hG1lam : G1.handles.val lam = G.handles.val lam := hp1.ghost.valOrigin (.lam hslot hrep)
    have hG1v : G1.handles.val v = G.handles.val v := hp1.ghost.valOrigin hvR
    have hG1env1 : G1.handles.env _ = G.handles.env _ := hp1.ghost.envOrigin hrep
    have hEnv2Allow : (G1.handles.env env2).Allows Δ :=
      henv2Us Δ (LocalOrigin.join_allows_refines (henvUs Δ hlamA) hvA).1
    obtain ⟨G2, hp2, hinferPost⟩ := ih.infer hp1.inv hrep2 hσPushB hEnv2Allow h
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok ty =>
      obtain ⟨τ, hτR, hτSc, hτUs, hτEv⟩ := hinferPost
      simp only [↓reduceIte] at hτEv
      have hevRef : (evalOrigin W Δ G1.handles env2 b).Refines ((G.handles.val lam).join (G.handles.val v)) := by
        rw [← hG1lam, ← hG1v]
        exact evalOrigin_refines_join_be (hG1lam.symm ▸ hlamA) (hG1v.symm ▸ hvA)
          (by rw [hG1lam, hG1env1]; exact henvUs)
          (by rw [hG1lam]; exact hbodyFree)
          (by rw [hG1env1, hG1v]; exact henv2Us)
      refine ⟨τ, hτR, fun k ⟨hlamBk, haBk⟩ => ?_, hτUs.trans hevRef, ?_⟩
      · cases hlamBk with | lam hσBk => exact hτSc k (CEnv.Below.push hσBk haBk)
      · exact scoped_evidence_mono_be (LocalTable.Grows.refl _) (fun _ _ h => h) hevRef hτEv

/-! ### 5. `conv_lambdas_loop` -/

theorem conv_lambdas_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvLambdasLoopSpec W
      (Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
        (Proof.Core.body fs)) := by
  unfold ConvLambdasLoopSpec
  intro G Δ v v1 v' v1' en en' i ax ay r hinv hvR hv1R hlamX hlamY haxB hayB hvA hv1A h
  rw [Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.body] at h
  obtain ⟨d1, σ1, b1, rfl⟩ : ∃ d1 σ1 b1, ax = .lam d1 σ1 b1 := by
    cases ax <;> simp [IsLam] at hlamX; exact ⟨_, _, _, rfl⟩
  obtain ⟨d2, σ2, b2, rfl⟩ : ∃ d2 σ2 b2, ay = .lam d2 σ2 b2 := by
    cases ay <;> simp [IsLam] at hlamY; exact ⟨_, _, _, rfl⟩
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hvv1 : v = v1 := (v_eq_iff_be hb).mp rfl
    subst hvv1
    have hEq := Reads.functional hvR hv1R
    cases hEq
    exact ⟨G, (EnginePost.refl hinv).withD_self, fun _ _ _ _ => .inl .convRefl⟩
  | false =>
    obtain ⟨⟨rSc, e1⟩, hsc, h2⟩ := bind_eq_ok h
    obtain ⟨hpSc, hokSc, hfiSc, hscSound⟩ := Inv.of_same_closure hinv hvR hv1R hsc
    cases rSc with
    | Err eSc =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
      exact ⟨G, hpSc.withD_self, failure_withD_be en.d (hfiSc eSc rfl)⟩
    | Ok bSc =>
      have he1Eq := hokSc bSc rfl
      subst e1
      cases bSc with
      | true =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
        have hSame : SameClosure W (.lam d1 σ1 b1) (.lam d2 σ2 b2) := hscSound rfl
        exact ⟨G, (EnginePost.refl hinv).withD_self, fun _ _ _ _ => .inl (.convCong (.congClosure hSame))⟩
      | false =>
        obtain ⟨i1, _, h2⟩ := bind_eq_ok h2
        obtain ⟨i2, _, h2⟩ := bind_eq_ok h2
        split at h2
        · obtain ⟨⟨_, e2f⟩, hfd, h2⟩ := bind_eq_ok h2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
          exact ⟨G, (EnginePost.of_fail_depth_limit hinv hfd).withD_self,
            FailureIn.of_rd_failure (en := en') (u := ()) (u' := ()) rfl rfl
        (FailureIn.of_plain (fail_depth_limit_plain hfd))⟩
        · obtain ⟨⟨r1, e2⟩, hld1, h2⟩ := bind_eq_ok h2
          obtain ⟨G2, hp2, hld1Post⟩ := ih.lam_domain hinv hvR (.inl ⟨d1, σ1, b1, rfl⟩) haxB hvA hld1
          cases r1 with
          | Err eErr =>
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
            exact ⟨G2, hp2.withD_self, failure_withD_be en.d hld1Post⟩
          | Ok val1 =>
            obtain ⟨dx, hdxR, hdxSc, hdxUs, hdxEv⟩ := hld1Post
            have hv1R2 : ReadsVal (EngineRd e2) v1 (.lam d2 σ2 b2) := hv1R.mono hp2.ext
            have hGv1_2 : G2.handles.val v1 = G.handles.val v1 := hp2.ghost.valOrigin hv1R
            obtain ⟨⟨r2, e3⟩, hld2, h2⟩ := bind_eq_ok h2
            obtain ⟨G3, hp3, hld2Post⟩ := ih.lam_domain hp2.inv hv1R2 (.inl ⟨d2, σ2, b2, rfl⟩)
              (hp2.sameD.symm ▸ hayB) (hGv1_2.symm ▸ hv1A) hld2
            have hp23 := hp2.trans hp3
            cases r2 with
            | Err eErr =>
              obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
              exact ⟨G3, hp23.withD_self, failure_withD_be en.d hld2Post⟩
            | Ok val2 =>
              obtain ⟨dy, hdyR, hdySc, hdyUs, hdyEv⟩ := hld2Post
              rw [hGv1_2] at hdyUs hdyEv
              obtain ⟨bNe, hbNe, h2⟩ := bind_eq_ok h2
              obtain ⟨s, hs, h2⟩ := bind_eq_ok h2
              let oJoin := (G.handles.val v).join (G.handles.val v1)
              obtain ⟨hoJoinA, huV, huV1⟩ := LocalOrigin.join_allows_refines hvA hv1A
              have hdxR3 : ReadsVal (EngineRd e3) val1 dx := hdxR.mono hp3.ext
              have hGval1_3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hdxR
              have hsSpec :
                  (∀ e4, s = .inl e4 →
                    ∃ G4, EnginePost W G3 Δ e3 e4 G4 ∧
                      ConversionEvidence W G4.locals oJoin dx dy) ∧
                  (∀ r' v'1 v'2 e4, s = .inr (r', v'1, v'2, e4) →
                    ∃ G4, EnginePost W G3 Δ e3 e4 G4 ∧ (∀ b', r' = .Ok b' → b' = false) ∧
                      ∀ f, r' = .Err f → FailureIn W G4 Δ e4 f) := by
                cases bNe with
                | false =>
                  cases Result.ok_injective hs
                  have hvalEq : val1 = val2 := by
                    by_contra hne
                    have := (v_ne_iff_be hbNe).mpr hne
                    cases this
                  subst hvalEq
                  have hdEq : dx = dy := Reads.functional hdxR3 hdyR
                  subst hdEq
                  exact ⟨(fun e4 hc => by cases hc; exact ⟨G3, EnginePost.refl hp3.inv, fun _ _ _ => .inl .convRefl⟩),
                    (fun _ _ _ _ hc => by cases hc)⟩
                | true =>
                  obtain ⟨⟨r3, e4⟩, hconv, hs⟩ := bind_eq_ok hs
                  obtain ⟨G4, hp4, hconvPost⟩ := ih.conv hp3.inv hdxR3 hdyR
                    (hp23.sameD.symm ▸ hdxSc en.d.val haxB)
                    (hp23.sameD.symm ▸ hdySc en.d.val hayB)
                    (hGval1_3.symm ▸ hdxUs Δ hvA) (hdyUs Δ hv1A) hconv
                  cases r3 with
                  | Err eErr =>
                    cases Result.ok_injective hs
                    exact ⟨(fun _ hc => by cases hc),
                      (fun _ _ _ _ hc => by cases hc; exact ⟨G4, hp4, (fun _ hok => by cases hok), (fun _ hf => by cases hf; exact hconvPost)⟩)⟩
                  | Ok b3 =>
                    cases b3 with
                    | false =>
                      cases Result.ok_injective hs
                      exact ⟨(fun _ hc => by cases hc),
                        (fun _ _ _ _ hc => by cases hc; exact ⟨G4, hp4, (fun _ hok => by cases hok; rfl), (fun _ hf => by cases hf)⟩)⟩
                    | true =>
                      cases Result.ok_injective hs
                      refine ⟨fun _ hc => ?_, (fun _ _ _ _ hc => by cases hc)⟩
                      cases hc
                      have hconvEv := hconvPost rfl
                      have hRef : ((G3.handles.val val1).join (G3.handles.val val2)).Refines oJoin := by
                        intro Δ' hal'
                        have hA1 : (G3.handles.val val1).Allows Δ' :=
                          hGval1_3.symm ▸ hdxUs Δ' (huV Δ' hal')
                        have hA2 : (G3.handles.val val2).Allows Δ' := hdyUs Δ' (huV1 Δ' hal')
                        exact (LocalOrigin.join_allows_refines hA1 hA2).1
                      exact ⟨G4, hp4, fun Δ' hcur hal' => hconvEv Δ' hcur (hRef Δ' hal')⟩
              cases s with
              | inr t =>
                rcases t with ⟨r', v'1, v'2, e4⟩
                obtain ⟨G4, hp4, hfalse, hferr⟩ := hsSpec.2 r' v'1 v'2 e4 rfl
                obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                refine ⟨G4, (hp23.trans hp4).withD_self, ?_⟩
                cases r' with
                | Err _ => exact failure_withD_be en.d (hferr _ rfl)
                | Ok b' => intro hb'; exact absurd (hfalse b' rfl) (by rw [hb']; decide)
              | inl e4 =>
                obtain ⟨G4, hp4, hdomConv⟩ := hsSpec.1 e4 rfl
                have hp14 := hp23.trans hp4
                have hdxR4 : ReadsVal (EngineRd e4) val1 dx := hdxR3.mono hp4.ext
                have hGval1_4 : G4.handles.val val1 = G2.handles.val val1 :=
                  (hp4.ghost.valOrigin hdxR3).trans hGval1_3
                obtain ⟨⟨v2, e5⟩, hfr, h2⟩ := bind_eq_ok h2
                obtain ⟨G5, hp5, hv2R5, hG5v2⟩ := Inv.of_fresh hp14.inv hdxR4 hfr
                have hp15 := hp14.trans hp5
                obtain ⟨i3, hi3, h2⟩ := bind_eq_ok h2
                have hi3Val : i3.val = en.d.val + 1 :=
                  hp14.sameD ▸ next_fresh_depth_be hfr hi3 hp5.sameD
                let e5d : nbe.Engine := { e5 with d := i3 }
                have hinv5d : Inv W G5 Δ e5d := Inv.withD hp5.inv i3
                have hvR5d : ReadsVal (EngineRd e5d) v (.lam d1 σ1 b1) := hvR.mono hp15.ext
                have hv1R5d : ReadsVal (EngineRd e5d) v1 (.lam d2 σ2 b2) := hv1R.mono hp15.ext
                have hv2R5d : ReadsVal (EngineRd e5d) v2 (.rigidVar en.d.val dx) := by
                  simpa [e5d, withD_rd, hp14.sameD] using hv2R5
                have hGv5 : G5.handles.val v = G.handles.val v := hp15.ghost.valOrigin hvR
                have hGv1_5 : G5.handles.val v1 = G.handles.val v1 := hp15.ghost.valOrigin hv1R
                have hv2Us : UsableBy oJoin (G5.handles.val v2) := by
                  rw [hG5v2, hGval1_4]; exact hdxUs.trans huV
                have hle : en.d.val ≤ i3.val := hi3Val ▸ Nat.le_succ _
                have hdxB0 : dx.Below en.d.val := hdxSc en.d.val haxB
                have hdyB0 : dy.Below en.d.val := hdySc en.d.val hayB
                have hσ1B0 : σ1.Below en.d.val := by cases haxB; assumption
                have hσ2B0 : σ2.Below en.d.val := by cases hayB; assumption
                have haxB5d : (CVal.lam d1 σ1 b1).Below e5d.d.val := CVal.Below.mono hle haxB
                have hayB5d : (CVal.lam d2 σ2 b2).Below e5d.d.val := CVal.Below.mono hle hayB
                have hv2B5d : (CVal.rigidVar en.d.val dx).Below e5d.d.val :=
                  .neutral (.rigid (show en.d.val < i3.val from hi3Val ▸ Nat.lt_succ_self _) (CVal.Below.mono hle hdxB0))
                    (fun _ hm => by cases hm)
                obtain ⟨⟨r3, e6⟩, happ1, h2⟩ := bind_eq_ok h2
                obtain ⟨G6, hp6, happ1Post⟩ := ih.apply hinv5d hvR5d hv2R5d
                  haxB5d hv2B5d (hGv5.symm ▸ hvA) (hv2Us Δ hoJoinA) happ1
                cases r3 with
                | Err eErr =>
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                  exact ⟨G6, hp15.trans_withD hp6, failure_withD_be en.d happ1Post⟩
                | Ok val3 =>
                  obtain ⟨bx, hbxR, hbxSc, hbxUs, hbxEv⟩ := happ1Post
                  rw [hGv5] at hbxUs hbxEv
                  have hv1R6 : ReadsVal (EngineRd e6) v1 (.lam d2 σ2 b2) := hv1R5d.mono hp6.ext
                  have hv2R6 : ReadsVal (EngineRd e6) v2 (.rigidVar en.d.val dx) := hv2R5d.mono hp6.ext
                  have hGv1_6 : G6.handles.val v1 = G.handles.val v1 :=
                    (hp6.ghost.valOrigin hv1R5d).trans hGv1_5
                  have hGv2_6 : G6.handles.val v2 = G5.handles.val v2 := hp6.ghost.valOrigin hv2R5d
                  obtain ⟨⟨r4, e7⟩, happ2, h2⟩ := bind_eq_ok h2
                  obtain ⟨G7, hp7, happ2Post⟩ := ih.apply hp6.inv hv1R6 hv2R6
                    (hp6.sameD.symm ▸ hayB5d) (hp6.sameD.symm ▸ hv2B5d)
                    (hGv1_6.symm ▸ hv1A) (hGv2_6.symm ▸ hv2Us Δ hoJoinA) happ2
                  have hp67 := hp6.trans hp7
                  cases r4 with
                  | Err eErr =>
                    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                    exact ⟨G7, hp15.trans_withD hp67, failure_withD_be en.d happ2Post⟩
                  | Ok val4 =>
                    obtain ⟨by', hbyR, hbySc, hbyUs, hbyEv⟩ := happ2Post
                    rw [hGv1_6, hGv2_6] at hbyUs hbyEv
                    have hbxR7 : ReadsVal (EngineRd e7) val3 bx := hbxR.mono hp7.ext
                    have hGval3_7 : G7.handles.val val3 = G6.handles.val val3 := hp7.ghost.valOrigin hbxR
                    have hval3Us : UsableBy oJoin (G7.handles.val val3) := by
                      rw [hGval3_7]
                      intro Δ' hal'
                      exact hbxUs Δ' (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
                    have hval4Us : UsableBy oJoin (G7.handles.val val4) := by
                      intro Δ' hal'
                      exact hbyUs Δ' (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
                    have hbxB7 : bx.Below e7.d.val := hp67.sameD.symm ▸ hbxSc e5d.d.val ⟨haxB5d, hv2B5d⟩
                    have hbyB7 : by'.Below e7.d.val := hp67.sameD.symm ▸ hbySc e5d.d.val ⟨hayB5d, hv2B5d⟩
                    obtain ⟨vw7, hvw7, h2⟩ := bind_eq_ok h2
                    simp only [hvw7, bind_ok] at h2
                    obtain ⟨v4, hv4, h2⟩ := bind_eq_ok h2
                    obtain ⟨v5, hv5, h2⟩ := bind_eq_ok h2
                    obtain ⟨b2Lam, hb2Lam, h2⟩ := bind_eq_ok h2
                    cases b2Lam with
                    | true =>
                      -- Both bodies are lambdas: recurse via `conv_lambdas_loop` and apply `convLamNested`!
                      have hIsLamBx : IsLam bx := by
                        cases v4 with
                        | Lam _ _ _ =>
                          have hsv4 := view_val_slot hvw7 hv4
                          cases hbxR7 with
                          | lam hsv _ => trivial
                          | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                            rw [hsv4] at hsv; cases hsv
                        | Neutral _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
                          cases Result.ok_injective hb2Lam
                      have hIsLamBy : IsLam by' := by
                        cases v4 with
                        | Lam _ _ _ =>
                          cases v5 with
                          | Lam _ _ _ =>
                            have hsv5 := view_val_slot hvw7 hv5
                            cases hbyR with
                            | lam hsv _ => trivial
                            | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                              rw [hsv5] at hsv; cases hsv
                          | Neutral _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
                            cases Result.ok_injective hb2Lam
                        | Neutral _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
                          cases Result.ok_injective hb2Lam
                      obtain ⟨G8, hp8, hrecPost⟩ := ih.conv_lambdas_loop hp7.inv hbxR7 hbyR
                        hIsLamBx hIsLamBy hbxB7 hbyB7 (hval3Us Δ hoJoinA) (hval4Us Δ hoJoinA) h2
                      have hpFinal : EnginePost W G Δ en { en' with d := en.d } G8 := by
                        have h68 := hp67.trans hp8
                        have h1 := hp15.trans_withD h68
                        simpa using h1
                      refine ⟨G8, hpFinal, ?_⟩
                      cases r with
                      | Err f => exact failure_withD_be (f := f) en.d hrecPost
                      | Ok bRes =>
                        intro hbRes Δ' hcur hal'
                        have hG4to8 : LocalTable.Grows G4.locals G8.locals :=
                          LocalTable.Grows.trans hp5.ghost.locals
                            (LocalTable.Grows.trans hp67.ghost.locals hp8.ghost.locals)
                        have hdomX' := (Evidence.mono_locals
                          (LocalTable.Grows.trans hp3.ghost.locals (LocalTable.Grows.trans hp4.ghost.locals hG4to8)) hdxEv)
                          Δ' hcur (huV Δ' hal')
                        have hdomY' := (Evidence.mono_locals (LocalTable.Grows.trans hp4.ghost.locals hG4to8) hdyEv)
                          Δ' hcur (huV1 Δ' hal')
                        have hdomC' := conv_ev_mono_be hG4to8 hdomConv Δ' hcur hal'
                        have happX' := (Evidence.mono_locals (LocalTable.Grows.trans hp7.ghost.locals hp8.ghost.locals) hbxEv)
                          Δ' hcur (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
                        have happY' := (Evidence.mono_locals hp8.ghost.locals hbyEv)
                          Δ' hcur (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
                        have hRefBody : ((G7.handles.val val3).join (G7.handles.val val4)).Allows Δ' :=
                          (LocalOrigin.join_allows_refines (hval3Us Δ' hal') (hval4Us Δ' hal')).1
                        have hbodyC' := hrecPost hbRes Δ' hcur hRefBody
                        exact .inl (convLamNested_finish hdomX' hdomY' hσ1B0 hσ2B0 hdxB0 hdyB0
                          happX' happY' hIsLamBx hIsLamBy hdomC' hbodyC')
                    | false =>
                      -- Check body types via `body_type` + `conv_types`, then `conv` bodies → `convLam` + `bodiesTyped`!
                      have hvR7 : ReadsVal (EngineRd e7) v (.lam d1 σ1 b1) := hvR5d.mono hp67.ext
                      have hv1R7 : ReadsVal (EngineRd e7) v1 (.lam d2 σ2 b2) := hv1R5d.mono hp67.ext
                      have hv2R7 : ReadsVal (EngineRd e7) v2 (.rigidVar en.d.val dx) := hv2R5d.mono hp67.ext
                      have hGv7 : G7.handles.val v = G.handles.val v :=
                        (hp67.ghost.valOrigin hvR5d).trans hGv5
                      have hGv1_7 : G7.handles.val v1 = G.handles.val v1 :=
                        (hp67.ghost.valOrigin hv1R5d).trans hGv1_5
                      have hGv2_7 : G7.handles.val v2 = G5.handles.val v2 :=
                        hp67.ghost.valOrigin hv2R5d
                      obtain ⟨⟨r5, e8⟩, hbt1, h2⟩ := bind_eq_ok h2
                      obtain ⟨G8, hp8, hbt1Post⟩ := ih.body_type hp7.inv hvR7 hv2R7
                        (hp67.sameD.symm ▸ haxB5d) (hp67.sameD.symm ▸ hv2B5d)
                        (hGv7.symm ▸ hvA) (hGv2_7.symm ▸ hv2Us Δ hoJoinA) hbt1
                      have hp68 := hp67.trans hp8
                      cases r5 with
                      | Err eErr =>
                        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                        exact ⟨G8, hp15.trans_withD hp68, failure_withD_be en.d hbt1Post⟩
                      | Ok val5 =>
                        obtain ⟨t1, ht1R, ht1Sc, ht1Us, ht1Ev⟩ := hbt1Post
                        rw [hGv7, hGv2_7] at ht1Us ht1Ev
                        have hv1R8 : ReadsVal (EngineRd e8) v1 (.lam d2 σ2 b2) := hv1R7.mono hp8.ext
                        have hv2R8 : ReadsVal (EngineRd e8) v2 (.rigidVar en.d.val dx) := hv2R7.mono hp8.ext
                        have hGv1_8 : G8.handles.val v1 = G.handles.val v1 :=
                          (hp8.ghost.valOrigin hv1R7).trans hGv1_7
                        have hGv2_8 : G8.handles.val v2 = G5.handles.val v2 :=
                          (hp8.ghost.valOrigin hv2R7).trans hGv2_7
                        obtain ⟨⟨r6, e9⟩, hbt2, h2⟩ := bind_eq_ok h2
                        obtain ⟨G9, hp9, hbt2Post⟩ := ih.body_type hp8.inv hv1R8 hv2R8
                          (hp68.sameD.symm ▸ hayB5d) (hp68.sameD.symm ▸ hv2B5d)
                          (hGv1_8.symm ▸ hv1A) (hGv2_8.symm ▸ hv2Us Δ hoJoinA) hbt2
                        have hp69 := hp68.trans hp9
                        cases r6 with
                        | Err eErr =>
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                          exact ⟨G9, hp15.trans_withD hp69, failure_withD_be en.d hbt2Post⟩
                        | Ok val6 =>
                          obtain ⟨t2, ht2R, ht2Sc, ht2Us, ht2Ev⟩ := hbt2Post
                          rw [hGv1_8, hGv2_8] at ht2Us ht2Ev
                          have ht1R9 : ReadsVal (EngineRd e9) val5 t1 := ht1R.mono hp9.ext
                          have hGval5_9 : G9.handles.val val5 = G8.handles.val val5 := hp9.ghost.valOrigin ht1R
                          have ht1UsO : UsableBy oJoin (G9.handles.val val5) := by
                            rw [hGval5_9]
                            intro Δ' hal'
                            exact ht1Us Δ' (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
                          have ht2UsO : UsableBy oJoin (G9.handles.val val6) := by
                            intro Δ' hal'
                            exact ht2Us Δ' (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
                          obtain ⟨⟨r7, e10⟩, hct, h2⟩ := bind_eq_ok h2
                          obtain ⟨G10, hp10, hctPost⟩ := ih.conv_types hp9.inv ht1R9 ht2R
                            (hp69.sameD.symm ▸ ht1Sc e5d.d.val ⟨haxB5d, hv2B5d⟩)
                            (hp69.sameD.symm ▸ ht2Sc e5d.d.val ⟨hayB5d, hv2B5d⟩)
                            (ht1UsO Δ hoJoinA) (ht2UsO Δ hoJoinA) hct
                          have hp610 := hp69.trans hp10
                          cases r7 with
                          | Err eErr =>
                            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                            exact ⟨G10, hp15.trans_withD hp610, failure_withD_be en.d hctPost⟩
                          | Ok val7 =>
                            cases val7 with
                            | false =>
                              obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                              exact ⟨G10, hp15.trans_withD hp610, fun hc => by cases hc⟩
                            | true =>
                              have htyConv := hctPost rfl
                              have hp710 := hp8.trans (hp9.trans hp10)
                              have hbxR10 : ReadsVal (EngineRd e10) val3 bx := hbxR7.mono hp710.ext
                              have hbyR10 : ReadsVal (EngineRd e10) val4 by' := hbyR.mono hp710.ext
                              have hGval3_10 : G10.handles.val val3 = G7.handles.val val3 := hp710.ghost.valOrigin hbxR7
                              have hGval4_10 : G10.handles.val val4 = G7.handles.val val4 := hp710.ghost.valOrigin hbyR
                              obtain ⟨⟨r8, e11⟩, hconvB, h2⟩ := bind_eq_ok h2
                              obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                              obtain ⟨G11, hp11, hconvBPost⟩ := ih.conv hp10.inv hbxR10 hbyR10
                                (hp710.sameD.symm ▸ hbxB7) (hp710.sameD.symm ▸ hbyB7)
                                (hGval3_10.symm ▸ hval3Us Δ hoJoinA) (hGval4_10.symm ▸ hval4Us Δ hoJoinA) hconvB
                              have hp611 := hp610.trans hp11
                              refine ⟨G11, hp15.trans_withD hp611, ?_⟩
                              cases r8 with
                              | Err _ => exact failure_withD_be en.d hconvBPost
                              | Ok b8 =>
                                intro hb8 Δ' hcur hal'
                                have hG4to11 : LocalTable.Grows G4.locals G11.locals :=
                                  LocalTable.Grows.trans hp5.ghost.locals hp611.ghost.locals
                                have hdomX' := (Evidence.mono_locals
                                  (LocalTable.Grows.trans hp3.ghost.locals (LocalTable.Grows.trans hp4.ghost.locals hG4to11)) hdxEv)
                                  Δ' hcur (huV Δ' hal')
                                have hdomY' := (Evidence.mono_locals (LocalTable.Grows.trans hp4.ghost.locals hG4to11) hdyEv)
                                  Δ' hcur (huV1 Δ' hal')
                                have hdomC' := conv_ev_mono_be hG4to11 hdomConv Δ' hcur hal'
                                have happX' := (Evidence.mono_locals
                                  (LocalTable.Grows.trans hp7.ghost.locals (LocalTable.Grows.trans hp710.ghost.locals hp11.ghost.locals)) hbxEv)
                                  Δ' hcur (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
                                have happY' := (Evidence.mono_locals
                                  (LocalTable.Grows.trans hp710.ghost.locals hp11.ghost.locals) hbyEv)
                                  Δ' hcur (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
                                have hbt1G11 : ScopedEvidence W G11 ((G.handles.val v).join (G5.handles.val v2)) Δ.scope
                                    (.infer .full (σ1.push (.rigidVar en.d.val dx)) b1 t1) :=
                                  scoped_evidence_mono_be
                                    (LocalTable.Grows.trans hp9.ghost.locals (LocalTable.Grows.trans hp10.ghost.locals hp11.ghost.locals))
                                    (fun s info h => hp11.ghost.scopes s info (hp10.ghost.scopes s info (hp9.ghost.scopes s info h)))
                                    (fun _ h => h) ht1Ev
                                have hbt2G11 : ScopedEvidence W G11 ((G.handles.val v1).join (G5.handles.val v2)) Δ.scope
                                    (.infer .full (σ2.push (.rigidVar en.d.val dx)) b2 t2) :=
                                  scoped_evidence_mono_be (LocalTable.Grows.trans hp10.ghost.locals hp11.ghost.locals)
                                    (fun s info h => hp11.ghost.scopes s info (hp10.ghost.scopes s info h))
                                    (fun _ h => h) ht2Ev
                                obtain ⟨info1, _, hder1⟩ := hbt1G11
                                obtain ⟨info2, _, hder2⟩ := hbt2G11
                                have hinf1' : Derives W (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_)
                                    (.infer .full (σ1.push (.rigidVar en.d.val dx)) b1 t1) :=
                                  hder1 (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_) hcur rfl rfl rfl rfl
                                    (origin_allows_rescope (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1)
                                have hinf2' : Derives W (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                    (.infer .full (σ2.push (.rigidVar en.d.val dx)) b2 t2) :=
                                  hder2 (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_) hcur rfl rfl rfl rfl
                                    (origin_allows_rescope (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1)
                                have htyC' := conv_ev_mono_be hp11.ghost.locals htyConv Δ' hcur
                                  (LocalOrigin.join_allows_refines (ht1UsO Δ' hal') (ht2UsO Δ' hal')).1
                                have hBodiesTyped : Derives W Δ' (.bodiesTyped d1 σ1 b1 d2 σ2 b2 en.d.val dx) := by
                                  rcases htyC' with hT | hT
                                  · exact .bodiesTyped (dirT := true) hinf1' hinf2' (fun _ => hT) (fun hc => by cases hc)
                                  · exact .bodiesTyped (dirT := false) hinf1' hinf2' (fun hc => by cases hc) (fun _ => hT)
                                have hbodyC' := hconvBPost hb8 Δ' hcur
                                  (LocalOrigin.join_allows_refines (hGval3_10.symm ▸ hval3Us Δ' hal')
                                    (hGval4_10.symm ▸ hval4Us Δ' hal')).1
                                exact .inl (convLam_finish hdomX' hdomY' hσ1B0 hσ2B0 hdxB0 hdyB0
                                  happX' happY' hBodiesTyped hdomC' hbodyC')

/-! ### 6. `conv_lambdas.closure` -/

theorem conv_lambdas_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvLambdasClosureSpec W
      (Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
        (Proof.Core.body fs)) := by
  unfold ConvLambdasClosureSpec
  intro G Δ v v1 en i ax ay r c' b0 b1 b2 hinv hvR hv1R hlamX hlamY haxB hayB hvA hv1A h
  rw [Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.body] at h
  obtain ⟨⟨r1, v2, v3, e1⟩, hloop, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  refine ⟨fun c1 => rfl, ?_⟩
  exact ih.conv_lambdas_loop hinv hvR hv1R hlamX hlamY haxB hayB hvA hv1A hloop

/-! ### 7. `conv_lambdas` -/

theorem conv_lambdas_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvLambdasSpec W (Proof.Core.conv_lambdas (Proof.Core.body fs)) := by
  unfold ConvLambdasSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR hlamX hlamY haxB hayB hxA hyA h
  rw [Proof.Core.conv_lambdas.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_lambdas.body] at h
  obtain ⟨⟨res, c', _, _, b2⟩, hcall, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hb2, G', hp', hpost⟩ := ih.conv_lambdas_c hinv hxR hyR hlamX hlamY haxB hayB hxA hyA hcall
  have heq : (b2 c').2.2.1 = c'.2.2.1 := hb2 c'
  rw [heq]
  exact ⟨G', hp', hpost⟩

/-! ### 8. `conv_eta.closure` -/

theorem conv_eta_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvEtaClosureSpec W
      (Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once
        (Proof.Core.body fs)) := by
  unfold ConvEtaClosureSpec
  intro G Δ lam other xv en en' d b σ ch args vx o r
    hinv hlamR hothR hxvR hlamB hothB hxvB hoA hlamUs hothUs hxvUs h
  rw [Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.body] at h
  obtain ⟨⟨r0, e1⟩, happ1, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, happ1Post⟩ := ih.apply hinv hlamR hxvR hlamB hxvB (hlamUs Δ hoA) (hxvUs Δ hoA) happ1
  cases r0 with
  | Err eErr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, happ1Post⟩
  | Ok blV =>
    obtain ⟨bl, hblR, hblSc, hblUs, hblEv⟩ := happ1Post
    have hothR1 : ReadsVal (EngineRd e1) other (.neutral ch args) := hothR.mono hp1.ext
    have hxvR1 : ReadsVal (EngineRd e1) xv vx := hxvR.mono hp1.ext
    have hG1oth : G1.handles.val other = G.handles.val other := hp1.ghost.valOrigin hothR
    have hG1xv : G1.handles.val xv = G.handles.val xv := hp1.ghost.valOrigin hxvR
    obtain ⟨⟨r1, e2⟩, happ2, h⟩ := bind_eq_ok h
    obtain ⟨G2, hp2, happ2Post⟩ := ih.apply hp1.inv hothR1 hxvR1
      (hp1.sameD.symm ▸ hothB) (hp1.sameD.symm ▸ hxvB)
      (hG1oth.symm ▸ hothUs Δ hoA) (hG1xv.symm ▸ hxvUs Δ hoA) happ2
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err eErr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, happ2Post⟩
    | Ok boV =>
      obtain ⟨bo, hboR, hboSc, hboUs, hboEv⟩ := happ2Post
      rw [hG1oth, hG1xv] at hboUs hboEv
      have hlamR2 : ReadsVal (EngineRd e2) lam (.lam d σ b) := hlamR.mono hp12.ext
      have hxvR2 : ReadsVal (EngineRd e2) xv vx := hxvR.mono hp12.ext
      have hG2lam : G2.handles.val lam = G.handles.val lam := hp12.ghost.valOrigin hlamR
      have hG2xv : G2.handles.val xv = G.handles.val xv := hp12.ghost.valOrigin hxvR
      obtain ⟨⟨r2, e3⟩, hbt, h⟩ := bind_eq_ok h
      obtain ⟨G3, hp3, hbtPost⟩ := ih.body_type hp2.inv hlamR2 hxvR2
        (hp12.sameD.symm ▸ hlamB) (hp12.sameD.symm ▸ hxvB)
        (hG2lam.symm ▸ hlamUs Δ hoA) (hG2xv.symm ▸ hxvUs Δ hoA) hbt
      have hp13 := hp12.trans hp3
      cases r2 with
      | Err eErr =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G3, hp13, hbtPost⟩
      | Ok tlV =>
        obtain ⟨tl, htlR, htlSc, htlUs, htlEv⟩ := hbtPost
        rw [hG2lam, hG2xv] at htlUs htlEv
        have hboR3 : ReadsVal (EngineRd e3) boV bo := hboR.mono hp3.ext
        have hG3bo : G3.handles.val boV = G2.handles.val boV := hp3.ghost.valOrigin hboR
        have hboUsO : UsableBy o (G3.handles.val boV) := by
          rw [hG3bo]; intro Δ' hal'
          exact hboUs Δ' (LocalOrigin.join_allows_refines (hothUs Δ' hal') (hxvUs Δ' hal')).1
        obtain ⟨⟨r3, e4⟩, hchk, h⟩ := bind_eq_ok h
        obtain ⟨G4, hp4, hchkPost⟩ := ih.checked_type hp3.inv hboR3
          (hp13.sameD.symm ▸ hboSc en.d.val ⟨hothB, hxvB⟩) (hboUsO Δ hoA) hchk
        have hp14 := hp13.trans hp4
        cases r3 with
        | Err eErr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G4, hp14, hchkPost⟩
        | Ok tbV =>
          obtain ⟨tb, htbR, htbSc, htbUs, htbEv⟩ := hchkPost
          have htlR4 : ReadsVal (EngineRd e4) tlV tl := htlR.mono hp4.ext
          have hG4tl : G4.handles.val tlV = G3.handles.val tlV := hp4.ghost.valOrigin htlR
          have htlUsO : UsableBy o (G4.handles.val tlV) := by
            rw [hG4tl]; intro Δ' hal'
            exact htlUs Δ' (LocalOrigin.join_allows_refines (hlamUs Δ' hal') (hxvUs Δ' hal')).1
          have htbUsO : UsableBy o (G4.handles.val tbV) := htbUs.trans hboUsO
          obtain ⟨⟨r4, e5⟩, hct, h⟩ := bind_eq_ok h
          obtain ⟨G5, hp5, hctPost⟩ := ih.conv_types hp4.inv htlR4 htbR
            (hp14.sameD.symm ▸ htlSc en.d.val ⟨hlamB, hxvB⟩)
            (hp14.sameD.symm ▸ htbSc en.d.val (hboSc en.d.val ⟨hothB, hxvB⟩))
            (htlUsO Δ hoA) (htbUsO Δ hoA) hct
          have hp15 := hp14.trans hp5
          cases r4 with
          | Err eErr =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G5, hp15, hctPost⟩
          | Ok b4 =>
            cases b4 with
            | false =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G5, hp15, fun hc => by cases hc⟩
            | true =>
              have htyConv := hctPost rfl
              have hp25 := hp2.trans (hp3.trans (hp4.trans hp5))
              have hp35 := hp3.trans (hp4.trans hp5)
              have hblR5 : ReadsVal (EngineRd e5) blV bl := hblR.mono hp25.ext
              have hboR5 : ReadsVal (EngineRd e5) boV bo := hboR.mono hp35.ext
              have hG5bl : G5.handles.val blV = G1.handles.val blV := hp25.ghost.valOrigin hblR
              have hG5bo : G5.handles.val boV = G2.handles.val boV := hp35.ghost.valOrigin hboR
              have hblUsO : UsableBy o (G5.handles.val blV) := by
                rw [hG5bl]; intro Δ' hal'
                exact hblUs Δ' (LocalOrigin.join_allows_refines (hlamUs Δ' hal') (hxvUs Δ' hal')).1
              have hboUsO5 : UsableBy o (G5.handles.val boV) := by
                rw [hG5bo]; intro Δ' hal'
                exact hboUs Δ' (LocalOrigin.join_allows_refines (hothUs Δ' hal') (hxvUs Δ' hal')).1
              obtain ⟨G6, hp6, hconvPost⟩ := ih.conv hp5.inv hblR5 hboR5
                (hp15.sameD.symm ▸ hblSc en.d.val ⟨hlamB, hxvB⟩)
                (hp15.sameD.symm ▸ hboSc en.d.val ⟨hothB, hxvB⟩)
                (hblUsO Δ hoA) (hboUsO5 Δ hoA) h
              refine ⟨G6, hp15.trans hp6, ?_⟩
              cases r with
              | Err _ => exact hconvPost
              | Ok bRes =>
                intro hbRes
                have hblEv6 : Evidence W G6.locals o (.apply (.lam d σ b) vx bl) := fun Δ' hcur hal' =>
                  (Evidence.mono_locals (LocalTable.Grows.trans hp25.ghost.locals hp6.ghost.locals) hblEv) Δ' hcur
                    (LocalOrigin.join_allows_refines (hlamUs Δ' hal') (hxvUs Δ' hal')).1
                have hboEv6 : Evidence W G6.locals o (.apply (.neutral ch args) vx bo) := fun Δ' hcur hal' =>
                  (Evidence.mono_locals (LocalTable.Grows.trans hp35.ghost.locals hp6.ghost.locals) hboEv) Δ' hcur
                    (LocalOrigin.join_allows_refines (hothUs Δ' hal') (hxvUs Δ' hal')).1
                have htlEv6 : ScopedEvidence W G6 o Δ.scope (.infer .full (σ.push vx) b tl) :=
                  scoped_evidence_mono_be
                    (LocalTable.Grows.trans hp4.ghost.locals (LocalTable.Grows.trans hp5.ghost.locals hp6.ghost.locals))
                    (fun s info h => hp6.ghost.scopes s info (hp5.ghost.scopes s info (hp4.ghost.scopes s info h)))
                    (fun Δ' hal' => (LocalOrigin.join_allows_refines (hlamUs Δ' hal') (hxvUs Δ' hal')).1) htlEv
                have htbEv6 : ScopedEvidence W G6 o Δ.scope (.vtype .full bo tb) :=
                  scoped_evidence_mono_be (LocalTable.Grows.trans hp5.ghost.locals hp6.ghost.locals)
                    (fun s info h => hp6.ghost.scopes s info (hp5.ghost.scopes s info h)) hboUsO htbEv
                have htyConv6 : ConversionEvidence W G6.locals o tl tb := fun Δ' hcur hal' =>
                  conv_ev_mono_be hp6.ghost.locals htyConv Δ' hcur
                    (LocalOrigin.join_allows_refines (htlUsO Δ' hal') (htbUsO Δ' hal')).1
                have hbodyConv6 : ConversionEvidence W G6.locals o bl bo := fun Δ' hcur hal' =>
                  hconvPost hbRes Δ' hcur (LocalOrigin.join_allows_refines (hblUsO Δ' hal') (hboUsO5 Δ' hal')).1
                exact ⟨bl, bo, tl, tb, hblEv6, hboEv6, htlEv6, htbEv6, htyConv6, hbodyConv6⟩

/-! ### 9. `conv_eta` -/

theorem conv_eta_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvEtaSpec W (Proof.Core.conv_eta (Proof.Core.body fs)) := by
  unfold ConvEtaSpec
  intro G Δ en en' lam other d b σ ch args r hinv hlamR hothR hlamB hothB hlamA hothA h
  rw [Proof.Core.conv_eta.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_eta.body] at h
  obtain ⟨⟨r0, e1⟩, hvt, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hvtPost⟩ := ih.value_type hinv hothR hothB hothA hvt
  cases r0 with
  | Err eErr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok tv =>
    obtain ⟨t, htR, htSc, htUs, htEv⟩ := hvtPost
    obtain ⟨⟨r1, e2⟩, hwh, h⟩ := bind_eq_ok h
    obtain ⟨G2, hp2, hwhPost⟩ := ih.whnf hp1.inv htR
      (hp1.sameD.symm ▸ htSc en.d.val hothB) (htUs Δ hothA) hwh
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err eErr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, (by receipt)⟩
    | Ok pv =>
      obtain ⟨P, hPR, hPSc, hPUs, hPEv⟩ := hwhPost
      have hPUsOth : UsableBy (G.handles.val other) (G2.handles.val pv) := hPUs.trans htUs
      obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
      obtain ⟨bPi, hbPi, h⟩ := bind_eq_ok h
      cases bPi with
      | false =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, fun hc => by cases hc⟩
      | true =>
        have hIsPiP : IsPi P := (view_is_pi_spec hvw2 hPR hbPi).mp rfl
        have hlamR2 : ReadsVal (EngineRd e2) lam (.lam d σ b) := hlamR.mono hp12.ext
        have hG2lam : G2.handles.val lam = G.handles.val lam := hp12.ghost.valOrigin hlamR
        obtain ⟨⟨r2, e3⟩, hld1, h⟩ := bind_eq_ok h
        obtain ⟨G3, hp3, hld1Post⟩ := ih.lam_domain hp2.inv hlamR2 (.inl ⟨d, σ, b, rfl⟩)
          (hp12.sameD.symm ▸ hlamB) (hG2lam.symm ▸ hlamA) hld1
        have hp13 := hp12.trans hp3
        cases r2 with
        | Err eErr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp13, hld1Post⟩
        | Ok dlV =>
          obtain ⟨dl, hdlR, hdlSc, hdlUs, hdlEv⟩ := hld1Post
          rw [hG2lam] at hdlUs hdlEv
          have hPR3 : ReadsVal (EngineRd e3) pv P := hPR.mono hp3.ext
          have hG3pv : G3.handles.val pv = G2.handles.val pv := hp3.ghost.valOrigin hPR
          have hPB0 : P.Below en.d.val := hPSc en.d.val (htSc en.d.val hothB)
          obtain ⟨⟨r3, e4⟩, hld2, h⟩ := bind_eq_ok h
          obtain ⟨G4, hp4, hld2Post⟩ := ih.lam_domain hp3.inv hPR3 (.inr hIsPiP)
            (hp13.sameD.symm ▸ hPB0) (hG3pv.symm ▸ hPUsOth Δ hothA) hld2
          have hp14 := hp13.trans hp4
          cases r3 with
          | Err eErr =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G4, hp14, hld2Post⟩
          | Ok dtV =>
            obtain ⟨dt, hdtR, hdtSc, hdtUs, hdtEv⟩ := hld2Post
            rw [hG3pv] at hdtUs hdtEv
            have hdlR4 : ReadsVal (EngineRd e4) dlV dl := hdlR.mono hp4.ext
            have hG4dl : G4.handles.val dlV = G3.handles.val dlV := hp4.ghost.valOrigin hdlR
            have hdlB0 : dl.Below en.d.val := hdlSc en.d.val hlamB
            have hdtB0 : dt.Below en.d.val := hdtSc en.d.val hPB0
            obtain ⟨⟨r4, e5⟩, hcvD, h⟩ := bind_eq_ok h
            obtain ⟨G5, hp5, hcvDPost⟩ := ih.conv hp4.inv hdlR4 hdtR
              (hp14.sameD.symm ▸ hdlB0) (hp14.sameD.symm ▸ hdtB0)
              (hG4dl.symm ▸ hdlUs Δ hlamA) ((hdtUs.trans hPUsOth) Δ hothA) hcvD
            have hp15 := hp14.trans hp5
            cases r4 with
            | Err eErr =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G5, hp15, hcvDPost⟩
            | Ok b4 =>
              cases b4 with
              | false =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G5, hp15, fun hc => by cases hc⟩
              | true =>
                have hdomConv := hcvDPost rfl
                have hdlR5 : ReadsVal (EngineRd e5) dlV dl := hdlR4.mono hp5.ext
                have hdomV : ValAt G5 Δ (EngineRd e5) e5.d dlV :=
                  ⟨dl, hdlR5, by rw [hp15.sameD]; exact hdlB0,
                    by rw [(hp5.ghost.valOrigin hdlR4).trans hG4dl]; exact hdlUs Δ hlamA⟩
                obtain ⟨G6, e6, xv, d1, r0, e7, hp6, hxvR6, hG6xv, hd1Val, hinv6d, hcall, hunderPost⟩ :=
                  under_spec hp5.inv hdlR5 h
                have hp16 := hp15.trans hp6
                let oJoin := (G.handles.val lam).join (G.handles.val other)
                obtain ⟨hoJoinA, huLam, huOth⟩ := LocalOrigin.join_allows_refines hlamA hothA
                have hle : en.d.val ≤ d1.val := by rw [hd1Val, hp15.sameD]; omega
                have hxvR6' : ReadsVal (EngineRd { e6 with d := d1 }) xv (.rigidVar en.d.val dl) := by
                  simpa [withD_rd, hp15.sameD] using hxvR6
                have hxvB6 : (CVal.rigidVar en.d.val dl).Below d1.val :=
                  .neutral (.rigid (by rw [hd1Val, hp15.sameD]; omega) (CVal.Below.mono hle hdlB0))
                    (fun _ hm => by cases hm)
                have hG6lam : G6.handles.val lam = G.handles.val lam := hp16.ghost.valOrigin hlamR
                have hG6oth : G6.handles.val other = G.handles.val other := hp16.ghost.valOrigin hothR
                have hG5dl : G5.handles.val dlV = G3.handles.val dlV :=
                  (hp5.ghost.valOrigin hdlR4).trans hG4dl
                have hxvUsO : UsableBy oJoin (G6.handles.val xv) := by
                  rw [hG6xv, hG5dl]; exact hdlUs.trans huLam
                obtain ⟨G7, hp7, hcallPost⟩ := ih.conv_eta_c hinv6d
                  (hlamR.mono hp16.ext) (hothR.mono hp16.ext) hxvR6'
                  (CVal.Below.mono hle hlamB) (CVal.Below.mono hle hothB) hxvB6
                  hoJoinA (hG6lam.symm ▸ huLam) (hG6oth.symm ▸ huOth) hxvUsO hcall
                obtain ⟨hpUnder, _, hrEq⟩ := hunderPost G7 hp7
                refine ⟨G7, hp15.trans hpUnder, ?_⟩
                cases r0 with
                | Err _ =>
                  obtain ⟨e, rfl, hbf⟩ := hrEq
                  have hdom7 : ValAt G7 Δ (EngineRd e7) e5.d dlV := by
                    have h6 := ValAt.post hp6 hdomV
                    rw [hp6.sameD] at h6
                    exact ValAt.mono hp7.ext hp7.ghost h6
                  exact binder_failure_failureIn (en := { e7 with d := e5.d }) (u0 := ())
                    (FailureIn.of_rd_failure (en := e7) (u := ()) (u' := ()) rfl rfl hcallPost) hdom7 hbf
                | Ok bRes =>
                  subst hrEq
                  intro hbRes Δ' hcur hal'
                  obtain ⟨bl, bo, tl, tb, hblEv, hboEv, htlEv, htbEv, htyConv, hbodyConv⟩ := hcallPost hbRes
                  have hG5to7 : LocalTable.Grows G5.locals G7.locals :=
                    LocalTable.Grows.trans hp6.ghost.locals hp7.ghost.locals
                  have hG2to7 : LocalTable.Grows G2.locals G7.locals :=
                    LocalTable.Grows.trans hp3.ghost.locals
                      (LocalTable.Grows.trans hp4.ghost.locals (LocalTable.Grows.trans hp5.ghost.locals hG5to7))
                  have hvt' := (Evidence.mono_locals (LocalTable.Grows.trans hp2.ghost.locals hG2to7) htEv) Δ' hcur (huOth Δ' hal')
                  have hwh' := (Evidence.mono_locals hG2to7 hPEv) Δ' hcur (htUs Δ' (huOth Δ' hal'))
                  have hdl' := (Evidence.mono_locals
                    (LocalTable.Grows.trans hp4.ghost.locals (LocalTable.Grows.trans hp5.ghost.locals hG5to7)) hdlEv)
                    Δ' hcur (huLam Δ' hal')
                  have hdt' := (Evidence.mono_locals (LocalTable.Grows.trans hp5.ghost.locals hG5to7) hdtEv)
                    Δ' hcur (hPUsOth Δ' (huOth Δ' hal'))
                  have hdomC' := conv_ev_mono_be hG5to7 hdomConv Δ' hcur
                    (LocalOrigin.join_allows_refines
                      (hG4dl.symm ▸ hdlUs Δ' (huLam Δ' hal'))
                      ((hdtUs.trans hPUsOth) Δ' (huOth Δ' hal'))).1
                  have hbl' := hblEv Δ' hcur hal'
                  have hbo' := hboEv Δ' hcur hal'
                  obtain ⟨info1, hinfo1, hder1⟩ := htlEv
                  obtain ⟨info2, hinfo2, hder2⟩ := htbEv
                  have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
                  subst hinfoEq
                  have htl' : Derives W (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_)
                      (.infer .full (σ.push (.rigidVar en.d.val dl)) b tl) :=
                    hder1 (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_) hcur rfl rfl rfl rfl
                      (origin_allows_rescope hal')
                  have htb' : Derives W (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_)
                      (.vtype .full bo tb) :=
                    hder2 (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_) hcur rfl rfl rfl rfl
                      (origin_allows_rescope hal')
                  have htyC' := htyConv Δ' hcur hal'
                  have hbodyC' := hbodyConv Δ' hcur hal'
                  have hσB0 : σ.Below en.d.val := by cases hlamB; assumption
                  rcases hdomC' with hD | hD <;> rcases htyC' with hT | hT <;> rcases hbodyC' with hB | hB
                  · exact .inl (.convEta (dirD := true) (dirT := true) (dirB := true)
                      hvt' hwh' hIsPiP hdl' hdt' (fun _ => hD) (fun hc => by cases hc)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun _ => hT) (fun hc => by cases hc) (fun _ => hB) (fun hc => by cases hc))
                  · exact .inl (.convEta (dirD := true) (dirT := true) (dirB := false)
                      hvt' hwh' hIsPiP hdl' hdt' (fun _ => hD) (fun hc => by cases hc)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun _ => hT) (fun hc => by cases hc) (fun hc => by cases hc) (fun _ => hB))
                  · exact .inl (.convEta (dirD := true) (dirT := false) (dirB := true)
                      hvt' hwh' hIsPiP hdl' hdt' (fun _ => hD) (fun hc => by cases hc)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun hc => by cases hc) (fun _ => hT) (fun _ => hB) (fun hc => by cases hc))
                  · exact .inl (.convEta (dirD := true) (dirT := false) (dirB := false)
                      hvt' hwh' hIsPiP hdl' hdt' (fun _ => hD) (fun hc => by cases hc)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun hc => by cases hc) (fun _ => hT) (fun hc => by cases hc) (fun _ => hB))
                  · exact .inl (.convEta (dirD := false) (dirT := true) (dirB := true)
                      hvt' hwh' hIsPiP hdl' hdt' (fun hc => by cases hc) (fun _ => hD)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun _ => hT) (fun hc => by cases hc) (fun _ => hB) (fun hc => by cases hc))
                  · exact .inl (.convEta (dirD := false) (dirT := true) (dirB := false)
                      hvt' hwh' hIsPiP hdl' hdt' (fun hc => by cases hc) (fun _ => hD)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun _ => hT) (fun hc => by cases hc) (fun hc => by cases hc) (fun _ => hB))
                  · exact .inl (.convEta (dirD := false) (dirT := false) (dirB := true)
                      hvt' hwh' hIsPiP hdl' hdt' (fun hc => by cases hc) (fun _ => hD)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun hc => by cases hc) (fun _ => hT) (fun _ => hB) (fun hc => by cases hc))
                  · exact .inl (.convEta (dirD := false) (dirT := false) (dirB := false)
                      hvt' hwh' hIsPiP hdl' hdt' (fun hc => by cases hc) (fun _ => hD)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun hc => by cases hc) (fun _ => hT) (fun hc => by cases hc) (fun _ => hB))

/-! ### 10. `conv_structure_fields_loop` -/

theorem conv_structure_fields_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvStructureFieldsLoopSpec W (Proof.Core.conv_structure_fields_loop (Proof.Core.body fs)) := by
  unfold ConvStructureFieldsLoopSpec
  intro G Δ iter en x induct params start ax yVs yargs o out
    hinv hxR haxB hle hF32 hLen hYArgs hforY hargsB hoA hxUs hyUs h
  rw [Proof.Core.conv_structure_fields_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_structure_fields_loop.body] at h
  obtain ⟨⟨opt, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_usize_be hnext with ⟨rfl, hge⟩ | ⟨rfl, hStartLt, hStart1, hEnd1⟩
  · cases Result.ok_injective h
    refine ⟨fun en' hc => ?_, fun _ _ _ _ hc => by cases hc⟩
    cases hc
    have hEq : params.val + iter.start.val = yargs.length := by omega
    refine ⟨G, EnginePost.refl hinv, fun _ _ _ => ?_⟩
    rw [hEq, List.drop_length]
    exact .etaConvFieldsNil
  · obtain ⟨iU32, hiU32, h⟩ := bind_eq_ok h
    have hiU32Val : iU32.val = iter.start.val := by
      simp only [lift] at hiU32; cases Result.ok_injective hiU32
      exact u32_cast_usize_val_be (by omega)
    obtain ⟨⟨r0, e1'⟩, hproj, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hprojPost⟩ := ih.project hinv hxR haxB (hxUs Δ hoA) hproj
    cases r0 with
    | Err eErr =>
      cases Result.ok_injective h
      exact ⟨(fun _ hc => by cases hc), fun _ _ _ _ hc => by
        cases hc; exact ⟨G1, hp1, (fun _ hok => by cases hok), (fun _ hf => by cases hf; receipt)⟩⟩
    | Ok pv =>
      obtain ⟨p, hpR, hpSc, hpUs, hpEv⟩ := hprojPost
      rw [hiU32Val] at hpEv
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      obtain ⟨fieldV, hfieldIdx, h⟩ := bind_eq_ok h
      have hIdx0 : en.s.spine_args.val[start.val + params.val + iter.start.val]? =
          yVs[params.val + iter.start.val]? := hYArgs iter.start.val hStartLt
      have hltY : params.val + iter.start.val < yargs.length := by omega
      have hltYVs : params.val + iter.start.val < yVs.length := by rw [hforY.length_eq]; exact hltY
      have endFit : start.val + params.val + iter.start.val ≤ Usize.max := by
        have entry := hIdx0.trans (List.getElem?_eq_getElem hltYVs)
        exact (Nat.le_of_lt (List.getElem?_eq_some_iff.mp entry).1).trans en.s.spine_args.slice.property
      have hi1Val : i1.val = start.val + params.val := by
        rw [← Result.ok_injective hi1]
        exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega)
      have hi2Val : i2.val = start.val + params.val + iter.start.val := by
        rw [← Result.ok_injective hi2,
          Leap.Refinement.Models.usize_wrapping_add_val _ _ (by rwa [hi1Val]), hi1Val]
      have hIdx1 : e1'.s.spine_args.val[i2.val]? = some fieldV := vec_index_usize_be hfieldIdx
      obtain ⟨a, haGet⟩ : ∃ a, yargs[params.val + iter.start.val]? = some a :=
        ⟨yargs[params.val + iter.start.val]'hltY, List.getElem?_eq_getElem hltY⟩
      obtain ⟨fv0, hfv0Get⟩ : ∃ fv0, yVs[params.val + iter.start.val]? = some fv0 :=
        ⟨yVs[params.val + iter.start.val]'hltYVs, List.getElem?_eq_getElem hltYVs⟩
      have hfvEq : fv0 = fieldV := by
        rw [hfv0Get] at hIdx0
        have h1 := hp1.ext.spine_args _ _ hIdx0
        rw [← hi2Val] at h1
        exact Option.some.inj (h1.symm.trans hIdx1)
      subst hfvEq
      have hfvR0 : ReadsVal (EngineRd en) fv0 a := List.Forall₂.getElem? hforY hfv0Get haGet
      have hfvR1 : ReadsVal (EngineRd e1') fv0 a := hfvR0.mono hp1.ext
      have hG1fv : G1.handles.val fv0 = G.handles.val fv0 := hp1.ghost.valOrigin hfvR0
      have hfvMem : fv0 ∈ yVs := List.mem_of_getElem? hfv0Get
      have haMem : a ∈ yargs := List.mem_of_getElem? haGet
      obtain ⟨⟨r1, en2⟩, hconv, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, hconvPost⟩ := ih.conv hp1.inv hpR hfvR1
        (hp1.sameD.symm ▸ hpSc en.d.val haxB)
        (hp1.sameD.symm ▸ hargsB a haMem)
        ((hpUs.trans hxUs) Δ hoA) (hG1fv.symm ▸ (hyUs fv0 hfvMem) Δ hoA) hconv
      have hp12 := hp1.trans hp2
      dsimp only [uncurry] at h
      cases r1 with
      | Err eErr =>
        cases Result.ok_injective h
        exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ hc => by
          cases hc; exact ⟨G2, hp12, (fun _ hok => by cases hok), (fun _ hf => by cases hf; receipt)⟩)⟩
      | Ok b1 =>
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases Result.ok_injective h
          exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ hc => by
            cases hc; exact ⟨G2, hp12, (fun _ hok => by cases hok; rfl), (fun _ hf => by cases hf)⟩)⟩
        | true =>
          simp only [↓reduceIte] at h
          have hconvEv2 : ConversionEvidence W G2.locals o p a := fun Δ' hcur hal' =>
            hconvPost rfl Δ' hcur
              (LocalOrigin.join_allows_refines
                ((hpUs.trans hxUs) Δ' hal') (hG1fv.symm ▸ hyUs fv0 hfvMem Δ' hal')).1
          have hpEv2 : Evidence W G2.locals o (.project ax induct iter.start.val p) :=
            fun Δ' hcur hal' => (Evidence.mono_locals hp2.ghost.locals hpEv) Δ' hcur (hxUs Δ' hal')
          have hYArgs2 : ∀ j < iter1.«end».val,
              en2.s.spine_args.val[start.val + params.val + j]? = yVs[params.val + j]? := by
            intro j hj
            have hj' : j < iter.«end».val := by rw [hEnd1] at hj; exact hj
            have hlt : params.val + j < yVs.length := by rw [hforY.length_eq]; omega
            obtain ⟨u, hu⟩ : ∃ u, yVs[params.val + j]? = some u :=
              ⟨yVs[params.val + j]'hlt, List.getElem?_eq_getElem hlt⟩
            have h0 := hYArgs j hj'
            rw [hu] at h0 ⊢
            exact hp12.ext.spine_args _ _ h0
          have hforY2 : List.Forall₂ (ReadsVal (EngineRd en2)) yVs yargs :=
            hforY.imp (fun _ _ hr => hr.mono hp12.ext)
          have hG2x : G2.handles.val x = G.handles.val x := hp12.ghost.valOrigin hxR
          have hyUs2 : ∀ u ∈ yVs, UsableBy o (G2.handles.val u) := fun u hu => by
            obtain ⟨_, hru⟩ := forall₂_mem_reads_be hforY hu
            rw [hp12.ghost.valOrigin hru]; exact hyUs u hu
          have hrec := ih.conv_structure_fields_loop hp12.inv (hxR.mono hp12.ext)
            (hp12.sameD.symm ▸ haxB) (by rw [hStart1, hEnd1]; omega) (by rw [hEnd1]; exact hF32)
            (by rw [hEnd1]; exact hLen) hYArgs2 hforY2
            (fun a' ha' => hp12.sameD.symm ▸ hargsB a' ha') hoA (hG2x.symm ▸ hxUs) hyUs2 h
          refine ⟨fun en' hout => ?_, fun r' en' it' bk hout => ?_⟩
          · obtain ⟨G3, hp3, hrestEv⟩ := hrec.1 en' hout
            refine ⟨G3, hp12.trans hp3, fun Δ' hcur hal' => ?_⟩
            have hdrop : yargs.drop (params.val + iter.start.val) =
                a :: yargs.drop (params.val + (iter.start.val + 1)) := by
              have hcons := List.drop_eq_getElem_cons hltY
              have haEl : yargs[params.val + iter.start.val]'hltY = a :=
                Option.some.inj ((List.getElem?_eq_getElem hltY).symm.trans haGet)
              rw [hcons, haEl, Nat.add_assoc]
            rw [hdrop]
            have hp3' := (Evidence.mono_locals hp3.ghost.locals hpEv2) Δ' hcur hal'
            have hconv3' := conv_ev_mono_be hp3.ghost.locals hconvEv2 Δ' hcur hal'
            have hrest' := hrestEv Δ' hcur hal'
            rw [hStart1] at hrest'
            rcases hconv3' with hC | hC
            · exact .etaConvFieldsCons (dir := true) hp3' (fun _ => hC) (fun hc => by cases hc) hrest'
            · exact .etaConvFieldsCons (dir := false) hp3' (fun hc => by cases hc) (fun _ => hC) hrest'
          · obtain ⟨G3, hp3, hfalse⟩ := hrec.2 r' en' it' bk hout
            exact ⟨G3, hp12.trans hp3, hfalse⟩

/-! ### 11. `conv_structure_fields` -/

theorem conv_structure_fields_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvStructureFieldsSpec W (Proof.Core.conv_structure_fields (Proof.Core.body fs)) := by
  unfold ConvStructureFieldsSpec
  intro G Δ en en' x y induct params fields ax ay o r hinv hxR hyR haxB hayB hoA hxUs hyUs h
  rw [Proof.Core.conv_structure_fields.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_structure_fields.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  have hslotY := view_val_slot hvw hv1
  cases v1 with
  | Neutral hd sp =>
    obtain ⟨hY, yargs, rfl⟩ : ∃ hY yargs, ay = .neutral hY yargs := by
      cases hyR with
      | neutral _ _ _ => exact ⟨_, _, rfl⟩
      | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
        rw [hslotY] at hsv; cases hsv
    obtain ⟨yVs, hyH, hforY, hyUsE, hyBel⟩ := neu_spine_info_be hinv hslotY hyR
    obtain ⟨iLen, hiLen, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    · rename_i hneI
      have hEqU : i1 = i2 := by
        by_contra hne
        exact hneI (bne_iff_ne.mpr hne)
      have hiLenVal : iLen.val = yVs.length := view_spine_len_spec hvw hyH hiLen
      have hi1Val : i1.val = iLen.val := by
        simp only [lift] at hi1; cases Result.ok_injective hi1; exact usize_cast_u32_val_be iLen
      have hi2Val : i2.val = params.val + fields.val := add_arity_val hi2
      have hYargsLen : yargs.length = params.val + fields.val := by
        rw [← hforY.length_eq, ← hiLenVal, ← hi1Val, hEqU, hi2Val]
      have hF32 : fields.val ≤ 2 ^ 32 := by
        have hlt32 : iLen.val < 2 ^ 32 := iLen.bv.isLt
        have hEqV : i1.val = i2.val := congrArg UScalar.val hEqU
        omega
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨spRec, hspIdx, h⟩ := bind_eq_ok h
      obtain ⟨startU, hstartU, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have hspGet : en.s.spines.val[sp.val]? = some spRec := by
        have hi3V : i3.val = sp.val := by
          simp only [lift] at hi3; cases Result.ok_injective hi3; exact usize_cast_u32_val_be sp
        rw [← hi3V]; exact vec_index_usize_be hspIdx
      obtain ⟨hyVsLen, hyArgsGet⟩ := spine_handles_get_be hspGet hyH
      have hstartVal : startU.val = spRec.start.val := by
        simp only [lift] at hstartU; cases Result.ok_injective hstartU
        exact usize_cast_u32_val_be spRec.start
      have hyUs1 : ∀ u ∈ yVs, UsableBy o (G.handles.val u) := fun u hu => (hyUsE u hu).trans hyUs
      have hYArgs : ∀ j < fields.val,
          en.s.spine_args.val[startU.val + params.val + j]? = yVs[params.val + j]? := by
        intro j hj
        have hspLen : spRec.len.val = params.val + fields.val := by
          rw [← hyVsLen, hforY.length_eq, hYargsLen]
        rw [hstartVal, Nat.add_assoc]
        exact hyArgsGet (params.val + j) (by omega)
      have hloop := ih.conv_structure_fields_loop hinv hxR haxB (Nat.zero_le _) hF32 hYargsLen.symm
        hYArgs hforY (fun a ha => hyBel en.d.val hayB a ha) hoA hxUs hyUs1 hs1
      cases s1 with
      | inr p =>
        rcases p with ⟨r', en'', it, bk⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G4, hp4, hfalse, hferr⟩ := hloop.2 r' en'' it bk rfl
        refine ⟨G4, hp4, ?_⟩
        cases r' with
        | Err _ => exact hferr _ rfl
        | Ok b' => intro hb'; exact absurd (hfalse b' rfl) (by rw [hb']; decide)
      | inl en'' =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G4, hp4, hfieldsEv⟩ := hloop.1 en'' rfl
        exact ⟨G4, hp4, fun _ => ⟨hY, yargs, rfl, hYargsLen, by simpa using hfieldsEv⟩⟩
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

private theorem apply_neutral_rigid_inv_be {W : World} {Δ : Ctx} {h : CHead} {args : List CVal}
    {k : Nat} {D r : CVal} (hd : Derives W Δ (.apply (.neutral h args) (.neutral (.rigid k D) []) r)) :
    r = .neutral h (args ++ [.neutral (.rigid k D) []]) := by
  cases hd with
  | neutralApp _ => rfl

private theorem Evidence.exists_derives_be {W : World} {T : LocalTable} {origin : LocalOrigin} {f : Form}
    {Δ : Ctx} (h : Evidence W T origin f) (hΔ : origin.Allows Δ) : ∃ Δ', Derives W Δ' f :=
  ⟨_, h { Δ with locals := T Δ.context } (fun _ => rfl) (by cases origin <;> exact hΔ)⟩

private theorem usable_join_be {o a b : LocalOrigin} (ha : UsableBy o a) (hb : UsableBy o b) :
    UsableBy o (a.join b) := fun Δ' hal' =>
  (LocalOrigin.join_allows_refines (ha Δ' hal') (hb Δ' hal')).1

/-! ### 12. `conv_structure_eta.closure.call_mut_loop`

The loop introduces one fresh variable per remaining binder of the constructor application's type, as
many as the range `applied..params + fields` counts, bringing the type to a Π each time. A nonrecursive
structure's constructor type has exactly `params + fields` Π binders up to weak-head normalization,
ending in the structure type, which is not a Π: stock's `while (is_pi(s_type))` over the constructor
application's type introduces the same `params + fields - applied` binders. A type that is not a Π
before the range ends refuses the conversion. -/

theorem conv_structure_eta_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvStructureEtaLoopSpec W
      (Proof.Core.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
        (Proof.Core.body fs)) := by
  unfold ConvStructureEtaLoopSpec
  intro G Δ iter en en' saved induct params fields x y t ax vt c cus ys cd o r
    hinv hxR hyR htR haxB hayB hvtB hcd hkind hnonrec hoA hxUs hyUs htUs h
  rw [Proof.Core.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.body] at h
  obtain ⟨⟨opt, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_usize_be hnext with ⟨rfl, hge⟩ | ⟨rfl, hStartLt, _, _⟩
  · obtain ⟨G1, hp1, hpost⟩ := ih.conv_structure_fields hinv hxR hyR haxB hayB hoA hxUs hyUs h
    refine ⟨G1, hp1.withD_self, ?_⟩
    cases r with
    | Err _ => exact failure_withD_be en.d hpost
    | Ok b =>
      intro hb
      obtain ⟨hY, yargs, hEq, hLen, hEv⟩ := hpost hb
      cases hEq
      exact ⟨fun Δ' hcur hal' => .etaConvUnderDone hcd hkind hnonrec hLen (hEv Δ' hcur hal'),
        fun _ => ⟨hLen, hEv⟩⟩
  · obtain ⟨i4, _, h⟩ := bind_eq_ok h
    obtain ⟨i5, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨⟨_, e2f⟩, hfd, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, (EnginePost.of_fail_depth_limit hinv hfd).withD_self,
        FailureIn.of_rd_failure (en := e2f) (u := ()) (u' := ()) rfl rfl
          (FailureIn.of_plain (fail_depth_limit_plain hfd))⟩
    · obtain ⟨⟨r1, e1⟩, hwh, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hwhPost⟩ := ih.whnf hinv htR hvtB (htUs Δ hoA) hwh
      cases r1 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1.withD_self, failure_withD_be en.d hwhPost⟩
      | Ok tP =>
        obtain ⟨P, hPR, hPSc, hPUs, hPEv⟩ := hwhPost
        have hPB : P.Below en.d.val := hPSc en.d.val hvtB
        obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
        obtain ⟨bPi, hbPi, h⟩ := bind_eq_ok h
        cases bPi with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1.withD_self, fun hc => by cases hc⟩
        | true =>
          simp only [↓reduceIte] at h
          have hpiP : IsPi P := (view_is_pi_spec hvw hPR hbPi).mp rfl
          have htUsP : UsableBy o (G1.handles.val tP) := hPUs.trans htUs
          obtain ⟨⟨r2, e2⟩, hld, h⟩ := bind_eq_ok h
          obtain ⟨G2, hp2, hldPost⟩ := ih.lam_domain hp1.inv hPR (.inr hpiP)
            (by rw [hp1.sameD]; exact hPB) (htUsP Δ hoA) hld
          have hp12 := hp1.trans hp2
          cases r2 with
          | Err _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12.withD_self, failure_withD_be en.d hldPost⟩
          | Ok dV =>
            obtain ⟨D, hDR, hDSc, hDUs, hDEv⟩ := hldPost
            have hDB : D.Below en.d.val := hDSc en.d.val hPB
            have hDUs' : UsableBy o (G2.handles.val dV) := hDUs.trans htUsP
            obtain ⟨⟨v1, e3⟩, hfr, h⟩ := bind_eq_ok h
            obtain ⟨G3, hp3, hv1R, hG3v1⟩ := Inv.of_fresh hp2.inv hDR hfr
            obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
            have hp13 := hp12.trans hp3
            have hi6Val : i6.val = en.d.val + 1 := by
              have h0 := next_fresh_depth_be hfr hi6 hp3.sameD
              rw [hp12.sameD] at h0; exact h0
            have hle : en.d.val ≤ i6.val := by omega
            have hinv4 : Inv W G3 Δ { e3 with d := i6 } := Inv.withD hp3.inv i6
            have hv1R4 : ReadsVal (EngineRd { e3 with d := i6 }) v1 (.rigidVar en.d.val D) := by
              rw [withD_rd]; rw [hp12.sameD] at hv1R; exact hv1R
            have hrvB : (CVal.rigidVar en.d.val D).Below i6.val :=
              .neutral (.rigid (by omega) (CVal.Below.mono hle hDB)) (fun _ hm => by cases hm)
            have hv1Us : UsableBy o (G3.handles.val v1) := by rw [hG3v1]; exact hDUs'
            have hxR4 : ReadsVal (EngineRd { e3 with d := i6 }) x ax := hxR.mono hp13.ext
            have hyR4 : ReadsVal (EngineRd { e3 with d := i6 }) y (.neutral (.const c cus .Constructor) ys) :=
              hyR.mono hp13.ext
            have hG3x : G3.handles.val x = G.handles.val x := hp13.ghost.valOrigin hxR
            have hG3y : G3.handles.val y = G.handles.val y := hp13.ghost.valOrigin hyR
            have hxUs3 : UsableBy o (G3.handles.val x) := by rw [hG3x]; exact hxUs
            have hyUs3 : UsableBy o (G3.handles.val y) := by rw [hG3y]; exact hyUs
            obtain ⟨⟨r3, e4⟩, hap1, h⟩ := bind_eq_ok h
            obtain ⟨G4, hp4, hap1Post⟩ := ih.apply hinv4 hxR4 hv1R4 (CVal.Below.mono hle haxB) hrvB
              (hxUs3 Δ hoA) (hv1Us Δ hoA) hap1
            cases r3 with
            | Err _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G4, hp13.trans_withD hp4, failure_withD_be en.d hap1Post⟩
            | Ok xV =>
              obtain ⟨ax', hx'R, hx'Sc, hx'Us, hx'Ev⟩ := hap1Post
              have hG4y : G4.handles.val y = G3.handles.val y := hp4.ghost.valOrigin hyR4
              have hG4v1 : G4.handles.val v1 = G3.handles.val v1 := hp4.ghost.valOrigin hv1R4
              obtain ⟨⟨r4, e5⟩, hap2, h⟩ := bind_eq_ok h
              obtain ⟨G5, hp5, hap2Post⟩ := ih.apply hp4.inv (hyR4.mono hp4.ext) (hv1R4.mono hp4.ext)
                (by rw [hp4.sameD]; exact CVal.Below.mono hle hayB) (by rw [hp4.sameD]; exact hrvB)
                (by rw [hG4y]; exact hyUs3 Δ hoA) (by rw [hG4v1]; exact hv1Us Δ hoA) hap2
              have hp45 := hp4.trans hp5
              cases r4 with
              | Err _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G5, hp13.trans_withD hp45, failure_withD_be en.d hap2Post⟩
              | Ok yV =>
                obtain ⟨ay', hy'R, hy'Sc, hy'Us, hy'Ev⟩ := hap2Post
                rw [hG4y, hG4v1] at hy'Us hy'Ev
                obtain ⟨_, hdY⟩ := Evidence.exists_derives_be hy'Ev (usable_join_be hyUs3 hv1Us Δ hoA)
                have hay' := apply_neutral_rigid_inv_be hdY
                subst hay'
                have hPR5 : ReadsVal (EngineRd e5) tP P :=
                  ((hPR.mono (hp2.trans hp3).ext).mono hp4.ext).mono hp5.ext
                have hv1R5 : ReadsVal (EngineRd e5) v1 (.rigidVar en.d.val D) := hv1R4.mono hp45.ext
                have hG5tP : G5.handles.val tP = G1.handles.val tP :=
                  ((hp45.ghost.valOrigin (hPR.mono (hp2.trans hp3).ext)).trans
                    ((hp2.trans hp3).ghost.valOrigin hPR))
                have hG5v1 : G5.handles.val v1 = G3.handles.val v1 := hp45.ghost.valOrigin hv1R4
                obtain ⟨⟨r5, e6⟩, hins, h⟩ := bind_eq_ok h
                obtain ⟨G6, hp6, hinsPost⟩ := ih.instantiate hp5.inv hPR5 hpiP hv1R5
                  (by rw [hp45.sameD]; exact CVal.Below.mono hle hPB) (by rw [hp45.sameD]; exact hrvB)
                  (by rw [hG5tP]; exact htUsP Δ hoA) (by rw [hG5v1]; exact hv1Us Δ hoA) hins
                have hp46 := hp45.trans hp6
                cases r5 with
                | Err _ =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G6, hp13.trans_withD hp46, failure_withD_be en.d hinsPost⟩
                | Ok tV =>
                  obtain ⟨vt', ht'R, ht'Sc, ht'Us, ht'Ev⟩ := hinsPost
                  rw [hG5tP, hG5v1] at ht'Us ht'Ev
                  have he6d : e6.d.val = i6.val := by rw [hp46.sameD]
                  have hxV6 : ReadsVal (EngineRd e6) xV ax' := hx'R.mono (hp5.trans hp6).ext
                  have hyV6 : ReadsVal (EngineRd e6) yV
                      (.neutral (.const c cus .Constructor) (ys ++ [.rigidVar en.d.val D])) := hy'R.mono hp6.ext
                  have hG6xV : G6.handles.val xV = G4.handles.val xV := (hp5.trans hp6).ghost.valOrigin hx'R
                  have hG6yV : G6.handles.val yV = G5.handles.val yV := hp6.ghost.valOrigin hy'R
                  have hxVUs : UsableBy o (G6.handles.val xV) := by
                    rw [hG6xV]; exact hx'Us.trans (usable_join_be hxUs3 hv1Us)
                  have hyVUs : UsableBy o (G6.handles.val yV) := by
                    rw [hG6yV]; exact hy'Us.trans (usable_join_be hyUs3 hv1Us)
                  have htVUs : UsableBy o (G6.handles.val tV) := ht'Us.trans (usable_join_be htUsP hv1Us)
                  obtain ⟨G7, hp7, hrecPost⟩ := ih.conv_structure_eta_loop hp6.inv hxV6 hyV6 ht'R
                    (by rw [he6d]; exact hx'Sc i6.val ⟨CVal.Below.mono hle haxB, hrvB⟩)
                    (by rw [he6d]; exact hy'Sc i6.val ⟨CVal.Below.mono hle hayB, hrvB⟩)
                    (by rw [he6d]; exact ht'Sc i6.val ⟨CVal.Below.mono hle hPB, hrvB⟩)
                    hcd hkind hnonrec hoA hxVUs hyVUs htVUs h
                  have hpAll : EnginePost W G Δ en { en' with d := en.d } G7 := by
                    have h1 := hp13.trans_withD (hp46.trans hp7)
                    simpa using h1
                  refine ⟨G7, hpAll, ?_⟩
                  cases r with
                  | Err _ => exact failure_withD_be en.d hrecPost
                  | Ok b =>
                    intro hb
                    obtain ⟨hrecEv, _⟩ := hrecPost hb
                    refine ⟨fun Δ' hcur hal' => ?_, fun hle' => absurd hle' (by omega)⟩
                    have hL17 : LocalTable.Grows G1.locals G7.locals :=
                      LocalTable.Grows.trans hp2.ghost.locals (LocalTable.Grows.trans hp3.ghost.locals
                        (LocalTable.Grows.trans hp4.ghost.locals (LocalTable.Grows.trans hp5.ghost.locals
                          (LocalTable.Grows.trans hp6.ghost.locals hp7.ghost.locals))))
                    have hL27 : LocalTable.Grows G2.locals G7.locals :=
                      LocalTable.Grows.trans hp3.ghost.locals (LocalTable.Grows.trans hp4.ghost.locals
                        (LocalTable.Grows.trans hp5.ghost.locals (LocalTable.Grows.trans hp6.ghost.locals
                          hp7.ghost.locals)))
                    have hL47 : LocalTable.Grows G4.locals G7.locals :=
                      LocalTable.Grows.trans hp5.ghost.locals (LocalTable.Grows.trans hp6.ghost.locals
                        hp7.ghost.locals)
                    have hL57 : LocalTable.Grows G5.locals G7.locals :=
                      LocalTable.Grows.trans hp6.ghost.locals hp7.ghost.locals
                    exact .etaConvUnderStep
                      ((Evidence.mono_locals hL17 hPEv) Δ' hcur (htUs Δ' hal')) hpiP
                      ((Evidence.mono_locals hL27 hDEv) Δ' hcur (htUsP Δ' hal'))
                      haxB hayB hvtB hPB hDB
                      ((Evidence.mono_locals hL47 hx'Ev) Δ' hcur (usable_join_be hxUs3 hv1Us Δ' hal'))
                      ((Evidence.mono_locals hL57 hy'Ev) Δ' hcur (usable_join_be hyUs3 hv1Us Δ' hal'))
                      ((Evidence.mono_locals hp7.ghost.locals ht'Ev) Δ' hcur (usable_join_be htUsP hv1Us Δ' hal'))
                      (hrecEv Δ' hcur hal')

/-! ### 13. `conv_structure_eta.closure.call_mut` -/

theorem conv_structure_eta_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvStructureEtaClosureSpec W
      (Proof.Core.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
        (Proof.Core.body fs)) := by
  unfold ConvStructureEtaClosureSpec
  intro G Δ x y t applied arity en saved induct params fields ax vt c cus ys cd o r c' bk
    hinv hxR hyR htR haxB hayB hvtB hcd hkind hnonrec hoA hxUs hyUs htUs h
  rw [Proof.Core.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.body] at h
  obtain ⟨⟨r1, e1⟩, hloop, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨fun _ => rfl,
    ih.conv_structure_eta_loop hinv hxR hyR htR haxB hayB hvtB hcd hkind hnonrec hoA hxUs hyUs htUs hloop⟩

/-! ### 14. `conv_structure_eta` -/

theorem conv_structure_eta_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvTypesSpec W (Proof.Core.conv_structure_eta (Proof.Core.body fs)) := by
  unfold ConvTypesSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_structure_eta.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_structure_eta.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  have hslotY := view_val_slot hvw hv1
  cases v1 with
  | Neutral hd sp =>
    cases hd with
    | Const c lvls cls =>
      cases cls with
      | Constructor =>
        obtain ⟨bTy, hbTy, h⟩ := bind_eq_ok h
        cases bTy with
        | true =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
        | false =>
          have hNotTyX : ¬ IsTypeV ax := view_is_type_spec hvw hxR hbTy
          obtain ⟨⟨rDecl, enD⟩, hrDecl, h⟩ := bind_eq_ok h
          obtain ⟨hpD, hokD⟩ := hinv.of_decl hrDecl
          cases rDecl with
          | Err _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, hpD, FailureIn.of_plain (engine_decl_err hrDecl)⟩
          | Ok declVal =>
            obtain ⟨henD, hgetDecl⟩ := hokD declVal rfl
            subst enD
            obtain ⟨cd, hcdW, _, _, hcdKind, _, _⟩ := hinv.world.decl vw c declVal hvw
              (by unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hgetDecl)
            dsimp only [uncurry] at h
            simp only [hvw, bind_ok] at h
            cases hk : declVal.kind with
            | Constructor induct params fields =>
              rw [hk] at hcdKind h
              obtain ⟨arity, harity, h⟩ := bind_eq_ok h
              obtain ⟨iLen, hiLen, h⟩ := bind_eq_ok h
              obtain ⟨applied, happlied, h⟩ := bind_eq_ok h
              obtain ⟨bNr, hbNr, h⟩ := bind_eq_ok h
              cases bNr with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
              | true =>
                simp only [↓reduceIte] at h
                have hNonrec : NonrecStructure W induct := hinv.world.nonrecStructure vw induct hvw hbNr
                split at h
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
                · rename_i hgt
                  obtain ⟨cus, yargs, rfl⟩ : ∃ cus yargs, ay = .neutral (.const c cus .Constructor) yargs := by
                    cases hyR with
                    | neutral hsv hhd _ =>
                      rw [hslotY] at hsv; cases hsv; cases hhd; exact ⟨_, _, rfl⟩
                    | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                      rw [hslotY] at hsv; cases hsv
                  obtain ⟨yVs, hyH, hforY, _, _⟩ := neu_spine_info_be hinv hslotY hyR
                  have hiLenVal : iLen.val = yVs.length := view_spine_len_spec hvw hyH hiLen
                  have happliedVal : applied.val = yargs.length := by
                    simp only [lift] at happlied; cases Result.ok_injective happlied
                    rw [usize_cast_u32_val_be iLen, hiLenVal]
                    exact hforY.length_eq
                  have harityVal : arity.val = params.val + fields.val := add_arity_val harity
                  have hleArity : applied.val ≤ arity.val :=
                    Nat.le_of_not_lt (fun hlt => hgt (by simpa [GT.gt, UScalar.lt_equiv] using hlt))
                  obtain ⟨⟨r1, e1⟩, hvt1, h⟩ := bind_eq_ok h
                  obtain ⟨G1, hp1, hvt1Post⟩ := ih.value_type hinv hxR haxB hxA hvt1
                  cases r1 with
                  | Err _ =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G1, hp1, hvt1Post⟩
                  | Ok txV =>
                    obtain ⟨tx, htxR, htxSc, htxUs, htxEv⟩ := hvt1Post
                    have hyR1 : ReadsVal (EngineRd e1) y (.neutral (.const c cus .Constructor) yargs) :=
                      hyR.mono hp1.ext
                    have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
                    obtain ⟨⟨r2, e2⟩, hvt2, h⟩ := bind_eq_ok h
                    obtain ⟨G2, hp2, hvt2Post⟩ := ih.value_type hp1.inv hyR1
                      (hp1.sameD.symm ▸ hayB) (hG1y.symm ▸ hyA) hvt2
                    have hp12 := hp1.trans hp2
                    cases r2 with
                    | Err _ =>
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G2, hp12, hvt2Post⟩
                    | Ok tyV =>
                      obtain ⟨ty, htyR, htySc, htyUs, htyEv⟩ := hvt2Post
                      rw [hG1y] at htyUs htyEv
                      have htxR2 : ReadsVal (EngineRd e2) txV tx := htxR.mono hp2.ext
                      have hG2tx : G2.handles.val txV = G1.handles.val txV := hp2.ghost.valOrigin htxR
                      obtain ⟨⟨r3, e3⟩, hct, h⟩ := bind_eq_ok h
                      obtain ⟨G3, hp3, hctPost⟩ := ih.conv_types hp2.inv htxR2 htyR
                        (hp12.sameD.symm ▸ htxSc en.d.val haxB)
                        (hp12.sameD.symm ▸ htySc en.d.val hayB)
                        (hG2tx.symm ▸ htxUs Δ hxA) (htyUs Δ hyA) hct
                      have hp13 := hp12.trans hp3
                      cases r3 with
                      | Err _ =>
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G3, hp13, hctPost⟩
                      | Ok b3 =>
                        cases b3 with
                        | false =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          exact ⟨G3, hp13, fun hc => by cases hc⟩
                        | true =>
                          have htyConv := hctPost rfl
                          let oJoin := (G.handles.val x).join (G.handles.val y)
                          obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
                          have hG3x : G3.handles.val x = G.handles.val x := hp13.ghost.valOrigin hxR
                          have hG3y : G3.handles.val y = G.handles.val y := hp13.ghost.valOrigin hyR
                          have hG3ty : G3.handles.val tyV = G2.handles.val tyV := hp3.ghost.valOrigin htyR
                          obtain ⟨⟨res, c2, bk⟩, hcall, h⟩ := bind_eq_ok h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          obtain ⟨hbk, G4, hp4, hpost⟩ := ih.conv_structure_eta_c hp13.inv
                            (hxR.mono hp13.ext) (hyR.mono hp13.ext) (htyR.mono hp3.ext)
                            (hp13.sameD.symm ▸ haxB) (hp13.sameD.symm ▸ hayB)
                            (hp13.sameD.symm ▸ htySc en.d.val hayB)
                            hcdW hcdKind hNonrec hoJoinA (by rw [hG3x]; exact huX) (by rw [hG3y]; exact huY)
                            (by rw [hG3ty]; exact htyUs.trans huY) hcall
                          have heq : (bk c2).2.2.2.2.2.1 = c2.2.2.2.2.2.1 := hbk c2
                          rw [heq]
                          refine ⟨G4, hp13.trans hp4, ?_⟩
                          cases res with
                          | Err _ => exact hpost
                          | Ok bRes =>
                            intro hbRes Δ' hcur hal'
                            obtain ⟨hunderEv, hsatEv⟩ := hpost hbRes
                            have htx' := (Evidence.mono_locals
                              (LocalTable.Grows.trans hp2.ghost.locals (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals)) htxEv)
                              Δ' hcur (huX Δ' hal')
                            have hty' := (Evidence.mono_locals (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals) htyEv)
                              Δ' hcur (huY Δ' hal')
                            have htyC' := conv_ev_mono_be hp4.ghost.locals htyConv Δ' hcur
                              (LocalOrigin.join_allows_refines
                                (hG2tx.symm ▸ htxUs Δ' (huX Δ' hal'))
                                (htyUs Δ' (huY Δ' hal'))).1
                            by_cases hsat : arity.val ≤ applied.val
                            · obtain ⟨hYargsLen, hfieldsEv⟩ := hsatEv hsat
                              exact .inl (convStructureEta_finish hNotTyX hcdW hcdKind hNonrec hYargsLen
                                htx' hty' htyC' (hfieldsEv Δ' hcur hal'))
                            · have hlt : yargs.length < params.val + fields.val := by omega
                              exact .inl (convStructureEtaPartial_finish hNotTyX hcdW hcdKind hNonrec hlt
                                htx' hty' htyC' (hunderEv Δ' hcur hal'))
            | _ =>
              rw [hk] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

/-! ### 15. `conv_unit` -/

theorem conv_unit_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvTypesSpec W (Proof.Core.conv_unit (Proof.Core.body fs)) := by
  unfold ConvTypesSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_unit.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_unit.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨bX, hbX, h⟩ := bind_eq_ok h
  cases bX with
  | true =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | false =>
    have hNotTyX : ¬ IsTypeV ax := view_is_type_spec hvw hxR hbX
    obtain ⟨bY, hbY, h⟩ := bind_eq_ok h
    cases bY with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | false =>
      have hNotTyY : ¬ IsTypeV ay := view_is_type_spec hvw hyR hbY
      obtain ⟨⟨r0, e1⟩, hvt1, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hvt1Post⟩ := ih.value_type hinv hxR haxB hxA hvt1
      cases r0 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, hvt1Post⟩
      | Ok tV =>
        obtain ⟨t, htR, htSc, htUs, htEv⟩ := hvt1Post
        obtain ⟨⟨r1, e2⟩, hwh, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hwhPost⟩ := ih.whnf hp1.inv htR
          (hp1.sameD.symm ▸ htSc en.d.val haxB) (htUs Δ hxA) hwh
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, hwhPost⟩
        | Ok tWhV =>
          obtain ⟨tWh, htWhR, htWhSc, htWhUs, htWhEv⟩ := hwhPost
          have htWhUsX : UsableBy (G.handles.val x) (G2.handles.val tWhV) := htWhUs.trans htUs
          obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
          simp only [hvw2, bind_ok] at h
          obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
          have hslotT := view_val_slot hvw2 hv2
          cases v2 with
          | Neutral hd sp =>
            cases hd with
            | Const ind lvls cls =>
              cases cls with
              | Inductive =>
                obtain ⟨bNr, hbNr, h⟩ := bind_eq_ok h
                cases bNr with
                | false =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G2, hp12, fun hc => by cases hc⟩
                | true =>
                  have hNonrec : NonrecStructure W ind := hp2.inv.world.nonrecStructure vw2 ind hvw2 hbNr
                  obtain ⟨⟨rDeclI, enI⟩, hrDeclI, h⟩ := bind_eq_ok h
                  obtain ⟨hpI, hokI⟩ := hp2.inv.of_decl hrDeclI
                  cases rDeclI with
                  | Err _ =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G2, hp12.trans hpI, FailureIn.of_plain (engine_decl_err hrDeclI)⟩
                  | Ok declI =>
                    obtain ⟨henI, hgetDeclI⟩ := hokI declI rfl
                    subst enI
                    obtain ⟨di, hdiW, _, _, hdiKind, _, _⟩ := hp2.inv.world.decl vw2 ind declI hvw2
                      (by unfold nbe.View.decl; rw [(view_spec hvw2).2.2.2.2.1]; exact hgetDeclI)
                    dsimp only [uncurry] at h
                    simp only [hvw2, bind_ok] at h
                    cases hkI : declI.kind with
                    | Inductive params ni ctors rec refl nst all res idx =>
                      rw [hkI] at hdiKind h
                      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
                      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
                      split at h
                      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G2, hp12, fun hc => by cases hc⟩
                      · rename_i hneP
                        have hEqU : i2 = params := by
                          by_contra hne
                          exact hneP (bne_iff_ne.mpr hne)
                        obtain ⟨is, targs, rfl⟩ : ∃ is targs, tWh = .neutral (.const ind is .Inductive) targs := by
                          cases htWhR with
                          | neutral hsv hhd _ =>
                            rw [hslotT] at hsv; cases hsv; cases hhd; exact ⟨_, _, rfl⟩
                          | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                            rw [hslotT] at hsv; cases hsv
                        obtain ⟨tVs, htH, hforT, _, _⟩ := neu_spine_info_be hp2.inv hslotT htWhR
                        have hi1Val : i1.val = tVs.length := view_spine_len_spec hvw2 htH hi1
                        have hi2Val : i2.val = i1.val := by
                          simp only [lift] at hi2; cases Result.ok_injective hi2; exact usize_cast_u32_val_be i1
                        have hTargsLen : targs.length = params.val := by
                          rw [← hforT.length_eq, ← hi1Val, ← hi2Val, hEqU]
                        obtain ⟨ctor, hctorIdx, h⟩ := bind_eq_ok h
                        have hctorGet : ctors.val[0]? = some ctor := vec_index_usize_be hctorIdx
                        obtain ⟨⟨rDeclC, enC⟩, hrDeclC, h⟩ := bind_eq_ok h
                        obtain ⟨hpC, hokC⟩ := hp2.inv.of_decl hrDeclC
                        cases rDeclC with
                        | Err _ =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          exact ⟨G2, hp12.trans hpC, FailureIn.of_plain (engine_decl_err hrDeclC)⟩
                        | Ok declC =>
                          obtain ⟨henC, hgetDeclC⟩ := hokC declC rfl
                          subst enC
                          obtain ⟨cd, hcdW, _, _, hcdKind, _, _⟩ := hp2.inv.world.decl vw2 ctor declC hvw2
                            (by unfold nbe.View.decl; rw [(view_spec hvw2).2.2.2.2.1]; exact hgetDeclC)
                          dsimp only [uncurry] at h
                          obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
                          cases b3 with
                          | false =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G2, hp12, fun hc => by cases hc⟩
                          | true =>
                            obtain ⟨cpar, cparams, hcdKindC⟩ :
                                ∃ cpar cparams, cd.kind = .Constructor cpar cparams 0#usize := by
                              cases hkC : declC.kind with
                              | Constructor cp cpr nf =>
                                rw [hkC] at hb3 hcdKind
                                cases hnf : nf.val with
                                | zero =>
                                  have hnf0 : nf = 0#usize := UScalar.eq_of_val_eq hnf
                                  subst hnf0; exact ⟨cp, cpr, hcdKind⟩
                                | succ _ => dsimp only at hb3; rw [hnf] at hb3; cases Result.ok_injective hb3
                              | _ =>
                                rw [hkC] at hb3; cases Result.ok_injective hb3
                            have hyR2 : ReadsVal (EngineRd e2) y ay := hyR.mono hp12.ext
                            have hG2y : G2.handles.val y = G.handles.val y := hp12.ghost.valOrigin hyR
                            obtain ⟨⟨r4, e3⟩, hvt2, h⟩ := bind_eq_ok h
                            obtain ⟨G3, hp3, hvt2Post⟩ := ih.value_type hp2.inv hyR2
                              (hp12.sameD.symm ▸ hayB) (hG2y.symm ▸ hyA) hvt2
                            have hp13 := hp12.trans hp3
                            cases r4 with
                            | Err _ =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              exact ⟨G3, hp13, hvt2Post⟩
                            | Ok tyV =>
                              obtain ⟨ty, htyR, htySc, htyUs, htyEv⟩ := hvt2Post
                              rw [hG2y] at htyUs htyEv
                              have htWhR3 : ReadsVal (EngineRd e3) tWhV (.neutral (.const ind is .Inductive) targs) :=
                                htWhR.mono hp3.ext
                              have hG3tWh : G3.handles.val tWhV = G2.handles.val tWhV := hp3.ghost.valOrigin htWhR
                              obtain ⟨G4, hp4, hctPost⟩ := ih.conv_types hp3.inv htWhR3 htyR
                                (hp13.sameD.symm ▸ htWhSc en.d.val (htSc en.d.val haxB))
                                (hp13.sameD.symm ▸ htySc en.d.val hayB)
                                (hG3tWh.symm ▸ htWhUsX Δ hxA) (htyUs Δ hyA) h
                              refine ⟨G4, hp13.trans hp4, ?_⟩
                              cases r with
                              | Err _ => exact hctPost
                              | Ok bRes =>
                                intro hbRes Δ' hcur hal'
                                obtain ⟨_, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
                                have hvt1' := (Evidence.mono_locals
                                  (LocalTable.Grows.trans hp2.ghost.locals (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals)) htEv)
                                  Δ' hcur (huX Δ' hal')
                                have hwh' := (Evidence.mono_locals (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals) htWhEv)
                                  Δ' hcur (htUs Δ' (huX Δ' hal'))
                                have hvt2' := (Evidence.mono_locals hp4.ghost.locals htyEv)
                                  Δ' hcur (huY Δ' hal')
                                have htyC' := hctPost hbRes Δ' hcur
                                  (LocalOrigin.join_allows_refines
                                    (hG3tWh.symm ▸ htWhUsX Δ' (huX Δ' hal'))
                                    (htyUs Δ' (huY Δ' hal'))).1
                                exact .inl (convUnit_finish hNotTyX hNotTyY hvt1' hwh' hNonrec hdiW hdiKind hTargsLen
                                  hctorGet hcdW hcdKindC hvt2' htyC')
                    | _ =>
                      rw [hkI] at h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G2, hp12, fun hc => by cases hc⟩
              | _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G2, hp12, fun hc => by cases hc⟩
            | _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G2, hp12, fun hc => by cases hc⟩
          | _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, fun hc => by cases hc⟩

end Layered.Nbe.Physical

/-! ### Pure-member (`MBody`) replay of the 15 binder / eta / unit members -/

namespace Layered.Nbe.Physical.PureTrial

open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

private abbrev In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
private noncomputable abbrev Oracle :=
  ∀ i : Fin 150, In i → Core pureSignature (Out i)

private theorem atCursor_of_call_be {cc : Oracle} {j : Fin 150} {x : In j}
    {q rest : Cursor pureSignature} {out : Out j}
    (run : (MBody.call j x).evalWith cc (MBody.call (Out := Out) j x).entry q = ok (out, rest)) :
    atCursor (cc j) q x = ok out :=
  atCursor_of (MBody.evalWith_call_ok run)

private abbrev BinderTrial := core.result.Result Bool nbe.Fail × nbe.V × nbe.V × nbe.Engine

private noncomputable def compareBinderDomainsBody (en : nbe.Engine) (v v' dx dy : nbe.V) (ne : Bool) :
    MBody pureSignature (Fin 150) In Out (nbe.Engine ⊕ BinderTrial) :=
  if _ : ne = true then
    (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index (en, dx, dy)).bind fun result =>
      MBody.lift (let (r, out) := result
        match r with
        | .Ok same =>
          if same = true then Result.ok (.inl out)
          else Result.ok (.inr (.Ok false, v, v', out))
        | .Err _ => Result.ok (.inr (r, v, v', out)))
  else MBody.lift (Result.ok (.inl en))

private theorem compareBinderDomains_post {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : Oracle} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v v' dx dy : nbe.V} {a b : CVal}
    {origin : LocalOrigin} {ne : Bool} {q rest : Cursor pureSignature} {out : nbe.Engine ⊕ BinderTrial}
    {body : MBody pureSignature (Fin 150) In Out (nbe.Engine ⊕ BinderTrial)}
    (pre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (convSpec : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (legal : AllReplies (LegalReply cl own) q) (inv : Inv W G Δ en)
    (readX : ReadsVal (EngineRd en) dx a) (readY : ReadsVal (EngineRd en) dy b)
    (boundX : a.Below en.d.val) (boundY : b.Below en.d.val)
    (allowed : origin.Allows Δ) (useX : UsableBy origin (G.handles.val dx)) (useY : UsableBy origin (G.handles.val dy))
    (different : core.cmp.PartialEq.ne.trait_default nbe.V.Insts.CoreCmpPartialEqV dx dy = ok ne)
    (run : body.evalWith cc body.entry q = ok (out, rest))
    (bodyEq : body = compareBinderDomainsBody en v v' dx dy ne) :
    AllReplies (LegalReply cl own) rest ∧
      (∀ e, out = .inl e → ∃ G', EnginePost W G Δ en e G' ∧ ConversionEvidence W G'.locals origin a b) ∧
      (∀ r x y e, out = .inr (r, x, y, e) → ∃ G', EnginePost W G Δ en e G' ∧
        (∀ test, r = .Ok test → test = false) ∧ ∀ f, r = .Err f → FailureIn W G' Δ e f) := by
  rw [bodyEq] at run
  unfold compareBinderDomainsBody at run
  cases ne with
  | false =>
    obtain ⟨eq, cut⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective eq
    have same : dx = dy := by
      by_contra unequal
      have impossible := (v_ne_iff_be different).mpr unequal
      cases impossible
    subst dy
    have same := Reads.functional readX readY
    subst b
    exact ⟨cut ▸ legal, (fun e h => by cases h; exact ⟨G, EnginePost.refl inv, fun _ _ _ => .inl .convRefl⟩),
      fun _ _ _ _ h => nomatch h⟩
  | true =>
    obtain ⟨⟨r, e⟩, mid, call, run⟩ := bind_call_ok run
    obtain ⟨front, cut⟩ := pre _ _ _ _ _ call
    have legalMid := allReplies_suffix (cut ▸ legal)
    obtain ⟨G', frame, post⟩ :=
      convSpec q legal inv readX readY boundX boundY (useX Δ allowed) (useY Δ allowed) (atCursor_of call)
    obtain ⟨eq, cut⟩ := MBody.evalWith_lift_ok run
    cases r with
    | Err f =>
      cases Result.ok_injective eq
      exact ⟨cut ▸ legalMid, (fun _ h => nomatch h), fun _ _ _ _ h => by
        cases h
        exact ⟨G', frame, (fun _ h => nomatch h), fun _ h => by cases h; exact post⟩⟩
    | Ok same =>
      cases same with
      | false =>
        cases Result.ok_injective eq
        exact ⟨cut ▸ legalMid, (fun _ h => nomatch h), fun _ _ _ _ h => by
          cases h
          exact ⟨G', frame, (fun _ h => (core.result.Result.Ok.inj h).symm), fun _ h => nomatch h⟩⟩
      | true =>
        cases Result.ok_injective eq
        exact ⟨cut ▸ legalMid, (fun _ h => by
          cases h
          exact ⟨G', frame, fun context current allow =>
            post rfl context current (LocalOrigin.join_allows_refines (useX context allow) (useY context allow)).1⟩),
          fun _ _ _ _ h => nomatch h⟩

private def BinderComparisonPost (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine)
    (o : LocalOrigin) (a b : CVal) (r : core.result.Result Bool nbe.Fail) : Prop :=
  match r with
  | .Err f => FailureIn W G Δ en f
  | .Ok b' => b' = true → ConversionEvidence W G.locals o a b

private theorem comparison_false_post {W : World} {G G' : Ghost} {Δ : Ctx} {en mid out : nbe.Engine}
    {o : LocalOrigin} {a b : CVal} {r : core.result.Result Bool nbe.Fail}
    (post : EnginePost W G Δ en mid G')
    (finish : Result.ok (.Ok false, mid) = Result.ok (r, out)) :
    ∃ G', EnginePost W G Δ en out G' ∧ BinderComparisonPost W G' Δ out o a b r := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  exact ⟨G', post, fun h => nomatch h⟩

private noncomputable def comparePiBodiesFallback (en : nbe.Engine) (x y : nbe.V) :
    MBody pureSignature (Fin 150) In Out BinderTrial :=
  (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index (en, x, y)).bind fun p =>
    MBody.lift (let (r, out) := p; Result.ok (r, x, y, out))

private noncomputable def comparePiBodiesBody (en : nbe.Engine) (x y : nbe.V)
    (recur : MBody pureSignature (Fin 150) In Out BinderTrial) :
    MBody pureSignature (Fin 150) In Out BinderTrial :=
  (MBody.lift en.view).bind fun view =>
    (MBody.lift (view.is_pi x)).bind fun left =>
      if _ : left = true then
        (MBody.lift en.view).bind fun view =>
          (MBody.lift (view.is_pi y)).bind fun right =>
            if _ : right = true then
              recur
            else comparePiBodiesFallback en x y
      else comparePiBodiesFallback en x y

private theorem comparePiBodies_postP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : Oracle} {G : Ghost} {Δ : Ctx} {en outEn : nbe.Engine} {val3 val4 v' v1' : nbe.V}
    {bx by' : CVal} {origin : LocalOrigin} {r : core.result.Result Bool nbe.Fail}
    {q rest : Cursor pureSignature} {body recur : MBody pureSignature (Fin 150) In Out BinderTrial}
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (legal : AllReplies (LegalReply cl own) q) (inv : Inv W G Δ en)
    (readX : ReadsVal (EngineRd en) val3 bx) (readY : ReadsVal (EngineRd en) val4 by')
    (boundX : bx.Below en.d.val) (boundY : by'.Below en.d.val) (allowed : origin.Allows Δ)
    (useX : UsableBy origin (G.handles.val val3)) (useY : UsableBy origin (G.handles.val val4))
    (hLoop : IsPi bx → IsPi by' → recur.evalWith cc recur.entry q = ok ((r, v', v1', outEn), rest) →
      ∃ G', EnginePost W G Δ en { outEn with d := en.d } G' ∧
        BinderComparisonPost W G' Δ { outEn with d := en.d }
          ((G.handles.val val3).join (G.handles.val val4)) bx by' r)
    (h2 : body.evalWith cc body.entry q = ok ((r, v', v1', outEn), rest))
    (bodyEq : body = comparePiBodiesBody en val3 val4 recur) :
    ∃ G', EnginePost W G Δ en { outEn with d := en.d } G' ∧
      (r = .Ok true → ConversionEvidence W G'.locals origin bx by') ∧
      ∀ f, r = .Err f → FailureIn W G' Δ { outEn with d := en.d } f := by
  rw [bodyEq] at h2
  unfold comparePiBodiesBody at h2
  obtain ⟨vw8, hvw8, h2⟩ := bind_lift_ok h2
  obtain ⟨b3, hb3, h2⟩ := bind_lift_ok h2
  have hRefBody : ((G.handles.val val3).join (G.handles.val val4)).Refines origin := by
    intro Δ' hal'
    exact (LocalOrigin.join_allows_refines (useX Δ' hal') (useY Δ' hal')).1
  have hConvCase :
      ∀ (hconv : let body := comparePiBodiesFallback en val3 val4
        body.evalWith cc body.entry q = ok ((r, v', v1', outEn), rest)),
      ∃ G', EnginePost W G Δ en { outEn with d := en.d } G' ∧
        (r = .Ok true → ConversionEvidence W G'.locals origin bx by') ∧
        ∀ f, r = .Err f → FailureIn W G' Δ { outEn with d := en.d } f := fun hconv => by
    obtain ⟨⟨r5, e9⟩, after, hcv, hrest⟩ := bind_call_ok hconv
    obtain ⟨hrest', -⟩ := MBody.evalWith_lift_ok hrest
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrest')
    obtain ⟨G8, hp8, hcvPost⟩ := hConv q legal inv readX readY boundX boundY
      (useX Δ allowed) (useY Δ allowed) (atCursor_of hcv)
    refine ⟨G8, hp8.withD_self, fun hok => ?_, fun f hf => by subst hf; exact failure_withD_be en.d hcvPost⟩
    subst hok
    intro Δ' hcur hal'
    exact hcvPost rfl Δ' hcur (hRefBody Δ' hal')
  cases b3 with
  | false => exact hConvCase h2
  | true =>
    obtain ⟨vw8b, hvw8b, h2⟩ := bind_lift_ok h2
    have hvw8Eq : vw8b = vw8 := Result.ok_injective (hvw8b.symm.trans hvw8)
    subst vw8b
    obtain ⟨b4, hb4, h2⟩ := bind_lift_ok h2
    cases b4 with
    | false => exact hConvCase h2
    | true =>
      have hpiBx : IsPi bx := (view_is_pi_spec hvw8 readX hb3).mp rfl
      have hpiBy : IsPi by' := (view_is_pi_spec hvw8 readY hb4).mp rfl
      obtain ⟨G8, hp8, hrecPost⟩ := hLoop hpiBx hpiBy h2
      refine ⟨G8, hp8, fun hok => ?_, fun f hf => by subst hf; exact hrecPost⟩
      subst hok
      intro Δ' hcur hal'
      exact hrecPost rfl Δ' hcur (hRefBody Δ' hal')

private abbrev PiBodyCall := nbe.V → nbe.V → nbe.Engine → MBody pureSignature (Fin 150) In Out BinderTrial

private noncomputable def instantiatePiBodies (en : nbe.Engine) (v v1 fresh : nbe.V) (recur : PiBodyCall) :
    MBody pureSignature (Fin 150) In Out BinderTrial :=
  (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index (en, v, fresh)).bind fun first =>
    core.result.Result.casesOn first.1
      (fun left =>
        (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index (first.2, v1, fresh)).bind fun second =>
          core.result.Result.casesOn second.1
            (fun right => comparePiBodiesBody second.2 left right (recur left right second.2))
            (fun f => MBody.lift (Result.ok (.Err f, left, v1, second.2))))
      (fun f => MBody.lift (Result.ok (.Err f, v, v1, first.2)))

private theorem instantiatePiBodies_postP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : Oracle} {Δ : Ctx} {G G2 G3 G4 G5 : Ghost}
    {en en' e2 e3 e4 e5Base e6 : nbe.Engine} {ax ay dx dy va : CVal} {v v1 v2 v' v1' : nbe.V}
    {i : U32} {r : core.result.Result Bool nbe.Fail} {qS1 rest : Cursor pureSignature}
    {body : MBody pureSignature (Fin 150) In Out BinderTrial} {recur : PiBodyCall}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hInst : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (en, x, y)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvPisLoopSpec W (fun x y en _ => atCursor (fun arg =>
        (recur arg.1 arg.2.1 arg.2.2).evalWith cc (recur arg.1 arg.2.1 arg.2.2).entry) q (x, y, en)))
    (hqS1 : AllReplies (LegalReply cl own) qS1)
    (hp3 : EnginePost W G2 Δ e2 e3 G3) (hp4 : EnginePost W G3 Δ e3 e4 G4)
    (hp5 : EnginePost W G4 Δ e4 e5Base G5) (hp14 : EnginePost W G Δ en e4 G4)
    (he6Eq : e6 = {e5Base with d := e6.d})
    (hvR : ReadsVal (EngineRd en) v ax) (hv1R : ReadsVal (EngineRd en) v1 ay)
    (hpiX : IsPi ax) (hpiY : IsPi ay) (hv2R : ReadsVal (EngineRd e6) v2 va)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (haxB6 : ax.Below e6.d.val) (hayB6 : ay.Below e6.d.val) (hvaB6 : va.Below e6.d.val)
    (hvA : (G.handles.val v).Allows Δ) (hv1A : (G.handles.val v1).Allows Δ)
    (hv2Us : UsableBy ((G.handles.val v).join (G.handles.val v1)) (G5.handles.val v2))
    (hvaCase : (va = .unused ∧ PiAvoids W ax ∧ PiAvoids W ay) ∨ va = .rigidVar en.d.val dx)
    (hdxSc : ScopedBy ax.Below dx) (hdySc : ScopedBy ay.Below dy)
    (hdxEv : Evidence W G2.locals (G.handles.val v) (.dom ax dx))
    (hdyEv : Evidence W G3.locals (G.handles.val v1) (.dom ay dy))
    (hdomConv : ConversionEvidence W G4.locals ((G.handles.val v).join (G.handles.val v1)) dx dy)
    (h2 : body.evalWith cc body.entry qS1 = ok ((r, v', v1', en'), rest))
    (bodyEq : body = instantiatePiBodies e6 v v1 v2 recur) :
    ∃ G', EnginePost W G Δ en { en' with d := en.d } G' ∧
      BinderComparisonPost W G' Δ { en' with d := en.d } ((G.handles.val v).join (G.handles.val v1)) ax ay r := by
  rw [bodyEq] at h2
  unfold instantiatePiBodies at h2
  let oJoin := (G.handles.val v).join (G.handles.val v1)
  obtain ⟨hoJoinA, huV, huV1⟩ := LocalOrigin.join_allows_refines hvA hv1A
  have hp15 := hp14.trans hp5
  have hinv6 : Inv W G5 Δ e6 := by rw [he6Eq]; exact Inv.withD hp5.inv e6.d
  have hvR6 : ReadsVal (EngineRd e6) v ax := by
    rw [he6Eq, withD_rd]; exact hvR.mono hp15.ext
  have hv1R6 : ReadsVal (EngineRd e6) v1 ay := by
    rw [he6Eq, withD_rd]; exact hv1R.mono hp15.ext
  have hGv5 : G5.handles.val v = G.handles.val v := hp15.ghost.valOrigin hvR
  have hGv1_5 : G5.handles.val v1 = G.handles.val v1 := hp15.ghost.valOrigin hv1R
  have htrans_e6 : ∀ {G' eEnd},
      EnginePost W G5 Δ e6 eEnd G' →
      EnginePost W G Δ en { eEnd with d := en.d } G' := fun hpEnd => by
    rw [he6Eq] at hpEnd
    exact hp15.trans_withD hpEnd
  obtain ⟨⟨r3, e7⟩, qI1, hinst1, h2⟩ := bind_call_ok h2
  have hqI1 : AllReplies (LegalReply cl own) qI1 := by
    obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hinst1
    exact allReplies_suffix (cut ▸ hqS1)
  obtain ⟨G6, hp6, hinst1Post⟩ := hInst qS1 hqS1 hinv6 hvR6 hpiX hv2R
    haxB6 hvaB6 (hGv5.symm ▸ hvA) (hv2Us Δ hoJoinA) (atCursor_of hinst1)
  cases r3 with
  | Err eErr =>
    obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
    exact ⟨G6, htrans_e6 hp6, failure_withD_be en.d hinst1Post⟩
  | Ok val3 =>
    obtain ⟨bx, hbxR, hbxSc, hbxUs, hbxEv⟩ := hinst1Post
    rw [hGv5] at hbxUs hbxEv
    have hv1R7 : ReadsVal (EngineRd e7) v1 ay := hv1R6.mono hp6.ext
    have hv2R7 : ReadsVal (EngineRd e7) v2 va := hv2R.mono hp6.ext
    have hGv1_6 : G6.handles.val v1 = G.handles.val v1 :=
      (hp6.ghost.valOrigin hv1R6).trans hGv1_5
    have hGv2_6 : G6.handles.val v2 = G5.handles.val v2 := hp6.ghost.valOrigin hv2R
    obtain ⟨⟨r4, e8⟩, qI2, hinst2, h2⟩ := bind_call_ok h2
    have hqI2 : AllReplies (LegalReply cl own) qI2 := by
      obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hinst2
      exact allReplies_suffix (cut ▸ hqI1)
    obtain ⟨G7, hp7, hinst2Post⟩ := hInst qI1 hqI1 hp6.inv hv1R7 hpiY hv2R7
      (hp6.sameD.symm ▸ hayB6) (hp6.sameD.symm ▸ hvaB6)
      (hGv1_6.symm ▸ hv1A) (hGv2_6.symm ▸ hv2Us Δ hoJoinA) (atCursor_of hinst2)
    have hp67 := hp6.trans hp7
    cases r4 with
    | Err eErr =>
      obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
      exact ⟨G7, htrans_e6 hp67, failure_withD_be en.d hinst2Post⟩
    | Ok val4 =>
      obtain ⟨by', hbyR, hbySc, hbyUs, hbyEv⟩ := hinst2Post
      rw [hGv1_6, hGv2_6] at hbyUs hbyEv
      have hbxR8 : ReadsVal (EngineRd e8) val3 bx := hbxR.mono hp7.ext
      have hGval3_7 : G7.handles.val val3 = G6.handles.val val3 := hp7.ghost.valOrigin hbxR
      have hval3Us : UsableBy oJoin (G7.handles.val val3) := by
        rw [hGval3_7]
        intro Δ' hal'
        exact hbxUs Δ' (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
      have hval4Us : UsableBy oJoin (G7.handles.val val4) := by
        intro Δ' hal'
        exact hbyUs Δ' (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
      have hbxB8 : bx.Below e8.d.val := hp67.sameD.symm ▸ hbxSc e6.d.val ⟨haxB6, hvaB6⟩
      have hbyB8 : by'.Below e8.d.val := hp67.sameD.symm ▸ hbySc e6.d.val ⟨hayB6, hvaB6⟩
      have hBodyRes := comparePiBodies_postP (recur := recur val3 val4 e8) (en := e8) (q := qI2)
        hConv hqI2 hp7.inv hbxR8 hbyR hbxB8 hbyB8 hoJoinA hval3Us hval4Us
        (fun px py run => hLoop qI2 hqI2 (i := i) hp7.inv hbxR8 hbyR px py hbxB8 hbyB8
          (hval3Us Δ hoJoinA) (hval4Us Δ hoJoinA) (atCursor_of run)) h2
        (by unfold comparePiBodiesBody comparePiBodiesFallback; rfl)
      obtain ⟨G8, hp8, hBodyConv, hBodyErr⟩ := hBodyRes
      have hp68 : EnginePost W G5 Δ e6 { en' with d := e6.d } G8 := by
        have hp68' := hp67.trans hp8
        have hdeq2 : { en' with d := e8.d } = { en' with d := e6.d } := by
          congr 1; exact hp67.sameD
        rw [← hdeq2]; exact hp68'
      have hpFinal : EnginePost W G Δ en { en' with d := en.d } G8 := by
        have h1 := htrans_e6 hp68
        simpa using h1
      refine ⟨G8, hpFinal, ?_⟩
      cases r with
      | Err f => exact failure_withD_be (f := f) en.d (hBodyErr f rfl)
      | Ok bRes =>
        intro hbRes Δ' hcur hal'
        have hL4to8 : LocalTable.Grows G4.locals G8.locals :=
          LocalTable.Grows.trans hp5.ghost.locals
            (LocalTable.Grows.trans hp67.ghost.locals hp8.ghost.locals)
        have hdomX' := (Evidence.mono_locals
          (LocalTable.Grows.trans hp3.ghost.locals (LocalTable.Grows.trans hp4.ghost.locals hL4to8)) hdxEv)
          Δ' hcur (huV Δ' hal')
        have hdomY' := (Evidence.mono_locals (LocalTable.Grows.trans hp4.ghost.locals hL4to8) hdyEv)
          Δ' hcur (huV1 Δ' hal')
        have hdomC' := conv_ev_mono_be hL4to8 hdomConv Δ' hcur hal'
        have hinstX' := (Evidence.mono_locals (LocalTable.Grows.trans hp7.ghost.locals hp8.ghost.locals) hbxEv)
          Δ' hcur (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
        have hinstY' := (Evidence.mono_locals hp8.ghost.locals hbyEv)
          Δ' hcur (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
        have hbodyC' := hBodyConv (by rw [hbRes]) Δ' hcur hal'
        exact convPi_finish hvaCase hpiX hpiY haxB hayB (hdxSc en.d.val haxB)
          (hdySc en.d.val hayB) hdomX' hdomY' hinstX' hinstY' hdomC' hbodyC'

/-! #### 1. `conv_pis.closure.call_mut_loop` -/

private noncomputable abbrev convPisLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member

/-- `conv_pis_loop_step` over the twin's pure member. -/
theorem conv_pis_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hSameClosureSrc : ∀ {G Δ} q en a b, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en a b).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en a b).entry q = ok (v, mid) →
        nbe.Engine.same_closure en a b = ok v)
    (hBindsUnusedSrc : ∀ {G Δ} q en v, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused en v).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused en v).entry q = ok (res, mid) →
        nbe.Engine.binds_unused en v = ok res)
    (hLamDom : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hInst : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun en p x =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (en, p, x)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvPisLoopSpec W (fun v v1 en i =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) q (v, v1, en, i))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvPisLoopSpec W (fun v v1 en i =>
        atCursor (fun arg => (convPisLoopMember arg).evalWith cc (convPisLoopMember arg).entry) q (v, v1, en, i)) := by
  unfold ConvPisLoopSpec
  intro q hleg G Δ v v1 v' v1' en en' i ax ay r hinv hvR hv1R hpiX hpiY haxB hayB hvA hv1A h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convPisLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member.eq_body] at h
  dsimp only at h
  obtain ⟨b, hb, h⟩ := bind_lift_ok h
  cases b with
  | true =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    have hvv1 : v = v1 := (v_eq_iff_be hb).mp rfl
    subst hvv1
    have hEq : ax = ay := Reads.functional hvR hv1R
    subst hEq
    exact ⟨G, (EnginePost.refl hinv).withD_self, fun _ _ _ _ => .inl .convRefl⟩
  | false =>
    obtain ⟨⟨rSc, e1⟩, qSc, hscB, h2⟩ := bind_body_ok h
    have hqSc : AllReplies (LegalReply cl own) qSc := by
      obtain ⟨u, cut⟩ := body_prefix _ _ hscB
      exact allReplies_suffix (cut ▸ hleg)
    have hsc := hSameClosureSrc q en v v1 hinv hleg _ _ hscB
    obtain ⟨hpSc, hokSc, hfiSc, hscSound⟩ := Inv.of_same_closure hinv hvR hv1R hsc
    cases rSc with
    | Err eSc =>
      obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
      exact ⟨G, hpSc.withD_self, failure_withD_be en.d (hfiSc eSc rfl)⟩
    | Ok bSc =>
      have he1Eq := hokSc bSc rfl
      subst e1
      cases bSc with
      | true =>
        obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
        have hSame : SameClosure W ax ay := hscSound rfl
        exact ⟨G, (EnginePost.refl hinv).withD_self, fun _ _ _ _ => .inl (.convCong (.congClosure hSame))⟩
      | false =>
        obtain ⟨i1, _, h2⟩ := bind_lift_ok h2
        obtain ⟨i2, _, h2⟩ := bind_lift_ok h2
        dsimp only at h2
        by_cases hdl : i2 ≥ en.depth_limit
        · replace h2 := (evalWith_dite_pos hdl).symm.trans h2
          obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
          obtain ⟨⟨_, e2f⟩, hfd, h2'⟩ := bind_eq_ok h2'
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
          exact ⟨G, (EnginePost.of_fail_depth_limit hinv hfd).withD_self,
            FailureIn.of_rd_failure (en := en') (u := ()) (u' := ()) rfl rfl
        (FailureIn.of_plain (fail_depth_limit_plain hfd))⟩
        · replace h2 := (evalWith_dite_neg hdl).symm.trans h2
          obtain ⟨⟨r1, e2⟩, q1, hld1, h2⟩ := bind_call_ok h2
          have hq1 : AllReplies (LegalReply cl own) q1 := by
            obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hld1
            exact allReplies_suffix (cut ▸ hqSc)
          obtain ⟨G2, hp2, hld1Post⟩ := hLamDom qSc hqSc hinv hvR (.inr hpiX) haxB hvA (atCursor_of hld1)
          cases r1 with
          | Err eErr =>
            obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
            exact ⟨G2, hp2.withD_self, failure_withD_be en.d hld1Post⟩
          | Ok val1 =>
            obtain ⟨dx, hdxR, hdxSc, hdxUs, hdxEv⟩ := hld1Post
            have hv1R2 : ReadsVal (EngineRd e2) v1 ay := hv1R.mono hp2.ext
            have hGv1_2 : G2.handles.val v1 = G.handles.val v1 := hp2.ghost.valOrigin hv1R
            obtain ⟨⟨r2, e3⟩, q2, hld2, h2⟩ := bind_call_ok h2
            have hq2 : AllReplies (LegalReply cl own) q2 := by
              obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hld2
              exact allReplies_suffix (cut ▸ hq1)
            obtain ⟨G3, hp3, hld2Post⟩ := hLamDom q1 hq1 hp2.inv hv1R2 (.inr hpiY)
              (hp2.sameD.symm ▸ hayB) (hGv1_2.symm ▸ hv1A) (atCursor_of hld2)
            have hp23 := hp2.trans hp3
            cases r2 with
            | Err eErr =>
              obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
              obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
              exact ⟨G3, hp23.withD_self, failure_withD_be en.d hld2Post⟩
            | Ok val2 =>
              obtain ⟨dy, hdyR, hdySc, hdyUs, hdyEv⟩ := hld2Post
              rw [hGv1_2] at hdyUs hdyEv
              obtain ⟨bNe, hbNe, h2⟩ := bind_lift_ok h2
              obtain ⟨s, qS, hs, h_after_s⟩ := MBody.evalWith_bind_ok h2
              let oJoin := (G.handles.val v).join (G.handles.val v1)
              obtain ⟨hoJoinA, huV, huV1⟩ := LocalOrigin.join_allows_refines hvA hv1A
              have hdxR3 : ReadsVal (EngineRd e3) val1 dx := hdxR.mono hp3.ext
              have hGval1_3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hdxR
              have useX : UsableBy oJoin (G3.handles.val val1) := hGval1_3.symm ▸ hdxUs.trans huV
              have hsSpec := compareBinderDomains_post (v := v) (v' := v1) hpre hConv hq2 hp3.inv hdxR3 hdyR
                (hp23.sameD.symm ▸ hdxSc en.d.val haxB) (hp23.sameD.symm ▸ hdySc en.d.val hayB)
                hoJoinA useX (hdyUs.trans huV1) hbNe hs (by unfold compareBinderDomainsBody; rfl)
              obtain ⟨hqS, hsSpec1, hsSpec2⟩ := hsSpec
              cases s with
              | inr t =>
                rcases t with ⟨r', v'1, v'2, e4⟩
                obtain ⟨G4, hp4, hfalse, hferr⟩ := hsSpec2 r' v'1 v'2 e4 rfl
                obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h_after_s
                obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
                refine ⟨G4, (hp23.trans hp4).withD_self, ?_⟩
                cases r' with
                | Err _ => exact failure_withD_be en.d (hferr _ rfl)
                | Ok b' => intro hb'; exact absurd (hfalse b' rfl) (by rw [hb']; decide)
              | inl e4 =>
                obtain ⟨G4, hp4, hdomConv⟩ := hsSpec1 e4 rfl
                have hp14 := hp23.trans hp4
                have hvR4 : ReadsVal (EngineRd e4) v ax := hvR.mono hp14.ext
                have hv1R4 : ReadsVal (EngineRd e4) v1 ay := hv1R.mono hp14.ext
                have hdxR4 : ReadsVal (EngineRd e4) val1 dx := hdxR3.mono hp4.ext
                have hGv4 : G4.handles.val v = G.handles.val v := hp14.ghost.valOrigin hvR
                have hGv1_4 : G4.handles.val v1 = G.handles.val v1 := hp14.ghost.valOrigin hv1R
                have hGval1_4 : G4.handles.val val1 = G2.handles.val val1 :=
                  (hp4.ghost.valOrigin hdxR3).trans hGval1_3
                obtain ⟨⟨b2, e5⟩, qBu1, hbu1B, h_after_bu1⟩ := bind_body_ok h_after_s
                have hqBu1 : AllReplies (LegalReply cl own) qBu1 := by
                  obtain ⟨u, cut⟩ := body_prefix _ _ hbu1B
                  exact allReplies_suffix (cut ▸ hqS)
                have hbu1 := hBindsUnusedSrc qS e4 v hp14.inv hqS _ _ hbu1B
                obtain ⟨he5Eq, hbu1Av⟩ := binds_unused_spec hp14.inv hvR4 hbu1
                subst e5
                obtain ⟨s1, qS1, hs1, h_after_s1⟩ := MBody.evalWith_bind_ok h_after_bu1
                obtain ⟨⟨e6, v2⟩, he6v2, h2⟩ := bind_lift_ok h_after_s1
                have hs1Spec :
                    AllReplies (LegalReply cl own) qS1 ∧
                    (∀ e7, s1 = .inl e7 → e7 = e4) ∧
                    (∀ e7 vU, s1 = .inr (e7, vU) → e7 = e4 ∧ vU = nbe.UNUSED ∧ PiAvoids W ax ∧ PiAvoids W ay) := by
                  cases b2 with
                  | false =>
                    obtain ⟨hs1', hqS1Eq⟩ := MBody.evalWith_lift_ok hs1
                    cases Result.ok_injective hs1'
                    exact ⟨hqS1Eq ▸ hqBu1, fun _ hc => by cases hc; rfl, fun _ _ hc => by cases hc⟩
                  | true =>
                    obtain ⟨⟨b3, e5'⟩, qBu2, hbu2B, hs1⟩ := bind_body_ok hs1
                    have hqBu2 : AllReplies (LegalReply cl own) qBu2 := by
                      obtain ⟨u, cut⟩ := body_prefix _ _ hbu2B
                      exact allReplies_suffix (cut ▸ hqBu1)
                    have hbu2 := hBindsUnusedSrc qBu1 e4 v1 hp14.inv hqBu1 _ _ hbu2B
                    obtain ⟨he5'Eq, hbu2Av⟩ := binds_unused_spec hp14.inv hv1R4 hbu2
                    subst e5'
                    cases b3 with
                    | false =>
                      obtain ⟨hs1', hqS1Eq⟩ := MBody.evalWith_lift_ok hs1
                      cases Result.ok_injective hs1'
                      exact ⟨hqS1Eq ▸ hqBu2, fun _ hc => by cases hc; rfl, fun _ _ hc => by cases hc⟩
                    | true =>
                      obtain ⟨hs1', hqS1Eq⟩ := MBody.evalWith_lift_ok hs1
                      cases Result.ok_injective hs1'
                      exact ⟨hqS1Eq ▸ hqBu2, (fun _ hc => by cases hc),
                        (fun _ _ hc => by cases hc; exact ⟨rfl, rfl, hbu1Av rfl, hbu2Av rfl⟩)⟩
                obtain ⟨hqS1, hs1Spec1, hs1Spec2⟩ := hs1Spec
                -- Unify `e6` and `v2` into one shared post-setup statement!
                have hSetup :
                    ∃ G5 e5Base va,
                      EnginePost W G4 Δ e4 e5Base G5 ∧
                      e6 = { e5Base with d := e6.d } ∧
                      ReadsVal (EngineRd e6) v2 va ∧
                      ax.Below e6.d.val ∧ ay.Below e6.d.val ∧ va.Below e6.d.val ∧
                      UsableBy oJoin (G5.handles.val v2) ∧
                      ((va = .unused ∧ PiAvoids W ax ∧ PiAvoids W ay) ∨
                       va = .rigidVar en.d.val dx) := by
                  cases s1 with
                  | inr p =>
                    rcases p with ⟨e7, vU⟩
                    obtain ⟨he7Eq, rfl, hAvX, hAvY⟩ := hs1Spec2 e7 vU rfl
                    rw [he7Eq] at he6v2
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective he6v2)
                    have hUnR : ReadsVal (EngineRd e4) nbe.UNUSED .unused :=
                      .unused hp14.inv.extra.unused0.1
                    refine ⟨G4, e4, .unused, EnginePost.refl hp14.inv, rfl, hUnR,
                      hp14.sameD.symm ▸ haxB, hp14.sameD.symm ▸ hayB, .unused, ?_, .inl ⟨rfl, hAvX, hAvY⟩⟩
                    rw [hp14.inv.extra.unused0.2]; intro _ _; trivial
                  | inl e7 =>
                    have he7Eq := hs1Spec1 e7 rfl
                    subst he7Eq
                    obtain ⟨⟨v3, e8⟩, hfr, he6v2⟩ := bind_eq_ok he6v2
                    obtain ⟨G5, hp5, hv3R, hG5v3⟩ := Inv.of_fresh hp14.inv hdxR4 hfr
                    obtain ⟨i3, hi3, he6v2⟩ := bind_eq_ok he6v2
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective he6v2)
                    have hi3Val : i3.val = en.d.val + 1 :=
                      hp14.sameD ▸ next_fresh_depth_be hfr hi3 hp5.sameD
                    have hv3R' : ReadsVal (EngineRd { e8 with d := i3 }) v3 (.rigidVar en.d.val dx) := by
                      simpa [withD_rd, hp14.sameD] using hv3R
                    have hle : en.d.val ≤ i3.val := hi3Val ▸ Nat.le_succ _
                    have hdxB : dx.Below en.d.val := hdxSc en.d.val haxB
                    refine ⟨G5, e8, .rigidVar en.d.val dx, hp5, rfl, hv3R',
                      CVal.Below.mono hle haxB, CVal.Below.mono hle hayB,
                      .neutral (.rigid (show en.d.val < i3.val from hi3Val ▸ Nat.lt_succ_self _) (CVal.Below.mono hle hdxB))
                        (fun _ hm => by cases hm),
                      ?_, .inr rfl⟩
                    rw [hG5v3, hGval1_4]
                    exact hdxUs.trans huV
                obtain ⟨G5, e5Base, va, hp5, he6Eq, hv2R, haxB6, hayB6, hvaB6, hv2Us, hvaCase⟩ := hSetup
                let recur : PiBodyCall := fun x y e =>
                  MBody.call (I := Fin 150) (In := In) (Out := Out)
                    Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index
                    (x, y, e, i)
                have recurSpec (q : Cursor pureSignature) (legal : AllReplies (LegalReply cl own) q) : ConvPisLoopSpec W (fun x y en i₀ => atCursor (fun arg =>
                    (recur arg.1 arg.2.1 arg.2.2).evalWith cc (recur arg.1 arg.2.1 arg.2.2).entry) q (x, y, en)) := by
                  intro G Δ x y x' y' en out i₀ ax ay r inv rx ry px py bx by' ux uy run
                  obtain ⟨tail, call⟩ := of_atCursor run
                  exact hLoop q legal inv rx ry px py bx by' ux uy (atCursor_of_call_be call)
                exact instantiatePiBodies_postP (i := i) (recur := recur) hpre hConv hInst recurSpec hqS1 hp3 hp4 hp5 hp14
                  he6Eq hvR hv1R hpiX hpiY hv2R haxB hayB haxB6 hayB6 hvaB6 hvA hv1A hv2Us hvaCase
                  hdxSc hdySc hdxEv hdyEv hdomConv h2
                  (by unfold instantiatePiBodies comparePiBodiesBody comparePiBodiesFallback recur; rfl)

/-! #### 2. `conv_pis.closure.call_mut` -/

private noncomputable abbrev convPisClosureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member

/-- `conv_pis_closure_step` over the twin's pure member. -/
theorem conv_pis_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvPisLoopSpec W (fun v v1 en i =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) q (v, v1, en, i))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvPisClosureSpec W (fun c arg =>
        atCursor (fun p => (convPisClosureMember p).evalWith cc (convPisClosureMember p).entry) q (c, arg)) := by
  unfold ConvPisClosureSpec
  intro q hleg G Δ v v1 en i ax ay r c' b0 b1 b2 hinv hvR hv1R hpiX hpiY haxB hayB hvA hv1A h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convPisClosureMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨r1, v2, v3, e1⟩, _, hloop, h⟩ := bind_call_ok h
  obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
  refine ⟨fun _ => rfl, ?_⟩
  exact hLoop q hleg hinv hvR hv1R hpiX hpiY haxB hayB hvA hv1A (atCursor_of hloop)

/-! #### 3. `conv_pis` -/

private noncomputable abbrev convPisMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.member

/-- `conv_pis_step` over the twin's pure member. -/
theorem conv_pis_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hClos : ∀ q, AllReplies (LegalReply cl own) q →
      ConvPisClosureSpec W (fun c arg =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) q (c, arg))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvPisSpec W (fun en x y =>
        atCursor (fun arg => (convPisMember arg).evalWith cc (convPisMember arg).entry) q (en, x, y)) := by
  unfold ConvPisSpec
  intro q hleg G Δ en en' x y ax ay r hinv hxR hyR hpiX hpiY haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convPisMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨res, c', _, _, b2⟩, _, hcall, h⟩ := bind_call_ok h
  obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
  obtain ⟨hb2, G', hp', hpost⟩ := hClos q hleg hinv hxR hyR hpiX hpiY haxB hayB hxA hyA (atCursor_of hcall)
  have heq : (b2 c').2.2.1 = c'.2.2.1 := hb2 c'
  rw [heq]
  exact ⟨G', hp', hpost⟩

/-! #### 4. `body_type` -/

private noncomputable abbrev bodyTypeMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.body_type.member

/-- `body_type_step` over the twin's pure member. -/
theorem body_type_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en env e c =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, env, e, c))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      BodyTypeSpec W (fun en lam v =>
        atCursor (fun arg => (bodyTypeMember arg).evalWith cc (bodyTypeMember arg).entry) q (en, lam, v)) := by
  unfold BodyTypeSpec
  intro q hleg G Δ en en' lam v d b σ a r hinv hlamR hvR hlamB haB hlamA hvA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [bodyTypeMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.body_type.member.eq_body] at h
  dsimp only at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v2, hv2, h⟩ := bind_lift_ok h
  have hslot := view_val_slot hvw hv2
  cases hlamR with
  | lam hsv hrep =>
    rw [hslot] at hsv; cases hsv
    obtain ⟨henvUs, _, hbodyFree⟩ := hinv.closureOrigin.1 lam d _ b (.inl hslot)
    obtain ⟨⟨env2, self1⟩, hext, h⟩ := bind_lift_ok h
    obtain ⟨G1, hp1, hrep2, henv2Us⟩ :=
      Inv.of_extend hinv hrep hvR (henvUs Δ hlamA) hvA hext
    have hσB : σ.Below en.d.val := by cases hlamB; assumption
    have hσPushB : (σ.push a).Below self1.d.val :=
      hp1.sameD.symm ▸ CEnv.Below.push hσB haB
    have hG1lam : G1.handles.val lam = G.handles.val lam := hp1.ghost.valOrigin (.lam hslot hrep)
    have hG1v : G1.handles.val v = G.handles.val v := hp1.ghost.valOrigin hvR
    have hG1env1 : G1.handles.env _ = G.handles.env _ := hp1.ghost.envOrigin hrep
    have hEnv2Allow : (G1.handles.env env2).Allows Δ :=
      henv2Us Δ (LocalOrigin.join_allows_refines (henvUs Δ hlamA) hvA).1
    obtain ⟨G2, hp2, hinferPost⟩ := hInfer q hleg hp1.inv hrep2 hσPushB hEnv2Allow (atCursor_of (MBody.evalWith_call_ok h))
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok ty =>
      obtain ⟨τ, hτR, hτSc, hτUs, hτEv⟩ := hinferPost
      simp only [↓reduceIte] at hτEv
      have hevRef : (evalOrigin W Δ G1.handles env2 b).Refines ((G.handles.val lam).join (G.handles.val v)) := by
        rw [← hG1lam, ← hG1v]
        exact evalOrigin_refines_join_be (hG1lam.symm ▸ hlamA) (hG1v.symm ▸ hvA)
          (by rw [hG1lam, hG1env1]; exact henvUs)
          (by rw [hG1lam]; exact hbodyFree)
          (by rw [hG1env1, hG1v]; exact henv2Us)
      refine ⟨τ, hτR, fun k ⟨hlamBk, haBk⟩ => ?_, hτUs.trans hevRef, ?_⟩
      · cases hlamBk with | lam hσBk => exact hτSc k (CEnv.Below.push hσBk haBk)
      · exact scoped_evidence_mono_be (LocalTable.Grows.refl _) (fun _ _ h => h) hevRef hτEv

private noncomputable def compareLambdaBodyTypes (en : nbe.Engine) (v v1 fresh left right : nbe.V) :
    MBody pureSignature (Fin 150) In Out BinderTrial :=
  (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.body_type.index (en, v, fresh)).bind fun first =>
    core.result.Result.casesOn first.1
      (fun leftTy =>
        (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.body_type.index (first.2, v1, fresh)).bind fun second =>
          core.result.Result.casesOn second.1
            (fun rightTy =>
              (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index (second.2, leftTy, rightTy)).bind fun types =>
                core.result.Result.casesOn types.1
                  (fun same =>
                    if _ : same = true then
                      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index (types.2, left, right)).bind fun p =>
                        MBody.lift (let (r, out) := p; Result.ok (r, v, v1, out))
                    else MBody.lift (Result.ok (.Ok false, v, v1, types.2)))
                  (fun f => MBody.lift (Result.ok (.Err f, v, v1, types.2))))
            (fun f => MBody.lift (Result.ok (.Err f, v, v1, second.2))))
      (fun f => MBody.lift (Result.ok (.Err f, v, v1, first.2)))

private noncomputable def compareLambdaBodiesBody (en : nbe.Engine) (v v1 fresh left right : nbe.V) (i : U32) :
    MBody pureSignature (Fin 150) In Out BinderTrial :=
  (MBody.lift en.view).bind fun view =>
    (MBody.lift (view.val left)).bind fun x =>
      (MBody.lift en.view).bind fun view =>
        (MBody.lift (view.val right)).bind fun y =>
          (MBody.lift (match x with
            | .Lam _ _ _ => match y with
              | .Lam _ _ _ => Result.ok true
              | _ => Result.ok false
            | _ => Result.ok false)).bind fun bothLambdas =>
            if _ : bothLambdas = true then
              MBody.call (I := Fin 150) (In := In) (Out := Out)
                Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index
                (left, right, en, i)
            else compareLambdaBodyTypes en v v1 fresh left right

private theorem compareLambdaBodies_postP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : Oracle} {Δ : Ctx} {G G2 G3 G4 G5 G6 G7 : Ghost}
    {en en' e2 e3 e4 e5 e6 e7 : nbe.Engine} {depth d1 d2 b1 b2 i : U32} {σ1 σ2 : CEnv}
    {v v1 v2 val3 val4 v' v1' : nbe.V} {dx dy bx by' : CVal} {r : core.result.Result Bool nbe.Fail}
    {qA2 rest : Cursor pureSignature} {body : MBody pureSignature (Fin 150) In Out BinderTrial}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hBodyType : ∀ q, AllReplies (LegalReply cl own) q →
      BodyTypeSpec W (fun en lam v => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.body_type.index) q (en, lam, v)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasLoopSpec W (fun v v1 en i =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) q (v, v1, en, i)))
    (hqA2 : AllReplies (LegalReply cl own) qA2)
    (hp3 : EnginePost W G2 Δ e2 e3 G3) (hp4 : EnginePost W G3 Δ e3 e4 G4)
    (hp5 : EnginePost W G4 Δ e4 e5 G5) (hp15 : EnginePost W G Δ en e5 G5)
    (hp6 : EnginePost W G5 Δ { e5 with d := depth } e6 G6) (hp7 : EnginePost W G6 Δ e6 e7 G7)
    (hvR5d : ReadsVal (EngineRd { e5 with d := depth }) v (.lam d1 σ1 b1))
    (hv1R5d : ReadsVal (EngineRd { e5 with d := depth }) v1 (.lam d2 σ2 b2))
    (hv2R5d : ReadsVal (EngineRd { e5 with d := depth }) v2 (.rigidVar en.d.val dx))
    (hGv5 : G5.handles.val v = G.handles.val v) (hGv1_5 : G5.handles.val v1 = G.handles.val v1)
    (hvA : (G.handles.val v).Allows Δ) (hv1A : (G.handles.val v1).Allows Δ)
    (hv2Us : UsableBy ((G.handles.val v).join (G.handles.val v1)) (G5.handles.val v2))
    (hσ1B0 : σ1.Below en.d.val) (hσ2B0 : σ2.Below en.d.val) (hdxB0 : dx.Below en.d.val) (hdyB0 : dy.Below en.d.val)
    (haxB5d : (CVal.lam d1 σ1 b1).Below depth.val) (hayB5d : (CVal.lam d2 σ2 b2).Below depth.val)
    (hv2B5d : (CVal.rigidVar en.d.val dx).Below depth.val)
    (hdxEv : Evidence W G2.locals (G.handles.val v) (.dom (.lam d1 σ1 b1) dx))
    (hdyEv : Evidence W G3.locals (G.handles.val v1) (.dom (.lam d2 σ2 b2) dy))
    (hdomConv : ConversionEvidence W G4.locals ((G.handles.val v).join (G.handles.val v1)) dx dy)
    (hbxR : ReadsVal (EngineRd e6) val3 bx) (hbyR : ReadsVal (EngineRd e7) val4 by')
    (hbxSc : ScopedBy (fun k => (CVal.lam d1 σ1 b1).Below k ∧ (CVal.rigidVar en.d.val dx).Below k) bx)
    (hbySc : ScopedBy (fun k => (CVal.lam d2 σ2 b2).Below k ∧ (CVal.rigidVar en.d.val dx).Below k) by')
    (hbxUs : UsableBy ((G.handles.val v).join (G5.handles.val v2)) (G6.handles.val val3))
    (hbyUs : UsableBy ((G.handles.val v1).join (G5.handles.val v2)) (G7.handles.val val4))
    (hbxEv : Evidence W G6.locals ((G.handles.val v).join (G5.handles.val v2))
      (.apply (.lam d1 σ1 b1) (.rigidVar en.d.val dx) bx))
    (hbyEv : Evidence W G7.locals ((G.handles.val v1).join (G5.handles.val v2))
      (.apply (.lam d2 σ2 b2) (.rigidVar en.d.val dx) by'))
    (h2 : body.evalWith cc body.entry qA2 = ok ((r, v', v1', en'), rest))
    (bodyEq : body = compareLambdaBodiesBody e7 v v1 v2 val3 val4 i) :
    ∃ G', EnginePost W G Δ en { en' with d := en.d } G' ∧
      BinderComparisonPost W G' Δ { en' with d := en.d } ((G.handles.val v).join (G.handles.val v1))
        (.lam d1 σ1 b1) (.lam d2 σ2 b2) r := by
  rw [bodyEq] at h2
  unfold compareLambdaBodiesBody at h2
  let e5d : nbe.Engine := { e5 with d := depth }
  let oJoin := (G.handles.val v).join (G.handles.val v1)
  obtain ⟨hoJoinA, huV, huV1⟩ := LocalOrigin.join_allows_refines hvA hv1A
  have hp67 := hp6.trans hp7
  have hbxR7 : ReadsVal (EngineRd e7) val3 bx := hbxR.mono hp7.ext
  have hGval3_7 : G7.handles.val val3 = G6.handles.val val3 := hp7.ghost.valOrigin hbxR
  have hval3Us : UsableBy oJoin (G7.handles.val val3) := by
    rw [hGval3_7]
    intro Δ' hal'
    exact hbxUs Δ' (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
  have hval4Us : UsableBy oJoin (G7.handles.val val4) := by
    intro Δ' hal'
    exact hbyUs Δ' (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
  have hbxB7 : bx.Below e7.d.val := hp67.sameD.symm ▸ hbxSc e5d.d.val ⟨haxB5d, hv2B5d⟩
  have hbyB7 : by'.Below e7.d.val := hp67.sameD.symm ▸ hbySc e5d.d.val ⟨hayB5d, hv2B5d⟩
  obtain ⟨vw7, hvw7, h2⟩ := bind_lift_ok h2
  obtain ⟨v4, hv4, h2⟩ := bind_lift_ok h2
  obtain ⟨vw7b, hvw7b, h2⟩ := bind_lift_ok h2
  have hvw7Eq : vw7b = vw7 := Result.ok_injective (hvw7b.symm.trans hvw7)
  subst vw7b
  obtain ⟨v5, hv5, h2⟩ := bind_lift_ok h2
  obtain ⟨b2Lam, hb2Lam, h2⟩ := bind_lift_ok h2
  cases b2Lam with
  | true =>
    -- Both bodies are lambdas: recurse via `conv_lambdas_loop` and apply `convLamNested`!
    have hIsLamBx : IsLam bx := by
      cases v4 with
      | Lam _ _ _ =>
        have hsv4 := view_val_slot hvw7 hv4
        cases hbxR7 with
        | lam hsv _ => trivial
        | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
          rw [hsv4] at hsv; cases hsv
      | Neutral _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
        cases Result.ok_injective hb2Lam
    have hIsLamBy : IsLam by' := by
      cases v4 with
      | Lam _ _ _ =>
        cases v5 with
        | Lam _ _ _ =>
          have hsv5 := view_val_slot hvw7 hv5
          cases hbyR with
          | lam hsv _ => trivial
          | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
            rw [hsv5] at hsv; cases hsv
        | Neutral _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
          cases Result.ok_injective hb2Lam
      | Neutral _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
        cases Result.ok_injective hb2Lam
    obtain ⟨G8, hp8, hrecPost⟩ := hLoop qA2 hqA2 hp7.inv hbxR7 hbyR
      hIsLamBx hIsLamBy hbxB7 hbyB7 (hval3Us Δ hoJoinA) (hval4Us Δ hoJoinA) (atCursor_of (MBody.evalWith_call_ok h2))
    have hpFinal : EnginePost W G Δ en { en' with d := en.d } G8 := by
      have h68 := hp67.trans hp8
      have h1 := hp15.trans_withD h68
      simpa using h1
    refine ⟨G8, hpFinal, ?_⟩
    cases r with
    | Err f => exact failure_withD_be (f := f) en.d hrecPost
    | Ok bRes =>
      intro hbRes Δ' hcur hal'
      have hG4to8 : LocalTable.Grows G4.locals G8.locals :=
        LocalTable.Grows.trans hp5.ghost.locals
          (LocalTable.Grows.trans hp67.ghost.locals hp8.ghost.locals)
      have hdomX' := (Evidence.mono_locals
        (LocalTable.Grows.trans hp3.ghost.locals (LocalTable.Grows.trans hp4.ghost.locals hG4to8)) hdxEv)
        Δ' hcur (huV Δ' hal')
      have hdomY' := (Evidence.mono_locals (LocalTable.Grows.trans hp4.ghost.locals hG4to8) hdyEv)
        Δ' hcur (huV1 Δ' hal')
      have hdomC' := conv_ev_mono_be hG4to8 hdomConv Δ' hcur hal'
      have happX' := (Evidence.mono_locals (LocalTable.Grows.trans hp7.ghost.locals hp8.ghost.locals) hbxEv)
        Δ' hcur (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
      have happY' := (Evidence.mono_locals hp8.ghost.locals hbyEv)
        Δ' hcur (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
      have hRefBody : ((G7.handles.val val3).join (G7.handles.val val4)).Allows Δ' :=
        (LocalOrigin.join_allows_refines (hval3Us Δ' hal') (hval4Us Δ' hal')).1
      have hbodyC' := hrecPost hbRes Δ' hcur hRefBody
      exact .inl (convLamNested_finish hdomX' hdomY' hσ1B0 hσ2B0 hdxB0 hdyB0
        happX' happY' hIsLamBx hIsLamBy hdomC' hbodyC')
  | false =>
    -- Check body types via `body_type` + `conv_types`, then `conv` bodies → `convLam` + `bodiesTyped`!
    have hvR7 : ReadsVal (EngineRd e7) v (.lam d1 σ1 b1) := hvR5d.mono hp67.ext
    have hv1R7 : ReadsVal (EngineRd e7) v1 (.lam d2 σ2 b2) := hv1R5d.mono hp67.ext
    have hv2R7 : ReadsVal (EngineRd e7) v2 (.rigidVar en.d.val dx) := hv2R5d.mono hp67.ext
    have hGv7 : G7.handles.val v = G.handles.val v :=
      (hp67.ghost.valOrigin hvR5d).trans hGv5
    have hGv1_7 : G7.handles.val v1 = G.handles.val v1 :=
      (hp67.ghost.valOrigin hv1R5d).trans hGv1_5
    have hGv2_7 : G7.handles.val v2 = G5.handles.val v2 :=
      hp67.ghost.valOrigin hv2R5d
    obtain ⟨⟨r5, e8⟩, qB1, hbt1, h2⟩ := bind_call_ok h2
    have hqB1 : AllReplies (LegalReply cl own) qB1 := by
      obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hbt1
      exact allReplies_suffix (cut ▸ hqA2)
    obtain ⟨G8, hp8, hbt1Post⟩ := hBodyType qA2 hqA2 hp7.inv hvR7 hv2R7
      (hp67.sameD.symm ▸ haxB5d) (hp67.sameD.symm ▸ hv2B5d)
      (hGv7.symm ▸ hvA) (hGv2_7.symm ▸ hv2Us Δ hoJoinA) (atCursor_of hbt1)
    have hp68 := hp67.trans hp8
    cases r5 with
    | Err eErr =>
      obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
      exact ⟨G8, hp15.trans_withD hp68, failure_withD_be en.d hbt1Post⟩
    | Ok val5 =>
      obtain ⟨t1, ht1R, ht1Sc, ht1Us, ht1Ev⟩ := hbt1Post
      rw [hGv7, hGv2_7] at ht1Us ht1Ev
      have hv1R8 : ReadsVal (EngineRd e8) v1 (.lam d2 σ2 b2) := hv1R7.mono hp8.ext
      have hv2R8 : ReadsVal (EngineRd e8) v2 (.rigidVar en.d.val dx) := hv2R7.mono hp8.ext
      have hGv1_8 : G8.handles.val v1 = G.handles.val v1 :=
        (hp8.ghost.valOrigin hv1R7).trans hGv1_7
      have hGv2_8 : G8.handles.val v2 = G5.handles.val v2 :=
        (hp8.ghost.valOrigin hv2R7).trans hGv2_7
      obtain ⟨⟨r6, e9⟩, qB2, hbt2, h2⟩ := bind_call_ok h2
      have hqB2 : AllReplies (LegalReply cl own) qB2 := by
        obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hbt2
        exact allReplies_suffix (cut ▸ hqB1)
      obtain ⟨G9, hp9, hbt2Post⟩ := hBodyType qB1 hqB1 hp8.inv hv1R8 hv2R8
        (hp68.sameD.symm ▸ hayB5d) (hp68.sameD.symm ▸ hv2B5d)
        (hGv1_8.symm ▸ hv1A) (hGv2_8.symm ▸ hv2Us Δ hoJoinA) (atCursor_of hbt2)
      have hp69 := hp68.trans hp9
      cases r6 with
      | Err eErr =>
        obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
        exact ⟨G9, hp15.trans_withD hp69, failure_withD_be en.d hbt2Post⟩
      | Ok val6 =>
        obtain ⟨t2, ht2R, ht2Sc, ht2Us, ht2Ev⟩ := hbt2Post
        rw [hGv1_8, hGv2_8] at ht2Us ht2Ev
        have ht1R9 : ReadsVal (EngineRd e9) val5 t1 := ht1R.mono hp9.ext
        have hGval5_9 : G9.handles.val val5 = G8.handles.val val5 := hp9.ghost.valOrigin ht1R
        have ht1UsO : UsableBy oJoin (G9.handles.val val5) := by
          rw [hGval5_9]
          intro Δ' hal'
          exact ht1Us Δ' (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
        have ht2UsO : UsableBy oJoin (G9.handles.val val6) := by
          intro Δ' hal'
          exact ht2Us Δ' (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
        obtain ⟨⟨r7, e10⟩, qCt, hct, h2⟩ := bind_call_ok h2
        have hqCt : AllReplies (LegalReply cl own) qCt := by
          obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hct
          exact allReplies_suffix (cut ▸ hqB2)
        obtain ⟨G10, hp10, hctPost⟩ := hConvTypes qB2 hqB2 hp9.inv ht1R9 ht2R
          (hp69.sameD.symm ▸ ht1Sc e5d.d.val ⟨haxB5d, hv2B5d⟩)
          (hp69.sameD.symm ▸ ht2Sc e5d.d.val ⟨hayB5d, hv2B5d⟩)
          (ht1UsO Δ hoJoinA) (ht2UsO Δ hoJoinA) (atCursor_of hct)
        have hp610 := hp69.trans hp10
        cases r7 with
        | Err eErr =>
          obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
          exact ⟨G10, hp15.trans_withD hp610, failure_withD_be en.d hctPost⟩
        | Ok val7 =>
          cases val7 with
          | false =>
            obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
            exact ⟨G10, hp15.trans_withD hp610, fun hc => by cases hc⟩
          | true =>
            have htyConv := hctPost rfl
            have hp710 := hp8.trans (hp9.trans hp10)
            have hbxR10 : ReadsVal (EngineRd e10) val3 bx := hbxR7.mono hp710.ext
            have hbyR10 : ReadsVal (EngineRd e10) val4 by' := hbyR.mono hp710.ext
            have hGval3_10 : G10.handles.val val3 = G7.handles.val val3 := hp710.ghost.valOrigin hbxR7
            have hGval4_10 : G10.handles.val val4 = G7.handles.val val4 := hp710.ghost.valOrigin hbyR
            obtain ⟨⟨r8, e11⟩, _, hconvB, h2⟩ := bind_call_ok h2
            obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
            obtain ⟨G11, hp11, hconvBPost⟩ := hConv qCt hqCt hp10.inv hbxR10 hbyR10
              (hp710.sameD.symm ▸ hbxB7) (hp710.sameD.symm ▸ hbyB7)
              (hGval3_10.symm ▸ hval3Us Δ hoJoinA) (hGval4_10.symm ▸ hval4Us Δ hoJoinA) (atCursor_of hconvB)
            have hp611 := hp610.trans hp11
            refine ⟨G11, hp15.trans_withD hp611, ?_⟩
            cases r8 with
            | Err _ => exact failure_withD_be en.d hconvBPost
            | Ok b8 =>
              intro hb8 Δ' hcur hal'
              have hG4to11 : LocalTable.Grows G4.locals G11.locals :=
                LocalTable.Grows.trans hp5.ghost.locals hp611.ghost.locals
              have hdomX' := (Evidence.mono_locals
                (LocalTable.Grows.trans hp3.ghost.locals (LocalTable.Grows.trans hp4.ghost.locals hG4to11)) hdxEv)
                Δ' hcur (huV Δ' hal')
              have hdomY' := (Evidence.mono_locals (LocalTable.Grows.trans hp4.ghost.locals hG4to11) hdyEv)
                Δ' hcur (huV1 Δ' hal')
              have hdomC' := conv_ev_mono_be hG4to11 hdomConv Δ' hcur hal'
              have happX' := (Evidence.mono_locals
                (LocalTable.Grows.trans hp7.ghost.locals (LocalTable.Grows.trans hp710.ghost.locals hp11.ghost.locals)) hbxEv)
                Δ' hcur (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
              have happY' := (Evidence.mono_locals
                (LocalTable.Grows.trans hp710.ghost.locals hp11.ghost.locals) hbyEv)
                Δ' hcur (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
              have hbt1G11 : ScopedEvidence W G11 ((G.handles.val v).join (G5.handles.val v2)) Δ.scope
                  (.infer .full (σ1.push (.rigidVar en.d.val dx)) b1 t1) :=
                scoped_evidence_mono_be
                  (LocalTable.Grows.trans hp9.ghost.locals (LocalTable.Grows.trans hp10.ghost.locals hp11.ghost.locals))
                  (fun s info h => hp11.ghost.scopes s info (hp10.ghost.scopes s info (hp9.ghost.scopes s info h)))
                  (fun _ h => h) ht1Ev
              have hbt2G11 : ScopedEvidence W G11 ((G.handles.val v1).join (G5.handles.val v2)) Δ.scope
                  (.infer .full (σ2.push (.rigidVar en.d.val dx)) b2 t2) :=
                scoped_evidence_mono_be (LocalTable.Grows.trans hp10.ghost.locals hp11.ghost.locals)
                  (fun s info h => hp11.ghost.scopes s info (hp10.ghost.scopes s info h))
                  (fun _ h => h) ht2Ev
              obtain ⟨info1, _, hder1⟩ := hbt1G11
              obtain ⟨info2, _, hder2⟩ := hbt2G11
              have hinf1' : Derives W (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_)
                  (.infer .full (σ1.push (.rigidVar en.d.val dx)) b1 t1) :=
                hder1 (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_) hcur rfl rfl rfl rfl
                  (origin_allows_rescope (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1)
              have hinf2' : Derives W (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                  (.infer .full (σ2.push (.rigidVar en.d.val dx)) b2 t2) :=
                hder2 (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_) hcur rfl rfl rfl rfl
                  (origin_allows_rescope (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1)
              have htyC' := conv_ev_mono_be hp11.ghost.locals htyConv Δ' hcur
                (LocalOrigin.join_allows_refines (ht1UsO Δ' hal') (ht2UsO Δ' hal')).1
              have hBodiesTyped : Derives W Δ' (.bodiesTyped d1 σ1 b1 d2 σ2 b2 en.d.val dx) := by
                rcases htyC' with hT | hT
                · exact .bodiesTyped (dirT := true) hinf1' hinf2' (fun _ => hT) (fun hc => by cases hc)
                · exact .bodiesTyped (dirT := false) hinf1' hinf2' (fun hc => by cases hc) (fun _ => hT)
              have hbodyC' := hconvBPost hb8 Δ' hcur
                (LocalOrigin.join_allows_refines (hGval3_10.symm ▸ hval3Us Δ' hal')
                  (hGval4_10.symm ▸ hval4Us Δ' hal')).1
              exact .inl (convLam_finish hdomX' hdomY' hσ1B0 hσ2B0 hdxB0 hdyB0
                happX' happY' hBodiesTyped hdomC' hbodyC')

private noncomputable def applyLambdaBodies (en : nbe.Engine) (v v1 dx : nbe.V) (i : U32) :
    MBody pureSignature (Fin 150) In Out BinderTrial :=
  (MBody.lift (en.fresh en.d dx)).bind fun fresh =>
    (MBody.lift (lift (fresh.2.d.wrapping_add 1#u32))).bind fun depth =>
      (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index ({ fresh.2 with d := depth }, v, fresh.1)).bind fun first =>
        core.result.Result.casesOn first.1
          (fun left =>
            (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index (first.2, v1, fresh.1)).bind fun second =>
              core.result.Result.casesOn second.1
                (fun right => compareLambdaBodiesBody second.2 v v1 fresh.1 left right i)
                (fun f => MBody.lift (Result.ok (.Err f, v, v1, second.2))))
          (fun f => MBody.lift (Result.ok (.Err f, v, v1, first.2)))

private theorem applyLambdaBodies_postP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : Oracle} {Δ : Ctx} {G G2 G3 G4 : Ghost} {en en' e2 e3 e4 : nbe.Engine}
    {d1 d2 b1 b2 i : U32} {σ1 σ2 : CEnv} {v v1 v' v1' val1 : nbe.V} {dx dy : CVal}
    {r : core.result.Result Bool nbe.Fail} {qS rest : Cursor pureSignature}
    {body : MBody pureSignature (Fin 150) In Out BinderTrial}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hApply : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpec W (fun en x y => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (en, x, y)))
    (hBodyType : ∀ q, AllReplies (LegalReply cl own) q →
      BodyTypeSpec W (fun en lam v => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.body_type.index) q (en, lam, v)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasLoopSpec W (fun v v1 en i =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) q (v, v1, en, i)))
    (hqS : AllReplies (LegalReply cl own) qS)
    (hp3 : EnginePost W G2 Δ e2 e3 G3) (hp4 : EnginePost W G3 Δ e3 e4 G4)
    (hp14 : EnginePost W G Δ en e4 G4)
    (hvR : ReadsVal (EngineRd en) v (.lam d1 σ1 b1)) (hv1R : ReadsVal (EngineRd en) v1 (.lam d2 σ2 b2))
    (haxB : (CVal.lam d1 σ1 b1).Below en.d.val) (hayB : (CVal.lam d2 σ2 b2).Below en.d.val)
    (hvA : (G.handles.val v).Allows Δ) (hv1A : (G.handles.val v1).Allows Δ)
    (hdxR4 : ReadsVal (EngineRd e4) val1 dx) (hGval1_4 : G4.handles.val val1 = G2.handles.val val1)
    (hdxUs : UsableBy (G.handles.val v) (G2.handles.val val1))
    (hdxSc : ScopedBy (CVal.lam d1 σ1 b1).Below dx) (hdySc : ScopedBy (CVal.lam d2 σ2 b2).Below dy)
    (hdxEv : Evidence W G2.locals (G.handles.val v) (.dom (.lam d1 σ1 b1) dx))
    (hdyEv : Evidence W G3.locals (G.handles.val v1) (.dom (.lam d2 σ2 b2) dy))
    (hdomConv : ConversionEvidence W G4.locals ((G.handles.val v).join (G.handles.val v1)) dx dy)
    (h_after_s : body.evalWith cc body.entry qS = ok ((r, v', v1', en'), rest))
    (bodyEq : body = applyLambdaBodies e4 v v1 val1 i) :
    ∃ G', EnginePost W G Δ en { en' with d := en.d } G' ∧
      BinderComparisonPost W G' Δ { en' with d := en.d } ((G.handles.val v).join (G.handles.val v1))
        (.lam d1 σ1 b1) (.lam d2 σ2 b2) r := by
  rw [bodyEq] at h_after_s
  unfold applyLambdaBodies at h_after_s
  let oJoin := (G.handles.val v).join (G.handles.val v1)
  obtain ⟨hoJoinA, huV, -⟩ := LocalOrigin.join_allows_refines hvA hv1A
  obtain ⟨⟨v2, e5⟩, hfr, h2⟩ := bind_lift_ok h_after_s
  obtain ⟨G5, hp5, hv2R5, hG5v2⟩ := Inv.of_fresh hp14.inv hdxR4 hfr
  have hp15 := hp14.trans hp5
  obtain ⟨i3, hi3, h2⟩ := bind_lift_ok h2
  have hi3Val : i3.val = en.d.val + 1 :=
    hp14.sameD ▸ next_fresh_depth_be hfr hi3 hp5.sameD
  let e5d : nbe.Engine := { e5 with d := i3 }
  have hinv5d : Inv W G5 Δ e5d := Inv.withD hp5.inv i3
  have hvR5d : ReadsVal (EngineRd e5d) v (.lam d1 σ1 b1) := hvR.mono hp15.ext
  have hv1R5d : ReadsVal (EngineRd e5d) v1 (.lam d2 σ2 b2) := hv1R.mono hp15.ext
  have hv2R5d : ReadsVal (EngineRd e5d) v2 (.rigidVar en.d.val dx) := by
    simpa [e5d, withD_rd, hp14.sameD] using hv2R5
  have hGv5 : G5.handles.val v = G.handles.val v := hp15.ghost.valOrigin hvR
  have hGv1_5 : G5.handles.val v1 = G.handles.val v1 := hp15.ghost.valOrigin hv1R
  have hv2Us : UsableBy oJoin (G5.handles.val v2) := by
    rw [hG5v2, hGval1_4]; exact hdxUs.trans huV
  have hle : en.d.val ≤ i3.val := hi3Val ▸ Nat.le_succ _
  have hdxB0 : dx.Below en.d.val := hdxSc en.d.val haxB
  have hdyB0 : dy.Below en.d.val := hdySc en.d.val hayB
  have hσ1B0 : σ1.Below en.d.val := by cases haxB; assumption
  have hσ2B0 : σ2.Below en.d.val := by cases hayB; assumption
  have haxB5d : (CVal.lam d1 σ1 b1).Below e5d.d.val := CVal.Below.mono hle haxB
  have hayB5d : (CVal.lam d2 σ2 b2).Below e5d.d.val := CVal.Below.mono hle hayB
  have hv2B5d : (CVal.rigidVar en.d.val dx).Below e5d.d.val :=
    .neutral (.rigid (show en.d.val < i3.val from hi3Val ▸ Nat.lt_succ_self _) (CVal.Below.mono hle hdxB0))
      (fun _ hm => by cases hm)
  obtain ⟨⟨r3, e6⟩, qA1, happ1, h2⟩ := bind_call_ok h2
  have hqA1 : AllReplies (LegalReply cl own) qA1 := by
    obtain ⟨u, cut⟩ := hpre _ _ _ _ _ happ1
    exact allReplies_suffix (cut ▸ hqS)
  obtain ⟨G6, hp6, happ1Post⟩ := hApply qS hqS hinv5d hvR5d hv2R5d
    haxB5d hv2B5d (hGv5.symm ▸ hvA) (hv2Us Δ hoJoinA) (atCursor_of happ1)
  cases r3 with
  | Err eErr =>
    obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
    exact ⟨G6, hp15.trans_withD hp6, failure_withD_be en.d happ1Post⟩
  | Ok val3 =>
    obtain ⟨bx, hbxR, hbxSc, hbxUs, hbxEv⟩ := happ1Post
    rw [hGv5] at hbxUs hbxEv
    have hv1R6 : ReadsVal (EngineRd e6) v1 (.lam d2 σ2 b2) := hv1R5d.mono hp6.ext
    have hv2R6 : ReadsVal (EngineRd e6) v2 (.rigidVar en.d.val dx) := hv2R5d.mono hp6.ext
    have hGv1_6 : G6.handles.val v1 = G.handles.val v1 :=
      (hp6.ghost.valOrigin hv1R5d).trans hGv1_5
    have hGv2_6 : G6.handles.val v2 = G5.handles.val v2 := hp6.ghost.valOrigin hv2R5d
    obtain ⟨⟨r4, e7⟩, qA2, happ2, h2⟩ := bind_call_ok h2
    have hqA2 : AllReplies (LegalReply cl own) qA2 := by
      obtain ⟨u, cut⟩ := hpre _ _ _ _ _ happ2
      exact allReplies_suffix (cut ▸ hqA1)
    obtain ⟨G7, hp7, happ2Post⟩ := hApply qA1 hqA1 hp6.inv hv1R6 hv2R6
      (hp6.sameD.symm ▸ hayB5d) (hp6.sameD.symm ▸ hv2B5d)
      (hGv1_6.symm ▸ hv1A) (hGv2_6.symm ▸ hv2Us Δ hoJoinA) (atCursor_of happ2)
    have hp67 := hp6.trans hp7
    cases r4 with
    | Err eErr =>
      obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
      exact ⟨G7, hp15.trans_withD hp67, failure_withD_be en.d happ2Post⟩
    | Ok val4 =>
      obtain ⟨by', hbyR, hbySc, hbyUs, hbyEv⟩ := happ2Post
      exact compareLambdaBodies_postP (G := G) (en := en) (en' := en') (depth := i3)
        (v := v) (v1 := v1) (v2 := v2) (val3 := val3) (val4 := val4) (v' := v') (v1' := v1')
        (d1 := d1) (d2 := d2) (b1 := b1) (b2 := b2) (σ1 := σ1) (σ2 := σ2)
        (i := i) (qA2 := qA2) (r := r) hpre hConv hBodyType hConvTypes hLoop hqA2
        hp3 hp4 hp5 hp15 hp6 hp7 hvR5d hv1R5d hv2R5d hGv5 hGv1_5 hvA hv1A hv2Us
        hσ1B0 hσ2B0 hdxB0 hdyB0 haxB5d hayB5d hv2B5d hdxEv hdyEv hdomConv
        hbxR hbyR hbxSc hbySc hbxUs (hGv1_6 ▸ hGv2_6 ▸ hbyUs) hbxEv (hGv1_6 ▸ hGv2_6 ▸ hbyEv) h2
        (by unfold compareLambdaBodiesBody compareLambdaBodyTypes; rfl)

/-! #### 5. `conv_lambdas.closure.call_mut_loop` -/

private noncomputable abbrev convLambdasLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member

/-- `conv_lambdas_loop_step` over the twin's pure member. -/
theorem conv_lambdas_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hSameClosureSrc : ∀ {G Δ} q en a b, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en a b).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en a b).entry q = ok (v, mid) →
        nbe.Engine.same_closure en a b = ok v)
    (hLamDom : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hApply : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpec W (fun en f x =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (en, f, x)))
    (hBodyType : ∀ q, AllReplies (LegalReply cl own) q →
      BodyTypeSpec W (fun en lam v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.body_type.index) q (en, lam, v)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasLoopSpec W (fun v v1 en i =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) q (v, v1, en, i))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasLoopSpec W (fun v v1 en i =>
        atCursor (fun arg => (convLambdasLoopMember arg).evalWith cc (convLambdasLoopMember arg).entry) q (v, v1, en, i)) := by
  unfold ConvLambdasLoopSpec
  intro q hleg G Δ v v1 v' v1' en en' i ax ay r hinv hvR hv1R hlamX hlamY haxB hayB hvA hv1A h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convLambdasLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member.eq_body] at h
  dsimp only at h
  obtain ⟨d1, σ1, b1, rfl⟩ : ∃ d1 σ1 b1, ax = .lam d1 σ1 b1 := by
    cases ax <;> simp [IsLam] at hlamX; exact ⟨_, _, _, rfl⟩
  obtain ⟨d2, σ2, b2, rfl⟩ : ∃ d2 σ2 b2, ay = .lam d2 σ2 b2 := by
    cases ay <;> simp [IsLam] at hlamY; exact ⟨_, _, _, rfl⟩
  obtain ⟨b, hb, h⟩ := bind_lift_ok h
  cases b with
  | true =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    have hvv1 : v = v1 := (v_eq_iff_be hb).mp rfl
    subst hvv1
    have hEq := Reads.functional hvR hv1R
    cases hEq
    exact ⟨G, (EnginePost.refl hinv).withD_self, fun _ _ _ _ => .inl .convRefl⟩
  | false =>
    obtain ⟨⟨rSc, e1⟩, qSc, hscB, h2⟩ := bind_body_ok h
    have hqSc : AllReplies (LegalReply cl own) qSc := by
      obtain ⟨u, cut⟩ := body_prefix _ _ hscB
      exact allReplies_suffix (cut ▸ hleg)
    have hsc := hSameClosureSrc q en v v1 hinv hleg _ _ hscB
    obtain ⟨hpSc, hokSc, hfiSc, hscSound⟩ := Inv.of_same_closure hinv hvR hv1R hsc
    cases rSc with
    | Err eSc =>
      obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
      exact ⟨G, hpSc.withD_self, failure_withD_be en.d (hfiSc eSc rfl)⟩
    | Ok bSc =>
      have he1Eq := hokSc bSc rfl
      subst e1
      cases bSc with
      | true =>
        obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
        have hSame : SameClosure W (.lam d1 σ1 b1) (.lam d2 σ2 b2) := hscSound rfl
        exact ⟨G, (EnginePost.refl hinv).withD_self, fun _ _ _ _ => .inl (.convCong (.congClosure hSame))⟩
      | false =>
        obtain ⟨i1, _, h2⟩ := bind_lift_ok h2
        obtain ⟨i2, _, h2⟩ := bind_lift_ok h2
        dsimp only at h2
        by_cases hdl : i2 ≥ en.depth_limit
        · replace h2 := (evalWith_dite_pos hdl).symm.trans h2
          obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
          obtain ⟨⟨_, e2f⟩, hfd, h2'⟩ := bind_eq_ok h2'
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
          exact ⟨G, (EnginePost.of_fail_depth_limit hinv hfd).withD_self,
            FailureIn.of_rd_failure (en := en') (u := ()) (u' := ()) rfl rfl
        (FailureIn.of_plain (fail_depth_limit_plain hfd))⟩
        · replace h2 := (evalWith_dite_neg hdl).symm.trans h2
          obtain ⟨⟨r1, e2⟩, q1, hld1, h2⟩ := bind_call_ok h2
          have hq1 : AllReplies (LegalReply cl own) q1 := by
            obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hld1
            exact allReplies_suffix (cut ▸ hqSc)
          obtain ⟨G2, hp2, hld1Post⟩ := hLamDom qSc hqSc hinv hvR (.inl ⟨d1, σ1, b1, rfl⟩) haxB hvA (atCursor_of hld1)
          cases r1 with
          | Err eErr =>
            obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
            exact ⟨G2, hp2.withD_self, failure_withD_be en.d hld1Post⟩
          | Ok val1 =>
            obtain ⟨dx, hdxR, hdxSc, hdxUs, hdxEv⟩ := hld1Post
            have hv1R2 : ReadsVal (EngineRd e2) v1 (.lam d2 σ2 b2) := hv1R.mono hp2.ext
            have hGv1_2 : G2.handles.val v1 = G.handles.val v1 := hp2.ghost.valOrigin hv1R
            obtain ⟨⟨r2, e3⟩, q2, hld2, h2⟩ := bind_call_ok h2
            have hq2 : AllReplies (LegalReply cl own) q2 := by
              obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hld2
              exact allReplies_suffix (cut ▸ hq1)
            obtain ⟨G3, hp3, hld2Post⟩ := hLamDom q1 hq1 hp2.inv hv1R2 (.inl ⟨d2, σ2, b2, rfl⟩)
              (hp2.sameD.symm ▸ hayB) (hGv1_2.symm ▸ hv1A) (atCursor_of hld2)
            have hp23 := hp2.trans hp3
            cases r2 with
            | Err eErr =>
              obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h2
              obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
              exact ⟨G3, hp23.withD_self, failure_withD_be en.d hld2Post⟩
            | Ok val2 =>
              obtain ⟨dy, hdyR, hdySc, hdyUs, hdyEv⟩ := hld2Post
              rw [hGv1_2] at hdyUs hdyEv
              obtain ⟨bNe, hbNe, h2⟩ := bind_lift_ok h2
              obtain ⟨s, qS, hs, h_after_s⟩ := MBody.evalWith_bind_ok h2
              let oJoin := (G.handles.val v).join (G.handles.val v1)
              obtain ⟨hoJoinA, huV, huV1⟩ := LocalOrigin.join_allows_refines hvA hv1A
              have hdxR3 : ReadsVal (EngineRd e3) val1 dx := hdxR.mono hp3.ext
              have hGval1_3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hdxR
              have useX : UsableBy oJoin (G3.handles.val val1) := hGval1_3.symm ▸ hdxUs.trans huV
              have hsSpec := compareBinderDomains_post (v := v) (v' := v1) hpre hConv hq2 hp3.inv hdxR3 hdyR
                (hp23.sameD.symm ▸ hdxSc en.d.val haxB) (hp23.sameD.symm ▸ hdySc en.d.val hayB)
                hoJoinA useX (hdyUs.trans huV1) hbNe hs (by unfold compareBinderDomainsBody; rfl)
              obtain ⟨hqS, hsSpec1, hsSpec2⟩ := hsSpec
              cases s with
              | inr t =>
                rcases t with ⟨r', v'1, v'2, e4⟩
                obtain ⟨G4, hp4, hfalse, hferr⟩ := hsSpec2 r' v'1 v'2 e4 rfl
                obtain ⟨h2', _⟩ := MBody.evalWith_lift_ok h_after_s
                obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2')
                refine ⟨G4, (hp23.trans hp4).withD_self, ?_⟩
                cases r' with
                | Err _ => exact failure_withD_be en.d (hferr _ rfl)
                | Ok b' => intro hb'; exact absurd (hfalse b' rfl) (by rw [hb']; decide)
              | inl e4 =>
                obtain ⟨G4, hp4, hdomConv⟩ := hsSpec1 e4 rfl
                have hp14 := hp23.trans hp4
                have hdxR4 : ReadsVal (EngineRd e4) val1 dx := hdxR3.mono hp4.ext
                have hGval1_4 : G4.handles.val val1 = G2.handles.val val1 :=
                  (hp4.ghost.valOrigin hdxR3).trans hGval1_3
                exact applyLambdaBodies_postP (i := i) hpre hConv hApply hBodyType hConvTypes hLoop hqS
                  hp3 hp4 hp14 hvR hv1R haxB hayB hvA hv1A hdxR4 hGval1_4 hdxUs hdxSc hdySc hdxEv hdyEv
                  hdomConv h_after_s (by unfold applyLambdaBodies; rfl)

/-! #### 6. `conv_lambdas.closure.call_mut` -/

private noncomputable abbrev convLambdasClosureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member

/-- `conv_lambdas_closure_step` over the twin's pure member. -/
theorem conv_lambdas_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasLoopSpec W (fun v v1 en i =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) q (v, v1, en, i))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasClosureSpec W (fun c arg =>
        atCursor (fun p => (convLambdasClosureMember p).evalWith cc (convLambdasClosureMember p).entry) q (c, arg)) := by
  unfold ConvLambdasClosureSpec
  intro q hleg G Δ v v1 en i ax ay r c' b0 b1 b2 hinv hvR hv1R hlamX hlamY haxB hayB hvA hv1A h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convLambdasClosureMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨r1, v2, v3, e1⟩, _, hloop, h⟩ := bind_call_ok h
  obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
  refine ⟨fun _ => rfl, ?_⟩
  exact hLoop q hleg hinv hvR hv1R hlamX hlamY haxB hayB hvA hv1A (atCursor_of hloop)

/-! #### 7. `conv_lambdas` -/

private noncomputable abbrev convLambdasMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.member

/-- `conv_lambdas_step` over the twin's pure member. -/
theorem conv_lambdas_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hClos : ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasClosureSpec W (fun c arg =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) q (c, arg))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvLambdasSpec W (fun en x y =>
        atCursor (fun arg => (convLambdasMember arg).evalWith cc (convLambdasMember arg).entry) q (en, x, y)) := by
  unfold ConvLambdasSpec
  intro q hleg G Δ en en' x y ax ay r hinv hxR hyR hlamX hlamY haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convLambdasMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨res, c', _, _, b2⟩, _, hcall, h⟩ := bind_call_ok h
  obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
  obtain ⟨hb2, G', hp', hpost⟩ := hClos q hleg hinv hxR hyR hlamX hlamY haxB hayB hxA hyA (atCursor_of hcall)
  have heq : (b2 c').2.2.1 = c'.2.2.1 := hb2 c'
  rw [heq]
  exact ⟨G', hp', hpost⟩

/-! #### 8. `conv_eta.closure.call_once` -/

private noncomputable abbrev convEtaClosureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.member

/-- `conv_eta_closure_step` over the twin's pure member. -/
theorem conv_eta_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hApply : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpec W (fun en f x =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (en, f, x)))
    (hBodyType : ∀ q, AllReplies (LegalReply cl own) q →
      BodyTypeSpec W (fun en lam v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.body_type.index) q (en, lam, v)))
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvEtaClosureSpec W (fun c arg =>
        atCursor (fun p => (convEtaClosureMember p).evalWith cc (convEtaClosureMember p).entry) q (c, arg)) := by
  unfold ConvEtaClosureSpec
  intro q hleg G Δ lam other xv en en' d b σ ch args vx o r
    hinv hlamR hothR hxvR hlamB hothB hxvB hoA hlamUs hothUs hxvUs h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convEtaClosureMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨r0, e1⟩, q1, happ1, h⟩ := bind_call_ok h
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, cut⟩ := hpre _ _ _ _ _ happ1
    exact allReplies_suffix (cut ▸ hleg)
  obtain ⟨G1, hp1, happ1Post⟩ := hApply q hleg hinv hlamR hxvR hlamB hxvB (hlamUs Δ hoA) (hxvUs Δ hoA) (atCursor_of happ1)
  cases r0 with
  | Err eErr =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G1, hp1, happ1Post⟩
  | Ok blV =>
    obtain ⟨bl, hblR, hblSc, hblUs, hblEv⟩ := happ1Post
    have hothR1 : ReadsVal (EngineRd e1) other (.neutral ch args) := hothR.mono hp1.ext
    have hxvR1 : ReadsVal (EngineRd e1) xv vx := hxvR.mono hp1.ext
    have hG1oth : G1.handles.val other = G.handles.val other := hp1.ghost.valOrigin hothR
    have hG1xv : G1.handles.val xv = G.handles.val xv := hp1.ghost.valOrigin hxvR
    obtain ⟨⟨r1, e2⟩, q2, happ2, h⟩ := bind_call_ok h
    have hq2 : AllReplies (LegalReply cl own) q2 := by
      obtain ⟨u, cut⟩ := hpre _ _ _ _ _ happ2
      exact allReplies_suffix (cut ▸ hq1)
    obtain ⟨G2, hp2, happ2Post⟩ := hApply q1 hq1 hp1.inv hothR1 hxvR1
      (hp1.sameD.symm ▸ hothB) (hp1.sameD.symm ▸ hxvB)
      (hG1oth.symm ▸ hothUs Δ hoA) (hG1xv.symm ▸ hxvUs Δ hoA) (atCursor_of happ2)
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err eErr =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G2, hp12, happ2Post⟩
    | Ok boV =>
      obtain ⟨bo, hboR, hboSc, hboUs, hboEv⟩ := happ2Post
      rw [hG1oth, hG1xv] at hboUs hboEv
      have hlamR2 : ReadsVal (EngineRd e2) lam (.lam d σ b) := hlamR.mono hp12.ext
      have hxvR2 : ReadsVal (EngineRd e2) xv vx := hxvR.mono hp12.ext
      have hG2lam : G2.handles.val lam = G.handles.val lam := hp12.ghost.valOrigin hlamR
      have hG2xv : G2.handles.val xv = G.handles.val xv := hp12.ghost.valOrigin hxvR
      obtain ⟨⟨r2, e3⟩, q3, hbt, h⟩ := bind_call_ok h
      have hq3 : AllReplies (LegalReply cl own) q3 := by
        obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hbt
        exact allReplies_suffix (cut ▸ hq2)
      obtain ⟨G3, hp3, hbtPost⟩ := hBodyType q2 hq2 hp2.inv hlamR2 hxvR2
        (hp12.sameD.symm ▸ hlamB) (hp12.sameD.symm ▸ hxvB)
        (hG2lam.symm ▸ hlamUs Δ hoA) (hG2xv.symm ▸ hxvUs Δ hoA) (atCursor_of hbt)
      have hp13 := hp12.trans hp3
      cases r2 with
      | Err eErr =>
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G3, hp13, hbtPost⟩
      | Ok tlV =>
        obtain ⟨tl, htlR, htlSc, htlUs, htlEv⟩ := hbtPost
        rw [hG2lam, hG2xv] at htlUs htlEv
        have hboR3 : ReadsVal (EngineRd e3) boV bo := hboR.mono hp3.ext
        have hG3bo : G3.handles.val boV = G2.handles.val boV := hp3.ghost.valOrigin hboR
        have hboUsO : UsableBy o (G3.handles.val boV) := by
          rw [hG3bo]; intro Δ' hal'
          exact hboUs Δ' (LocalOrigin.join_allows_refines (hothUs Δ' hal') (hxvUs Δ' hal')).1
        obtain ⟨⟨r3, e4⟩, q4, hchk, h⟩ := bind_call_ok h
        have hq4 : AllReplies (LegalReply cl own) q4 := by
          obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hchk
          exact allReplies_suffix (cut ▸ hq3)
        obtain ⟨G4, hp4, hchkPost⟩ := hCheckedType q3 hq3 hp3.inv hboR3
          (hp13.sameD.symm ▸ hboSc en.d.val ⟨hothB, hxvB⟩) (hboUsO Δ hoA) (atCursor_of hchk)
        have hp14 := hp13.trans hp4
        cases r3 with
        | Err eErr =>
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G4, hp14, hchkPost⟩
        | Ok tbV =>
          obtain ⟨tb, htbR, htbSc, htbUs, htbEv⟩ := hchkPost
          have htlR4 : ReadsVal (EngineRd e4) tlV tl := htlR.mono hp4.ext
          have hG4tl : G4.handles.val tlV = G3.handles.val tlV := hp4.ghost.valOrigin htlR
          have htlUsO : UsableBy o (G4.handles.val tlV) := by
            rw [hG4tl]; intro Δ' hal'
            exact htlUs Δ' (LocalOrigin.join_allows_refines (hlamUs Δ' hal') (hxvUs Δ' hal')).1
          have htbUsO : UsableBy o (G4.handles.val tbV) := htbUs.trans hboUsO
          obtain ⟨⟨r4, e5⟩, q5, hct, h⟩ := bind_call_ok h
          have hq5 : AllReplies (LegalReply cl own) q5 := by
            obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hct
            exact allReplies_suffix (cut ▸ hq4)
          obtain ⟨G5, hp5, hctPost⟩ := hConvTypes q4 hq4 hp4.inv htlR4 htbR
            (hp14.sameD.symm ▸ htlSc en.d.val ⟨hlamB, hxvB⟩)
            (hp14.sameD.symm ▸ htbSc en.d.val (hboSc en.d.val ⟨hothB, hxvB⟩))
            (htlUsO Δ hoA) (htbUsO Δ hoA) (atCursor_of hct)
          have hp15 := hp14.trans hp5
          cases r4 with
          | Err eErr =>
            obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
            exact ⟨G5, hp15, hctPost⟩
          | Ok b4 =>
            cases b4 with
            | false =>
              obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
              exact ⟨G5, hp15, fun hc => by cases hc⟩
            | true =>
              have htyConv := hctPost rfl
              have hp25 := hp2.trans (hp3.trans (hp4.trans hp5))
              have hp35 := hp3.trans (hp4.trans hp5)
              have hblR5 : ReadsVal (EngineRd e5) blV bl := hblR.mono hp25.ext
              have hboR5 : ReadsVal (EngineRd e5) boV bo := hboR.mono hp35.ext
              have hG5bl : G5.handles.val blV = G1.handles.val blV := hp25.ghost.valOrigin hblR
              have hG5bo : G5.handles.val boV = G2.handles.val boV := hp35.ghost.valOrigin hboR
              have hblUsO : UsableBy o (G5.handles.val blV) := by
                rw [hG5bl]; intro Δ' hal'
                exact hblUs Δ' (LocalOrigin.join_allows_refines (hlamUs Δ' hal') (hxvUs Δ' hal')).1
              have hboUsO5 : UsableBy o (G5.handles.val boV) := by
                rw [hG5bo]; intro Δ' hal'
                exact hboUs Δ' (LocalOrigin.join_allows_refines (hothUs Δ' hal') (hxvUs Δ' hal')).1
              obtain ⟨G6, hp6, hconvPost⟩ := hConv q5 hq5 hp5.inv hblR5 hboR5
                (hp15.sameD.symm ▸ hblSc en.d.val ⟨hlamB, hxvB⟩)
                (hp15.sameD.symm ▸ hboSc en.d.val ⟨hothB, hxvB⟩)
                (hblUsO Δ hoA) (hboUsO5 Δ hoA) (atCursor_of (MBody.evalWith_call_ok h))
              refine ⟨G6, hp15.trans hp6, ?_⟩
              cases r with
              | Err _ => exact hconvPost
              | Ok bRes =>
                intro hbRes
                have hblEv6 : Evidence W G6.locals o (.apply (.lam d σ b) vx bl) := fun Δ' hcur hal' =>
                  (Evidence.mono_locals (LocalTable.Grows.trans hp25.ghost.locals hp6.ghost.locals) hblEv) Δ' hcur
                    (LocalOrigin.join_allows_refines (hlamUs Δ' hal') (hxvUs Δ' hal')).1
                have hboEv6 : Evidence W G6.locals o (.apply (.neutral ch args) vx bo) := fun Δ' hcur hal' =>
                  (Evidence.mono_locals (LocalTable.Grows.trans hp35.ghost.locals hp6.ghost.locals) hboEv) Δ' hcur
                    (LocalOrigin.join_allows_refines (hothUs Δ' hal') (hxvUs Δ' hal')).1
                have htlEv6 : ScopedEvidence W G6 o Δ.scope (.infer .full (σ.push vx) b tl) :=
                  scoped_evidence_mono_be
                    (LocalTable.Grows.trans hp4.ghost.locals (LocalTable.Grows.trans hp5.ghost.locals hp6.ghost.locals))
                    (fun s info h => hp6.ghost.scopes s info (hp5.ghost.scopes s info (hp4.ghost.scopes s info h)))
                    (fun Δ' hal' => (LocalOrigin.join_allows_refines (hlamUs Δ' hal') (hxvUs Δ' hal')).1) htlEv
                have htbEv6 : ScopedEvidence W G6 o Δ.scope (.vtype .full bo tb) :=
                  scoped_evidence_mono_be (LocalTable.Grows.trans hp5.ghost.locals hp6.ghost.locals)
                    (fun s info h => hp6.ghost.scopes s info (hp5.ghost.scopes s info h)) hboUsO htbEv
                have htyConv6 : ConversionEvidence W G6.locals o tl tb := fun Δ' hcur hal' =>
                  conv_ev_mono_be hp6.ghost.locals htyConv Δ' hcur
                    (LocalOrigin.join_allows_refines (htlUsO Δ' hal') (htbUsO Δ' hal')).1
                have hbodyConv6 : ConversionEvidence W G6.locals o bl bo := fun Δ' hcur hal' =>
                  hconvPost hbRes Δ' hcur (LocalOrigin.join_allows_refines (hblUsO Δ' hal') (hboUsO5 Δ' hal')).1
                exact ⟨bl, bo, tl, tb, hblEv6, hboEv6, htlEv6, htbEv6, htyConv6, hbodyConv6⟩

/-! #### 9. `conv_eta` -/

private noncomputable abbrev convEtaMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.member

/-- `conv_eta_step` over the twin's pure member. -/
theorem conv_eta_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hValType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hLamDom : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hClos : ∀ q, AllReplies (LegalReply cl own) q →
      ConvEtaClosureSpec W (fun c arg =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index) q (c, arg))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvEtaSpec W (fun en lam other =>
        atCursor (fun arg => (convEtaMember arg).evalWith cc (convEtaMember arg).entry) q (en, lam, other)) := by
  unfold ConvEtaSpec
  intro q hleg G Δ en en' lam other d b σ ch args r hinv hlamR hothR hlamB hothB hlamA hothA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convEtaMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨r0, e1⟩, q1, hvt, h⟩ := bind_call_ok h
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hvt
    exact allReplies_suffix (cut ▸ hleg)
  obtain ⟨G1, hp1, hvtPost⟩ := hValType q hleg hinv hothR hothB hothA (atCursor_of hvt)
  cases r0 with
  | Err eErr =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok tv =>
    obtain ⟨t, htR, htSc, htUs, htEv⟩ := hvtPost
    obtain ⟨⟨r1, e2⟩, q2, hwh, h⟩ := bind_call_ok h
    have hq2 : AllReplies (LegalReply cl own) q2 := by
      obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hwh
      exact allReplies_suffix (cut ▸ hq1)
    obtain ⟨G2, hp2, hwhPost⟩ := hWhnf q1 hq1 hp1.inv htR
      (hp1.sameD.symm ▸ htSc en.d.val hothB) (htUs Δ hothA) (atCursor_of hwh)
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err eErr =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G2, hp12, (by receipt)⟩
    | Ok pv =>
      obtain ⟨P, hPR, hPSc, hPUs, hPEv⟩ := hwhPost
      have hPUsOth : UsableBy (G.handles.val other) (G2.handles.val pv) := hPUs.trans htUs
      obtain ⟨vw2, hvw2, h⟩ := bind_lift_ok h
      obtain ⟨bPi, hbPi, h⟩ := bind_lift_ok h
      cases bPi with
      | false =>
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G2, hp12, fun hc => by cases hc⟩
      | true =>
        have hIsPiP : IsPi P := (view_is_pi_spec hvw2 hPR hbPi).mp rfl
        have hlamR2 : ReadsVal (EngineRd e2) lam (.lam d σ b) := hlamR.mono hp12.ext
        have hG2lam : G2.handles.val lam = G.handles.val lam := hp12.ghost.valOrigin hlamR
        obtain ⟨⟨r2, e3⟩, q3, hld1, h⟩ := bind_call_ok h
        have hq3 : AllReplies (LegalReply cl own) q3 := by
          obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hld1
          exact allReplies_suffix (cut ▸ hq2)
        obtain ⟨G3, hp3, hld1Post⟩ := hLamDom q2 hq2 hp2.inv hlamR2 (.inl ⟨d, σ, b, rfl⟩)
          (hp12.sameD.symm ▸ hlamB) (hG2lam.symm ▸ hlamA) (atCursor_of hld1)
        have hp13 := hp12.trans hp3
        cases r2 with
        | Err eErr =>
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G3, hp13, (by receipt)⟩
        | Ok dlV =>
          obtain ⟨dl, hdlR, hdlSc, hdlUs, hdlEv⟩ := hld1Post
          rw [hG2lam] at hdlUs hdlEv
          have hPR3 : ReadsVal (EngineRd e3) pv P := hPR.mono hp3.ext
          have hG3pv : G3.handles.val pv = G2.handles.val pv := hp3.ghost.valOrigin hPR
          have hPB0 : P.Below en.d.val := hPSc en.d.val (htSc en.d.val hothB)
          obtain ⟨⟨r3, e4⟩, q4, hld2, h⟩ := bind_call_ok h
          have hq4 : AllReplies (LegalReply cl own) q4 := by
            obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hld2
            exact allReplies_suffix (cut ▸ hq3)
          obtain ⟨G4, hp4, hld2Post⟩ := hLamDom q3 hq3 hp3.inv hPR3 (.inr hIsPiP)
            (hp13.sameD.symm ▸ hPB0) (hG3pv.symm ▸ hPUsOth Δ hothA) (atCursor_of hld2)
          have hp14 := hp13.trans hp4
          cases r3 with
          | Err eErr =>
            obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
            exact ⟨G4, hp14, (by receipt)⟩
          | Ok dtV =>
            obtain ⟨dt, hdtR, hdtSc, hdtUs, hdtEv⟩ := hld2Post
            rw [hG3pv] at hdtUs hdtEv
            have hdlR4 : ReadsVal (EngineRd e4) dlV dl := hdlR.mono hp4.ext
            have hG4dl : G4.handles.val dlV = G3.handles.val dlV := hp4.ghost.valOrigin hdlR
            have hdlB0 : dl.Below en.d.val := hdlSc en.d.val hlamB
            have hdtB0 : dt.Below en.d.val := hdtSc en.d.val hPB0
            obtain ⟨⟨r4, e5⟩, q5, hcvD, h⟩ := bind_call_ok h
            have hq5 : AllReplies (LegalReply cl own) q5 := by
              obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hcvD
              exact allReplies_suffix (cut ▸ hq4)
            obtain ⟨G5, hp5, hcvDPost⟩ := hConv q4 hq4 hp4.inv hdlR4 hdtR
              (hp14.sameD.symm ▸ hdlB0) (hp14.sameD.symm ▸ hdtB0)
              (hG4dl.symm ▸ hdlUs Δ hlamA) ((hdtUs.trans hPUsOth) Δ hothA) (atCursor_of hcvD)
            have hp15 := hp14.trans hp5
            cases r4 with
            | Err eErr =>
              obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
              exact ⟨G5, hp15, (by receipt)⟩
            | Ok b4 =>
              cases b4 with
              | false =>
                obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                exact ⟨G5, hp15, fun hc => by cases hc⟩
              | true =>
                have hdomConv := hcvDPost rfl
                have hdlR5 : ReadsVal (EngineRd e5) dlV dl := hdlR4.mono hp5.ext
                have hdomV : ValAt G5 Δ (EngineRd e5) e5.d dlV :=
                  ⟨dl, hdlR5, by rw [hp15.sameD]; exact hdlB0,
                    by rw [(hp5.ghost.valOrigin hdlR4).trans hG4dl]; exact hdlUs Δ hlamA⟩
                dsimp only at h
                replace h := (evalWith_dite_pos (rfl : true = true)).symm.trans h
                obtain ⟨G6, e6, xv, d1, r0, e7, _, hp6, hxvR6, hG6xv, hd1Val, hinv6d, hcall, hunderPost⟩ :=
                  under_evalWith_spec (cc := cc)
                    (call := fun e d xv => MBody.call (I := Fin 150) (In := In) (Out := Out)
                      Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index
                      ((lam, other), { e with d := d }, xv))
                    hp5.inv hdlR5 h
                have hp16 := hp15.trans hp6
                let oJoin := (G.handles.val lam).join (G.handles.val other)
                obtain ⟨hoJoinA, huLam, huOth⟩ := LocalOrigin.join_allows_refines hlamA hothA
                have hle : en.d.val ≤ d1.val := by rw [hd1Val, hp15.sameD]; omega
                have hxvR6' : ReadsVal (EngineRd { e6 with d := d1 }) xv (.rigidVar en.d.val dl) := by
                  simpa [withD_rd, hp15.sameD] using hxvR6
                have hxvB6 : (CVal.rigidVar en.d.val dl).Below d1.val :=
                  .neutral (.rigid (by rw [hd1Val, hp15.sameD]; omega) (CVal.Below.mono hle hdlB0))
                    (fun _ hm => by cases hm)
                have hG6lam : G6.handles.val lam = G.handles.val lam := hp16.ghost.valOrigin hlamR
                have hG6oth : G6.handles.val other = G.handles.val other := hp16.ghost.valOrigin hothR
                have hG5dl : G5.handles.val dlV = G3.handles.val dlV :=
                  (hp5.ghost.valOrigin hdlR4).trans hG4dl
                have hxvUsO : UsableBy oJoin (G6.handles.val xv) := by
                  rw [hG6xv, hG5dl]; exact hdlUs.trans huLam
                obtain ⟨G7, hp7, hcallPost⟩ := hClos q5 hq5 hinv6d
                  (hlamR.mono hp16.ext) (hothR.mono hp16.ext) hxvR6'
                  (CVal.Below.mono hle hlamB) (CVal.Below.mono hle hothB) hxvB6
                  hoJoinA (hG6lam.symm ▸ huLam) (hG6oth.symm ▸ huOth) hxvUsO (atCursor_of (MBody.evalWith_call_ok hcall))
                obtain ⟨hpUnder, _, hrEq⟩ := hunderPost G7 hp7
                refine ⟨G7, hp15.trans hpUnder, ?_⟩
                cases r0 with
                | Err _ =>
                  obtain ⟨e, rfl, hbf⟩ := hrEq
                  have hdom7 : ValAt G7 Δ (EngineRd e7) e5.d dlV := by
                    have h6 := ValAt.post hp6 hdomV
                    rw [hp6.sameD] at h6
                    exact ValAt.mono hp7.ext hp7.ghost h6
                  exact binder_failure_failureIn (en := { e7 with d := e5.d }) (u0 := ())
                    (FailureIn.of_rd_failure (en := e7) (u := ()) (u' := ()) rfl rfl hcallPost) hdom7 hbf
                | Ok bRes =>
                  subst hrEq
                  intro hbRes Δ' hcur hal'
                  obtain ⟨bl, bo, tl, tb, hblEv, hboEv, htlEv, htbEv, htyConv, hbodyConv⟩ := hcallPost hbRes
                  have hG5to7 : LocalTable.Grows G5.locals G7.locals :=
                    LocalTable.Grows.trans hp6.ghost.locals hp7.ghost.locals
                  have hG2to7 : LocalTable.Grows G2.locals G7.locals :=
                    LocalTable.Grows.trans hp3.ghost.locals
                      (LocalTable.Grows.trans hp4.ghost.locals (LocalTable.Grows.trans hp5.ghost.locals hG5to7))
                  have hvt' := (Evidence.mono_locals (LocalTable.Grows.trans hp2.ghost.locals hG2to7) htEv) Δ' hcur (huOth Δ' hal')
                  have hwh' := (Evidence.mono_locals hG2to7 hPEv) Δ' hcur (htUs Δ' (huOth Δ' hal'))
                  have hdl' := (Evidence.mono_locals
                    (LocalTable.Grows.trans hp4.ghost.locals (LocalTable.Grows.trans hp5.ghost.locals hG5to7)) hdlEv)
                    Δ' hcur (huLam Δ' hal')
                  have hdt' := (Evidence.mono_locals (LocalTable.Grows.trans hp5.ghost.locals hG5to7) hdtEv)
                    Δ' hcur (hPUsOth Δ' (huOth Δ' hal'))
                  have hdomC' := conv_ev_mono_be hG5to7 hdomConv Δ' hcur
                    (LocalOrigin.join_allows_refines
                      (hG4dl.symm ▸ hdlUs Δ' (huLam Δ' hal'))
                      ((hdtUs.trans hPUsOth) Δ' (huOth Δ' hal'))).1
                  have hbl' := hblEv Δ' hcur hal'
                  have hbo' := hboEv Δ' hcur hal'
                  obtain ⟨info1, hinfo1, hder1⟩ := htlEv
                  obtain ⟨info2, hinfo2, hder2⟩ := htbEv
                  have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
                  subst hinfoEq
                  have htl' : Derives W (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_)
                      (.infer .full (σ.push (.rigidVar en.d.val dl)) b tl) :=
                    hder1 (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_) hcur rfl rfl rfl rfl
                      (origin_allows_rescope hal')
                  have htb' : Derives W (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_)
                      (.vtype .full bo tb) :=
                    hder2 (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_) hcur rfl rfl rfl rfl
                      (origin_allows_rescope hal')
                  have htyC' := htyConv Δ' hcur hal'
                  have hbodyC' := hbodyConv Δ' hcur hal'
                  have hσB0 : σ.Below en.d.val := by cases hlamB; assumption
                  rcases hdomC' with hD | hD <;> rcases htyC' with hT | hT <;> rcases hbodyC' with hB | hB
                  · exact .inl (.convEta (dirD := true) (dirT := true) (dirB := true)
                      hvt' hwh' hIsPiP hdl' hdt' (fun _ => hD) (fun hc => by cases hc)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun _ => hT) (fun hc => by cases hc) (fun _ => hB) (fun hc => by cases hc))
                  · exact .inl (.convEta (dirD := true) (dirT := true) (dirB := false)
                      hvt' hwh' hIsPiP hdl' hdt' (fun _ => hD) (fun hc => by cases hc)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun _ => hT) (fun hc => by cases hc) (fun hc => by cases hc) (fun _ => hB))
                  · exact .inl (.convEta (dirD := true) (dirT := false) (dirB := true)
                      hvt' hwh' hIsPiP hdl' hdt' (fun _ => hD) (fun hc => by cases hc)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun hc => by cases hc) (fun _ => hT) (fun _ => hB) (fun hc => by cases hc))
                  · exact .inl (.convEta (dirD := true) (dirT := false) (dirB := false)
                      hvt' hwh' hIsPiP hdl' hdt' (fun _ => hD) (fun hc => by cases hc)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun hc => by cases hc) (fun _ => hT) (fun hc => by cases hc) (fun _ => hB))
                  · exact .inl (.convEta (dirD := false) (dirT := true) (dirB := true)
                      hvt' hwh' hIsPiP hdl' hdt' (fun hc => by cases hc) (fun _ => hD)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun _ => hT) (fun hc => by cases hc) (fun _ => hB) (fun hc => by cases hc))
                  · exact .inl (.convEta (dirD := false) (dirT := true) (dirB := false)
                      hvt' hwh' hIsPiP hdl' hdt' (fun hc => by cases hc) (fun _ => hD)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun _ => hT) (fun hc => by cases hc) (fun hc => by cases hc) (fun _ => hB))
                  · exact .inl (.convEta (dirD := false) (dirT := false) (dirB := true)
                      hvt' hwh' hIsPiP hdl' hdt' (fun hc => by cases hc) (fun _ => hD)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun hc => by cases hc) (fun _ => hT) (fun _ => hB) (fun hc => by cases hc))
                  · exact .inl (.convEta (dirD := false) (dirT := false) (dirB := false)
                      hvt' hwh' hIsPiP hdl' hdt' (fun hc => by cases hc) (fun _ => hD)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun hc => by cases hc) (fun _ => hT) (fun hc => by cases hc) (fun _ => hB))

/-! #### 10. `conv_structure_fields_loop` -/

private noncomputable abbrev convStructureFieldsLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_fields_loop.member

/-- `conv_structure_fields_loop_step` over the twin's pure member. -/
theorem conv_structure_fields_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hProject : ∀ q, AllReplies (LegalReply cl own) q →
      ProjectSpec W (fun en v i n =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.project.index) q (en, v, i, n)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (en, x, y)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStructureFieldsLoopSpec W (fun iter en x ind p s =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_fields_loop.index) q (iter, en, x, ind, p, s))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvStructureFieldsLoopSpec W (fun iter en x ind p s =>
        atCursor (fun arg => (convStructureFieldsLoopMember arg).evalWith cc (convStructureFieldsLoopMember arg).entry) q (iter, en, x, ind, p, s)) := by
  unfold ConvStructureFieldsLoopSpec
  intro q hleg G Δ iter en x induct params start ax yVs yargs o out
    hinv hxR haxB hle hF32 hLen hYArgs hforY hargsB hoA hxUs hyUs h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convStructureFieldsLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_fields_loop.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨opt, iter1⟩, hnext, h⟩ := bind_lift_ok h
  rcases range_next_usize_be hnext with ⟨rfl, hge⟩ | ⟨rfl, hStartLt, hStart1, hEnd1⟩
  · obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h'
    refine ⟨fun en' hc => ?_, fun _ _ _ _ hc => by cases hc⟩
    cases hc
    have hEq : params.val + iter.start.val = yargs.length := by omega
    refine ⟨G, EnginePost.refl hinv, fun _ _ _ => ?_⟩
    rw [hEq, List.drop_length]
    exact .etaConvFieldsNil
  · obtain ⟨iU32, hiU32, h⟩ := bind_lift_ok h
    have hiU32Val : iU32.val = iter.start.val := by
      simp only [lift] at hiU32; cases Result.ok_injective hiU32
      exact u32_cast_usize_val_be (by omega)
    obtain ⟨⟨r0, e1'⟩, q1, hproj, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hproj
      exact allReplies_suffix (cut ▸ hleg)
    obtain ⟨G1, hp1, hprojPost⟩ := hProject q hleg hinv hxR haxB (hxUs Δ hoA) (atCursor_of hproj)
    cases r0 with
    | Err eErr =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective h'
      exact ⟨(fun _ hc => by cases hc), fun _ _ _ _ hc => by
        cases hc; exact ⟨G1, hp1, (fun _ hok => by cases hok), (fun _ hf => by cases hf; receipt)⟩⟩
    | Ok pv =>
      obtain ⟨p, hpR, hpSc, hpUs, hpEv⟩ := hprojPost
      rw [hiU32Val] at hpEv
      obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
      obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
      obtain ⟨fieldV, hfieldIdx, h⟩ := bind_lift_ok h
      have hIdx0 : en.s.spine_args.val[start.val + params.val + iter.start.val]? =
          yVs[params.val + iter.start.val]? := hYArgs iter.start.val hStartLt
      have hltY : params.val + iter.start.val < yargs.length := by omega
      have hltYVs : params.val + iter.start.val < yVs.length := by rw [hforY.length_eq]; exact hltY
      have endFit : start.val + params.val + iter.start.val ≤ Usize.max := by
        have entry := hIdx0.trans (List.getElem?_eq_getElem hltYVs)
        exact (Nat.le_of_lt (List.getElem?_eq_some_iff.mp entry).1).trans en.s.spine_args.slice.property
      have hi1Val : i1.val = start.val + params.val := by
        rw [← Result.ok_injective hi1]
        exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega)
      have hi2Val : i2.val = start.val + params.val + iter.start.val := by
        rw [← Result.ok_injective hi2,
          Leap.Refinement.Models.usize_wrapping_add_val _ _ (by rwa [hi1Val]), hi1Val]
      have hIdx1 : e1'.s.spine_args.val[i2.val]? = some fieldV := vec_index_usize_be hfieldIdx
      obtain ⟨a, haGet⟩ : ∃ a, yargs[params.val + iter.start.val]? = some a :=
        ⟨yargs[params.val + iter.start.val]'hltY, List.getElem?_eq_getElem hltY⟩
      obtain ⟨fv0, hfv0Get⟩ : ∃ fv0, yVs[params.val + iter.start.val]? = some fv0 :=
        ⟨yVs[params.val + iter.start.val]'hltYVs, List.getElem?_eq_getElem hltYVs⟩
      have hfvEq : fv0 = fieldV := by
        rw [hfv0Get] at hIdx0
        have h1 := hp1.ext.spine_args _ _ hIdx0
        rw [← hi2Val] at h1
        exact Option.some.inj (h1.symm.trans hIdx1)
      subst hfvEq
      have hfvR0 : ReadsVal (EngineRd en) fv0 a := List.Forall₂.getElem? hforY hfv0Get haGet
      have hfvR1 : ReadsVal (EngineRd e1') fv0 a := hfvR0.mono hp1.ext
      have hG1fv : G1.handles.val fv0 = G.handles.val fv0 := hp1.ghost.valOrigin hfvR0
      have hfvMem : fv0 ∈ yVs := List.mem_of_getElem? hfv0Get
      have haMem : a ∈ yargs := List.mem_of_getElem? haGet
      obtain ⟨⟨r1, en2⟩, q2, hconv, h⟩ := bind_call_ok h
      have hq2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hconv
        exact allReplies_suffix (cut ▸ hq1)
      obtain ⟨G2, hp2, hconvPost⟩ := hConv q1 hq1 hp1.inv hpR hfvR1
        (hp1.sameD.symm ▸ hpSc en.d.val haxB)
        (hp1.sameD.symm ▸ hargsB a haMem)
        ((hpUs.trans hxUs) Δ hoA) (hG1fv.symm ▸ (hyUs fv0 hfvMem) Δ hoA) (atCursor_of hconv)
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err eErr =>
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        cases Result.ok_injective h'
        exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ hc => by
          cases hc; exact ⟨G2, hp12, (fun _ hok => by cases hok), (fun _ hf => by cases hf; receipt)⟩)⟩
      | Ok b1 =>
        cases b1 with
        | false =>
          replace h := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans h
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          cases Result.ok_injective h'
          exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ hc => by
            cases hc; exact ⟨G2, hp12, (fun _ hok => by cases hok; rfl), (fun _ hf => by cases hf)⟩)⟩
        | true =>
          replace h := (evalWith_dite_pos (rfl : true = true)).symm.trans h
          have hconvEv2 : ConversionEvidence W G2.locals o p a := fun Δ' hcur hal' =>
            hconvPost rfl Δ' hcur
              (LocalOrigin.join_allows_refines
                ((hpUs.trans hxUs) Δ' hal') (hG1fv.symm ▸ hyUs fv0 hfvMem Δ' hal')).1
          have hpEv2 : Evidence W G2.locals o (.project ax induct iter.start.val p) :=
            fun Δ' hcur hal' => (Evidence.mono_locals hp2.ghost.locals hpEv) Δ' hcur (hxUs Δ' hal')
          have hYArgs2 : ∀ j < iter1.«end».val,
              en2.s.spine_args.val[start.val + params.val + j]? = yVs[params.val + j]? := by
            intro j hj
            have hj' : j < iter.«end».val := by rw [hEnd1] at hj; exact hj
            have hlt : params.val + j < yVs.length := by rw [hforY.length_eq]; omega
            obtain ⟨u, hu⟩ : ∃ u, yVs[params.val + j]? = some u :=
              ⟨yVs[params.val + j]'hlt, List.getElem?_eq_getElem hlt⟩
            have h0 := hYArgs j hj'
            rw [hu] at h0 ⊢
            exact hp12.ext.spine_args _ _ h0
          have hforY2 : List.Forall₂ (ReadsVal (EngineRd en2)) yVs yargs :=
            hforY.imp (fun _ _ hr => hr.mono hp12.ext)
          have hG2x : G2.handles.val x = G.handles.val x := hp12.ghost.valOrigin hxR
          have hyUs2 : ∀ u ∈ yVs, UsableBy o (G2.handles.val u) := fun u hu => by
            obtain ⟨_, hru⟩ := forall₂_mem_reads_be hforY hu
            rw [hp12.ghost.valOrigin hru]; exact hyUs u hu
          have hrec := hLoop q2 hq2 hp12.inv (hxR.mono hp12.ext)
            (hp12.sameD.symm ▸ haxB) (by rw [hStart1, hEnd1]; omega) (by rw [hEnd1]; exact hF32)
            (by rw [hEnd1]; exact hLen) hYArgs2 hforY2
            (fun a' ha' => hp12.sameD.symm ▸ hargsB a' ha') hoA (hG2x.symm ▸ hxUs) hyUs2 (atCursor_of (MBody.evalWith_call_ok h))
          refine ⟨fun en' hout => ?_, fun r' en' it' bk hout => ?_⟩
          · obtain ⟨G3, hp3, hrestEv⟩ := hrec.1 en' hout
            refine ⟨G3, hp12.trans hp3, fun Δ' hcur hal' => ?_⟩
            have hdrop : yargs.drop (params.val + iter.start.val) =
                a :: yargs.drop (params.val + (iter.start.val + 1)) := by
              have hcons := List.drop_eq_getElem_cons hltY
              have haEl : yargs[params.val + iter.start.val]'hltY = a :=
                Option.some.inj ((List.getElem?_eq_getElem hltY).symm.trans haGet)
              rw [hcons, haEl, Nat.add_assoc]
            rw [hdrop]
            have hp3' := (Evidence.mono_locals hp3.ghost.locals hpEv2) Δ' hcur hal'
            have hconv3' := conv_ev_mono_be hp3.ghost.locals hconvEv2 Δ' hcur hal'
            have hrest' := hrestEv Δ' hcur hal'
            rw [hStart1] at hrest'
            rcases hconv3' with hC | hC
            · exact .etaConvFieldsCons (dir := true) hp3' (fun _ => hC) (fun hc => by cases hc) hrest'
            · exact .etaConvFieldsCons (dir := false) hp3' (fun hc => by cases hc) (fun _ => hC) hrest'
          · obtain ⟨G3, hp3, hfalse⟩ := hrec.2 r' en' it' bk hout
            exact ⟨G3, hp12.trans hp3, hfalse⟩

/-! #### 11. `conv_structure_fields` -/

private noncomputable abbrev convStructureFieldsMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_fields.member

/-- `conv_structure_fields_step` over the twin's pure member. -/
theorem conv_structure_fields_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStructureFieldsLoopSpec W (fun iter en x ind p s =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_fields_loop.index) q (iter, en, x, ind, p, s))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvStructureFieldsSpec W (fun en x y ind p f =>
        atCursor (fun arg => (convStructureFieldsMember arg).evalWith cc (convStructureFieldsMember arg).entry) q
          (en, x, y, ind, p, f)) := by
  unfold ConvStructureFieldsSpec
  intro q hleg G Δ en en' x y induct params fields ax ay o r hinv hxR hyR haxB hayB hoA hxUs hyUs h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convStructureFieldsMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_fields.member.eq_body] at h
  dsimp only at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
  have hslotY := view_val_slot hvw hv1
  cases v1 with
  | Neutral hd sp =>
    obtain ⟨hY, yargs, rfl⟩ : ∃ hY yargs, ay = .neutral hY yargs := by
      cases hyR with
      | neutral _ _ _ => exact ⟨_, _, rfl⟩
      | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
        rw [hslotY] at hsv; cases hsv
    obtain ⟨yVs, hyH, hforY, hyUsE, hyBel⟩ := neu_spine_info_be hinv hslotY hyR
    obtain ⟨vw2, hvw2, h⟩ := bind_lift_ok h
    have hvw2Eq : vw2 = vw := Result.ok_injective (hvw2.symm.trans hvw)
    subst vw2
    obtain ⟨iLen, hiLen, h⟩ := bind_lift_ok h
    obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
    obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
    by_cases hneI : (i1 != i2) = true
    · replace h := (evalWith_dite_pos hneI).symm.trans h
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    · replace h := (evalWith_dite_neg hneI).symm.trans h
      have hEqU : i1 = i2 := by
        by_contra hne
        exact hneI (bne_iff_ne.mpr hne)
      have hiLenVal : iLen.val = yVs.length := view_spine_len_spec hvw hyH hiLen
      have hi1Val : i1.val = iLen.val := by
        simp only [lift] at hi1; cases Result.ok_injective hi1; exact usize_cast_u32_val_be iLen
      have hi2Val : i2.val = params.val + fields.val := add_arity_val hi2
      have hYargsLen : yargs.length = params.val + fields.val := by
        rw [← hforY.length_eq, ← hiLenVal, ← hi1Val, hEqU, hi2Val]
      have hF32 : fields.val ≤ 2 ^ 32 := by
        have hlt32 : iLen.val < 2 ^ 32 := iLen.bv.isLt
        have hEqV : i1.val = i2.val := congrArg UScalar.val hEqU
        omega
      obtain ⟨i3, hi3, h⟩ := bind_lift_ok h
      obtain ⟨spRec, hspIdx, h⟩ := bind_lift_ok h
      obtain ⟨startU, hstartU, h⟩ := bind_lift_ok h
      obtain ⟨s1, _, hs1, h_after_s1⟩ := bind_call_ok h
      have hspGet : en.s.spines.val[sp.val]? = some spRec := by
        have hi3V : i3.val = sp.val := by
          simp only [lift] at hi3; cases Result.ok_injective hi3; exact usize_cast_u32_val_be sp
        rw [← hi3V]; exact vec_index_usize_be hspIdx
      obtain ⟨hyVsLen, hyArgsGet⟩ := spine_handles_get_be hspGet hyH
      have hstartVal : startU.val = spRec.start.val := by
        simp only [lift] at hstartU; cases Result.ok_injective hstartU
        exact usize_cast_u32_val_be spRec.start
      have hyUs1 : ∀ u ∈ yVs, UsableBy o (G.handles.val u) := fun u hu => (hyUsE u hu).trans hyUs
      have hYArgs : ∀ j < fields.val,
          en.s.spine_args.val[startU.val + params.val + j]? = yVs[params.val + j]? := by
        intro j hj
        have hspLen : spRec.len.val = params.val + fields.val := by
          rw [← hyVsLen, hforY.length_eq, hYargsLen]
        rw [hstartVal, Nat.add_assoc]
        exact hyArgsGet (params.val + j) (by omega)
      have hloop := hLoop q hleg hinv hxR haxB (Nat.zero_le _) hF32 hYargsLen.symm
        hYArgs hforY (fun a ha => hyBel en.d.val hayB a ha) hoA hxUs hyUs1 (atCursor_of hs1)
      cases s1 with
      | inr p =>
        rcases p with ⟨r', en'', it, bk⟩
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        obtain ⟨G4, hp4, hfalse, hferr⟩ := hloop.2 r' en'' it bk rfl
        refine ⟨G4, hp4, ?_⟩
        cases r' with
        | Err _ => exact hferr _ rfl
        | Ok b' => intro hb'; exact absurd (hfalse b' rfl) (by rw [hb']; decide)
      | inl en'' =>
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h_after_s1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        obtain ⟨G4, hp4, hfieldsEv⟩ := hloop.1 en'' rfl
        exact ⟨G4, hp4, fun _ => ⟨hY, yargs, rfl, hYargsLen, by simpa using hfieldsEv⟩⟩
  | _ =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

/-! #### 12. `conv_structure_eta.closure.call_mut_loop` -/

private noncomputable abbrev convStructureEtaLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member

/-- `conv_structure_eta_loop_step` over the twin's pure member. -/
theorem conv_structure_eta_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hFields : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStructureFieldsSpec W (fun en x y ind p f =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_fields.index) q (en, x, y, ind, p, f)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hLamDom : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hApply : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpec W (fun en f a => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (en, f, a)))
    (hInst : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun en p x =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (en, p, x)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStructureEtaLoopSpec W (fun it en s ind p f x y t =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) q (it, en, s, ind, p, f, x, y, t))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvStructureEtaLoopSpec W (fun it en s ind p f x y t =>
        atCursor (fun arg => (convStructureEtaLoopMember arg).evalWith cc (convStructureEtaLoopMember arg).entry) q
          (it, en, s, ind, p, f, x, y, t)) := by
  unfold ConvStructureEtaLoopSpec
  intro q hleg G Δ iter en en' saved induct params fields x y t ax vt c cus ys cd o r
    hinv hxR hyR htR haxB hayB hvtB hcd hkind hnonrec hoA hxUs hyUs htUs h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convStructureEtaLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨opt, iter1⟩, hnext, h⟩ := bind_lift_ok h
  rcases range_next_usize_be hnext with ⟨rfl, hge⟩ | ⟨rfl, hStartLt, _, _⟩
  · obtain ⟨G1, hp1, hpost⟩ := hFields q hleg hinv hxR hyR haxB hayB hoA hxUs hyUs (atCursor_of_call_be h)
    refine ⟨G1, hp1.withD_self, ?_⟩
    cases r with
    | Err _ => exact failure_withD_be en.d hpost
    | Ok b =>
      intro hb
      obtain ⟨hY, yargs, hEq, hLen, hEv⟩ := hpost hb
      cases hEq
      exact ⟨fun Δ' hcur hal' => .etaConvUnderDone hcd hkind hnonrec hLen (hEv Δ' hcur hal'),
        fun _ => ⟨hLen, hEv⟩⟩
  · obtain ⟨i4, _, h⟩ := bind_lift_ok h
    obtain ⟨i5, _, h⟩ := bind_lift_ok h
    by_cases hdl : i5 ≥ en.depth_limit
    · replace h := (evalWith_dite_pos hdl).symm.trans h
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨⟨_, e2f⟩, hfd, h'⟩ := bind_eq_ok h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G, (EnginePost.of_fail_depth_limit hinv hfd).withD_self,
        FailureIn.of_rd_failure (en := e2f) (u := ()) (u' := ()) rfl rfl
          (FailureIn.of_plain (fail_depth_limit_plain hfd))⟩
    · replace h := (evalWith_dite_neg hdl).symm.trans h
      obtain ⟨⟨r1, e1⟩, q1, hwh, h⟩ := bind_call_ok h
      have hq1 : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hwh
        exact allReplies_suffix (cut ▸ hleg)
      obtain ⟨G1, hp1, hwhPost⟩ := hWhnf q hleg hinv htR hvtB (htUs Δ hoA) (atCursor_of hwh)
      cases r1 with
      | Err _ =>
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G1, hp1.withD_self, failure_withD_be en.d hwhPost⟩
      | Ok tP =>
        obtain ⟨P, hPR, hPSc, hPUs, hPEv⟩ := hwhPost
        have hPB : P.Below en.d.val := hPSc en.d.val hvtB
        obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
        obtain ⟨bPi, hbPi, h⟩ := bind_lift_ok h
        cases bPi with
        | false =>
          replace h := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans h
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G1, hp1.withD_self, fun hc => by cases hc⟩
        | true =>
          replace h := (evalWith_dite_pos (rfl : true = true)).symm.trans h
          have hpiP : IsPi P := (view_is_pi_spec hvw hPR hbPi).mp rfl
          have htUsP : UsableBy o (G1.handles.val tP) := hPUs.trans htUs
          obtain ⟨⟨r2, e2⟩, q2, hld, h⟩ := bind_call_ok h
          have hq2 : AllReplies (LegalReply cl own) q2 := by
            obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hld
            exact allReplies_suffix (cut ▸ hq1)
          obtain ⟨G2, hp2, hldPost⟩ := hLamDom q1 hq1 hp1.inv hPR (.inr hpiP)
            (by rw [hp1.sameD]; exact hPB) (htUsP Δ hoA) (atCursor_of hld)
          have hp12 := hp1.trans hp2
          cases r2 with
          | Err _ =>
            obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
            exact ⟨G2, hp12.withD_self, failure_withD_be en.d hldPost⟩
          | Ok dV =>
            obtain ⟨D, hDR, hDSc, hDUs, hDEv⟩ := hldPost
            have hDB : D.Below en.d.val := hDSc en.d.val hPB
            have hDUs' : UsableBy o (G2.handles.val dV) := hDUs.trans htUsP
            obtain ⟨⟨v1, e3⟩, hfr, h⟩ := bind_lift_ok h
            obtain ⟨G3, hp3, hv1R, hG3v1⟩ := Inv.of_fresh hp2.inv hDR hfr
            obtain ⟨i6, hi6, h⟩ := bind_lift_ok h
            have hp13 := hp12.trans hp3
            have hi6Val : i6.val = en.d.val + 1 := by
              have h0 := next_fresh_depth_be hfr hi6 hp3.sameD
              rw [hp12.sameD] at h0; exact h0
            have hle : en.d.val ≤ i6.val := by omega
            have hinv4 : Inv W G3 Δ { e3 with d := i6 } := Inv.withD hp3.inv i6
            have hv1R4 : ReadsVal (EngineRd { e3 with d := i6 }) v1 (.rigidVar en.d.val D) := by
              rw [withD_rd]; rw [hp12.sameD] at hv1R; exact hv1R
            have hrvB : (CVal.rigidVar en.d.val D).Below i6.val :=
              .neutral (.rigid (by omega) (CVal.Below.mono hle hDB)) (fun _ hm => by cases hm)
            have hv1Us : UsableBy o (G3.handles.val v1) := by rw [hG3v1]; exact hDUs'
            have hxR4 : ReadsVal (EngineRd { e3 with d := i6 }) x ax := hxR.mono hp13.ext
            have hyR4 : ReadsVal (EngineRd { e3 with d := i6 }) y (.neutral (.const c cus .Constructor) ys) :=
              hyR.mono hp13.ext
            have hG3x : G3.handles.val x = G.handles.val x := hp13.ghost.valOrigin hxR
            have hG3y : G3.handles.val y = G.handles.val y := hp13.ghost.valOrigin hyR
            have hxUs3 : UsableBy o (G3.handles.val x) := by rw [hG3x]; exact hxUs
            have hyUs3 : UsableBy o (G3.handles.val y) := by rw [hG3y]; exact hyUs
            obtain ⟨⟨r3, e4⟩, q3, hap1, h⟩ := bind_call_ok h
            have hq3 : AllReplies (LegalReply cl own) q3 := by
              obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hap1
              exact allReplies_suffix (cut ▸ hq2)
            obtain ⟨G4, hp4, hap1Post⟩ := hApply q2 hq2 hinv4 hxR4 hv1R4 (CVal.Below.mono hle haxB) hrvB
              (hxUs3 Δ hoA) (hv1Us Δ hoA) (atCursor_of hap1)
            cases r3 with
            | Err _ =>
              obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
              exact ⟨G4, hp13.trans_withD hp4, failure_withD_be en.d hap1Post⟩
            | Ok xV =>
              obtain ⟨ax', hx'R, hx'Sc, hx'Us, hx'Ev⟩ := hap1Post
              have hG4y : G4.handles.val y = G3.handles.val y := hp4.ghost.valOrigin hyR4
              have hG4v1 : G4.handles.val v1 = G3.handles.val v1 := hp4.ghost.valOrigin hv1R4
              obtain ⟨⟨r4, e5⟩, q4, hap2, h⟩ := bind_call_ok h
              have hq4 : AllReplies (LegalReply cl own) q4 := by
                obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hap2
                exact allReplies_suffix (cut ▸ hq3)
              obtain ⟨G5, hp5, hap2Post⟩ := hApply q3 hq3 hp4.inv (hyR4.mono hp4.ext) (hv1R4.mono hp4.ext)
                (by rw [hp4.sameD]; exact CVal.Below.mono hle hayB) (by rw [hp4.sameD]; exact hrvB)
                (by rw [hG4y]; exact hyUs3 Δ hoA) (by rw [hG4v1]; exact hv1Us Δ hoA) (atCursor_of hap2)
              have hp45 := hp4.trans hp5
              cases r4 with
              | Err _ =>
                obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                exact ⟨G5, hp13.trans_withD hp45, failure_withD_be en.d hap2Post⟩
              | Ok yV =>
                obtain ⟨ay', hy'R, hy'Sc, hy'Us, hy'Ev⟩ := hap2Post
                rw [hG4y, hG4v1] at hy'Us hy'Ev
                obtain ⟨_, hdY⟩ := Evidence.exists_derives_be hy'Ev (usable_join_be hyUs3 hv1Us Δ hoA)
                have hay' := apply_neutral_rigid_inv_be hdY
                subst hay'
                have hPR5 : ReadsVal (EngineRd e5) tP P :=
                  ((hPR.mono (hp2.trans hp3).ext).mono hp4.ext).mono hp5.ext
                have hv1R5 : ReadsVal (EngineRd e5) v1 (.rigidVar en.d.val D) := hv1R4.mono hp45.ext
                have hG5tP : G5.handles.val tP = G1.handles.val tP :=
                  ((hp45.ghost.valOrigin (hPR.mono (hp2.trans hp3).ext)).trans
                    ((hp2.trans hp3).ghost.valOrigin hPR))
                have hG5v1 : G5.handles.val v1 = G3.handles.val v1 := hp45.ghost.valOrigin hv1R4
                obtain ⟨⟨r5, e6⟩, q5, hins, h⟩ := bind_call_ok h
                have hq5 : AllReplies (LegalReply cl own) q5 := by
                  obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hins
                  exact allReplies_suffix (cut ▸ hq4)
                obtain ⟨G6, hp6, hinsPost⟩ := hInst q4 hq4 hp5.inv hPR5 hpiP hv1R5
                  (by rw [hp45.sameD]; exact CVal.Below.mono hle hPB) (by rw [hp45.sameD]; exact hrvB)
                  (by rw [hG5tP]; exact htUsP Δ hoA) (by rw [hG5v1]; exact hv1Us Δ hoA) (atCursor_of hins)
                have hp46 := hp45.trans hp6
                cases r5 with
                | Err _ =>
                  obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                  exact ⟨G6, hp13.trans_withD hp46, failure_withD_be en.d hinsPost⟩
                | Ok tV =>
                  obtain ⟨vt', ht'R, ht'Sc, ht'Us, ht'Ev⟩ := hinsPost
                  rw [hG5tP, hG5v1] at ht'Us ht'Ev
                  have he6d : e6.d.val = i6.val := by rw [hp46.sameD]
                  have hxV6 : ReadsVal (EngineRd e6) xV ax' := hx'R.mono (hp5.trans hp6).ext
                  have hyV6 : ReadsVal (EngineRd e6) yV
                      (.neutral (.const c cus .Constructor) (ys ++ [.rigidVar en.d.val D])) := hy'R.mono hp6.ext
                  have hG6xV : G6.handles.val xV = G4.handles.val xV := (hp5.trans hp6).ghost.valOrigin hx'R
                  have hG6yV : G6.handles.val yV = G5.handles.val yV := hp6.ghost.valOrigin hy'R
                  have hxVUs : UsableBy o (G6.handles.val xV) := by
                    rw [hG6xV]; exact hx'Us.trans (usable_join_be hxUs3 hv1Us)
                  have hyVUs : UsableBy o (G6.handles.val yV) := by
                    rw [hG6yV]; exact hy'Us.trans (usable_join_be hyUs3 hv1Us)
                  have htVUs : UsableBy o (G6.handles.val tV) := ht'Us.trans (usable_join_be htUsP hv1Us)
                  obtain ⟨G7, hp7, hrecPost⟩ := hLoop q5 hq5 hp6.inv hxV6 hyV6 ht'R
                    (by rw [he6d]; exact hx'Sc i6.val ⟨CVal.Below.mono hle haxB, hrvB⟩)
                    (by rw [he6d]; exact hy'Sc i6.val ⟨CVal.Below.mono hle hayB, hrvB⟩)
                    (by rw [he6d]; exact ht'Sc i6.val ⟨CVal.Below.mono hle hPB, hrvB⟩)
                    hcd hkind hnonrec hoA hxVUs hyVUs htVUs (atCursor_of_call_be h)
                  have hpAll : EnginePost W G Δ en { en' with d := en.d } G7 := by
                    have h1 := hp13.trans_withD (hp46.trans hp7)
                    simpa using h1
                  refine ⟨G7, hpAll, ?_⟩
                  cases r with
                  | Err _ => exact failure_withD_be en.d hrecPost
                  | Ok b =>
                    intro hb
                    obtain ⟨hrecEv, _⟩ := hrecPost hb
                    refine ⟨fun Δ' hcur hal' => ?_, fun hle' => absurd hle' (by omega)⟩
                    have hL17 : LocalTable.Grows G1.locals G7.locals :=
                      LocalTable.Grows.trans hp2.ghost.locals (LocalTable.Grows.trans hp3.ghost.locals
                        (LocalTable.Grows.trans hp4.ghost.locals (LocalTable.Grows.trans hp5.ghost.locals
                          (LocalTable.Grows.trans hp6.ghost.locals hp7.ghost.locals))))
                    have hL27 : LocalTable.Grows G2.locals G7.locals :=
                      LocalTable.Grows.trans hp3.ghost.locals (LocalTable.Grows.trans hp4.ghost.locals
                        (LocalTable.Grows.trans hp5.ghost.locals (LocalTable.Grows.trans hp6.ghost.locals
                          hp7.ghost.locals)))
                    have hL47 : LocalTable.Grows G4.locals G7.locals :=
                      LocalTable.Grows.trans hp5.ghost.locals (LocalTable.Grows.trans hp6.ghost.locals
                        hp7.ghost.locals)
                    have hL57 : LocalTable.Grows G5.locals G7.locals :=
                      LocalTable.Grows.trans hp6.ghost.locals hp7.ghost.locals
                    exact .etaConvUnderStep
                      ((Evidence.mono_locals hL17 hPEv) Δ' hcur (htUs Δ' hal')) hpiP
                      ((Evidence.mono_locals hL27 hDEv) Δ' hcur (htUsP Δ' hal'))
                      haxB hayB hvtB hPB hDB
                      ((Evidence.mono_locals hL47 hx'Ev) Δ' hcur (usable_join_be hxUs3 hv1Us Δ' hal'))
                      ((Evidence.mono_locals hL57 hy'Ev) Δ' hcur (usable_join_be hyUs3 hv1Us Δ' hal'))
                      ((Evidence.mono_locals hp7.ghost.locals ht'Ev) Δ' hcur (usable_join_be htUsP hv1Us Δ' hal'))
                      (hrecEv Δ' hcur hal')

/-! #### 13. `conv_structure_eta.closure.call_mut` -/

private noncomputable abbrev convStructureEtaClosureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member

/-- `conv_structure_eta_closure_step` over the twin's pure member. -/
theorem conv_structure_eta_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStructureEtaLoopSpec W (fun it en s ind p f x y t =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) q (it, en, s, ind, p, f, x, y, t))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvStructureEtaClosureSpec W (fun c arg =>
        atCursor (fun p => (convStructureEtaClosureMember p).evalWith cc (convStructureEtaClosureMember p).entry) q
          (c, arg)) := by
  unfold ConvStructureEtaClosureSpec
  intro q hleg G Δ x y t applied arity en saved induct params fields ax vt c cus ys cd o r c' bk
    hinv hxR hyR htR haxB hayB hvtB hcd hkind hnonrec hoA hxUs hyUs htUs h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convStructureEtaClosureMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨r1, e1⟩, _, hloop, h⟩ := bind_call_ok h
  obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
  exact ⟨fun _ => rfl,
    hLoop q hleg hinv hxR hyR htR haxB hayB hvtB hcd hkind hnonrec hoA hxUs hyUs htUs (atCursor_of hloop)⟩

/-! #### 14. `conv_structure_eta` -/

private noncomputable abbrev convStructureEtaMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.member

/-- `conv_structure_eta_step` over the twin's pure member. -/
theorem conv_structure_eta_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hDeclSrc : ∀ {G Δ} q en n, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (v, mid) →
        nbe.Engine.decl en n = ok v)
    (hNonrecSrc : ∀ {G Δ en} q vw ind, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure vw ind).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure vw ind).entry q = ok (v, mid) →
        nbe.View.nonrec_structure vw ind = ok v)
    (hValType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y)))
    (hClosure : ∀ q, AllReplies (LegalReply cl own) q →
      ConvStructureEtaClosureSpec W (fun c arg => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) q (c, arg))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (fun arg => (convStructureEtaMember arg).evalWith cc (convStructureEtaMember arg).entry) q (en, x, y)) := by
  unfold ConvTypesSpec
  intro q hleg G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convStructureEtaMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.member.eq_body] at h
  dsimp only at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
  have hslotY := view_val_slot hvw hv1
  cases v1 with
  | Neutral hd sp =>
    cases hd with
    | Const c lvls cls =>
      cases cls with
      | Constructor =>
        obtain ⟨vw1, hvw1, h⟩ := bind_lift_ok h
        have hvw1Eq : vw1 = vw := Result.ok_injective (hvw1.symm.trans hvw)
        subst vw1
        obtain ⟨bTy, hbTy, h⟩ := bind_lift_ok h
        cases bTy with
        | true =>
          exact comparison_false_post (EnginePost.refl hinv) (MBody.evalWith_lift_ok h).1
        | false =>
          have hNotTyX : ¬ IsTypeV ax := view_is_type_spec hvw hxR hbTy
          obtain ⟨⟨rDecl, enD⟩, qD, hrDeclB, h⟩ := bind_body_ok h
          have hqD : AllReplies (LegalReply cl own) qD := by
            obtain ⟨u, cut⟩ := body_prefix _ _ hrDeclB
            exact allReplies_suffix (cut ▸ hleg)
          have hrDecl := hDeclSrc q en c hinv hleg _ _ hrDeclB
          obtain ⟨hpD, hokD⟩ := hinv.of_decl hrDecl
          cases rDecl with
          | Err _ =>
            obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
            exact ⟨G, hpD, FailureIn.of_plain (engine_decl_err hrDecl)⟩
          | Ok declVal =>
            obtain ⟨henD, hgetDecl⟩ := hokD declVal rfl
            subst enD
            obtain ⟨cd, hcdW, _, _, hcdKind, _, _⟩ := hinv.world.decl vw c declVal hvw
              (by unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hgetDecl)
            dsimp only at h
            generalize hk : declVal.kind = kind at h
            cases kind with
            | Constructor induct params fields =>
              rw [hk] at hcdKind
              obtain ⟨arity, harity, h⟩ := bind_lift_ok h
              obtain ⟨vw2, hvw2, h⟩ := bind_lift_ok h
              have hvw2Eq : vw2 = vw := Result.ok_injective (hvw2.symm.trans hvw)
              subst vw2
              obtain ⟨iLen, hiLen, h⟩ := bind_lift_ok h
              obtain ⟨applied, happlied, h⟩ := bind_lift_ok h
              obtain ⟨vw3, hvw3, h⟩ := bind_lift_ok h
              have hvw3Eq : vw3 = vw := Result.ok_injective (hvw3.symm.trans hvw)
              subst vw3
              obtain ⟨bNr, qNr, hbNrB, h⟩ := bind_body_ok h
              have hqNr : AllReplies (LegalReply cl own) qNr := by
                obtain ⟨u, cut⟩ := body_prefix _ _ hbNrB
                exact allReplies_suffix (cut ▸ hqD)
              have hbNr := hNonrecSrc qD vw induct hinv hvw hqD _ _ hbNrB
              cases bNr with
              | false =>
                replace h := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans h
                exact comparison_false_post (EnginePost.refl hinv) (MBody.evalWith_lift_ok h).1
              | true =>
                replace h := (evalWith_dite_pos (rfl : true = true)).symm.trans h
                have hNonrec : NonrecStructure W induct := hinv.world.nonrecStructure vw induct hvw hbNr
                by_cases hgt : applied > arity
                · replace h := (evalWith_dite_pos hgt).symm.trans h
                  exact comparison_false_post (EnginePost.refl hinv) (MBody.evalWith_lift_ok h).1
                · replace h := (evalWith_dite_neg hgt).symm.trans h
                  obtain ⟨cus, yargs, rfl⟩ : ∃ cus yargs, ay = .neutral (.const c cus .Constructor) yargs := by
                    cases hyR with
                    | neutral hsv hhd _ =>
                      rw [hslotY] at hsv; cases hsv; cases hhd; exact ⟨_, _, rfl⟩
                    | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                      rw [hslotY] at hsv; cases hsv
                  obtain ⟨yVs, hyH, hforY, _, _⟩ := neu_spine_info_be hinv hslotY hyR
                  have hiLenVal : iLen.val = yVs.length := view_spine_len_spec hvw hyH hiLen
                  have happliedVal : applied.val = yargs.length := by
                    simp only [lift] at happlied; cases Result.ok_injective happlied
                    rw [usize_cast_u32_val_be iLen, hiLenVal]
                    exact hforY.length_eq
                  have harityVal : arity.val = params.val + fields.val := add_arity_val harity
                  have hleArity : applied.val ≤ arity.val :=
                    Nat.le_of_not_lt (fun hlt => hgt (by simpa [GT.gt, UScalar.lt_equiv] using hlt))
                  obtain ⟨⟨r1, e1⟩, q1, hvt1, h⟩ := bind_call_ok h
                  have hq1 : AllReplies (LegalReply cl own) q1 := by
                    obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hvt1
                    exact allReplies_suffix (cut ▸ hqNr)
                  obtain ⟨G1, hp1, hvt1Post⟩ := hValType qNr hqNr hinv hxR haxB hxA (atCursor_of hvt1)
                  cases r1 with
                  | Err _ =>
                    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                    exact ⟨G1, hp1, hvt1Post⟩
                  | Ok txV =>
                    obtain ⟨tx, htxR, htxSc, htxUs, htxEv⟩ := hvt1Post
                    have hyR1 : ReadsVal (EngineRd e1) y (.neutral (.const c cus .Constructor) yargs) :=
                      hyR.mono hp1.ext
                    have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
                    obtain ⟨⟨r2, e2⟩, q2, hvt2, h⟩ := bind_call_ok h
                    have hq2 : AllReplies (LegalReply cl own) q2 := by
                      obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hvt2
                      exact allReplies_suffix (cut ▸ hq1)
                    obtain ⟨G2, hp2, hvt2Post⟩ := hValType q1 hq1 hp1.inv hyR1
                      (hp1.sameD.symm ▸ hayB) (hG1y.symm ▸ hyA) (atCursor_of hvt2)
                    have hp12 := hp1.trans hp2
                    cases r2 with
                    | Err _ =>
                      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                      exact ⟨G2, hp12, hvt2Post⟩
                    | Ok tyV =>
                      obtain ⟨ty, htyR, htySc, htyUs, htyEv⟩ := hvt2Post
                      rw [hG1y] at htyUs htyEv
                      have htxR2 : ReadsVal (EngineRd e2) txV tx := htxR.mono hp2.ext
                      have hG2tx : G2.handles.val txV = G1.handles.val txV := hp2.ghost.valOrigin htxR
                      obtain ⟨⟨r3, e3⟩, q3, hct, h⟩ := bind_call_ok h
                      have hq3 : AllReplies (LegalReply cl own) q3 := by
                        obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hct
                        exact allReplies_suffix (cut ▸ hq2)
                      obtain ⟨G3, hp3, hctPost⟩ := hConvTypes q2 hq2 hp2.inv htxR2 htyR
                        (hp12.sameD.symm ▸ htxSc en.d.val haxB)
                        (hp12.sameD.symm ▸ htySc en.d.val hayB)
                        (hG2tx.symm ▸ htxUs Δ hxA) (htyUs Δ hyA) (atCursor_of hct)
                      have hp13 := hp12.trans hp3
                      cases r3 with
                      | Err _ =>
                        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                        exact ⟨G3, hp13, hctPost⟩
                      | Ok b3 =>
                        cases b3 with
                        | false =>
                          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                          exact ⟨G3, hp13, fun hc => by cases hc⟩
                        | true =>
                          have htyConv := hctPost rfl
                          let oJoin := (G.handles.val x).join (G.handles.val y)
                          obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
                          have hG3x : G3.handles.val x = G.handles.val x := hp13.ghost.valOrigin hxR
                          have hG3y : G3.handles.val y = G.handles.val y := hp13.ghost.valOrigin hyR
                          have hG3ty : G3.handles.val tyV = G2.handles.val tyV := hp3.ghost.valOrigin htyR
                          obtain ⟨⟨res, c2, bk⟩, _, hcall, h⟩ := bind_call_ok h
                          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                          obtain ⟨hbk, G4, hp4, hpost⟩ := hClosure q3 hq3 hp13.inv
                            (hxR.mono hp13.ext) (hyR.mono hp13.ext) (htyR.mono hp3.ext)
                            (hp13.sameD.symm ▸ haxB) (hp13.sameD.symm ▸ hayB)
                            (hp13.sameD.symm ▸ htySc en.d.val hayB)
                            hcdW hcdKind hNonrec hoJoinA (by rw [hG3x]; exact huX) (by rw [hG3y]; exact huY)
                            (by rw [hG3ty]; exact htyUs.trans huY) (atCursor_of hcall)
                          have heq : (bk c2).2.2.2.2.2.1 = c2.2.2.2.2.2.1 := hbk c2
                          rw [heq]
                          refine ⟨G4, hp13.trans hp4, ?_⟩
                          cases res with
                          | Err _ => exact hpost
                          | Ok bRes =>
                            intro hbRes Δ' hcur hal'
                            obtain ⟨hunderEv, hsatEv⟩ := hpost hbRes
                            have htx' := (Evidence.mono_locals
                              (LocalTable.Grows.trans hp2.ghost.locals (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals)) htxEv)
                              Δ' hcur (huX Δ' hal')
                            have hty' := (Evidence.mono_locals (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals) htyEv)
                              Δ' hcur (huY Δ' hal')
                            have htyC' := conv_ev_mono_be hp4.ghost.locals htyConv Δ' hcur
                              (LocalOrigin.join_allows_refines
                                (hG2tx.symm ▸ htxUs Δ' (huX Δ' hal'))
                                (htyUs Δ' (huY Δ' hal'))).1
                            by_cases hsat : arity.val ≤ applied.val
                            · obtain ⟨hYargsLen, hfieldsEv⟩ := hsatEv hsat
                              exact .inl (convStructureEta_finish hNotTyX hcdW hcdKind hNonrec hYargsLen
                                htx' hty' htyC' (hfieldsEv Δ' hcur hal'))
                            · have hlt : yargs.length < params.val + fields.val := by omega
                              exact .inl (convStructureEtaPartial_finish hNotTyX hcdW hcdKind hNonrec hlt
                                htx' hty' htyC' (hunderEv Δ' hcur hal'))
            | _ =>
              exact comparison_false_post (EnginePost.refl hinv) (MBody.evalWith_lift_ok h).1
      | _ =>
        exact comparison_false_post (EnginePost.refl hinv) (MBody.evalWith_lift_ok h).1
    | _ =>
      exact comparison_false_post (EnginePost.refl hinv) (MBody.evalWith_lift_ok h).1
  | _ =>
    exact comparison_false_post (EnginePost.refl hinv) (MBody.evalWith_lift_ok h).1

/-! #### 15. `conv_unit` -/

private noncomputable abbrev convUnitMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_unit.member

/-- `conv_unit_step` over the twin's pure member. -/
theorem conv_unit_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : Oracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hDeclSrc : ∀ {G Δ} q en n, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (v, mid) →
        nbe.Engine.decl en n = ok v)
    (hNonrecSrc : ∀ {G Δ en} q vw ind, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure vw ind).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure vw ind).entry q = ok (v, mid) →
        nbe.View.nonrec_structure vw ind = ok v)
    (hValType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, x, y))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (fun arg => (convUnitMember arg).evalWith cc (convUnitMember arg).entry) q (en, x, y)) := by
  unfold ConvTypesSpec
  intro q hleg G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convUnitMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_unit.member.eq_body] at h
  dsimp only at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨bX, hbX, h⟩ := bind_lift_ok h
  cases bX with
  | true =>
    exact comparison_false_post (EnginePost.refl hinv) (MBody.evalWith_lift_ok h).1
  | false =>
    have hNotTyX : ¬ IsTypeV ax := view_is_type_spec hvw hxR hbX
    obtain ⟨vw0, hvw0, h⟩ := bind_lift_ok h
    have hvw0Eq : vw0 = vw := Result.ok_injective (hvw0.symm.trans hvw)
    subst vw0
    obtain ⟨bY, hbY, h⟩ := bind_lift_ok h
    cases bY with
    | true =>
      exact comparison_false_post (EnginePost.refl hinv) (MBody.evalWith_lift_ok h).1
    | false =>
      have hNotTyY : ¬ IsTypeV ay := view_is_type_spec hvw hyR hbY
      obtain ⟨⟨r0, e1⟩, q1, hvt1, h⟩ := bind_call_ok h
      have hq1 : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hvt1
        exact allReplies_suffix (cut ▸ hleg)
      obtain ⟨G1, hp1, hvt1Post⟩ := hValType q hleg hinv hxR haxB hxA (atCursor_of hvt1)
      cases r0 with
      | Err _ =>
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        exact ⟨G1, hp1, hvt1Post⟩
      | Ok tV =>
        obtain ⟨t, htR, htSc, htUs, htEv⟩ := hvt1Post
        obtain ⟨⟨r1, e2⟩, q2, hwh, h⟩ := bind_call_ok h
        have hq2 : AllReplies (LegalReply cl own) q2 := by
          obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hwh
          exact allReplies_suffix (cut ▸ hq1)
        obtain ⟨G2, hp2, hwhPost⟩ := hWhnf q1 hq1 hp1.inv htR
          (hp1.sameD.symm ▸ htSc en.d.val haxB) (htUs Δ hxA) (atCursor_of hwh)
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err _ =>
          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G2, hp12, hwhPost⟩
        | Ok tWhV =>
          obtain ⟨tWh, htWhR, htWhSc, htWhUs, htWhEv⟩ := hwhPost
          have htWhUsX : UsableBy (G.handles.val x) (G2.handles.val tWhV) := htWhUs.trans htUs
          obtain ⟨vw2, hvw2, h⟩ := bind_lift_ok h
          obtain ⟨v2, hv2, h⟩ := bind_lift_ok h
          have hslotT := view_val_slot hvw2 hv2
          cases v2 with
          | Neutral hd sp =>
            cases hd with
            | Const ind lvls cls =>
              cases cls with
              | Inductive =>
                obtain ⟨vw2a, hvw2a, h⟩ := bind_lift_ok h
                have hvw2aEq : vw2a = vw2 := Result.ok_injective (hvw2a.symm.trans hvw2)
                subst vw2a
                obtain ⟨bNr, qNr, hbNrB, h⟩ := bind_body_ok h
                have hqNr : AllReplies (LegalReply cl own) qNr := by
                  obtain ⟨u, cut⟩ := body_prefix _ _ hbNrB
                  exact allReplies_suffix (cut ▸ hq2)
                have hbNr := hNonrecSrc q2 vw2 ind hp2.inv hvw2 hq2 _ _ hbNrB
                cases bNr with
                | false =>
                  exact comparison_false_post hp12 (MBody.evalWith_lift_ok h).1
                | true =>
                  have hNonrec : NonrecStructure W ind := hp2.inv.world.nonrecStructure vw2 ind hvw2 hbNr
                  obtain ⟨⟨rDeclI, enI⟩, qDI, hrDeclIB, h⟩ := bind_body_ok h
                  have hqDI : AllReplies (LegalReply cl own) qDI := by
                    obtain ⟨u, cut⟩ := body_prefix _ _ hrDeclIB
                    exact allReplies_suffix (cut ▸ hqNr)
                  have hrDeclI := hDeclSrc qNr e2 ind hp2.inv hqNr _ _ hrDeclIB
                  obtain ⟨hpI, hokI⟩ := hp2.inv.of_decl hrDeclI
                  cases rDeclI with
                  | Err _ =>
                    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                    exact ⟨G2, hp12.trans hpI, FailureIn.of_plain (engine_decl_err hrDeclI)⟩
                  | Ok declI =>
                    obtain ⟨henI, hgetDeclI⟩ := hokI declI rfl
                    subst enI
                    obtain ⟨di, hdiW, _, _, hdiKind, _, _⟩ := hp2.inv.world.decl vw2 ind declI hvw2
                      (by unfold nbe.View.decl; rw [(view_spec hvw2).2.2.2.2.1]; exact hgetDeclI)
                    dsimp only at h
                    cases hkI : declI.kind with
                    | Inductive params ni ctors rec refl nst all res idx =>
                      rw [hkI] at hdiKind h
                      obtain ⟨vw2b, hvw2b, h⟩ := bind_lift_ok h
                      have hvw2bEq : vw2b = vw2 := Result.ok_injective (hvw2b.symm.trans hvw2)
                      subst vw2b
                      obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
                      obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
                      by_cases hneP : (i2 != params) = true
                      · replace h := (evalWith_dite_pos hneP).symm.trans h
                        exact comparison_false_post hp12 (MBody.evalWith_lift_ok h).1
                      · replace h := (evalWith_dite_neg hneP).symm.trans h
                        have hEqU : i2 = params := by
                          by_contra hne
                          exact hneP (bne_iff_ne.mpr hne)
                        obtain ⟨is, targs, rfl⟩ : ∃ is targs, tWh = .neutral (.const ind is .Inductive) targs := by
                          cases htWhR with
                          | neutral hsv hhd _ =>
                            rw [hslotT] at hsv; cases hsv; cases hhd; exact ⟨_, _, rfl⟩
                          | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                            rw [hslotT] at hsv; cases hsv
                        obtain ⟨tVs, htH, hforT, _, _⟩ := neu_spine_info_be hp2.inv hslotT htWhR
                        have hi1Val : i1.val = tVs.length := view_spine_len_spec hvw2 htH hi1
                        have hi2Val : i2.val = i1.val := by
                          simp only [lift] at hi2; cases Result.ok_injective hi2; exact usize_cast_u32_val_be i1
                        have hTargsLen : targs.length = params.val := by
                          rw [← hforT.length_eq, ← hi1Val, ← hi2Val, hEqU]
                        obtain ⟨ctor, hctorIdx, h⟩ := bind_lift_ok h
                        have hctorGet : ctors.val[0]? = some ctor := vec_index_usize_be hctorIdx
                        obtain ⟨⟨rDeclC, enC⟩, qDC, hrDeclCB, h⟩ := bind_body_ok h
                        have hqDC : AllReplies (LegalReply cl own) qDC := by
                          obtain ⟨u, cut⟩ := body_prefix _ _ hrDeclCB
                          exact allReplies_suffix (cut ▸ hqDI)
                        have hrDeclC := hDeclSrc qDI e2 ctor hp2.inv hqDI _ _ hrDeclCB
                        obtain ⟨hpC, hokC⟩ := hp2.inv.of_decl hrDeclC
                        cases rDeclC with
                        | Err _ =>
                          obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                          exact ⟨G2, hp12.trans hpC, FailureIn.of_plain (engine_decl_err hrDeclC)⟩
                        | Ok declC =>
                          obtain ⟨henC, hgetDeclC⟩ := hokC declC rfl
                          subst enC
                          obtain ⟨cd, hcdW, _, _, hcdKind, _, _⟩ := hp2.inv.world.decl vw2 ctor declC hvw2
                            (by unfold nbe.View.decl; rw [(view_spec hvw2).2.2.2.2.1]; exact hgetDeclC)
                          obtain ⟨b3, hb3, h⟩ := bind_lift_ok h
                          cases b3 with
                          | false =>
                            exact comparison_false_post hp12 (MBody.evalWith_lift_ok h).1
                          | true =>
                            obtain ⟨cpar, cparams, hcdKindC⟩ :
                                ∃ cpar cparams, cd.kind = .Constructor cpar cparams 0#usize := by
                              cases hkC : declC.kind with
                              | Constructor cp cpr nf =>
                                rw [hkC] at hb3 hcdKind
                                cases hnf : nf.val with
                                | zero =>
                                  have hnf0 : nf = 0#usize := UScalar.eq_of_val_eq hnf
                                  subst hnf0; exact ⟨cp, cpr, hcdKind⟩
                                | succ _ => dsimp only at hb3; rw [hnf] at hb3; cases Result.ok_injective hb3
                              | _ =>
                                rw [hkC] at hb3; cases Result.ok_injective hb3
                            have hyR2 : ReadsVal (EngineRd e2) y ay := hyR.mono hp12.ext
                            have hG2y : G2.handles.val y = G.handles.val y := hp12.ghost.valOrigin hyR
                            obtain ⟨⟨r4, e3⟩, q3, hvt2, h⟩ := bind_call_ok h
                            have hq3 : AllReplies (LegalReply cl own) q3 := by
                              obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hvt2
                              exact allReplies_suffix (cut ▸ hqDC)
                            obtain ⟨G3, hp3, hvt2Post⟩ := hValType qDC hqDC hp2.inv hyR2
                              (hp12.sameD.symm ▸ hayB) (hG2y.symm ▸ hyA) (atCursor_of hvt2)
                            have hp13 := hp12.trans hp3
                            cases r4 with
                            | Err _ =>
                              obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
                              exact ⟨G3, hp13, hvt2Post⟩
                            | Ok tyV =>
                              obtain ⟨ty, htyR, htySc, htyUs, htyEv⟩ := hvt2Post
                              rw [hG2y] at htyUs htyEv
                              have htWhR3 : ReadsVal (EngineRd e3) tWhV (.neutral (.const ind is .Inductive) targs) :=
                                htWhR.mono hp3.ext
                              have hG3tWh : G3.handles.val tWhV = G2.handles.val tWhV := hp3.ghost.valOrigin htWhR
                              obtain ⟨G4, hp4, hctPost⟩ := hConvTypes q3 hq3 hp3.inv htWhR3 htyR
                                (hp13.sameD.symm ▸ htWhSc en.d.val (htSc en.d.val haxB))
                                (hp13.sameD.symm ▸ htySc en.d.val hayB)
                                (hG3tWh.symm ▸ htWhUsX Δ hxA) (htyUs Δ hyA) (atCursor_of (MBody.evalWith_call_ok h))
                              refine ⟨G4, hp13.trans hp4, ?_⟩
                              cases r with
                              | Err _ => exact hctPost
                              | Ok bRes =>
                                intro hbRes Δ' hcur hal'
                                obtain ⟨_, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
                                have hvt1' := (Evidence.mono_locals
                                  (LocalTable.Grows.trans hp2.ghost.locals (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals)) htEv)
                                  Δ' hcur (huX Δ' hal')
                                have hwh' := (Evidence.mono_locals (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals) htWhEv)
                                  Δ' hcur (htUs Δ' (huX Δ' hal'))
                                have hvt2' := (Evidence.mono_locals hp4.ghost.locals htyEv)
                                  Δ' hcur (huY Δ' hal')
                                have htyC' := hctPost hbRes Δ' hcur
                                  (LocalOrigin.join_allows_refines
                                    (hG3tWh.symm ▸ htWhUsX Δ' (huX Δ' hal'))
                                    (htyUs Δ' (huY Δ' hal'))).1
                                exact .inl (convUnit_finish hNotTyX hNotTyY hvt1' hwh' hNonrec hdiW hdiKind hTargsLen
                                  hctorGet hcdW hcdKindC hvt2' htyC')
                    | _ =>
                      rw [hkI] at h
                      exact comparison_false_post hp12 (MBody.evalWith_lift_ok h).1
              | _ =>
                exact comparison_false_post hp12 (MBody.evalWith_lift_ok h).1
            | _ =>
              exact comparison_false_post hp12 (MBody.evalWith_lift_ok h).1
          | _ =>
            exact comparison_false_post hp12 (MBody.evalWith_lift_ok h).1

end Layered.Nbe.Physical.PureTrial
