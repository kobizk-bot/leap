import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.PureRun
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesB

/-!
# Batch B Group 1: Domain, Type-Handle, and Instantiation Step Theorems (`Domains`)

Proves the `Proof.Core` step theorems for the 6 domain/pi/instantiation components:
- `lam_domain_step`
- `ty_value_step`
- `ty_pi_step`
- `pi_domain_step`
- `pi_apply_step`
- `instantiate_step`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

private theorem vec_index_mut_usize_slot {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {x : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    v.val[i.val]? = some x ∧ back = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x', hx', h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hget : v.val[i.val]? = some x' := by
    unfold alloc.vec.Vec.index_usize at hx'
    cases hg : v.val[i.val]? with
    | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at hx'; exact absurd hx' (by simp)
    | some y =>
      rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at hx'
      cases Result.ok_injective hx'
      rfl
  exact ⟨hget, rfl⟩

private theorem evalOrigin_eq_of_envOrigin {W : World} {Δ : Ctx} {H₁ H₂ : Handles}
    {env1 : nbe.EnvId} {e : U32} (h : H₁.env env1 = H₂.env env1) :
    evalOrigin W Δ H₁ env1 e = evalOrigin W Δ H₂ env1 e := by
  unfold evalOrigin; rw [h]

private theorem evalOrigin_allows_d {W : World} {Δ : Ctx} {H : Handles}
    {env1 : nbe.EnvId} {e : U32} (h : (H.env env1).Allows Δ) :
    (evalOrigin W Δ H env1 e).Allows Δ := by
  unfold evalOrigin
  split
  · exact rfl
  · exact h

private theorem evalOrigin_refines_origin {W : World} {Δ : Ctx} {H : Handles}
    {o : LocalOrigin} {env1 : nbe.EnvId} {e : U32}
    (hallow : o.Allows Δ)
    (hEnvUs : UsableBy o (H.env env1))
    (hFree : HasFree W e → ∃ c, o = .dependent c) :
    (evalOrigin W Δ H env1 e).Refines o := by
  intro Δ' hΔ'
  unfold evalOrigin
  by_cases hf : HasFree W e
  · simp only [hf, ↓reduceIte]
    obtain ⟨c, ho⟩ := hFree hf
    have hc1 : Δ.context = c := by rw [ho] at hallow; exact hallow
    have hc2 : Δ'.context = c := by rw [ho] at hΔ'; exact hΔ'
    change Δ'.context = Δ.context
    omega
  · simp only [hf, ↓reduceIte]
    exact hEnvUs Δ' hΔ'

private theorem evalOrigin_refines_join_d {W : World} {Δ : Ctx} {H : Handles}
    {o : LocalOrigin} {a : nbe.V} {env1 env2 : nbe.EnvId} {body : U32}
    (hallowO : o.Allows Δ) (hallowA : (H.val a).Allows Δ)
    (hEnvUs : UsableBy o (H.env env1))
    (hFree : HasFree W body → ∃ c, o = .dependent c)
    (henv2 : UsableBy ((H.env env1).join (H.val a)) (H.env env2)) :
    (evalOrigin W Δ H env2 body).Refines (o.join (H.val a)) := by
  intro Δ' hΔ'
  have hoa := LocalOrigin.join_allows_refines hallowO hallowA
  have hO' : o.Allows Δ' := hoa.2.1 Δ' hΔ'
  have hA' : (H.val a).Allows Δ' := hoa.2.2 Δ' hΔ'
  unfold evalOrigin
  by_cases hf : HasFree W body
  · simp only [hf, ↓reduceIte]
    obtain ⟨c, ho⟩ := hFree hf
    have hc1 : Δ.context = c := by rw [ho] at hallowO; exact hallowO
    have hc2 : Δ'.context = c := by rw [ho] at hO'; exact hO'
    change Δ'.context = Δ.context
    omega
  · simp only [hf, ↓reduceIte]
    have he1A' : ((H.env env1).join (H.val a)).Allows Δ' :=
      (LocalOrigin.join_allows_refines (hEnvUs Δ' hO') hA').1
    exact henv2 Δ' he1A'

private theorem lam_domain_closure_branch {W G Δ} {en en' : nbe.Engine}
    {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {v : nbe.V} {slot : nbe.Slot} {d : U32} {env1 : nbe.EnvId}
    {a : CVal} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (hget : en.s.vals.val[v.val]? = some slot)
    (hdomSlot : slot.val.usesDomainMemo = true)
    (hread : ReadsVal (EngineRd en) v a)
    (henvR : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val)
    (hBelInv : ∀ k, a.Below k → σ.Below k)
    (hallow : (G.handles.val v).Allows Δ)
    (hEnvUs : UsableBy (G.handles.val v) (G.handles.env env1))
    (hFreeD : HasFree W d → ∃ c, G.handles.val v = .dependent c)
    (hmkDom : ∀ {Δ' D}, Derives W Δ' (.eval σ d D) → Derives W Δ' (.dom a D))
    (h : (if (slot.whnf_or_domain != nbe.NONE) = true
      then ok (core.result.Result.Ok slot.whnf_or_domain, en)
      else do
        let (r0, self1) ← Proof.Core.eval fs en env1 d
        match r0 with
        | core.result.Result.Ok val =>
          let (s1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.Slot)
              self1.s.vals (UScalar.cast .Usize v)
          ok (core.result.Result.Ok val,
            { self1 with s := { self1.s with vals := index_mut_back { s1 with whnf_or_domain := val } } })
        | core.result.Result.Err _ => ok (r0, self1)) = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok dom =>
        ∃ D, ReadsVal (EngineRd en') dom D ∧ ScopedBy a.Below D ∧
          UsableBy (G.handles.val v) (G'.handles.val dom) ∧
          Evidence W G'.locals (G.handles.val v) (.dom a D) := by
  by_cases hhit : (slot.whnf_or_domain != nbe.NONE) = true
  · simp only [hhit, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hne : slot.whnf_or_domain ≠ nbe.NONE := by simpa [bne_iff_ne] using hhit
    have hdm : slot.domainMemo = slot.whnf_or_domain := by
      simp [nbe.Slot.domainMemo, hdomSlot]
    obtain ⟨a0, D, ha0, hD, hsc, hu, hev⟩ := hinv.cache.domain v slot hget (hdm ▸ hne)
    rw [hdm] at hD hu
    have haEq : a0 = a := Reads.functional ha0 hread
    subst haEq
    exact ⟨G, EnginePost.refl hinv, D, hD, hsc, hu, hev⟩
  · simp only [hhit] at h
    obtain ⟨⟨r0, self1⟩, heval, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv henvR hσBel (hEnvUs Δ hallow) heval
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨⟨s1, back⟩, hidx, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hget1, rfl⟩ := vec_index_mut_usize_slot hidx
      rw [cast_u32_usize_val] at hget1
      have hs1Val : s1.val = slot.val := by
        have hsv0 : (EngineRd en).slotVal v = some slot.val := by simp [Rd.slotVal, hget]
        have hsv1 := hp1.ext.vals v slot.val hsv0
        simp only [Rd.slotVal, hget1, Option.map_some, Option.some.injEq] at hsv1
        exact hsv1
      obtain ⟨D, hD, hscD, huD, hevD⟩ := hevOut
      have hevOrigEq : evalOrigin W Δ G1.handles env1 d = evalOrigin W Δ G.handles env1 d :=
        evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin henvR)
      rw [hevOrigEq] at huD hevD
      have hRef : (evalOrigin W Δ G.handles env1 d).Refines (G.handles.val v) :=
        evalOrigin_refines_origin hallow hEnvUs hFreeD
      have hscA : ScopedBy a.Below D := fun k hk => hscD k (hBelInv k hk)
      have huVal : UsableBy (G.handles.val v) (G1.handles.val val) := huD.trans hRef
      have hevDom : Evidence W G1.locals (G.handles.val v) (.dom a D) :=
        fun Δ' hcur hΔ' => hmkDom (hevD Δ' hcur (hRef Δ' hΔ'))
      have hvOrig1 : G1.handles.val v = G.handles.val v := hp1.ghost.valOrigin hread
      have hp2 := Inv.setDomain hp1.inv hget1 (hs1Val ▸ hdomSlot) (hread.mono hp1.ext) hD hscA
        (hvOrig1.symm ▸ huVal) (hvOrig1.symm ▸ hevDom)
      exact ⟨G1, hp1.trans hp2, D, hD.mono hp2.ext, hscA, huVal, hevDom⟩

/-- Batch B step theorem for `nbe.Engine.lam_domain` on `Proof.Core`. -/
theorem lam_domain_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    LamDomainSpec W (Proof.Core.lam_domain (Proof.Core.body fs)) := by
  rw [Proof.Core.lam_domain.eq_body]
  intro G Δ en en' v a r hinv hread hshape hbel hallow h
  core_opaque dsimp only [Proof.Core.lam_domain.body] at h
  simp only [lift, bind_ok] at h
  obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
  have hget : en.s.vals.val[v.val]? = some slot := by
    have hg := vec_index_usize_eq hslot
    rwa [cast_u32_usize_val] at hg
  have hsv : (EngineRd en).slotVal v = some slot.val := by simp [Rd.slotVal, hget]
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases hsvEq : slot.val with
  | Lam d env1 body =>
    rw [hsvEq] at hs hsv
    cases Result.ok_injective hs
    dsimp only at h
    cases hread with
    | lam hsv' henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨hEnvUs, hFreeD, _⟩ := hinv.closureOrigin.1 v d env1 body (.inl hsv)
      exact lam_domain_closure_branch hc hinv hget (by rw [hsvEq]; rfl)
        (.lam hsv henvR) henvR (CVal.Below.lam_inv hbel) (fun _ hk => CVal.Below.lam_inv hk)
        hallow hEnvUs hFreeD (fun hd => .domLam hd) h
    | neutral hsv' _ _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | Pi d env1 body =>
    rw [hsvEq] at hs hsv
    cases Result.ok_injective hs
    dsimp only at h
    cases hread with
    | pi hsv' henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨hEnvUs, hFreeD, _⟩ := hinv.closureOrigin.1 v d env1 body (.inr hsv)
      exact lam_domain_closure_branch hc hinv hget (by rw [hsvEq]; rfl)
        (.pi hsv henvR) henvR (CVal.Below.pi_inv hbel) (fun _ hk => CVal.Below.pi_inv hk)
        hallow hEnvUs hFreeD (fun hd => .domPi hd) h
    | neutral hsv' _ _ | lam hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | LamType d env1 body =>
    rw [hsvEq] at hs hsv
    cases Result.ok_injective hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hread with
    | lamType hsv' hD henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨hDomUs, _, _⟩ := hinv.closureOrigin.2.1 v d env1 body hsv
      exact ⟨G, EnginePost.refl hinv, _, hD,
        fun _ hk => (CVal.Below.lamType_inv hk).1, hDomUs,
        fun _ _ _ => .domLamType⟩
    | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | _ =>
    rw [hsvEq] at hs; exact absurd hs (by simp)

/-- Batch B step theorem for `nbe.Engine.ty_value` on `Proof.Core`. -/
theorem ty_value_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TyValueSpec W (Proof.Core.ty_value (Proof.Core.body fs)) := by
  rw [Proof.Core.ty_value.eq_body]
  intro G Δ en en' t tc r hinv htyR hbel hallow h
  core_opaque dsimp only [Proof.Core.ty_value.body] at h
  cases htyR with
  | val hread =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, _, hread, fun _ hk => hk, LocalOrigin.Refines.refl _, rfl⟩
  | term henvR =>
    rename_i env1 e σ
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv henvR hbel hallow h
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok v =>
      obtain ⟨b, hb, hsc, hu, hev⟩ := hevOut
      have hOrigEq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e :=
        evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin henvR)
      rw [hOrigEq] at hu hev
      exact ⟨b, hb, hsc, hu, hev⟩

private theorem packedKind_eq_true_d {k k' : scope_backend.PackedKind}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k' = ok true) : k = k' := by
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  have := Result.ok_injective h
  cases k <;> cases k' <;> first | rfl | exact absurd this (by decide)

private theorem ty_pi_slow_path {W G Δ} {en en' : nbe.Engine}
    {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {t : nbe.Ty} {tc : TyCode} {r : core.result.Result (Option nbe.Pi) nbe.Fail}
    (hinv : Inv W G Δ en) (htyR : TyRep (EngineRd en) t tc)
    (hbel : tc.Below en.d.val) (hallow : tyAllows G.handles Δ t)
    (hbody : (do
      let (r0, self1) ← Proof.Core.ty_value fs en t
      match r0 with
      | core.result.Result.Ok val =>
        let (r1, self2) ← Proof.Core.whnf fs self1 val
        match r1 with
        | core.result.Result.Ok val1 =>
          let vw ← nbe.Engine.view self2
          let v1 ← nbe.View.val vw val1
          match v1 with
          | nbe.Val.Pi _ env1 b =>
            ok (core.result.Result.Ok (some (nbe.Pi.Closure val1 env1 b)), self2)
          | nbe.Val.LamType _ _ _ =>
            ok (core.result.Result.Ok (some (nbe.Pi.Value val1)), self2)
          | _ => ok (core.result.Result.Ok none, self2)
        | core.result.Result.Err e => ok (core.result.Result.Err e, self2)
      | core.result.Result.Err e => ok (core.result.Result.Err e, self1)) = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok none => True
      | .Ok (some pi) =>
        ∃ T0 P, PiRep W G' (EngineRd en') pi P (tyOrigin W Δ G.handles t) ∧
          ScopedBy (fun k => tc.Below k) P ∧
          TyEvalEv W G'.locals (tyOrigin W Δ G.handles t) tc T0 ∧
          Evidence W G'.locals (tyOrigin W Δ G.handles t) (.whnf T0 P) := by
  obtain ⟨⟨r0, self1⟩, htv, hbody⟩ := bind_eq_ok hbody
  obtain ⟨G1, hp1, htvOut⟩ := hc.ty_value hinv htyR hbel hallow htv
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨T0, hvalR, hscT0, huT0, htyEv⟩ := htvOut
    have hallowTy : (tyOrigin W Δ G.handles t).Allows Δ := by
      cases htyR with
      | val _ => exact hallow
      | term _ => exact evalOrigin_allows_d hallow
    obtain ⟨⟨r1, self2⟩, hwh, hbody⟩ := bind_eq_ok hbody
    obtain ⟨G2, hp2, hwhOut⟩ := hc.whnf hp1.inv hvalR
      (hp1.sameD ▸ hscT0 en.d.val hbel) (huT0 Δ hallowTy) hwh
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody)
      exact ⟨G2, hp12, (by receipt)⟩
    | Ok val1 =>
      obtain ⟨P, hval1R, hscP, huP, hwhEv⟩ := hwhOut
      obtain ⟨vw, hvw, hbody⟩ := bind_eq_ok hbody
      obtain ⟨v1, hv1, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, _, hsv1⟩ := view_val_spec hvw hv1
      have hscP' : ScopedBy (fun k => tc.Below k) P := fun k hk => hscP k (hscT0 k hk)
      have huP' : UsableBy (tyOrigin W Δ G.handles t) (G2.handles.val val1) := huP.trans huT0
      have htyEv2 : TyEvalEv W G2.locals (tyOrigin W Δ G.handles t) tc T0 := by
        cases tc with
        | val _ => exact htyEv
        | term _ _ => exact Evidence.mono_locals hp2.ghost.locals htyEv
      have hwhEv' : Evidence W G2.locals (tyOrigin W Δ G.handles t) (.whnf T0 P) :=
        fun Δ' hcur hΔ' => hwhEv Δ' hcur (huT0 Δ' hΔ')
      cases v1 with
      | Pi d env1 b =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody)
        cases hval1R with
        | pi hsv' henvR =>
          rw [hsv1] at hsv'; cases hsv'
          exact ⟨G2, hp12, T0, _, ⟨d, _, hsv1, .pi hsv1 henvR, rfl, henvR, huP'⟩,
            hscP', htyEv2, hwhEv'⟩
        | _ => simp_all
      | LamType d env1 b =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody)
        cases hval1R with
        | lamType hsv' hD henvR =>
          rw [hsv1] at hsv'; cases hsv'
          exact ⟨G2, hp12, T0, _, ⟨d, _, env1, _, b, hsv1, .lamType hsv1 hD henvR, rfl, henvR, huP'⟩,
            hscP', htyEv2, hwhEv'⟩
        | _ => simp_all
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody)
        exact ⟨G2, hp12, trivial⟩

/-- Batch B step theorem for `nbe.Engine.ty_pi` on `Proof.Core`. -/
theorem ty_pi_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TyPiSpec W (Proof.Core.ty_pi (Proof.Core.body fs)) := by
  rw [Proof.Core.ty_pi.eq_body]
  intro G Δ en en' t tc r hinv htyR hbel hallow h
  core_opaque dsimp only [Proof.Core.ty_pi.body] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases htyR with
  | val hread =>
    cases Result.ok_injective hs
    exact ty_pi_slow_path hc hinv (.val hread) hbel hallow h
  | term henvR =>
    rename_i env1 e σ
    obtain ⟨vw, hvw, hs⟩ := bind_eq_ok hs
    obtain ⟨p, hp, hs⟩ := bind_eq_ok hs
    obtain ⟨pk, hpk, hs⟩ := bind_eq_ok hs
    unfold scope_backend.PackedNode.impl.kind at hpk
    cases Result.ok_injective hpk
    obtain ⟨bk, hbk, hs⟩ := bind_eq_ok hs
    cases bk with
    | true =>
      simp only [↓reduceIte] at hs
      obtain ⟨nd, hW, -, -, -, -, -, -, hP, -⟩ := hinv.world.packed vw e p hvw hp
      have hndW : W.node e = some (.Pi p.a p.b) := by rw [hP (packedKind_eq_true_d hbk)] at hW; exact hW
      obtain ⟨⟨d, b⟩, hbin, hs⟩ := bind_eq_ok hs
      unfold scope_backend.PackedNode.binary at hbin
      obtain ⟨hda, hrb⟩ := Prod.mk.inj (Result.ok_injective hbin)
      rw [hda, hrb] at hndW
      cases Result.ok_injective hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hEnvAllow : (G.handles.env env1).Allows Δ := hallow
      have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) := by
        intro Δ' hΔ'
        unfold evalOrigin at hΔ'
        by_cases hf : HasFree W e
        · simp only [hf, ↓reduceIte] at hΔ'
          cases ho : G.handles.env env1 with
          | independent => trivial
          | dependent c =>
            rw [ho] at hEnvAllow
            change Δ'.context = c
            have hc1 : Δ.context = c := hEnvAllow
            have hc2 : Δ'.context = Δ.context := hΔ'
            omega
        · simp only [hf, ↓reduceIte] at hΔ'
          exact hΔ'
      refine ⟨G, EnginePost.refl hinv, .pi d σ b, .pi d σ b, ?_,
        fun _ hk => .pi hk,
        fun _ _ _ => .pi hndW ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩,
        fun _ _ _ => .whnfRefl⟩
      exact ⟨σ, henvR, rfl, hEnvUs,
        fun hf => ⟨Δ.context, evalOrigin_has_free (HasFree.piD hndW hf)⟩,
        fun hf => ⟨Δ.context, evalOrigin_has_free (HasFree.piB hndW hf)⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      cases Result.ok_injective hs
      exact ty_pi_slow_path hc hinv (.term henvR) hbel hallow h

/-- Batch B step theorem for `nbe.Engine.pi_domain` on `Proof.Core`. -/
theorem pi_domain_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    PiDomainSpec W (Proof.Core.pi_domain (Proof.Core.body fs)) := by
  rw [Proof.Core.pi_domain.eq_body]
  intro G Δ en en' pi P o r hinv hpiR hbel hallow h
  core_opaque dsimp only [Proof.Core.pi_domain.body] at h
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henvR, rfl, hEnvUs, hFreeD, _⟩ := hpiR
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv henvR (CVal.Below.pi_inv hbel) (hEnvUs Δ hallow) h
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok dom =>
      obtain ⟨D, hD, hscD, huD, hevD⟩ := hevOut
      have hevOrigEq : evalOrigin W Δ G1.handles env1 d = evalOrigin W Δ G.handles env1 d :=
        evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin henvR)
      rw [hevOrigEq] at huD hevD
      have hRef : (evalOrigin W Δ G.handles env1 d).Refines o :=
        evalOrigin_refines_origin hallow hEnvUs hFreeD
      exact ⟨D, hD, fun k hk => hscD k (CVal.Below.pi_inv hk), huD.trans hRef,
        fun Δ' hcur hΔ' => .domPi (hevD Δ' hcur (hRef Δ' hΔ'))⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henvR, huP⟩ := hpiR
    obtain ⟨G1, hp1, hdomOut⟩ := hc.lam_domain hinv hpR (.inr trivial) hbel (huP Δ hallow) h
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok dom =>
      obtain ⟨D, hD, hscD, huD, hevD⟩ := hdomOut
      exact ⟨D, hD, hscD, huD.trans huP, fun Δ' hcur hΔ' => hevD Δ' hcur (huP Δ' hΔ')⟩
  | Value p =>
    obtain ⟨d, D0, env1, σ, b, hsv, hpR, rfl, henvR, huP⟩ := hpiR
    obtain ⟨G1, hp1, hdomOut⟩ := hc.lam_domain hinv hpR (.inr trivial) hbel (huP Δ hallow) h
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok dom =>
      obtain ⟨D, hD, hscD, huD, hevD⟩ := hdomOut
      exact ⟨D, hD, hscD, huD.trans huP, fun Δ' hcur hΔ' => hevD Δ' hcur (huP Δ' hΔ')⟩

/-- `Engine::lookup` reads cell `i` of a represented environment, and otherwise records a plain refusal. -/
private theorem engine_lookup_d {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {i : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (henv : EnvRep (EngineRd en) env1 σ)
    (h : nbe.Engine.lookup en env1 i = ok (r, en')) :
    EnginePost W G Δ en en' G ∧
      (∀ v, r = .Ok v → en' = en ∧ EnvHasCell (EngineRd en) env1 i.val v ∧
        ∃ τ, σ.cell i.val = some τ ∧ ReadsVal (EngineRd en) v τ) := by
  unfold nbe.Engine.lookup at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  cases r0 with
  | Ok v1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.refl hinv, fun v hv => by
      cases hv; exact ⟨rfl, view_lookup_spec hvw hinv.cache.envChain henv hr0⟩⟩
  | Err err =>
    obtain ⟨⟨f, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.of_fail_lookup hinv hf, fun _ hc => by cases hc⟩

/-- Batch B step theorem for `nbe.Engine.pi_apply` on `Proof.Core`. -/
theorem pi_apply_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    PiApplySpec W (Proof.Core.pi_apply (Proof.Core.body fs)) := by
  rw [Proof.Core.pi_apply.eq_body]
  intro G Δ en en' pi a P va o r hinv hpiR hreadA hPBel haBel hallowO hallowA h
  core_opaque dsimp only [Proof.Core.pi_apply.body] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases pi with
    | Term _ _ _ => cases Result.ok_injective hs
    | Closure _ _ _ => cases Result.ok_injective hs
    | Value p0 =>
      obtain ⟨d, D0, env1, σ, b, hsv, hpR, rfl, henvR, huP⟩ := hpiR
      obtain ⟨⟨r0, self1⟩, hinst, hs⟩ := bind_eq_ok hs
      obtain ⟨r1, hr1, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨G1, hp1, hinstOut⟩ := hc.instantiate hinv hpR trivial hreadA
        hPBel haBel (huP Δ hallowO) hallowA hinst
      cases r0 with
      | Err e0 =>
        unfold core.result.Result.map at hr1
        cases Result.ok_injective hr1
        exact ⟨G1, hp1, (by receipt)⟩
      | Ok val =>
        unfold core.result.Result.map nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy
          nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy.call_once nbe.Ty.Value.constructor at hr1
        simp only [bind_ok] at hr1
        cases Result.ok_injective hr1
        obtain ⟨τ, hτR, hscτ, huτ, hevτ⟩ := hinstOut
        have hjoinRef : ((G.handles.val p0).join (G.handles.val a)).Refines (o.join (G.handles.val a)) := by
          intro Δ' hΔ'
          have hoa := LocalOrigin.join_allows_refines hallowO hallowA
          exact (LocalOrigin.join_allows_refines (huP Δ' (hoa.2.1 Δ' hΔ')) (hoa.2.2 Δ' hΔ')).1
        have hallowOA : (o.join (G.handles.val a)).Allows Δ :=
          (LocalOrigin.join_allows_refines hallowO hallowA).1
        have huVal : UsableBy (o.join (G.handles.val a)) (G1.handles.val val) := huτ.trans hjoinRef
        exact ⟨G1, hp1, .val τ, .val hτR, fun k hP hva => hscτ k ⟨hP, hva⟩,
          huVal, huVal Δ hallowOA,
          fun _ T hgrow hEq Δ' hcur hΔ' => hEq ▸ Evidence.mono_locals hgrow hevτ Δ' hcur (hjoinRef Δ' hΔ')⟩
  | inl p =>
    rcases p with ⟨env1, b⟩
    have hpre : ∃ d σ, EnvRep (EngineRd en) env1 σ ∧ P = .pi d σ b ∧
        UsableBy o (G.handles.env env1) ∧ (HasFree W b → ∃ c, o = .dependent c) := by
      cases pi with
      | Term env0 d0 b0 =>
        cases Result.ok_injective hs
        obtain ⟨σ, henvR, rfl, hEnvUs, _, hFreeB⟩ := hpiR
        exact ⟨d0, σ, henvR, rfl, hEnvUs, hFreeB⟩
      | Closure p0 env0 b0 =>
        cases Result.ok_injective hs
        obtain ⟨d, σ, hsv, hpR, rfl, henvR, huP⟩ := hpiR
        obtain ⟨hEnvUsP, _, hFreeBP⟩ := hinv.closureOrigin.1 p0 d env1 b (.inr hsv)
        refine ⟨d, σ, henvR, rfl, hEnvUsP.trans huP, fun hf => ?_⟩
        obtain ⟨c, hpc⟩ := hFreeBP hf
        cases ho : o with
        | independent =>
          have hfalse := huP { Δ with context := c + 1 } (by rw [ho]; trivial)
          rw [hpc] at hfalse
          change c + 1 = c at hfalse
          omega
        | dependent c0 => exact ⟨c0, rfl⟩
      | Value p0 =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
    obtain ⟨d, σ, henvR, rfl, hEnvUs, hFreeB⟩ := hpre
    dsimp only at h
    have hoa := LocalOrigin.join_allows_refines hallowO hallowA
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    simp only [hvw, bind_ok] at h
    obtain ⟨bp, hbp, h⟩ := bind_eq_ok h
    obtain ⟨pm, hpm, h⟩ := bind_eq_ok h
    obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    unfold scope_backend.PackedNode.meta at hpm
    cases Result.ok_injective hpm
    unfold scope_backend.PackedMeta.short_bound at hsb
    cases Result.ok_injective hsb
    by_cases hsb0 : bp.rng = 0#u16
    · simp only [hsb0, ↓reduceIte] at h
      obtain ⟨ei, hei, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hAvoid : ∀ i, Avoids W b i :=
        hinv.world.packedShortBoundZero vw b bp hvw hbp (by rw [← hsb0]; rfl)
      obtain ⟨heiR, heiInd, _⟩ := view_root_of_spec_restrict hinv hvw henvR hei
      refine ⟨G, EnginePost.refl hinv, .term (CEnv.mk σ.substOpt []) b, .term heiR,
        fun _ _ _ => CEnv.Below.root, ?_, ?_, ?_⟩
      · exact evalOrigin_refines_join_d hallowO hallowA hEnvUs hFreeB
          (fun Δ' _ => by rw [heiInd]; trivial)
      · change (G.handles.env ei).Allows Δ
        rw [heiInd]; trivial
      · intro L' T _ hevT Δ' hcur hΔ'
        have hAg : Agree W b (CEnv.mk σ.substOpt []) (σ.push va) :=
          ⟨rfl, fun i hna => absurd (hAvoid i) hna⟩
        have hRs : (CEnv.mk σ.substOpt []).Restricts (σ.push va) :=
          ⟨rfl, fun i x hx => by
            change Option.join (([] : List (Option CVal))[i]?) = some x at hx
            simp at hx⟩
        exact .instPi (Derives.eval_agree (hevT Δ' hcur hΔ') rfl hAg hRs)
    · simp only [hsb0, ↓reduceIte] at h
      obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
      unfold scope_backend.PackedNode.impl.kind at hpk
      cases Result.ok_injective hpk
      obtain ⟨bk, hbk, h⟩ := bind_eq_ok h
      cases bk with
      | true =>
        simp only [↓reduceIte] at h
        have hkB : bp.kind = .Bound := packedKind_eq_true_d hbk
        obtain ⟨nd, hW, hB, -⟩ := hinv.world.packed vw b bp hvw hbp
        have hWb : W.node b = some (.Bound bp.a) := by rw [hB hkB] at hW; exact hW
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        unfold scope_backend.PackedNode.unary at hi1
        cases Result.ok_injective hi1
        by_cases hz : bp.a = 0#u32
        · simp only [hz, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨G, EnginePost.refl hinv, .val va, .val hreadA, fun _ _ hva => hva,
            hoa.2.2, hallowA, ?_⟩
          intro L' T _ hT Δ' hcur hΔ'
          change T = va at hT
          subst hT
          rw [hz] at hWb
          exact .instPi (.bound hWb (CEnv.cell_push_zero σ T))
        · simp only [hz, ↓reduceIte] at h
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
          have hi2Val : i2.val + 1 = bp.a.val := by
            have hne : bp.a.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq (by simpa using h0))
            have hge : (1#u32 : U32).val ≤ bp.a.val := by change 1 ≤ bp.a.val; omega
            have hsub := Leap.Refinement.Models.uscalar_wrapping_sub_val bp.a 1#u32 hge
            rw [← Result.ok_injective hi2]
            have hval : (bp.a.wrapping_sub 1#u32).val = bp.a.val - 1 := hsub
            omega
          obtain ⟨⟨rl, en1⟩, hlk, h⟩ := bind_eq_ok h
          obtain ⟨hpL, hokL⟩ := engine_lookup_d hinv henvR hlk
          cases rl with
          | Err e =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, hpL, (by receipt)⟩
          | Ok val =>
            obtain ⟨hen1, hcellH, τ, hcell, hτR⟩ := hokL val rfl
            subst en1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have huV : UsableBy (G.handles.env env1) (G.handles.val val) :=
              hinv.envOrigin env1 σ i2.val val henvR hcellH
            refine ⟨G, EnginePost.refl hinv, .val τ, .val hτR,
              fun k hP _ => CEnv.Below.cell (CVal.Below.pi_inv hP) hcell,
              huV.trans (hEnvUs.trans hoa.2.1), huV Δ (hEnvUs Δ hallowO), ?_⟩
            intro L' T _ hT Δ' hcur hΔ'
            change T = τ at hT
            subst hT
            exact .instPi (.bound hWb (by rw [← hi2Val, CEnv.cell_push_succ]; exact hcell))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨ei, self1⟩, hext, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G1, hp1, heiR, huEi⟩ := hinv.of_extend henvR hreadA (hEnvUs Δ hallowO) hallowA hext
        have hEnvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin henvR
        have hAOrig1 : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin hreadA
        have hRef : (evalOrigin W Δ G1.handles ei b).Refines (o.join (G.handles.val a)) := by
          rw [← hAOrig1]
          exact evalOrigin_refines_join_d hallowO (hAOrig1.symm ▸ hallowA)
            (hEnvOrig1.symm ▸ hEnvUs) hFreeB (hEnvOrig1.symm ▸ hAOrig1.symm ▸ huEi)
        have hallowEi : (G1.handles.env ei).Allows Δ :=
          huEi Δ (LocalOrigin.join_allows_refines (hEnvUs Δ hallowO) hallowA).1
        exact ⟨G1, hp1, .term (σ.push va) b, .term heiR,
          fun _ hP hva => CEnv.Below.push (CVal.Below.pi_inv hP) hva,
          hRef, hallowEi, fun _ T _ hevT Δ' hcur hΔ' => .instPi (hevT Δ' hcur hΔ')⟩

/-- Batch B step theorem for `nbe.Engine.instantiate` on `Proof.Core`. -/
theorem instantiate_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InstantiateSpec W (Proof.Core.instantiate (Proof.Core.body fs)) := by
  rw [Proof.Core.instantiate.eq_body]
  intro G Δ en en' p a vp va r hinv hpR hpi haR hpBel haBel hallowP hallowA h
  core_opaque dsimp only [Proof.Core.instantiate.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Pi d env1 body =>
    cases hpR with
    | pi hsv' henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨key, hkey, h⟩ := bind_eq_ok h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      cases o with
      | some v2 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hhas := lossy_get_has ho
        obtain ⟨p0, a0, vp0, va0, vr, hkEq, hp0, ha0, hv2, hsc, hu, hev⟩ :=
          hinv.cache.insts key v2 hhas
        obtain ⟨hpEq, haEq⟩ := pack_inj (hkEq.symm.trans (pack_val hkey))
        subst hpEq; subst haEq
        have hvpEq : vp0 = _ := Reads.functional hp0 (.pi hsv henvR)
        have hvaEq : va0 = va := Reads.functional ha0 haR
        subst hvpEq; subst hvaEq
        exact ⟨G, EnginePost.refl hinv, vr, hv2, hsc, hu, hev⟩
      | none =>
        obtain ⟨hEnvUs, _, hFreeB⟩ := hinv.closureOrigin.1 p d env1 body (.inr hsv)
        have hoa := LocalOrigin.join_allows_refines hallowP hallowA
        obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
        have hslVal : sl.val = [a] := by
          rw [← Result.ok_injective hsl]; simp [Array.to_slice, Array.make]
        obtain ⟨⟨r0, self1⟩, heval, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hevOut⟩ := hc.eval_under_args (o := (G.handles.val p).join (G.handles.val a))
          (as_ := [va]) hinv henvR (CVal.Below.pi_inv hpBel) (by rw [hslVal]; exact .cons haR .nil)
          (by intro x hx; simp at hx; subst hx; exact haBel) hoa.1 (hEnvUs.trans hoa.2.1)
          (by intro u hu; rw [hslVal] at hu; simp at hu; subst hu; exact hoa.2.2)
          (fun hf => by
            obtain ⟨c, hcp⟩ := hFreeB hf
            exact ⟨c, by rw [hcp]; cases G.handles.val a <;> rfl⟩) heval
        cases r0 with
        | Err e0 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp2, (by receipt)⟩
        | Ok val =>
          obtain ⟨l', hl', h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨vr, hvr, hscVr, huVr, hevVr⟩ := hevOut
          have hscInst : ScopedBy (fun k => (CVal.pi d _ body).Below k ∧ va.Below k) vr :=
            fun k ⟨hP, hva⟩ => hscVr k (CEnv.Below.push (CVal.Below.pi_inv hP) hva)
          have hevInst : Evidence W G2.locals ((G.handles.val p).join (G.handles.val a))
              (.inst (.pi d _ body) va vr) :=
            fun Δ' hcur hΔ' => .instPi (hevVr Δ' hcur hΔ')
          have hPOrig2 : G2.handles.val p = G.handles.val p := hp2.ghost.valOrigin (.pi hsv henvR)
          have hAOrig2 : G2.handles.val a = G.handles.val a := hp2.ghost.valOrigin haR
          have hp3 := Inv.setInsts hp2.inv hl' (pack_val hkey)
            ((Reads.pi hsv henvR).mono hp2.ext) (haR.mono hp2.ext) hvr hscInst
            (hPOrig2.symm ▸ hAOrig2.symm ▸ huVr) (hPOrig2.symm ▸ hAOrig2.symm ▸ hevInst)
          exact ⟨G2, hp2.trans hp3, vr, hvr.mono hp3.ext, hscInst, huVr, hevInst⟩
    | neutral hsv' _ _ | lam hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | LamType d env1 body =>
    cases hpR with
    | lamType hsv' hD henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨_, hEnvUs, hFreeB⟩ := hinv.closureOrigin.2.1 p d env1 body hsv
      obtain ⟨⟨env2, self1⟩, hext, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, henv2R, huEnv2⟩ :=
        hinv.of_extend henvR haR (hEnvUs Δ hallowP) hallowA hext
      have hallowEnv2 : (G1.handles.env env2).Allows Δ :=
        huEnv2 Δ (LocalOrigin.join_allows_refines (hEnvUs Δ hallowP) hallowA).1
      obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv henv2R
        (hp1.sameD ▸ CEnv.Below.push (CVal.Below.lamType_inv hpBel).2 haBel) hallowEnv2 h
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok val =>
        obtain ⟨vr, hvr, hscVr, huVr, hevVr⟩ := hinfOut
        simp only [Bool.false_eq_true, ↓reduceIte] at hevVr
        have hPOrig1 : G1.handles.val p = G.handles.val p :=
          hp1.ghost.valOrigin (.lamType hsv hD henvR)
        have hAOrig1 : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin haR
        have hEnvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin henvR
        have hRef : (evalOrigin W Δ G1.handles env2 body).Refines
            ((G.handles.val p).join (G.handles.val a)) := by
          rw [← hPOrig1, ← hAOrig1]
          exact evalOrigin_refines_join_d (hPOrig1.symm ▸ hallowP) (hAOrig1.symm ▸ hallowA)
            (hPOrig1.symm ▸ hEnvOrig1.symm ▸ hEnvUs) (fun hf => by rw [hPOrig1]; exact hFreeB hf)
            (hEnvOrig1.symm ▸ hAOrig1.symm ▸ huEnv2)
        exact ⟨vr, hvr,
          fun k ⟨hP, hva⟩ => hscVr k (CEnv.Below.push (CVal.Below.lamType_inv hP).2 hva),
          huVr.trans hRef,
          fun Δ' hcur hΔ' => .instLamType (hevVr Δ' hcur (hRef Δ' hΔ'))⟩
    | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | _ => exact absurd h (by simp)


/-! ### Twin replay of Batch B Group 1 (`Domains`) -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement

private theorem lam_domain_closure_branchP {W G Δ} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    {en en' : nbe.Engine} {q rest : Cursor pureSignature}
    {v : nbe.V} {slot : nbe.Slot} {d : U32} {env1 : nbe.EnvId}
    {a : CVal} {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    (hleg : AllReplies (LegalReply cl own) q)
    (hinv : Inv W G Δ en)
    (hget : en.s.vals.val[v.val]? = some slot)
    (hdomSlot : slot.val.usesDomainMemo = true)
    (hread : ReadsVal (EngineRd en) v a)
    (henvR : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val)
    (hBelInv : ∀ k, a.Below k → σ.Below k)
    (hallow : (G.handles.val v).Allows Δ)
    (hEnvUs : UsableBy (G.handles.val v) (G.handles.env env1))
    (hFreeD : HasFree W d → ∃ c, G.handles.val v = .dependent c)
    (hmkDom : ∀ {Δ' D}, Derives W Δ' (.eval σ d D) → Derives W Δ' (.dom a D))
    (h : (if _ : (slot.whnf_or_domain != nbe.NONE) = true then
        MBody.lift (ok (core.result.Result.Ok slot.whnf_or_domain, en))
      else
        (MBody.call (I := Fin 150)
          (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
          (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
          Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index (en, env1, d)).bind fun p =>
        MBody.lift (let (r0, self1) := p
          match r0 with
          | core.result.Result.Ok val => do
            let i0 ← lift (UScalar.cast .Usize v)
            let (s1, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.Slot)
                self1.s.vals i0
            ok (core.result.Result.Ok val,
              { self1 with s := { self1.s with vals := index_mut_back { s1 with whnf_or_domain := val } } })
          | core.result.Result.Err _ => ok (r0, self1))).evalWith cc
      (if _ : (slot.whnf_or_domain != nbe.NONE) = true then
        MBody.lift (ok (core.result.Result.Ok slot.whnf_or_domain, en))
      else
        (MBody.call (I := Fin 150)
          (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
          (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
          Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index (en, env1, d)).bind fun p =>
        MBody.lift (let (r0, self1) := p
          match r0 with
          | core.result.Result.Ok val => do
            let i0 ← lift (UScalar.cast .Usize v)
            let (s1, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.Slot)
                self1.s.vals i0
            ok (core.result.Result.Ok val,
              { self1 with s := { self1.s with vals := index_mut_back { s1 with whnf_or_domain := val } } })
          | core.result.Result.Err _ => ok (r0, self1))).entry q = ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok dom =>
        ∃ D, ReadsVal (EngineRd en') dom D ∧ ScopedBy a.Below D ∧
          UsableBy (G.handles.val v) (G'.handles.val dom) ∧
          Evidence W G'.locals (G.handles.val v) (.dom a D) := by
  by_cases hhit : (slot.whnf_or_domain != nbe.NONE) = true
  · rw [evalWith_dite_pos (p := ((slot.whnf_or_domain != nbe.NONE) = true)) hhit] at h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    have hne : slot.whnf_or_domain ≠ nbe.NONE := by simpa [bne_iff_ne] using hhit
    have hdm : slot.domainMemo = slot.whnf_or_domain := by
      simp [nbe.Slot.domainMemo, hdomSlot]
    obtain ⟨a0, D, ha0, hD, hsc, hu, hev⟩ := hinv.cache.domain v slot hget (hdm ▸ hne)
    rw [hdm] at hD hu
    have haEq : a0 = a := Reads.functional ha0 hread
    subst haEq
    exact ⟨G, EnginePost.refl hinv, D, hD, hsc, hu, hev⟩
  · rw [evalWith_dite_neg (p := ((slot.whnf_or_domain != nbe.NONE) = true)) hhit] at h
    obtain ⟨⟨r0, self1⟩, q1, heval, h⟩ := bind_call_ok h
    obtain ⟨G1, hp1, hevOut⟩ := hEval q hleg hinv henvR hσBel (hEnvUs Δ hallow) (atCursor_of heval)
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      simp only [lift, bind_ok] at h'
      obtain ⟨⟨s1, back⟩, hidx, h'⟩ := bind_eq_ok h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      obtain ⟨hget1, rfl⟩ := vec_index_mut_usize_slot hidx
      rw [cast_u32_usize_val] at hget1
      have hs1Val : s1.val = slot.val := by
        have hsv0 : (EngineRd en).slotVal v = some slot.val := by simp [Rd.slotVal, hget]
        have hsv1 := hp1.ext.vals v slot.val hsv0
        simp only [Rd.slotVal, hget1, Option.map_some, Option.some.injEq] at hsv1
        exact hsv1
      obtain ⟨D, hD, hscD, huD, hevD⟩ := hevOut
      have hevOrigEq : evalOrigin W Δ G1.handles env1 d = evalOrigin W Δ G.handles env1 d :=
        evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin henvR)
      rw [hevOrigEq] at huD hevD
      have hRef : (evalOrigin W Δ G.handles env1 d).Refines (G.handles.val v) :=
        evalOrigin_refines_origin hallow hEnvUs hFreeD
      have hscA : ScopedBy a.Below D := fun k hk => hscD k (hBelInv k hk)
      have huVal : UsableBy (G.handles.val v) (G1.handles.val val) := huD.trans hRef
      have hevDom : Evidence W G1.locals (G.handles.val v) (.dom a D) :=
        fun Δ' hcur hΔ' => hmkDom (hevD Δ' hcur (hRef Δ' hΔ'))
      have hvOrig1 : G1.handles.val v = G.handles.val v := hp1.ghost.valOrigin hread
      have hp2 := Inv.setDomain hp1.inv hget1 (hs1Val ▸ hdomSlot) (hread.mono hp1.ext) hD hscA
        (hvOrig1.symm ▸ huVal) (hvOrig1.symm ▸ hevDom)
      exact ⟨G1, hp1.trans hp2, D, hD.mono hp2.ext, hscA, huVal, hevDom⟩

private noncomputable abbrev lamDomainMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.member

/-- `lam_domain_step` over the twin's pure member. -/
theorem lam_domain_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (fun arg => (lamDomainMember arg).evalWith cc (lamDomainMember arg).entry) q (en, v)) := by
  intro q hleg G Δ en en' v a r hinv hread hshape hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [lamDomainMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.member.eq_body] at h
  dsimp only at h
  obtain ⟨iv, hiv, h⟩ := bind_lift_ok h
  obtain ⟨slot, hslot, h⟩ := bind_lift_ok h
  have hget : en.s.vals.val[v.val]? = some slot := by
    have hg := vec_index_usize_eq hslot
    rw [← Result.ok_injective hiv, cast_u32_usize_val] at hg; exact hg
  have hsv : (EngineRd en).slotVal v = some slot.val := by simp [Rd.slotVal, hget]
  obtain ⟨s, hs, h⟩ := bind_lift_ok h
  cases hsvEq : slot.val with
  | Lam d env1 body =>
    rw [hsvEq] at hs hsv
    cases Result.ok_injective hs
    dsimp only at h
    cases hread with
    | lam hsv' henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨hEnvUs, hFreeD, _⟩ := hinv.closureOrigin.1 v d env1 body (.inl hsv)
      exact lam_domain_closure_branchP hEval hleg hinv hget (by rw [hsvEq]; rfl)
        (.lam hsv henvR) henvR (CVal.Below.lam_inv hbel) (fun _ hk => CVal.Below.lam_inv hk)
        hallow hEnvUs hFreeD (fun hd => .domLam hd) h
    | neutral hsv' _ _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | Pi d env1 body =>
    rw [hsvEq] at hs hsv
    cases Result.ok_injective hs
    dsimp only at h
    cases hread with
    | pi hsv' henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨hEnvUs, hFreeD, _⟩ := hinv.closureOrigin.1 v d env1 body (.inr hsv)
      exact lam_domain_closure_branchP hEval hleg hinv hget (by rw [hsvEq]; rfl)
        (.pi hsv henvR) henvR (CVal.Below.pi_inv hbel) (fun _ hk => CVal.Below.pi_inv hk)
        hallow hEnvUs hFreeD (fun hd => .domPi hd) h
    | neutral hsv' _ _ | lam hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | LamType d env1 body =>
    rw [hsvEq] at hs hsv
    cases Result.ok_injective hs
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    cases hread with
    | lamType hsv' hD henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨hDomUs, _, _⟩ := hinv.closureOrigin.2.1 v d env1 body hsv
      exact ⟨G, EnginePost.refl hinv, _, hD,
        fun _ hk => (CVal.Below.lamType_inv hk).1, hDomUs,
        fun _ _ _ => .domLamType⟩
    | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | _ =>
    rw [hsvEq] at hs; exact absurd hs (by simp)

private noncomputable abbrev tyValueMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member

/-- `ty_value_step` over the twin's pure member. -/
theorem ty_value_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      TyValueSpec W (fun en t =>
        atCursor (fun arg => (tyValueMember arg).evalWith cc (tyValueMember arg).entry) q (en, t)) := by
  intro q hleg G Δ en en' t tc r hinv htyR hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [tyValueMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member.eq_body] at h
  cases htyR with
  | val hread =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G, EnginePost.refl hinv, _, hread, fun _ hk => hk, LocalOrigin.Refines.refl _, rfl⟩
  | term henvR =>
    rename_i env1 e σ
    obtain ⟨G1, hp1, hevOut⟩ := hEval q hleg hinv henvR hbel hallow (atCursor_of (MBody.evalWith_call_ok h))
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok v =>
      obtain ⟨b, hb, hsc, hu, hev⟩ := hevOut
      have hOrigEq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e :=
        evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin henvR)
      rw [hOrigEq] at hu hev
      exact ⟨b, hb, hsc, hu, hev⟩

private theorem ty_pi_slow_pathP {W G Δ} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hTyValue : ∀ q, AllReplies (LegalReply cl own) q →
      TyValueSpec W (fun en t =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.index) q (en, t)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    {en en' : nbe.Engine} {q rest : Cursor pureSignature}
    {t : nbe.Ty} {tc : TyCode} {r : core.result.Result (Option nbe.Pi) nbe.Fail}
    (hleg : AllReplies (LegalReply cl own) q)
    (hinv : Inv W G Δ en) (htyR : TyRep (EngineRd en) t tc)
    (hbel : tc.Below en.d.val) (hallow : tyAllows G.handles Δ t)
    (hbody : ((MBody.call (I := Fin 150)
        (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
        (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
        Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.index (en, t)).bind fun p0 =>
      core.result.Result.rec
        (fun val =>
          (MBody.call (I := Fin 150)
            (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
            (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
            Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index (p0.2, val)).bind fun p1 =>
          MBody.lift (let (r1, self2) := p1
            match r1 with
            | core.result.Result.Ok val1 => do
              let vw ← nbe.Engine.view self2
              let v1 ← nbe.View.val vw val1
              match v1 with
              | nbe.Val.Pi _ env1 b =>
                ok (core.result.Result.Ok (some (nbe.Pi.Closure val1 env1 b)), self2)
              | nbe.Val.LamType _ _ _ =>
                ok (core.result.Result.Ok (some (nbe.Pi.Value val1)), self2)
              | _ => ok (core.result.Result.Ok none, self2)
            | core.result.Result.Err e => ok (core.result.Result.Err e, self2)))
        (fun e => MBody.lift (ok (core.result.Result.Err e, p0.2))) p0.1).evalWith cc
      ((MBody.call (I := Fin 150)
        (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
        (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
        Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.index (en, t)).bind fun p0 =>
      core.result.Result.rec
        (fun val =>
          (MBody.call (I := Fin 150)
            (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
            (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
            Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index (p0.2, val)).bind fun p1 =>
          MBody.lift (let (r1, self2) := p1
            match r1 with
            | core.result.Result.Ok val1 => do
              let vw ← nbe.Engine.view self2
              let v1 ← nbe.View.val vw val1
              match v1 with
              | nbe.Val.Pi _ env1 b =>
                ok (core.result.Result.Ok (some (nbe.Pi.Closure val1 env1 b)), self2)
              | nbe.Val.LamType _ _ _ =>
                ok (core.result.Result.Ok (some (nbe.Pi.Value val1)), self2)
              | _ => ok (core.result.Result.Ok none, self2)
            | core.result.Result.Err e => ok (core.result.Result.Err e, self2)))
        (fun e => MBody.lift (ok (core.result.Result.Err e, p0.2))) p0.1).entry q = ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok none => True
      | .Ok (some pi) =>
        ∃ T0 P, PiRep W G' (EngineRd en') pi P (tyOrigin W Δ G.handles t) ∧
          ScopedBy (fun k => tc.Below k) P ∧
          TyEvalEv W G'.locals (tyOrigin W Δ G.handles t) tc T0 ∧
          Evidence W G'.locals (tyOrigin W Δ G.handles t) (.whnf T0 P) := by
  obtain ⟨⟨r0, self1⟩, q1, htv, hbody⟩ := bind_call_ok hbody
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ htv; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, htvOut⟩ := hTyValue q hleg hinv htyR hbel hallow (atCursor_of htv)
  cases r0 with
  | Err e =>
    obtain ⟨hbody', _⟩ := MBody.evalWith_lift_ok hbody
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody')
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨T0, hvalR, hscT0, huT0, htyEv⟩ := htvOut
    have hallowTy : (tyOrigin W Δ G.handles t).Allows Δ := by
      cases htyR with
      | val _ => exact hallow
      | term _ => exact evalOrigin_allows_d hallow
    obtain ⟨⟨r1, self2⟩, q2, hwh, hbody⟩ := bind_call_ok hbody
    obtain ⟨G2, hp2, hwhOut⟩ := hWhnf q1 hq1 hp1.inv hvalR
      (hp1.sameD ▸ hscT0 en.d.val hbel) (huT0 Δ hallowTy) (atCursor_of hwh)
    have hp12 := hp1.trans hp2
    obtain ⟨hbody', _⟩ := MBody.evalWith_lift_ok hbody
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody')
      exact ⟨G2, hp12, (by receipt)⟩
    | Ok val1 =>
      obtain ⟨P, hval1R, hscP, huP, hwhEv⟩ := hwhOut
      obtain ⟨vw, hvw, hbody'⟩ := bind_eq_ok hbody'
      obtain ⟨v1, hv1, hbody'⟩ := bind_eq_ok hbody'
      obtain ⟨_, _, _, hsv1⟩ := view_val_spec hvw hv1
      have hscP' : ScopedBy (fun k => tc.Below k) P := fun k hk => hscP k (hscT0 k hk)
      have huP' : UsableBy (tyOrigin W Δ G.handles t) (G2.handles.val val1) := huP.trans huT0
      have htyEv2 : TyEvalEv W G2.locals (tyOrigin W Δ G.handles t) tc T0 := by
        cases tc with
        | val _ => exact htyEv
        | term _ _ => exact Evidence.mono_locals hp2.ghost.locals htyEv
      have hwhEv' : Evidence W G2.locals (tyOrigin W Δ G.handles t) (.whnf T0 P) :=
        fun Δ' hcur hΔ' => hwhEv Δ' hcur (huT0 Δ' hΔ')
      cases v1 with
      | Pi d env1 b =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody')
        cases hval1R with
        | pi hsv' henvR =>
          rw [hsv1] at hsv'; cases hsv'
          exact ⟨G2, hp12, T0, _, ⟨d, _, hsv1, .pi hsv1 henvR, rfl, henvR, huP'⟩,
            hscP', htyEv2, hwhEv'⟩
        | _ => simp_all
      | LamType d env1 b =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody')
        cases hval1R with
        | lamType hsv' hD henvR =>
          rw [hsv1] at hsv'; cases hsv'
          exact ⟨G2, hp12, T0, _, ⟨d, _, env1, _, b, hsv1, .lamType hsv1 hD henvR, rfl, henvR, huP'⟩,
            hscP', htyEv2, hwhEv'⟩
        | _ => simp_all
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody')
        exact ⟨G2, hp12, trivial⟩

private noncomputable abbrev tyPiMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_pi.member

/-- `ty_pi_step` over the twin's pure member. -/
theorem ty_pi_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hTyValue : ∀ q, AllReplies (LegalReply cl own) q →
      TyValueSpec W (fun en t =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.index) q (en, t)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hPackedSrc : ∀ {G Δ en vw e q out}, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e) q = ok out →
      nbe.View.impl.packed vw e = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      TyPiSpec W (fun en t =>
        atCursor (fun arg => (tyPiMember arg).evalWith cc (tyPiMember arg).entry) q (en, t)) := by
  intro q hleg G Δ en en' t tc r hinv htyR hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [tyPiMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_pi.member.eq_body] at h
  dsimp only at h
  obtain ⟨s, q0, hs, h1⟩ := MBody.evalWith_bind_ok h
  cases htyR with
  | val hread =>
    obtain ⟨hs', hq0Eq⟩ := MBody.evalWith_lift_ok hs
    subst hq0Eq
    cases Result.ok_injective hs'
    dsimp only at h1
    exact ty_pi_slow_pathP hpre hTyValue hWhnf hleg hinv (.val hread) hbel hallow h1
  | term henvR =>
    rename_i env1 e σ
    obtain ⟨vw, hvw, hs⟩ := bind_lift_ok hs
    obtain ⟨p, q1, hpT, hs⟩ := bind_body_ok hs
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hpT; exact allReplies_suffix hleg
    have hp := hPackedSrc hinv hvw hleg (bodyAt_of hpT)
    obtain ⟨hs', hq0Eq⟩ := MBody.evalWith_lift_ok hs
    subst hq0Eq
    obtain ⟨pk, hpk, hs'⟩ := bind_eq_ok hs'
    unfold scope_backend.PackedNode.impl.kind at hpk
    cases Result.ok_injective hpk
    obtain ⟨bk, hbk, hs'⟩ := bind_eq_ok hs'
    cases bk with
    | true =>
      simp only [↓reduceIte] at hs'
      obtain ⟨nd, hW, -, -, -, -, -, -, hP, -⟩ := hinv.world.packed vw e p hvw hp
      have hndW : W.node e = some (.Pi p.a p.b) := by rw [hP (packedKind_eq_true_d hbk)] at hW; exact hW
      obtain ⟨⟨d, b⟩, hbin, hs'⟩ := bind_eq_ok hs'
      unfold scope_backend.PackedNode.binary at hbin
      obtain ⟨hda, hrb⟩ := Prod.mk.inj (Result.ok_injective hbin)
      rw [hda, hrb] at hndW
      cases Result.ok_injective hs'
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      have hEnvAllow : (G.handles.env env1).Allows Δ := hallow
      have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) := by
        intro Δ' hΔ'
        unfold evalOrigin at hΔ'
        by_cases hf : HasFree W e
        · simp only [hf, ↓reduceIte] at hΔ'
          cases ho : G.handles.env env1 with
          | independent => trivial
          | dependent c =>
            rw [ho] at hEnvAllow
            change Δ'.context = c
            have hc1 : Δ.context = c := hEnvAllow
            have hc2 : Δ'.context = Δ.context := hΔ'
            omega
        · simp only [hf, ↓reduceIte] at hΔ'
          exact hΔ'
      refine ⟨G, EnginePost.refl hinv, .pi d σ b, .pi d σ b, ?_,
        fun _ hk => .pi hk,
        fun _ _ _ => .pi hndW ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩,
        fun _ _ _ => .whnfRefl⟩
      exact ⟨σ, henvR, rfl, hEnvUs,
        fun hf => ⟨Δ.context, evalOrigin_has_free (HasFree.piD hndW hf)⟩,
        fun hf => ⟨Δ.context, evalOrigin_has_free (HasFree.piB hndW hf)⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs'
      cases Result.ok_injective hs'
      dsimp only at h1
      exact ty_pi_slow_pathP hpre hTyValue hWhnf hq1 hinv (.term henvR) hbel hallow h1

private noncomputable abbrev piDomainMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_domain.member

/-- `pi_domain_step` over the twin's pure member. -/
theorem pi_domain_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env, e)))
    (hLamDomain : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      PiDomainSpec W (fun en pi =>
        atCursor (fun arg => (piDomainMember arg).evalWith cc (piDomainMember arg).entry) q (en, pi)) := by
  intro q hleg G Δ en en' pi P o r hinv hpiR hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [piDomainMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_domain.member.eq_body] at h
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henvR, rfl, hEnvUs, hFreeD, _⟩ := hpiR
    obtain ⟨G1, hp1, hevOut⟩ := hEval q hleg hinv henvR (CVal.Below.pi_inv hbel) (hEnvUs Δ hallow)
      (atCursor_of (MBody.evalWith_call_ok h))
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok dom =>
      obtain ⟨D, hD, hscD, huD, hevD⟩ := hevOut
      have hevOrigEq : evalOrigin W Δ G1.handles env1 d = evalOrigin W Δ G.handles env1 d :=
        evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin henvR)
      rw [hevOrigEq] at huD hevD
      have hRef : (evalOrigin W Δ G.handles env1 d).Refines o :=
        evalOrigin_refines_origin hallow hEnvUs hFreeD
      exact ⟨D, hD, fun k hk => hscD k (CVal.Below.pi_inv hk), huD.trans hRef,
        fun Δ' hcur hΔ' => .domPi (hevD Δ' hcur (hRef Δ' hΔ'))⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henvR, huP⟩ := hpiR
    obtain ⟨G1, hp1, hdomOut⟩ := hLamDomain q hleg hinv hpR (.inr trivial) hbel (huP Δ hallow)
      (atCursor_of (MBody.evalWith_call_ok h))
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok dom =>
      obtain ⟨D, hD, hscD, huD, hevD⟩ := hdomOut
      exact ⟨D, hD, hscD, huD.trans huP, fun Δ' hcur hΔ' => hevD Δ' hcur (huP Δ' hΔ')⟩
  | Value p =>
    obtain ⟨d, D0, env1, σ, b, hsv, hpR, rfl, henvR, huP⟩ := hpiR
    obtain ⟨G1, hp1, hdomOut⟩ := hLamDomain q hleg hinv hpR (.inr trivial) hbel (huP Δ hallow)
      (atCursor_of (MBody.evalWith_call_ok h))
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok dom =>
      obtain ⟨D, hD, hscD, huD, hevD⟩ := hdomOut
      exact ⟨D, hD, hscD, huD.trans huP, fun Δ' hcur hΔ' => hevD Δ' hcur (huP Δ' hΔ')⟩

private noncomputable abbrev piApplyMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_apply.member

/-- `pi_apply_step` over the twin's pure member. -/
theorem pi_apply_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hInstantiate : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun en p a =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (en, p, a)))
    (hPackedSrc : ∀ {G Δ en vw e q out}, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e) q = ok out →
      nbe.View.impl.packed vw e = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      PiApplySpec W (fun en pi a =>
        atCursor (fun arg => (piApplyMember arg).evalWith cc (piApplyMember arg).entry) q (en, pi, a)) := by
  intro q hleg G Δ en en' pi a P va o r hinv hpiR hreadA hPBel haBel hallowO hallowA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [piApplyMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_apply.member.eq_body] at h
  obtain ⟨s, q0, hs, h1⟩ := MBody.evalWith_bind_ok h
  cases s with
  | inr p =>
    cases pi with
    | Term _ _ _ =>
      obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective hs'
    | Closure _ _ _ =>
      obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective hs'
    | Value p0 =>
      obtain ⟨d, D0, env1, σ, b, hsv, hpR, rfl, henvR, huP⟩ := hpiR
      obtain ⟨⟨r0, self1⟩, q1, hinst, hs⟩ := bind_call_ok hs
      obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
      obtain ⟨r1, hr1, hs'⟩ := bind_eq_ok hs'
      cases Result.ok_injective hs'
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      obtain ⟨G1, hp1, hinstOut⟩ := hInstantiate q hleg hinv hpR trivial hreadA
        hPBel haBel (huP Δ hallowO) hallowA (atCursor_of hinst)
      cases r0 with
      | Err e0 =>
        unfold core.result.Result.map at hr1
        cases Result.ok_injective hr1
        exact ⟨G1, hp1, (by receipt)⟩
      | Ok val =>
        unfold core.result.Result.map nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy
          nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy.call_once nbe.Ty.Value.constructor at hr1
        simp only [bind_ok] at hr1
        cases Result.ok_injective hr1
        obtain ⟨τ, hτR, hscτ, huτ, hevτ⟩ := hinstOut
        have hjoinRef : ((G.handles.val p0).join (G.handles.val a)).Refines (o.join (G.handles.val a)) := by
          intro Δ' hΔ'
          have hoa := LocalOrigin.join_allows_refines hallowO hallowA
          exact (LocalOrigin.join_allows_refines (huP Δ' (hoa.2.1 Δ' hΔ')) (hoa.2.2 Δ' hΔ')).1
        have hallowOA : (o.join (G.handles.val a)).Allows Δ :=
          (LocalOrigin.join_allows_refines hallowO hallowA).1
        have huVal : UsableBy (o.join (G.handles.val a)) (G1.handles.val val) := huτ.trans hjoinRef
        exact ⟨G1, hp1, .val τ, .val hτR, fun k hP hva => hscτ k ⟨hP, hva⟩,
          huVal, huVal Δ hallowOA,
          fun _ T hgrow hEq Δ' hcur hΔ' => hEq ▸ Evidence.mono_locals hgrow hevτ Δ' hcur (hjoinRef Δ' hΔ')⟩
  | inl p =>
    rcases p with ⟨env1, b⟩
    have hpre : q0 = q ∧ ∃ d σ, EnvRep (EngineRd en) env1 σ ∧ P = .pi d σ b ∧
        UsableBy o (G.handles.env env1) ∧ (HasFree W b → ∃ c, o = .dependent c) := by
      cases pi with
      | Term env0 d0 b0 =>
        obtain ⟨hs', hq0Eq⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective hs'
        obtain ⟨σ, henvR, rfl, hEnvUs, _, hFreeB⟩ := hpiR
        exact ⟨hq0Eq, d0, σ, henvR, rfl, hEnvUs, hFreeB⟩
      | Closure p0 env0 b0 =>
        obtain ⟨hs', hq0Eq⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective hs'
        obtain ⟨d, σ, hsv, hpR, rfl, henvR, huP⟩ := hpiR
        obtain ⟨hEnvUsP, _, hFreeBP⟩ := hinv.closureOrigin.1 p0 d env1 b (.inr hsv)
        refine ⟨hq0Eq, d, σ, henvR, rfl, hEnvUsP.trans huP, fun hf => ?_⟩
        obtain ⟨c, hpc⟩ := hFreeBP hf
        cases ho : o with
        | independent =>
          have hfalse := huP { Δ with context := c + 1 } (by rw [ho]; trivial)
          rw [hpc] at hfalse
          change c + 1 = c at hfalse
          omega
        | dependent c0 => exact ⟨c0, rfl⟩
      | Value p0 =>
        obtain ⟨⟨r0, self1⟩, q1, hinst, hs⟩ := bind_call_ok hs
        obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
        obtain ⟨_, _, hs'⟩ := bind_eq_ok hs'
        cases Result.ok_injective hs'
    obtain ⟨rfl, d, σ, henvR, rfl, hEnvUs, hFreeB⟩ := hpre
    have hoa := LocalOrigin.join_allows_refines hallowO hallowA
    obtain ⟨vw, hvw, h1⟩ := bind_lift_ok h1
    obtain ⟨bp, q1, hbpT, h1⟩ := bind_body_ok h1
    have hbp := hPackedSrc hinv hvw hleg (bodyAt_of hbpT)
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h1
    obtain ⟨pm, hpm, h'⟩ := bind_eq_ok h'
    obtain ⟨sb, hsb, h'⟩ := bind_eq_ok h'
    unfold scope_backend.PackedNode.meta at hpm
    cases Result.ok_injective hpm
    unfold scope_backend.PackedMeta.short_bound at hsb
    cases Result.ok_injective hsb
    by_cases hsb0 : bp.rng = 0#u16
    · simp only [hsb0, ↓reduceIte] at h'
      obtain ⟨v1, hv1, h'⟩ := bind_eq_ok h'
      obtain ⟨ei, hei, h'⟩ := bind_eq_ok h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      have hAvoid : ∀ i, Avoids W b i :=
        hinv.world.packedShortBoundZero vw b bp hvw hbp (by rw [← hsb0]; rfl)
      obtain ⟨heiR, heiInd, _⟩ := view_root_of_spec_restrict hinv hv1 henvR hei
      refine ⟨G, EnginePost.refl hinv, .term (CEnv.mk σ.substOpt []) b, .term heiR,
        fun _ _ _ => CEnv.Below.root, ?_, ?_, ?_⟩
      · exact evalOrigin_refines_join_d hallowO hallowA hEnvUs hFreeB
          (fun Δ' _ => by rw [heiInd]; trivial)
      · change (G.handles.env ei).Allows Δ
        rw [heiInd]; trivial
      · intro L' T _ hevT Δ' hcur hΔ'
        have hAg : Agree W b (CEnv.mk σ.substOpt []) (σ.push va) :=
          ⟨rfl, fun i hna => absurd (hAvoid i) hna⟩
        have hRs : (CEnv.mk σ.substOpt []).Restricts (σ.push va) :=
          ⟨rfl, fun i x hx => by
            change Option.join (([] : List (Option CVal))[i]?) = some x at hx
            simp at hx⟩
        exact .instPi (Derives.eval_agree (hevT Δ' hcur hΔ') rfl hAg hRs)
    · simp only [hsb0, ↓reduceIte] at h'
      obtain ⟨pk, hpk, h'⟩ := bind_eq_ok h'
      unfold scope_backend.PackedNode.impl.kind at hpk
      cases Result.ok_injective hpk
      obtain ⟨bk, hbk, h'⟩ := bind_eq_ok h'
      cases bk with
      | true =>
        simp only [↓reduceIte] at h'
        have hkB : bp.kind = .Bound := packedKind_eq_true_d hbk
        obtain ⟨nd, hW, hB, -⟩ := hinv.world.packed vw b bp hvw hbp
        have hWb : W.node b = some (.Bound bp.a) := by rw [hB hkB] at hW; exact hW
        obtain ⟨i1, hi1, h'⟩ := bind_eq_ok h'
        unfold scope_backend.PackedNode.unary at hi1
        cases Result.ok_injective hi1
        by_cases hz : bp.a = 0#u32
        · simp only [hz, ↓reduceIte] at h'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          refine ⟨G, EnginePost.refl hinv, .val va, .val hreadA, fun _ _ hva => hva,
            hoa.2.2, hallowA, ?_⟩
          intro L' T _ hT Δ' hcur hΔ'
          change T = va at hT
          subst hT
          rw [hz] at hWb
          exact .instPi (.bound hWb (CEnv.cell_push_zero σ T))
        · simp only [hz, ↓reduceIte] at h'
          obtain ⟨i2, hi2, h'⟩ := bind_eq_ok h'
          have hi2Val : i2.val + 1 = bp.a.val := by
            have hne : bp.a.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq (by simpa using h0))
            have hge : (1#u32 : U32).val ≤ bp.a.val := by change 1 ≤ bp.a.val; omega
            have hsub := Leap.Refinement.Models.uscalar_wrapping_sub_val bp.a 1#u32 hge
            rw [← Result.ok_injective hi2]
            have hval : (bp.a.wrapping_sub 1#u32).val = bp.a.val - 1 := hsub
            omega
          obtain ⟨⟨rl, en1⟩, hlk, h'⟩ := bind_eq_ok h'
          obtain ⟨hpL, hokL⟩ := engine_lookup_d hinv henvR hlk
          cases rl with
          | Err e =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
            exact ⟨G, hpL, (by receipt)⟩
          | Ok val =>
            obtain ⟨hen1, hcellH, τ, hcell, hτR⟩ := hokL val rfl
            subst en1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
            have huV : UsableBy (G.handles.env env1) (G.handles.val val) :=
              hinv.envOrigin env1 σ i2.val val henvR hcellH
            refine ⟨G, EnginePost.refl hinv, .val τ, .val hτR,
              fun k hP _ => CEnv.Below.cell (CVal.Below.pi_inv hP) hcell,
              huV.trans (hEnvUs.trans hoa.2.1), huV Δ (hEnvUs Δ hallowO), ?_⟩
            intro L' T _ hT Δ' hcur hΔ'
            change T = τ at hT
            subst hT
            exact .instPi (.bound hWb (by rw [← hi2Val, CEnv.cell_push_succ]; exact hcell))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h'
        obtain ⟨⟨ei, self1⟩, hext, h'⟩ := bind_eq_ok h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        obtain ⟨G1, hp1, heiR, huEi⟩ := hinv.of_extend henvR hreadA (hEnvUs Δ hallowO) hallowA hext
        have hEnvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin henvR
        have hAOrig1 : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin hreadA
        have hRef : (evalOrigin W Δ G1.handles ei b).Refines (o.join (G.handles.val a)) := by
          rw [← hAOrig1]
          exact evalOrigin_refines_join_d hallowO (hAOrig1.symm ▸ hallowA)
            (hEnvOrig1.symm ▸ hEnvUs) hFreeB (hEnvOrig1.symm ▸ hAOrig1.symm ▸ huEi)
        have hallowEi : (G1.handles.env ei).Allows Δ :=
          huEi Δ (LocalOrigin.join_allows_refines (hEnvUs Δ hallowO) hallowA).1
        exact ⟨G1, hp1, .term (σ.push va) b, .term heiR,
          fun _ hP hva => CEnv.Below.push (CVal.Below.pi_inv hP) hva,
          hRef, hallowEi, fun _ T _ hevT Δ' hcur hΔ' => .instPi (hevT Δ' hcur hΔ')⟩

private noncomputable abbrev instantiateMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.member

/-- `instantiate_step` over the twin's pure member. -/
theorem instantiate_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEvalUnderArgs : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsSpec W (fun en env e args =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index) q (en, env, e, args)))
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en env e check1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, env, e, check1))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun en p a =>
        atCursor (fun arg => (instantiateMember arg).evalWith cc (instantiateMember arg).entry) q (en, p, a)) := by
  intro q hleg G Δ en en' p a vp va r hinv hpR hpi haR hpBel haBel hallowP hallowA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [instantiateMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.member.eq_body] at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Pi d env1 body =>
    cases hpR with
    | pi hsv' henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨key, hkey, h⟩ := bind_lift_ok h
      obtain ⟨o, ho, h⟩ := bind_lift_ok h
      cases o with
      | some v2 =>
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
        have hhas := lossy_get_has ho
        obtain ⟨p0, a0, vp0, va0, vr, hkEq, hp0, ha0, hv2, hsc, hu, hev⟩ :=
          hinv.cache.insts key v2 hhas
        obtain ⟨hpEq, haEq⟩ := pack_inj (hkEq.symm.trans (pack_val hkey))
        subst hpEq; subst haEq
        have hvpEq : vp0 = _ := Reads.functional hp0 (.pi hsv henvR)
        have hvaEq : va0 = va := Reads.functional ha0 haR
        subst hvpEq; subst hvaEq
        exact ⟨G, EnginePost.refl hinv, vr, hv2, hsc, hu, hev⟩
      | none =>
        obtain ⟨hEnvUs, _, hFreeB⟩ := hinv.closureOrigin.1 p d env1 body (.inr hsv)
        have hoa := LocalOrigin.join_allows_refines hallowP hallowA
        obtain ⟨sl, hsl, h⟩ := bind_lift_ok h
        have hslVal : sl.val = [a] := by
          rw [← Result.ok_injective hsl]; simp [Array.to_slice, Array.make]
        obtain ⟨⟨r0, self1⟩, q1, heval, h⟩ := bind_call_ok h
        obtain ⟨G2, hp2, hevOut⟩ := hEvalUnderArgs q hleg (o := (G.handles.val p).join (G.handles.val a))
          (as_ := [va]) hinv henvR (CVal.Below.pi_inv hpBel) (by rw [hslVal]; exact .cons haR .nil)
          (by intro x hx; simp at hx; subst hx; exact haBel) hoa.1 (hEnvUs.trans hoa.2.1)
          (by intro u hu; rw [hslVal] at hu; simp at hu; subst hu; exact hoa.2.2)
          (fun hf => by
            obtain ⟨c, hcp⟩ := hFreeB hf
            exact ⟨c, by rw [hcp]; cases G.handles.val a <;> rfl⟩) (atCursor_of heval)
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        cases r0 with
        | Err e0 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          exact ⟨G2, hp2, (by receipt)⟩
        | Ok val =>
          obtain ⟨l', hl', h'⟩ := bind_eq_ok h'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
          obtain ⟨vr, hvr, hscVr, huVr, hevVr⟩ := hevOut
          have hscInst : ScopedBy (fun k => (CVal.pi d _ body).Below k ∧ va.Below k) vr :=
            fun k ⟨hP, hva⟩ => hscVr k (CEnv.Below.push (CVal.Below.pi_inv hP) hva)
          have hevInst : Evidence W G2.locals ((G.handles.val p).join (G.handles.val a))
              (.inst (.pi d _ body) va vr) :=
            fun Δ' hcur hΔ' => .instPi (hevVr Δ' hcur hΔ')
          have hPOrig2 : G2.handles.val p = G.handles.val p := hp2.ghost.valOrigin (.pi hsv henvR)
          have hAOrig2 : G2.handles.val a = G.handles.val a := hp2.ghost.valOrigin haR
          have hp3 := Inv.setInsts hp2.inv hl' (pack_val hkey)
            ((Reads.pi hsv henvR).mono hp2.ext) (haR.mono hp2.ext) hvr hscInst
            (hPOrig2.symm ▸ hAOrig2.symm ▸ huVr) (hPOrig2.symm ▸ hAOrig2.symm ▸ hevInst)
          exact ⟨G2, hp2.trans hp3, vr, hvr.mono hp3.ext, hscInst, huVr, hevInst⟩
    | neutral hsv' _ _ | lam hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | LamType d env1 body =>
    cases hpR with
    | lamType hsv' hD henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨_, hEnvUs, hFreeB⟩ := hinv.closureOrigin.2.1 p d env1 body hsv
      obtain ⟨⟨env2, self1⟩, hext, h⟩ := bind_lift_ok h
      obtain ⟨G1, hp1, henv2R, huEnv2⟩ :=
        hinv.of_extend henvR haR (hEnvUs Δ hallowP) hallowA hext
      have hallowEnv2 : (G1.handles.env env2).Allows Δ :=
        huEnv2 Δ (LocalOrigin.join_allows_refines (hEnvUs Δ hallowP) hallowA).1
      obtain ⟨G2, hp2, hinfOut⟩ := hInfer q hleg hp1.inv henv2R
        (hp1.sameD ▸ CEnv.Below.push (CVal.Below.lamType_inv hpBel).2 haBel) hallowEnv2
        (atCursor_of (MBody.evalWith_call_ok h))
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok val =>
        obtain ⟨vr, hvr, hscVr, huVr, hevVr⟩ := hinfOut
        simp only [Bool.false_eq_true, ↓reduceIte] at hevVr
        have hPOrig1 : G1.handles.val p = G.handles.val p :=
          hp1.ghost.valOrigin (.lamType hsv hD henvR)
        have hAOrig1 : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin haR
        have hEnvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin henvR
        have hRef : (evalOrigin W Δ G1.handles env2 body).Refines
            ((G.handles.val p).join (G.handles.val a)) := by
          rw [← hPOrig1, ← hAOrig1]
          exact evalOrigin_refines_join_d (hPOrig1.symm ▸ hallowP) (hAOrig1.symm ▸ hallowA)
            (hPOrig1.symm ▸ hEnvOrig1.symm ▸ hEnvUs) (fun hf => by rw [hPOrig1]; exact hFreeB hf)
            (hEnvOrig1.symm ▸ hAOrig1.symm ▸ huEnv2)
        exact ⟨vr, hvr,
          fun k ⟨hP, hva⟩ => hscVr k (CEnv.Below.push (CVal.Below.lamType_inv hP).2 hva),
          huVr.trans hRef,
          fun Δ' hcur hΔ' => .instLamType (hevVr Δ' hcur (hRef Δ' hΔ'))⟩
    | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | _ =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    exact absurd h' (by simp)

end Layered.Nbe.Physical
