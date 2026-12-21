import Layered.Nbe.Sound.ProjectionAndEtaRules
import Metalean.Checker.Value.SubstCongr

/-!
# Soundness Preservation — Evaluation, Spine Application, Domains, Heads, Levels & Props

Proves `SoundnessMotive` preservation for 24 `Derives` constructors against `Layered.Nbe.Motives`:
- Evaluation & Spine Application: `bound`, `free`, `sort`, `nat`, `str`, `letE`, `proj`,
  `applySpineNil`, `applySpineCons`
- Domains, ConstType & Inst: `domLam`, `domPi`, `domLamType`, `constType`, `instPi`
- Head Typing: `headRigid`, `headLoc`, `headConst`, `headProj`
- Levels & Props: `levelSort`, `levelPi`, `levelNeutral`, `propSort`, `propPi`, `propYes`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)
open Leap.SessionTheory (canonicalProjTerm_typing_inv)

namespace Layered.Nbe.Sound

/-! ### Local avoidance, `Below`, and `Defeq` helpers -/

private theorem Avoids.let_val {W : World} {e t v b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Let t v b)) (h : Avoids W e i) : Avoids W v i := by
  cases h with
  | letE h1 _ hv _ => rw [hnd] at h1; cases h1; exact hv
  | _ => simp_all

private theorem Avoids.let_body {W : World} {e t v b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Let t v b)) (h : Avoids W e i) : Avoids W b (i + 1) := by
  cases h with
  | letE h1 _ _ hb => rw [hnd] at h1; cases h1; exact hb
  | _ => simp_all

private theorem Avoids.proj_recv {W : World} {e n f s : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Proj n f s)) (h : Avoids W e i) : Avoids W s i := by
  cases h with
  | proj h1 hs => rw [hnd] at h1; cases h1; exact hs
  | _ => simp_all

private theorem CEnv.Below.cell {σ : CEnv} {d i : Nat} {v : CVal}
    (hσ : σ.Below d) (hcell : σ.cell i = some v) : v.Below d := by
  cases σ with
  | mk s cs =>
    cases hσ with
    | mk hc =>
      simp only [CEnv.cell, CEnv.cells] at hcell
      cases hget : cs[i]? with
      | none => simp [hget] at hcell
      | some opt =>
        simp [hget] at hcell
        subst hcell
        exact hc v (List.mem_of_getElem? hget)

/-! ### 1. Evaluation Rules (`bound`, `free`, `sort`, `nat`, `str`, `letE`, `proj`) -/

theorem sound_bound {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv} {e i : Std.U32} {v : CVal}
    (hnd : W.node e = some (.Bound i))
    (hcell : σ.cell i.val = some v) :
    SoundnessMotive W g Δ (.eval σ e v) := by
  refine ⟨fun c hc => .ofKey (.inr (.inl (CEnvNames.of_cell hcell hc))),
    fun L hL d n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' _ _ _ hσB _ hσ hden _ _ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @bound _ _ _ _ _ idx hlt hnd' =>
    rw [hLnd] at hnd'; cases hnd'
    have hnotAv : ¬ Avoids W e i.val := fun hav => by
      cases hav with
      | bound h1 hne => rw [hnd] at h1; cases h1; exact hne rfl
      | _ => simp_all
    obtain ⟨v', hcell', hrep'⟩ := hσ.2.2.2 i.val hlt hnotAv
    rw [hcell] at hcell'; cases hcell'
    refine ⟨CEnv.Below.cell hσB hcell, sub ⟨k - 1 - i.val, by omega⟩, hrep', fun T hT => ?_⟩
    exact hT
  | _ => simp_all

theorem sound_free {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv} {e i : Std.U32}
    {lid : Nat} {l : LocalCode}
    (hnd : W.node e = some (.Free i))
    (hloc : Δ.locals lid = some l) (hidx : l.index = i.val) :
    SoundnessMotive W g Δ (.eval σ e (l.code lid)) := by
  refine ⟨fun c hc => ?_,
    fun L hL d n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' _ _ hlocOK _ hfm _ hden _ _ => ?_⟩
  · cases l with
    | mk idx lty lval =>
      cases hc with
      | neuHead hh =>
        cases hh with
        | locTy hty => exact .ofKey (.inl ⟨_, _, hloc, .inl hty⟩)
        | locVal hv => exact .ofKey (.inl ⟨_, _, hloc, .inr ⟨_, rfl, hv⟩⟩)
      | neuSpine hm _ => cases hm
  · have hLnd := hL.nodesAgree e _ hnd
    cases hden with
    | @free _ _ _ _ _ fv v hnd' hφ =>
      rw [hLnd] at hnd'; cases hnd'
      have hγx : ρ.loc i.val = some (sub v) := hfm i v hφ
      have hγidx : ρ.loc l.index = some (sub v) := hidx ▸ hγx
      obtain ⟨htyB0, ⟨T, htyRep, hsubT⟩, _⟩ := hlocOK lid l (sub v) hloc hγidx
      have hcodeB : (l.code lid).Below d :=
        .neutral (.loc (htyB0.mono (Nat.zero_le d))) (fun _ hm => by cases hm)
      have hcodeRep : RepC W L Γ ρ (l.code lid) (sub v) :=
        .neutral (args' := []) (.loc hγidx htyRep hsubT) rfl (fun _ hi => by cases hi)
      refine ⟨hcodeB, sub v, hcodeRep, fun T' hT => ?_⟩
      exact hT
    | _ => simp_all

theorem sound_sort {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv} {e j : Std.U32}
    {u : Lvl} {v : CVal}
    (hnd : W.node e = some (.«Sort» j))
    (hlv : W.level j = some u)
    (hv : v = .sort (u.under σ)) :
    SoundnessMotive W g Δ (.eval σ e v) := by
  subst hv
  refine ⟨(fun _ hc => by cases hc),
    fun L hL d n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' _ _ _ _ _ hσ hden _ _ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @sort _ _ _ _ _ l' u' hnd' huden =>
    rw [hLnd] at hnd'; cases hnd'
    have hraw := hL.levelsAgree j u hlv
    have hlvd := UnivDenotes_lvlDenotes huden hraw
    have hinst := LvlDenotes.inst hσ.1 hlvd
    refine ⟨.sort, .sort (u'{ls}), .sort hinst, fun T hT => ?_⟩
    exact hT
  | _ => simp_all

theorem sound_nat {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv} {e : Std.U32}
    {k : num_bigint.biguint.BigUint}
    (hnd : W.node e = some (.Nat k)) :
    SoundnessMotive W g Δ (.eval σ e (.nat k.val)) := by
  refine ⟨(fun _ hc => by cases hc),
    fun L hL d n Γ ρ ps₀ hnd₀ k' m Ξ φ ls sub e' _ _ _ _ _ _ hden _ _ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @natLit _ _ _ _ _ k0 t hnd' hlit =>
    rw [hLnd] at hnd'; cases hnd'
    have hlit' : litN L.E L.B k.val = some (t{ls}) := litN_instL ls hlit
    refine ⟨.nat, (t{ls}).wkClosed, .nat hlit', fun T hT => ?_⟩
    rw [Expr.wkClosed_instL_subst] at hT ⊢
    exact hT
  | _ => simp_all

theorem sound_str {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv} {e : Std.U32}
    {s : String}
    (hnd : W.node e = some (.Str s)) :
    SoundnessMotive W g Δ (.eval σ e (.str e)) := by
  refine ⟨(fun _ hc => by cases hc),
    fun L hL d n Γ ρ ps₀ hnd₀ k' m Ξ φ ls sub e' _ _ _ _ _ _ hden _ _ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @strLit _ _ _ _ _ s0 t hnd' hlit =>
    rw [hLnd] at hnd'; cases hnd'
    have hlit' : litS L.E L.B s = some (t{ls}) := litS_instL ls hlit
    refine ⟨.str, (t{ls}).wkClosed, .str hnd hlit', fun T hT => ?_⟩
    rw [Expr.wkClosed_instL_subst] at hT ⊢
    exact hT
  | _ => simp_all

theorem sound_letE {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv}
    {e t v b : Std.U32} {x r : CVal}
    (hnd : W.node e = some (.Let t v b))
    (ihV : SoundnessMotive W g Δ (.eval σ v x))
    (ihB : SoundnessMotive W g Δ (.eval (σ.push x) b r)) :
    SoundnessMotive W g Δ (.eval σ e r) := by
  have hfoot : ∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.eval σ e r)) c := by
    intro c hc
    refine (ihB.1 c hc).mono ?_
    rintro y (hy | hy | hy)
    · exact .ofKey (.inl hy)
    · rcases CEnvNames.of_push hy with hy | hy
      · exact (ihV.1 y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | hz
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.letVal hnd hz)))
      · exact .ofKey (.inr (.inl hy))
    · exact .ofKey (.inr (.inr (.letBody hnd hy)))
  refine ⟨hfoot, fun L hL d n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @letE _ _ _ _ _ _ _ _ t' v' b' hnd' _ hvden hbden =>
    rw [hLnd] at hnd'; cases hnd'
    have ⟨hvpt, hbpt⟩ : ExprProjTeleOK L.E L.B L.nodes v v' ∧ ExprProjTeleOK L.E L.B L.nodes b b' := by
      cases hpt with
      | letE hnd2 _ hv2 hb2 => rw [hLnd] at hnd2; cases hnd2; exact ⟨hv2, hb2⟩
      | _ => simp_all
    have hLV : WorldAgreesC W g (Form.inputNames W Δ (.eval σ v x)) L :=
      hL.of_sub (fun z hz => by
        rcases hz with hz | hz | hz
        · exact .inl hz
        · exact .inr (.inl hz)
        · exact .inr (.inr (.letVal hnd hz)))
    have hLB : WorldAgreesC W g (Form.inputNames W Δ (.eval (σ.push x) b r)) L := by
      refine hL.mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · rcases CEnvNames.of_push hy with hy | hy
        · exact (ihV.1 y hy).of_sub (fun z hz => by
            rcases hz with hz | hz | hz
            · exact .inl hz
            · exact .inr (.inl hz)
            · exact .inr (.inr (.letVal hnd hz)))
        · exact .ofKey (.inr (.inl hy))
      · exact .ofKey (.inr (.inr (.letBody hnd hy)))
    obtain ⟨T₀, hT₀⟩ := hty
    simp only [Expr.inst_letE, Expr.subst_letE] at hT₀
    have hzeta := WHRed.zeta_defeq L.hE hΓ hT₀
    rw [Expr.subst_lift_inst] at hzeta
    obtain ⟨_, _, hvTy, _, _⟩ := Defeq.letE_inv hT₀ hΓ
    have hσV : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W v i) :=
      hσ.mono (fun _ hi hav => hi (Avoids.let_val hnd hav))
    obtain ⟨hxB, x', hxRep, hxEq⟩ :=
      ihV.2 L hLV d Γ ρ ps₀ hnd₀ k Ξ φ ls sub v' hΓ hρ hloc hσB hfm hσV hvden hvpt ⟨_, hvTy⟩
    have hxEq' := hxEq _ hvTy
    have hσB' : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W b (i + 1)) :=
      hσ.mono (fun _ hi hav => hi (Avoids.let_body hnd hav))
    have hpushRep := hσB'.push (sup := fun i => ¬ Avoids W b i) hxRep ⟨_, hxEq'.right⟩
    have hsubEq : L.E[Γ] ⊢ (b'{ls}).subst (sub.extend ((v'{ls}).subst sub)) ≡
        (b'{ls}).subst (sub.extend x') : T₀ :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ (fun w => by
        cases w using Fin.lastCases with
        | last => rw [Subst.extend_last, Subst.extend_last]; exact .inr ⟨_, hxEq'⟩
        | cast w0 => rw [Subst.extend_castSucc, Subst.extend_castSucc]; exact .inl rfl) hzeta.right
    obtain ⟨hrB, r', hrRep, hrEq⟩ :=
      ihB.2 L hLB d Γ ρ ps₀ hnd₀ (k + 1) (Ξ.snocLet t' v') (Leap.EndStatement.liftFree φ)
        ls (sub.extend x') b'
        hΓ hρ hloc (hσB.push hxB) (FreeMapSound.extend x' hfm) hpushRep hbden hbpt ⟨T₀, hsubEq.right⟩
    refine ⟨hrB, r', hrRep, fun T hT => ?_⟩
    simp only [Expr.inst_letE, Expr.subst_letE] at hT ⊢
    have h1 := WHRed.zeta_defeq L.hE hΓ hT
    rw [Expr.subst_lift_inst] at h1
    have h2 := Defeq.retype L.hE hΓ hsubEq h1.right
    exact h1.trans (h2.trans (hrEq T h2.right))
  | _ => simp_all

theorem sound_proj {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv}
    {e owner : Std.U32} {idx : Std.U32} {s : Std.U32} {S R : CVal}
    (hnd : W.node e = some (.Proj owner idx s))
    (ihS : SoundnessMotive W g Δ (.eval σ s S))
    (ihR : SoundnessMotive W g Δ (.project S owner idx.val R)) :
    SoundnessMotive W g Δ (.eval σ e R) := by
  have hfoot : ∀ c, CValNames W.node R c → CFootprint W g (Form.inputNames W Δ (.eval σ e R)) c := by
    intro c hc
    refine (ihR.1 c hc).mono ?_
    rintro x (hx | hx | rfl)
    · exact .ofKey (.inl hx)
    · exact (ihS.1 x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.projRecv hnd hy)))
    · exact .ofKey (.inr (.inr (.projOwner hnd)))
  refine ⟨hfoot, fun L hL d n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @proj ι η _ _ _ _ _ _ _ _ s' occ sSort c hi lsP v ps_raw fieldIdx dec
      hnd' hres hco hdec hc_uniq hlt hfi hsden _ hst hGP =>
    rw [hLnd] at hnd'; cases hnd'
    obtain ⟨hspt, hprojpt⟩ := ExprProjTeleOK.proj_inv hLnd hres hco hdec hc_uniq hpt
    have hLS : WorldAgreesC W g (Form.inputNames W Δ (.eval σ s S)) L :=
      hL.of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.projRecv hnd hy)))
    have hLR : WorldAgreesC W g (Form.inputNames W Δ (.project S owner idx.val R)) L := by
      refine hL.mono ?_
      rintro x (hx | hx | rfl)
      · exact .ofKey (.inl hx)
      · exact (ihS.1 x hx).of_sub (fun y hy => by
          rcases hy with hy | hy | hy
          · exact .inl hy
          · exact .inr (.inl hy)
          · exact .inr (.inr (.projRecv hnd hy)))
      · exact .ofKey (.inr (.inr (.projOwner hnd)))
    obtain ⟨T₀, hT₀⟩ := hty
    have htermEq :
        ((Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
          sSort c hi lsP v ps_raw fieldIdx s'){ls}).subst sub =
        Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
          sSort c hi (fun j => (lsP j){ls}) (v{ls}) (fun p => ((ps_raw p){ls}).subst sub)
          fieldIdx ((s'{ls}).subst sub) := by
      rw [Metalean.Checker.Value.canonicalProjTerm_instL,
          Metalean.Checker.Value.canonicalProjTerm_subst]
    rw [htermEq] at hT₀
    have hGP' : Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
        sSort c hi (fun j => (lsP j){ls}) (v{ls}) fieldIdx := (hfi ▸ hGP.1).instL ls
    obtain ⟨hps_ty, hs_ind⟩ := canonicalProjTerm_typing_inv L.hE hT₀
    have hσS : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W s i) :=
      hσ.mono (fun _ hi hav => hi (Avoids.proj_recv hnd hav))
    obtain ⟨hSB, S', hSRep, hSEq⟩ :=
      ihS.2 L hLS d Γ ρ ps₀ hnd₀ k Ξ φ ls sub s' hΓ hρ hloc hσB hfm hσS hsden hspt ⟨_, hs_ind⟩
    have hSEq' := hSEq _ hs_ind
    let pS' := Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
      sSort c hi (fun j => (lsP j){ls}) (v{ls}) (fun p => ((ps_raw p){ls}).subst sub)
      fieldIdx S'
    have hpRep : CHeadRep W L Γ ρ (.proj owner idx.val S) pS' :=
      .proj hres hco hdec hc_uniq hlt hfi hSRep hSEq'.right hst hGP' (PropProjTelescopeOK.instLevel ls hprojpt)
    have hpCongr : L.E[Γ] ⊢ Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
        sSort c hi (fun j => (lsP j){ls}) (v{ls}) (fun p => ((ps_raw p){ls}).subst sub)
        fieldIdx ((s'{ls}).subst sub) ≡ pS' :
        (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs)
          sSort c hi (fun j => (lsP j){ls}) (fun p => ((ps_raw p){ls}).subst sub) fieldIdx).inst
          ((s'{ls}).subst sub) :=
      hGP'.congr L.hE hps_ty hSEq'
    obtain ⟨hRB, R', hRRep, hREq⟩ :=
      (ihR.2 L hLR d Γ ρ hΓ hρ hloc hSB).2 pS' hpRep ⟨_, hpCongr.right⟩
    refine ⟨hRB, R', hRRep, fun T hT => ?_⟩
    rw [htermEq] at hT ⊢
    have h1 := Defeq.retype L.hE hΓ hpCongr hT
    exact h1.trans (hREq T h1.right)
  | _ => simp_all

/-! ### 2. Spine Application (`applySpineNil`, `applySpineCons`) -/

theorem sound_applySpineNil {W : World} {g : GenContextC} {Δ : Ctx} {f : CVal} :
    SoundnessMotive W g Δ (.applySpine f List.nil f) := by
  refine ⟨fun _ hc => .ofKey (.inr (.inl hc)),
    fun L _ d n Γ ρ f' args' _ _ _ hfB _ hfRep hargsRep _ => ?_⟩
  cases hargsRep
  exact ⟨hfB, f', hfRep, fun _ hT => hT⟩

theorem sound_applySpineCons {W : World} {g : GenContextC} {Δ : Ctx}
    {f a f' : CVal} {args : List CVal} {r : CVal}
    (ih1 : SoundnessMotive W g Δ (.apply f a f'))
    (ih2 : SoundnessMotive W g Δ (.applySpine f' args r)) :
    SoundnessMotive W g Δ (.applySpine f (a :: args) r) := by
  have hfoot : ∀ c, CValNames W.node r c →
      CFootprint W g (Form.inputNames W Δ (.applySpine f (a :: args) r)) c := by
    intro c hc
    refine (ih2.1 c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · exact (ih1.1 x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr ⟨_, List.mem_cons_self, hy⟩))
    · exact .ofKey (.inr (.inr ⟨v, List.mem_cons_of_mem _ hv, hxv⟩))
  refine ⟨hfoot, fun L hL d n Γ ρ fe args' hΓ hρ hloc hfB hargsB hfRep hargsRep hty => ?_⟩
  cases args' with
  | nil => cases hargsRep
  | cons ae rest' =>
    cases hargsRep with
    | cons haRep hrestRep =>
    have hL1 : WorldAgreesC W g (Form.inputNames W Δ (.apply f a f')) L :=
      hL.of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr ⟨_, List.mem_cons_self, hy⟩))
    have hL2 : WorldAgreesC W g (Form.inputNames W Δ (.applySpine f' args r)) L := by
      refine hL.mono ?_
      rintro x (hx | hx | ⟨v, hv, hxv⟩)
      · exact .ofKey (.inl hx)
      · exact (ih1.1 x hx).of_sub (fun y hy => by
          rcases hy with hy | hy | hy
          · exact .inl hy
          · exact .inr (.inl hy)
          · exact .inr (.inr ⟨_, List.mem_cons_self, hy⟩))
      · exact .ofKey (.inr (.inr ⟨v, List.mem_cons_of_mem _ hv, hxv⟩))
    obtain ⟨T₀, hT₀⟩ := hty
    have hT₀' : L.E[Γ] ⊢ applyArgs (.app fe ae) rest' : T₀ := hT₀
    obtain ⟨⟨_, hheadTy⟩, _⟩ := applyArgs_typed_parts hT₀'
    have haB : a.Below d := hargsB a List.mem_cons_self
    have hrestB : ∀ x ∈ args, x.Below d := fun x hx => hargsB x (List.mem_cons_of_mem _ hx)
    obtain ⟨hf'B, f'e, hf'Rep, hf'Eq⟩ :=
      ih1.2 L hL1 d Γ ρ fe ae hΓ hρ hloc hfB haB hfRep haRep ⟨_, hheadTy⟩
    have hheadEq : L.E[Γ] ⊢ applyArgs (.app fe ae) rest' ≡ applyArgs f'e rest' : T₀ :=
      Defeq.applyArgs_head_congr L.hE hΓ (hf'Eq _ hheadTy) hT₀'
    obtain ⟨hrB, re, hrRep, hrEq⟩ :=
      ih2.2 L hL2 d Γ ρ f'e rest' hΓ hρ hloc hf'B hrestB hf'Rep hrestRep ⟨T₀, hheadEq.right⟩
    refine ⟨hrB, re, hrRep, fun T hT => ?_⟩
    have hT' : L.E[Γ] ⊢ applyArgs (.app fe ae) rest' : T := hT
    have h1 := Defeq.applyArgs_head_congr L.hE hΓ (hf'Eq _ hheadTy) hT'
    exact h1.trans (hrEq T h1.right)

/-! ### 3. Binder Domains, `constType`, and `instPi` -/

theorem sound_domLam {W : World} {g : GenContextC} {Δ : Ctx}
    {dom : Std.U32} {σ : CEnv} {body : Std.U32} {D : CVal}
    (ih : SoundnessMotive W g Δ (.eval σ dom D)) :
    SoundnessMotive W g Δ (.dom (.lam dom σ body) D) := by
  have hfoot : ∀ c, CValNames W.node D c →
      CFootprint W g (Form.inputNames W Δ (.dom (.lam dom σ body) D)) c := by
    intro c hc
    refine (ih.1 c hc).of_sub ?_
    rintro x (hx | hx | hx)
    · exact .inl hx
    · exact .inr (.lamEnv hx)
    · exact .inr (.lamDom hx)
  refine ⟨hfoot, ⟨fun L hL d n Γ ρ D₀ B₀ hΓ hρ hloc hvB hrep hDty => ?_, ?_⟩⟩
  · have hL' : WorldAgreesC W g (Form.inputNames W Δ (.eval σ dom D)) L :=
      hL.of_sub (fun x hx => by
        rcases hx with hx | hx | hx
        · exact .inl hx
        · exact .inr (.lamEnv hx)
        · exact .inr (.lamDom hx))
    cases hvB with
    | lam hσB =>
      rcases hrep with hrep | hrep
      · cases hrep
      · cases hrep with
        | @lam _ _ _ ps₀ hnd₀ k m Ξ φ ls sub d' b' vals hsub hET hfm hcb hcell hvals hdDen hdpt _ _ =>
          have hσRep : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W dom i) :=
            ⟨hsub, hET, hcb, fun i hi hs => ⟨vals ⟨i, hi⟩, hcell i hi (.inl hs), hvals i hi (.inl hs)⟩⟩
          obtain ⟨u0, hu0⟩ := hDty
          obtain ⟨hDB, D', hDRep, hDEq⟩ :=
            ih.2 L hL' d Γ ρ ps₀ hnd₀ k Ξ φ ls sub d' hΓ hρ hloc hσB hfm hσRep hdDen hdpt ⟨.sort u0, hu0⟩
          exact ⟨hDB, D', hDRep, fun u hu => hDEq (.sort u) hu⟩
  · intro dom' σ' body' hor
    rcases hor with h | h <;> cases h
    exact ih

theorem sound_domPi {W : World} {g : GenContextC} {Δ : Ctx}
    {dom : Std.U32} {σ : CEnv} {body : Std.U32} {D : CVal}
    (ih : SoundnessMotive W g Δ (.eval σ dom D)) :
    SoundnessMotive W g Δ (.dom (.pi dom σ body) D) := by
  have hfoot : ∀ c, CValNames W.node D c →
      CFootprint W g (Form.inputNames W Δ (.dom (.pi dom σ body) D)) c := by
    intro c hc
    refine (ih.1 c hc).of_sub ?_
    rintro x (hx | hx | hx)
    · exact .inl hx
    · exact .inr (.piEnv hx)
    · exact .inr (.piDom hx)
  refine ⟨hfoot, ⟨fun L hL d n Γ ρ D₀ B₀ hΓ hρ hloc hvB hrep hDty => ?_, ?_⟩⟩
  · have hL' : WorldAgreesC W g (Form.inputNames W Δ (.eval σ dom D)) L :=
      hL.of_sub (fun x hx => by
        rcases hx with hx | hx | hx
        · exact .inl hx
        · exact .inr (.piEnv hx)
        · exact .inr (.piDom hx))
    cases hvB with
    | pi hσB =>
      rcases hrep with hrep | hrep
      · cases hrep with
        | @pi _ _ _ ps₀ hnd₀ k m Ξ φ ls sub d' b' vals hsub hET hfm hcb hcell hvals hdDen hdpt _ _ =>
          have hσRep : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W dom i) :=
            ⟨hsub, hET, hcb, fun i hi hs => ⟨vals ⟨i, hi⟩, hcell i hi (.inl hs), hvals i hi (.inl hs)⟩⟩
          obtain ⟨u0, hu0⟩ := hDty
          obtain ⟨hDB, D', hDRep, hDEq⟩ :=
            ih.2 L hL' d Γ ρ ps₀ hnd₀ k Ξ φ ls sub d' hΓ hρ hloc hσB hfm hσRep hdDen hdpt ⟨.sort u0, hu0⟩
          exact ⟨hDB, D', hDRep, fun u hu => hDEq (.sort u) hu⟩
      · cases hrep
  · intro dom' σ' body' hor
    rcases hor with h | h <;> cases h
    exact ih

theorem sound_domLamType {W : World} {g : GenContextC} {Δ : Ctx}
    {D : CVal} {σ : CEnv} {body : Std.U32} :
    SoundnessMotive W g Δ (.dom (.lamType D σ body) D) := by
  refine ⟨fun _ hc => .ofKey (.inr (.lamTypeDom hc)),
    ⟨fun _ _ d n Γ ρ D₀ B₀ _ _ _ hvB hrep _ => ?_, fun _ _ _ hor => by rcases hor with h | h <;> cases h⟩⟩
  cases hvB with
  | lamType hDB _ =>
    rcases hrep with hrep | hrep
    · cases hrep with
      | lamType _ hDRep _ _ _ _ _ _ _ _ _ => exact ⟨hDB, D₀, hDRep, fun _ hu => hu⟩
    · cases hrep

theorem sound_constType {W : World} {g : GenContextC} {Δ : Ctx}
    {cname : Std.U32} {us : List Lvl} {d : DeclInfo} {σ₀ : CEnv} {T : CVal}
    (hdecl : W.decl cname = some d)
    (hlen : d.params.length = us.length)
    (hroot : σ₀.IsRoot d.params us)
    (ih : SoundnessMotive W g Δ (.eval σ₀ d.ty T)) :
    SoundnessMotive W g Δ (.constType cname us T) := by
  have hfoot : ∀ c, CValNames W.node T c →
      CFootprint W g (Form.inputNames W Δ (.constType cname us T)) c := by
    intro c hc
    refine (ih.1 c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · exact (CEnvNames.of_isRoot hroot hx).elim
    · exact .step (.ofKey (.inr rfl)) (.ty hdecl hx)
  refine ⟨hfoot, fun L hL n Γ ρ occ rc ls t hΓ hloc hres hco hls hden => ?_⟩
  have hL' : WorldAgreesC W g (Form.inputNames W Δ (.eval σ₀ d.ty T)) L := by
    refine hL.mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · exact (CEnvNames.of_isRoot hroot hx).elim
    · exact .step (.ofKey (.inr rfl)) (.ty hdecl hx)
  obtain ⟨rc', hnd, ty₀, u, hco', htyDen, htyPT, htySort, hdenAll, _, _, _, _, _⟩ :=
    hL.declSound cname d occ hdecl hres
  rw [hco] at hco'; cases hco'
  have hlsLen : ls.length = d.params.length := by
    have h1 := List.Forall₂.length_eq hls; omega
  let lsFun : Param d.params.length → Level L.ps.length := fun i => ls[i.val]'(by omega)
  obtain ⟨t', hden', ht'Ty⟩ := hdenAll ls hlsLen
  rw [hden] at hden'; cases hden'
  have htyInst : L.E[Γ] ⊢ (ty₀{lsFun}).subst Fin.elim0 : .sort (u{lsFun}) := by
    have h1 : L.E[.nil] ⊢ ty₀{lsFun} : .sort (u{lsFun}) := htySort.instLevel lsFun
    rw [Expr.subst_closed]
    simpa [Expr.wkClosed] using Defeq.wkClosed_defeq hΓ h1
  let ρ₀ : VarMap L.ζ L.ps.length n := ρ.restrictRigid 0
  have hρ₀ : RigidDomBelow ρ₀.rigid 0 := fun _ h => by
    simp [ρ₀, VarMap.restrictRigid, restrictRigid] at h
  obtain ⟨hTB, T', hTRep, hTEq⟩ :=
    ih.2 L hL' 0 Γ ρ₀ d.params hnd 0 .nil (fun _ => none) lsFun Fin.elim0 ty₀ hΓ
      hρ₀ (hloc.restrictRigid (k := 0)) (CEnv.Below.of_isRoot hroot)
      FreeMapSound.empty
      (CEnvRepOn.of_isRoot hnd hroot hlsLen hls _)
      htyDen htyPT ⟨.sort (u{lsFun}), htyInst⟩
  have hTRep' : RepC W L Γ ρ T T' :=
    repC_frame L 0 Γ ρ₀ ρ T T' hTB rfl (fun _ hlt => by omega) hTRep
  have hTEq' : L.E[Γ] ⊢ (ty₀{lsFun}).wkClosed ≡ T' : .sort (u{lsFun}) := by
    have h1 := hTEq (.sort (u{lsFun})) htyInst
    rwa [Expr.subst_closed] at h1
  have htTyΓ : L.E[Γ] ⊢ t.wkClosed : (ty₀{lsFun}).wkClosed := Defeq.wkClosed_defeq hΓ ht'Ty
  exact ⟨hTB, T', hTRep', Defeq.defeqDF hTEq' htTyΓ⟩

theorem sound_instPi {W : World} {g : GenContextC} {Δ : Ctx}
    {dom : Std.U32} {σ : CEnv} {body : Std.U32} {a τ : CVal}
    (ih : SoundnessMotive W g Δ (.eval (σ.push a) body τ)) :
    SoundnessMotive W g Δ (.inst (.pi dom σ body) a τ) := by
  have hfoot : ∀ c, CValNames W.node τ c →
      CFootprint W g (Form.inputNames W Δ (.inst (.pi dom σ body) a τ)) c := by
    intro c hc
    refine (ih.1 c hc).of_sub ?_
    rintro x (hx | hx | hx)
    · exact .inl hx
    · rcases CEnvNames.of_push hx with hx | hx
      · exact .inr (.inr hx)
      · exact .inr (.inl (.piEnv hx))
    · exact .inr (.inl (.piBody hx))
  refine ⟨hfoot, fun L hL dep n Γ ρ D B u hΓ hρ hloc hpB haB hpRep hPiTy => ?_⟩
  have hL' : WorldAgreesC W g (Form.inputNames W Δ (.eval (σ.push a) body τ)) L :=
    hL.of_sub (fun x hx => by
      rcases hx with hx | hx | hx
      · exact .inl hx
      · rcases CEnvNames.of_push hx with hx | hx
        · exact .inr (.inr hx)
        · exact .inr (.inl (.piEnv hx))
      · exact .inr (.inl (.piBody hx)))
  cases hpRep with
  | @pi _ _ _ ps₀ hnd₀ k m Ξ φ ls sub d' b' vals hsub hET hfm hcb hcell hvals _ _ hbDen hbpt =>
    cases hpB with
    | pi hσB =>
      have hσRep : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W body (i + 1)) :=
        ⟨hsub, hET, hcb, fun i hi hs => ⟨vals ⟨i, hi⟩, hcell i hi (.inr hs), hvals i hi (.inr hs)⟩⟩
      obtain ⟨_, ⟨u₂, hBTy⟩⟩ := Defeq.forallE_inv hPiTy
      constructor
      · intro a' haTy haOr
        have hpushRep : CEnvRepOn W L Γ ρ (σ.push a) ps₀ hnd₀ (k + 1) ls (sub.extend a')
            (fun i => ¬ Avoids W body i) := by
          rcases haOr with haRep | ⟨_, hav⟩
          · exact hσRep.push haRep ⟨_, haTy⟩
          · exact hσRep.push_unused (fun h0 => h0 hav) ⟨_, haTy⟩
        have hbInst : L.E[Γ] ⊢ ((b'{ls}).subst sub.lift).inst a' : .sort u₂ :=
          hBTy.substitution (SubstWF.inst hΓ haTy)
        rw [Expr.subst_lift_inst] at hbInst
        obtain ⟨hτB, R, hRRep, hREq⟩ :=
          ih.2 L hL' dep Γ ρ ps₀ hnd₀ (k + 1) (Ξ.snocVar d') (Leap.EndStatement.liftFree φ)
            ls (sub.extend a') b'
            hΓ hρ hloc (hσB.push haB) (FreeMapSound.extend a' hfm) hpushRep hbDen hbpt ⟨.sort u₂, hbInst⟩
        refine ⟨hτB, R, hRRep, fun u' hBu' => ?_⟩
        have hBu'' : L.E[Γ] ⊢ (b'{ls}).subst (sub.extend a') : .sort u' := by
          rwa [← Expr.subst_lift_inst]
        simpa [Expr.subst_lift_inst] using hREq (.sort u') hBu''
      · intro dom' σ' body' hpEq hav B₀ u' hBwk hB₀Ty
        cases hpEq
        have hpushRep : CEnvRepOn W L Γ ρ (σ.push a) ps₀ hnd₀ (k + 1) ls (sub.extend (.sort .zero))
            (fun i => ¬ Avoids W body i) :=
          hσRep.push_unused (fun h0 => h0 hav) ⟨.sort .one, .sortDF⟩
        have hbEqB₀ : (b'{ls}).subst (sub.extend (.sort .zero)) = B₀ := by
          rw [← Expr.subst_lift_inst, hBwk, Expr.inst_wk]
        have hbTy' : L.E[Γ] ⊢ (b'{ls}).subst (sub.extend (.sort .zero)) : .sort u' := by
          rwa [hbEqB₀]
        obtain ⟨hτB, R, hRRep, hREq⟩ :=
          ih.2 L hL' dep Γ ρ ps₀ hnd₀ (k + 1) (Ξ.snocVar d') (Leap.EndStatement.liftFree φ)
            ls (sub.extend (.sort .zero)) b'
            hΓ hρ hloc (hσB.push haB) (FreeMapSound.extend (.sort .zero) hfm) hpushRep hbDen hbpt ⟨.sort u', hbTy'⟩
        exact ⟨hτB, R, hRRep, hbEqB₀ ▸ hREq (.sort u') hbTy'⟩

/-! ### 4. Head Typing (`headRigid`, `headLoc`, `headConst`, `headProj`) -/

theorem sound_headRigid {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {lvl : Nat} {ty : CVal} :
    SoundnessMotive W g Δ (.headTy gr (.rigid lvl ty) ty) := by
  refine ⟨fun _ hc => .ofKey (.inr (.rigid hc)),
    fun _ _ d n Γ ρ h' hΓ _ _ hhB hhRep _ => ?_,
    fun _ _ _ _ _ _ d n Γ ρ hΓ _ _ hhB hsc => ?_⟩
  · cases hhB with
    | rigid _ htyB =>
      cases hhRep with
      | rigid hβx htyRep => exact ⟨htyB, Γ.get _, htyRep, hΓ.var _⟩
  · cases hhB with
    | rigid _ htyB =>
      cases hsc with
      | rigid hβx htyRep =>
        exact ⟨htyB, .var _, Γ.get _, .rigid hβx htyRep, htyRep, hΓ.var _⟩

theorem sound_headLoc {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {lid i : Nat} {ty : CVal} {val : Option Std.U32} :
    SoundnessMotive W g Δ (.headTy gr (.loc lid i ty val) ty) := by
  refine ⟨fun _ hc => .ofKey (.inr (.locTy hc)),
    fun _ _ d n Γ ρ h' hΓ _ _ hhB hhRep _ => ?_,
    fun _ _ _ _ _ _ d n Γ ρ hΓ _ _ hhB hsc => ?_⟩
  · cases hhB with
    | loc htyB =>
      cases hhRep with
      | loc _ htyRep heT => exact ⟨htyB, _, htyRep, heT⟩
  · cases hhB with
    | loc htyB =>
      cases hsc with
      | loc hγe htyRep heT =>
        exact ⟨htyB, _, _, .loc hγe htyRep heT, htyRep, heT⟩

theorem sound_headLet {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {v ty : CVal} :
    SoundnessMotive W g Δ (.headTy gr (.letVal v ty) ty) := by
  refine ⟨fun _ hc => .ofKey (.inr (.letTy hc)),
    fun _ _ d n Γ ρ h' hΓ _ _ hhB hhRep _ => ?_,
    fun _ _ _ _ _ _ d n Γ ρ hΓ _ _ hhB hsc => ?_⟩
  · cases hhB with
    | letVal _ htyB =>
      cases hhRep with
      | letVal _ htyRep heT => exact ⟨htyB, _, htyRep, heT⟩
  · cases hhB with
    | letVal _ htyB =>
      cases hsc with
      | letVal hvRep htyRep heT =>
        exact ⟨htyB, _, _, .letVal hvRep htyRep heT, htyRep, heT⟩

private theorem list_exists_lvlDenotes {ps : List Std.U32} {us : List Lvl}
    (hus : ∀ u ∈ us, ∃ lv : Level ps.length, LvlDenotes ps u lv) :
    ∃ ls : List (Level ps.length), List.Forall₂ (LvlDenotes ps) us ls := by
  induction us with
  | nil => exact ⟨[], .nil⟩
  | cons u rest ih =>
    obtain ⟨lv, hlv⟩ := hus u List.mem_cons_self
    obtain ⟨ls, hls⟩ := ih (fun v hv => hus v (List.mem_cons_of_mem _ hv))
    exact ⟨lv :: ls, .cons hlv hls⟩

theorem sound_headConst {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {cname : Std.U32} {us : List Lvl} {cls : nbe.Class} {d : DeclInfo} {T : CVal}
    (hdecl : W.decl cname = some d)
    (hlen : d.params.length = us.length)
    (hfull : gr = .full → (Δ.unsafe_ = false → d.Safe) ∧ ∀ u ∈ us, Δ.Allows u)
    (ih : SoundnessMotive W g Δ (.constType cname us T)) :
    SoundnessMotive W g Δ (.headTy gr (.const cname us cls) T) := by
  have hfoot : ∀ c, CValNames W.node T c →
      CFootprint W g (Form.inputNames W Δ (.headTy gr (.const cname us cls) T)) c := by
    intro c hc
    refine (ih.1 c hc).of_sub ?_
    rintro x (hx | rfl)
    · exact .inl hx
    · exact .inr .const
  have hLsub : ∀ {L}, WorldAgreesC W g (Form.inputNames W Δ (.headTy gr (.const cname us cls) T)) L →
      WorldAgreesC W g (Form.inputNames W Δ (.constType cname us T)) L := fun hL =>
    hL.of_sub (fun x hx => by rcases hx with hx | rfl; exact .inl hx; exact .inr .const)
  refine ⟨hfoot,
    fun L hL dep n Γ ρ h' hΓ _ hloc _ hhRep _ => ?_,
    fun hgr hΔu L hL _ _ dep n Γ ρ hΓ _ hloc _ hsc => ?_⟩
  · cases hhRep with
    | const hres hco hls hden =>
      obtain ⟨hTB, T', hTRep, htTy⟩ := ih.2 L (hLsub hL) Γ ρ _ _ _ _ hΓ hloc hres hco hls hden
      exact ⟨hTB.mono (Nat.zero_le dep), T', hTRep, htTy⟩
  · cases hsc with
    | const hus =>
      have hsafe : d.Safe := (hfull hgr).1 hΔu
      obtain ⟨occ, hres⟩ := hL.resolvesSafeFoot cname d (.ofKey (.inr .const)) hdecl hsafe
      obtain ⟨rc, _, _, _, hco, _, _, _, hdenAll, _, _, _, _, _⟩ :=
        hL.declSound cname d occ hdecl hres
      obtain ⟨ls, hls⟩ := list_exists_lvlDenotes hus
      have hlsLen : ls.length = d.params.length := by
        have := List.Forall₂.length_eq hls; omega
      obtain ⟨t, hden, _⟩ := hdenAll ls hlsLen
      obtain ⟨hTB, T', hTRep, htTy⟩ := ih.2 L (hLsub hL) Γ ρ occ rc ls t hΓ hloc.2 hres hco hls hden
      exact ⟨hTB.mono (Nat.zero_le dep), t.wkClosed, T', .const hres hco hls hden, hTRep, htTy⟩

theorem sound_headProj {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {owner : Std.U32} {field : Nat} {recv st τ : CVal}
    (ihVT : SoundnessMotive W g Δ (.vtype gr recv st))
    (ihPT : SoundnessMotive W g Δ (.projType gr recv st owner field τ)) :
    SoundnessMotive W g Δ (.headTy gr (.proj owner field recv) τ) := by
  have ihVT_io : MotiveVTypeIO W g Δ recv st := by
    cases gr with | io => exact ihVT | full => exact ihVT.1
  have hfoot_vt : ∀ x, Form.inputNames W Δ (.vtype .io recv st) x →
      Form.inputNames W Δ (.headTy gr (.proj owner field recv) τ) x := by
    rintro x (hx | hx)
    · exact .inl hx
    · exact .inr (.projRecv hx)
  have hfoot_pt : ∀ x, Form.inputNames W Δ (.projType gr recv st owner field τ) x →
      CFootprint W g (Form.inputNames W Δ (.headTy gr (.proj owner field recv) τ)) x := by
    rintro x (hx | hx | hx | rfl)
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.projRecv hx))
    · exact (ihVT_io.1 x hx).of_sub hfoot_vt
    · exact .ofKey (.inr .projOwner)
  refine ⟨fun c hc => (ihPT.1 c hc).mono hfoot_pt,
    fun L hL dep n Γ ρ h' hΓ hρ hloc hhB hhRep hty => ?_,
    fun hgr hΔu L hL hps hLu dep n Γ ρ hΓ hρ hloc hhB hsc => ?_⟩
  · cases hhB with
    | proj hrecvB =>
      cases hhRep with
      | proj hres hco hdec hc_uniq hlt hfi hrecvRep hrecvInd hst hGP hpt =>
        obtain ⟨U, hU⟩ := hty
        obtain ⟨hstB, st', hstRep, hrecvTy⟩ :=
          ihVT_io.2 L (hL.of_sub hfoot_vt) dep Γ ρ _ hΓ hρ hloc hrecvB hrecvRep ⟨_, hrecvInd⟩
        obtain ⟨hτB, p', T', hpRep, hTRep, hpTy⟩ :=
          ihPT.2 L (hL.mono hfoot_pt) dep Γ ρ _ st' hΓ hρ hloc hrecvB hstB hrecvRep hstRep hrecvTy
            (fun _ => ⟨_, U, .proj hres hco hdec hc_uniq hlt hfi hrecvRep hrecvInd hst hGP hpt, hU⟩)
        have hpEq : L.E[Γ] ⊢ _ ≡ p' : U :=
          cHeadRep_unique_defeq hL hΓ
            (.proj hres hco hdec hc_uniq hlt hfi hrecvRep hrecvInd hst hGP hpt) hpRep hU hpTy
        have hpTy' : L.E[Γ] ⊢ _ : T' :=
          (Defeq.uniqTy L.hE hΓ hpEq.right hpTy).conv hpEq.left
        exact ⟨hτB, T', hTRep, hpTy'⟩
  · subst hgr
    cases hhB with
    | proj hrecvB =>
      cases hsc with
      | proj hrecvSc =>
        obtain ⟨hstB, recv', st', hrecvRep, hstRep, hrecvTy⟩ :=
          ihVT.2 hΔu L (hL.of_sub hfoot_vt) hps hLu dep Γ ρ hΓ hρ hloc hrecvB hrecvSc
        obtain ⟨hτB, p', T', hpRep, hTRep, hpTy⟩ :=
          ihPT.2 L (hL.mono hfoot_pt) dep Γ ρ recv' st' hΓ hρ hloc.2 hrecvB hstB hrecvRep hstRep
            hrecvTy (fun h => nomatch h)
        exact ⟨hτB, p', T', hpRep, hTRep, hpTy⟩

theorem sound_headStuck {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {fn τ : CVal}
    (ihVT : SoundnessMotive W g Δ (.vtype gr fn τ)) :
    SoundnessMotive W g Δ (.headTy gr (.stuck fn) τ) := by
  have ihVT_io : MotiveVTypeIO W g Δ fn τ := by
    cases gr with | io => exact ihVT | full => exact ihVT.1
  have hfoot_vt : ∀ x, Form.inputNames W Δ (.vtype .io fn τ) x →
      Form.inputNames W Δ (.headTy gr (.stuck fn) τ) x := by
    rintro x (hx | hx)
    · exact .inl hx
    · exact .inr (.stuck hx)
  refine ⟨fun c hc => (ihVT_io.1 c hc).of_sub hfoot_vt,
    fun L hL dep n Γ ρ h' hΓ hρ hloc hhB hhRep hty => ?_,
    fun hgr hΔu L hL hps hLu dep n Γ ρ hΓ hρ hloc hhB hsc => ?_⟩
  · cases hhB with
    | stuck hfnB =>
      cases hhRep with
      | stuck hfnRep =>
        exact ihVT_io.2 L (hL.of_sub hfoot_vt) dep Γ ρ h' hΓ hρ hloc hfnB hfnRep hty
  · subst hgr
    cases hhB with
    | stuck hfnB =>
      cases hsc with
      | stuck hfnSc =>
        obtain ⟨hτB, fn', T', hfnRep, hTRep, hfnTy⟩ :=
          ihVT.2 hΔu L (hL.of_sub hfoot_vt) hps hLu dep Γ ρ hΓ hρ hloc hfnB hfnSc
        exact ⟨hτB, fn', T', .stuck hfnRep, hTRep, hfnTy⟩

/-! ### 5. Universe Levels & Proposition Tests (`levelSort`, `levelPi`, `levelNeutral`, `propSort`, `propPi`, `propYes`) -/

theorem sound_levelSort {W : World} {g : GenContextC} {Δ : Ctx} {T : CVal} {u : Lvl}
    (ihW : SoundnessMotive W g Δ (.whnf T (.sort u))) :
    SoundnessMotive W g Δ (.level T u.succ) := by
  intro L hL d n Γ ρ T' hΓ hρ hloc hTB hTRep hTSort
  obtain ⟨u₀, hT'u₀⟩ := hTSort
  obtain ⟨_, r', hrRep, hTEq⟩ := ihW.2 L hL d Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort u₀, hT'u₀⟩
  cases hrRep with
  | @sort _ lv hlv =>
    have h1 := hTEq (.sort u₀) hT'u₀
    have hsort : L.E[Γ] ⊢ .sort lv : .sort (.succ lv) := .sortDF
    have hteq := Defeq.uniqTy L.hE hΓ h1.right hsort
    have huEq : u₀ = Level.succ lv := TypeEq.sort_inj L.hE hΓ hteq
    exact ⟨Level.succ lv, hlv.succ, huEq ▸ hT'u₀⟩

theorem repC_forall_of_isPi {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {v : CVal} {e : Expr L.ζ L.ps.length n} (hpi : IsPi v) (hr : RepC W L Γ ρ v e) :
    ∃ D B, e = .forallE D B := by
  cases v <;> simp [IsPi] at hpi <;> cases hr <;> exact ⟨_, _, rfl⟩

theorem sound_levelPi {W : World} {g : GenContextC} {Δ : Ctx}
    {T P D B : CVal} {u₁ u₂ : Lvl} {k : Nat}
    (ihW : SoundnessMotive W g Δ (.whnf T P))
    (hpi : IsPi P)
    (ihDom : SoundnessMotive W g Δ (.dom P D))
    (ihLv1 : SoundnessMotive W g Δ (.level D u₁))
    (hPB : P.Below k)
    (hDB : D.Below k)
    (ihInst : SoundnessMotive W g Δ (.inst P (.rigidVar k D) B))
    (ihLv2 : SoundnessMotive W g Δ (.level B u₂)) :
    SoundnessMotive W g Δ (.level T (u₁.imax u₂)) := by
  intro L hL d n Γ ρ T' hΓ hρ hloc hTB hTRep hTSort
  have hLw : WorldAgreesC W g (Form.inputNames W Δ (.whnf T P)) L := hL
  have hLdom : WorldAgreesC W g (Form.inputNames W Δ (.dom P D)) L :=
    hL.mono (fun x hx => by rcases hx with hx | hx; exact .ofKey (.inl hx); exact ihW.1 x hx)
  have hLlv1 : WorldAgreesC W g (Form.inputNames W Δ (.level D u₁)) L :=
    hL.mono (fun x hx => by
      rcases hx with hx | hx
      · exact .ofKey (.inl hx)
      · exact (ihDom.1 x hx).mono (fun y hy => by
          rcases hy with hy | hy; exact .ofKey (.inl hy); exact ihW.1 y hy))
  have hLinst : WorldAgreesC W g (Form.inputNames W Δ (.inst P (.rigidVar k D) B)) L := by
    refine hL.mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · exact ihW.1 x hx
    · cases hx with
      | neuHead hh =>
        cases hh with
        | rigid hD =>
          exact (ihDom.1 x hD).mono (fun y hy => by
            rcases hy with hy | hy; exact .ofKey (.inl hy); exact ihW.1 y hy)
      | neuSpine hm _ => cases hm
  have hLlv2 : WorldAgreesC W g (Form.inputNames W Δ (.level B u₂)) L := by
    refine hL.mono ?_
    rintro x (hx | hx)
    · exact .ofKey (.inl hx)
    · exact (ihInst.1 x hx).mono (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .ofKey (.inl hy)
        · exact ihW.1 y hy
        · cases hy with
          | neuHead hh =>
            cases hh with
            | rigid hD =>
              exact (ihDom.1 y hD).mono (fun z hz => by
                rcases hz with hz | hz; exact .ofKey (.inl hz); exact ihW.1 z hz)
          | neuSpine hm _ => cases hm)
  obtain ⟨u₀, hT'u₀⟩ := hTSort
  obtain ⟨hPBd, P', hPRep, hTPEq⟩ := ihW.2 L hLw d Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort u₀, hT'u₀⟩
  have hTPEq' := hTPEq (.sort u₀) hT'u₀
  obtain ⟨D₀, B₀, rfl⟩ := repC_forall_of_isPi hpi hPRep
  obtain ⟨⟨uD₀, hD₀Ty⟩, ⟨uB₀, hB₀Ty⟩⟩ := Defeq.forallE_inv hTPEq'.right
  obtain ⟨hDBd, D', hDRep, hD₀Eq⟩ :=
    ihDom.2.1 L hLdom d Γ ρ D₀ B₀ hΓ hρ hloc hPBd (.inl hPRep) ⟨uD₀, hD₀Ty⟩
  have hD₀Eq' := hD₀Eq uD₀ hD₀Ty
  obtain ⟨lv₁, hlv₁, hD'lv₁⟩ :=
    ihLv1 L hLlv1 d Γ ρ D' hΓ hρ hloc hDBd hDRep ⟨uD₀, hD₀Eq'.right⟩
  have hD₀lv₁ : L.E[Γ] ⊢ D₀ : .sort lv₁ :=
    (Defeq.uniqTy L.hE hΓ hD₀Eq'.right hD'lv₁).conv hD₀Eq'.left
  let ρr := ρ.restrictRigid k
  let ρ' := ρr.extendRigid k
  have hloc' : LocalsPartialOK W L (Γ.snoc D') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
  have hPRep_r : RepC W L Γ ρr P (.forallE D₀ B₀) :=
    repC_frame L k Γ ρ ρr P _ hPB rfl (restrictRigid_agree ρ.rigid k) hPRep
  have hDRep_r : RepC W L Γ ρr D D' :=
    repC_frame L k Γ ρ ρr D _ hDB rfl (restrictRigid_agree ρ.rigid k) hDRep
  have hPRep_w : RepC W L (Γ.snoc D') ρ' P (.forallE D₀.wk (B₀.wkFrom n)) := by
    simpa [Expr.wk] using RepC.wk_extendRigid hPB hPRep_r (D := D')
  have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k D) (.var (Fin.last n)) :=
    RepC.rigidVar hDB hDRep_r
  have hΓ' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨lv₁, hD'lv₁⟩
  have hVarTy : L.E[Γ.snoc D'] ⊢ .var (Fin.last n) : D₀.wk := by
    have hv : L.E[Γ.snoc D'] ⊢ .var (Fin.last n) : D'.wk := by
      simpa [Ctx.get_last] using hΓ'.var (Fin.last n)
    exact Defeq.defeqDF (hD₀Eq'.wk D').symm hv
  have hPiWk : L.E[Γ.snoc D'] ⊢ .forallE D₀.wk (B₀.wkFrom n) : .sort u₀ := by
    simpa [Expr.wk] using hTPEq'.right.wk D'
  have hB₀Inst : (B₀.wkFrom n).subst (Subst.id.extend (.var (Fin.last n))) = B₀ := by
    rw [← Expr.inst]; exact Expr.inst_wkFrom_last B₀
  have hB₀Ty' : L.E[Γ.snoc D'] ⊢ B₀ : .sort uB₀ :=
    Defeq.snocConv hD₀Eq' hB₀Ty
  obtain ⟨hBB', B', hBRep, hBEq⟩ :=
    (ihInst.2 L hLinst (k + 1) (Γ.snoc D') ρ' D₀.wk (B₀.wkFrom n) u₀ hΓ'
      RigidDomBelow.restrict.extend hloc' (hPB.mono (Nat.le_succ k)) (CVal.Below.rigidVar hDB)
      hPRep_w hPiWk).1 (.var (Fin.last n)) hVarTy (.inl hRigidRep)
  have hBEq' : L.E[Γ.snoc D'] ⊢ B₀ ≡ B' : .sort uB₀ := by
    rw [hB₀Inst] at hBEq; exact hBEq uB₀ hB₀Ty'
  obtain ⟨lv₂, hlv₂, hB'lv₂⟩ :=
    ihLv2 L hLlv2 (k + 1) (Γ.snoc D') ρ' B' hΓ' RigidDomBelow.restrict.extend hloc'
      hBB' hBRep ⟨uB₀, hBEq'.right⟩
  have hB₀lv₂' : L.E[Γ.snoc D'] ⊢ B₀ : .sort lv₂ :=
    (Defeq.uniqTy L.hE hΓ' hBEq'.right hB'lv₂).conv hBEq'.left
  have hB₀lv₂ : L.E[Γ.snoc D₀] ⊢ B₀ : .sort lv₂ :=
    Defeq.snocConv hD₀Eq'.symm hB₀lv₂'
  have hPiLv : L.E[Γ] ⊢ .forallE D₀ B₀ : .sort (.imax lv₁ lv₂) :=
    .forallEDF hD₀lv₁ hB₀lv₂ hB₀lv₂
  have huEq : u₀ = .imax lv₁ lv₂ :=
    TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hTPEq'.right hPiLv)
  exact ⟨.imax lv₁ lv₂, hlv₁.imax hlv₂, huEq ▸ hT'u₀⟩

theorem sound_levelNeutral {W : World} {g : GenContextC} {Δ : Ctx}
    {T : CVal} {h : CHead} {args : List CVal} {S : CVal} {u : Lvl}
    (ihW1 : SoundnessMotive W g Δ (.whnf T (.neutral h args)))
    (ihVT : SoundnessMotive W g Δ (.vtype .io (.neutral h args) S))
    (ihW2 : SoundnessMotive W g Δ (.whnf S (.sort u))) :
    SoundnessMotive W g Δ (.level T u) := by
  intro L hL d n Γ ρ T' hΓ hρ hloc hTB hTRep hTSort
  have hLvt : WorldAgreesC W g (Form.inputNames W Δ (.vtype .io (.neutral h args) S)) L :=
    hL.mono (fun x hx => by rcases hx with hx | hx; exact .ofKey (.inl hx); exact ihW1.1 x hx)
  have hLw2 : WorldAgreesC W g (Form.inputNames W Δ (.whnf S (.sort u))) L :=
    hL.mono (fun x hx => by
      rcases hx with hx | hx
      · exact .ofKey (.inl hx)
      · exact (ihVT.1 x hx).mono (fun y hy => by
          rcases hy with hy | hy; exact .ofKey (.inl hy); exact ihW1.1 y hy))
  obtain ⟨u₀, hT'u₀⟩ := hTSort
  obtain ⟨hneuB, neu', hneuRep, hTneu⟩ :=
    ihW1.2 L hL d Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort u₀, hT'u₀⟩
  have hTneu' := hTneu (.sort u₀) hT'u₀
  obtain ⟨hSB, S', hSRep, hneuS⟩ :=
    ihVT.2 L hLvt d Γ ρ neu' hΓ hρ hloc hneuB hneuRep ⟨.sort u₀, hTneu'.right⟩
  obtain ⟨uS, hSSort⟩ := hneuS.regular
  obtain ⟨_, r', hrRep, hSEq⟩ :=
    ihW2.2 L hLw2 d Γ ρ S' hΓ hρ hloc hSB hSRep ⟨.sort uS, hSSort⟩
  cases hrRep with
  | sort hlv =>
    have hneuLv : L.E[Γ] ⊢ neu' : .sort _ := Defeq.defeqDF (hSEq (.sort uS) hSSort) hneuS
    have huEq : u₀ = _ := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hTneu'.right hneuLv)
    exact ⟨_, hlv, huEq ▸ hT'u₀⟩

theorem sound_propSort {W : World} {g : GenContextC} {Δ : Ctx} {T : CVal} {u : Lvl}
    (ihW : SoundnessMotive W g Δ (.whnf T (.sort u))) :
    SoundnessMotive W g Δ (.isProp T false) := by
  intro L hL d n Γ ρ T' hΓ hρ hloc hTB hTRep _ hProp
  obtain ⟨_, r', hrRep, hTEq⟩ := ihW.2 L hL d Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort .zero, hProp⟩
  cases hrRep with
  | sort _ =>
    have h1 := hTEq (.sort .zero) hProp
    have hteq := Defeq.uniqTy L.hE hΓ h1.right .sortDF
    have h0 : Level.zero = Level.succ _ := TypeEq.sort_inj L.hE hΓ hteq
    have hval := congrArg (fun lv => Level.eval (fun _ => 0) lv) h0
    simp at hval

theorem sound_propPi {W : World} {g : GenContextC} {Δ : Ctx}
    {T P D B : CVal} {k : Nat} {b : Bool}
    (ihW : SoundnessMotive W g Δ (.whnf T P))
    (hpi : IsPi P)
    (ihDom : SoundnessMotive W g Δ (.dom P D))
    (hPB : P.Below k)
    (hDB : D.Below k)
    (ihInst : SoundnessMotive W g Δ (.inst P (.rigidVar k D) B))
    (ihProp : SoundnessMotive W g Δ (.isProp B b)) :
    SoundnessMotive W g Δ (.isProp T b) := by
  intro L hL d n Γ ρ T' hΓ hρ hloc hTB hTRep hTSort
  have hLdom : WorldAgreesC W g (Form.inputNames W Δ (.dom P D)) L :=
    hL.mono (fun x hx => by rcases hx with hx | hx; exact .ofKey (.inl hx); exact ihW.1 x hx)
  have hLinst : WorldAgreesC W g (Form.inputNames W Δ (.inst P (.rigidVar k D) B)) L := by
    refine hL.mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · exact ihW.1 x hx
    · cases hx with
      | neuHead hh =>
        cases hh with
        | rigid hD =>
          exact (ihDom.1 x hD).mono (fun y hy => by
            rcases hy with hy | hy; exact .ofKey (.inl hy); exact ihW.1 y hy)
      | neuSpine hm _ => cases hm
  have hLprop : WorldAgreesC W g (Form.inputNames W Δ (.isProp B b)) L := by
    refine hL.mono ?_
    rintro x (hx | hx)
    · exact .ofKey (.inl hx)
    · exact (ihInst.1 x hx).mono (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .ofKey (.inl hy)
        · exact ihW.1 y hy
        · cases hy with
          | neuHead hh =>
            cases hh with
            | rigid hD =>
              exact (ihDom.1 y hD).mono (fun z hz => by
                rcases hz with hz | hz; exact .ofKey (.inl hz); exact ihW.1 z hz)
          | neuSpine hm _ => cases hm)
  obtain ⟨u₀, hT'u₀⟩ := hTSort
  obtain ⟨hPBd, P', hPRep, hTPEq⟩ := ihW.2 L hL d Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort u₀, hT'u₀⟩
  have hTPEq' := hTPEq (.sort u₀) hT'u₀
  obtain ⟨D₀, B₀, rfl⟩ := repC_forall_of_isPi hpi hPRep
  obtain ⟨⟨uD₀, hD₀Ty⟩, ⟨uB₀, hB₀Ty⟩⟩ := Defeq.forallE_inv hTPEq'.right
  obtain ⟨_, D', hDRep, hD₀Eq⟩ :=
    ihDom.2.1 L hLdom d Γ ρ D₀ B₀ hΓ hρ hloc hPBd (.inl hPRep) ⟨uD₀, hD₀Ty⟩
  have hD₀Eq' := hD₀Eq uD₀ hD₀Ty
  let ρr := ρ.restrictRigid k
  let ρ' := ρr.extendRigid k
  have hloc' : LocalsPartialOK W L (Γ.snoc D') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
  have hPRep_r : RepC W L Γ ρr P (.forallE D₀ B₀) :=
    repC_frame L k Γ ρ ρr P _ hPB rfl (restrictRigid_agree ρ.rigid k) hPRep
  have hDRep_r : RepC W L Γ ρr D D' :=
    repC_frame L k Γ ρ ρr D _ hDB rfl (restrictRigid_agree ρ.rigid k) hDRep
  have hPRep_w : RepC W L (Γ.snoc D') ρ' P (.forallE D₀.wk (B₀.wkFrom n)) := by
    simpa [Expr.wk] using RepC.wk_extendRigid hPB hPRep_r (D := D')
  have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k D) (.var (Fin.last n)) :=
    RepC.rigidVar hDB hDRep_r
  have hΓ' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨uD₀, hD₀Eq'.right⟩
  have hVarTy : L.E[Γ.snoc D'] ⊢ .var (Fin.last n) : D₀.wk := by
    have hv : L.E[Γ.snoc D'] ⊢ .var (Fin.last n) : D'.wk := by
      simpa [Ctx.get_last] using hΓ'.var (Fin.last n)
    exact Defeq.defeqDF (hD₀Eq'.wk D').symm hv
  have hPiWk : L.E[Γ.snoc D'] ⊢ .forallE D₀.wk (B₀.wkFrom n) : .sort u₀ := by
    simpa [Expr.wk] using hTPEq'.right.wk D'
  have hB₀Inst : (B₀.wkFrom n).subst (Subst.id.extend (.var (Fin.last n))) = B₀ := by
    rw [← Expr.inst]; exact Expr.inst_wkFrom_last B₀
  have hB₀Ty' : L.E[Γ.snoc D'] ⊢ B₀ : .sort uB₀ :=
    Defeq.snocConv hD₀Eq' hB₀Ty
  obtain ⟨hBB', B', hBRep, hBEq⟩ :=
    (ihInst.2 L hLinst (k + 1) (Γ.snoc D') ρ' D₀.wk (B₀.wkFrom n) u₀ hΓ'
      RigidDomBelow.restrict.extend hloc' (hPB.mono (Nat.le_succ k)) (CVal.Below.rigidVar hDB)
      hPRep_w hPiWk).1 (.var (Fin.last n)) hVarTy (.inl hRigidRep)
  have hBEq' : L.E[Γ.snoc D'] ⊢ B₀ ≡ B' : .sort uB₀ := by
    rw [hB₀Inst] at hBEq; exact hBEq uB₀ hB₀Ty'
  have hres := ihProp L hLprop (k + 1) (Γ.snoc D') ρ' B' hΓ' RigidDomBelow.restrict.extend hloc'
    hBB' hBRep ⟨uB₀, hBEq'.right⟩
  cases b with
  | true =>
    have hB₀Prop' : L.E[Γ.snoc D'] ⊢ B₀ : .sort .zero :=
      (Defeq.uniqTy L.hE hΓ' hBEq'.right hres).conv hBEq'.left
    have hB₀Prop : L.E[Γ.snoc D₀] ⊢ B₀ : .sort .zero :=
      Defeq.snocConv hD₀Eq'.symm hB₀Prop'
    have hPiProp : L.E[Γ] ⊢ .forallE D₀ B₀ : .sort .zero := by
      have h1 : L.E[Γ] ⊢ .forallE D₀ B₀ : .sort (.imax uD₀ .zero) :=
        .forallEDF hD₀Ty hB₀Prop hB₀Prop
      have hz : Level.imax uD₀ .zero = .zero := by ext ν; simp [Level.eval_imax, Nat.imax]
      exact hz ▸ h1
    have huEq : u₀ = .zero :=
      TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hTPEq'.right hPiProp)
    exact huEq ▸ hT'u₀
  | false =>
    intro hTProp
    have huEq : u₀ = .zero :=
      TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hT'u₀ hTProp)
    have hPiProp : L.E[Γ] ⊢ .forallE D₀ B₀ : .sort .zero := huEq ▸ hTPEq'.right
    have hPiImax : L.E[Γ] ⊢ .forallE D₀ B₀ : .sort (.imax uD₀ uB₀) :=
      .forallEDF hD₀Ty hB₀Ty hB₀Ty
    have himax0 : Level.imax uD₀ uB₀ = .zero :=
      TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hPiImax hPiProp)
    have huB₀0 : uB₀ = .zero := by
      ext ν
      have hν := congrArg (fun lv => Level.eval ν lv) himax0
      simp only [Level.eval_zero]
      simp only [Level.eval_imax, Level.eval_zero, Nat.imax] at hν
      split at hν
      · assumption
      · change max (Level.eval ν uD₀) (Level.eval ν uB₀) = 0 at hν
        omega
    exact hres (huB₀0 ▸ hBEq'.right)

theorem sound_propYes {W : World} {g : GenContextC} {Δ : Ctx}
    {T : CVal} {h : CHead} {args : List CVal} {S : CVal} {l : Lvl}
    (ihW1 : SoundnessMotive W g Δ (.whnf T (.neutral h args)))
    (ihVT : SoundnessMotive W g Δ (.vtype .io (.neutral h args) S))
    (ihW2 : SoundnessMotive W g Δ (.whnf S (.sort l)))
    (hl0 : l = Lvl.zero) :
    SoundnessMotive W g Δ (.isProp T true) := by
  subst hl0
  intro L hL d n Γ ρ T' hΓ hρ hloc hTB hTRep hTSort
  have hLvt : WorldAgreesC W g (Form.inputNames W Δ (.vtype .io (.neutral h args) S)) L :=
    hL.mono (fun x hx => by rcases hx with hx | hx; exact .ofKey (.inl hx); exact ihW1.1 x hx)
  have hLw2 : WorldAgreesC W g (Form.inputNames W Δ (.whnf S (.sort Lvl.zero))) L :=
    hL.mono (fun x hx => by
      rcases hx with hx | hx
      · exact .ofKey (.inl hx)
      · exact (ihVT.1 x hx).mono (fun y hy => by
          rcases hy with hy | hy; exact .ofKey (.inl hy); exact ihW1.1 y hy))
  obtain ⟨u₀, hT'u₀⟩ := hTSort
  obtain ⟨hneuB, neu', hneuRep, hTneu⟩ :=
    ihW1.2 L hL d Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort u₀, hT'u₀⟩
  have hTneu' := hTneu (.sort u₀) hT'u₀
  obtain ⟨hSB, S', hSRep, hneuS⟩ :=
    ihVT.2 L hLvt d Γ ρ neu' hΓ hρ hloc hneuB hneuRep ⟨.sort u₀, hTneu'.right⟩
  obtain ⟨uS, hSSort⟩ := hneuS.regular
  obtain ⟨_, r', hrRep, hSEq⟩ :=
    ihW2.2 L hLw2 d Γ ρ S' hΓ hρ hloc hSB hSRep ⟨.sort uS, hSSort⟩
  cases hrRep with
  | sort hlv =>
    have hlv0 : _ = Level.zero := LvlDenotes.unique L.hnodup hlv LvlDenotes.zero
    have hneuProp : L.E[Γ] ⊢ neu' : .sort .zero := by
      have h1 := Defeq.defeqDF (hSEq (.sort uS) hSSort) hneuS
      rwa [hlv0] at h1
    have huEq : u₀ = .zero := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hTneu'.right hneuProp)
    exact huEq ▸ hT'u₀

end Layered.Nbe.Sound
