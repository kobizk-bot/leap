import Layered.Nbe.Sound.MetaleanHelpers

/-!
# Per-Rule Soundness Preservation (Basic, Pruned-Env, Absence, Safety-IO)

Proves per-rule `SoundnessMotive` preservation theorems against `Layered.Nbe.Judgments`
and `Layered.Nbe.Motives`:
- `sound_app` (`Derives.app` → `MotiveEval`)
- `sound_beta` (`Derives.beta` → `MotiveApply`)
- `sound_stepDelta` (`Derives.stepDelta` → `MotiveStep`)
- `sound_whnfRefl`, `sound_whnfStep` (`Derives.whnfRefl` / `whnfStep` → `MotiveWhnf`)
- `sound_const` (`Derives.const` → `MotiveEval`)
- `sound_neutralProj` (`Derives.neutralProj` → `MotiveProject`)
- `sound_instLamType` (`Derives.instLamType` → `MotiveInst`)
- `sound_appFullUses` (`Derives.appFullUses` → `MotiveInferFull`, both `.io` and `.full`)
- `sound_ioOfFull` (`Derives.ioOfFull` → `MotiveInferIO`)
- `sound_inferConst_io` (`Derives.inferConst` at `.io` → `MotiveInferIO`)
- `sound_propNo` (`Derives.propNo` → `MotiveIsProp false`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)

namespace Layered.Nbe.Sound

private theorem Avoids.app_left {W : World} {e f a : Std.U32} {i : Nat}
    (hnd : W.node e = some (.App f a)) (h : Avoids W e i) : Avoids W f i := by
  cases h with
  | app h1 hf _ => rw [hnd] at h1; cases h1; exact hf
  | _ => simp_all

private theorem Avoids.app_right {W : World} {e f a : Std.U32} {i : Nat}
    (hnd : W.node e = some (.App f a)) (h : Avoids W e i) : Avoids W a i := by
  cases h with
  | app h1 _ ha => rw [hnd] at h1; cases h1; exact ha
  | _ => simp_all

/-! ### 1. `app` (`Derives.app` → `MotiveEval`) -/

theorem sound_app {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv} {e f a : Std.U32}
    {F A R : CVal}
    (hnd : W.node e = some (.App f a))
    (ihF : SoundnessMotive W g Δ (.eval σ f F))
    (ihA : SoundnessMotive W g Δ (.eval σ a A))
    (ihR : SoundnessMotive W g Δ (.apply F A R)) :
    SoundnessMotive W g Δ (.eval σ e R) := by
  have hfoot : ∀ c, CValNames W.node R c → CFootprint W g (Form.inputNames W Δ (.eval σ e R)) c := by
    intro c hc
    refine (ihR.1 c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · exact (ihF.1 x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.appL hnd hy)))
    · exact (ihA.1 x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.appR hnd hy)))
  refine ⟨hfoot, fun L hL d n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @app _ _ _ _ _ _ _ f' a' hnd' hfden haden =>
    rw [hLnd] at hnd'; cases hnd'
    cases hpt with
    | app hnd'' hfpt hapt =>
      rw [hLnd] at hnd''; cases hnd''
      have hLF : WorldAgreesC W g (Form.inputNames W Δ (.eval σ f F)) L :=
        hL.of_sub (fun y hy => by
          rcases hy with hy | hy | hy
          · exact .inl hy
          · exact .inr (.inl hy)
          · exact .inr (.inr (.appL hnd hy)))
      have hLA : WorldAgreesC W g (Form.inputNames W Δ (.eval σ a A)) L :=
        hL.of_sub (fun y hy => by
          rcases hy with hy | hy | hy
          · exact .inl hy
          · exact .inr (.inl hy)
          · exact .inr (.inr (.appR hnd hy)))
      have hLR : WorldAgreesC W g (Form.inputNames W Δ (.apply F A R)) L := by
        refine hL.mono ?_
        rintro x (hx | hx | hx)
        · exact .ofKey (.inl hx)
        · exact (ihF.1 x hx).of_sub (fun y hy => by
            rcases hy with hy | hy | hy
            · exact .inl hy
            · exact .inr (.inl hy)
            · exact .inr (.inr (.appL hnd hy)))
        · exact (ihA.1 x hx).of_sub (fun y hy => by
            rcases hy with hy | hy | hy
            · exact .inl hy
            · exact .inr (.inl hy)
            · exact .inr (.inr (.appR hnd hy)))
      obtain ⟨T₀, hT₀⟩ := hty
      simp only [Expr.instL_app, Expr.subst_app] at hT₀
      obtain ⟨t₁, t', hfty, haty, _⟩ := Defeq.app_inv hT₀
      have hσF : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W f i) :=
        hσ.mono (fun _ hi hav => hi (Avoids.app_left hnd hav))
      have hσA : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W a i) :=
        hσ.mono (fun _ hi hav => hi (Avoids.app_right hnd hav))
      obtain ⟨hFB, F', hFrep, hFeq⟩ := ihF.2 L hLF d Γ ρ ps₀ hnd₀ k Ξ φ ls sub _ hΓ hρ hloc hσB hfm hσF hfden hfpt ⟨_, hfty⟩
      obtain ⟨hAB, A', hArep, hAeq⟩ := ihA.2 L hLA d Γ ρ ps₀ hnd₀ k Ξ φ ls sub _ hΓ hρ hloc hσB hfm hσA haden hapt ⟨_, haty⟩
      have hFeq' := hFeq _ hfty
      have hAeq' := hAeq _ haty
      have happEq : L.E[Γ] ⊢ .app ((f'{ls}).subst sub) ((a'{ls}).subst sub) ≡ .app F' A' : t'.inst _ :=
        Defeq.app_typed_congr hFeq' hAeq'
      obtain ⟨hRB, R', hRrep, hReq⟩ := ihR.2 L hLR d Γ ρ F' A' hΓ hρ hloc hFB hAB hFrep hArep ⟨_, happEq.right⟩
      refine ⟨hRB, R', hRrep, fun T hT => ?_⟩
      simp only [Expr.instL_app, Expr.subst_app] at hT ⊢
      have h1 := Defeq.retype L.hE hΓ happEq hT
      exact h1.trans (hReq T h1.right)
    | _ => simp_all
  | _ => simp_all

/-! ### 2. `beta` (`Derives.beta` → `MotiveApply`) -/

theorem sound_beta {W : World} {g : GenContextC} {Δ : Ctx} {d : Std.U32} {σ : CEnv}
    {b : Std.U32} {a r : CVal}
    (ih : SoundnessMotive W g Δ (.eval (σ.push a) b r)) :
    SoundnessMotive W g Δ (.apply (.lam d σ b) a r) := by
  have hfoot : ∀ c, CValNames W.node r c →
      CFootprint W g (Form.inputNames W Δ (.apply (.lam d σ b) a r)) c := by
    intro c hc
    refine (ih.1 c hc).of_sub ?_
    rintro x (hx | hx | hx)
    · exact .inl hx
    · rcases CEnvNames.of_push hx with hx | hx
      · exact .inr (.inr hx)
      · exact .inr (.inl (.lamEnv hx))
    · exact .inr (.inl (.lamBody hx))
  refine ⟨hfoot, fun L hL dep n Γ ρ f' a' hΓ hρ hloc hfB haB hfRep haRep hty => ?_⟩
  cases hfRep with
  | @lam _ _ _ ps₀ hnd₀ k m Ξ φ ls sub d' b' vals hsub hET hfm hcb hcell hvals hdDen _ hbDen hbpt =>
    have hL' : WorldAgreesC W g (Form.inputNames W Δ (.eval (σ.push a) b r)) L :=
      hL.of_sub (fun x hx => by
        rcases hx with hx | hx | hx
        · exact .inl hx
        · rcases CEnvNames.of_push hx with hx | hx
          · exact .inr (.inr hx)
          · exact .inr (.inl (.lamEnv hx))
        · exact .inr (.inl (.lamBody hx)))
    cases hfB with
    | lam hσB =>
      obtain ⟨T₀, hT₀⟩ := hty
      have hbeta : L.E[Γ] ⊢ .app (.lam ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift)) a' ≡
          ((b'{ls}).subst sub.lift).inst a' : T₀ :=
        WHRed.beta_defeq L.hE hΓ hT₀
      rw [Expr.subst_lift_inst] at hbeta
      obtain ⟨_, _, _, haTy, _⟩ := Defeq.app_inv hT₀
      have hσRep : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W b (i + 1)) :=
        ⟨hsub, hET, hcb, fun i hi hs => ⟨vals ⟨i, hi⟩, hcell i hi (.inr hs), hvals i hi (.inr hs)⟩⟩
      have hpushRep := hσRep.push (sup := fun i => ¬ Avoids W b i) haRep ⟨_, haTy⟩
      obtain ⟨hrB, r', hrRep, hrEq⟩ :=
        ih.2 L hL' dep Γ ρ ps₀ hnd₀ (k + 1) (Ξ.snocVar d') (Leap.EndStatement.liftFree φ) ls (sub.extend a') b'
          hΓ hρ hloc (hσB.push haB) (hfm.extend a') hpushRep hbDen hbpt ⟨T₀, hbeta.right⟩
      refine ⟨hrB, r', hrRep, fun T hT => ?_⟩
      have hb' := WHRed.beta_defeq L.hE hΓ hT
      rw [Expr.subst_lift_inst] at hb'
      exact hb'.trans (hrEq T hb'.right)

/-! ### 3. `stepDelta` (`Derives.stepDelta` → `MotiveStep`) -/

theorem sound_stepDelta {W : World} {g : GenContextC} {Δ : Ctx} {cname : Std.U32} {us : List Lvl}
    {args : List CVal} {d : DeclInfo} {value : Std.U32} {hints : env.Hints}
    {σ₀ : CEnv} {h r : CVal}
    (hdecl : W.decl cname = some d) (hkind : d.kind = .Definition value hints)
    (hsafe : d.Safe) (hlen : d.params.length = us.length)
    (hroot : σ₀.IsRoot d.params us)
    (ihE : SoundnessMotive W g Δ (.eval σ₀ value h))
    (ihS : SoundnessMotive W g Δ (.applySpine h args r)) :
    SoundnessMotive W g Δ (.step (.neutral (.const cname us .Definition) args) r) := by
  have hfoot : ∀ c, CValNames W.node r c →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const cname us .Definition) args) r)) c := by
    intro c hc
    refine (ihS.1 c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihE.1 x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (CEnvNames.of_isRoot hroot hy).elim
      · exact .step (.ofKey (.inr (.neuHead .const))) (.defVal hdecl hsafe hkind hy)
    · exact .ofKey (.inr (.neuSpine hv hxv))
  refine ⟨hfoot, fun L hL dep n Γ ρ e hΓ hρ hloc hvB hvRep hty => ?_⟩
  cases hvRep with
  | @neutral _ _ h' args' hhRep hargsLen hargsRep =>
    cases hhRep with
    | @const _ _ _ occ rc ls t hres hcoord hlsDen hden =>
      cases hvB with
      | neutral _ hargsB =>
        obtain ⟨rc', hnd, ty₀, u₀, hcoord', _, _, _, _, hdef, _, _, _, _⟩ := hL.declSound cname d occ hdecl hres
        rw [hcoord] at hcoord'; cases hcoord'
        obtain ⟨v₀, hv₀Den, hv₀pt, hv₀Ty, hdeltaEq⟩ := hdef value hints hkind hsafe
        have hlsLen : ls.length = d.params.length := by rw [← hlsDen.length_eq, hlen]
        let lsFun : Param d.params.length → Level L.ps.length := fun i => ls[i.val]'(by omega)
        have hdelta := hdeltaEq ls hlsLen t hden
        have hdeltaW : L.E[Γ] ⊢ t.wkClosed ≡ (v₀{lsFun}).wkClosed : (ty₀{lsFun}).wkClosed :=
          Defeq.wkClosed_defeq hΓ hdelta
        have hLE : WorldAgreesC W g (Form.inputNames W Δ (.eval σ₀ value h)) L := by
          refine hL.mono ?_
          rintro y (hy | hy | hy)
          · exact .ofKey (.inl hy)
          · exact (CEnvNames.of_isRoot hroot hy).elim
          · exact .step (.ofKey (.inr (.neuHead .const))) (.defVal hdecl hsafe hkind hy)
        have hLS : WorldAgreesC W g (Form.inputNames W Δ (.applySpine h args r)) L := by
          refine hL.mono ?_
          rintro x (hx | hx | ⟨v, hv, hxv⟩)
          · exact .ofKey (.inl hx)
          · exact (ihE.1 x hx).mono (fun y hy => by
              rcases hy with hy | hy | hy
              · exact .ofKey (.inl hy)
              · exact (CEnvNames.of_isRoot hroot hy).elim
              · exact .step (.ofKey (.inr (.neuHead .const))) (.defVal hdecl hsafe hkind hy))
          · exact .ofKey (.inr (.neuSpine hv hxv))
        have hsub0 : (v₀{lsFun}).subst (Fin.elim0 : Subst L.ζ L.ps.length 0 n) =
            (v₀{lsFun}).wkClosed := by
          have : ∀ (m : Nat) (x : Expr L.ζ L.ps.length 0),
              x.subst (Fin.elim0 : Subst L.ζ L.ps.length 0 m) = x.wkClosed := by
            intro m x
            induction m with
            | zero =>
              have hfun : (Fin.elim0 : Subst L.ζ L.ps.length 0 0) = Subst.id := funext fun x => Fin.elim0 x
              rw [hfun, Expr.subst_id]; rfl
            | succ m ih =>
              rw [Expr.wkClosed, ← ih, Expr.wk, Expr.wkFrom, Expr.subst_rename]
              congr 1; funext v; exact Fin.elim0 v
          exact this n _
        have hv0Ty' : L.E[Γ] ⊢ (v₀{lsFun}).subst Fin.elim0 :
            (ty₀{lsFun}).wkClosed := by
          rw [hsub0]; exact hdeltaW.right
        obtain ⟨hhB, hVal, hhRep, hhEq⟩ :=
          ihE.2 L hLE dep Γ ρ d.params hnd 0 .nil (fun _ => none) lsFun Fin.elim0 v₀
            hΓ hρ hloc (CEnv.Below.of_isRoot hroot) FreeMapSound.empty
            (CEnvRepOn.of_isRoot hnd hroot hlsLen hlsDen _) hv₀Den hv₀pt ⟨_, hv0Ty'⟩
        have hth : L.E[Γ] ⊢ t.wkClosed ≡ hVal : (ty₀{lsFun}).wkClosed := by
          have h1 := hhEq _ hv0Ty'
          rw [hsub0] at h1
          exact hdeltaW.trans h1
        have hF2 : List.Forall₂ (RepC W L Γ ρ) args args' :=
          List.forall₂_iff_get.mpr ⟨hargsLen, fun i hi _ => hargsRep i hi⟩
        obtain ⟨T₀, hT₀⟩ := hty
        have hspCong := Defeq.applyArgs_head_congr L.hE hΓ hth hT₀
        obtain ⟨hrB, r', hrRep, hrEq⟩ :=
          ihS.2 L hLS dep Γ ρ hVal args' hΓ hρ hloc hhB hargsB hhRep hF2 ⟨T₀, hspCong.right⟩
        refine ⟨hrB, r', hrRep, fun T hT => ?_⟩
        have hc := Defeq.applyArgs_head_congr L.hE hΓ hth hT
        exact hc.trans (hrEq T hc.right)

/-! ### 4. `whnfRefl` and `whnfStep` (`MotiveWhnf`) -/

theorem sound_whnfRefl {W : World} {g : GenContextC} {Δ : Ctx} {v : CVal} :
    SoundnessMotive W g Δ (.whnf v v) :=
  ⟨fun _ hc => .ofKey (.inr hc),
   fun _ _ _ _ _ _ e _ _ _ hvB hvRep _ => ⟨hvB, e, hvRep, fun _ hT => hT⟩⟩

theorem sound_whnfStep {W : World} {g : GenContextC} {Δ : Ctx} {v v' r : CVal}
    (ihS : SoundnessMotive W g Δ (.step v v'))
    (ihW : SoundnessMotive W g Δ (.whnf v' r)) :
    SoundnessMotive W g Δ (.whnf v r) := by
  have hfoot : ∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.whnf v r)) c := by
    intro c hc
    refine (ihW.1 c hc).mono ?_
    rintro x (hx | hx)
    · exact .ofKey (.inl hx)
    · exact ihS.1 x hx
  refine ⟨hfoot, fun L hL dep n Γ ρ e hΓ hρ hloc hvB hvRep hty => ?_⟩
  have hLW : WorldAgreesC W g (Form.inputNames W Δ (.whnf v' r)) L :=
    hL.mono (fun x hx => by rcases hx with hx | hx; exact .ofKey (.inl hx); exact ihS.1 x hx)
  obtain ⟨hv'B, e', hv'Rep, hstepEq⟩ := ihS.2 L hL dep Γ ρ e hΓ hρ hloc hvB hvRep hty
  obtain ⟨T₀, hT₀⟩ := hty
  have h1 := hstepEq T₀ hT₀
  obtain ⟨hrB, r', hrRep, hwhnfEq⟩ := ihW.2 L hLW dep Γ ρ e' hΓ hρ hloc hv'B hv'Rep ⟨T₀, h1.right⟩
  refine ⟨hrB, r', hrRep, fun T hT => ?_⟩
  have hs := hstepEq T hT
  exact hs.trans (hwhnfEq T hs.right)

/-! ### 5. `const` and `neutralProj`

`Derives.const` and `Derives.neutralProj` impose `ClassFits` and `ProjStuck`, respectively.
The soundness proofs use only the declaration and representation evidence. -/

theorem sound_const {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv} {e n : Std.U32}
    {us : expr_ast.universe_args.UniverseArgs} {ls : List Lvl} {c : nbe.Class} {v : CVal}
    (hnd : W.node e = some (.Const n us)) (hargs : W.args us = some ls)
    (hv : v = .neutral (.const n (ls.map (·.under σ)) c) List.nil) :
    SoundnessMotive W g Δ (.eval σ e v) := by
  subst hv
  have hfoot : ∀ x, CValNames W.node (.neutral (.const n (ls.map (·.under σ)) c) List.nil) x →
      CFootprint W g (Form.inputNames W Δ (.eval σ e (.neutral (.const n (ls.map (·.under σ)) c) List.nil))) x := by
    intro x hx
    cases hx with
    | neuHead hh => cases hh; exact .ofKey (.inr (.inr (.const hnd)))
    | neuSpine hm _ => cases hm
  refine ⟨hfoot, fun L hL dep m Γ ρ ps₀ hnd₀ k m' Ξ φ lsFun sub e' hΓ _ _ _ _ hσ hden _ _ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @const _ _ _ _ _ _ _ ls₀ occ rc t hnd' hres hcoord huden hdenCoord =>
    rw [hLnd] at hnd'; cases hnd'
    have hmapDen : List.Forall₂ (LvlDenotes L.ps) (ls.map (·.under σ)) (ls₀.map (fun lv => lv{lsFun})) := by
      have hraw : List.Forall₂ (RawUnivEval L.srcLevels) (Leap.EndStatement.UniverseArgs.toList us) ls := by
        unfold World.args at hargs
        have aux : ∀ (xs : List Std.U32) (ys : List Lvl),
            xs.mapM W.level = some ys → List.Forall₂ (RawUnivEval L.srcLevels) xs ys := by
          intro xs
          induction xs with
          | nil => intro ys h; simp at h; subst h; exact .nil
          | cons a rest ih =>
            intro ys h
            simp only [List.mapM_cons] at h
            cases ha : W.level a with
            | none => simp [ha] at h
            | some ua =>
              simp only [ha, Bind.bind, Option.bind] at h
              cases hrest : rest.mapM W.level with
              | none => simp [hrest] at h
              | some urest =>
                simp only [hrest, Pure.pure] at h
                cases h
                exact .cons (hL.levelsAgree a ua ha) (ih urest hrest)
        exact aux _ ls hargs
      have hpair : ∀ (xs : List Std.U32) (ys : List Lvl) (zs : List (Level ps₀.length)),
          List.Forall₂ (RawUnivEval L.srcLevels) xs ys →
          List.Forall₂ (UnivDenotes L.srcLevels ps₀ hnd₀) xs zs →
          List.Forall₂ (LvlDenotes L.ps) (ys.map (·.under σ)) (zs.map (fun lv => lv{lsFun})) := by
        intro xs ys zs h1 h2
        induction h1 generalizing zs with
        | nil => cases h2; exact .nil
        | cons ha _ ih =>
          cases h2 with
          | cons hb h2' =>
            have hinst : LvlDenotes L.ps (Lvl.under _ σ) _ :=
              LvlDenotes.inst (s := σ.subst) hσ.1 (UnivDenotes_lvlDenotes hb ha)
            exact .cons hinst (ih _ h2')
      exact hpair _ ls ls₀ hraw huden
    have hdenInst := denoteCoord_instL lsFun hdenCoord
    refine ⟨.neutral .const (fun _ ha => by cases ha), (t{lsFun}).wkClosed,
      RepC.neutral (args' := List.nil) (.const hres hcoord hmapDen hdenInst) rfl (fun _ hi => by cases hi),
      fun T hT => ?_⟩
    rw [Expr.wkClosed_instL_subst] at hT ⊢
    exact hT
  | _ => simp_all

theorem sound_neutralProj {W : World} {g : GenContextC} {Δ : Ctx} {s : CVal} {n : Std.U32}
    {i : Nat} :
    SoundnessMotive W g Δ (.project s n i (.neutral (.proj n i s) List.nil)) := by
  refine ⟨fun c hc => ?_, fun L _ dep m Γ ρ _ _ _ hsB => ⟨fun _ _ _ => .neutral (.proj hsB) (fun _ ha => by cases ha), fun p' hpRep _ => ?_⟩⟩
  · cases hc with
    | neuHead hh =>
      cases hh with
      | projOwner => exact .ofKey (.inr (.inr rfl))
      | projRecv hr => exact .ofKey (.inr (.inl hr))
    | neuSpine hm _ => cases hm
  · refine ⟨.neutral (.proj hsB) (fun _ ha => by cases ha), p',
      RepC.neutral (args' := List.nil) hpRep rfl (fun _ hi => by cases hi), fun _ hT => hT⟩

/-! ### 6. `instLamType` (`Derives.instLamType` → `MotiveInst`) -/

theorem sound_instLamType {W : World} {g : GenContextC} {Δ : Ctx} {dom : CVal} {σ : CEnv}
    {body : Std.U32} {a τ : CVal}
    (ih : SoundnessMotive W g Δ (.infer .io (σ.push a) body τ)) :
    SoundnessMotive W g Δ (.inst (.lamType dom σ body) a τ) := by
  have hfoot : ∀ c, CValNames W.node τ c →
      CFootprint W g (Form.inputNames W Δ (.inst (.lamType dom σ body) a τ)) c := by
    intro c hc
    refine (ih.1 c hc).of_sub ?_
    rintro x (hx | hx | hx)
    · exact .inl hx
    · rcases CEnvNames.of_push hx with hx | hx
      · exact .inr (.inr hx)
      · exact .inr (.inl (.lamTypeEnv hx))
    · exact .inr (.inl (.lamTypeBody hx))
  refine ⟨hfoot, fun L hL dep n Γ ρ D B u hΓ hρ hloc hpB haB hpRep hPiTy => ⟨fun a' haTy haOr => ?_, fun _ _ _ h => by cases h⟩⟩
  cases hpRep with
  | @lamType _ _ _ ps₀ hnd₀ k m' Ξ' φ ls sub _ b' _ vals _ hsub hET hfm hcb hcell hvals hbDen hbpt hbTy =>
    cases hpB with
    | lamType _ hσB =>
      have hL' : WorldAgreesC W g (Form.inputNames W Δ (.infer .io (σ.push a) body τ)) L :=
        hL.of_sub (fun x hx => by
          rcases hx with hx | hx | hx
          · exact .inl hx
          · rcases CEnvNames.of_push hx with hx | hx
            · exact .inr (.inr hx)
            · exact .inr (.inl (.lamTypeEnv hx))
          · exact .inr (.inl (.lamTypeBody hx)))
      have hσRep : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W body (i + 1)) :=
        ⟨hsub, hET, hcb, fun i hi hs => ⟨vals ⟨i, hi⟩, hcell i hi hs, hvals i hi hs⟩⟩
      have hpushRep : CEnvRepOn W L Γ ρ (σ.push a) ps₀ hnd₀ (k + 1) ls (sub.extend a')
          (fun i => ¬ Avoids W body i) := by
        rcases haOr with haRep | ⟨_, hav⟩
        · exact hσRep.push haRep ⟨D, haTy⟩
        · exact hσRep.push_unused (fun h0 => h0 hav) ⟨D, haTy⟩
      have hbInst : L.E[Γ] ⊢ ((b'{ls}).subst sub.lift).inst a' : B.inst a' :=
        hbTy.substitution (SubstWF.inst hΓ haTy)
      rw [Expr.subst_lift_inst] at hbInst
      obtain ⟨hτB, R, hRRep, hbR⟩ :=
        ih.2 L hL' dep Γ ρ ps₀ hnd₀ (k + 1) Ξ' (Leap.EndStatement.liftFree φ) ls (sub.extend a') b'
          hΓ hρ hloc (hσB.push haB) (hfm.extend a') hpushRep hbDen hbpt ⟨B.inst a', hbInst⟩
      refine ⟨hτB, R, hRRep, fun u' hBu' => ?_⟩
      have hteq := Defeq.uniqTy L.hE hΓ hbInst hbR
      obtain ⟨uR, hEq⟩ := hteq.sort_uniq L.hE hΓ
      exact Defeq.retype L.hE hΓ hEq hBu'

/-! ### 7. `appFullUses` (`Derives.appFullUses` → `MotiveInferFull`, BOTH `.io` and `.full`) -/

theorem sound_appFullUses {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv}
    {e f a : Std.U32} {T P D ta A τ : CVal} {dir : Bool}
    (hnd : W.node e = some (.App f a))
    (ihF : SoundnessMotive W g Δ (.infer .full σ f T))
    (ihW : SoundnessMotive W g Δ (.whnf T P))
    (hpi : IsPi P)
    (ihD : SoundnessMotive W g Δ (.dom P D))
    (ihA : SoundnessMotive W g Δ (.infer .full σ a ta))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv D ta))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv ta D))
    (ihEv : SoundnessMotive W g Δ (.eval σ a A))
    (ihI : SoundnessMotive W g Δ (.inst P A τ)) :
    SoundnessMotive W g Δ (.infer .full σ e τ) := by
  have hfootF : ∀ x, CValNames W.node T x →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) x := fun x hx =>
    (ihF.1.1 x hx).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appL hnd hy)))
  have hfootP : ∀ x, CValNames W.node P x →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) x := fun x hx =>
    (ihW.1 x hx).mono (fun y hy => by rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootF y hy)
  have hfootA : ∀ x, CValNames W.node A x →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) x := fun x hx =>
    (ihEv.1 x hx).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appR hnd hy)))
  have hfootD : ∀ x, CValNames W.node D x →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) x := fun x hx =>
    (ihD.1 x hx).mono (fun y hy => by rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootP y hy)
  have hfootTa : ∀ x, CValNames W.node ta x →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) x := fun x hx =>
    (ihA.1.1 x hx).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appR hnd hy)))
  have hfoot : ∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) c := by
    intro c hc
    refine (ihI.1 c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · exact hfootP x hx
    · exact hfootA x hx
  have hIO : MotiveInferIO W g Δ σ e τ := by
    refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    cases hden with
    | @app _ _ _ _ _ _ _ f' a' hnd' hfden haden =>
      rw [hLnd] at hnd'; cases hnd'
      cases hpt with
      | app hnd'' hfpt hapt =>
        rw [hLnd] at hnd''; cases hnd''
        obtain ⟨U₀, hU₀⟩ := hty
        simp only [Expr.instL_app, Expr.subst_app] at hU₀
        obtain ⟨t₁, t', hfty, haty, _⟩ := Defeq.app_inv hU₀
        have hLF : WorldAgreesC W g (Form.inputNames W Δ (.infer .io σ f T)) L :=
          hL.of_sub (fun y hy => by
            rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appL hnd hy)))
        have hLA : WorldAgreesC W g (Form.inputNames W Δ (.eval σ a A)) L :=
          hL.of_sub (fun y hy => by
            rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appR hnd hy)))
        have hLW : WorldAgreesC W g (Form.inputNames W Δ (.whnf T P)) L :=
          hL.mono (fun x hx => by rcases hx with hx | hx; exact .ofKey (.inl hx); exact hfootF x hx)
        have hLI : WorldAgreesC W g (Form.inputNames W Δ (.inst P A τ)) L :=
          hL.mono (fun x hx => by
            rcases hx with hx | hx | hx
            · exact .ofKey (.inl hx)
            · exact hfootP x hx
            · exact hfootA x hx)
        have hσF : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W f i) :=
          hσ.mono (fun _ hi hav => hi (Avoids.app_left hnd hav))
        have hσA : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W a i) :=
          hσ.mono (fun _ hi hav => hi (Avoids.app_right hnd hav))
        obtain ⟨hTB, T', hTRep, hfT'⟩ :=
          ihF.1.2 L hLF dep Γ ρ ps₀ hnd₀ k Ξ φ ls sub _ hΓ hρ hloc hσB hfm hσF hfden hfpt ⟨_, hfty⟩
        have ⟨uT, hTuT⟩ := hfT'.regular
        obtain ⟨hPB, P', hPRep, hTPEq⟩ :=
          ihW.2 L hLW dep Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort uT, hTuT⟩
        have hTPEq' := hTPEq _ hTuT
        have hfP' : L.E[Γ] ⊢ (f'{ls}).subst sub : P' := Defeq.defeqDF hTPEq' hfT'
        -- `IsPi P` forces `P' = .forallE D₀ B₀` by inversion on `hPRep`
        have hPform : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
          cases P <;> simp [IsPi] at hpi <;> cases hPRep <;> exact ⟨_, _, rfl⟩
        obtain ⟨D₀, B₀, rfl⟩ := hPform
        have hteqPi := Defeq.uniqTy L.hE hΓ hfty hfP'
        have ⟨hDeq, _⟩ := hteqPi.forallE_inj L.hE hΓ
        have haD₀ : L.E[Γ] ⊢ (a'{ls}).subst sub : D₀ := hDeq.conv haty
        obtain ⟨hAB, A', hARep, haAEq⟩ :=
          ihEv.2 L hLA dep Γ ρ ps₀ hnd₀ k Ξ φ ls sub _ hΓ hρ hloc hσB hfm hσA haden hapt ⟨D₀, haD₀⟩
        have haAEq' := haAEq D₀ haD₀
        obtain ⟨hτB, R, hRRep, hBR⟩ :=
          (ihI.2 L hLI dep Γ ρ D₀ B₀ uT hΓ hρ hloc hPB hAB hPRep hTPEq'.right).1 A' haAEq'.right (.inl hARep)
        have ⟨⟨_, hD₀u⟩, ⟨_, hB₀u⟩⟩ := Defeq.forallE_inv hTPEq'.right
        have hBR' := hBR _ (hB₀u.inst_congr haAEq'.right)
        have happ1 : L.E[Γ] ⊢ .app ((f'{ls}).subst sub) ((a'{ls}).subst sub) : B₀.inst ((a'{ls}).subst sub) :=
          Defeq.appDF hD₀u hB₀u hfP' haD₀ (hB₀u.inst_congr haD₀)
        have hinstEq : L.E[Γ] ⊢ B₀.inst ((a'{ls}).subst sub) ≡ B₀.inst A' : .sort _ :=
          hB₀u.inst_congr haAEq'
        refine ⟨hτB, R, hRRep, ?_⟩
        simp only [Expr.instL_app, Expr.subst_app]
        exact Defeq.defeqDF (hinstEq.trans hBR') happ1
      | _ => simp_all
    | _ => simp_all
  refine ⟨hIO, fun hu L hL hps hLu dep n k Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ => ?_⟩
  have hLF : WorldAgreesC W g (Form.inputNames W Δ (.infer .full σ f T)) L :=
    hL.of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appL hnd hy)))
  have hLA : WorldAgreesC W g (Form.inputNames W Δ (.infer .full σ a ta)) L :=
    hL.of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appR hnd hy)))
  have hLEv : WorldAgreesC W g (Form.inputNames W Δ (.eval σ a A)) L :=
    hL.of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appR hnd hy)))
  have hLW : WorldAgreesC W g (Form.inputNames W Δ (.whnf T P)) L :=
    hL.mono (fun x hx => by rcases hx with hx | hx; exact .ofKey (.inl hx); exact hfootF x hx)
  have hLD : WorldAgreesC W g (Form.inputNames W Δ (.dom P D)) L :=
    hL.mono (fun x hx => by rcases hx with hx | hx; exact .ofKey (.inl hx); exact hfootP x hx)
  have hLI : WorldAgreesC W g (Form.inputNames W Δ (.inst P A τ)) L :=
    hL.mono (fun x hx => by
      rcases hx with hx | hx | hx; exact .ofKey (.inl hx); exact hfootP x hx; exact hfootA x hx)
  have hσF : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W f i) :=
    hσ.mono (fun _ hi hav => hi (Avoids.app_left hnd hav))
  have hσA : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W a i) :=
    hσ.mono (fun _ hi hav => hi (Avoids.app_right hnd hav))
  obtain ⟨hTB, f', T', hfDen, hfpt, hTRep, hfTy, hfAlt⟩ :=
    ihF.2 hu L hLF hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσF
  have ⟨uT, hTuT⟩ := hfTy.regular
  obtain ⟨hPB, P', hPRep, hTPEq⟩ :=
    ihW.2 L hLW dep Γ ρ T' hΓ hρ hloc.2 hTB hTRep ⟨.sort uT, hTuT⟩
  have hTPEq' := hTPEq (.sort uT) hTuT
  have hfP' : L.E[Γ] ⊢ f'.subst sub : P' := Defeq.defeqDF hTPEq' hfTy
  have hPform : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
    cases P <;> simp [IsPi] at hpi <;> cases hPRep <;> exact ⟨_, _, rfl⟩
  obtain ⟨D₀, B₀, rfl⟩ := hPform
  have ⟨⟨uD₀, hD₀Ty⟩, ⟨uB₀, hB₀Ty⟩⟩ := Defeq.forallE_inv hTPEq'.right
  obtain ⟨hDB, D', hDRep, hDEq⟩ :=
    ihD.2.1 L hLD dep Γ ρ D₀ B₀ hΓ hρ hloc.2 hPB (.inl hPRep) ⟨uD₀, hD₀Ty⟩
  have hDEq' := hDEq uD₀ hD₀Ty
  obtain ⟨htaB, a', ta', haDen, hapt, htaRep, haTy, haAlt⟩ :=
    ihA.2 hu L hLA hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσA
  have ⟨uTa, htaSort⟩ := haTy.regular
  have hDtaEq : L.E[Γ] ⊢ D' ≡ ta' : .sort uD₀ := by
    cases hdir : dir with
    | true =>
      have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv D ta)) L :=
        hL.mono (fun x hx => by rcases hx with hx | hx | hx; exact .ofKey (.inl hx); exact hfootD x hx; exact hfootTa x hx)
      exact ihC1 hdir L hLC dep Γ ρ D' ta' (.sort uD₀) (.sort uTa) hΓ hρ hloc.2 hDB htaB hDRep htaRep hDEq'.right htaSort
    | false =>
      have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv ta D)) L :=
        hL.mono (fun x hx => by rcases hx with hx | hx | hx; exact .ofKey (.inl hx); exact hfootTa x hx; exact hfootD x hx)
      have hsym := ihC2 hdir L hLC dep Γ ρ ta' D' (.sort uTa) (.sort uD₀) hΓ hρ hloc.2 htaB hDB htaRep hDRep htaSort hDEq'.right
      exact Defeq.retype L.hE hΓ hsym.symm hDEq'.right
  have hD₀taEq : L.E[Γ] ⊢ D₀ ≡ ta' : .sort uD₀ := hDEq'.trans hDtaEq
  have haD₀ : L.E[Γ] ⊢ a'.subst sub : D₀ := Defeq.defeqDF hD₀taEq.symm haTy
  have haD₀_instL : L.E[Γ] ⊢ Expr.subst sub (a'{Level.param (ℓ := L.ps.length)}) : D₀ := by simpa using haD₀
  obtain ⟨hAB, A', hARep, haAEq⟩ :=
    ihEv.2 L hLEv dep Γ ρ L.ps L.hnodup k Ξ φ Level.param sub a' hΓ hρ hloc.2 hσB hfm.1 hσA haDen hapt ⟨D₀, haD₀_instL⟩
  have haAEq' : L.E[Γ] ⊢ a'.subst sub ≡ A' : D₀ := by simpa using haAEq D₀ haD₀_instL
  obtain ⟨hτB, R, hRRep, hBR⟩ :=
    (ihI.2 L hLI dep Γ ρ D₀ B₀ uT hΓ hρ hloc.2 hPB hAB hPRep hTPEq'.right).1 A' haAEq'.right (.inl hARep)
  have hBR' := hBR uB₀ (hB₀Ty.inst_congr haAEq'.right)
  have happTy : L.E[Γ] ⊢ .app (f'.subst sub) (a'.subst sub) : B₀.inst (a'.subst sub) :=
    Defeq.appDF hD₀Ty hB₀Ty hfP' haD₀ (hB₀Ty.inst_congr haD₀)
  have hinstEq : L.E[Γ] ⊢ B₀.inst (a'.subst sub) ≡ B₀.inst A' : .sort uB₀ :=
    hB₀Ty.inst_congr haAEq'
  have happR : L.E[Γ] ⊢ (Expr.app f' a').subst sub : R :=
    Defeq.defeqDF (hinstEq.trans hBR') happTy
  refine ⟨hτB, .app f' a', R, .app (hL.nodesAgree e _ hnd) hfDen haDen,
    .app (hL.nodesAgree e _ hnd) hfpt hapt, hRRep, happR, ?_⟩
  intro e₂ he₂
  have hLnd := hL.nodesAgree e _ hnd
  cases he₂ with
  | app hnd' hf₂ ha₂ =>
    rw [hLnd] at hnd'; cases hnd'
    have hfEq := Defeq.defeqDF hTPEq' (hfAlt _ hf₂)
    have haEq := Defeq.defeqDF hD₀taEq.symm (haAlt _ ha₂)
    have hcongr := Defeq.app_typed_congr hfEq haEq
    exact Defeq.defeqDF (hinstEq.trans hBR') hcongr
  | _ => simp only [hLnd, Option.some.injEq, reduceCtorEq] at *

/-! ### 8. `ioOfFull` (`Derives.ioOfFull` → `MotiveInferIO`) -/

theorem sound_ioOfFull {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv} {e : Std.U32}
    {τ : CVal} {ps sc u pa}
    (ih : SoundnessMotive W g (Δ.rescope ps sc u pa) (.infer .full σ e τ)) :
    SoundnessMotive W g Δ (.infer .io σ e τ) :=
  ih.1

/-! ### 8b. `vtypeIOOfFull` (`Derives.vtypeIOOfFull` → `MotiveVTypeIO`) -/

theorem sound_vtypeIOOfFull {W : World} {g : GenContextC} {Δ : Ctx} {v τ : CVal}
    {ps sc u pa}
    (ih : SoundnessMotive W g (Δ.rescope ps sc u pa) (.vtype .full v τ)) :
    SoundnessMotive W g Δ (.vtype .io v τ) :=
  ih.1

/-! ### 9. `inferConst` at `.io` (`Derives.inferConst` `.io` → `MotiveInferIO`) -/

theorem sound_inferConst_io {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv} {e n : Std.U32}
    {us : expr_ast.universe_args.UniverseArgs} {ls : List Lvl} {T : CVal}
    (hnd : W.node e = some (.Const n us)) (hargs : W.args us = some ls)
    (ihCT : SoundnessMotive W g Δ (.constType n (ls.map (·.under σ)) T)) :
    SoundnessMotive W g Δ (.infer .io σ e T) := by
  have hfoot : ∀ c, CValNames W.node T c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e T)) c := by
    intro c hc
    exact (ihCT.1 c hc).of_sub (fun x hx => by
      rcases hx with hx | rfl; exact .inl hx; exact .inr (.inr (.const hnd)))
  refine ⟨hfoot, fun L hL dep m Γ ρ ps₀ hnd₀ k m' Ξ φ lsFun sub e' hΓ _ hloc _ _ hσ hden _ _ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @const _ _ _ _ _ _ _ ls₀ occ rc t hnd' hres hcoord huden hdenCoord =>
    rw [hLnd] at hnd'; cases hnd'
    have hLCT : WorldAgreesC W g (Form.inputNames W Δ (.constType n (ls.map (·.under σ)) T)) L :=
      hL.of_sub (fun x hx => by rcases hx with hx | rfl; exact .inl hx; exact .inr (.inr (.const hnd)))
    have hmapDen : List.Forall₂ (LvlDenotes L.ps) (ls.map (·.under σ)) (ls₀.map (fun lv => lv{lsFun})) := by
      unfold World.args at hargs
      have aux : ∀ (xs : List Std.U32) (ys : List Lvl) (zs : List (Level ps₀.length)),
          xs.mapM W.level = some ys →
          List.Forall₂ (UnivDenotes L.srcLevels ps₀ hnd₀) xs zs →
          List.Forall₂ (LvlDenotes L.ps) (ys.map (·.under σ)) (zs.map (fun lv => lv{lsFun})) := by
        intro xs
        induction xs with
        | nil =>
          intro ys zs h1 h2; simp at h1; subst h1; cases h2; exact .nil
        | cons a rest ih =>
          intro ys zs h1 h2
          simp only [List.mapM_cons] at h1
          cases ha : W.level a with
          | none => simp [ha] at h1
          | some ua =>
            simp only [ha, Bind.bind, Option.bind] at h1
            cases hrest : rest.mapM W.level with
            | none => simp [hrest] at h1
            | some urest =>
              simp only [hrest, Pure.pure] at h1
              cases h1
              cases h2 with
              | cons hb h2' =>
                have hinst : LvlDenotes L.ps (ua.under σ) _ :=
                  LvlDenotes.inst (s := σ.subst) hσ.1 (UnivDenotes_lvlDenotes hb (hL.levelsAgree a ua ha))
                exact .cons hinst (ih urest _ hrest h2')
      exact aux _ ls ls₀ hargs huden
    have hdenInst := denoteCoord_instL lsFun hdenCoord
    obtain ⟨hT0, T', hTRep, hty⟩ :=
      ihCT.2 L hLCT Γ ρ occ rc _ (t{lsFun}) hΓ hloc hres hcoord hmapDen hdenInst
    refine ⟨hT0.mono (Nat.zero_le dep), T', hTRep, ?_⟩
    rw [Expr.wkClosed_instL_subst]
    exact hty
  | _ => simp_all

/-! ### 10. `propNo` (`Derives.propNo` → `MotiveIsProp false`) -/

theorem sound_propNo {W : World} {g : GenContextC} {Δ : Ctx} {T : CVal} {h : CHead}
    {args : List CVal} {S : CVal} {l : Lvl}
    (ihW1 : SoundnessMotive W g Δ (.whnf T (.neutral h args)))
    (ihVT : SoundnessMotive W g Δ (.vtype .io (.neutral h args) S))
    (ihW2 : SoundnessMotive W g Δ (.whnf S (.sort l)))
    (hne : l ≠ Lvl.zero) :
    SoundnessMotive W g Δ (.isProp T false) := by
  intro L hL dep n Γ ρ T' hΓ hρ hloc hTB hTRep hTsort
  have hLW1 : WorldAgreesC W g (Form.inputNames W Δ (.whnf T (.neutral h args))) L := hL
  have hfootN : ∀ x, CValNames W.node (.neutral h args) x →
      CFootprint W g (Form.inputNames W Δ (.isProp T false)) x := ihW1.1
  have hLVT : WorldAgreesC W g (Form.inputNames W Δ (.vtype .io (.neutral h args) S)) L :=
    hL.mono (fun x hx => by rcases hx with hx | hx; exact .ofKey (.inl hx); exact hfootN x hx)
  have hfootS : ∀ x, CValNames W.node S x →
      CFootprint W g (Form.inputNames W Δ (.isProp T false)) x := fun x hx =>
    (ihVT.1 x hx).mono (fun y hy => by rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootN y hy)
  have hLW2 : WorldAgreesC W g (Form.inputNames W Δ (.whnf S (.sort l))) L :=
    hL.mono (fun x hx => by rcases hx with hx | hx; exact .ofKey (.inl hx); exact hfootS x hx)
  obtain ⟨u, hTu⟩ := hTsort
  obtain ⟨hNB, N', hNRep, hTNEq⟩ := ihW1.2 L hLW1 dep Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort u, hTu⟩
  have hTNEq' := hTNEq (.sort u) hTu
  obtain ⟨hSB, S', hSRep, hNS'⟩ := ihVT.2 L hLVT dep Γ ρ N' hΓ hρ hloc hNB hNRep ⟨.sort u, hTNEq'.right⟩
  have ⟨uS, hSuS⟩ := hNS'.regular
  obtain ⟨_, S2, hS2Rep, hS2Eq⟩ := ihW2.2 L hLW2 dep Γ ρ S' hΓ hρ hloc hSB hSRep ⟨.sort uS, hSuS⟩
  cases hS2Rep with
  | @sort _ lv hlv =>
    have hNSort : L.E[Γ] ⊢ N' : .sort lv := Defeq.defeqDF (hS2Eq (.sort uS) hSuS) hNS'
    intro hProp
    have hNProp : L.E[Γ] ⊢ N' : .sort .zero := (hTNEq (.sort .zero) hProp).right
    have hEq := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hNSort hNProp)
    subst hEq
    exact hne hlv.eq_zero_of_zero

end Layered.Nbe.Sound
