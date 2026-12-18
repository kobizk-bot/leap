import Layered.Nbe.Sound.MetaleanHelpers

/-!
# Per-Rule Preservation Proofs: Rescoped Checks & Bidirectional Checker

Per-rule preservation proofs against the frozen `Judgments.lean` and `Motives.lean` at
`db1a7b6e21`:
1. `sound_bodiesTyped` (`Derives.bodiesTyped` → `MotiveBodiesTyped`, exercising rescoped
   `.infer .full` premises via `MotiveInferIO` inside `MotiveInferFull` without `ps = L.ps`);
2. `sound_convEta` (`Derives.convEta` → full `MotiveConv` including both orientations of
   `HalfTypedConstConv`, exercising rescoped `.infer .full` & `.vtype .full` + `Defeq.lam_eta_eq`);
3. `sound_convEtaR` (`Derives.convEtaR` → full `MotiveConv`, symmetric to `convEta`);
4. `sound_checkValueBase` (`Derives.checkValueBase` → `MotiveCheckValue`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes fixedSpellings)

namespace Layered.Nbe.Sound

private theorem cEnvNames_push_elim {W : World} {σ : CEnv} {x : CVal} {c : Std.U32}
    (h : CEnvNames W.node (σ.push x) c) :
    CValNames W.node x c ∨ CEnvNames W.node σ c := by
  cases σ with
  | mk s cs =>
    cases h with
    | cell hmem hv =>
      rcases List.mem_cons.mp hmem with h0 | htail
      · cases h0; exact .inl hv
      · exact .inr (.cell htail hv)

/-! ### Helper: `β`-reduction of a weakened lambda applied to `Fin.last n` -/

theorem Defeq.beta_wk_last {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {D D' : Expr ζ ℓ n} {B TB : Expr ζ ℓ (n + 1)} {uD : Level ℓ}
    (hΓ : E[Γ] ⊢ ok)
    (hDD' : E[Γ] ⊢ D ≡ D' : .sort uD)
    (hB : E[Γ.snoc D] ⊢ B : TB) :
    E[Γ.snoc D'] ⊢ .app (Expr.lam D B).wk (.var (Fin.last n)) ≡ B : TB := by
  have ⟨uB, hTB⟩ := hB.regular
  have hΓ' : E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨uD, hDD'.right⟩
  have hB' : E[Γ.snoc D'] ⊢ B : TB := Defeq.snocConv hDD' hB
  have hTB' : E[Γ.snoc D'] ⊢ TB : .sort uB := Defeq.snocConv hDD' hTB
  have hDw : E[Γ.snoc D'] ⊢ D.wk : .sort uD := Defeq.wk D' hDD'.left
  have hDD'w : E[Γ.snoc D'] ⊢ D.wk ≡ D'.wk : .sort uD := Defeq.wk D' hDD'
  have hvar : E[Γ.snoc D'] ⊢ .var (Fin.last n) : D.wk := by
    have hv : E[Γ.snoc D'] ⊢ .var (Fin.last n) : (Γ.snoc D').get (Fin.last n) := hΓ'.var (Fin.last n)
    have hget : (Γ.snoc D').get (Fin.last n) = D'.wk := by simp [Ctx.get]
    rw [hget] at hv
    exact Defeq.defeqDF hDD'w.symm hv
  have hBw : E[(Γ.snoc D').snoc D.wk] ⊢ B.wkFrom n : TB.wkFrom n :=
    Defeq.wkFrom Γ (.snoc .nil D) D' hB
  have hTBw : E[(Γ.snoc D').snoc D.wk] ⊢ TB.wkFrom n : .sort uB :=
    Defeq.wkFrom Γ (.snoc .nil D) D' hTB
  have hbeta := Defeq.beta hDw hTBw hBw hvar
    (by rw [Expr.inst_wkFrom_last]; exact hTB')
    (by rw [Expr.inst_wkFrom_last, Expr.inst_wkFrom_last]; exact hB')
  rw [Expr.inst_wkFrom_last, Expr.inst_wkFrom_last] at hbeta
  have hlamWk : (Expr.lam D B).wk = .lam D.wk (B.wkFrom n) := by
    simp [Expr.wk]
  rw [hlamWk]
  exact hbeta

/-! ### 1. `bodiesTyped` (`Derives.bodiesTyped` → `MotiveBodiesTyped`) -/

theorem sound_bodiesTyped {W : World} {g : GenContextC} {Δ : Ctx}
    {d₁ : Std.U32} {σ₁ : CEnv} {b₁ d₂ : Std.U32} {σ₂ : CEnv} {b₂ : Std.U32}
    {k : Nat} {dx : CVal}
    {ps₁ sc₁ u₁ p₁ t₁ ps₂ sc₂ u₂ p₂ t₂} {dirT : Bool}
    (ih1 : SoundnessMotive W g (Δ.rescope ps₁ sc₁ u₁ p₁) (.infer .full (σ₁.push (.rigidVar k dx)) b₁ t₁))
    (ih2 : SoundnessMotive W g (Δ.rescope ps₂ sc₂ u₂ p₂) (.infer .full (σ₂.push (.rigidVar k dx)) b₂ t₂))
    (ihC1 : dirT = true → SoundnessMotive W g Δ (.conv t₁ t₂))
    (ihC2 : dirT = false → SoundnessMotive W g Δ (.conv t₂ t₁)) :
    SoundnessMotive W g Δ (.bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx) := by
  intro L hL n Γ ρ D₁ D₂ D' B₁ B₂ T₁ T₂ uD hΓ hρ hloc hσ₁B hσ₂B hdxB hlam1 hlam2 hdxRep hTy1 hTy2 hD12 hD1'
  -- Footprint inclusions into `Form.inputNames W Δ (.bodiesTyped ...)`
  have hL1 : WorldAgreesC W g (Form.inputNames W (Δ.rescope ps₁ sc₁ u₁ p₁)
      (.infer .io (σ₁.push (.rigidVar k dx)) b₁ t₁)) L := by
    refine hL.of_sub ?_
    rintro x (hx | hx | hx)
    · exact .inl hx
    · rcases cEnvNames_push_elim hx with hv | hs
      · cases hv with
        | neuHead hh => cases hh with | rigid hr => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hr))))))
        | neuSpine ha _ => cases ha
      · exact .inr (.inr (.inl hs))
    · exact .inr (.inr (.inr (.inl hx)))
  have hL2 : WorldAgreesC W g (Form.inputNames W (Δ.rescope ps₂ sc₂ u₂ p₂)
      (.infer .io (σ₂.push (.rigidVar k dx)) b₂ t₂)) L := by
    refine hL.of_sub ?_
    rintro x (hx | hx | hx)
    · exact .inl hx
    · rcases cEnvNames_push_elim hx with hv | hs
      · cases hv with
        | neuHead hh => cases hh with | rigid hr => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hr))))))
        | neuSpine ha _ => cases ha
      · exact .inr (.inr (.inr (.inr (.inr (.inl hs)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hx))))))
  have hfoot1 : ∀ c, CValNames W.node t₁ c →
      CFootprint W g (Form.inputNames W Δ (.bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx)) c := by
    intro c hc
    refine (ih1.1.1 c hc).of_sub ?_
    rintro x (hx | hx | hx)
    · exact .inl hx
    · rcases cEnvNames_push_elim hx with hv | hs
      · cases hv with
        | neuHead hh => cases hh with | rigid hr => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hr))))))
        | neuSpine ha _ => cases ha
      · exact .inr (.inr (.inl hs))
    · exact .inr (.inr (.inr (.inl hx)))
  have hfoot2 : ∀ c, CValNames W.node t₂ c →
      CFootprint W g (Form.inputNames W Δ (.bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx)) c := by
    intro c hc
    refine (ih2.1.1 c hc).of_sub ?_
    rintro x (hx | hx | hx)
    · exact .inl hx
    · rcases cEnvNames_push_elim hx with hv | hs
      · cases hv with
        | neuHead hh => cases hh with | rigid hr => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hr))))))
        | neuSpine ha _ => cases ha
      · exact .inr (.inr (.inr (.inr (.inr (.inl hs)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hx))))))
  -- Unpack both lambda representations
  cases hlam1 with
  | @lam _ _ _ ps₁₀ hnd₁₀ len₁ m₁ Ξ₁ φ₁ ls₁ sub₁ d₁' b₁' vals₁ hsub₁ henv₁ hfm₁ hcb₁ hcells₁ hreps₁ _ _ hb₁Den hb₁pt =>
    cases hlam2 with
    | @lam _ _ _ ps₂₀ hnd₂₀ len₂ m₂ Ξ₂ φ₂ ls₂ sub₂ d₂' b₂' vals₂ hsub₂ henv₂ hfm₂ hcb₂ hcells₂ hreps₂ _ _ hb₂Den hb₂pt =>
      have hσ₁Rep : CEnvRepOn W L Γ ρ σ₁ ps₁₀ hnd₁₀ len₁ ls₁ sub₁
          (fun i => ¬ Avoids W d₁ i ∨ ¬ Avoids W b₁ (i + 1)) :=
        ⟨hsub₁, henv₁, hcb₁, fun i hi hs => ⟨vals₁ ⟨i, hi⟩, hcells₁ i hi hs, hreps₁ i hi hs⟩⟩
      have hσ₂Rep : CEnvRepOn W L Γ ρ σ₂ ps₂₀ hnd₂₀ len₂ ls₂ sub₂
          (fun i => ¬ Avoids W d₂ i ∨ ¬ Avoids W b₂ (i + 1)) :=
        ⟨hsub₂, henv₂, hcb₂, fun i hi hs => ⟨vals₂ ⟨i, hi⟩, hcells₂ i hi hs, hreps₂ i hi hs⟩⟩
      obtain ⟨TB₁₀, hB₁Ty, _⟩ := Defeq.lam_inv hTy1 hΓ
      obtain ⟨TB₂₀, hB₂Ty, _⟩ := Defeq.lam_inv hTy2 hΓ
      have hΓ' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨uD, hD1'.right⟩
      have hB₁Ty' : L.E[Γ.snoc D'] ⊢ (b₁'{ls₁}).subst sub₁.lift : TB₁₀ := Defeq.snocConv hD1' hB₁Ty
      have hB₂Ty' : L.E[Γ.snoc D'] ⊢ (b₂'{ls₂}).subst sub₂.lift : TB₂₀ :=
        Defeq.snocConv (hD12.symm.trans hD1') hB₂Ty
      have hρ' : RigidDomBelow (ρ.extendRigid k).rigid (k + 1) := hρ.extend
      have hloc' : LocalsPartialOK W L (Γ.snoc D') (ρ.extendRigid k) Δ.locals := hloc.extendRigid
      have hrvB : (CVal.rigidVar k dx).Below (k + 1) := CVal.Below.rigidVar hdxB
      have hσ₁'B : (σ₁.push (.rigidVar k dx)).Below (k + 1) :=
        (hσ₁B.mono (Nat.le_succ k)).push hrvB
      have hσ₂'B : (σ₂.push (.rigidVar k dx)).Below (k + 1) :=
        (hσ₂B.mono (Nat.le_succ k)).push hrvB
      have hσ₁'Rep : CEnvRepOn W L (Γ.snoc D') (ρ.extendRigid k) (σ₁.push (.rigidVar k dx))
          ps₁₀ hnd₁₀ (len₁ + 1) ls₁ sub₁.lift (fun i => ¬ Avoids W b₁ i) :=
        CEnvRepOn.wk_snoc_rigid hΓ' hσ₁B hdxB hdxRep (hσ₁Rep.mono (fun _ hi => .inr hi))
      have hσ₂'Rep : CEnvRepOn W L (Γ.snoc D') (ρ.extendRigid k) (σ₂.push (.rigidVar k dx))
          ps₂₀ hnd₂₀ (len₂ + 1) ls₂ sub₂.lift (fun i => ¬ Avoids W b₂ i) :=
        CEnvRepOn.wk_snoc_rigid hΓ' hσ₂B hdxB hdxRep (hσ₂Rep.mono (fun _ hi => .inr hi))
      obtain ⟨ht₁B, TB₁, hTB₁Rep, hB₁TB₁⟩ :=
        ih1.1.2 L hL1 (k + 1) (Γ.snoc D') (ρ.extendRigid k) ps₁₀ hnd₁₀ (len₁ + 1) (Ξ₁.snocVar d₁')
          (Leap.EndStatement.liftFree φ₁) ls₁ sub₁.lift b₁'
          hΓ' hρ' hloc' hσ₁'B hfm₁.lift hσ₁'Rep hb₁Den hb₁pt ⟨TB₁₀, hB₁Ty'⟩
      obtain ⟨ht₂B, TB₂, hTB₂Rep, hB₂TB₂⟩ :=
        ih2.1.2 L hL2 (k + 1) (Γ.snoc D') (ρ.extendRigid k) ps₂₀ hnd₂₀ (len₂ + 1) (Ξ₂.snocVar d₂')
          (Leap.EndStatement.liftFree φ₂) ls₂ sub₂.lift b₂'
          hΓ' hρ' hloc' hσ₂'B hfm₂.lift hσ₂'Rep hb₂Den hb₂pt ⟨TB₂₀, hB₂Ty'⟩
      have ⟨uT₁, hTB₁Sort⟩ := hB₁TB₁.regular
      have ⟨uT₂, hTB₂Sort⟩ := hB₂TB₂.regular
      have hTBeq : L.E[Γ.snoc D'] ⊢ TB₁ ≡ TB₂ : .sort uT₁ := by
        cases hdir : dirT with
        | true =>
          have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv t₁ t₂)) L :=
            hL.mono (fun c hc => by
              rcases hc with hc | hc | hc
              · exact .ofKey (.inl hc)
              · exact hfoot1 c hc
              · exact hfoot2 c hc)
          exact ihC1 hdir L hLC (k + 1) (Γ.snoc D') (ρ.extendRigid k) TB₁ TB₂
            (.sort uT₁) (.sort uT₂) hΓ' hρ' hloc' ht₁B ht₂B hTB₁Rep hTB₂Rep hTB₁Sort hTB₂Sort
        | false =>
          have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv t₂ t₁)) L :=
            hL.mono (fun c hc => by
              rcases hc with hc | hc | hc
              · exact .ofKey (.inl hc)
              · exact hfoot2 c hc
              · exact hfoot1 c hc)
          have hsym := ihC2 hdir L hLC (k + 1) (Γ.snoc D') (ρ.extendRigid k) TB₂ TB₁
            (.sort uT₂) (.sort uT₁) hΓ' hρ' hloc' ht₂B ht₁B hTB₂Rep hTB₁Rep hTB₂Sort hTB₁Sort
          exact Defeq.retype L.hE hΓ' hsym.symm hTB₁Sort
      exact ⟨uT₁, TB₁, TB₂, hB₁TB₁, hB₂TB₂, hTBeq⟩

/-! ### 2. `convEta` and `convEtaR` (`Derives.convEta` / `Derives.convEtaR` → full `MotiveConv`) -/

/-- Shared core proof for the two-sided η-conversion step between `.lam d σ b` and `.neutral h args`. -/
private theorem sound_convEta_core {W : World} {g : GenContextC} {Δ : Ctx}
    {d : Std.U32} {σ : CEnv} {b : Std.U32} {h : CHead} {args : List CVal}
    {t P dl dt : CVal} {k : Nat} {bl bo : CVal} {ps sc u pa} {tl tb : CVal}
    {dirD dirT dirB : Bool}
    (ihVT : SoundnessMotive W g Δ (.vtype .io (.neutral h args) t))
    (ihW : SoundnessMotive W g Δ (.whnf t P))
    (hpi : IsPi P)
    (ihDomL : SoundnessMotive W g Δ (.dom (.lam d σ b) dl))
    (ihDomP : SoundnessMotive W g Δ (.dom P dt))
    (ihCD1 : dirD = true → SoundnessMotive W g Δ (.conv dl dt))
    (ihCD2 : dirD = false → SoundnessMotive W g Δ (.conv dt dl))
    (hσk : σ.Below k) (hneutk : (CVal.neutral h args).Below k)
    (hdlk : dl.Below k)
    (ihAppL : SoundnessMotive W g Δ (.apply (.lam d σ b) (.rigidVar k dl) bl))
    (ihAppO : SoundnessMotive W g Δ (.apply (.neutral h args) (.rigidVar k dl) bo))
    (ihTL : SoundnessMotive W g (Δ.rescope ps sc u pa) (.infer .full (σ.push (.rigidVar k dl)) b tl))
    (ihTB : SoundnessMotive W g (Δ.rescope ps sc u pa) (.vtype .full bo tb))
    (ihCT1 : dirT = true → SoundnessMotive W g Δ (.conv tl tb))
    (ihCT2 : dirT = false → SoundnessMotive W g Δ (.conv tb tl))
    (ihCB1 : dirB = true → SoundnessMotive W g Δ (.conv bl bo))
    (ihCB2 : dirB = false → SoundnessMotive W g Δ (.conv bo bl))
    {K : Std.U32 → Prop}
    (hKctx : ∀ c, CCtxNames W.node Δ c → K c)
    (hKlam : ∀ c, CValNames W.node (.lam d σ b) c → K c)
    (hKneut : ∀ c, CValNames W.node (.neutral h args) c → K c)
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    (dep : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (e₁ e₂ T₁ T₂ : Expr L.ζ L.ps.length n)
    (hΓ : L.E[Γ] ⊢ ok) (hρ : RigidDomBelow ρ.rigid dep)
    (hloc : LocalsPartialOK W L Γ ρ Δ.locals)
    (hlamB : (CVal.lam d σ b).Below dep) (hneutB : (CVal.neutral h args).Below dep)
    (hlamRep : RepC W L Γ ρ (.lam d σ b) e₁) (hneutRep : RepC W L Γ ρ (.neutral h args) e₂)
    (he₁ : L.E[Γ] ⊢ e₁ : T₁) (he₂ : L.E[Γ] ⊢ e₂ : T₂) :
    L.E[Γ] ⊢ e₁ ≡ e₂ : T₁ := by
  -- Footprint closure helpers into `CFootprint W g K`
  have hLVT : WorldAgreesC W g (Form.inputNames W Δ (.vtype .io (.neutral h args) t)) L :=
    hL.of_sub (fun c hc => by rcases hc with hc | hc; exact hKctx c hc; exact hKneut c hc)
  have hfootT : ∀ c, CValNames W.node t c → CFootprint W g K c :=
    fun c hc => (ihVT.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact hKctx z hz; exact hKneut z hz)
  have hLW : WorldAgreesC W g (Form.inputNames W Δ (.whnf t P)) L :=
    hL.mono (fun c hc => by rcases hc with hc | hc; exact .ofKey (hKctx c hc); exact hfootT c hc)
  have hfootP : ∀ c, CValNames W.node P c → CFootprint W g K c :=
    fun c hc => (ihW.1 c hc).mono (fun z hz => by rcases hz with hz | hz; exact .ofKey (hKctx z hz); exact hfootT z hz)
  have hLDomL : WorldAgreesC W g (Form.inputNames W Δ (.dom (.lam d σ b) dl)) L :=
    hL.of_sub (fun c hc => by rcases hc with hc | hc; exact hKctx c hc; exact hKlam c hc)
  have hfootDl : ∀ c, CValNames W.node dl c → CFootprint W g K c :=
    fun c hc => (ihDomL.1 c hc).of_sub (fun z hz => by rcases hz with hz | hz; exact hKctx z hz; exact hKlam z hz)
  have hLDomP : WorldAgreesC W g (Form.inputNames W Δ (.dom P dt)) L :=
    hL.mono (fun c hc => by rcases hc with hc | hc; exact .ofKey (hKctx c hc); exact hfootP c hc)
  have hfootDt : ∀ c, CValNames W.node dt c → CFootprint W g K c :=
    fun c hc => (ihDomP.1 c hc).mono (fun z hz => by rcases hz with hz | hz; exact .ofKey (hKctx z hz); exact hfootP z hz)
  have hLAppL : WorldAgreesC W g (Form.inputNames W Δ (.apply (.lam d σ b) (.rigidVar k dl) bl)) L :=
    hL.mono (fun c hc => by
      rcases hc with hc | hc | hc
      · exact .ofKey (hKctx c hc)
      · exact .ofKey (hKlam c hc)
      · cases hc with
        | neuHead hh => cases hh with | rigid hr => exact hfootDl c hr
        | neuSpine ha _ => cases ha)
  have hfootBl : ∀ c, CValNames W.node bl c → CFootprint W g K c :=
    fun c hc => (ihAppL.1 c hc).mono (fun z hz => by
      rcases hz with hz | hz | hz
      · exact .ofKey (hKctx z hz)
      · exact .ofKey (hKlam z hz)
      · cases hz with
        | neuHead hh => cases hh with | rigid hr => exact hfootDl z hr
        | neuSpine ha _ => cases ha)
  have hLAppO : WorldAgreesC W g (Form.inputNames W Δ (.apply (.neutral h args) (.rigidVar k dl) bo)) L :=
    hL.mono (fun c hc => by
      rcases hc with hc | hc | hc
      · exact .ofKey (hKctx c hc)
      · exact .ofKey (hKneut c hc)
      · cases hc with
        | neuHead hh => cases hh with | rigid hr => exact hfootDl c hr
        | neuSpine ha _ => cases ha)
  have hfootBo : ∀ c, CValNames W.node bo c → CFootprint W g K c :=
    fun c hc => (ihAppO.1 c hc).mono (fun z hz => by
      rcases hz with hz | hz | hz
      · exact .ofKey (hKctx z hz)
      · exact .ofKey (hKneut z hz)
      · cases hz with
        | neuHead hh => cases hh with | rigid hr => exact hfootDl z hr
        | neuSpine ha _ => cases ha)
  have hLTL : WorldAgreesC W g (Form.inputNames W (Δ.rescope ps sc u pa)
      (.infer .io (σ.push (.rigidVar k dl)) b tl)) L :=
    hL.mono (fun c hc => by
      rcases hc with hc | hc | hc
      · exact .ofKey (hKctx c hc)
      · rcases cEnvNames_push_elim hc with hv | hs
        · cases hv with
          | neuHead hh => cases hh with | rigid hr => exact hfootDl c hr
          | neuSpine ha _ => cases ha
        · exact .ofKey (hKlam c (.lamEnv hs))
      · exact .ofKey (hKlam c (.lamBody hc)))
  have hfootTl : ∀ c, CValNames W.node tl c → CFootprint W g K c :=
    fun c hc => (ihTL.1.1 c hc).mono (fun z hz => by
      rcases hz with hz | hz | hz
      · exact .ofKey (hKctx z hz)
      · rcases cEnvNames_push_elim hz with hv | hs
        · cases hv with
          | neuHead hh => cases hh with | rigid hr => exact hfootDl z hr
          | neuSpine ha _ => cases ha
        · exact .ofKey (hKlam z (.lamEnv hs))
      · exact .ofKey (hKlam z (.lamBody hz)))
  have hLTB : WorldAgreesC W g (Form.inputNames W (Δ.rescope ps sc u pa) (.vtype .io bo tb)) L :=
    hL.mono (fun c hc => by rcases hc with hc | hc; exact .ofKey (hKctx c hc); exact hfootBo c hc)
  have hfootTb : ∀ c, CValNames W.node tb c → CFootprint W g K c :=
    fun c hc => (ihTB.1.1 c hc).mono (fun z hz => by rcases hz with hz | hz; exact .ofKey (hKctx z hz); exact hfootBo z hz)
  -- Unpack lambda representation
  cases hlamRep with
  | @lam _ _ _ ps₀ hnd₀ len m₀ Ξ₀ φ ls sub d' b' vals hsub henv hfm hcb hcells hreps hdDen hdpt hbDen hbpt =>
    have hσRep : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ len ls sub
        (fun i => ¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) :=
      ⟨hsub, henv, hcb, fun i hi hs => ⟨vals ⟨i, hi⟩, hcells i hi hs, hreps i hi hs⟩⟩
    set D₁ := (d'{ls}).subst sub
    set B₁ := (b'{ls}).subst sub.lift
    obtain ⟨TB₁, hB₁Ty, hT₁Eq⟩ := Defeq.lam_inv he₁ hΓ
    have ⟨_, hPi₁⟩ := hT₁Eq.right
    have ⟨⟨uD₁, hD₁Sort⟩, ⟨_, hTB₁Sort⟩⟩ := Defeq.forallE_inv hPi₁
    -- Type the neutral operand and whnf its type to `P' = .forallE D₂ B₂`
    obtain ⟨htB, t', htRep, he₂t'⟩ := ihVT.2 L hLVT dep Γ ρ e₂ hΓ hρ hloc hneutB hneutRep ⟨T₂, he₂⟩
    have ⟨ut, ht'Sort⟩ := he₂t'.regular
    obtain ⟨hPB, P', hPRep, htPeq⟩ := ihW.2 L hLW dep Γ ρ t' hΓ hρ hloc htB htRep ⟨.sort ut, ht'Sort⟩
    have htPeq' := htPeq (.sort ut) ht'Sort
    have he₂P' : L.E[Γ] ⊢ e₂ : P' := Defeq.defeqDF htPeq' he₂t'
    have hPform : ∃ D₂ B₂, P' = .forallE D₂ B₂ := by
      cases P <;> simp [IsPi] at hpi <;> cases hPRep <;> exact ⟨_, _, rfl⟩
    obtain ⟨D₂, B₂, rfl⟩ := hPform
    have ⟨⟨uD₂, hD₂Sort⟩, ⟨uB₂, hB₂Sort⟩⟩ := Defeq.forallE_inv htPeq'.right
    -- Domains `dl'` and `dt'`
    obtain ⟨hdlB, dl', hdlRep, hD₁dl⟩ :=
      ihDomL.2.1 L hLDomL dep Γ ρ D₁ B₁ hΓ hρ hloc hlamB
        (.inr (RepC.lam vals hsub henv hfm hcb hcells hreps hdDen hdpt hbDen hbpt)) ⟨uD₁, hD₁Sort⟩
    have hD₁dl' := hD₁dl uD₁ hD₁Sort
    obtain ⟨hdtB, dt', hdtRep, hD₂dt⟩ :=
      ihDomP.2.1 L hLDomP dep Γ ρ D₂ B₂ hΓ hρ hloc hPB (.inl hPRep) ⟨uD₂, hD₂Sort⟩
    have hD₂dt' := hD₂dt uD₂ hD₂Sort
    have hdldtEq : L.E[Γ] ⊢ dl' ≡ dt' : .sort uD₁ := by
      cases hdir : dirD with
      | true =>
        have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv dl dt)) L :=
          hL.mono (fun c hc => by rcases hc with hc | hc | hc; exact .ofKey (hKctx c hc); exact hfootDl c hc; exact hfootDt c hc)
        exact ihCD1 hdir L hLC dep Γ ρ dl' dt' (.sort uD₁) (.sort uD₂) hΓ hρ hloc hdlB hdtB hdlRep hdtRep hD₁dl'.right hD₂dt'.right
      | false =>
        have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv dt dl)) L :=
          hL.mono (fun c hc => by rcases hc with hc | hc | hc; exact .ofKey (hKctx c hc); exact hfootDt c hc; exact hfootDl c hc)
        have hsym := ihCD2 hdir L hLC dep Γ ρ dt' dl' (.sort uD₂) (.sort uD₁) hΓ hρ hloc hdtB hdlB hdtRep hdlRep hD₂dt'.right hD₁dl'.right
        exact Defeq.retype L.hE hΓ hsym.symm hD₁dl'.right
    have hD₁D₂ : L.E[Γ] ⊢ D₁ ≡ D₂ : .sort uD₁ :=
      hD₁dl'.trans (hdldtEq.trans (Defeq.retype L.hE hΓ hD₂dt'.symm hdldtEq.right))
    have hD₂dl' : L.E[Γ] ⊢ D₂ ≡ dl' : .sort uD₁ := hD₁D₂.symm.trans hD₁dl'
    -- Move to extended context `Γ' := Γ.snoc dl'` and `ρ' := (ρ.restrictRigid k).extendRigid k`
    let ρ₀ : VarMap L.ζ L.ps.length n := ρ.restrictRigid k
    have hρ₀ : RigidDomBelow ρ₀.rigid k := RigidDomBelow.restrict
    have hρ₀Eq : ∀ lvl < k, ρ.rigid lvl = ρ₀.rigid lvl := restrictRigid_agree ρ.rigid k
    have hlamRep₀ : RepC W L Γ ρ₀ (.lam d σ b) (.lam D₁ B₁) :=
      repC_frame L k Γ ρ ρ₀ (.lam d σ b) (.lam D₁ B₁) (CVal.Below.lam hσk) rfl hρ₀Eq
        (RepC.lam vals hsub henv hfm hcb hcells hreps hdDen hdpt hbDen hbpt)
    have hneutRep₀ : RepC W L Γ ρ₀ (.neutral h args) e₂ :=
      repC_frame L k Γ ρ ρ₀ (.neutral h args) e₂ hneutk rfl hρ₀Eq hneutRep
    have hdlRep₀ : RepC W L Γ ρ₀ dl dl' :=
      repC_frame L k Γ ρ ρ₀ dl dl' hdlk rfl hρ₀Eq hdlRep
    let Γ' := Γ.snoc dl'
    let ρ' := ρ₀.extendRigid k
    have hΓ' : L.E[Γ'] ⊢ ok := hΓ.snoc ⟨uD₁, hD₁dl'.right⟩
    have hρ' : RigidDomBelow ρ'.rigid (k + 1) := hρ₀.extend
    have hloc' : LocalsPartialOK W L Γ' ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
    have hrvB : (CVal.rigidVar k dl).Below (k + 1) := CVal.Below.rigidVar hdlk
    have hlamRep' : RepC W L Γ' ρ' (.lam d σ b) (Expr.lam D₁ B₁).wk :=
      hlamRep₀.wk_extendRigid (CVal.Below.lam hσk)
    have hneutRep' : RepC W L Γ' ρ' (.neutral h args) e₂.wk :=
      hneutRep₀.wk_extendRigid hneutk
    have hrvRep' : RepC W L Γ' ρ' (.rigidVar k dl) (.var (Fin.last n)) :=
      RepC.rigidVar hdlk hdlRep₀
    -- Evaluate both applications in `Γ'`
    have hbetaL : L.E[Γ'] ⊢ .app (Expr.lam D₁ B₁).wk (.var (Fin.last n)) ≡ B₁ : TB₁ :=
      Defeq.beta_wk_last hΓ hD₁dl' hB₁Ty
    obtain ⟨hblB, bl', hblRep, hblEq⟩ :=
      ihAppL.2 L hLAppL (k + 1) Γ' ρ' (Expr.lam D₁ B₁).wk (.var (Fin.last n))
        hΓ' hρ' hloc' ((CVal.Below.lam hσk).mono (Nat.le_succ k)) hrvB hlamRep' hrvRep' ⟨TB₁, hbetaL.left⟩
    have hblEq' := hblEq TB₁ hbetaL.left
    -- Type `.app e₂.wk (.var (Fin.last n)) : B₂` in `Γ'`
    have he₂w : L.E[Γ'] ⊢ e₂.wk : .forallE D₂.wk (B₂.wkFrom n) := by
      have hw := Defeq.wk dl' he₂P'
      simpa [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] using hw
    have hvarD₂ : L.E[Γ'] ⊢ .var (Fin.last n) : D₂.wk := by
      have hv : L.E[Γ'] ⊢ .var (Fin.last n) : Γ'.get (Fin.last n) := hΓ'.var (Fin.last n)
      have hget : Γ'.get (Fin.last n) = dl'.wk := by simp [Γ', Ctx.get]
      rw [hget] at hv
      exact Defeq.defeqDF (Defeq.wk dl' hD₂dl').symm hv
    have happO_ty : L.E[Γ'] ⊢ .app e₂.wk (.var (Fin.last n)) : B₂ := by
      have hD₂w : L.E[Γ'] ⊢ D₂.wk : .sort uD₂ := Defeq.wk dl' hD₂Sort
      have hB₂w : L.E[Γ'.snoc D₂.wk] ⊢ B₂.wkFrom n : .sort uB₂ :=
        Defeq.wkFrom Γ (.snoc .nil D₂) dl' hB₂Sort
      have hinstB₂ : L.E[Γ'] ⊢ (B₂.wkFrom n).inst (.var (Fin.last n)) : .sort uB₂ := by
        rw [Expr.inst_wkFrom_last]
        exact Defeq.snocConv hD₂dl' hB₂Sort
      have h1 := Defeq.appDF hD₂w hB₂w he₂w hvarD₂ hinstB₂
      rwa [Expr.inst_wkFrom_last] at h1
    obtain ⟨hboB, bo', hboRep, hboEq⟩ :=
      ihAppO.2 L hLAppO (k + 1) Γ' ρ' e₂.wk (.var (Fin.last n))
        hΓ' hρ' hloc' (hneutk.mono (Nat.le_succ k)) hrvB hneutRep' hrvRep' ⟨B₂, happO_ty⟩
    have hboEq' := hboEq B₂ happO_ty
    -- Rescoped `.infer .full` for `tl` (invoked via `.1.2` = `MotiveInferIO`!)
    have hσRep₀ : CEnvRepOn W L Γ ρ₀ σ ps₀ hnd₀ len ls sub (fun i => ¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) := by
      refine ⟨hσRep.1, hσRep.2.1, hσRep.2.2.1, fun i hi hs => ?_⟩
      obtain ⟨v, hcell, hvRep⟩ := hσRep.2.2.2 i hi hs
      have hvB : v.Below k := by
        cases hσk with
        | @mk s cs hc =>
          simp only [CEnv.cell, CEnv.cells] at hcell
          cases hget : cs[i]? with
          | none => simp [hget] at hcell
          | some opt => simp [hget] at hcell; subst hcell; exact hc v (List.mem_of_getElem? hget)
      exact ⟨v, hcell, repC_frame L k Γ ρ ρ₀ v _ hvB rfl hρ₀Eq hvRep⟩
    have hσ'Rep : CEnvRepOn W L Γ' ρ' (σ.push (.rigidVar k dl)) ps₀ hnd₀ (len + 1) ls sub.lift
        (fun i => ¬ Avoids W b i) :=
      CEnvRepOn.wk_snoc_rigid hΓ' hσk hdlk hdlRep₀ (hσRep₀.mono (fun _ hi => .inr hi))
    obtain ⟨htlB, tl', htlRep, hB₁tl'⟩ :=
      ihTL.1.2 L hLTL (k + 1) Γ' ρ' ps₀ hnd₀ (len + 1) (Ξ₀.snocVar d') (Leap.EndStatement.liftFree φ)
        ls sub.lift b' hΓ' hρ' hloc' ((hσk.mono (Nat.le_succ k)).push hrvB) hfm.lift hσ'Rep hbDen hbpt
        ⟨TB₁, Defeq.snocConv hD₁dl' hB₁Ty⟩
    -- Rescoped `.vtype .full` for `tb` (invoked via `.1.2` = `MotiveVTypeIO`!)
    obtain ⟨htbB, tb', htbRep, hboTb'⟩ :=
      ihTB.1.2 L hLTB (k + 1) Γ' ρ' bo' hΓ' hρ' hloc' hboB hboRep ⟨B₂, hboEq'.right⟩
    have ⟨uTl, htl'Sort⟩ := hB₁tl'.regular
    have ⟨uTb, htb'Sort⟩ := hboTb'.regular
    -- `tl' ≡ tb'` via `ihCT1`/`ihCT2`
    have htltbEq : L.E[Γ'] ⊢ tl' ≡ tb' : .sort uTl := by
      cases hdir : dirT with
      | true =>
        have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv tl tb)) L :=
          hL.mono (fun c hc => by rcases hc with hc | hc | hc; exact .ofKey (hKctx c hc); exact hfootTl c hc; exact hfootTb c hc)
        exact ihCT1 hdir L hLC (k + 1) Γ' ρ' tl' tb' (.sort uTl) (.sort uTb) hΓ' hρ' hloc' htlB htbB htlRep htbRep htl'Sort htb'Sort
      | false =>
        have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv tb tl)) L :=
          hL.mono (fun c hc => by rcases hc with hc | hc | hc; exact .ofKey (hKctx c hc); exact hfootTb c hc; exact hfootTl c hc)
        have hsym := ihCT2 hdir L hLC (k + 1) Γ' ρ' tb' tl' (.sort uTb) (.sort uTl) hΓ' hρ' hloc' htbB htlB htbRep htlRep htb'Sort htl'Sort
        exact Defeq.retype L.hE hΓ' hsym.symm htl'Sort
    -- `bl' ≡ bo'` via `ihCB1`/`ihCB2`
    have hblboEq : L.E[Γ'] ⊢ bl' ≡ bo' : TB₁ := by
      cases hdir : dirB with
      | true =>
        have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv bl bo)) L :=
          hL.mono (fun c hc => by rcases hc with hc | hc | hc; exact .ofKey (hKctx c hc); exact hfootBl c hc; exact hfootBo c hc)
        exact ihCB1 hdir L hLC (k + 1) Γ' ρ' bl' bo' TB₁ B₂ hΓ' hρ' hloc' hblB hboB hblRep hboRep hblEq'.right hboEq'.right
      | false =>
        have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv bo bl)) L :=
          hL.mono (fun c hc => by rcases hc with hc | hc | hc; exact .ofKey (hKctx c hc); exact hfootBo c hc; exact hfootBl c hc)
        have hsym := ihCB2 hdir L hLC (k + 1) Γ' ρ' bo' bl' B₂ TB₁ hΓ' hρ' hloc' hboB hblB hboRep hblRep hboEq'.right hblEq'.right
        exact Defeq.retype L.hE hΓ' hsym.symm hblEq'.right
    -- Chain `B₁ ≡ .app e₂.wk (.var (Fin.last n)) : TB₁` in `Γ.snoc D₁`
    have hboApp_TB₁ : L.E[Γ'] ⊢ bo' ≡ .app e₂.wk (.var (Fin.last n)) : TB₁ :=
      Defeq.retype L.hE hΓ' hboEq'.symm hblboEq.right
    have hB₁_app_Γ' : L.E[Γ'] ⊢ B₁ ≡ .app e₂.wk (.var (Fin.last n)) : TB₁ :=
      hbetaL.symm.trans (hblEq'.trans (hblboEq.trans hboApp_TB₁))
    have hB₁_app_D₁ : L.E[Γ.snoc D₁] ⊢ B₁ ≡ .app e₂.wk (.var (Fin.last n)) : TB₁ :=
      Defeq.snocConv hD₁dl'.symm hB₁_app_Γ'
    -- Also show `e₂ : .forallE D₁ TB₁` using `D₁ ≡ D₂` and `B₂ ≡ TB₁` (via `B₂ ≡ tb' ≡ tl' ≡ TB₁`!)
    have hB₂tb' : L.E[Γ'] ⊢ B₂ ≡ tb' typ := Defeq.uniqTy L.hE hΓ' hboEq'.right hboTb'
    have htl'TB₁ : L.E[Γ'] ⊢ tl' ≡ TB₁ typ := Defeq.uniqTy L.hE hΓ' hB₁tl' (Defeq.snocConv hD₁dl' hB₁Ty)
    have hB₂TB₁_typ : L.E[Γ'] ⊢ B₂ ≡ TB₁ typ :=
      hB₂tb'.trans ((TypeEqR.ofDefEq htltbEq.symm).trans htl'TB₁)
    obtain ⟨uM, hB₂TB₁_Γ'⟩ := TypeEq.sort_uniq L.hE hΓ' hB₂TB₁_typ
    have hB₂TB₁_D₁ : L.E[Γ.snoc D₁] ⊢ B₂ ≡ TB₁ : .sort uM :=
      Defeq.snocConv hD₁dl'.symm hB₂TB₁_Γ'
    have hB₂TB₁_D₂ : L.E[Γ.snoc D₂] ⊢ B₂ ≡ TB₁ : .sort uM :=
      Defeq.snocConv hD₁D₂ hB₂TB₁_D₁
    have hPiEq : L.E[Γ] ⊢ .forallE D₂ B₂ ≡ .forallE D₁ TB₁ : .sort (uD₁.imax uM) :=
      Defeq.forallEDF hD₁D₂.symm hB₂TB₁_D₂ hB₂TB₁_D₁
    have he₂Pi₁ : L.E[Γ] ⊢ e₂ : .forallE D₁ TB₁ := Defeq.defeqDF hPiEq he₂P'
    have heta : L.E[Γ] ⊢ .lam D₁ B₁ ≡ e₂ : .forallE D₁ TB₁ :=
      Defeq.lam_eta_eq ⟨uD₁, hD₁Sort⟩ he₂Pi₁ hB₁_app_D₁
    exact hT₁Eq.symm.conv heta

theorem sound_convEta {W : World} {g : GenContextC} {Δ : Ctx}
    {d : Std.U32} {σ : CEnv} {b : Std.U32} {h : CHead} {args : List CVal}
    {t P dl dt : CVal} {k : Nat} {bl bo : CVal} {ps sc u pa} {tl tb : CVal}
    {dirD dirT dirB : Bool}
    (ihVT : SoundnessMotive W g Δ (.vtype .io (.neutral h args) t))
    (ihW : SoundnessMotive W g Δ (.whnf t P))
    (hpi : IsPi P)
    (ihDomL : SoundnessMotive W g Δ (.dom (.lam d σ b) dl))
    (ihDomP : SoundnessMotive W g Δ (.dom P dt))
    (ihCD1 : dirD = true → SoundnessMotive W g Δ (.conv dl dt))
    (ihCD2 : dirD = false → SoundnessMotive W g Δ (.conv dt dl))
    (hσk : σ.Below k) (hneutk : (CVal.neutral h args).Below k)
    (hdlk : dl.Below k)
    (ihAppL : SoundnessMotive W g Δ (.apply (.lam d σ b) (.rigidVar k dl) bl))
    (ihAppO : SoundnessMotive W g Δ (.apply (.neutral h args) (.rigidVar k dl) bo))
    (ihTL : SoundnessMotive W g (Δ.rescope ps sc u pa) (.infer .full (σ.push (.rigidVar k dl)) b tl))
    (ihTB : SoundnessMotive W g (Δ.rescope ps sc u pa) (.vtype .full bo tb))
    (ihCT1 : dirT = true → SoundnessMotive W g Δ (.conv tl tb))
    (ihCT2 : dirT = false → SoundnessMotive W g Δ (.conv tb tl))
    (ihCB1 : dirB = true → SoundnessMotive W g Δ (.conv bl bo))
    (ihCB2 : dirB = false → SoundnessMotive W g Δ (.conv bo bl)) :
    SoundnessMotive W g Δ (.conv (.lam d σ b) (.neutral h args)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hlamB hneutB hlamRep hneutRep he₁ he₂
  exact sound_convEta_core ihVT ihW hpi ihDomL ihDomP ihCD1 ihCD2
    hσk hneutk hdlk ihAppL ihAppO ihTL ihTB ihCT1 ihCT2 ihCB1 ihCB2
    (fun _ hc => .inl hc) (fun _ hc => .inr (.inl hc)) (fun _ hc => .inr (.inr hc))
    hL dep Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hlamB hneutB hlamRep hneutRep he₁ he₂

theorem sound_convEtaR {W : World} {g : GenContextC} {Δ : Ctx}
    {d : Std.U32} {σ : CEnv} {b : Std.U32} {h : CHead} {args : List CVal}
    {t P dl dt : CVal} {k : Nat} {bl bo : CVal} {ps sc u pa} {tl tb : CVal}
    {dirD dirT dirB : Bool}
    (ihVT : SoundnessMotive W g Δ (.vtype .io (.neutral h args) t))
    (ihW : SoundnessMotive W g Δ (.whnf t P))
    (hpi : IsPi P)
    (ihDomL : SoundnessMotive W g Δ (.dom (.lam d σ b) dl))
    (ihDomP : SoundnessMotive W g Δ (.dom P dt))
    (ihCD1 : dirD = true → SoundnessMotive W g Δ (.conv dl dt))
    (ihCD2 : dirD = false → SoundnessMotive W g Δ (.conv dt dl))
    (hσk : σ.Below k) (hneutk : (CVal.neutral h args).Below k)
    (hdlk : dl.Below k)
    (ihAppL : SoundnessMotive W g Δ (.apply (.lam d σ b) (.rigidVar k dl) bl))
    (ihAppO : SoundnessMotive W g Δ (.apply (.neutral h args) (.rigidVar k dl) bo))
    (ihTL : SoundnessMotive W g (Δ.rescope ps sc u pa) (.infer .full (σ.push (.rigidVar k dl)) b tl))
    (ihTB : SoundnessMotive W g (Δ.rescope ps sc u pa) (.vtype .full bo tb))
    (ihCT1 : dirT = true → SoundnessMotive W g Δ (.conv tl tb))
    (ihCT2 : dirT = false → SoundnessMotive W g Δ (.conv tb tl))
    (ihCB1 : dirB = true → SoundnessMotive W g Δ (.conv bl bo))
    (ihCB2 : dirB = false → SoundnessMotive W g Δ (.conv bo bl)) :
    SoundnessMotive W g Δ (.conv (.neutral h args) (.lam d σ b)) := by
  intro L hL dep n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hneutB hlamB hneutRep hlamRep he₁ he₂
  have heq := sound_convEta_core ihVT ihW hpi ihDomL ihDomP ihCD1 ihCD2
    hσk hneutk hdlk ihAppL ihAppO ihTL ihTB ihCT1 ihCT2 ihCB1 ihCB2
    (fun _ hc => .inl hc) (fun _ hc => .inr (.inr hc)) (fun _ hc => .inr (.inl hc))
    hL dep Γ ρ e₂ e₁ T₂ T₁ hΓ hρ hloc hlamB hneutB hlamRep hneutRep he₂ he₁
  exact Defeq.retype L.hE hΓ heq.symm he₁

/-! ### 3. `checkValueBase` (`Derives.checkValueBase` → `MotiveCheckValue`) -/

theorem sound_checkValueBase {W : World} {g : GenContextC} {Δ : Ctx}
    {allSame : Bool} {σ : CEnv} {v t : Std.U32} {vt tv : CVal} {dir : Bool}
    (ihInf : SoundnessMotive W g Δ (.infer .full σ v vt))
    (ihEv : SoundnessMotive W g Δ (.eval σ t tv))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv vt tv))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv tv vt)) :
    SoundnessMotive W g Δ (.checkValue allSame σ v t) := by
  intro hu L hL hps hLu dep n k mt Γ ρ Ξ Ξ_t φ sub t' u hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ htDen htpt htTy
  have hLInf : WorldAgreesC W g (Form.inputNames W Δ (.infer .full σ v vt)) L :=
    hL.of_sub (fun c hc => by
      rcases hc with hc | hc | hc
      · exact .inl hc
      · exact .inr (.inl hc)
      · exact .inr (.inr (.inl hc)))
  have hLEv : WorldAgreesC W g (Form.inputNames W Δ (.eval σ t tv)) L :=
    hL.of_sub (fun c hc => by
      rcases hc with hc | hc | hc
      · exact .inl hc
      · exact .inr (.inl hc)
      · exact .inr (.inr (.inr hc)))
  have hfootVt : ∀ c, CValNames W.node vt c →
      CFootprint W g (Form.inputNames W Δ (.checkValue allSame σ v t)) c :=
    fun c hc => (ihInf.1.1 c hc).of_sub (fun z hz => by
      rcases hz with hz | hz | hz
      · exact .inl hz
      · exact .inr (.inl hz)
      · exact .inr (.inr (.inl hz)))
  have hfootTv : ∀ c, CValNames W.node tv c →
      CFootprint W g (Form.inputNames W Δ (.checkValue allSame σ v t)) c :=
    fun c hc => (ihEv.1 c hc).of_sub (fun z hz => by
      rcases hz with hz | hz | hz
      · exact .inl hz
      · exact .inr (.inl hz)
      · exact .inr (.inr (.inr hz)))
  have hσV : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W v i) :=
    hσ.mono (fun _ hi => .inl hi)
  have hσT : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W t i) :=
    hσ.mono (fun _ hi => .inr hi)
  obtain ⟨hvtB, v', vt', hvDen, hvpt, hvtRep, hvTy, hvAlt⟩ :=
    ihInf.2 hu L hLInf hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσV
  have htTy_instL : L.E[Γ] ⊢ Expr.subst sub (t'{Level.param (ℓ := L.ps.length)}) : .sort u := by
    simpa using htTy
  obtain ⟨htvB, tv', htvRep, htEq⟩ :=
    ihEv.2 L hLEv dep Γ ρ L.ps L.hnodup k Ξ_t φ Level.param sub t' hΓ hρ hloc.2 hσB hfm.1 hσT htDen htpt ⟨.sort u, htTy_instL⟩
  have htEq' : L.E[Γ] ⊢ t'.subst sub ≡ tv' : .sort u := by simpa using htEq (.sort u) htTy_instL
  have ⟨uVt, hvtSort⟩ := hvTy.regular
  have hvtTvEq : L.E[Γ] ⊢ vt' ≡ tv' : .sort u := by
    cases hdir : dir with
    | true =>
      have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv vt tv)) L :=
        hL.mono (fun c hc => by
          rcases hc with hc | hc | hc
          · exact .ofKey (.inl hc)
          · exact hfootVt c hc
          · exact hfootTv c hc)
      have h1 := ihC1 hdir L hLC dep Γ ρ vt' tv' (.sort uVt) (.sort u) hΓ hρ hloc.2 hvtB htvB hvtRep htvRep hvtSort htEq'.right
      exact Defeq.retype L.hE hΓ h1 (Defeq.retype L.hE hΓ h1.symm htEq'.right).right
    | false =>
      have hLC : WorldAgreesC W g (Form.inputNames W Δ (.conv tv vt)) L :=
        hL.mono (fun c hc => by
          rcases hc with hc | hc | hc
          · exact .ofKey (.inl hc)
          · exact hfootTv c hc
          · exact hfootVt c hc)
      exact (ihC2 hdir L hLC dep Γ ρ tv' vt' (.sort u) (.sort uVt) hΓ hρ hloc.2 htvB hvtB htvRep hvtRep htEq'.right hvtSort).symm
  have hvtT : L.E[Γ] ⊢ vt' ≡ t'.subst sub : .sort u := hvtTvEq.trans htEq'.symm
  exact ⟨v', hvDen, hvpt, Defeq.defeqDF hvtT hvTy, fun v₂ hv₂ => Defeq.defeqDF hvtT (hvAlt v₂ hv₂)⟩

end Layered.Nbe.Sound
