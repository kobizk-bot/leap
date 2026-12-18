import Layered.Nbe.FieldExchange
import Layered.Nbe.Sound.ConvAndCongRules
import Layered.Nbe.Sound.StringNativeRules

/-!
# Soundness Preservation — Iota, Quot, and K-like Reduction Rules (17 Rules)

Proves `SoundnessMotive` preservation for the final 17 rules of `Derives`:
- `sound_iotaPlain`, `sound_iotaKLike`, `sound_etaSame`, `sound_etaExpand`,
  `sound_litSame`, `sound_litNat`, `sound_litStr` (7 helper rules)
- `sound_checkK`, `sound_checkPositive`, `sound_checkFamily`,
  `sound_quotPositive`, `sound_quotFamily`, `sound_majorPremise`, `sound_sameFamily` (7 footprint rules)
- `sound_kCtor` (`MotiveKCtor` via `Defeq.proofIrrel`)
- `sound_stepQuot` (`MotiveStep` via `quotHeadSpec` + `WHRed.quotIota_defeq` / `WHRed.quotIndIota_defeq`)
- `sound_stepIota` (`MotiveStep` via `RowReadsAsC` `.Recursor` + `publicRuleSaturatedRedex`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Metalean.Checker.Value (HeadSpec)
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)

namespace Layered.Nbe.Sound

private abbrev cFootprint_mono := @CFootprint.of_sub
private abbrev cFootprint_bind := @CFootprint.mono

private theorem ctx_instL_castEnd_iq {ζ : Sigs} {ℓ₁ ℓ₂ a b c : Nat} (ls : Param ℓ₁ → Level ℓ₂)
    (h : b = c) (Δ : Metalean.Ctx ζ ℓ₁ a b) :
    (Δ.castEnd h){ls} = (Δ{ls}).castEnd h := by subst h; rfl

/-! ### 1. 7 Helper Rules (`iotaPlain`, `iotaKLike`, `etaSame`, `etaExpand`, `litSame`, `litNat`, `litStr`) -/

theorem sound_iotaPlain {W : World} {g : GenContextC} {Δ : Ctx}
    {induct : Std.U32} {np : Nat} {m : CVal} :
    SoundnessMotive W g Δ (.iotaK false induct np m m) := by
  change MotiveWhnf W g Δ m m
  refine ⟨fun c hc => .ofKey (.inr hc), ?_⟩
  intro _ _ _ _ _ _ e _ _ _ hmB hr _
  exact ⟨hmB, e, hr, fun _ h => h⟩

theorem sound_iotaKLike {W : World} {g : GenContextC} {Δ : Ctx}
    {induct : Std.U32} {np : Nat} {m c : CVal}
    (ih : SoundnessMotive W g Δ (.kCtor induct np m c)) :
    SoundnessMotive W g Δ (.iotaK true induct np m c) :=
  ih

theorem sound_etaSame {W : World} {g : GenContextC} {Δ : Ctx}
    {induct : Std.U32} {m : CVal} :
    SoundnessMotive W g Δ (.iotaEta induct m m) := by
  refine ⟨fun c hc => .ofKey (.inr (.inr hc)), ?_⟩
  intro _ _ _ _ _ _ e _ _ _ hmB hr _
  exact ⟨hmB, e, hr, fun _ h => h⟩

theorem sound_etaExpand {W : World} {g : GenContextC} {Δ : Ctx}
    {induct : Std.U32} {m r : CVal}
    (ih : SoundnessMotive W g Δ (.structEta induct m r)) :
    SoundnessMotive W g Δ (.iotaEta induct m r) :=
  ih

theorem sound_litSame {W : World} {g : GenContextC} {Δ : Ctx} {m : CVal} :
    SoundnessMotive W g Δ (.iotaLit m m) := by
  change MotiveWhnf W g Δ m m
  refine ⟨fun c hc => .ofKey (.inr hc), ?_⟩
  intro _ _ _ _ _ _ e _ _ _ hmB hr _
  exact ⟨hmB, e, hr, fun _ h => h⟩

theorem sound_litNat {W : World} {g : GenContextC} {Δ : Ctx} {k : Nat} {c : CVal}
    (hkm : GenKnownMatch W g)
    (hnc : NatCtor W k c) :
    SoundnessMotive W g Δ (.iotaLit (.nat k) c) := by
  change MotiveWhnf W g Δ (.nat k) c
  refine ⟨fun x hx => ?_, ?_⟩
  · cases k with
    | zero =>
      obtain ⟨z, ⟨hz, _⟩, hnamed⟩ := hnc
      cases CValNames.of_named hnamed hx
      exact .ofSpelling ⟨`Nat.zero, by simp [fixedSpellings], hkm.nat_zero ▸ hz⟩
    | succ k' =>
      obtain ⟨s, ⟨hs, _⟩, cls, _, rfl⟩ := hnc
      cases hx with
      | neuHead hh =>
        cases hh with
        | const => exact .ofSpelling ⟨`Nat.succ, by simp [fixedSpellings], hkm.nat_succ ▸ hs⟩
      | neuSpine hm hv =>
        simp only [List.mem_singleton] at hm; subst hm; cases hv
  · intro L hL dep _ Γ ρ e _ _ _ _ hr _
    obtain ⟨hcB, hrc, _⟩ := natCtor_repC (d := dep) hL hnc hr
    exact ⟨hcB, e, hrc, fun _ h => h⟩

theorem sound_litStr {W : World} {g : GenContextC} {Δ : Ctx} {e : Std.U32} {c c' : CVal}
    (ihStr : SoundnessMotive W g Δ (.strCtor (.str e) c))
    (ihW : SoundnessMotive W g Δ (.whnf c c')) :
    SoundnessMotive W g Δ (.iotaLit (.str e) c') := by
  change MotiveWhnf W g Δ (.str e) c'
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf c c') x →
      CFootprint W g (Form.inputNames W Δ (.whnf (.str e) c')) x := by
    intro x hx
    rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact ihStr.1 x hx
  refine ⟨fun x hx => cFootprint_bind hfoot_w (ihW.1 x hx), ?_⟩
  intro L hL dep _ Γ ρ e₀ hΓ hρ hloc hsB hr hTy
  have hLstr : WorldAgreesC W g (Form.inputNames W Δ (.strCtor (.str e) c)) L := hL
  have hLw := hL.mono hfoot_w
  obtain ⟨hcB, c₀', hc₀Rep, hceEq⟩ := ihStr.2 L hLstr dep Γ ρ e₀ hΓ hρ hloc hr hTy
  obtain ⟨T₀, hT₀⟩ := hTy
  have hc₀Ty : L.E[Γ] ⊢ c₀' : T₀ := (hceEq T₀ hT₀).right
  obtain ⟨hc'B, c₁', hc₁Rep, hcEq⟩ :=
    ihW.2 L hLw dep Γ ρ c₀' hΓ hρ hloc (hcB.mono (Nat.zero_le dep)) hc₀Rep ⟨T₀, hc₀Ty⟩
  refine ⟨hc'B, c₁', hc₁Rep, fun T hT => (hceEq T hT).trans (hcEq T (hceEq T hT).right)⟩

/-! ### 2. 7 Footprint-Only Rules (`checkK`, `checkPositive`, `checkFamily`, `quotPositive`, `quotFamily`, `majorPremise`, `sameFamily`) -/

theorem sound_checkK {W : World} {g : GenContextC} {Δ : Ctx}
    {n : Std.U32} {us : List Lvl} {pre : List CVal} {m : CVal} :
    SoundnessMotive W g Δ (.iotaCheck true false n us pre m) :=
  fun _ h => h.elim

theorem sound_checkPositive {W : World} {g : GenContextC} {Δ : Ctx}
    {marked : Bool} {n c : Std.U32} {us cus : List Lvl} {pre cargs : List CVal} :
    SoundnessMotive W g Δ (.iotaCheck false marked n us pre (.neutral (.const c cus .Constructor) cargs)) :=
  fun _ h => h.elim

theorem sound_checkFamily {W : World} {g : GenContextC} {Δ : Ctx}
    {n : Std.U32} {us : List Lvl} {pre : List CVal} {m : CVal} :
    SoundnessMotive W g Δ (.iotaCheck false false n us pre m) :=
  fun _ h => h.elim

theorem sound_quotPositive {W : World} {g : GenContextC} {Δ : Ctx}
    {n mc : Std.U32} {l : Lvl} {us mus : List Lvl} {pre : List CVal} {x0 x1 rep : CVal} :
    SoundnessMotive W g Δ (.quotCheck n (l :: us) pre (.neutral (.const mc (l :: mus) .QuotMk) ([x0, x1, rep]))) :=
  fun _ h => h.elim

theorem sound_quotFamily {W : World} {g : GenContextC} {Δ : Ctx}
    {n : Std.U32} {us : List Lvl} {pre : List CVal} {m : CVal} :
    SoundnessMotive W g Δ (.quotCheck n us pre m) :=
  fun _ h => h.elim

theorem sound_sameFamily {W : World} {g : GenContextC} {Δ : Ctx} {actual expected : CVal} :
    SoundnessMotive W g Δ (.sameFamily actual expected) :=
  fun _ h => h.elim

theorem sound_majorPremise {W : World} {g : GenContextC} {Δ : Ctx}
    {n : Std.U32} {us : List Lvl} {pre : List CVal} {T0 T P D : CVal}
    (ihCT : SoundnessMotive W g Δ (.constType n us T0))
    (ihIM : SoundnessMotive W g Δ (.instMany T0 pre T))
    (ihW : SoundnessMotive W g Δ (.whnf T P))
    (ihDom : SoundnessMotive W g Δ (.dom P D)) :
    SoundnessMotive W g Δ (.majorPremise n us pre D) := by
  have hfoot_ct : ∀ x, Form.inputNames W Δ (.constType n us T0) x →
      Form.inputNames W Δ (.majorPremise n us pre D) x := by
    intro x hx; rcases hx with hx | rfl
    · exact .inl hx
    · exact .inr (.inl rfl)
  have hfoot_im : ∀ x, Form.inputNames W Δ (.instMany T0 pre T) x →
      CFootprint W g (Form.inputNames W Δ (.majorPremise n us pre D)) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_ct (ihCT.1 x hx)
    · exact .ofKey (.inr (.inr hx))
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf T P) x →
      CFootprint W g (Form.inputNames W Δ (.majorPremise n us pre D)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_im (ihIM.1 x hx)
  have hfoot_dom : ∀ x, Form.inputNames W Δ (.dom P D) x →
      CFootprint W g (Form.inputNames W Δ (.majorPremise n us pre D)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_w (ihW.1 x hx)
  intro c hc
  exact cFootprint_bind hfoot_dom (ihDom.1 c hc)

/-! ### 3. `sound_kCtor` (`Derives.kCtor` → `MotiveKCtor`) -/

theorem sound_kCtor {W : World} {g : GenContextC} {Δ : Ctx}
    {induct : Std.U32} {np : Nat} {m ty : CVal} {iName ctor : Std.U32}
    {ls : List Lvl} {ci : nbe.Class} {targs : List CVal}
    {id : DeclInfo} {inp ini : Std.Usize} {ctors : alloc.vec.Vec Std.U32}
    {rec refl : Bool} {nst : Std.Usize} {all : alloc.vec.Vec Std.U32} {res idx : Std.U32}
    {cc c ct : CVal} {dir : Bool}
    (ihVT1 : SoundnessMotive W g Δ (.vtype .io m ty))
    (ihWhnf : SoundnessMotive W g Δ (.whnf ty (.neutral (.const iName ls ci) targs)))
    (hiEq : iName = induct)
    (hnplen : np ≤ targs.length)
    (hdecl : W.decl iName = some id)
    (hkind : id.kind = .Inductive inp ini ctors rec refl nst all res idx)
    (hhead : ctors.val.head? = some ctor)
    (hnamed : W.Named ctor ls cc)
    (ihAS : SoundnessMotive W g Δ (.applySpine cc (targs.take np) c))
    (ihVT2 : SoundnessMotive W g Δ (.vtype .io c ct))
    (ihConvT : dir = true → SoundnessMotive W g Δ (.conv ct (.neutral (.const iName ls ci) targs)))
    (ihConvF : dir = false → SoundnessMotive W g Δ (.conv (.neutral (.const iName ls ci) targs) ct)) :
    SoundnessMotive W g Δ (.kCtor induct np m c) := by
  rcases hiEq with rfl
  have hctor0 : ctors.val[0]? = some ctor := by
    cases hcs : ctors.val with
    | nil => simp [hcs] at hhead
    | cons a tl => simp [hcs] at hhead ⊢; exact hhead
  have hmemCtor : ctor ∈ ctors.val := List.mem_of_getElem? hctor0
  have hfoot_vt1 : ∀ x, Form.inputNames W Δ (.vtype .io m ty) x →
      Form.inputNames W Δ (.kCtor iName np m c) x := by
    intro x hx; rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inr hx)
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf ty (.neutral (.const iName ls ci) targs)) x →
      CFootprint W g (Form.inputNames W Δ (.kCtor iName np m c)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_vt1 (ihVT1.1 x hx)
  have hfoot_as : ∀ x, Form.inputNames W Δ (.applySpine cc (targs.take np) c) x →
      CFootprint W g (Form.inputNames W Δ (.kCtor iName np m c)) x := by
    intro x hx; rcases hx with hx | hx | ⟨v, hv, hvn⟩
    · exact .ofKey (.inl hx)
    · rcases hnamed with ⟨_, _, rfl⟩
      cases hx with
      | neuHead hh =>
        cases hh with
        | const => exact .step (.ofKey (.inr (.inl rfl))) (.indCtor hdecl hkind hmemCtor)
      | neuSpine hm _ => cases hm
    · exact cFootprint_bind hfoot_w (ihWhnf.1 x (.neuSpine (List.mem_of_mem_take hv) hvn))
  have hfoot_vt2 : ∀ x, Form.inputNames W Δ (.vtype .io c ct) x →
      CFootprint W g (Form.inputNames W Δ (.kCtor iName np m c)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_as (ihAS.1 x hx)
  have hfoot_conv1 : ∀ x, Form.inputNames W Δ (.conv ct (.neutral (.const iName ls ci) targs)) x →
      CFootprint W g (Form.inputNames W Δ (.kCtor iName np m c)) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_vt2 (ihVT2.1 x hx)
    · exact cFootprint_bind hfoot_w (ihWhnf.1 x hx)
  have hfoot_conv2 : ∀ x, Form.inputNames W Δ (.conv (.neutral (.const iName ls ci) targs) ct) x →
      CFootprint W g (Form.inputNames W Δ (.kCtor iName np m c)) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_w (ihWhnf.1 x hx)
    · exact cFootprint_bind hfoot_vt2 (ihVT2.1 x hx)
  refine ⟨fun x hx => cFootprint_bind hfoot_as (ihAS.1 x hx), ?_⟩
  intro L hL dep n Γ ρ m' hΓ hρ hloc hmB hnpFn hmRep ⟨T₀, hmT₀, hT₀Prop⟩
  have hnpEq0 : np = inp.val := hnpFn id inp ini ctors rec refl nst all res idx hdecl hkind
  have hLvt1 := hL.of_sub hfoot_vt1
  have hLw := hL.mono hfoot_w
  have hLas := hL.mono hfoot_as
  have hLvt2 := hL.mono hfoot_vt2
  obtain ⟨htyB, ty', htyRep, hm_ty⟩ := ihVT1.2 L hLvt1 dep Γ ρ m' hΓ hρ hloc hmB hmRep ⟨T₀, hmT₀⟩
  have hT₀_ty : L.E[Γ] ⊢ T₀ ≡ ty' typ := Defeq.uniqTy L.hE hΓ hmT₀ hm_ty
  have htyProp : L.E[Γ] ⊢ ty' : .sort .zero := by
    have ⟨uTy, htyS⟩ := hT₀_ty.right
    obtain ⟨_, hDef⟩ := hT₀_ty.sort_uniq L.hE hΓ
    have hu0 : uTy = .zero := TypeEq.sort_inj L.hE hΓ
      ((Defeq.uniqTy L.hE hΓ hDef.right htyS).symm.trans (Defeq.uniqTy L.hE hΓ hDef.left hT₀Prop))
    exact hu0 ▸ htyS
  obtain ⟨hneuB, neu', hneuRep, hty_neu⟩ :=
    ihWhnf.2 L hLw dep Γ ρ ty' hΓ hρ hloc htyB htyRep ⟨.sort .zero, htyProp⟩
  have hty_neu' := hty_neu (.sort .zero) htyProp
  have hm_neu : L.E[Γ] ⊢ m' : neu' := Defeq.defeqDF hty_neu' hm_ty
  cases hneuRep with
  | @neutral _ _ hind' targs' hIndHead hlenTargs htargsRep =>
    cases hIndHead with
    | @const _ _ _ occI rcI lvList tI hresI hcoI hlsI hdenI =>
      obtain ⟨rcI', _, _, _, hcoI', _, _, _, _, _, hindInfo, _, _, _⟩ :=
        hL.declSound iName id occI hdecl hresI
      rw [hcoI] at hcoI'; cases hcoI'
      obtain ⟨ι, η, sSort, dec, rfl, hdec, hnpEq, hniEq, _, ⟨hctLen, hctRes⟩, _, hExch0, _, _⟩ :=
        hindInfo inp ini ctors rec refl nst all res idx hkind
      simp only [denoteCoord, Option.map_eq_some_iff] at hdenI
      obtain ⟨lsFun, hlsFun, rfl⟩ := hdenI
      let HI := Metalean.Checker.Value.indHeadSpec L.E η sSort lsFun
      -- `targs'` has length `≥ ι.nparams`, and in fact `targs'.take ι.nparams` are typed params!
      have htargs_ge : ι.nparams ≤ targs'.length := by omega
      let pargs' : List (Expr L.ζ L.ps.length n) := targs'.take np
      have hpargsLen : pargs'.length = ι.nparams := by simp [pargs']; omega
      let ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length n := fun p => pargs'[p.val]'(by omega)
      -- Extract `L.E[Γ] ⊢ ps_raw ⊣ (L.E.get η).block.params{lsFun}` from `applyArgs HI.term.wkClosed targs' : .sort .zero`!
      have hpsSubstWF : L.E[Γ] ⊢ ps_raw ⊣ (L.E.get η).block.params{lsFun} := by
        have hsplit : targs' = pargs' ++ targs'.drop np := (List.take_append_drop np targs').symm
        have htySplit : L.E[Γ] ⊢ applyArgs (applyArgs HI.term.wkClosed pargs') (targs'.drop np) : .sort .zero := by
          have h1 := hty_neu'.right; rwa [hsplit, applyArgs_append] at h1
        obtain ⟨⟨Tpre, hPreTy⟩, _⟩ := applyArgs_typed_parts htySplit
        have happs : applyArgs HI.term.wkClosed pargs' = HI.term.wkClosed.apps ps_raw :=
          applyArgs_eq_apps HI.term.wkClosed pargs' hpargsLen
        rw [happs] at hPreTy
        have hHI_wf := Metalean.Checker.Value.indHeadSpec_wf (η := η) (s := sSort) (ls := lsFun) L.hE
        have hHI_tele : HI.tele = (L.E.get η).block.params{lsFun} ++ ((L.E.get η).block.indices sSort){lsFun} := by
          change Ctx.instL lsFun ((L.E.get η).block.params ++ (L.E.get η).block.indices sSort) = _
          exact Ctx.instL_append lsFun _ _
        have hHI_wf1 : L.E[(L.E.get η).block.params{lsFun} ++ ((L.E.get η).block.indices sSort){lsFun}] ⊢ ok :=
          hHI_tele ▸ hHI_wf.1
        have hHI_ret : L.E[(L.E.get η).block.params{lsFun} ++ ((L.E.get η).block.indices sSort){lsFun}] ⊢ HI.ret typ :=
          hHI_tele ▸ hHI_wf.2.regular
        have hHI_ty : L.E[Γ] ⊢ HI.term.wkClosed :
            (((L.E.get η).block.params{lsFun}).pi ((((L.E.get η).block.indices sSort){lsFun}).pi HI.ret)).wkClosed := by
          have h1 : L.E[Γ] ⊢ HI.term.wkClosed : HI.type.wkClosed := HI.term_hasType hHI_wf.1 hHI_wf.2
          have hteq : HI.type = ((L.E.get η).block.params{lsFun}).pi
              ((((L.E.get η).block.indices sSort){lsFun}).pi HI.ret) := by
            have h1 : HI.type = Tele.foldr (fun {d} => Expr.forallE) HI.ret
                ((L.E.get η).block.params{lsFun} ++ ((L.E.get η).block.indices sSort){lsFun}) :=
              congrArg (Tele.foldr (fun {d} => Expr.forallE) HI.ret) hHI_tele
            exact h1.trans (Tele.foldr_append _ _ _ _)
          rwa [hteq] at h1
        have hΓpOk : L.E[(L.E.get η).block.params{lsFun}] ⊢ ok := by
          have h1 := (CtxWF.teleWF hHI_wf1).of_append.1.appendCtxWF .nil
          simpa [Tele.nil_append] using h1
        have hIdxPi : L.E[(L.E.get η).block.params{lsFun}] ⊢
            (((L.E.get η).block.indices sSort){lsFun}).pi HI.ret typ := by
          have hwf2 : TeleWF L.E (fun _ => True) ((L.E.get η).block.params{lsFun})
              (((L.E.get η).block.indices sSort){lsFun}) := by
            have h := (CtxWF.teleWF hHI_wf1).of_append.2
            rw [Tele.nil_append] at h; exact h
          have hpi : ∀ {x y : Nat} (Δ₀ : Metalean.Ctx L.ζ L.ps.length 0 x)
              (Φ : Metalean.Ctx L.ζ L.ps.length x y) (r : Expr L.ζ L.ps.length y),
              TeleWF L.E (fun _ => True) Δ₀ Φ → (L.E[Δ₀ ++ Φ] ⊢ r typ) → L.E[Δ₀] ⊢ Φ.pi r typ := by
            intro x y Δ₀ Φ
            induction Φ with
            | nil => intro r _ hr; exact hr
            | snoc Φ' t ih =>
              intro r hwf hr
              have ⟨_, _, ht⟩ := hwf.last
              have ⟨_, hr'⟩ := hr
              exact ih (.forallE t r) hwf.init ⟨_, Defeq.forallEDF ht hr' hr'⟩
          exact hpi _ _ HI.ret hwf2 hHI_ret
        have hextract : ∀ {k0 : Nat} (Δ₀ : Metalean.Ctx L.ζ L.ps.length 0 k0)
            (ret₀ : Expr L.ζ L.ps.length k0) {f₀ : Expr L.ζ L.ps.length n}
            (xs₀ : Fin k0 → Expr L.ζ L.ps.length n) {T₀ : Expr L.ζ L.ps.length n},
            (L.E[Δ₀] ⊢ ok) → (L.E[Δ₀] ⊢ ret₀ typ) →
            (L.E[Γ] ⊢ f₀ : (Δ₀.pi ret₀).wkClosed) → (L.E[Γ] ⊢ f₀.apps xs₀ : T₀) →
            (L.E[Γ] ⊢ xs₀ ⊣ Δ₀) ∧ (L.E[Γ] ⊢ f₀.apps xs₀ : ret₀.subst xs₀) := by
          intro k0 Δ₀
          induction Δ₀ with
          | nil =>
            intro ret₀ f₀ xs₀ T₀ _ _ hf₀ _
            have h1 : xs₀ = Fin.elim0 := funext fun v => v.elim0
            subst h1
            exact ⟨fun v => v.elim0, by simpa [Expr.apps, Expr.subst_closed] using hf₀⟩
          | @snoc m0 Δ₁ t₁ ihΔ =>
            intro ret₀ f₀ xs₀ T₀ hOk1 hRet1 hf₀ happsTy
            have hOk0 : L.E[Δ₁] ⊢ ok := by cases hOk1 with | snoc h _ => exact h
            have ⟨_, ht1⟩ : L.E[Δ₁] ⊢ t₁ typ := by cases hOk1 with | snoc _ h => exact h
            have ⟨_, hret1⟩ := hRet1
            rw [Expr.apps_last] at happsTy
            obtain ⟨D, B, hf1Any, hlastD, _⟩ := Defeq.app_inv happsTy
            obtain ⟨hxs0, hf1⟩ := ihΔ (.forallE t₁ ret₀) (fun v => xs₀ v.castSucc) hOk0
              ⟨_, Defeq.forallEDF ht1 hret1 hret1⟩ hf₀ hf1Any
            have hDeq : L.E[Γ] ⊢ D ≡ t₁.subst (fun v => xs₀ v.castSucc) typ :=
              (TypeEq.forallE_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hf1Any hf1)).1
            have hlast : L.E[Γ] ⊢ xs₀ (Fin.last m0) : t₁.subst (fun v => xs₀ v.castSucc) :=
              hDeq.conv hlastD
            have hxs1 : L.E[Γ] ⊢ xs₀ ⊣ Δ₁.snoc t₁ := fun v => by
              cases v using Fin.lastCases with
              | last =>
                have hget : Ctx.get (Fin.last m0) (Δ₁.snoc t₁) = t₁.wk := by simp [Ctx.get]
                rw [hget]
                have hwk : t₁.wk.subst xs₀ = t₁.subst (fun w => xs₀ w.castSucc) := by
                  rw [Expr.wk, Expr.wkFrom, Expr.rename_subst]
                  congr 1; funext w; simp [Subst.precomp, Ren.wkFrom, w.isLt]
                rwa [hwk]
              | cast w =>
                have hget : Ctx.get w.castSucc (Δ₁.snoc t₁) = (Ctx.get w Δ₁).wk := by
                  simp [Ctx.get, Nat.ne_of_lt w.isLt]
                rw [hget]
                have hwk : (Ctx.get w Δ₁).wk.subst xs₀ = (Ctx.get w Δ₁).subst (fun u => xs₀ u.castSucc) := by
                  rw [Expr.wk, Expr.wkFrom, Expr.rename_subst]
                  congr 1; funext u; simp [Subst.precomp, Ren.wkFrom, u.isLt]
                rw [hwk]; exact hxs0 w
            have ⟨⟨_, htSub⟩, ⟨_, hretSub⟩⟩ := Defeq.forallE_inv hf1.regular.choose_spec
            have hinstSub : (ret₀.subst (Subst.lift (fun v => xs₀ v.castSucc))).inst (xs₀ (Fin.last m0)) = ret₀.subst xs₀ := by
              rw [Expr.inst, Expr.subst_subst]
              congr 1; funext v
              cases v using Fin.lastCases with
              | last => simp [Subst.comp, Subst.lift_last, Expr.subst_var, Subst.extend_last]
              | cast w => simp only [Subst.comp, Subst.lift_castSucc]; exact Expr.inst_wk _ _
            have hretInst := hretSub.substitution (SubstWF.inst hΓ hlast)
            have happ := Defeq.appDF htSub hretSub hf1 hlast hretInst
            rw [hinstSub] at happ
            exact ⟨hxs1, by simpa [Expr.apps_last] using happ⟩
        exact (hextract _ _ ps_raw hΓpOk hIdxPi hHI_ty hPreTy).1
      -- Resolve `ctor` (`ctors.val[0]? = some ctor`)
      have hctPos : 0 < ctors.val.length := by
        cases hcs : ctors.val with | nil => simp [hcs] at hctor0 | cons _ _ => simp
      obtain ⟨occC, hresC, hcoC⟩ := hctRes 0 hctPos
      have hctor0' : ctors.val[0]'hctPos = ctor := by
        simpa [List.getElem?_eq_getElem hctPos] using hctor0
      rw [hctor0'] at hresC
      let c_idx : Fin (ι.nctors sSort) := ⟨0, by omega⟩
      have hcoC' : L.B.coord occC = some (.ctor η sSort c_idx) := by simpa [c_idx] using hcoC
      set perm := dec.ctorPerm (.inl sSort) c_idx
      set HC := Metalean.Checker.Value.ctorHeadSpec L.E η sSort c_idx lsFun perm
        (dec.srcFields (.inl sSort) c_idx){lsFun}
      have hdenC : denoteCoord L.E L.B (.ctor η sSort c_idx) lvList = some HC.term := by
        simp [denoteCoord, hdec, hlsFun, HC, perm]
      obtain ⟨clsC, _, rfl⟩ := hnamed
      have hccRep : RepC W L Γ ρ (.neutral (.const ctor ls clsC) List.nil) HC.term.wkClosed :=
        .neutral (args' := List.nil) (.const hresC hcoC' hlsI hdenC) rfl (fun _ hi0 => by cases hi0)
      -- Type `applyArgs HC.term.wkClosed pargs'` using `RowReadsAsC` on `ctor`!
      obtain ⟨cd, hdeclC, _⟩ := hL.resolveSafe ctor occC hresC
      obtain ⟨rcC', _, _, _, hcoC2, _, _, _, hdenCAll, _, _, _, _, _⟩ :=
        hL.declSound ctor cd occC hdeclC hresC
      rw [hcoC'] at hcoC2; cases hcoC2
      have hlvLenC : lvList.length = cd.params.length := by
        obtain ⟨tRep, hdenRep, _⟩ := hdenCAll (List.replicate cd.params.length (Level.zero : Level L.ps.length)) (by simp)
        simpa using denoteCoord_length_unique hdenC hdenRep
      obtain ⟨tC', hdenC', -⟩ := hdenCAll lvList hlvLenC
      rw [hdenC] at hdenC'; cases hdenC'
      have hEx := hExch0 c_idx
      have hHC_wf := Layered.Nbe.ctorHeadSpec_wf_of_exchange L.hE hEx lsFun
      have hHC_ty : L.E[Γ] ⊢ HC.term.wkClosed : HC.type.wkClosed :=
        HC.term_hasType hHC_wf.1 hHC_wf.2
      -- Apply `HC.term.wkClosed` to `pargs'`!
      have hHC_pargs_ty : ∃ T_cp, L.E[Γ] ⊢ applyArgs HC.term.wkClosed pargs' : T_cp := by
        have happs : applyArgs HC.term.wkClosed pargs' = HC.term.wkClosed.apps ps_raw :=
          applyArgs_eq_apps HC.term.wkClosed pargs' hpargsLen
        rw [happs]
        have hHC_type_eq : HC.type = ((L.E.get η).block.params{lsFun}).pi
            (((dec.srcFields (.inl sSort) c_idx){lsFun}).pi HC.ret) := by
          simp [HC, Metalean.Checker.Value.ctorHeadSpec, HeadSpec.type, Ctx.pi, Tele.foldr_append]
        have hΓpOk : L.E[(L.E.get η).block.params{lsFun}] ⊢ ok := by
          simpa using (CtxWF.teleWF hHC_wf.1).of_append.1.appendCtxWF .nil
        have hFdsWF : TeleWF L.E (fun _ => True) ((L.E.get η).block.params{lsFun})
            ((dec.srcFields (.inl sSort) c_idx){lsFun}) := by
          have h := (CtxWF.teleWF hHC_wf.1).of_append.2
          rw [Tele.nil_append] at h
          exact h
        have hFdsPi : L.E[(L.E.get η).block.params{lsFun}] ⊢
            ((dec.srcFields (.inl sSort) c_idx){lsFun}).pi HC.ret typ := by
          have hpi : ∀ {x y : Nat} (Δ₀ : Metalean.Ctx L.ζ L.ps.length 0 x)
              (Φ : Metalean.Ctx L.ζ L.ps.length x y) (r : Expr L.ζ L.ps.length y),
              TeleWF L.E (fun _ => True) Δ₀ Φ → (L.E[Δ₀ ++ Φ] ⊢ r typ) → L.E[Δ₀] ⊢ Φ.pi r typ := by
            intro x y Δ₀ Φ
            induction Φ with
            | nil => intro r _ hr; exact hr
            | snoc Φ' t ih =>
              intro r hwf hr
              have ⟨_, _, ht⟩ := hwf.last
              have ⟨_, hr'⟩ := hr
              exact ih (.forallE t r) hwf.init ⟨_, Defeq.forallEDF ht hr' hr'⟩
          exact hpi _ _ HC.ret hFdsWF hHC_wf.2.regular
        rw [hHC_type_eq] at hHC_ty
        -- Step `apps` via `pi_wkClosed_apps_hasType` (with `hΓ`)!
        have hstep : ∀ {k0 : Nat} (Δ₀ : Metalean.Ctx L.ζ L.ps.length 0 k0)
            (ret₀ : Expr L.ζ L.ps.length k0) {f₀ : Expr L.ζ L.ps.length n}
            (xs₀ : Fin k0 → Expr L.ζ L.ps.length n),
            (L.E[Δ₀] ⊢ ok) → (L.E[Δ₀] ⊢ ret₀ typ) →
            (L.E[Γ] ⊢ f₀ : (Δ₀.pi ret₀).wkClosed) → (L.E[Γ] ⊢ xs₀ ⊣ Δ₀) →
            L.E[Γ] ⊢ f₀.apps xs₀ : ret₀.subst xs₀ := by
          intro k0 Δ₀
          induction Δ₀ with
          | nil =>
            intro ret₀ f₀ xs₀ _ _ hf₀ _
            have h1 : xs₀ = Fin.elim0 := funext fun v => v.elim0
            subst h1; simpa [Expr.apps, Expr.subst_closed] using hf₀
          | @snoc m0 Δ₁ t₁ ihΔ =>
            intro ret₀ f₀ xs₀ hOk1 hRet1 hf₀ hxs1
            have hOk0 : L.E[Δ₁] ⊢ ok := by cases hOk1 with | snoc h _ => exact h
            have ⟨_, ht1⟩ : L.E[Δ₁] ⊢ t₁ typ := by cases hOk1 with | snoc _ h => exact h
            have ⟨_, hret1⟩ := hRet1
            have hxs0 : L.E[Γ] ⊢ (fun v : Fin m0 => xs₀ v.castSucc) ⊣ Δ₁ := fun v => by
              have hv := hxs1 v.castSucc
              have hget : Ctx.get v.castSucc (Δ₁.snoc t₁) = (Ctx.get v Δ₁).wk := by
                simp [Ctx.get, Nat.ne_of_lt v.isLt]
              rw [hget] at hv
              have hwk : ((Ctx.get v Δ₁).wk).subst xs₀ = (Ctx.get v Δ₁).subst (fun w => xs₀ w.castSucc) := by
                rw [Expr.wk, Expr.wkFrom, Expr.rename_subst]
                congr 1; funext w; simp [Subst.precomp, Ren.wkFrom, w.isLt]
              rwa [hwk] at hv
            have hf1 := ihΔ (.forallE t₁ ret₀) (fun v => xs₀ v.castSucc) hOk0
              ⟨_, Defeq.forallEDF ht1 hret1 hret1⟩ hf₀ hxs0
            have hlast : L.E[Γ] ⊢ xs₀ (Fin.last m0) : t₁.subst (fun v => xs₀ v.castSucc) := by
              have hv := hxs1 (Fin.last m0)
              have hget : Ctx.get (Fin.last m0) (Δ₁.snoc t₁) = t₁.wk := by simp [Ctx.get]
              rw [hget] at hv
              have hwk : t₁.wk.subst xs₀ = t₁.subst (fun w => xs₀ w.castSucc) := by
                rw [Expr.wk, Expr.wkFrom, Expr.rename_subst]
                congr 1; funext w; simp [Subst.precomp, Ren.wkFrom, w.isLt]
              rwa [hwk] at hv
            have ⟨⟨_, htSub⟩, ⟨_, hretSub⟩⟩ := Defeq.forallE_inv hf1.regular.choose_spec
            have hinstSub : (ret₀.subst (Subst.lift (fun v => xs₀ v.castSucc))).inst (xs₀ (Fin.last m0)) = ret₀.subst xs₀ := by
              rw [Expr.inst, Expr.subst_subst]
              congr 1; funext v
              cases v using Fin.lastCases with
              | last => simp [Subst.comp, Subst.lift_last, Expr.subst_var, Subst.extend_last]
              | cast w => simp only [Subst.comp, Subst.lift_castSucc]; exact Expr.inst_wk _ _
            have hretInst := hretSub.substitution (SubstWF.inst hΓ hlast)
            have happ := Defeq.appDF htSub hretSub hf1 hlast hretInst
            rw [hinstSub] at happ
            simpa [Expr.apps_last] using happ
        exact ⟨_, hstep _ _ ps_raw hΓpOk hFdsPi hHC_ty hpsSubstWF⟩
      have hpargsRep : List.Forall₂ (RepC W L Γ ρ) (targs.take np) pargs' := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [pargs', hlenTargs], fun q hq1 _ => ?_⟩
        simp only [pargs', List.get_eq_getElem, List.getElem_take]
        exact htargsRep q (by simp at hq1; omega)
      obtain ⟨hcB, c', hc'Rep, hcpEq⟩ :=
        ihAS.2 L hLas dep Γ ρ HC.term.wkClosed pargs' hΓ hρ hloc
          (.neutral .const (fun _ h => by cases h))
          (fun a ha => by cases hneuB with | neutral _ h => exact h a (List.mem_of_mem_take ha))
          hccRep hpargsRep hHC_pargs_ty
      obtain ⟨T_cp, hT_cp⟩ := hHC_pargs_ty
      have hc'Ty0 : L.E[Γ] ⊢ c' : T_cp := (hcpEq T_cp hT_cp).right
      obtain ⟨hctB, ct', hct'Rep, hc'_ct⟩ :=
        ihVT2.2 L hLvt2 dep Γ ρ c' hΓ hρ hloc hcB hc'Rep ⟨T_cp, hc'Ty0⟩
      have ⟨uCt, hct'Sort⟩ := hc'_ct.regular
      let indVal' : Expr L.ζ L.ps.length n := applyArgs HI.term.wkClosed targs'
      have hct_neu : L.E[Γ] ⊢ ct' ≡ indVal' : .sort .zero := by
        cases hdir : dir with
        | true =>
          have hLc := hL.mono hfoot_conv1
          have hconv := ihConvT hdir L hLc dep Γ ρ ct' indVal' (.sort uCt) (.sort .zero)
            hΓ hρ hloc hctB hneuB hct'Rep (.neutral (.const hresI hcoI hlsI (by simp [denoteCoord, hlsFun, HI]))
              hlenTargs htargsRep) hct'Sort hty_neu'.right
          have hu0 : uCt = .zero := TypeEq.sort_inj L.hE hΓ
            (Defeq.uniqTy L.hE hΓ hconv.right hty_neu'.right)
          exact hu0 ▸ hconv
        | false =>
          have hLc := hL.mono hfoot_conv2
          exact (ihConvF hdir L hLc dep Γ ρ indVal' ct' (.sort .zero) (.sort uCt)
            hΓ hρ hloc hneuB hctB (.neutral (.const hresI hcoI hlsI (by simp [denoteCoord, hlsFun, HI]))
              hlenTargs htargsRep) hct'Rep hty_neu'.right hct'Sort).symm
      have hc'_neu : L.E[Γ] ⊢ c' : indVal' := Defeq.defeqDF hct_neu hc'_ct
      have hm_c' : L.E[Γ] ⊢ m' ≡ c' : indVal' := Defeq.proofIrrel hty_neu'.right hm_neu hc'_neu
      exact ⟨hcB, c', hc'Rep, fun T hT => Defeq.retype L.hE hΓ hm_c' hT⟩

/-! ### 4. `sound_stepQuot` (`Derives.stepQuot` → `MotiveStep`) -/

private theorem classIs_quot_kind {W : World} {n : Std.U32} {c : nbe.Class}
    (hc : W.ClassIs n c) (hq : c = .QuotLift ∨ c = .QuotInd ∨ c = .QuotMk) :
    ∃ d q, W.decl n = some d ∧ d.kind = .Quot q ∧
      (c = .QuotLift → q = "lift") ∧ (c = .QuotInd → q = "ind") ∧ (c = .QuotMk → q = "ctor") := by
  have hcls := hc.1
  unfold World.cls classOf at hcls
  cases hd : W.decl n with
  | none => rw [hd] at hcls; rcases hq with rfl | rfl | rfl <;> cases hcls
  | some d =>
    rw [hd] at hcls
    cases hk : d.kind with
    | Quot q =>
      simp only [hk] at hcls
      refine ⟨d, q, rfl, hk, ?_, ?_, ?_⟩
      · intro rfl; by_cases h1 : q = "lift"
        · exact h1
        · simp [h1] at hcls; split at hcls <;> [cases hcls; (split at hcls <;> cases hcls)]
      · intro rfl; by_cases h1 : q = "lift"
        · simp [h1] at hcls
        · by_cases h2 : q = "ind"
          · exact h2
          · simp [h1, h2] at hcls; split at hcls <;> cases hcls
      · intro rfl; by_cases h1 : q = "lift"
        · simp [h1] at hcls
        · by_cases h2 : q = "ind"
          · simp [h2] at hcls
          · by_cases h3 : q = "ctor"
            · exact h3
            · simp [h1, h2, h3] at hcls
    | _ =>
      simp only [hk] at hcls; rcases hq with rfl | rfl | rfl <;> cases hcls

private theorem quotMk_major {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L) {m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {mc : Std.U32} {mus : List Lvl} {x0 x1 rep : CVal} {η : Head L.ζ .quot}
    {u : Level L.ps.length} {α₁ r₁ maj mk' : Expr L.ζ L.ps.length m}
    (hΓ : L.E[Γ] ⊢ ok) (hclsMc : W.ClassIs mc .QuotMk)
    (hmkRep : RepC W L Γ ρ (.neutral (.const mc mus .QuotMk) ([x0, x1, rep])) mk')
    (hm0_mk' : L.E[Γ] ⊢ maj ≡ mk' : .quot η u α₁ r₁) :
    ∃ (uq : Level L.ps.length) (ys : Fin 3 → Expr L.ζ L.ps.length m),
      (L.E[Γ] ⊢ maj ≡ .quotMk η uq (ys ⟨0, by decide⟩) (ys ⟨1, by decide⟩) (ys ⟨2, by decide⟩) :
        .quot η u α₁ r₁) ∧ RepC W L Γ ρ rep (ys ⟨2, by decide⟩) := by
  cases hmkRep with
  | @neutral _ _ hmk' mkArgs' hmkHead hlenMk hmkArgsRep =>
    cases hmkHead with
    | @const _ _ _ occMk rcMk lvMk tMk hresMk hcoMk _ hdenMk =>
      obtain ⟨dMk, qMk, hdeclMk, hkindMk, _, _, hqmk⟩ := classIs_quot_kind hclsMc (by simp)
      obtain ⟨rcMk', _, _, _, hcoMk', _, _, _, _, _, _, _, _, hquotMk⟩ :=
        hL.declSound mc dMk occMk hdeclMk hresMk
      rw [hcoMk] at hcoMk'; cases hcoMk'
      obtain ⟨η', _, hrcMk, _, _⟩ := hquotMk qMk hkindMk
      rcases hrcMk (hqmk rfl) with rfl
      simp only [denoteCoord, Option.map_eq_some_iff] at hdenMk
      obtain ⟨HMk, hHMk, rfl⟩ := hdenMk
      cases lvMk with
      | nil => simp [Metalean.Checker.Value.quotHeadSpec] at hHMk
      | cons uq restq =>
        cases restq with
        | cons _ _ => simp [Metalean.Checker.Value.quotHeadSpec] at hHMk
        | nil =>
          simp only [Metalean.Checker.Value.quotHeadSpec, Option.some.injEq] at hHMk
          rcases hHMk with rfl
          have hlenMk3 : mkArgs'.length = 3 := by simpa using hlenMk.symm
          let ys : Fin 3 → Expr L.ζ L.ps.length m := fun j => mkArgs'[j.val]'(by omega)
          let HMk0 : HeadSpec L.ζ L.ps.length :=
            { arity := 3
              tele :=
                ((Tele.nil.snoc (Expr.sort uq)).snoc
                  (Quot.relType (Expr.var ⟨0, by decide⟩))).snoc
                  (Expr.var ⟨0, by decide⟩)
              body := Expr.quotMk η' uq (Expr.var ⟨0, by decide⟩)
                (Expr.var ⟨1, by decide⟩) (Expr.var ⟨2, by decide⟩)
              ret := Expr.quot η' uq (Expr.var ⟨0, by decide⟩) (Expr.var ⟨1, by decide⟩) }
          have happsMk : applyArgs HMk0.term.wkClosed mkArgs' =
              HMk0.term.wkClosed.apps ys :=
            applyArgs_eq_apps _ mkArgs' hlenMk3
          have hmkTy : L.E[Γ] ⊢ HMk0.term.wkClosed.apps ys : .quot η u α₁ r₁ := by
            rw [← happsMk]; exact hm0_mk'.right
          have hbetaMk := HeadSpec.term_saturate_defeq HMk0 L.hE hΓ hmkTy
          have hbodyMk : HMk0.body.subst ys =
              .quotMk η' uq (ys ⟨0, by decide⟩) (ys ⟨1, by decide⟩) (ys ⟨2, by decide⟩) := rfl
          rw [hbodyMk] at hbetaMk
          have hηEq : η' = η :=
            (TypeEq.quot_head_eq L.hE hΓ (Defeq.quotMk_inv hbetaMk.right)).symm
          rcases hηEq with rfl
          have hmajChain : L.E[Γ] ⊢ maj ≡
              .quotMk η' uq (ys ⟨0, by decide⟩) (ys ⟨1, by decide⟩) (ys ⟨2, by decide⟩) :
              .quot η' u α₁ r₁ := by
            have hbetaMk' : L.E[Γ] ⊢ applyArgs HMk0.term.wkClosed mkArgs' ≡
                .quotMk η' uq (ys ⟨0, by decide⟩) (ys ⟨1, by decide⟩) (ys ⟨2, by decide⟩) :
                .quot η' u α₁ r₁ := by
              rw [happsMk]; exact hbetaMk
            exact hm0_mk'.trans hbetaMk'
          refine ⟨uq, ys, hmajChain, ?_⟩
          simpa [ys] using hmkArgsRep 2 (by simp)

private theorem quotInd_redex {W : World} {g : GenContextC} {K : Std.U32 → Prop} {Δ : Ctx}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L) {m dep : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {mc : Std.U32} {mus : List Lvl} {m0 x0 x1 rep : CVal} {η : Head L.ζ .quot}
    {lvN : List (Level L.ps.length)} {tN : Expr L.ζ L.ps.length 0}
    {args : List CVal} {args' : List (Expr L.ζ L.ps.length m)} {T_sat : Expr L.ζ L.ps.length m}
    (hΓ : L.E[Γ] ⊢ ok) (hρ : RigidDomBelow ρ.rigid dep) (hloc : LocalsPartialOK W L Γ ρ Δ.locals)
    (hclsMc : W.ClassIs mc .QuotMk)
    (ihWhnf : SoundnessMotive W g Δ (.whnf m0 (.neutral (.const mc mus .QuotMk) ([x0, x1, rep]))))
    (hLw : WorldAgreesC W g (Form.inputNames W Δ (.whnf m0 (.neutral (.const mc mus .QuotMk) ([x0, x1, rep])))) L)
    (hm0B : m0.Below dep) (hlenArgs : args.length = args'.length)
    (hargsRep : ∀ j (hj : j < args.length), RepC W L Γ ρ (args[j]'hj) (args'[j]'(hlenArgs ▸ hj)))
    (hmajLt : 4 < args.length) (hm0Eq : args[4]'hmajLt = m0)
    (hdenN : denoteCoord L.E L.B (.quotInd η) lvN = some tN)
    (hSatTy : L.E[Γ] ⊢ applyArgs tN.wkClosed (args'.take (4 + 1)) : T_sat) :
  ∃ (rep' : Expr L.ζ L.ps.length m),
      rep.Below dep ∧ RepC W L Γ ρ rep rep' ∧
      L.E[Γ] ⊢ applyArgs tN.wkClosed (args'.take (4 + 1)) ≡
        .app (args'[3]'(by omega)) rep' : T_sat := by
  simp only [denoteCoord, Option.map_eq_some_iff] at hdenN
  obtain ⟨HI, hHI, rfl⟩ := hdenN
  cases lvN with
  | nil => simp [Metalean.Checker.Value.quotHeadSpec] at hHI
  | cons u rest =>
    cases rest with
    | cons _ _ => simp [Metalean.Checker.Value.quotHeadSpec] at hHI
    | nil =>
      simp only [Metalean.Checker.Value.quotHeadSpec, Option.some.injEq] at hHI
      rcases hHI with rfl
      let xs : Fin 5 → Expr L.ζ L.ps.length m := fun j => args'[j.val]'(by omega)
      let HI0 : HeadSpec L.ζ L.ps.length :=
        { arity := 5
          tele :=
            ((((Tele.nil.snoc (Expr.sort u)).snoc
              (Quot.relType (Expr.var ⟨0, by decide⟩))).snoc
              ((Expr.quot η u (Expr.var ⟨0, by decide⟩) (Expr.var ⟨1, by decide⟩)).forallE
                (Expr.sort .zero))).snoc
              ((Expr.var ⟨0, by decide⟩).forallE
                ((Expr.var ⟨2, by decide⟩).app
                  (Expr.quotMk η u (Expr.var ⟨0, by decide⟩) (Expr.var ⟨1, by decide⟩)
                    (Expr.var ⟨3, by decide⟩))))).snoc
              (Expr.quot η u (Expr.var ⟨0, by decide⟩) (Expr.var ⟨1, by decide⟩))
          body := Expr.quotInd η u (Expr.var ⟨0, by decide⟩) (Expr.var ⟨1, by decide⟩)
            (Expr.var ⟨2, by decide⟩) (Expr.var ⟨3, by decide⟩) (Expr.var ⟨4, by decide⟩)
          ret := (Expr.var ⟨2, by decide⟩).app (Expr.var ⟨4, by decide⟩) }
      have happs : applyArgs HI0.term.wkClosed (args'.take 5) =
          HI0.term.wkClosed.apps xs := by
        have hlen5 : (args'.take 5).length = 5 := by simp; omega
        rw [applyArgs_eq_apps _ _ hlen5]
        congr 1; funext j; simp [xs]
      have hSatTy' : L.E[Γ] ⊢ HI0.term.wkClosed.apps xs : T_sat := by
        rw [← happs]; exact hSatTy
      have hbetaI := HeadSpec.term_saturate_defeq HI0 L.hE hΓ hSatTy'
      have hbodyI : HI0.body.subst xs =
          .quotInd η u (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩)
            (xs ⟨3, by decide⟩) (xs ⟨4, by decide⟩) := rfl
      rw [hbodyI] at hbetaI
      obtain ⟨α₁, r₁, β₁, f₁, maj₁, hα, hr, hβ', hf', hmaj', hresI, _⟩ :=
        Defeq.quotInd_prem hbetaI.right
      have hm0Rep : RepC W L Γ ρ m0 (xs ⟨4, by decide⟩) := by
        have h4 := hargsRep 4 hmajLt
        have hm04 : args[4]'hmajLt = m0 := hm0Eq
        simpa [xs, hm04] using h4
      obtain ⟨hmkB, mk', hmkRep, hm0_mk⟩ :=
        ihWhnf.2 L hLw dep Γ ρ (xs ⟨4, by decide⟩) hΓ hρ hloc hm0B hm0Rep
          ⟨_, hmaj'.right⟩
      have hm0_mk' := hm0_mk _ hmaj'.right
      obtain ⟨uq, ys, hmajChain, hrepRep⟩ := quotMk_major hL hΓ hclsMc hmkRep hm0_mk'
      have hlhsEq : L.E[Γ] ⊢
          .quotInd η u (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩)
            (xs ⟨3, by decide⟩) (xs ⟨4, by decide⟩) ≡
          .quotInd η u (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩)
            (xs ⟨3, by decide⟩)
            (.quotMk η uq (ys ⟨0, by decide⟩) (ys ⟨1, by decide⟩) (ys ⟨2, by decide⟩)) :
          T_sat := by
        have h1 := Defeq.quotIndDF hα hr hβ' hf' hmaj' hresI
        have hres2 : L.E[Γ] ⊢ .app β₁ maj₁ ≡
            .app (xs ⟨2, by decide⟩)
              (.quotMk η uq (ys ⟨0, by decide⟩) (ys ⟨1, by decide⟩) (ys ⟨2, by decide⟩)) : .prop := by
          have ⟨⟨_, hDom⟩, ⟨uCod, hCod⟩⟩ := Defeq.forallE_inv hβ'.regular.choose_spec
          have hCodInst : L.E[Γ] ⊢ Expr.prop.inst maj₁ ≡
              Expr.prop.inst (.quotMk η uq (ys ⟨0, by decide⟩) (ys ⟨1, by decide⟩) (ys ⟨2, by decide⟩)) :
              .sort uCod := by
            simpa [Expr.prop, Expr.inst] using hCod.substitution (SubstWF.inst hΓ hmaj'.left)
          exact Defeq.appDF hDom hCod hβ' (hmaj'.trans hmajChain) hCodInst
        have h2 := Defeq.quotIndDF hα hr hβ' hf' (hmaj'.trans hmajChain) hres2
        exact Defeq.retype L.hE hΓ (h1.symm.trans h2) hbetaI.right
      have hiota := WHRed.quotIndIota_defeq L.hE hΓ hlhsEq.right
      have hrepB : rep.Below dep := by
        cases hmkB with | neutral _ h => exact h rep (by simp)
      refine ⟨ys ⟨2, by decide⟩, hrepB, hrepRep, ?_⟩
      rw [← happs] at hbetaI
      exact (hbetaI.trans hlhsEq).trans hiota

theorem sound_stepQuot {W : World} {g : GenContextC} {Δ : Ctx}
    {n mc : Std.U32} {us mus : List Lvl} {c : nbe.Class} {args : List CVal}
    {m0 x0 x1 rep f r1 r : CVal}
    (hcKind : c = .QuotLift ∨ c = .QuotInd)
    (hclsN : W.ClassIs n c)
    (hmaj : args[quotMajor c]? = some m0)
    (ihWhnf : SoundnessMotive W g Δ (.whnf m0 (.neutral (.const mc mus .QuotMk) ([x0, x1, rep]))))
    (hfGet : args[3]? = some f)
    (ihApp : SoundnessMotive W g Δ (.apply f rep r1))
    (ihSpine : SoundnessMotive W g Δ (.applySpine r1 (args.drop (quotMajor c + 1)) r))
    (hclsMc : W.ClassIs mc .QuotMk) :
    SoundnessMotive W g Δ (.step (.neutral (.const n us c) args) r) := by
  have hm0Mem : m0 ∈ args := List.mem_of_getElem? hmaj
  have hfMem : f ∈ args := List.mem_of_getElem? hfGet
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf m0 (.neutral (.const mc mus .QuotMk) ([x0, x1, rep]))) x →
      Form.inputNames W Δ (.step (.neutral (.const n us c) args) r) x := by
    intro x hx; rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.neuSpine hm0Mem hx)
  have hfoot_app : ∀ x, Form.inputNames W Δ (.apply f rep r1) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us c) args) r)) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.neuSpine hfMem hx))
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x (.neuSpine (by simp) hx))
  have hfoot_sp : ∀ x, Form.inputNames W Δ (.applySpine r1 (args.drop (quotMajor c + 1)) r) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us c) args) r)) x := by
    intro x hx; rcases hx with hx | hx | ⟨v, hv, hvn⟩
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_app (ihApp.1 x hx)
    · exact .ofKey (.inr (.neuSpine (List.mem_of_mem_drop hv) hvn))
  refine ⟨fun x hx => cFootprint_bind hfoot_sp (ihSpine.1 x hx), ?_⟩
  intro L hL dep m Γ ρ e' hΓ hρ hloc hneuB hneuRep ⟨T₀, he'Ty⟩
  have hLw := hL.of_sub hfoot_w
  have hLapp := hL.mono hfoot_app
  have hLsp := hL.mono hfoot_sp
  have hargsB : ∀ a ∈ args, a.Below dep := by cases hneuB with | neutral _ h => exact h
  cases hneuRep with
  | @neutral _ _ h' args' hhRep hlenArgs hargsRep =>
    cases hhRep with
    | @const _ _ _ occN rcN lvN tN hresN hcoN _ hdenN =>
      obtain ⟨dN, qN, hdeclN, hkindN, hql, hqi, _⟩ := classIs_quot_kind hclsN (by rcases hcKind with rfl | rfl <;> simp)
      obtain ⟨rcN', _, _, _, hcoN', _, _, _, _, _, _, _, _, hquotN⟩ := hL.declSound n dN occN hdeclN hresN
      rw [hcoN] at hcoN'; cases hcoN'
      obtain ⟨η, _, _, hrcLift, hrcInd⟩ := hquotN qN hkindN
      have hmajLt : quotMajor c < args.length := (List.getElem?_eq_some_iff.mp hmaj).1
      have hm0Eq : args[quotMajor c]'hmajLt = m0 := (List.getElem?_eq_some_iff.mp hmaj).2
      have hfLt : 3 < args.length := (List.getElem?_eq_some_iff.mp hfGet).1
      have hfEq : args[3]'hfLt = f := (List.getElem?_eq_some_iff.mp hfGet).2
      have hsplit : args' = args'.take (quotMajor c + 1) ++ args'.drop (quotMajor c + 1) :=
        (List.take_append_drop (quotMajor c + 1) args').symm
      have he'Split : L.E[Γ] ⊢ applyArgs (applyArgs tN.wkClosed (args'.take (quotMajor c + 1)))
          (args'.drop (quotMajor c + 1)) : T₀ := by
        rwa [← applyArgs_append, ← hsplit]
      obtain ⟨⟨T_sat, hSatTy⟩, _⟩ := applyArgs_typed_parts he'Split
      -- Prove `L.E[Γ] ⊢ applyArgs tN.wkClosed (args'.take (quotMajor c + 1)) ≡ .app f' rep' : T_sat`
      -- and obtain `rep'`, `RepC rep rep'`, `rep.Below dep` in both `.QuotLift` and `.QuotInd` arms!
      have hredex : ∃ (rep' : Expr L.ζ L.ps.length m),
          rep.Below dep ∧ RepC W L Γ ρ rep rep' ∧
          L.E[Γ] ⊢ applyArgs tN.wkClosed (args'.take (quotMajor c + 1)) ≡
            .app (args'[3]'(by omega)) rep' : T_sat := by
        rcases hcKind with rfl | rfl
        · -- `c = .QuotLift` (`quotMajor = 5`, arity = 6)
          rcases hrcLift (hql rfl) with rfl
          simp only [denoteCoord, Option.map_eq_some_iff] at hdenN
          obtain ⟨HL, hHL, rfl⟩ := hdenN
          cases lvN with
          | nil => simp [Metalean.Checker.Value.quotHeadSpec] at hHL
          | cons u rest =>
            cases rest with
            | nil => simp [Metalean.Checker.Value.quotHeadSpec] at hHL
            | cons v rest2 =>
              cases rest2 with
              | cons _ _ => simp [Metalean.Checker.Value.quotHeadSpec] at hHL
              | nil =>
                simp only [Metalean.Checker.Value.quotHeadSpec, Option.some.injEq] at hHL
                rcases hHL with rfl
                let xs : Fin 6 → Expr L.ζ L.ps.length m := fun j => args'[j.val]'(by simp [quotMajor] at hmajLt; omega)
                let HL0 : HeadSpec L.ζ L.ps.length :=
                  { arity := 6
                    tele :=
                      (((((Tele.nil.snoc (Expr.sort u)).snoc
                        (Quot.relType (Expr.var ⟨0, by decide⟩))).snoc
                        (Expr.sort v)).snoc
                        ((Expr.var ⟨0, by decide⟩).forallE (Expr.var ⟨2, by decide⟩))).snoc
                        (Quot.compatType (L.E.get η).eqHead v
                          (Expr.var ⟨0, by decide⟩) (Expr.var ⟨1, by decide⟩)
                          (Expr.var ⟨2, by decide⟩) (Expr.var ⟨3, by decide⟩))).snoc
                        (Expr.quot η u (Expr.var ⟨0, by decide⟩) (Expr.var ⟨1, by decide⟩))
                    body := Expr.quotLift η u v (Expr.var ⟨0, by decide⟩) (Expr.var ⟨1, by decide⟩)
                      (Expr.var ⟨2, by decide⟩) (Expr.var ⟨3, by decide⟩)
                      (Expr.var ⟨4, by decide⟩) (Expr.var ⟨5, by decide⟩)
                    ret := Expr.var ⟨2, by decide⟩ }
                have happs : applyArgs HL0.term.wkClosed (args'.take 6) =
                    HL0.term.wkClosed.apps xs := by
                  have hlen6 : (args'.take 6).length = 6 := by simp [quotMajor] at hmajLt; simp; omega
                  rw [applyArgs_eq_apps _ _ hlen6]
                  congr 1; funext j; simp [xs]
                have hSatTy' : L.E[Γ] ⊢ HL0.term.wkClosed.apps xs : T_sat := by
                  rw [← happs]; exact hSatTy
                have hbetaL := HeadSpec.term_saturate_defeq HL0 L.hE hΓ hSatTy'
                have hbodyL : HL0.body.subst xs =
                    .quotLift η u v (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩)
                      (xs ⟨3, by decide⟩) (xs ⟨4, by decide⟩) (xs ⟨5, by decide⟩) := rfl
                rw [hbodyL] at hbetaL
                obtain ⟨α₁, r₁, β₁, f₁, h₁, maj₁, hα, hr, hβ', hf', hh', hmaj', _⟩ :=
                  Defeq.quotLift_prem hbetaL.right
                have hm0Rep : RepC W L Γ ρ m0 (xs ⟨5, by decide⟩) := by
                  have h5 := hargsRep 5 (by simpa [quotMajor] using hmajLt)
                  have hm05 : args[5]'(by simpa [quotMajor] using hmajLt) = m0 := hm0Eq
                  simpa [xs, hm05] using h5
                obtain ⟨hmkB, mk', hmkRep, hm0_mk⟩ :=
                  ihWhnf.2 L hLw dep Γ ρ (xs ⟨5, by decide⟩) hΓ hρ hloc (hargsB m0 hm0Mem) hm0Rep
                    ⟨_, hmaj'.right⟩
                have hm0_mk' := hm0_mk _ hmaj'.right
                obtain ⟨uq, ys, hmajChain, hrepRep⟩ := quotMk_major hL hΓ hclsMc hmkRep hm0_mk'
                have hlhsEq : L.E[Γ] ⊢
                    .quotLift η u v (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩)
                      (xs ⟨3, by decide⟩) (xs ⟨4, by decide⟩) (xs ⟨5, by decide⟩) ≡
                    .quotLift η u v (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩)
                      (xs ⟨3, by decide⟩) (xs ⟨4, by decide⟩)
                      (.quotMk η uq (ys ⟨0, by decide⟩) (ys ⟨1, by decide⟩) (ys ⟨2, by decide⟩)) :
                    T_sat := by
                  have h1 := Defeq.quotLiftDF hα hr hβ' hf' hh' hmaj'
                  have h2 := Defeq.quotLiftDF hα hr hβ' hf' hh' (hmaj'.trans hmajChain)
                  exact Defeq.retype L.hE hΓ (h1.symm.trans h2) hbetaL.right
                have hiota := WHRed.quotIota_defeq L.hE hΓ hlhsEq.right
                have hrepB : rep.Below dep := by
                  cases hmkB with | neutral _ h => exact h rep (by simp)
                refine ⟨ys ⟨2, by decide⟩, hrepB, hrepRep, ?_⟩
                rw [show quotMajor .QuotLift + 1 = 6 from rfl, happs]
                exact (hbetaL.trans hlhsEq).trans hiota
        · -- `c = .QuotInd` (`quotMajor = 4`, arity = 5)
          rcases hrcInd (hqi rfl) with rfl
          exact quotInd_redex hL hΓ hρ hloc hclsMc ihWhnf hLw (hargsB m0 hm0Mem)
            hlenArgs hargsRep hmajLt hm0Eq hdenN hSatTy
      obtain ⟨rep', hrepB, hrepRep, hsatEq⟩ := hredex
      have hfRep : RepC W L Γ ρ f (args'[3]'(by omega)) := by
        have := hargsRep 3 hfLt
        simpa [hfEq] using this
      obtain ⟨hr1B, r1', hr1Rep, happEq⟩ :=
        ihApp.2 L hLapp dep Γ ρ (args'[3]'(by omega)) rep' hΓ hρ hloc (hargsB f hfMem) hrepB
          hfRep hrepRep ⟨T_sat, hsatEq.right⟩
      have hheadEq : L.E[Γ] ⊢ applyArgs tN.wkClosed (args'.take (quotMajor c + 1)) ≡ r1' : T_sat :=
        hsatEq.trans (happEq T_sat hsatEq.right)
      have hdropRep : List.Forall₂ (RepC W L Γ ρ) (args.drop (quotMajor c + 1)) (args'.drop (quotMajor c + 1)) := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [hlenArgs], fun j hj1 _ => ?_⟩
        simp only [List.get_eq_getElem, List.getElem_drop]
        exact hargsRep (quotMajor c + 1 + j) (by simp at hj1; omega)
      have hspineHead := Defeq.applyArgs_head_congr L.hE hΓ hheadEq he'Split
      obtain ⟨hrB, r', hrRep, hspEq⟩ :=
        ihSpine.2 L hLsp dep Γ ρ r1' (args'.drop (quotMajor c + 1)) hΓ hρ hloc hr1B
          (fun a ha => hargsB a (List.mem_of_mem_drop ha)) hr1Rep hdropRep ⟨T₀, hspineHead.right⟩
      refine ⟨hrB, r', hrRep, fun T hT => ?_⟩
      have hTsplit : L.E[Γ] ⊢ applyArgs (applyArgs tN.wkClosed (args'.take (quotMajor c + 1)))
          (args'.drop (quotMajor c + 1)) : T := by
        rwa [← applyArgs_append, ← hsplit]
      have hsh := Defeq.applyArgs_head_congr L.hE hΓ hheadEq hTsplit
      have hfull := hsh.trans (hspEq T hsh.right)
      rwa [← applyArgs_append, ← hsplit] at hfull

/-! ### 4. `stepIota` (`MotiveStep`) -/

private theorem typeEq_defeq_at_iq {ζ : Sigs} {E : Env ζ} {ℓ m : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 m} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {A B : Expr ζ ℓ m} {u : Level ℓ}
    (h : E[Γ] ⊢ A ≡ B typ) (hA : E[Γ] ⊢ A : .sort u) :
    E[Γ] ⊢ A ≡ B : .sort u := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h1 =>
    obtain ⟨u', h1'⟩ := h1
    have hu : u' = u := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ h1'.left hA)
    exact hu ▸ h1'
  | trans _ _ ih1 ih2 =>
    have h1 := ih1 hA
    exact h1.trans (ih2 h1.right)

private theorem lam_wkClosed_apps_substWF_aux_iq {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (Δ : Metalean.Ctx ζ ℓ 0 (0 + k)) (body : Expr ζ ℓ (0 + k))
    (xs : Fin k → Expr ζ ℓ n) {T : Expr ζ ℓ n}
    (h : E[Γ] ⊢ ((Δ.lam body).wkClosed (n := n)).apps xs : T) :
    E[Γ] ⊢ (fun v : Fin (0 + k) => xs ⟨v.val, by omega⟩) ⊣ Δ := by
  induction Δ using Tele.addInduction generalizing T with
  | nil => intro v; exact v.elim0
  | snoc k' Δ' t ih =>
    change E[Γ] ⊢ ((Metalean.Ctx.lam (.lam t body) Δ').wkClosed (n := n)).apps xs : T at h
    rw [Expr.apps_last] at h
    obtain ⟨A, B, hf, harg, _⟩ := Defeq.app_inv h
    let xsInit : Fin k' → Expr ζ ℓ n := fun j => xs j.castSucc
    have hwfInit : E[Γ] ⊢ (fun v : Fin (0 + k') => xsInit ⟨v.val, by omega⟩) ⊣ Δ' :=
      ih (.lam t body) xsInit hf
    have hbeta := Metalean.Checker.Value.Ctx.lam_wkClosed_apps_beta Δ' (.lam t body)
      (fun v : Fin (0 + k') => xsInit ⟨v.val, by omega⟩) hE hΓ (by
        have hEq : ((Metalean.Ctx.lam (.lam t body) Δ').wkClosed (n := n)).apps
              (fun v : Fin (0 + k') => xsInit ⟨v.val, by omega⟩) =
            ((Metalean.Ctx.lam (.lam t body) Δ').wkClosed (n := n)).apps xsInit := by
          have : ∀ {a b : Nat} (heq : a = b) (f : Expr ζ ℓ n) (g : Fin b → Expr ζ ℓ n),
              f.apps (fun v : Fin a => g ⟨v.val, heq ▸ v.isLt⟩) = f.apps g := by
            rintro _ _ rfl _ _; rfl
          exact this (Nat.zero_add k') _ xsInit
        rwa [hEq])
    simp only [Expr.subst_lam] at hbeta
    obtain ⟨_, _, hPiEq⟩ := Defeq.lam_inv hbeta.right hΓ
    have hDomEq : E[Γ] ⊢ A ≡ t.subst (fun v : Fin (0 + k') => xsInit ⟨v.val, by omega⟩) typ :=
      (TypeEq.forallE_inj hE hΓ hPiEq).1
    have harg' : E[Γ] ⊢ xs (Fin.last k') :
        t.subst (fun v : Fin (0 + k') => xsInit ⟨v.val, by omega⟩) :=
      hDomEq.conv harg
    have hext := SubstEq.extend harg' hwfInit
    have hfunEq : Subst.extend (fun v : Fin (0 + k') => xsInit ⟨v.val, by omega⟩) (xs (Fin.last k')) =
        (fun v : Fin (0 + (k' + 1)) => xs ⟨v.val, by omega⟩) := by
      funext v
      cases v using Fin.lastCases with
      | last => simp [Subst.extend_last]; rfl
      | cast w => simp [Subst.extend_castSucc, xsInit]
    rwa [hfunEq] at hext

private theorem lam_wkClosed_apps_substWF_iq {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (Δ : Metalean.Ctx ζ ℓ 0 k) (body : Expr ζ ℓ k)
    (xs : Fin k → Expr ζ ℓ n) {T : Expr ζ ℓ n}
    (h : E[Γ] ⊢ ((Δ.lam body).wkClosed (n := n)).apps xs : T) :
    E[Γ] ⊢ xs ⊣ Δ := by
  have hgen : ∀ (m : Nat) (hm : m = 0 + k) (Δ : Metalean.Ctx ζ ℓ 0 m) (body : Expr ζ ℓ m)
      (h : E[Γ] ⊢ ((Δ.lam body).wkClosed (n := n)).apps xs : T),
      E[Γ] ⊢ (fun v : Fin m => xs ⟨v.val, by omega⟩) ⊣ Δ := by
    rintro _ rfl Δ body h
    exact lam_wkClosed_apps_substWF_aux_iq hE hΓ Δ body xs h
  simpa using hgen k (Nat.zero_add k).symm Δ body h

private theorem apps_args_congr_iq {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (f : Expr ζ ℓ n) (xs ys : Fin k → Expr ζ ℓ n) {T : Expr ζ ℓ n}
    (h : E[Γ] ⊢ f.apps xs : T)
    (hxy : ∀ j : Fin k, ∃ Tj, E[Γ] ⊢ xs j ≡ ys j : Tj) :
    E[Γ] ⊢ f.apps xs ≡ f.apps ys : T := by
  induction k generalizing T with
  | zero =>
    have hEq : xs = ys := funext fun v => v.elim0
    subst hEq; exact h
  | succ k' ih =>
    rw [Expr.apps_last] at h
    rw [Expr.apps_last (args := xs), Expr.apps_last (args := ys)]
    obtain ⟨A, B, hf, harg, hT⟩ := Defeq.app_inv h
    have hfEq := ih (fun j => xs j.castSucc) (fun j => ys j.castSucc) hf
      (fun j => hxy j.castSucc)
    obtain ⟨Tj, hlast⟩ := hxy (Fin.last k')
    have hlastA : E[Γ] ⊢ xs (Fin.last k') ≡ ys (Fin.last k') : A :=
      Defeq.retype hE hΓ hlast harg
    have ⟨⟨_, hDom⟩, ⟨_, hCod⟩⟩ := Defeq.forallE_inv hfEq.regular.choose_spec
    have hBinst := Defeq.substitution_congr (hΓ.snoc ⟨_, hDom⟩)
      (SubstEq.extend (by simpa [Expr.subst_id] using hlastA) (SubstWF.id hΓ)) hCod
    exact hT.symm.conv (Defeq.appDF hDom hCod hfEq hlastA hBinst)

private theorem substWF_append_prefix_iq {ζ : Sigs} {E : Env ζ} {ℓ n a b : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n}
    {Δ₁ : Metalean.Ctx ζ ℓ 0 a} {Δ₂ : Metalean.Ctx ζ ℓ a (a + b)}
    {σ : Subst ζ ℓ (a + b) n}
    (h : E[Γ] ⊢ σ ⊣ Δ₁ ++ Δ₂) :
    E[Γ] ⊢ (fun v : Fin a => σ ⟨v.val, by omega⟩) ⊣ Δ₁ := by
  induction Δ₂ using Tele.addInduction with
  | nil => exact h
  | snoc k' Δ₂' t ih =>
    exact ih (σ := fun v : Fin (a + k') => σ v.castSucc) (by
      have h1 := SubstEq.wk_comp h
      have hEq : Subst.wk.comp σ = fun v : Fin (a + k') => σ v.castSucc := funext fun _ => rfl
      exact hEq ▸ h1)

private theorem subst_closed_elim0_iq {ζ : Sigs} {ℓ m : Nat} (e : Expr ζ ℓ 0) :
    e.subst (Fin.elim0 : Subst ζ ℓ 0 m) = e.wkClosed := by
  induction m with
  | zero =>
    have hfun : (Fin.elim0 : Subst ζ ℓ 0 0) = Subst.id := funext fun x => Fin.elim0 x
    rw [hfun, Expr.subst_id]; rfl
  | succ m ih =>
    rw [Expr.wkClosed, ← ih, Expr.wk, Expr.wkFrom, Expr.subst_rename]
    congr 1; funext v; exact Fin.elim0 v

private theorem ctx_substN_instL_iq {ζ : Sigs} {ℓ₁ ℓ₂ a b k : Nat}
    (ls : Param ℓ₁ → Level ℓ₂) (σ : Subst ζ ℓ₁ a b)
    (Δ : Metalean.Ctx ζ ℓ₁ a (a + k)) :
    (Metalean.Ctx.substN σ k Δ){ls} =
      Metalean.Ctx.substN (fun v => (σ v){ls}) k (Δ{ls}) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k' Δ' t ih =>
    simp only [Metalean.Ctx.substN, InstLevel.inst, Ctx.instL, Tele.map] at ih ⊢
    congr 1
    change (t.subst (σ.liftN k')){ls} = _
    rw [Expr.instL_subst]
    congr 1; funext v
    have hlift : ∀ j : Nat, (fun w : Var (a + j) => (σ.liftN j w){ls}) =
        Subst.liftN (fun v => (σ v){ls}) j := by
      intro j
      induction j with
      | zero => rfl
      | succ j' ihj =>
        funext w
        cases w using Fin.lastCases with
        | last => simp [Subst.liftN, Subst.lift_last]
        | cast u =>
          change ((σ.liftN j').lift u.castSucc){ls} = (Subst.liftN (fun v => (σ v){ls}) j').lift u.castSucc
          rw [Subst.lift_castSucc, Subst.lift_castSucc, Expr.instL_wk, ← ihj]
    exact congrFun (hlift k') v

private theorem subst_append_of_ctx_substN_iq {ζ : Sigs} {E : Env ζ} {ℓ m a b k : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 m}
    {Δ₁ : Metalean.Ctx ζ ℓ 0 b} {Φ : Metalean.Ctx ζ ℓ a (a + k)}
    {psVar : Subst ζ ℓ a b}
    {xsPre : Fin b → Expr ζ ℓ m} {fs : Fin k → Expr ζ ℓ m}
    (hpre : E[Γ] ⊢ xsPre ⊣ Δ₁)
    (hfs : ∀ j : Fin k, E[Γ] ⊢ fs j :
      (Metalean.Ctx.entry (p := a + j.val) Φ (Nat.le_add_right a j.val) (Nat.add_lt_add_left j.isLt a)).subst
        (Fin.append (fun p => (psVar p).subst xsPre) (fun q : Fin j.val => fs ⟨q.val, by omega⟩))) :
    E[Γ] ⊢ Fin.append xsPre fs ⊣ Δ₁ ++ Metalean.Ctx.substN psVar k Φ := by
  induction Φ using Tele.addInduction with
  | nil =>
    have hEq : Fin.append xsPre fs = xsPre := funext fun v => by
      change Fin.append xsPre fs (Fin.castAdd 0 v) = xsPre v
      exact Fin.append_left xsPre fs v
    rw [hEq]; exact hpre
  | snoc k' Φ' t ih =>
    let fsInit : Fin k' → Expr ζ ℓ m := fun j => fs j.castSucc
    have hInit : E[Γ] ⊢ Fin.append xsPre fsInit ⊣ Δ₁ ++ Metalean.Ctx.substN psVar k' Φ' := by
      refine ih (fs := fsInit) fun j => ?_
      have hj := hfs j.castSucc
      have hent : Metalean.Ctx.entry (p := a + j.val) (Φ'.snoc t) (Nat.le_add_right a j.val)
            (Nat.add_lt_add_left j.castSucc.isLt a) =
          Metalean.Ctx.entry (p := a + j.val) Φ' (Nat.le_add_right a j.val) (Nat.add_lt_add_left j.isLt a) := by
        simp [Metalean.Ctx.entry, Nat.ne_of_lt j.isLt]
      simpa [hent, fsInit] using hj
    have hLastRaw := hfs (Fin.last k')
    have hentLast : Metalean.Ctx.entry (p := a + k') (Φ'.snoc t) (Nat.le_add_right a k')
          (Nat.add_lt_add_left (Fin.last k').isLt a) = t := by
      simp [Metalean.Ctx.entry]
    rw [hentLast] at hLastRaw
    have hsubEq : (t.subst (psVar.liftN k')).subst (Fin.append xsPre fsInit) =
        t.subst (Fin.append (fun p => (psVar p).subst xsPre) (fun q : Fin k' => fs ⟨q.val, by omega⟩)) := by
      rw [Expr.subst_subst]
      congr 1; funext v
      cases v using Fin.addCases with
      | left p =>
        simp only [Subst.comp, Fin.append_left]
        have hlv : ∀ j : Nat, psVar.liftN j (Fin.castAdd j p) = (psVar p).wkN j := by
          intro j
          induction j with
          | zero => simp [Subst.liftN, Expr.wkN]
          | succ k'' ihk =>
            change (psVar.liftN k'').lift (Fin.castSucc (Fin.castAdd k'' p)) = ((psVar p).wkN k'').wk
            rw [Subst.lift_castSucc, ihk]
        rw [hlv k', Expr.wkN_subst_append]
      | right q =>
        simp only [Subst.comp, Fin.append_right]
        rw [Subst.liftN_var, Expr.subst_var, Fin.append_right]
        rfl
    have hLast : E[Γ] ⊢ fs (Fin.last k') : (t.subst (psVar.liftN k')).subst (Fin.append xsPre fsInit) := by
      rwa [hsubEq]
    have hext := SubstEq.extend hLast hInit
    have hfunEq : Subst.extend (Fin.append xsPre fsInit) (fs (Fin.last k')) = Fin.append xsPre fs := by
      funext v
      cases v using Fin.lastCases with
      | last =>
        have h1 : Fin.last (b + k') = Fin.natAdd b (Fin.last k') := Fin.ext rfl
        rw [h1, Fin.append_right]; exact Subst.extend_last _ _
      | cast w =>
        rw [Subst.extend_castSucc]
        cases w using Fin.addCases with
        | left p =>
          have h1 : (Fin.castAdd k' p).castSucc = Fin.castAdd (k' + 1) p := Fin.ext rfl
          rw [h1, Fin.append_left, Fin.append_left]
        | right q =>
          have h1 : (Fin.natAdd b q).castSucc = Fin.natAdd b q.castSucc := Fin.ext rfl
          rw [h1, Fin.append_right, Fin.append_right]
    rwa [hfunEq] at hext

private theorem substWF_entry_iq {ζ : Sigs} {E : Env ζ} {ℓ m a k : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 m}
    {Δ₁ : Metalean.Ctx ζ ℓ 0 a} {Δ₂ : Metalean.Ctx ζ ℓ a (a + k)}
    {ps : Fin a → Expr ζ ℓ m} {fs : Fin k → Expr ζ ℓ m}
    (h : E[Γ] ⊢ Fin.append ps fs ⊣ Δ₁ ++ Δ₂) (j : Fin k) :
    E[Γ] ⊢ fs j :
      (Metalean.Ctx.entry (p := a + j.val) Δ₂ (Nat.le_add_right a j.val) (Nat.add_lt_add_left j.isLt a)).subst
        (Fin.append ps (fun q : Fin j.val => fs ⟨q.val, by omega⟩)) := by
  have hv := h ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩
  have hval : Fin.append ps fs ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ = fs j := by
    have h1 : (⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + k)) = Fin.natAdd a j := rfl
    rw [h1, Fin.append_right]
  rw [hval] at hv
  rw [Metalean.Ctx.get_eq_entry_rename (Δ₁ ++ Δ₂) ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩
        (a + j.val) (Nat.add_lt_add_left j.isLt a) rfl,
      Metalean.Ctx.entry_append_right Δ₁ Δ₂ (Nat.zero_le _) (Nat.le_add_right a j.val)
        (Nat.add_lt_add_left j.isLt a),
      Expr.rename_subst] at hv
  have hsubEq : Subst.precomp (Fin.append ps fs)
        (fun slot : Var (a + j.val) => slot.castLE (Nat.add_le_add_left (Nat.le_of_lt j.isLt) a)) =
      Fin.append ps (fun q : Fin j.val => fs ⟨q.val, by omega⟩) := by
    funext w
    cases w using Fin.addCases with
    | left p =>
      simp only [Subst.precomp, Fin.append_left]
      have h1 : (Fin.castAdd j.val p).castLE (Nat.add_le_add_left (Nat.le_of_lt j.isLt) a) =
          Fin.castAdd k p := Fin.ext rfl
      rw [h1, Fin.append_left]
    | right q =>
      simp only [Subst.precomp, Fin.append_right]
      have h1 : (Fin.natAdd a q).castLE (Nat.add_le_add_left (Nat.le_of_lt j.isLt) a) =
          Fin.natAdd a ⟨q.val, by omega⟩ := Fin.ext rfl
      rw [h1, Fin.append_right]
  rwa [hsubEq] at hv

private theorem castEnd_entry_iq {ζ : Sigs} {ℓ a b c : Nat} (heq : b = c)
    (Δ : Metalean.Ctx ζ ℓ a b) (p : Nat) (h1 : a ≤ p) (h2 : p < c) :
    Metalean.Ctx.entry (p := p) (Δ.castEnd heq) h1 h2 =
      Metalean.Ctx.entry (p := p) Δ h1 (heq ▸ h2) := by
  subst heq; rfl

private theorem iota_ruleData_inl {L : LogicalWorld} {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    (hΓ : L.E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {s : Fin ι.nsorts} {c_rule : Fin (ι.allNctors (.inl s))}
    {nlev : Nat} {ls₀ : Fin ι.nlevels → Level nlev} {l₀ : Level nlev}
    {lsFun_d : Fin nlev → Level L.ps.length}
    {dec : IndBlockDecor L.E η}
    {xs_pre : Fin ι.casesEnd → Expr L.ζ L.ps.length m}
    {is_rec : Fin (ι.allNindices (.inl s)) → Expr L.ζ L.ps.length m}
    {maj_rec : Expr L.ζ L.ps.length m}
    {cargs' : List (Expr L.ζ L.ps.length m)}
    {cparams fields : Nat}
    {lsC : Fin ι.nlevels → Level L.ps.length}
    (hcnp : cparams = ι.nparams)
    (harityC : ι.allCtorArity (.inl s) c_rule = fields)
    (hcargsLen : cargs'.length = cparams + fields)
    (hpreWF : L.E[Γ] ⊢ xs_pre ⊣
      ((L.E.get η).block.params{ls₀} ++
        L.E.primaryMotiveBinders η ls₀ l₀ ++
        L.E.auxMotiveBinders η ls₀ l₀ ++
        Leap.EndStatement.publicPrimaryCaseBinders L.E η ls₀ dec ++
        Leap.EndStatement.publicAuxCaseBinders L.E η ls₀ dec){lsFun_d})
    (hmaj_ctor : L.E[Γ] ⊢ maj_rec ≡
      applyArgs (Metalean.Checker.Value.ctorHeadSpec L.E η s c_rule lsC
        (dec.ctorPerm (.inl s) c_rule) ((dec.srcFields (.inl s) c_rule){lsC})).term.wkClosed cargs' :
      (L.E.get η).block.sortType η (.inl s) (ls₀{lsFun_d})
        (fun p => xs_pre ⟨p.val, by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩) is_rec) :
    let ps_rec : Fin ι.nparams → Expr L.ζ L.ps.length m :=
      fun p => xs_pre ⟨p.val, by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fields_c : Fin (ι.allCtorArity (.inl s) c_rule) → Expr L.ζ L.ps.length m :=
      fun j => cargs'[cparams + j.val]'(by have := j.isLt; omega)
    (L.E[Γ] ⊢ Fin.append xs_pre fields_c ⊣
      (Leap.EndStatement.publicRuleRedexCtx L.E η ls₀ l₀ dec (.inl s) c_rule){lsFun_d}) ∧
    (∀ i : Fin (ι.allNindices (.inl s)), ∃ Ti,
      L.E[Γ] ⊢ L.E.allTargetIndex η (ls₀{lsFun_d}) ps_rec (.inl s) c_rule
        (fun f => fields_c ((dec.ctorPerm (.inl s) c_rule).toLean
          ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩)) i ≡ is_rec i : Ti) ∧
    (L.E[Γ] ⊢
      .ctor η s c_rule (ls₀{lsFun_d}) ps_rec
        (fun f => fields_c ((dec.ctorPerm (.inl s) c_rule).toLean
          ⟨f.val, by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩))
        (fun r => fields_c ((dec.ctorPerm (.inl s) c_rule).toLean
          ⟨ι.allCtorNfields (.inl s) c_rule + r.val, by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)) ≡
      maj_rec : (L.E.get η).block.sortType η (.inl s) (ls₀{lsFun_d}) ps_rec is_rec) := by
  intro ps_rec fields_c
  let prefixTele₀ : Metalean.Ctx L.ζ nlev 0 ι.casesEnd :=
    (L.E.get η).block.params{ls₀} ++
      L.E.primaryMotiveBinders η ls₀ l₀ ++
      L.E.auxMotiveBinders η ls₀ l₀ ++
      Leap.EndStatement.publicPrimaryCaseBinders L.E η ls₀ dec ++
      Leap.EndStatement.publicAuxCaseBinders L.E η ls₀ dec
  let psVar₀ : Fin ι.nparams → Expr L.ζ nlev ι.casesEnd :=
    fun p => .var ⟨p.val, by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let HC := Metalean.Checker.Value.ctorHeadSpec L.E η s c_rule lsC
    (dec.ctorPerm (.inl s) c_rule) ((dec.srcFields (.inl s) c_rule){lsC})
  have hcargsArity : cargs'.length = HC.arity := by
    change cargs'.length = ι.nparams + ι.allCtorArity (.inl s) c_rule
    omega
  let ps_c : Fin ι.nparams → Expr L.ζ L.ps.length m :=
    fun p => cargs'[p.val]'(by have := p.isLt; omega)
  have happsC : applyArgs HC.term.wkClosed cargs' =
      HC.term.wkClosed.apps (Fin.append ps_c fields_c) := by
    rw [applyArgs_eq_apps _ _ hcargsArity]
    congr 1; funext v
    cases v using Fin.addCases with
    | left p => simp [Fin.append_left, ps_c]
    | right j => simp [Fin.append_right, fields_c, hcnp]
  have hctorTy : L.E[Γ] ⊢ HC.term.wkClosed.apps (Fin.append ps_c fields_c) :
      .ind η s (ls₀{lsFun_d}) ps_rec is_rec := by
    rw [← happsC]; exact hmaj_ctor.right
  have hbetaC := HC.term_saturate_defeq L.hE hΓ hctorTy
  obtain ⟨ps₁, fds₁, _, hps1, _, _, hind12, hty1⟩ := Defeq.ctor_inv hbetaC.right
  have hindEq1 := (typeEq_defeq_at_iq L.hE hΓ hty1.symm hind12.left).symm.trans hind12
  obtain ⟨hlsEq, hpsEqInv, _⟩ := Defeq.ind_model_inv L.hE hΓ hindEq1
  rcases hlsEq.symm with rfl
  have hargsShift : ∀ v : Fin HC.arity, ∃ Tv,
      L.E[Γ] ⊢ Fin.append ps_c fields_c v ≡ Fin.append ps_rec fields_c v : Tv := by
    intro v
    cases v using Fin.addCases with
    | left p =>
      simp only [Fin.append_left]
      obtain ⟨Tp, hp⟩ := hpsEqInv p
      have hsubP : Expr.subst (Fin.append ps_c fields_c) (Expr.var ⟨p.val, by have := p.isLt; omega⟩) = ps_c p := by
        have h1 : (⟨p.val, by have := p.isLt; omega⟩ : Fin (ι.nparams + ι.allCtorArity (.inl s) c_rule)) =
            Fin.castAdd _ p := rfl
        rw [Expr.subst_var, h1, Fin.append_left]
      exact ⟨Tp, hsubP ▸ hp.symm⟩
    | right j =>
      simp only [Fin.append_right]
      have hwfC := lam_wkClosed_apps_substWF_iq L.hE hΓ _ _ (Fin.append ps_c fields_c) hctorTy
      exact ⟨_, substWF_entry_iq hwfC j⟩
  have hctorShift : L.E[Γ] ⊢ HC.term.wkClosed.apps (Fin.append ps_c fields_c) ≡
      HC.term.wkClosed.apps (Fin.append ps_rec fields_c) :
      .ind η s (ls₀{lsFun_d}) ps_rec is_rec :=
    apps_args_congr_iq L.hE hΓ HC.term.wkClosed _ _ hctorTy hargsShift
  have hwfTarget := lam_wkClosed_apps_substWF_iq L.hE hΓ _ _
    (Fin.append ps_rec fields_c) hctorShift.right
  have hbetaTarget := HC.term_saturate_defeq L.hE hΓ hctorShift.right
  have hbodyTarget : HC.body.subst (Fin.append ps_rec fields_c) =
      .ctor η s c_rule (ls₀{lsFun_d}) ps_rec
        (fun f => fields_c ((dec.ctorPerm (.inl s) c_rule).toLean
          ⟨f.val, by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩))
        (fun r => fields_c ((dec.ctorPerm (.inl s) c_rule).toLean
          ⟨ι.allCtorNfields (.inl s) c_rule + r.val, by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)) := by
    simp only [HC, Metalean.Checker.Value.ctorHeadSpec, Expr.subst_ctor]
    congr 1
    · funext p; exact Fin.append_left ps_rec fields_c p
    · funext f
      have h1 : (⟨ι.nparams + ((dec.ctorPerm (.inl s) c_rule).toLean (Fin.castAdd (ι.ctors s c_rule).nrecFields f)).val,
          by omega⟩ : Fin (ι.nparams + ι.allCtorArity (.inl s) c_rule)) =
          Fin.natAdd ι.nparams ((dec.ctorPerm (.inl s) c_rule).toLean (Fin.castAdd (ι.ctors s c_rule).nrecFields f)) := rfl
      erw [Expr.subst_var, h1, Fin.append_right]; rfl
    · funext r
      have h1 : (⟨ι.nparams + ((dec.ctorPerm (.inl s) c_rule).toLean (Fin.natAdd (ι.ctors s c_rule).nfields r)).val,
          by omega⟩ : Fin (ι.nparams + ι.allCtorArity (.inl s) c_rule)) =
          Fin.natAdd ι.nparams ((dec.ctorPerm (.inl s) c_rule).toLean (Fin.natAdd (ι.ctors s c_rule).nfields r)) := rfl
      erw [Expr.subst_var, h1, Fin.append_right]; rfl
  have hbetaTarget : L.E[Γ] ⊢ HC.term.wkClosed.apps (Fin.append ps_rec fields_c) ≡
      .ctor η s c_rule (ls₀{lsFun_d}) ps_rec
        (fun f => fields_c ((dec.ctorPerm (.inl s) c_rule).toLean
          ⟨f.val, by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩))
        (fun r => fields_c ((dec.ctorPerm (.inl s) c_rule).toLean
          ⟨ι.allCtorNfields (.inl s) c_rule + r.val, by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)) :
      .ind η s (ls₀{lsFun_d}) ps_rec is_rec := hbodyTarget ▸ hbetaTarget
  obtain ⟨ps₁', fds₁', _, _, _, _, hind12', hty1'⟩ := Defeq.ctor_inv hbetaTarget.right
  have hindEq2 := (typeEq_defeq_at_iq L.hE hΓ hty1'.symm hind12'.left).symm.trans hind12'
  obtain ⟨_, _, hisEq⟩ := Defeq.ind_model_inv L.hE hΓ hindEq2
  let psVarL : Fin ι.nparams → Expr L.ζ L.ps.length ι.casesEnd :=
    fun p => .var ⟨p.val, by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  refine ⟨?_, fun i => ?_, ?_⟩
  · have hctxEq : (Leap.EndStatement.publicRuleRedexCtx L.E η ls₀ l₀ dec (.inl s) c_rule){lsFun_d} =
        prefixTele₀{lsFun_d} ++
          Metalean.Ctx.substN psVarL (ι.allCtorArity (.inl s) c_rule)
            ((dec.srcFields (.inl s) c_rule){ls₀{lsFun_d}}) := by
      change (prefixTele₀ ++ Metalean.Ctx.substN psVar₀ (ι.allCtorArity (.inl s) c_rule)
        ((dec.srcFields (.inl s) c_rule){ls₀})){lsFun_d} = _
      rw [Ctx.instL_append, ctx_substN_instL_iq, Ctx.instL_instL]
      rfl
    rw [hctxEq]
    refine subst_append_of_ctx_substN_iq hpreWF fun j => ?_
    have hj := substWF_entry_iq hwfTarget j
    have hpsVarEq : (fun p : Fin ι.nparams => (psVarL p).subst xs_pre) = ps_rec := by
      funext p; simp [psVarL, Expr.subst_var, ps_rec]
    rwa [hpsVarEq]
  · obtain ⟨Ti, hi⟩ := hisEq i
    exact ⟨Ti, hi.symm⟩
  · have hchain : L.E[Γ] ⊢ maj_rec ≡ _ : .ind η s (ls₀{lsFun_d}) ps_rec is_rec :=
      (hmaj_ctor.trans (by rw [happsC]; exact hctorShift)).trans hbetaTarget
    exact hchain.symm

private theorem iota_ruleData_inr {L : LogicalWorld} {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    (hΓ : L.E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {a : Fin ι.nnested}
    {c_rule : Fin (ι.allNctors (.inr a))}
    {nlev : Nat} {ls₀ : Fin ι.nlevels → Level nlev} {l₀ : Level nlev}
    {lsFun_d : Fin nlev → Level L.ps.length}
    {dec : IndBlockDecor L.E η}
    {dec_aux : IndBlockDecor L.E ((L.E.get η).block.auxSorts a).head}
    {xs_pre : Fin ι.casesEnd → Expr L.ζ L.ps.length m}
    {is_rec : Fin (ι.allNindices (.inr a)) → Expr L.ζ L.ps.length m}
    {maj_rec : Expr L.ζ L.ps.length m}
    {cargs' : List (Expr L.ζ L.ps.length m)}
    {cparams fields : Nat}
    {lsC : Fin ((L.E.get η).block.auxSorts a).containerSig.nlevels → Level L.ps.length}
    (hcnp : cparams = ((L.E.get η).block.auxSorts a).containerSig.nparams)
    (harityC : ι.allCtorArity (.inr a) c_rule = fields)
    (hcargsLen : cargs'.length = cparams + fields)
    (hpermAux : ∀ j : Fin (ι.allCtorArity (.inr a) c_rule),
      ((dec.ctorPerm (.inr a) c_rule).toMeta j).val =
        ((dec_aux.ctorPerm (.inl ((L.E.get η).block.auxSorts a).sort)
          (c_rule.cast ((L.E.get η).block.auxSorts a).nctors_eq.symm)).toMeta
          ⟨j.val, (by
            have hj := j.isLt
            have h := ((L.E.get η).block.auxSorts a).ctorArity_eq c_rule
            dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at hj h ⊢
            omega)⟩).val)
    (hsrcAux : dec.srcFields (.inr a) c_rule =
      Tele.castEnd (by
        have h := ((L.E.get η).block.auxSorts a).ctorArity_eq c_rule
        dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at h ⊢; omega)
        (Metalean.Ctx.substN ((L.E.get η).block.auxParams η a Level.param Expr.var)
          (((L.E.get η).block.auxSorts a).containerSig.allCtorArity
            (.inl ((L.E.get η).block.auxSorts a).sort)
            (c_rule.cast ((L.E.get η).block.auxSorts a).nctors_eq.symm))
          ((dec_aux.srcFields (.inl ((L.E.get η).block.auxSorts a).sort)
            (c_rule.cast ((L.E.get η).block.auxSorts a).nctors_eq.symm)){(L.E.get η).block.auxLevels a Level.param})))
    (hpreWF : L.E[Γ] ⊢ xs_pre ⊣
      ((L.E.get η).block.params{ls₀} ++
        L.E.primaryMotiveBinders η ls₀ l₀ ++
        L.E.auxMotiveBinders η ls₀ l₀ ++
        Leap.EndStatement.publicPrimaryCaseBinders L.E η ls₀ dec ++
        Leap.EndStatement.publicAuxCaseBinders L.E η ls₀ dec){lsFun_d})
    (hmaj_ctor : L.E[Γ] ⊢ maj_rec ≡
      applyArgs (Metalean.Checker.Value.ctorHeadSpec L.E
        ((L.E.get η).block.auxSorts a).head ((L.E.get η).block.auxSorts a).sort
        (c_rule.cast ((L.E.get η).block.auxSorts a).nctors_eq.symm) lsC
        (dec_aux.ctorPerm (.inl ((L.E.get η).block.auxSorts a).sort)
          (c_rule.cast ((L.E.get η).block.auxSorts a).nctors_eq.symm))
        ((dec_aux.srcFields (.inl ((L.E.get η).block.auxSorts a).sort)
          (c_rule.cast ((L.E.get η).block.auxSorts a).nctors_eq.symm)){lsC})).term.wkClosed cargs' :
      (L.E.get η).block.sortType η (.inr a) (ls₀{lsFun_d})
        (fun p => xs_pre ⟨p.val, by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩) is_rec) :
    let I := (L.E.get η).block
    let aux := I.auxSorts a
    let h := aux.ctorArity_eq c_rule
    let ps_rec : Fin ι.nparams → Expr L.ζ L.ps.length m :=
      fun p => xs_pre ⟨p.val, by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fields_c : Fin (ι.allCtorArity (.inr a) c_rule) → Expr L.ζ L.ps.length m :=
      fun j => cargs'[cparams + j.val]'(by have := j.isLt; omega)
    (L.E[Γ] ⊢ Fin.append xs_pre fields_c ⊣
      (Leap.EndStatement.publicRuleRedexCtx L.E η ls₀ l₀ dec (.inr a) c_rule){lsFun_d}) ∧
    (∀ i : Fin (ι.allNindices (.inr a)), ∃ Ti,
      L.E[Γ] ⊢ L.E.allTargetIndex η (ls₀{lsFun_d}) ps_rec (.inr a) c_rule
        (fun f => fields_c ((dec.ctorPerm (.inr a) c_rule).toLean
          ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩)) i ≡ is_rec i : Ti) ∧
    (L.E[Γ] ⊢
      .ctor aux.head aux.sort (c_rule.cast aux.nctors_eq.symm)
        (I.auxLevels a (ls₀{lsFun_d})) (I.auxParams η a (ls₀{lsFun_d}) ps_rec)
        (fun f => fields_c ((dec.ctorPerm (.inr a) c_rule).toLean
          ⟨(f.cast h.1).val, by
            have hf := (f.cast h.1).isLt
            dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at hf ⊢; omega⟩))
        (fun r => fields_c ((dec.ctorPerm (.inr a) c_rule).toLean
          ⟨ι.allCtorNfields (.inr a) c_rule + (r.cast h.2).val, by
            have hr := (r.cast h.2).isLt
            dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at hr ⊢; omega⟩)) ≡
      maj_rec : (L.E.get η).block.sortType η (.inr a) (ls₀{lsFun_d}) ps_rec is_rec) := by
  intro I aux h_arity ps_rec fields_c
  let prefixTele₀ : Metalean.Ctx L.ζ nlev 0 ι.casesEnd :=
    (L.E.get η).block.params{ls₀} ++
      L.E.primaryMotiveBinders η ls₀ l₀ ++
      L.E.auxMotiveBinders η ls₀ l₀ ++
      Leap.EndStatement.publicPrimaryCaseBinders L.E η ls₀ dec ++
      Leap.EndStatement.publicAuxCaseBinders L.E η ls₀ dec
  let psVar₀ : Fin ι.nparams → Expr L.ζ nlev ι.casesEnd :=
    fun p => .var ⟨p.val, by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let c_aux := c_rule.cast aux.nctors_eq.symm
  have harityAux : aux.containerSig.allCtorArity (.inl aux.sort) c_aux =
      ι.allCtorArity (.inr a) c_rule := by
    dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h_arity ⊢
    omega
  have hcnpAux : cparams = aux.containerSig.nparams := hcnp
  let HC := Metalean.Checker.Value.ctorHeadSpec L.E aux.head aux.sort c_aux lsC
    (dec_aux.ctorPerm (.inl aux.sort) c_aux)
    ((dec_aux.srcFields (.inl aux.sort) c_aux){lsC})
  have hcargsArity : cargs'.length = HC.arity := by
    change cargs'.length = aux.containerSig.nparams + aux.containerSig.allCtorArity (.inl aux.sort) c_aux
    omega
  let ps_c : Fin aux.containerSig.nparams → Expr L.ζ L.ps.length m :=
    fun p => cargs'[p.val]'(by have := p.isLt; omega)
  let fields_aux : Fin (aux.containerSig.allCtorArity (.inl aux.sort) c_aux) → Expr L.ζ L.ps.length m :=
    fun j => fields_c ⟨j.val, harityAux ▸ j.isLt⟩
  have happsC : applyArgs HC.term.wkClosed cargs' =
      HC.term.wkClosed.apps (Fin.append ps_c fields_aux) := by
    rw [applyArgs_eq_apps _ _ hcargsArity]
    congr 1; funext v
    cases v using Fin.addCases with
    | left p => simp [Fin.append_left, ps_c]
    | right j => simp [Fin.append_right, fields_aux, fields_c, hcnpAux]
  have hctorTy : L.E[Γ] ⊢ HC.term.wkClosed.apps (Fin.append ps_c fields_aux) :
      .ind aux.head aux.sort (I.auxLevels a (ls₀{lsFun_d})) (I.auxParams η a (ls₀{lsFun_d}) ps_rec)
        (fun i => is_rec (i.cast aux.nindices_eq)) := by
    rw [← happsC]; simpa [Inductive.sortType_inr, I, aux] using hmaj_ctor.right
  have hbetaC := HC.term_saturate_defeq L.hE hΓ hctorTy
  obtain ⟨ps₁, fds₁, _, hps1, _, _, hind12, hty1⟩ := Defeq.ctor_inv hbetaC.right
  have hindEq1 := (typeEq_defeq_at_iq L.hE hΓ hty1.symm hind12.left).symm.trans hind12
  obtain ⟨hlsEq, hpsEqInv, _⟩ := Defeq.ind_model_inv L.hE hΓ hindEq1
  rcases hlsEq.symm with rfl
  let ps_target := I.auxParams η a (ls₀{lsFun_d}) ps_rec
  have hargsShift : ∀ v : Fin HC.arity, ∃ Tv,
      L.E[Γ] ⊢ Fin.append ps_c fields_aux v ≡ Fin.append ps_target fields_aux v : Tv := by
    intro v
    cases v using Fin.addCases with
    | left p =>
      simp only [Fin.append_left]
      obtain ⟨Tp, hp⟩ := hpsEqInv p
      have hsubP : Expr.subst (Fin.append ps_c fields_aux) (Expr.var ⟨p.val, by have := p.isLt; omega⟩) = ps_c p := by
        have h1 : (⟨p.val, by have := p.isLt; omega⟩ :
            Fin (aux.containerSig.nparams + aux.containerSig.allCtorArity (.inl aux.sort) c_aux)) =
            Fin.castAdd _ p := rfl
        rw [Expr.subst_var, h1, Fin.append_left]
      exact ⟨Tp, hsubP ▸ hp.symm⟩
    | right j =>
      simp only [Fin.append_right, ps_target, aux]
      have hwfC := lam_wkClosed_apps_substWF_iq L.hE hΓ _ _ (Fin.append ps_c fields_aux) hctorTy
      exact ⟨_, substWF_entry_iq hwfC j⟩
  have hctorShift : L.E[Γ] ⊢ HC.term.wkClosed.apps (Fin.append ps_c fields_aux) ≡
      HC.term.wkClosed.apps (Fin.append ps_target fields_aux) :
      .ind aux.head aux.sort (I.auxLevels a (ls₀{lsFun_d})) ps_target
        (fun i => is_rec (i.cast aux.nindices_eq)) :=
    apps_args_congr_iq L.hE hΓ HC.term.wkClosed _ _ hctorTy hargsShift
  have hwfTarget := lam_wkClosed_apps_substWF_iq L.hE hΓ _ _
    (Fin.append ps_target fields_aux) hctorShift.right
  have hbetaTarget := HC.term_saturate_defeq L.hE hΓ hctorShift.right
  have htoLeanEq : ∀ (o : Nat) (ho1 : o < aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
      (ho2 : o < ι.allCtorArity (.inr a) c_rule),
      ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toLean ⟨o, ho1⟩).val =
      ((dec.ctorPerm (.inr a) c_rule).toLean ⟨o, ho2⟩).val := by
    intro o ho1 ho2
    let j := (dec.ctorPerm (.inr a) c_rule).toLean ⟨o, ho2⟩
    have hm : (dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, harityAux.symm ▸ j.isLt⟩ = ⟨o, ho1⟩ := by
      apply Fin.ext
      rw [← hpermAux j]
      exact congrArg Fin.val ((dec.ctorPerm (.inr a) c_rule).right_inv ⟨o, ho2⟩)
    have hinv := congrArg (dec_aux.ctorPerm (.inl aux.sort) c_aux).toLean hm
    rw [(dec_aux.ctorPerm (.inl aux.sort) c_aux).left_inv] at hinv
    exact congrArg Fin.val hinv.symm
  have hbodyTarget : HC.body.subst (Fin.append ps_target fields_aux) =
      .ctor aux.head aux.sort c_aux (I.auxLevels a (ls₀{lsFun_d})) ps_target
        (fun f => fields_c ((dec.ctorPerm (.inr a) c_rule).toLean
          ⟨(f.cast h_arity.1).val, by
            have hf := (f.cast h_arity.1).isLt
            dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at hf ⊢; omega⟩))
        (fun r => fields_c ((dec.ctorPerm (.inr a) c_rule).toLean
          ⟨ι.allCtorNfields (.inr a) c_rule + (r.cast h_arity.2).val, by
            have hr := (r.cast h_arity.2).isLt
            dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at hr ⊢; omega⟩)) := by
    simp only [HC, Metalean.Checker.Value.ctorHeadSpec, Expr.subst_ctor]
    congr 1
    · funext p; exact Fin.append_left ps_target fields_aux p
    · funext f
      have hfLtA : f.val < aux.containerSig.allCtorArity (.inl aux.sort) c_aux := by
        have := f.isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields]; omega
      let fj := (dec_aux.ctorPerm (.inl aux.sort) c_aux).toLean
        (Fin.castAdd (aux.containerSig.ctors aux.sort c_aux).nrecFields f)
      have h1 : (⟨aux.containerSig.nparams + fj.val, by have := fj.isLt; dsimp only [aux, I] at this ⊢; omega⟩ :
          Fin (aux.containerSig.nparams + aux.containerSig.allCtorArity (.inl aux.sort) c_aux)) =
          Fin.natAdd aux.containerSig.nparams fj := rfl
      erw [Expr.subst_var, h1, Fin.append_right]
      dsimp only [fields_aux, fj]
      congr 1; apply Fin.ext
      exact htoLeanEq f.val hfLtA (harityAux ▸ hfLtA)
    · funext r
      have hnfEq : (aux.containerSig.ctors aux.sort c_aux).nfields = ι.allCtorNfields (.inr a) c_rule :=
        h_arity.1
      have hrLtA : (aux.containerSig.ctors aux.sort c_aux).nfields + r.val <
          aux.containerSig.allCtorArity (.inl aux.sort) c_aux := by
        have := r.isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega
      let rj := (dec_aux.ctorPerm (.inl aux.sort) c_aux).toLean
        (Fin.natAdd (aux.containerSig.ctors aux.sort c_aux).nfields r)
      have h1 : (⟨aux.containerSig.nparams + rj.val, by have := rj.isLt; dsimp only [aux, I] at this ⊢; omega⟩ :
          Fin (aux.containerSig.nparams + aux.containerSig.allCtorArity (.inl aux.sort) c_aux)) =
          Fin.natAdd aux.containerSig.nparams rj := rfl
      erw [Expr.subst_var, h1, Fin.append_right]
      dsimp only [fields_aux, rj]
      congr 1; apply Fin.ext
      have h2 := htoLeanEq ((aux.containerSig.ctors aux.sort c_aux).nfields + r.val)
        hrLtA (harityAux ▸ hrLtA)
      have h3 : (Fin.natAdd (aux.containerSig.ctors aux.sort c_aux).nfields r :
          Fin (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)) =
          ⟨(aux.containerSig.ctors aux.sort c_aux).nfields + r.val, hrLtA⟩ := rfl
      rw [h3]
      simpa only [hnfEq, Fin.val_cast] using h2
  have hbetaTarget : L.E[Γ] ⊢ HC.term.wkClosed.apps (Fin.append ps_target fields_aux) ≡
      .ctor aux.head aux.sort c_aux (I.auxLevels a (ls₀{lsFun_d})) ps_target
        (fun f => fields_c ((dec.ctorPerm (.inr a) c_rule).toLean
          ⟨(f.cast h_arity.1).val, by
            have hf := (f.cast h_arity.1).isLt
            dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at hf ⊢; omega⟩))
        (fun r => fields_c ((dec.ctorPerm (.inr a) c_rule).toLean
          ⟨ι.allCtorNfields (.inr a) c_rule + (r.cast h_arity.2).val, by
            have hr := (r.cast h_arity.2).isLt
            dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at hr ⊢; omega⟩)) :
      .ind aux.head aux.sort (I.auxLevels a (ls₀{lsFun_d})) ps_target
        (fun i => is_rec (i.cast aux.nindices_eq)) := hbodyTarget ▸ hbetaTarget
  obtain ⟨ps₁', fds₁', _, _, _, _, hind12', hty1'⟩ := Defeq.ctor_inv hbetaTarget.right
  have hindEq2 := (typeEq_defeq_at_iq L.hE hΓ hty1'.symm hind12'.left).symm.trans hind12'
  obtain ⟨_, _, hisEq⟩ := Defeq.ind_model_inv L.hE hΓ hindEq2
  let psVarL : Fin ι.nparams → Expr L.ζ L.ps.length ι.casesEnd :=
    fun p => .var ⟨p.val, by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  refine ⟨?_, fun i => ?_, ?_⟩
  · have hctxEq : (Leap.EndStatement.publicRuleRedexCtx L.E η ls₀ l₀ dec (.inr a) c_rule){lsFun_d} =
        prefixTele₀{lsFun_d} ++
          Metalean.Ctx.substN psVarL (ι.allCtorArity (.inr a) c_rule)
            ((dec.srcFields (.inr a) c_rule){ls₀{lsFun_d}}) := by
      change (prefixTele₀ ++ Metalean.Ctx.substN psVar₀ (ι.allCtorArity (.inr a) c_rule)
        ((dec.srcFields (.inr a) c_rule){ls₀})){lsFun_d} = _
      rw [Ctx.instL_append, ctx_substN_instL_iq, Ctx.instL_instL]
      rfl
    rw [hctxEq]
    refine subst_append_of_ctx_substN_iq hpreWF fun j => ?_
    have hj := substWF_entry_iq hwfTarget ⟨j.val, harityAux.symm ▸ j.isLt⟩
    have hpsVarEq : (fun p : Fin ι.nparams => (psVarL p).subst xs_pre) = ps_rec := by
      funext p; simp [psVarL, Expr.subst_var, ps_rec]
    rw [hpsVarEq, hsrcAux, ctx_instL_castEnd_iq, castEnd_entry_iq, ctx_substN_instL_iq]
    let σAux : Subst L.ζ L.ps.length aux.containerSig.nparams ι.nparams :=
      fun v => (I.auxParams η a Level.param .var v){ls₀{lsFun_d}}
    have hjLtAux : j.val < aux.containerSig.allCtorArity (.inl aux.sort) c_aux :=
      by have := j.isLt; omega
    have hentSub : Metalean.Ctx.entry (p := ι.nparams + j.val)
          (Metalean.Ctx.substN σAux
            (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
            (((dec_aux.srcFields (.inl aux.sort) c_aux){I.auxLevels a Level.param}){ls₀{lsFun_d}}))
          (Nat.le_add_right ι.nparams j.val) (Nat.add_lt_add_left hjLtAux ι.nparams) =
        (Metalean.Ctx.entry (p := aux.containerSig.nparams + j.val)
          ((dec_aux.srcFields (.inl aux.sort) c_aux){I.auxLevels a (ls₀{lsFun_d})})
          (Nat.le_add_right aux.containerSig.nparams j.val)
          (Nat.add_lt_add_left hjLtAux aux.containerSig.nparams)).subst
          (σAux.liftN j.val) := by
      have hauxLv : ((dec_aux.srcFields (.inl aux.sort) c_aux){I.auxLevels a Level.param}){ls₀{lsFun_d}} =
          (dec_aux.srcFields (.inl aux.sort) c_aux){I.auxLevels a (ls₀{lsFun_d})} := by
        rw [Ctx.instL_instL]; congr 1
        exact I.auxLevels_instL Level.param a (ls₀{lsFun_d})
      rw [hauxLv]
      have hgen : ∀ (k0 : Nat) (Δ₀ : Metalean.Ctx L.ζ L.ps.length aux.containerSig.nparams (aux.containerSig.nparams + k0))
          (σ0 : Subst L.ζ L.ps.length aux.containerSig.nparams ι.nparams) (jj : Fin k0),
          Metalean.Ctx.entry (p := ι.nparams + jj.val) (Metalean.Ctx.substN σ0 k0 Δ₀)
            (Nat.le_add_right ι.nparams jj.val) (Nat.add_lt_add_left jj.isLt ι.nparams) =
          (Metalean.Ctx.entry (p := aux.containerSig.nparams + jj.val) Δ₀
            (Nat.le_add_right aux.containerSig.nparams jj.val) (Nat.add_lt_add_left jj.isLt aux.containerSig.nparams)).subst
            (σ0.liftN jj.val) := by
        intro k0 Δ₀ σ0
        induction Δ₀ using Tele.addInduction with
        | nil => intro jj; exact jj.elim0
        | snoc k1 Δ1 t1 ih1 =>
          intro jj
          cases jj using Fin.lastCases with
          | last => simp [Metalean.Ctx.substN, Metalean.Ctx.entry]
          | cast j1 =>
            simp only [Metalean.Ctx.substN, Metalean.Ctx.entry]
            rw [dite_eq_right (fun h => by
                  change ι.nparams + j1.val = ι.nparams + k1 at h
                  have := j1.isLt; omega),
              dite_eq_right (fun h => by
                  change aux.containerSig.nparams + j1.val = aux.containerSig.nparams + k1 at h
                  have := j1.isLt; omega)]
            exact ih1 j1
      exact hgen _ _ _ ⟨j.val, hjLtAux⟩
    rw [hentSub, Expr.subst_subst]
    have hsubMatch : Subst.comp (σAux.liftN j.val)
          (Fin.append ps_rec (fun q : Fin j.val => fields_c ⟨q.val, by omega⟩)) =
        Fin.append ps_target (fun q : Fin j.val => fields_aux ⟨q.val, by omega⟩) := by
      funext v
      cases v using Fin.addCases with
      | left p =>
        simp only [Subst.comp, Fin.append_left]
        have hlv : σAux.liftN j.val (Fin.castAdd j.val p) = (σAux p).wkN j.val := by
          induction j.val with
          | zero => simp [Expr.wkN]; rfl
          | succ k'' ihk =>
            change (σAux.liftN k'').lift (Fin.castSucc (Fin.castAdd k'' p)) = _
            rw [Subst.lift_castSucc, ihk]
            rfl
        rw [hlv, Expr.wkN_subst_append]
        have h1 := I.auxParams_instL Level.param .var η a (ls₀{lsFun_d}) p
        rw [show σAux p = (I.auxParams η a Level.param .var p){ls₀{lsFun_d}} from rfl, h1, Inductive.auxParams_subst]
        rfl
      | right q =>
        simp only [Subst.comp]
        rw [Subst.liftN_var, Expr.subst_var, Fin.append_right]
        dsimp only [ps_target, aux]
        rw [Fin.append_right]
    rw [hsubMatch]
    exact hj
  · obtain ⟨Ti, hi⟩ := hisEq (i.cast aux.nindices_eq.symm)
    have hcast : (i.cast aux.nindices_eq.symm).cast aux.nindices_eq = i := by
      apply Fin.ext; rfl
    rw [hcast] at hi
    exact ⟨Ti, hi.symm⟩
  · have hchain : L.E[Γ] ⊢ maj_rec ≡ _ :
        .ind aux.head aux.sort (I.auxLevels a (ls₀{lsFun_d})) ps_target
          (fun i => is_rec (i.cast aux.nindices_eq)) :=
      (hmaj_ctor.trans (by rw [happsC]; exact hctorShift)).trans hbetaTarget
    simpa [Inductive.sortType_inr, I, aux] using hchain.symm

private theorem iota_rhsRule_subst {L : LogicalWorld} {m : Nat}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts ⊕ Fin ι.nnested}
    {c_rule : Fin (ι.allNctors sSort)}
    {nlev : Nat} {ls₀ : Fin ι.nlevels → Level nlev} {l₀ : Level nlev}
    {lsFun_d : Fin nlev → Level L.ps.length}
    {dec : IndBlockDecor L.E η}
    (xs_pre : Fin ι.casesEnd → Expr L.ζ L.ps.length m)
    (fields_c : Fin (ι.allCtorArity sSort c_rule) → Expr L.ζ L.ps.length m) :
    let HR₀ : HeadSpec L.ζ nlev :=
      Leap.EndStatement.recrHeadSpecWithPerm L.E η sSort ls₀ l₀ dec
    let ps_rec : Fin ι.nparams → Expr L.ζ L.ps.length m :=
      fun p => xs_pre ⟨p.val, by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    ((Leap.EndStatement.publicRuleSaturatedRedex L.E η ls₀ l₀ dec sSort c_rule){lsFun_d}).subst
      (Fin.append xs_pre fields_c) =
    (((HR₀.instL lsFun_d).term.wkClosed.apps xs_pre).apps
      (fun i => L.E.allTargetIndex η (ls₀{lsFun_d}) ps_rec sSort c_rule
        (fun f => fields_c ((dec.ctorPerm sSort c_rule).toLean
          ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩)) i)).app
      (match sSort, c_rule,
        (fun f : Fin (ι.allCtorNfields sSort c_rule) =>
          fields_c ((dec.ctorPerm sSort c_rule).toLean
            ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩)),
        (fun r : Fin (ι.allCtorNrecFields sSort c_rule) =>
          fields_c ((dec.ctorPerm sSort c_rule).toLean
            ⟨ι.allCtorNfields sSort c_rule + r.val, by dsimp [IndSig.allCtorArity]; omega⟩)) with
       | .inl s₀, c, fds, recFds => .ctor η s₀ c (ls₀{lsFun_d}) ps_rec fds recFds
       | .inr a, c, fds, recFds =>
         let I := (L.E.get η).block
         let aux := I.auxSorts a
         let h := aux.ctorArity_eq c
         .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
           (I.auxLevels a (ls₀{lsFun_d})) (I.auxParams η a (ls₀{lsFun_d}) ps_rec)
           (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))) := by
  intro HR₀ ps_rec
  have hpLtCases : ∀ p : Fin ι.nparams, p.val < ι.casesEnd := fun p => by
    have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
  have hpLtTotal : ∀ p : Fin ι.nparams, p.val < ι.casesEnd + ι.allCtorArity sSort c_rule := fun p => by
    have := hpLtCases p; omega
  have hvarP : ∀ p : Fin ι.nparams,
      (Expr.var ⟨p.val, hpLtTotal p⟩).subst (Fin.append xs_pre fields_c) = ps_rec p := fun p => by
    have h1 : (⟨p.val, hpLtTotal p⟩ : Fin (ι.casesEnd + ι.allCtorArity sSort c_rule)) =
        Fin.castAdd _ ⟨p.val, hpLtCases p⟩ := rfl
    rw [Expr.subst_var, h1, Fin.append_left]
  unfold Leap.EndStatement.publicRuleSaturatedRedex
  simp only [Expr.instL_app, Expr.instL_apps, Expr.wkClosed_instL,
    Expr.subst_app, Expr.subst_apps, Expr.wkClosed_subst, HeadSpec.term_instL, InstLevel.inst_tuple]
  congr 1
  · congr 1
    · congr 1
      funext v
      change (Expr.var ⟨v.val, by omega⟩).subst (Fin.append xs_pre fields_c) = xs_pre v
      have h1 : (⟨v.val, by omega⟩ : Fin (ι.casesEnd + ι.allCtorArity sSort c_rule)) =
          Fin.castAdd (ι.allCtorArity sSort c_rule) v := rfl
      rw [Expr.subst_var, h1, Fin.append_left]
    · funext i
      rw [Env.allTargetIndex_instL]
      cases sSort with
      | inl s₀ =>
        simp only [Env.allTargetIndex_inl, Ctor.targetIndex_subst]
        congr 1
        · funext p; exact hvarP p
        · funext f
          have hfLt : f.val < ι.allCtorArity (.inl s₀) c_rule := by
            have := f.isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields]; omega
          change (Expr.var ⟨ι.casesEnd + ((dec.ctorPerm (.inl s₀) c_rule).toLean ⟨f.val, hfLt⟩).val, by omega⟩).subst
            (Fin.append xs_pre fields_c) = _
          have h1 : (⟨ι.casesEnd + ((dec.ctorPerm (.inl s₀) c_rule).toLean ⟨f.val, hfLt⟩).val, by omega⟩ :
              Fin (ι.casesEnd + ι.allCtorArity (.inl s₀) c_rule)) =
              Fin.natAdd ι.casesEnd ((dec.ctorPerm (.inl s₀) c_rule).toLean ⟨f.val, hfLt⟩) := rfl
          rw [Expr.subst_var, h1, Fin.append_right]
      | inr a =>
        simp only [Env.allTargetIndex, Ctor.targetIndex_subst]
        congr 1
        · funext q
          rw [Inductive.auxParams_subst]
          congr 1; funext p; exact hvarP p
        · funext f
          have hfLt : f.val < ι.allCtorArity (.inr a) c_rule := by
            have := f.isLt; have h := ((L.E.get η).block.auxSorts a).ctorArity_eq c_rule
            dsimp [IndSig.allCtorArity, IndSig.allCtorNfields] at h ⊢; omega
          change (Expr.var ⟨ι.casesEnd + ((dec.ctorPerm (.inr a) c_rule).toLean ⟨f.val, hfLt⟩).val, by omega⟩).subst
            (Fin.append xs_pre fields_c) = _
          have h1 : (⟨ι.casesEnd + ((dec.ctorPerm (.inr a) c_rule).toLean ⟨f.val, hfLt⟩).val, by omega⟩ :
              Fin (ι.casesEnd + ι.allCtorArity (.inr a) c_rule)) =
              Fin.natAdd ι.casesEnd ((dec.ctorPerm (.inr a) c_rule).toLean ⟨f.val, hfLt⟩) := rfl
          rw [Expr.subst_var, h1, Fin.append_right]; rfl
  · cases sSort with
    | inl s₀ =>
      simp only [Expr.inst_ctor, Expr.subst_ctor]
      congr 1
      · funext p; exact hvarP p
      · funext f
        have hfLt : f.val < ι.allCtorArity (.inl s₀) c_rule := by
          have := f.isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields]; omega
        change (Expr.var ⟨ι.casesEnd + ((dec.ctorPerm (.inl s₀) c_rule).toLean ⟨f.val, hfLt⟩).val, by omega⟩).subst
          (Fin.append xs_pre fields_c) = _
        have h1 : (⟨ι.casesEnd + ((dec.ctorPerm (.inl s₀) c_rule).toLean ⟨f.val, hfLt⟩).val, by omega⟩ :
            Fin (ι.casesEnd + ι.allCtorArity (.inl s₀) c_rule)) =
            Fin.natAdd ι.casesEnd ((dec.ctorPerm (.inl s₀) c_rule).toLean ⟨f.val, hfLt⟩) := rfl
        rw [Expr.subst_var, h1, Fin.append_right]
      · funext r
        have hrLt : (ι.ctors s₀ c_rule).nfields + r.val < ι.allCtorArity (.inl s₀) c_rule := by
          have := r.isLt; dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega
        change (Expr.var ⟨ι.casesEnd + ((dec.ctorPerm (.inl s₀) c_rule).toLean ⟨(ι.ctors s₀ c_rule).nfields + r.val, hrLt⟩).val, by omega⟩).subst
          (Fin.append xs_pre fields_c) = _
        have h1 : (⟨ι.casesEnd + ((dec.ctorPerm (.inl s₀) c_rule).toLean ⟨(ι.ctors s₀ c_rule).nfields + r.val, hrLt⟩).val, by omega⟩ :
            Fin (ι.casesEnd + ι.allCtorArity (.inl s₀) c_rule)) =
            Fin.natAdd ι.casesEnd ((dec.ctorPerm (.inl s₀) c_rule).toLean ⟨(ι.ctors s₀ c_rule).nfields + r.val, hrLt⟩) := rfl
        rw [Expr.subst_var, h1, Fin.append_right]
    | inr a =>
      simp only [Expr.inst_ctor, Expr.subst_ctor, Inductive.auxLevels_instL]
      congr 1
      · funext q
        have haux := Inductive.auxParams_instL (L.E.get η).block ls₀
          (fun p : Fin ι.nparams => Expr.var ⟨p.val, hpLtTotal p⟩)
          η a lsFun_d q
        change (((L.E.get η).block.auxParams η a ls₀
          (fun p : Fin ι.nparams => Expr.var ⟨p.val, hpLtTotal p⟩) q){lsFun_d}).subst
          (Fin.append xs_pre fields_c) = _
        rw [haux, Inductive.auxParams_subst]
        congr 1; funext p; exact hvarP p
      · funext f
        have hfLt : f.val < ι.allCtorArity (.inr a) c_rule := by
          have := f.isLt; have h := ((L.E.get η).block.auxSorts a).ctorArity_eq c_rule
          dsimp [IndSig.allCtorArity, IndSig.allCtorNfields] at h ⊢; omega
        change (Expr.var ⟨ι.casesEnd + ((dec.ctorPerm (.inr a) c_rule).toLean ⟨f.val, hfLt⟩).val, by omega⟩).subst
          (Fin.append xs_pre fields_c) = _
        have h1 : (⟨ι.casesEnd + ((dec.ctorPerm (.inr a) c_rule).toLean ⟨f.val, hfLt⟩).val, by omega⟩ :
            Fin (ι.casesEnd + ι.allCtorArity (.inr a) c_rule)) =
            Fin.natAdd ι.casesEnd ((dec.ctorPerm (.inr a) c_rule).toLean ⟨f.val, hfLt⟩) := rfl
        rw [Expr.subst_var, h1, Fin.append_right]; rfl
      · funext r
        have hrLt : ι.allCtorNfields (.inr a) c_rule + r.val < ι.allCtorArity (.inr a) c_rule := by
          have := r.isLt; have h := ((L.E.get η).block.auxSorts a).ctorArity_eq c_rule
          dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at h ⊢; omega
        change (Expr.var ⟨ι.casesEnd + ((dec.ctorPerm (.inr a) c_rule).toLean ⟨ι.allCtorNfields (.inr a) c_rule + r.val, hrLt⟩).val, by omega⟩).subst
          (Fin.append xs_pre fields_c) = _
        have h1 : (⟨ι.casesEnd + ((dec.ctorPerm (.inr a) c_rule).toLean ⟨ι.allCtorNfields (.inr a) c_rule + r.val, hrLt⟩).val, by omega⟩ :
            Fin (ι.casesEnd + ι.allCtorArity (.inr a) c_rule)) =
            Fin.natAdd ι.casesEnd ((dec.ctorPerm (.inr a) c_rule).toLean ⟨ι.allCtorNfields (.inr a) c_rule + r.val, hrLt⟩) := rfl
        rw [Expr.subst_var, h1, Fin.append_right]; rfl

private theorem iota_arguments {L : LogicalWorld} {m ℓ : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : ι.SortIdx}
    {dec : IndBlockDecor L.E η} {ls₀ : Fin ι.nlevels → Level ℓ} {l₀ : Level ℓ}
    {lsFun_d : Param ℓ → Level L.ps.length}
    (args' : List (Expr L.ζ L.ps.length m)) (hsatLe : ι.casesEnd + ι.allNindices sSort + 1 ≤ args'.length) :
  let HR₀ := Leap.EndStatement.recrHeadSpecWithPerm L.E η sSort ls₀ l₀ dec
  let xs_rec : Fin (ι.recrEnd sSort) → Expr L.ζ L.ps.length m :=
    fun j => args'[j.val]'(by have := j.isLt; unfold IndSig.recrEnd at *; omega)
  let xs_pre : Fin ι.casesEnd → Expr L.ζ L.ps.length m :=
    fun j => args'[j.val]'(by have := j.isLt; omega)
  let ps_rec : Fin ι.nparams → Expr L.ζ L.ps.length m :=
    fun p => args'[p.val]'(by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd] at hsatLe; omega)
  let is_rec : Fin (ι.allNindices sSort) → Expr L.ζ L.ps.length m :=
    fun i => args'[ι.casesEnd + i.val]'(by have := i.isLt; omega)
  let maj_rec : Expr L.ζ L.ps.length m :=
    args'[ι.casesEnd + ι.allNindices sSort]'(by omega)
  let prefixTele₀ : Metalean.Ctx L.ζ ℓ 0 ι.casesEnd :=
    (L.E.get η).block.params{ls₀} ++
      L.E.primaryMotiveBinders η ls₀ l₀ ++
      L.E.auxMotiveBinders η ls₀ l₀ ++
      Leap.EndStatement.publicPrimaryCaseBinders L.E η ls₀ dec ++
      Leap.EndStatement.publicAuxCaseBinders L.E η ls₀ dec
  (L.E[Γ] ⊢ xs_rec ⊣ (HR₀.instL lsFun_d).tele) →
  (L.E[Γ] ⊢ xs_pre ⊣ prefixTele₀{lsFun_d}) ∧
  (L.E[Γ] ⊢ maj_rec : (L.E.get η).block.sortType η sSort (ls₀{lsFun_d}) ps_rec is_rec) := by
  intro HR₀ xs_rec xs_pre ps_rec is_rec maj_rec prefixTele₀ hxs_rec_wf
  let psVar₀ : Fin ι.nparams → Expr L.ζ ℓ ι.casesEnd :=
    fun param => .var (param.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  have htele_eq : (HR₀.instL lsFun_d).tele =
      (prefixTele₀{lsFun_d} ++ (L.E.allIndexTele η ls₀ sSort psVar₀){lsFun_d}).snoc
        (((L.E.get η).block.sortType η sSort ls₀
          (fun param => (psVar₀ param).wkN (ι.allNindices sSort))
          (fun index : Fin (ι.allNindices sSort) => .var ⟨ι.casesEnd + index.val, by omega⟩)){lsFun_d}) := by
    change Tele.snoc ((prefixTele₀ ++ L.E.allIndexTele η ls₀ sSort psVar₀){lsFun_d}) _ = _
    rw [Ctx.instL_append]
  have hxs_rec_wf' : L.E[Γ] ⊢ xs_rec ⊣ _ := htele_eq ▸ hxs_rec_wf
  have hpre_is_wf : L.E[Γ] ⊢ (fun v : Fin (ι.casesEnd + ι.allNindices sSort) => xs_rec v.castSucc) ⊣
      prefixTele₀{lsFun_d} ++ (L.E.allIndexTele η ls₀ sSort psVar₀){lsFun_d} := by
    have h1 := SubstEq.wk_comp hxs_rec_wf'
    have hEq : Subst.wk.comp xs_rec = fun v : Fin (ι.casesEnd + ι.allNindices sSort) => xs_rec v.castSucc :=
      funext fun _ => rfl
    exact hEq ▸ h1
  have hpreWF : L.E[Γ] ⊢ xs_pre ⊣ prefixTele₀{lsFun_d} := by
    have h1 := substWF_append_prefix_iq hpre_is_wf
    simpa [xs_pre, xs_rec] using h1
  have hmajTy : L.E[Γ] ⊢ maj_rec :
      (L.E.get η).block.sortType η sSort (ls₀{lsFun_d}) ps_rec is_rec := by
    have hv := hxs_rec_wf' (Fin.last (ι.casesEnd + ι.allNindices sSort))
    rw [Metalean.Ctx.get_last] at hv
    have htyEq : ((((L.E.get η).block.sortType η sSort ls₀
          (fun param => (psVar₀ param).wkN (ι.allNindices sSort))
          (fun index : Fin (ι.allNindices sSort) => .var ⟨ι.casesEnd + index.val, by omega⟩)){lsFun_d}).wk).subst xs_rec =
        (L.E.get η).block.sortType η sSort (ls₀{lsFun_d}) ps_rec is_rec := by
      rw [Inductive.sortType_instL, Expr.wk, Expr.wkFrom, Expr.rename_subst]
      cases sSort with
      | inl s =>
        simp only [Inductive.sortType_inl, Expr.subst_ind]
        congr 1
        · funext p
          simp only [InstLevel.inst, psVar₀, Expr.wkN_eq_rename]
          have hpLt : p.val < ι.casesEnd + ι.allNindices (.inl s) := by
            have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
          simp [Subst.precomp, Ren.wkFrom, Ren.wkN, Expr.subst_var, xs_rec, ps_rec, hpLt]
        · funext i
          have hiLt : ι.casesEnd + i.val < ι.casesEnd + ι.allNindices (.inl s) :=
            Nat.add_lt_add_left i.isLt ι.casesEnd
          simp [Subst.precomp, Ren.wkFrom, Expr.subst_var, xs_rec, is_rec, hiLt]
      | inr a =>
        simp only [Inductive.sortType_inr, Expr.subst_ind]
        congr 1
        · funext q
          rw [Inductive.auxParams_subst]
          congr 1; funext p
          simp only [InstLevel.inst, psVar₀, Expr.wkN_eq_rename]
          have hpLt : p.val < ι.casesEnd + ι.allNindices (.inr a) := by
            have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
          simp [Subst.precomp, Ren.wkFrom, Ren.wkN, Expr.subst_var, xs_rec, ps_rec, hpLt]
        · funext i
          have hiLt : i.val < ι.allNindices (.inr a) := by
            have := (i.cast ((L.E.get η).block.auxSorts a).nindices_eq).isLt
            simpa using this
          simp [Subst.precomp, Ren.wkFrom, Expr.subst_var, xs_rec, is_rec, hiLt]
    rw [htyEq] at hv
    exact hv
  exact ⟨hpreWF, hmajTy⟩

private theorem iota_head {L : LogicalWorld} {ι : IndSig} {η : Head L.ζ (.inductive ι)}
    {sSort : ι.SortIdx} {dec : IndBlockDecor L.E η} {ℓ : Nat}
    {lvN : List (Level L.ps.length)} {tN : Expr L.ζ L.ps.length 0}
    (hdec : L.B.indDecor η = some dec)
    (hpsLen : ℓ = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (hlvNLen : lvN.length = ℓ) (hdenN : denoteCoord L.E L.B (.recr η sSort) lvN = some tN) :
  let lsFun_d : Param ℓ → Level L.ps.length := fun j => lvN[j.val]'(by omega)
  let ls₀ : Fin ι.nlevels → Level ℓ := fun j =>
    if hop : dec.onlyProp then
      .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
    else
      .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
  let l₀ : Level ℓ :=
    if hop : dec.onlyProp then .zero
    else .param ⟨0, by simp [hop] at hpsLen; omega⟩
  let HR₀ : HeadSpec L.ζ ℓ :=
    Leap.EndStatement.recrHeadSpecWithPerm L.E η sSort ls₀ l₀ dec
  tN = (HR₀.instL lsFun_d).term := by
  intro lsFun_d ls₀ l₀ HR₀
  have hden₀ : denoteCoord L.E L.B (.recr η sSort) (List.ofFn (Level.param : Param ℓ → Level ℓ)) =
      some HR₀.term := by
    simp only [denoteCoord, hdec, Bind.bind, Option.bind, Pure.pure]
    by_cases hop : dec.onlyProp
    · simp only [hop, ↓reduceIte]
      have hlenEq : (List.ofFn (Level.param : Param ℓ → Level ℓ)).length = ι.nlevels := by
        simp [hpsLen, hop]
      simp only [Leap.EndStatement.listToFinFun, hlenEq, ↓reduceDIte, Option.some.injEq]
      congr 1; dsimp only [HR₀, ls₀, l₀]; simp only [hop, ↓reduceDIte]
      congr 1; funext j; simp
    · simp only [hop, Bool.false_eq_true, ↓reduceIte]
      have hpsPos : ℓ = ι.nlevels + 1 := by simp [hop] at hpsLen; exact hpsLen
      have hofFn : List.ofFn (Level.param : Param ℓ → Level ℓ) =
          Level.param ⟨0, by omega⟩ ::
            List.ofFn (fun j : Fin ι.nlevels => Level.param ⟨j.val + 1, by omega⟩) := by
        apply List.ext_getElem
        · simp [hpsPos]
        · intro j hj1 hj2
          cases j with
          | zero => simp
          | succ j' => simp
      rw [hofFn]
      simp only [Leap.EndStatement.listToFinFun, List.length_ofFn, ↓reduceDIte, Option.some.injEq]
      dsimp only [HR₀, ls₀, l₀]
      simp only [hop, Bool.false_eq_true, ↓reduceDIte]
      congr 2; funext j; simp
  have hinst := denoteCoord_instL lsFun_d hden₀
  have hmapEq : (List.ofFn (Level.param : Param ℓ → Level ℓ)).map
        (InstLevel.inst lsFun_d) = lvN := by
    apply List.ext_getElem
    · simp [hlvNLen]
    · intro j hj1 hj2; simp [lsFun_d]
  rw [hmapEq, hdenN, Option.some.injEq] at hinst
  rw [HeadSpec.term_instL]; exact hinst

private theorem iota_k_major {W : World} {g : GenContextC} {Δ : Ctx}
    {L : LogicalWorld} {m dep : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    {ρ : VarMap L.ζ L.ps.length m} {ι : IndSig} {η : Head L.ζ (.inductive ι)}
    {sSort : ι.SortIdx} {ls : Fin ι.nlevels → Level L.ps.length}
    {ps_rec : Fin ι.nparams → Expr L.ζ L.ps.length m}
    {is_rec : Fin (ι.allNindices sSort) → Expr L.ζ L.ps.length m}
    {maj_rec : Expr L.ζ L.ps.length m}
    {occInd : Occurrence} {k : Bool} {induct n : Std.U32} {np : Std.Usize}
    {m0 m1 r : CVal} {us : List Lvl} {args : List CVal}
    (hL : WorldAgreesC W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) L)
    (hΓ : L.E[Γ] ⊢ ok) (hρ : RigidDomBelow ρ.rigid dep) (hloc : LocalsPartialOK W L Γ ρ Δ.locals)
    (hfoot_ind : CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) induct)
    (hfoot_m0 : ∀ x, CValNames W.node m0 x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) x)
    (hresInd : L.B.resolve induct = some occInd)
    (hcoInd : match (generalizing := false) sSort with
      | .inl s => L.B.coord occInd = some (.ind η s)
      | .inr a =>
        let aux := (L.E.get η).block.auxSorts a
        L.B.coord occInd = some (.ind aux.head aux.sort))
    (hnp : np.val = ι.nparams)
    (hkInfo : k = true → (∀ ν, (L.E.get η).block.level.eval ν = 0) ∧ ι.nnested = 0)
    (ihIotaK : SoundnessMotive W g Δ (.iotaK k induct np.val m0 m1))
    (hm0B : m0.Below dep) (hm0Rep : RepC W L Γ ρ m0 maj_rec)
    (hmajTy : L.E[Γ] ⊢ maj_rec : (L.E.get η).block.sortType η sSort ls ps_rec is_rec) :
  m1.Below dep ∧ ∃ m1', RepC W L Γ ρ m1 m1' ∧
      L.E[Γ] ⊢ maj_rec ≡ m1' : (L.E.get η).block.sortType η sSort ls ps_rec is_rec := by
  cases k with
  | false =>
    have hLk : WorldAgreesC W g (Form.inputNames W Δ (.whnf m0 m1)) L :=
      hL.mono fun x hx => by
        rcases hx with hx | hx
        · exact .ofKey (.inl hx)
        · exact hfoot_m0 x hx
    obtain ⟨hm1B, m1', hm1Rep, hm1Eq⟩ :=
      ihIotaK.2 L hLk dep Γ ρ maj_rec hΓ hρ hloc hm0B hm0Rep ⟨_, hmajTy⟩
    exact ⟨hm1B, m1', hm1Rep, hm1Eq _ hmajTy⟩
  | true =>
    have hLk : WorldAgreesC W g (Form.inputNames W Δ (.kCtor induct np.val m0 m1)) L :=
      hL.mono fun x hx => by
        rcases hx with hx | rfl | hx
        · exact .ofKey (.inl hx)
        · exact hfoot_ind
        · exact hfoot_m0 x hx
    obtain ⟨hblk0, hnn0⟩ := hkInfo rfl
    cases sSort with
    | inr a => exact absurd a.isLt (by omega)
    | inl s =>
      have hnpInd : ∀ indD inp ini ctors rec refl nst all res idx,
          W.decl induct = some indD →
          indD.kind = .Inductive inp ini ctors rec refl nst all res idx →
          np.val = inp.val := by
        intro indD inp ini ctors rec refl nst all res idx hdeclI hkindI
        obtain ⟨rcI', _, _, _, hcoI', _, _, _, _, _, hindI, _, _, _⟩ :=
          hL.declSound induct indD occInd hdeclI hresInd
        rw [hcoInd] at hcoI'; cases hcoI'
        obtain ⟨_, _, _, _, hrcI, _, hinp, _⟩ := hindI inp ini ctors rec refl nst all res idx hkindI
        cases hrcI; exact hnp.trans hinp.symm
      have hblkLevel0 : (L.E.get η).block.level = .zero :=
        Level.ext fun ν => hblk0 ν
      have hmajSort0 : L.E[Γ] ⊢ (L.E.get η).block.sortType η (.inl s) ls ps_rec is_rec : .sort .zero := by
        obtain ⟨uM, hM⟩ := hmajTy.regular
        simp only [Inductive.sortType_inl] at hM ⊢
        obtain ⟨_, _, _, _, hSortEq⟩ := Defeq.ind_inv hM
        have hu0 : uM = .zero := by
          have h1 := TypeEq.sort_inj L.hE hΓ hSortEq
          rw [hblkLevel0] at h1; exact h1
        exact hu0 ▸ hM
      obtain ⟨hm1B, m1', hm1Rep, hm1Eq⟩ :=
        ihIotaK.2 L hLk dep Γ ρ maj_rec hΓ hρ hloc hm0B hnpInd hm0Rep
          ⟨_, hmajTy, hmajSort0⟩
      exact ⟨hm1B, m1', hm1Rep, hm1Eq _ hmajTy⟩

private theorem iota_redex {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    (hL : WorldAgreesC W g K L) (hΓ : L.E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : ι.SortIdx} {c_rule : Fin (ι.allNctors sSort)}
    {occC : Occurrence} {dec : IndBlockDecor L.E η}
    (hcoC_rule : (match sSort, c_rule with
      | .inl s, c => L.B.coord occC = some (.ctor η s c)
      | .inr a, c =>
        let aux := (L.E.get η).block.auxSorts a
        let c_aux := c.cast aux.nctors_eq.symm
        L.B.coord occC = some (.ctor aux.head aux.sort c_aux) ∧
        ∀ dec_aux, L.B.indDecor aux.head = some dec_aux →
          (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
            ((dec.ctorPerm (.inr a) c).toMeta j).val =
              ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                have hj := j.isLt; have h := aux.ctorArity_eq c
                dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                omega⟩).val) ∧
          (dec.srcFields (.inr a) c =
            (Metalean.Ctx.substN ((L.E.get η).block.auxParams η a Level.param .var)
              (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
              ((dec_aux.srcFields (.inl aux.sort) c_aux){(L.E.get η).block.auxLevels a Level.param})).castEnd
              (by
                have h := aux.ctorArity_eq c
                dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                omega))))
    {c cparent : Std.U32} {cparams fields : Std.Usize} {cd : DeclInfo}
    {rcC' : RoleCoord (ζ := L.ζ)} {lvC : List (Level L.ps.length)} {tC' : Expr L.ζ L.ps.length 0}
    (hdeclC : W.decl c = some cd) (hkindC : cd.kind = .Constructor cparent cparams fields)
    (hresC_rule : L.B.resolve c = some occC) (hcoC' : L.B.coord occC = some rcC')
    (hdenC' : denoteCoord L.E L.B rcC' lvC = some tC')
    (hdec : L.B.indDecor η = some dec)
    {nlev : Nat} {ls₀ : Fin ι.nlevels → Level nlev} {l₀ : Level nlev}
    {lsFun_d : Fin nlev → Level L.ps.length}
    {xs_pre : Fin ι.casesEnd → Expr L.ζ L.ps.length m}
    {is_rec : Fin (ι.allNindices sSort) → Expr L.ζ L.ps.length m}
    {maj_rec : Expr L.ζ L.ps.length m}
    {cargs' : List (Expr L.ζ L.ps.length m)}
    (harityC : ι.allCtorArity sSort c_rule = fields.val)
    (hcargsLen : cargs'.length = cparams.val + fields.val)
    (hpreWF : L.E[Γ] ⊢ xs_pre ⊣
      ((L.E.get η).block.params{ls₀} ++
        L.E.primaryMotiveBinders η ls₀ l₀ ++
        L.E.auxMotiveBinders η ls₀ l₀ ++
        Leap.EndStatement.publicPrimaryCaseBinders L.E η ls₀ dec ++
        Leap.EndStatement.publicAuxCaseBinders L.E η ls₀ dec){lsFun_d})
    (hmaj_ctor : L.E[Γ] ⊢ maj_rec ≡ applyArgs tC'.wkClosed cargs' :
      (L.E.get η).block.sortType η sSort (ls₀{lsFun_d})
        (fun p => xs_pre ⟨p.val, by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩) is_rec)
    {rhs₀ : Expr L.ζ nlev 0} {T_sat : Expr L.ζ L.ps.length m}
    {xs_rec : Fin (ι.recrEnd sSort) → Expr L.ζ L.ps.length m}
    (hrhsRedexEq : L.E[Leap.EndStatement.publicRuleRedexCtx L.E η ls₀ l₀ dec sSort c_rule] ⊢
      rhs₀.wkClosed.apps (fun v => .var v) ≡
        Leap.EndStatement.publicRuleSaturatedRedex L.E η ls₀ l₀ dec sSort c_rule :
      Leap.EndStatement.publicRuleRedexRet L.E η ls₀ dec sSort c_rule) :
  let HR₀ := Leap.EndStatement.recrHeadSpecWithPerm L.E η sSort ls₀ l₀ dec
  let fields_c : Fin (ι.allCtorArity sSort c_rule) → Expr L.ζ L.ps.length m :=
    fun j => cargs'[cparams.val + j.val]'(by have := j.isLt; omega)
  (L.E[Γ] ⊢ (HR₀.instL lsFun_d).term.wkClosed.apps xs_rec : T_sat) →
  ((((HR₀.instL lsFun_d).term.wkClosed.apps xs_pre).apps is_rec).app maj_rec =
    (HR₀.instL lsFun_d).term.wkClosed.apps xs_rec) →
  L.E[Γ] ⊢ (HR₀.instL lsFun_d).term.wkClosed.apps xs_rec ≡
    (rhs₀{lsFun_d}).wkClosed.apps (Fin.append xs_pre fields_c) : T_sat := by
  intro HR₀ fields_c hSatTy' hrecAppsSplit
  let ps_rec : Fin ι.nparams → Expr L.ζ L.ps.length m :=
    fun p => xs_pre ⟨p.val, by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  have hRuleData :
    (L.E[Γ] ⊢ Fin.append xs_pre fields_c ⊣
      (Leap.EndStatement.publicRuleRedexCtx L.E η ls₀ l₀ dec sSort c_rule){lsFun_d}) ∧
    (∀ i : Fin (ι.allNindices sSort), ∃ Ti,
      L.E[Γ] ⊢ L.E.allTargetIndex η (ls₀{lsFun_d}) ps_rec sSort c_rule
        (fun f => fields_c ((dec.ctorPerm sSort c_rule).toLean
          ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩)) i ≡ is_rec i : Ti) ∧
    (L.E[Γ] ⊢
      (match (generalizing := false) sSort, c_rule,
        (fun f : Fin (ι.allCtorNfields sSort c_rule) =>
          fields_c ((dec.ctorPerm sSort c_rule).toLean
            ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩)),
        (fun r : Fin (ι.allCtorNrecFields sSort c_rule) =>
          fields_c ((dec.ctorPerm sSort c_rule).toLean
            ⟨ι.allCtorNfields sSort c_rule + r.val, by dsimp [IndSig.allCtorArity]; omega⟩)) with
       | .inl s₀, c, fds, recFds => .ctor η s₀ c (ls₀{lsFun_d}) ps_rec fds recFds
       | .inr a, c, fds, recFds =>
         let I := (L.E.get η).block
         let aux := I.auxSorts a
         let h := aux.ctorArity_eq c
         .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
           (I.auxLevels a (ls₀{lsFun_d})) (I.auxParams η a (ls₀{lsFun_d}) ps_rec)
           (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))) ≡
      maj_rec : (L.E.get η).block.sortType η sSort (ls₀{lsFun_d}) ps_rec is_rec) := by
    obtain ⟨rcC_d, _, _, _, hcoC_d, _, _, _, _, _, _, hctorDecl, _, _⟩ :=
      hL.declSound c cd occC hdeclC hresC_rule
    rw [hcoC'] at hcoC_d; cases hcoC_d
    obtain ⟨ιC, ηC, sC, cC, occIndC, hrcC_d, _, _, hcnp, hcnf, _⟩ :=
      hctorDecl cparent cparams fields hkindC
    cases sSort with
    | inl s =>
      rw [hcoC_rule] at hcoC'; cases hcoC'
      cases hrcC_d
      simp only [denoteCoord, hdec, Bind.bind, Option.bind, Pure.pure] at hdenC'
      cases hlsC : Leap.EndStatement.listToFinFun lvC ι.nlevels with
      | none => simp [hlsC] at hdenC'
      | some lsC =>
        simp only [hlsC, Option.some.injEq] at hdenC'
        rcases hdenC' with rfl
        exact iota_ruleData_inl hΓ hcnp harityC (by omega) hpreWF hmaj_ctor
    | inr a =>
      obtain ⟨hcoAux, hdecAux⟩ := hcoC_rule
      rw [hcoAux] at hcoC'; cases hcoC'
      cases hrcC_d
      simp only [denoteCoord, Bind.bind, Pure.pure] at hdenC'
      cases hdecA : L.B.indDecor ((L.E.get η).block.auxSorts a).head with
      | none => rw [hdecA] at hdenC'; cases hdenC'
      | some dec_aux =>
        rw [hdecA] at hdenC'
        simp only [Option.bind] at hdenC'
        cases hlsC : Leap.EndStatement.listToFinFun lvC ((L.E.get η).block.auxSorts a).containerSig.nlevels with
        | none => rw [hlsC] at hdenC'; cases hdenC'
        | some lsC =>
          rw [hlsC] at hdenC'
          simp only [Option.some.injEq] at hdenC'
          rcases hdenC' with rfl
          obtain ⟨hpermAux, hsrcAux⟩ := hdecAux dec_aux hdecA
          exact iota_ruleData_inr hΓ hcnp harityC (by omega) hpermAux hsrcAux hpreWF hmaj_ctor
  obtain ⟨hσRule, hisCongr, hctorCongr⟩ := hRuleData
  have hruleSub := (hrhsRedexEq.instLevel lsFun_d).substitution hσRule
  have hlhsRule : ((rhs₀.wkClosed.apps (fun v => .var v)){lsFun_d}).subst (Fin.append xs_pre fields_c) =
      (rhs₀{lsFun_d}).wkClosed.apps (Fin.append xs_pre fields_c) := by
    simp [Expr.instL_apps, Expr.subst_apps, Expr.wkClosed_subst, Expr.subst_var]
  have hrhsRule := iota_rhsRule_subst (ls₀ := ls₀) (l₀ := l₀) (lsFun_d := lsFun_d) (dec := dec) xs_pre fields_c
  rw [hlhsRule, hrhsRule] at hruleSub
  cases sSort <;> (
    obtain ⟨A, B, hf, harg, hT⟩ := Defeq.app_inv hruleSub.right
    have hfEq := apps_args_congr_iq L.hE hΓ
      ((HR₀.instL lsFun_d).term.wkClosed.apps xs_pre) _ is_rec hf hisCongr
    have hargEq := Defeq.retype L.hE hΓ hctorCongr harg
    have ⟨⟨_, hDom⟩, ⟨_, hCod⟩⟩ := Defeq.forallE_inv hfEq.regular.choose_spec
    have hBinst := Defeq.substitution_congr (hΓ.snoc ⟨_, hDom⟩)
      (SubstEq.extend (by simpa [Expr.subst_id] using hargEq) (SubstWF.id hΓ)) hCod
    have hsatStep := hT.symm.conv (Defeq.appDF hDom hCod hfEq hargEq hBinst)
    rw [hrecAppsSplit] at hsatStep
    exact Defeq.retype L.hE hΓ (hruleSub.trans hsatStep).symm hSatTy')

theorem sound_stepIota {W : World} {g : GenContextC} {Δ : Ctx}
    {n : Std.U32} {us : List Lvl} {args : List CVal}
    {d : DeclInfo} {np ni nm nmin : Std.Usize} {rules : alloc.vec.Vec env.Rule}
    {k : Bool} {induct : Std.U32} {m0 m1 m2 m3 : CVal}
    {c : Std.U32} {cus : List Lvl} {cargs : List CVal}
    {rule : env.Rule} {cd : DeclInfo} {cparent : Std.U32} {cparams fields : Std.Usize}
    {σ₀ : CEnv} {rhs r : CVal}
    (hdecl : W.decl n = some d)
    (hkind : d.kind = .Recursor np ni nm nmin rules k induct)
    (hlenUs : d.params.length = us.length)
    (hmaj : args[np.val + nm.val + nmin.val + ni.val]? = some m0)
    (ihIotaK : SoundnessMotive W g Δ (.iotaK k induct np.val m0 m1))
    (ihIotaEta : SoundnessMotive W g Δ (.iotaEta induct m1 m2))
    (ihWhnf : SoundnessMotive W g Δ (.whnf m2 m3))
    (ihIotaLit : SoundnessMotive W g Δ (.iotaLit m3 (.neutral (.const c cus .Constructor) cargs)))
    (hfind : rules.val.find? (·.ctor == c) = some rule)
    (hdeclC : W.decl c = some cd)
    (hkindC : cd.kind = .Constructor cparent cparams fields)
    (hfieldsEq : fields = rule.nfields)
    (hcargsLen : cargs.length = cparams.val + fields.val)
    (hroot : σ₀.IsRoot d.params us)
    (ihEval : SoundnessMotive W g Δ (.eval σ₀ rule.rhs rhs))
    (ihSpine : SoundnessMotive W g Δ (.applySpine rhs (args.take (np.val + nm.val + nmin.val) ++
      cargs.drop (cargs.length - rule.nfields.val) ++
      args.drop (np.val + nm.val + nmin.val + ni.val + 1)) r)) :
    SoundnessMotive W g Δ (.step (.neutral (.const n us .Recursor) args) r) := by
  have hm0Mem : m0 ∈ args := List.mem_of_getElem? hmaj
  have hruleMem : rule ∈ rules.val := List.mem_of_find?_eq_some hfind
  have hruleCtor : rule.ctor = c := by simpa [beq_iff_eq] using List.find?_some hfind
  -- Footprint plumbing for all sub-derivations
  have hfoot_ind : CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) induct :=
    .step (.ofKey (.inr (.neuHead .const))) (.recInduct hdecl hkind)
  have hfoot_m0 : ∀ x, CValNames W.node m0 x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) x :=
    fun _ hx => .ofKey (.inr (.neuSpine hm0Mem hx))
  have hfoot_m1 : ∀ x, CValNames W.node m1 x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) x := by
    intro x hx
    cases k with
    | false =>
      have h1 := ihIotaK.1 x hx
      exact cFootprint_bind (fun y hy => by
        rcases hy with hy | hy
        · exact .ofKey (.inl hy)
        · exact hfoot_m0 y hy) h1
    | true =>
      have h1 := ihIotaK.1 x hx
      exact cFootprint_bind (fun y hy => by
        rcases hy with hy | rfl | hy
        · exact .ofKey (.inl hy)
        · exact hfoot_ind
        · exact hfoot_m0 y hy) h1
  have hfoot_eta : ∀ x, Form.inputNames W Δ (.iotaEta induct m1 m2) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) x := by
    intro x hx; rcases hx with hx | rfl | hx
    · exact .ofKey (.inl hx)
    · exact hfoot_ind
    · exact hfoot_m1 x hx
  have hfoot_m2 : ∀ x, CValNames W.node m2 x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) x :=
    fun x hx => cFootprint_bind hfoot_eta (ihIotaEta.1 x hx)
  have hfoot_whnf : ∀ x, Form.inputNames W Δ (.whnf m2 m3) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact hfoot_m2 x hx
  have hfoot_m3 : ∀ x, CValNames W.node m3 x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) x :=
    fun x hx => cFootprint_bind hfoot_whnf (ihWhnf.1 x hx)
  have hfoot_lit : ∀ x, Form.inputNames W Δ (.iotaLit m3 (.neutral (.const c cus .Constructor) cargs)) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact hfoot_m3 x hx
  have hfoot_cargs : ∀ a ∈ cargs, ∀ x, CValNames W.node a x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) x :=
    fun _ ha x hx => cFootprint_bind hfoot_lit (ihIotaLit.1 x (.neuSpine ha hx))
  have hfoot_eval : ∀ x, Form.inputNames W Δ (.eval σ₀ rule.rhs rhs) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact (CEnvNames.of_isRoot hroot hx).elim
    · exact .step (.ofKey (.inr (.neuHead .const))) (.recRuleRhs hdecl hkind hruleMem hx)
  have hfoot_spine : ∀ x, Form.inputNames W Δ (.applySpine rhs (args.take (np.val + nm.val + nmin.val) ++
      cargs.drop (cargs.length - rule.nfields.val) ++
      args.drop (np.val + nm.val + nmin.val + ni.val + 1)) r) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) r)) x := by
    intro x hx
    rcases hx with hx | hx | ⟨v, hv, hvn⟩
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_eval (ihEval.1 x hx)
    · simp only [List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · exact .ofKey (.inr (.neuSpine (List.mem_of_mem_take hv) hvn))
      · exact hfoot_cargs v (List.mem_of_mem_drop hv) x hvn
      · exact .ofKey (.inr (.neuSpine (List.mem_of_mem_drop hv) hvn))
  refine ⟨fun x hx => cFootprint_bind hfoot_spine (ihSpine.1 x hx), ?_⟩
  intro L hL dep m Γ ρ e' hΓ hρ hloc hneuB hneuRep ⟨T₀, he'Ty⟩
  have hLeta := hL.mono hfoot_eta
  have hLwhnf := hL.mono hfoot_whnf
  have hLlit := hL.mono hfoot_lit
  have hLeval := hL.mono hfoot_eval
  have hLsp := hL.mono hfoot_spine
  have hargsB : ∀ a ∈ args, a.Below dep := by cases hneuB with | neutral _ h => exact h
  cases hneuRep with
  | @neutral _ _ h' args' hhRep hlenArgs hargsRep =>
    cases hhRep with
    | @const _ _ _ occN rcN lvN tN hresN hcoN hlsN hdenN =>
      obtain ⟨rcN', hndN, _, _, hcoN', _, _, _, _, _, _, _, hrecN, _⟩ :=
        hL.declSound n d occN hdecl hresN
      rw [hcoN] at hcoN'; cases hcoN'
      obtain ⟨ι, η, sSort, dec, occInd, hpsLen, hrcN, hdec, hresInd, hcoInd,
        hnp, hni, hnm, hnmin, hkInfo, hrules⟩ := hrecN np ni nm nmin rules k induct hkind
      rcases hrcN with rfl
      have hlvNLen : lvN.length = d.params.length := by rw [← hlsN.length_eq, hlenUs]
      let lsFun_d : Param d.params.length → Level L.ps.length := fun j => lvN[j.val]'(by omega)
      let ls₀ : Fin ι.nlevels → Level d.params.length := fun j =>
        if hop : dec.onlyProp then
          .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
        else
          .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
      let l₀ : Level d.params.length :=
        if hop : dec.onlyProp then .zero
        else .param ⟨0, by simp [hop] at hpsLen; omega⟩
      let HR₀ : HeadSpec L.ζ d.params.length :=
        Leap.EndStatement.recrHeadSpecWithPerm L.E η sSort ls₀ l₀ dec
      have htN_eq : tN = (HR₀.instL lsFun_d).term := iota_head (L := L) hdec hpsLen hlvNLen hdenN
      rw [htN_eq] at he'Ty
      -- Compute arity & prefix lengths
      have hcasesEnd : ι.casesEnd = np.val + nm.val + nmin.val := by
        dsimp only [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have hrecrEnd : ι.recrEnd sSort = np.val + nm.val + nmin.val + ni.val + 1 := by
        dsimp only [IndSig.recrEnd]; omega
      have hmajLt : np.val + nm.val + nmin.val + ni.val < args.length := (List.getElem?_eq_some_iff.mp hmaj).1
      have hm0Eq : args[np.val + nm.val + nmin.val + ni.val]'hmajLt = m0 := (List.getElem?_eq_some_iff.mp hmaj).2
      have hsatLe : ι.recrEnd sSort ≤ args'.length := by omega
      have hsplit : args' = args'.take (ι.recrEnd sSort) ++ args'.drop (ι.recrEnd sSort) :=
        (List.take_append_drop (ι.recrEnd sSort) args').symm
      have he'Split : L.E[Γ] ⊢ applyArgs (applyArgs (HR₀.instL lsFun_d).term.wkClosed (args'.take (ι.recrEnd sSort)))
          (args'.drop (ι.recrEnd sSort)) : T₀ := by
        rwa [← applyArgs_append, ← hsplit]
      obtain ⟨⟨T_sat, hSatTy⟩, _⟩ := applyArgs_typed_parts he'Split
      let xs_rec : Fin (ι.recrEnd sSort) → Expr L.ζ L.ps.length m :=
        fun j => args'[j.val]'(by have := j.isLt; omega)
      have happs_rec : applyArgs (HR₀.instL lsFun_d).term.wkClosed (args'.take (ι.recrEnd sSort)) =
          (HR₀.instL lsFun_d).term.wkClosed.apps xs_rec := by
        have hlenSat : (args'.take (ι.recrEnd sSort)).length = ι.recrEnd sSort := by simp; omega
        rw [applyArgs_eq_apps _ _ hlenSat]
        congr 1; funext j; simp [xs_rec]
      have hSatTy' : L.E[Γ] ⊢ (HR₀.instL lsFun_d).term.wkClosed.apps xs_rec : T_sat := by
        rwa [← happs_rec]
      -- Extract `SubstWF` for `xs_rec` in `(HR₀.instL lsFun_d).tele`!
      have hxs_rec_wf : L.E[Γ] ⊢ xs_rec ⊣ (HR₀.instL lsFun_d).tele :=
        lam_wkClosed_apps_substWF_iq L.hE hΓ _ _ xs_rec hSatTy'
      let xs_pre : Fin ι.casesEnd → Expr L.ζ L.ps.length m :=
        fun j => args'[j.val]'(by have := j.isLt; omega)
      let ps_rec : Fin ι.nparams → Expr L.ζ L.ps.length m :=
        fun p => args'[p.val]'(by have := p.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd] at hcasesEnd; omega)
      let is_rec : Fin (ι.allNindices sSort) → Expr L.ζ L.ps.length m :=
        fun i => args'[ι.casesEnd + i.val]'(by have := i.isLt; omega)
      let maj_rec : Expr L.ζ L.ps.length m :=
        args'[ι.casesEnd + ι.allNindices sSort]'(by omega)
      obtain ⟨hpreWF, hmajTy⟩ := iota_arguments (L := L) (Γ := Γ) (sSort := sSort) (dec := dec)
        (ls₀ := ls₀) (l₀ := l₀) (lsFun_d := lsFun_d) args' hsatLe hxs_rec_wf
      -- Chain `ihIotaK`, `ihIotaEta`, `ihWhnf`, `ihIotaLit` on `maj_rec`!
      have hm0Rep : RepC W L Γ ρ m0 maj_rec := by
        have h := hargsRep (np.val + nm.val + nmin.val + ni.val) hmajLt
        have hidxEq : ι.casesEnd + ι.allNindices sSort = np.val + nm.val + nmin.val + ni.val := by omega
        simpa [maj_rec, hidxEq, hm0Eq] using h
      have hstepK := iota_k_major (η := η) (sSort := sSort) (np := np) (ls := ls₀{lsFun_d})
        (ps_rec := ps_rec) (is_rec := is_rec) hL hΓ hρ hloc hfoot_ind hfoot_m0 hresInd hcoInd hnp
        (fun h => ⟨(hkInfo h).1, (hkInfo h).2.2.1⟩) ihIotaK (hargsB m0 hm0Mem) hm0Rep hmajTy
      obtain ⟨hm1B, m1', hm1Rep, hmaj_m1⟩ := hstepK
      obtain ⟨hm2B, m2', hm2Rep, hm1_m2⟩ :=
        ihIotaEta.2 L hLeta dep Γ ρ m1' hΓ hρ hloc hm1B hm1Rep ⟨_, hmaj_m1.right⟩
      have hmaj_m2 := hmaj_m1.trans (hm1_m2 _ hmaj_m1.right)
      obtain ⟨hm3B, m3', hm3Rep, hm2_m3⟩ :=
        ihWhnf.2 L hLwhnf dep Γ ρ m2' hΓ hρ hloc hm2B hm2Rep ⟨_, hmaj_m2.right⟩
      have hmaj_m3 := hmaj_m2.trans (hm2_m3 _ hmaj_m2.right)
      obtain ⟨hctorB, ctorApp', hctorRep, hm3_ctor⟩ :=
        ihIotaLit.2 L hLlit dep Γ ρ m3' hΓ hρ hloc hm3B hm3Rep ⟨_, hmaj_m3.right⟩
      have hmaj_ctor : L.E[Γ] ⊢ maj_rec ≡ ctorApp' :
          (L.E.get η).block.sortType η sSort (ls₀{lsFun_d}) ps_rec is_rec :=
        hmaj_m3.trans (hm3_ctor _ hmaj_m3.right)
      -- Unpack `hrules rule hruleMem` and `hctorRep`!
      obtain ⟨c_rule, occC, rhs₀, hrnfields, hresC_rule, hcoC_rule, hrhsDen, hrhsPT, hrhsPiTy, hrhsRedexEq⟩ :=
        hrules rule hruleMem
      rw [hruleCtor] at hresC_rule
      have hcargsB : ∀ a ∈ cargs, a.Below dep := by cases hctorB with | neutral _ h => exact h
      cases hctorRep with
      | @neutral _ _ tC cargs' hcHead hlenCargs hcargsRep =>
        cases hcHead with
        | @const _ _ _ occC' rcC' lvC tC' hresC' hcoC' _ hdenC' =>
          rw [hresC_rule] at hresC'; cases hresC'
          -- Extract fields slice `fields_c` from `cargs'` and build `hσRule` + index/major congruences!
          have hdropIdx : cargs.length - rule.nfields.val = cparams.val := by
            rw [hcargsLen, hfieldsEq]; omega
          have harityC : ι.allCtorArity sSort c_rule = fields.val := by
            rw [← hrnfields, hfieldsEq]
          let fields_c : Fin (ι.allCtorArity sSort c_rule) → Expr L.ζ L.ps.length m :=
            fun j => cargs'[cparams.val + j.val]'(by have := j.isLt; omega)
          have hrecAppsSplit : (((HR₀.instL lsFun_d).term.wkClosed.apps xs_pre).apps is_rec).app maj_rec =
              (HR₀.instL lsFun_d).term.wkClosed.apps xs_rec := by
            rw [← Expr.apps_append, Expr.apps_last]
            congr 1
            congr 1; funext w
            cases w using Fin.addCases with
            | left p => simp [Fin.append_left, xs_pre, xs_rec]
            | right i => simp [Fin.append_right, is_rec, xs_rec]
          have hredexEq := iota_redex (η := η) (sSort := sSort) (c_rule := c_rule)
            (dec := dec) (ls₀ := ls₀) (l₀ := l₀) (lsFun_d := lsFun_d) (xs_pre := xs_pre)
            (is_rec := is_rec) hL hΓ hcoC_rule hdeclC hkindC hresC_rule hcoC' hdenC' hdec
            harityC (by omega) hpreWF hmaj_ctor hrhsRedexEq hSatTy' hrecAppsSplit
          -- Evaluate `(σ₀, rule.rhs, rhs)` via `ihEval`!
          have hrhsTy0 : L.E[Γ] ⊢ (rhs₀{lsFun_d}).subst Fin.elim0 :
              ((Leap.EndStatement.publicRuleRedexPiType L.E η ls₀ l₀ dec sSort c_rule){lsFun_d}).wkClosed := by
            rw [subst_closed_elim0_iq]
            exact (hrhsPiTy.instLevel lsFun_d).wkClosed
          obtain ⟨hrhsB, rhs', hrhsRep, hrhsEq⟩ :=
            ihEval.2 L hLeval dep Γ ρ d.params hndN 0 .nil (fun _ => none) lsFun_d Fin.elim0 rhs₀
              hΓ hρ hloc (CEnv.Below.of_isRoot hroot) FreeMapSound.empty (CEnvRepOn.of_isRoot hndN hroot hlvNLen hlsN _)
              hrhsDen hrhsPT ⟨_, hrhsTy0⟩
          have hrhsEq' : L.E[Γ] ⊢ (rhs₀{lsFun_d}).wkClosed ≡ rhs' :
              ((Leap.EndStatement.publicRuleRedexPiType L.E η ls₀ l₀ dec sSort c_rule){lsFun_d}).wkClosed := by
            have h1 := hrhsEq _ hrhsTy0
            rwa [subst_closed_elim0_iq] at h1
          -- Assemble the spine `args.take (np + nm + nmin) ++ cargs.drop (cargs.length - rule.nfields) ++ args.drop satLen`!
          let ruleArgs' := args'.take (np.val + nm.val + nmin.val) ++
            cargs'.drop (cargs'.length - rule.nfields.val)
          have hruleArgsLen : ruleArgs'.length = ι.casesEnd + ι.allCtorArity sSort c_rule := by
            simp only [ruleArgs', List.length_append, List.length_take, List.length_drop]
            omega
          have hruleAppsEq : (rhs₀{lsFun_d}).wkClosed.apps (Fin.append xs_pre fields_c) =
              applyArgs (rhs₀{lsFun_d}).wkClosed ruleArgs' := by
            rw [applyArgs_eq_apps _ _ hruleArgsLen]
            congr 1; funext v
            cases v using Fin.addCases with
            | left p =>
              simp only [Fin.append_left, xs_pre, ruleArgs']
              rw [List.getElem_append_left (by simp; omega)]
              simp
            | right j =>
              simp only [Fin.append_right, fields_c, ruleArgs']
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_take, Nat.min_eq_left (show np.val + nm.val + nmin.val ≤ args'.length by omega),
                List.getElem_drop, Fin.val_natAdd]
              congr 1; omega
          have hheadEq : L.E[Γ] ⊢ applyArgs (HR₀.instL lsFun_d).term.wkClosed (args'.take (ι.recrEnd sSort)) ≡
              applyArgs rhs' ruleArgs' : T_sat := by
            rw [happs_rec]
            have h1 : L.E[Γ] ⊢ applyArgs (rhs₀{lsFun_d}).wkClosed ruleArgs' ≡
                applyArgs rhs' ruleArgs' : T_sat :=
              Defeq.applyArgs_head_congr L.hE hΓ hrhsEq' (by rw [← hruleAppsEq]; exact hredexEq.right)
            exact hredexEq.trans (by rw [hruleAppsEq]; exact h1)
          let fullArgs' := ruleArgs' ++ args'.drop (np.val + nm.val + nmin.val + ni.val + 1)
          have hfullHead : L.E[Γ] ⊢ applyArgs (HR₀.instL lsFun_d).term.wkClosed args' ≡
              applyArgs rhs' fullArgs' : T₀ := by
            have hsh := Defeq.applyArgs_head_congr L.hE hΓ hheadEq he'Split
            rw [← applyArgs_append, ← hsplit] at hsh
            simpa only [fullArgs', hrecrEnd, applyArgs_append] using hsh
          have hfullB : ∀ a ∈ args.take (np.val + nm.val + nmin.val) ++
              cargs.drop (cargs.length - rule.nfields.val) ++
              args.drop (np.val + nm.val + nmin.val + ni.val + 1), a.Below dep := by
            intro a ha
            simp only [List.mem_append] at ha
            rcases ha with (ha | ha) | ha
            · exact hargsB a (List.mem_of_mem_take ha)
            · exact hcargsB a (List.mem_of_mem_drop ha)
            · exact hargsB a (List.mem_of_mem_drop ha)
          have hfullRep : List.Forall₂ (RepC W L Γ ρ)
              (args.take (np.val + nm.val + nmin.val) ++
                cargs.drop (cargs.length - rule.nfields.val) ++
                args.drop (np.val + nm.val + nmin.val + ni.val + 1)) fullArgs' := by
            have ha : List.Forall₂ (RepC W L Γ ρ) args args' :=
              List.forall₂_iff_get.mpr ⟨hlenArgs, fun j hj _ => hargsRep j hj⟩
            have hc : List.Forall₂ (RepC W L Γ ρ) cargs cargs' :=
              List.forall₂_iff_get.mpr ⟨hlenCargs, fun j hj _ => hcargsRep j hj⟩
            unfold fullArgs' ruleArgs'
            rw [hlenCargs]
            exact List.rel_append (List.rel_append (List.forall₂_take _ ha) (List.forall₂_drop _ hc))
              (List.forall₂_drop _ ha)
          obtain ⟨hrB, r', hrRep, hspEq⟩ :=
            ihSpine.2 L hLsp dep Γ ρ rhs' fullArgs' hΓ hρ hloc hrhsB hfullB hrhsRep hfullRep ⟨T₀, hfullHead.right⟩
          refine ⟨hrB, r', hrRep, fun T hT => ?_⟩
          rw [htN_eq] at hT ⊢
          have hTsplit : L.E[Γ] ⊢ applyArgs (applyArgs (HR₀.instL lsFun_d).term.wkClosed
              (args'.take (ι.recrEnd sSort))) (args'.drop (ι.recrEnd sSort)) : T := by
            rwa [← applyArgs_append, ← hsplit]
          have hsh := Defeq.applyArgs_head_congr L.hE hΓ hheadEq hTsplit
          rw [← applyArgs_append, ← hsplit] at hsh
          have hsh' : L.E[Γ] ⊢ applyArgs (HR₀.instL lsFun_d).term.wkClosed args' ≡
              applyArgs rhs' fullArgs' : T := by
            simpa only [fullArgs', hrecrEnd, applyArgs_append] using hsh
          exact hsh'.trans (hspEq T hsh'.right)

end Layered.Nbe.Sound
