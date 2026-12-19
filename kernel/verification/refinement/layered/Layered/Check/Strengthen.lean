import Layered.Check.Replays
import Layered.Check.StrengthenCore

/-!
# Strengthening `Replays`, `ConvReplays` and `WhnfCert`

`derives_strengthen_stage1` (`StrengthenCore`) lifted to the replay certificates.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! #### `Replays`, `ConvReplays`, and `WhnfCert` wrappers for B3-Opt1 -/

/-- Local-table sub-closure at context `c`: `T₀ c` retains all `F_ok`-indexed locals from `T c`
(with masked types) and guarantees clean types and clean optional values. -/
structure LocalTableSubClosed (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (c : Nat) (T₀ T : LocalTable) : Prop where
  index_closed : ∀ lid l, T c lid = some l → F_ok l.index →
    T₀ c lid = some (maskLocal W₀ S_new F_ok l)
  clean_ty : ∀ lid l, T c lid = some l → F_ok l.index → CleanVal W₀ S_new F_ok l.ty
  clean_val : ∀ lid l e, T c lid = some l → F_ok l.index → l.value = some e →
    CleanTerm W₀ S_new F_ok e

mutual
private theorem cleanVal_maskWorld_iff (W : World) (S_drop : Std.U32 → Bool) (F_ok : Nat → Prop) :
    ∀ v : CVal, CleanVal (maskWorld W S_drop) S_drop F_ok v ↔ CleanVal W S_drop F_ok v
  | .neutral h args => and_congr (cleanHead_maskWorld_iff W S_drop F_ok h)
      (cleanSpine_maskWorld_iff W S_drop F_ok args)
  | .lam _ (.mk _ cs) _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      and_congr
        (cleanCells_maskWorld_iff W S_drop F_ok _ _
          (fun _ => not_congr (avoids_world_eq (W₁ := (maskWorld W S_drop)) (W₂ := W) rfl)) 0 cs)
        (cleanCells_maskWorld_iff W S_drop F_ok _ _
          (fun _ => not_congr (avoids_world_eq (W₁ := (maskWorld W S_drop)) (W₂ := W) rfl)) 0 cs)
  | .pi _ (.mk _ cs) _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      and_congr
        (cleanCells_maskWorld_iff W S_drop F_ok _ _
          (fun _ => not_congr (avoids_world_eq (W₁ := (maskWorld W S_drop)) (W₂ := W) rfl)) 0 cs)
        (cleanCells_maskWorld_iff W S_drop F_ok _ _
          (fun _ => not_congr (avoids_world_eq (W₁ := (maskWorld W S_drop)) (W₂ := W) rfl)) 0 cs)
  | .lamType d (.mk _ cs) _ =>
    and_congr (cleanVal_maskWorld_iff W S_drop F_ok d)
      (and_congr_right fun _ =>
        cleanCells_maskWorld_iff W S_drop F_ok _ _
          (fun _ => not_congr (avoids_world_eq (W₁ := (maskWorld W S_drop)) (W₂ := W) rfl)) 0 cs)
  | .sort _ => Iff.rfl
  | .nat _ => Iff.rfl
  | .str _ => Iff.rfl
  | .unused => Iff.rfl

private theorem cleanHead_maskWorld_iff (W : World) (S_drop : Std.U32 → Bool) (F_ok : Nat → Prop) :
    ∀ h : CHead, CleanHead (maskWorld W S_drop) S_drop F_ok h ↔ CleanHead W S_drop F_ok h
  | .rigid _ ty => cleanVal_maskWorld_iff W S_drop F_ok ty
  | .loc _ _ ty _ => and_congr_right fun _ => and_congr_left fun _ => cleanVal_maskWorld_iff W S_drop F_ok ty
  | .const _ _ _ => Iff.rfl
  | .proj _ _ recv => and_congr_right fun _ => cleanVal_maskWorld_iff W S_drop F_ok recv
  | .stuck fn => cleanVal_maskWorld_iff W S_drop F_ok fn

private theorem cleanSpine_maskWorld_iff (W : World) (S_drop : Std.U32 → Bool) (F_ok : Nat → Prop) :
    ∀ sp : List CVal, CleanSpine (maskWorld W S_drop) S_drop F_ok sp ↔ CleanSpine W S_drop F_ok sp
  | [] => Iff.rfl
  | a :: rest => and_congr (cleanVal_maskWorld_iff W S_drop F_ok a)
      (cleanSpine_maskWorld_iff W S_drop F_ok rest)

private theorem cleanCells_maskWorld_iff (W : World) (S_drop : Std.U32 → Bool) (F_ok : Nat → Prop)
    (P₁ P₂ : Nat → Prop) (hP : ∀ k, P₁ k ↔ P₂ k) : ∀ (k : Nat) (cs : List (Option CVal)),
    CleanCellsFor (maskWorld W S_drop) S_drop F_ok P₁ k cs ↔ CleanCellsFor W S_drop F_ok P₂ k cs
  | _, [] => Iff.rfl
  | k, none :: rest => cleanCells_maskWorld_iff W S_drop F_ok P₁ P₂ hP (k + 1) rest
  | k, some a :: rest => and_congr (imp_congr (hP k) (cleanVal_maskWorld_iff W S_drop F_ok a))
      (cleanCells_maskWorld_iff W S_drop F_ok P₁ P₂ hP (k + 1) rest)
end

/-- Masking declarations leaves `CleanVal`, which reads only `W.node` and `W.known`, unchanged. -/
theorem cleanVal_maskWorld {W : World} {S_drop : Std.U32 → Bool} {F_ok : Nat → Prop} {v : CVal} :
    CleanVal (maskWorld W S_drop) S_drop F_ok v ↔ CleanVal W S_drop F_ok v :=
  cleanVal_maskWorld_iff W S_drop F_ok v

mutual
private theorem maskVal_maskWorld_eq (W : World) (S_drop : Std.U32 → Bool) (F_ok : Nat → Prop) :
    ∀ v : CVal, maskVal (maskWorld W S_drop) S_drop F_ok v = maskVal W S_drop F_ok v
  | .neutral h args => by
    simp only [maskVal, maskHead_maskWorld_eq W S_drop F_ok h, maskSpine_maskWorld_eq W S_drop F_ok args]
  | .lam _ (.mk _ cs) _ => by
    simp only [maskVal, maskEnv, maskCells_maskWorld_eq W S_drop F_ok cs]
  | .pi _ (.mk _ cs) _ => by
    simp only [maskVal, maskEnv, maskCells_maskWorld_eq W S_drop F_ok cs]
  | .lamType d (.mk _ cs) _ => by
    simp only [maskVal, maskEnv, maskVal_maskWorld_eq W S_drop F_ok d,
      maskCells_maskWorld_eq W S_drop F_ok cs]
  | .sort _ => rfl
  | .nat _ => rfl
  | .str _ => rfl
  | .unused => rfl

private theorem maskHead_maskWorld_eq (W : World) (S_drop : Std.U32 → Bool) (F_ok : Nat → Prop) :
    ∀ h : CHead, maskHead (maskWorld W S_drop) S_drop F_ok h = maskHead W S_drop F_ok h
  | .rigid _ ty => by simp only [maskHead, maskVal_maskWorld_eq W S_drop F_ok ty]
  | .loc _ _ ty _ => by simp only [maskHead, maskVal_maskWorld_eq W S_drop F_ok ty]
  | .const _ _ _ => rfl
  | .proj _ _ recv => by simp only [maskHead, maskVal_maskWorld_eq W S_drop F_ok recv]
  | .stuck fn => by simp only [maskHead, maskVal_maskWorld_eq W S_drop F_ok fn]

private theorem maskSpine_maskWorld_eq (W : World) (S_drop : Std.U32 → Bool) (F_ok : Nat → Prop) :
    ∀ sp : List CVal, maskSpine (maskWorld W S_drop) S_drop F_ok sp = maskSpine W S_drop F_ok sp
  | [] => rfl
  | a :: rest => by
    simp only [maskSpine, maskVal_maskWorld_eq W S_drop F_ok a, maskSpine_maskWorld_eq W S_drop F_ok rest]

private theorem maskCells_maskWorld_eq (W : World) (S_drop : Std.U32 → Bool) (F_ok : Nat → Prop) :
    ∀ cs : List (Option CVal),
      maskCells (maskWorld W S_drop) S_drop F_ok cs = maskCells W S_drop F_ok cs
  | [] => rfl
  | none :: rest => by simp only [maskCells, maskCells_maskWorld_eq W S_drop F_ok rest]
  | some a :: rest => by
    simp only [maskCells, maskCells_maskWorld_eq W S_drop F_ok rest]
    congr 1
    by_cases ha : CleanVal W S_drop F_ok a
    · have ha' : CleanVal (maskWorld W S_drop) S_drop F_ok a := (cleanVal_maskWorld_iff W S_drop F_ok a).mpr ha
      simp [ha, ha', maskVal_maskWorld_eq W S_drop F_ok a]
    · have ha' : ¬ CleanVal (maskWorld W S_drop) S_drop F_ok a := fun h => ha ((cleanVal_maskWorld_iff W S_drop F_ok a).mp h)
      simp [ha, ha']
end

theorem maskVal_maskWorld (W : World) (S_drop : Std.U32 → Bool) (F_ok : Nat → Prop) (v : CVal) :
    maskVal (maskWorld W S_drop) S_drop F_ok v = maskVal W S_drop F_ok v :=
  maskVal_maskWorld_eq W S_drop F_ok v

/-- The masked world is a sub-world of the world it masks. -/
theorem maskWorld_extends (W : World) (S_drop : Std.U32 → Bool) : WorldExtends (maskWorld W S_drop) W where
  node _ _ h := h
  srcLevel _ _ h := h
  level _ _ h := h
  decl n d h := by
    simp only [maskWorld] at h
    split at h
    · cases h
    · exact h
  known := rfl
  natOp _ _ h := h
  authorized _ h := h

theorem maskLocal_maskWorld (W : World) (S_drop : Std.U32 → Bool) (F_ok : Nat → Prop) (l : LocalCode) :
    maskLocal (maskWorld W S_drop) S_drop F_ok l = maskLocal W S_drop F_ok l := by
  simp only [maskLocal, maskVal_maskWorld_eq W S_drop F_ok]

theorem cleanInputs_maskWorld (W : World) (S_drop : Std.U32 → Bool) (F_ok : Nat → Prop) (f : Form) :
    CleanInputs (maskWorld W S_drop) S_drop F_ok f ↔ CleanInputs W S_drop F_ok f := by
  have hv := cleanVal_maskWorld_iff W S_drop F_ok
  have hh := cleanHead_maskWorld_iff W S_drop F_ok
  have hsp := cleanSpine_maskWorld_iff W S_drop F_ok
  have hce : ∀ e σ, CleanEnvFor (maskWorld W S_drop) S_drop F_ok e σ ↔ CleanEnvFor W S_drop F_ok e σ := by
    intro e σ
    simp only [cleanEnvFor_iff, avoids_world_eq (W₁ := (maskWorld W S_drop)) (W₂ := W) rfl, hv]
  have hcb : ∀ b σ, CleanEnvForBody (maskWorld W S_drop) S_drop F_ok b σ ↔ CleanEnvForBody W S_drop F_ok b σ := by
    intro b σ
    simp only [cleanEnvForBody_iff, avoids_world_eq (W₁ := (maskWorld W S_drop)) (W₂ := W) rfl, hv]
  have ht : ∀ e, CleanTerm (maskWorld W S_drop) S_drop F_ok e ↔ CleanTerm W S_drop F_ok e := fun _ => Iff.rfl
  have hs : StringKnownClean (maskWorld W S_drop) S_drop ↔ StringKnownClean W S_drop := Iff.rfl
  cases f <;> simp only [CleanInputs, hv, hh, hsp, hce, hcb, ht, hs]

theorem cleanOutputs_maskWorld (W : World) (S_drop : Std.U32 → Bool) (F_ok : Nat → Prop) (f : Form) :
    CleanOutputs (maskWorld W S_drop) S_drop F_ok f ↔ CleanOutputs W S_drop F_ok f := by
  have hv := cleanVal_maskWorld_iff W S_drop F_ok
  cases f <;> simp only [CleanOutputs, hv]

theorem replays_strengthen_stage1 {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) (hKnown : KnownClean W₀ S_new)
    {T₀ T : LocalTable} {Δ : Ctx}
    (hT : LocalTableSubClosed W₀ S_new F_ok Δ.context T₀ T)
    {f : Form} (h : Replays W T Δ f) (hin : CleanInputs W₀ S_new F_ok f) :
    CleanOutputs W₀ S_new F_ok f ∧ Replays W₀ T₀ Δ (maskForm W₀ S_new F_ok f) := by
  have hcur : LocalsSubClosed W₀ S_new F_ok { Δ with locals := T₀ Δ.context } { Δ with locals := T Δ.context } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hT.index_closed, hT.clean_ty, hT.clean_val⟩
  have hout := (derives_strengthen_stage1 hSub hKnown
    (h { Δ with locals := T Δ.context } ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩) hcur hin).1
  refine ⟨hout, fun Δ' hf => ?_⟩
  have hctx : Δ'.context = Δ.context := hf.2.2.2.2.2
  have hfT : OFrame T Δ (.dependent Δ.context) { Δ' with locals := T Δ'.context } :=
    ⟨fun _ => rfl, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hctx⟩
  have hLoc : LocalsSubClosed W₀ S_new F_ok Δ' { Δ' with locals := T Δ'.context } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      fun lid l hl hfi => by rw [hf.1 lid, hctx]; exact hT.index_closed lid l (hctx ▸ hl) hfi,
      fun lid l hl hfi => hT.clean_ty lid l (hctx ▸ hl) hfi,
      fun lid l e hl hfi hv => hT.clean_val lid l e (hctx ▸ hl) hfi hv⟩
  exact (derives_strengthen_stage1 hSub hKnown (h _ hfT) hLoc hin).2

theorem convReplays_strengthen_stage1 {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) (hKnown : KnownClean W₀ S_new)
    {T₀ T : LocalTable} {Δ : Ctx}
    (hT : LocalTableSubClosed W₀ S_new F_ok Δ.context T₀ T)
    {a b : CVal} (h : ConvReplays W T Δ a b)
    (ha : CleanVal W₀ S_new F_ok a) (hb : CleanVal W₀ S_new F_ok b) :
    ConvReplays W₀ T₀ Δ (maskVal W₀ S_new F_ok a) (maskVal W₀ S_new F_ok b) := fun Δ' hf => by
  have hctx : Δ'.context = Δ.context := hf.2.2.2.2.2
  have hfT : OFrame T Δ (.dependent Δ.context) { Δ' with locals := T Δ'.context } :=
    ⟨fun _ => rfl, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hctx⟩
  have hLoc : LocalsSubClosed W₀ S_new F_ok Δ' { Δ' with locals := T Δ'.context } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      fun lid l hl hfi => by rw [hf.1 lid, hctx]; exact hT.index_closed lid l (hctx ▸ hl) hfi,
      fun lid l hl hfi => hT.clean_ty lid l (hctx ▸ hl) hfi,
      fun lid l e hl hfi hv => hT.clean_val lid l e (hctx ▸ hl) hfi hv⟩
  rcases h _ hfT with hd | hd
  · exact .inl (derives_strengthen_stage1 hSub hKnown hd hLoc ⟨ha, hb⟩).2
  · exact .inr (derives_strengthen_stage1 hSub hKnown hd hLoc ⟨hb, ha⟩).2

theorem whnfCert_strengthen_stage1 {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) (hKnown : KnownClean W₀ S_new)
    {T₀ T : LocalTable} {Δ : Ctx}
    (hT : LocalTableSubClosed W₀ S_new F_ok Δ.context T₀ T)
    {e w : Std.U32} (h : WhnfCert W T Δ e w)
    (he : CleanTerm W₀ S_new F_ok e) (hw : CleanTerm W₀ S_new F_ok w) :
    WhnfCert W₀ T₀ Δ e w := by
  obtain ⟨τe, ue, τw, uw, a, b, hInfE, hWhE, hInfW, hWhW, hEvE, hEvW, hConv⟩ := h
  obtain ⟨cτe, hInfE'⟩ := replays_strengthen_stage1 hSub hKnown hT hInfE ⟨cleanEnvFor_empty _ _ _ _, he⟩
  obtain ⟨_, hWhE'⟩ := replays_strengthen_stage1 hSub hKnown hT hWhE cτe
  obtain ⟨cτw, hInfW'⟩ := replays_strengthen_stage1 hSub hKnown hT hInfW ⟨cleanEnvFor_empty _ _ _ _, hw⟩
  obtain ⟨_, hWhW'⟩ := replays_strengthen_stage1 hSub hKnown hT hWhW cτw
  obtain ⟨ca, hEvE'⟩ := replays_strengthen_stage1 hSub hKnown hT hEvE ⟨cleanEnvFor_empty _ _ _ _, he⟩
  obtain ⟨cb, hEvW'⟩ := replays_strengthen_stage1 hSub hKnown hT hEvW ⟨cleanEnvFor_empty _ _ _ _, hw⟩
  exact ⟨maskVal W₀ S_new F_ok τe, ue, maskVal W₀ S_new F_ok τw, uw,
    maskVal W₀ S_new F_ok a, maskVal W₀ S_new F_ok b,
    hInfE', hWhE', hInfW', hWhW', hEvE', hEvW',
    convReplays_strengthen_stage1 hSub hKnown hT hConv ca cb⟩


end Layered.Check
