import Layered.Nbe.KnownTransport
import Layered.Nbe.LitModes

/-!
# Literal-free derivations under a different `known` table

A derivation whose inputs, frame and rows hold no literal of the gated kinds produces outputs with none, and
holds unchanged in the world whose `known` table differs only in the gated slots: the slots read by the numeral
and string rules. `Derives.lit_transport`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

section Helpers
variable {W : World} {g : LitGate} {F : Nat → Prop}

theorem LitSpine.get {xs : List CVal} {i : Nat} {x : CVal} (h : LitSpine W g F xs) (hx : xs[i]? = some x) :
    LitVal W g F x :=
  litSpine_iff.mp h x (List.mem_of_getElem? hx)

theorem LitSpine.append {xs ys : List CVal} (h1 : LitSpine W g F xs) (h2 : LitSpine W g F ys) :
    LitSpine W g F (xs ++ ys) :=
  litSpine_iff.mpr fun x hx => (List.mem_append.mp hx).elim (litSpine_iff.mp h1 x) (litSpine_iff.mp h2 x)

theorem LitSpine.split_last {xs : List CVal} {a : CVal} (h : LitSpine W g F (xs ++ [a])) :
    LitSpine W g F xs ∧ LitVal W g F a :=
  ⟨litSpine_iff.mpr fun x hx => litSpine_iff.mp h x (List.mem_append_left _ hx),
    litSpine_iff.mp h a (List.mem_append_right _ (List.mem_singleton_self a))⟩

theorem LitSpine.take {xs : List CVal} (h : LitSpine W g F xs) (n : Nat) : LitSpine W g F (xs.take n) :=
  litSpine_iff.mpr fun x hx => litSpine_iff.mp h x (List.mem_of_mem_take hx)

theorem LitSpine.drop {xs : List CVal} (h : LitSpine W g F xs) (n : Nat) : LitSpine W g F (xs.drop n) :=
  litSpine_iff.mpr fun x hx => litSpine_iff.mp h x (List.mem_of_mem_drop hx)

theorem Named.lit {n : Std.U32} {us : List Lvl} {v : CVal} (h : W.Named n us v) : LitVal W g F v := by
  obtain ⟨c, -, rfl⟩ := h; exact ⟨trivial, trivial⟩

theorem IsRoot.lit {σ : CEnv} {ps : List Std.U32} {us : List Lvl} {e : Std.U32} (h : σ.IsRoot ps us) :
    LitEnvFor W g F e σ :=
  litEnvFor_of_isRoot h

theorem NatCtor.lit (hg : g.nat = false) {k : Nat} {c : CVal} (h : NatCtor W k c) : LitVal W g F c := by
  cases k with
  | zero => obtain ⟨z, -, hz⟩ := h; exact Named.lit hz
  | succ k => obtain ⟨s, -, cls, -, rfl⟩ := h; exact ⟨trivial, hg, trivial⟩

theorem LitVal.rigidVar {d : CVal} (k : Nat) (h : LitVal W g F d) : LitVal W g F (CVal.rigidVar k d) := by
  simp only [CVal.rigidVar, LitVal, LitHead, LitSpine]; exact ⟨h, trivial⟩

theorem NatPredV.lit {x px : CVal} (h : NatPredV W x px) (hx : LitVal W g F x) : LitVal W g F px := by
  unfold NatPredV at h
  split at h
  · subst h; exact hx
  · obtain ⟨-, rfl⟩ := h; exact hx.2.1
  · exact h.elim

def LitTagImp (W : World) (g : LitGate) (F : Nat → Prop) : (k : TagKind) → k.Code → k.Code → Prop
  | .val, c, c' => LitVal W g F c → LitVal W g F c'
  | .head, c, c' => LitHead W g F c → LitHead W g F c'
  | .spine, c, c' => LitSpine W g F c → LitSpine W g F c'
  | .env, c, c' => ∀ e, (LitEnvFor W g F e c → LitEnvFor W g F e c') ∧ (LitEnvForBody W g F e c → LitEnvForBody W g F e c')
  | .cells, c, c' => ∀ (P : Nat → Prop) k, LitCellsFor W g F P k c → LitCellsFor W g F P k c'

theorem litTag_tagRel {P : Std.U32 → nbe.Class → Prop} {k : TagKind} {c c' : k.Code}
    (hr : TagRel P k c c') : LitTagImp W g F k c c' := by
  induction hr with
  | neutral _ _ ih1 ih2 => intro ⟨ha, hb⟩; exact ⟨ih1 ha, ih2 hb⟩
  | lam _ ih => intro ⟨ha, hb, hc, hd⟩; exact ⟨ha, hb, ((ih _).1 hc), ((ih _).2 hd)⟩
  | pi _ ih => intro ⟨ha, hb, hc, hd⟩; exact ⟨ha, hb, ((ih _).1 hc), ((ih _).2 hd)⟩
  | lamType _ _ ih1 ih2 => intro ⟨ha, hb, hc⟩; exact ⟨ih1 ha, hb, (ih2 _).2 hc⟩
  | sort | unused | const _ _ | nil => intro _; trivial
  | nat | str => intro h; exact h
  | rigid _ ih | proj _ ih | stuck _ ih => intro h; exact ih h
  | letVal _ _ ih1 ih2 => intro ⟨ha, hb⟩; exact ⟨ih1 ha, ih2 hb⟩
  | loc _ ih => intro ⟨hf, ha, hb⟩; exact ⟨hf, ih ha, hb⟩
  | cons _ _ ih1 ih2 => intro ⟨ha, hb⟩; exact ⟨ih1 ha, ih2 hb⟩
  | env _ ih => intro e; exact ⟨fun h => ih _ _ h, fun h => ih _ _ h⟩
  | cellsNil => intro _ _ _; trivial
  | none _ ih => intro P k h; exact ih P (k + 1) h
  | some _ _ ih1 ih2 => intro P k ⟨ha, hb⟩; exact ⟨fun hp => ih1 (ha hp), ih2 P (k + 1) hb⟩

theorem LitVal.snocApp {c a : CVal} (hc : LitVal W g F c) (ha : LitVal W g F a) : LitVal W g F (c.snocApp a) := by
  unfold CVal.snocApp
  cases c with
  | neutral h args => exact ⟨hc.1, hc.2.append ⟨ha, trivial⟩⟩
  | sort _ | nat _ | unused | str _ | lam _ _ _ | pi _ _ _ | lamType _ _ _ => exact hc

theorem LitHead.bare {h : CHead} (hh : LitHead W g F h) : LitVal W g F h.bare := by
  unfold CHead.bare; exact ⟨hh, trivial⟩

theorem LitCtx.code {Δ : Ctx} (hΔ : LitCtx W g F Δ) {lid : Nat} {l : LocalCode} (hl : Δ.locals lid = some l)
    (hF : F l.index) : LitVal W g F (l.code lid) :=
  ⟨⟨hF, (hΔ lid l hl hF).1, (hΔ lid l hl hF).2⟩, trivial⟩

end Helpers

section Slots
variable {W : World} {k' : nbe.Known}

theorem ReservedSafe.known {k : Option Std.U32} {n : Std.U32} {k₂ : Option Std.U32} (he : k₂ = k)
    (h : W.ReservedSafe k n) : World.ReservedSafe { W with known := k' } k₂ n :=
  ⟨he.trans h.1, h.2⟩

theorem Known.known {k : Option Std.U32} {n : Std.U32} {k₂ : Option Std.U32} (he : k₂ = k)
    (h : W.Known k n) : World.Known { W with known := k' } k₂ n :=
  ⟨he.trans h.1, h.2⟩

theorem StringWrapper.known (he : k'.string_of_list = W.known.string_of_list) {ol : Std.U32}
    (h : W.StringWrapper ol) : World.StringWrapper { W with known := k' } ol :=
  ⟨he.trans h.1, h.2⟩

theorem StringTypeSchema.known (s1 : k'.string = W.known.string) (s2 : k'.string_of_list = W.known.string_of_list)
    (s3 : k'.char_ = W.known.char_) (s4 : k'.char_of_nat = W.known.char_of_nat) (s5 : k'.list = W.known.list)
    (s6 : k'.list_nil = W.known.list_nil) (s7 : k'.list_cons = W.known.list_cons) (s8 : k'.nat = W.known.nat)
    (s9 : k'.nat_zero = W.known.nat_zero) (s10 : k'.nat_succ = W.known.nat_succ) {e : Std.U32}
    (h : W.StringTypeSchema e) : World.StringTypeSchema { W with known := k' } e := by
  simp only [World.StringTypeSchema] at h ⊢
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
  exact h

theorem NatCtor.known (hz : k'.nat_zero = W.known.nat_zero) (hs : k'.nat_succ = W.known.nat_succ) {k : Nat}
    {c : CVal} (h : NatCtor W k c) : NatCtor { W with known := k' } k c := by
  cases k with
  | zero => obtain ⟨z, h1, h2⟩ := h; exact ⟨z, ReservedSafe.known hz h1, h2⟩
  | succ k => obtain ⟨s, h1, h2⟩ := h; exact ⟨s, ReservedSafe.known hs h1, h2⟩

theorem NatZeroV.known (hz : k'.nat_zero = W.known.nat_zero) {v : CVal} (h : NatZeroV W v) :
    NatZeroV { W with known := k' } v := by
  unfold NatZeroV at h ⊢
  split at h <;> simp_all

theorem NatPredV.known (hs : k'.nat_succ = W.known.nat_succ) {v r : CVal} (h : NatPredV W v r) :
    NatPredV { W with known := k' } v r := by
  unfold NatPredV at h ⊢
  split at h <;> simp_all

theorem NativeResult.known (ht : k'.bool_true = W.known.bool_true) (hf : k'.bool_false = W.known.bool_false)
    {op : native.Op} {x y : Nat} {r : CVal} (h : NativeResult W op x y r) :
    NativeResult { W with known := k' } op x y r := by
  cases op
  case Beq =>
    change if x == y then _ else _
    have h' : if x == y then _ else _ := h
    by_cases hc : x == y
    · simp only [hc, ↓reduceIte] at h' ⊢
      obtain ⟨b, h1, h2⟩ := h'; exact ⟨b, ReservedSafe.known ht h1, h2⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h' ⊢
      obtain ⟨b, h1, h2⟩ := h'; exact ⟨b, ReservedSafe.known hf h1, h2⟩
  case Ble =>
    change if x ≤ y then _ else _
    have h' : if x ≤ y then _ else _ := h
    by_cases hc : x ≤ y
    · simp only [hc, ↓reduceIte] at h' ⊢
      obtain ⟨b, h1, h2⟩ := h'; exact ⟨b, ReservedSafe.known ht h1, h2⟩
    · simp only [hc, ↓reduceIte] at h' ⊢
      obtain ⟨b, h1, h2⟩ := h'; exact ⟨b, ReservedSafe.known hf h1, h2⟩
  all_goals exact h

end Slots

theorem Derives.lit_transport {W : World} {g : LitGate} {F : Nat → Prop} {k' : nbe.Known} (hWorld : LitWorld W g F)
    (hGate : g.nat = true → g.str = true)
    (hNat : g.nat = false → k'.nat = W.known.nat)
    (hStr : g.str = false → k'.string = W.known.string ∧ k'.string_of_list = W.known.string_of_list ∧
      k'.char_ = W.known.char_ ∧ k'.char_of_nat = W.known.char_of_nat ∧ k'.list = W.known.list ∧
      k'.list_nil = W.known.list_nil ∧ k'.list_cons = W.known.list_cons)
    (hZ : k'.nat_zero = W.known.nat_zero) (hS : k'.nat_succ = W.known.nat_succ)
    (hT : k'.bool_true = W.known.bool_true) (hF : k'.bool_false = W.known.bool_false)
    (hNatCtors : g.nat = true → W.known.nat_zero = none ∧ W.known.nat_succ = none)
    {Δ : Ctx} {f : Form} (h : Derives W Δ f) :
    LitCtx W g F Δ → LitInputs W g F f → LitOutputs W g F f ∧ Derives { W with known := k' } Δ f := by
  have natOff : g.str = false → g.nat = false := fun hs => by
    cases hn : g.nat
    · rfl
    · exact absurd (hGate hn) (by rw [hs]; decide)
  induction h
  case bound h1 h2 => intro _ hin; exact ⟨litEnvFor_bound h1 h2 hin.1, .bound h1 h2⟩
  case free h1 h2 h3 => intro hΔ hin; exact ⟨hΔ.code h2 (h3 ▸ LitTerm.free h1 hin.2), .free h1 h2 h3⟩
  case sort h1 h2 h3 => intro _ _; subst h3; exact ⟨trivial, .sort h1 h2 rfl⟩
  case const h1 h2 h3 h4 => intro _ _; subst h4; exact ⟨⟨trivial, trivial⟩, .const h1 h2 h3 rfl⟩
  case nat h1 => intro _ hin; exact ⟨LitTerm.nat h1 hin.2, .nat h1⟩
  case str h1 => intro _ hin; exact ⟨LitTerm.str h1 hin.2, .str h1⟩
  case lam h1 h2 h3 =>
    intro _ hin
    obtain ⟨hd, hb⟩ := LitTerm.lam h1 hin.2
    have hσ' := litEnvFor_agree_symm rfl h2 hin.1
    exact ⟨⟨hd, hb, litEnvFor_lamDom h1 hσ', litEnvFor_lamBody h1 hσ'⟩, .lam h1 h2.known h3⟩
  case pi h1 h2 h3 =>
    intro _ hin
    obtain ⟨hd, hb⟩ := LitTerm.pi h1 hin.2
    have hσ' := litEnvFor_agree_symm rfl h2 hin.1
    exact ⟨⟨hd, hb, litEnvFor_piDom h1 hσ', litEnvFor_piBody h1 hσ'⟩, .pi h1 h2.known h3⟩
  case app h1 _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨ef, ea⟩ := LitTerm.app h1 hin.2
    obtain ⟨oF, dF⟩ := ih1 hΔ ⟨litEnvFor_appL h1 hin.1, ef⟩
    obtain ⟨oA, dA⟩ := ih2 hΔ ⟨litEnvFor_appR h1 hin.1, ea⟩
    obtain ⟨oR, dR⟩ := ih3 hΔ ⟨oF, oA⟩
    exact ⟨oR, .app h1 dF dA dR⟩
  case letE h1 _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨-, ev, eb⟩ := LitTerm.letE h1 hin.2
    obtain ⟨oX, dX⟩ := ih1 hΔ ⟨litEnvFor_letVal h1 hin.1, ev⟩
    obtain ⟨oR, dR⟩ := ih2 hΔ ⟨litEnvFor_push (litEnvFor_letBody h1 hin.1) oX, eb⟩
    exact ⟨oR, .letE h1 dX dR⟩
  case proj h1 _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨oS, dS⟩ := ih1 hΔ ⟨litEnvFor_projRecv h1 hin.1, LitTerm.proj h1 hin.2⟩
    obtain ⟨oR, dR⟩ := ih2 hΔ oS
    exact ⟨oR, .proj h1 dS dR⟩
  case beta _ ih =>
    intro hΔ hin
    obtain ⟨oR, dR⟩ := ih hΔ ⟨litEnvFor_push hin.1.2.2.2 hin.2, hin.1.2.1⟩
    exact ⟨oR, .beta dR⟩
  case stuckApp h1 =>
    intro _ hin
    exact ⟨⟨hin.1, ⟨hin.2, trivial⟩⟩, .stuckApp h1⟩
  case neutralApp h1 =>
    intro _ hin
    exact ⟨⟨hin.1.1, hin.1.2.append ⟨hin.2, trivial⟩⟩, .neutralApp (NeutralApplication.known h1)⟩
  case applySpineNil => intro _ hin; exact ⟨hin.1, .applySpineNil⟩
  case applySpineCons _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ ⟨hin.1, hin.2.1⟩
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨o1, hin.2.2⟩
    exact ⟨o2, .applySpineCons d1 d2⟩
  case ctorProjNever h1 h2 h3 h4 h5 =>
    intro _ hin; exact ⟨hin.2.get h4, .ctorProjNever h1 h2 h3 h4 h5⟩
  case ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨oA, dA⟩ := ih1 hΔ hin
    obtain ⟨-, dT⟩ := ih2 hΔ ⟨hin, oA⟩
    exact ⟨hin.2.get h4, .ctorProjChecked h1 h2 h3 h4 dA dT⟩
  case neutralProj h1 => intro _ hin; exact ⟨⟨hin, trivial⟩, .neutralProj h1⟩
  case strProj _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨oC, dC⟩ := ih1 hΔ hin
    obtain ⟨oC', dC'⟩ := ih2 hΔ oC
    obtain ⟨oR, dR⟩ := ih3 hΔ oC'
    exact ⟨oR, .strProj dC dC' dR⟩
  case strNil h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨-, s2, s3, s4, -, s6, s7⟩ := hStr hin
    obtain ⟨oR, dR⟩ := ih1 hΔ ⟨Named.lit h7, Named.lit h6⟩
    exact ⟨oR, .strNil (Known.known s3 h1) (Known.known s6 h2) (s7.trans h3) (s4.trans h4) (Known.known s2 h5) h6 h7
      dR fun hc => (ih2 hc hΔ oR).2⟩
  case strCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ _ ih1 ih8 ih9 ih10 ih11 ih12 =>
    intro hΔ hin
    obtain ⟨-, -, s3, s4, -, -, s7⟩ := hStr hin
    obtain ⟨oL, dL⟩ := ih1 hΔ hin
    obtain ⟨oC1, d8⟩ := ih8 hΔ ⟨Named.lit h6, Named.lit h5⟩
    obtain ⟨oCh, d9⟩ := ih9 hΔ ⟨Named.lit h7, natOff hin⟩
    obtain ⟨oP, d10⟩ := ih10 hΔ ⟨oC1, oCh⟩
    obtain ⟨oR, d11⟩ := ih11 hΔ ⟨oP, oL⟩
    exact ⟨oR, .strCons dL (Known.known s3 h2) (Known.known s7 h3) (Known.known s4 h4) h5 h6 h7 d8 d9 d10 d11
      fun hc => (ih12 hc hΔ oR).2⟩
  case strCtor h1 _ h3 h4 _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨-, s2, -⟩ := hStr hin
    obtain ⟨oL, dL⟩ := ih1 hΔ hin
    obtain ⟨oR, dR⟩ := ih2 hΔ ⟨Named.lit h4, oL⟩
    exact ⟨oR, .strCtor h1 dL (StringWrapper.known s2 h3) h4 dR⟩
  case stringIO h1 h2 h3 =>
    intro _ hin
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hStr hin
    exact ⟨Named.lit h2, .stringIO (Known.known s1 h1) h2
      (StringTypeSchema.known s1 s2 s3 s4 s5 s6 s7 (hNat (natOff hin)) hZ hS h3)⟩
  case stringFullSchema h1 h2 h3 =>
    intro _ hin
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hStr hin
    exact ⟨Named.lit h2, .stringFullSchema (Known.known s1 h1) h2
      (StringTypeSchema.known s1 s2 s3 s4 s5 s6 s7 (hNat (natOff hin)) hZ hS h3)⟩
  case asNatLit _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ hin
    exact ⟨o, .asNatLit d⟩
  case asNatZero _ h2 ih =>
    intro hΔ hin
    obtain ⟨-, d⟩ := ih hΔ hin
    refine ⟨?_, .asNatZero d (ReservedSafe.known hZ h2)⟩
    change g.nat = false
    cases hn : g.nat
    · rfl
    · exact absurd ((hNatCtors hn).1 ▸ h2.1 : (none : Option Std.U32) = some _) (by simp)
  case asNatSucc _ h2 _ ih1 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin
    obtain ⟨-, d3⟩ := ih3 hΔ o1.2.1
    refine ⟨?_, .asNatSucc d1 (ReservedSafe.known hS h2) d3⟩
    change g.nat = false
    cases hn : g.nat
    · rfl
    · exact absurd ((hNatCtors hn).2 ▸ h2.1 : (none : Option Std.U32) = some _) (by simp)
  case whnfRefl => intro _ hin; exact ⟨hin, .whnfRefl⟩
  case whnfStep _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    exact ⟨o2, .whnfStep d1 d2⟩
  case stepLocal _ _ h3 ih1 ih2 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ ⟨litEnvFor_empty _ _ _ _, (hΔ _ _ h3 hin.1.1).2 _ rfl⟩
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨o1, hin.2⟩
    exact ⟨o2, .stepLocal d1 d2 h3⟩
  case stepLet _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ ⟨hin.1.1, hin.2⟩
    exact ⟨o, .stepLet d⟩
  case stepProj _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    obtain ⟨o3, d3⟩ := ih3 hΔ ⟨o2, hin.2⟩
    exact ⟨o3, .stepProj d1 d2 d3⟩
  case stepSucc h1 h2 h3 h4 h5 _ ih =>
    intro hΔ hin
    have hgn : g.nat = false := by
      cases hg : g.nat
      · rfl
      · exact absurd ((hNatCtors hg).2.symm.trans h1) (by intro h; cases h)
    obtain ⟨-, da⟩ := ih hΔ (hin.2.get (i := 0) rfl)
    exact ⟨hgn, .stepSucc (hS.trans h1) h2 h3 h4 ((hNat hgn).trans h5) da⟩
  case stepNative h1 h2 h3 _ _ h6 ih1 ih2 =>
    intro hΔ hin
    obtain ⟨oa, da⟩ := ih1 hΔ (hin.2.get (i := 0) rfl)
    obtain ⟨-, db⟩ := ih2 hΔ (hin.2.get (i := 1) rfl)
    refine ⟨?_, .stepNative h1 h2 h3 da db (NativeResult.known hT hF h6)⟩
    cases ‹native.Op› <;> simp only [NativeResult] at h6
    all_goals first
      | (subst h6; exact oa)
      | (split at h6 <;> (obtain ⟨b, -, hb⟩ := h6; exact Named.lit hb))
  case stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ ⟨IsRoot.lit h5, (hWorld _ _ h1).2.1 _ _ h2⟩
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨o1, hin.2⟩
    exact ⟨o2, .stepDelta h1 h2 h3 h4 h5 d1 d2⟩
  case stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _ ih5 ih6 ih7 ih8 ih14 ih16 ih17 =>
    intro hΔ hin
    obtain ⟨o5, d5⟩ := ih5 hΔ (hin.2.get h4)
    obtain ⟨o6, d6⟩ := ih6 hΔ o5
    obtain ⟨o7, d7⟩ := ih7 hΔ o6
    obtain ⟨o8, d8⟩ := ih8 hΔ o7
    obtain ⟨-, d14⟩ := ih14 hΔ ⟨hin.2.take _, o8⟩
    obtain ⟨o16, d16⟩ := ih16 hΔ ⟨IsRoot.lit h15,
      (hWorld _ _ h1).2.2 _ _ _ _ _ _ _ h2 _ (List.mem_of_find?_eq_some h9)⟩
    obtain ⟨o17, d17⟩ := ih17 hΔ ⟨o16, ((hin.2.take _).append (o8.2.drop _)).append (hin.2.drop _)⟩
    exact ⟨o17, .stepIota h1 h2 h3 h4 d5 d6 d7 d8 h9 h10 h11 h12 h13 d14 h15 d16 d17⟩
  case stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih4 ih5 ih7 ih8 =>
    intro hΔ hin
    obtain ⟨o4, d4⟩ := ih4 hΔ (hin.2.get h3)
    obtain ⟨-, d5⟩ := ih5 hΔ ⟨hin.2.take _, o4⟩
    obtain ⟨o7, d7⟩ := ih7 hΔ ⟨hin.2.get h6, o4.2.2.2.1⟩
    obtain ⟨o8, d8⟩ := ih8 hΔ ⟨o7, hin.2.drop _⟩
    exact ⟨o8, .stepQuot h1 h2 h3 d4 d5 h6 d7 d8 h9⟩
  case iotaPlain => intro _ hin; exact ⟨hin, .iotaPlain⟩
  case iotaKLike _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ hin
    exact ⟨o, .iotaKLike d⟩
  case etaSame => intro _ hin; exact ⟨hin, .etaSame⟩
  case etaExpand h1 _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ hin
    exact ⟨o, .etaExpand h1 d⟩
  case litSame => intro _ hin; exact ⟨hin, .litSame⟩
  case litNat h1 => intro _ hin; exact ⟨NatCtor.lit hin h1, .litNat (NatCtor.known hZ hS h1)⟩
  case litStr _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    exact ⟨o2, .litStr d1 d2⟩
  case checkK => intro _ _; exact ⟨trivial, .checkK⟩
  case checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih8 ih10 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    obtain ⟨-, d3⟩ := ih3 hΔ o2
    obtain ⟨o8, d8⟩ := ih8 hΔ o1
    obtain ⟨-, d10⟩ := ih10 hΔ ⟨hin.2.2.take _, o8.2.take _⟩
    exact ⟨trivial, .checkPositive d1 d2 d3 h4 h5 h6 h7 d8 h9 d10⟩
  case checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    obtain ⟨-, d3⟩ := ih3 hΔ o2
    obtain ⟨o4, d4⟩ := ih4 hΔ hin.2
    obtain ⟨-, d5⟩ := ih5 hΔ ⟨o4, o1⟩
    exact ⟨trivial, .checkFamily d1 d2 d3 d4 d5⟩
  case quotPositive h1 h2 h3 _ ih =>
    intro hΔ hin
    obtain ⟨-, d⟩ := ih hΔ ⟨⟨hin.2.2.1, hin.2.2.2.1, trivial⟩, ⟨hin.1.get h2, hin.1.get h3, trivial⟩⟩
    exact ⟨trivial, .quotPositive h1 h2 h3 d⟩
  case quotFamily _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o2, d2⟩ := ih2 hΔ hin.2
    obtain ⟨-, d3⟩ := ih3 hΔ ⟨o2, o1⟩
    exact ⟨trivial, .quotFamily d1 d2 d3⟩
  case kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih9 ih10 ih11 ih12 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    obtain ⟨o9, d9⟩ := ih9 hΔ ⟨Named.lit h8, o2.2.take _⟩
    obtain ⟨o10, d10⟩ := ih10 hΔ o9
    exact ⟨o9, .kCtor d1 d2 h3 h4 h5 h6 h7 h8 d9 d10 (fun hd => (ih11 hd hΔ ⟨o10, o2⟩).2)
      (fun hd => (ih12 hd hΔ ⟨o2, o10⟩).2)⟩
  case structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih3 ih4 ih5 ih14 ih15 =>
    intro hΔ hin
    obtain ⟨o3, d3⟩ := ih3 hΔ hin
    obtain ⟨o4, d4⟩ := ih4 hΔ o3
    obtain ⟨-, d5⟩ := ih5 hΔ ⟨o4, o4.2⟩
    obtain ⟨o14, d14⟩ := ih14 hΔ ⟨Named.lit h13, o4.2.take _⟩
    obtain ⟨o15, d15⟩ := ih15 hΔ ⟨hin, o14⟩
    exact ⟨o15, .structEta h1 h2 d3 d4 d5 h6 h7 h8 h9 h10 h11 h12 h13 d14 d15⟩
  case etaNotProp _ ih =>
    intro hΔ hin
    obtain ⟨-, d⟩ := ih hΔ hin.1
    exact ⟨trivial, .etaNotProp d⟩
  case etaProofOnly _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨-, d1⟩ := ih1 hΔ hin.1
    obtain ⟨-, d2⟩ := ih2 hΔ hin.2
    exact ⟨trivial, .etaProofOnly d1 d2⟩
  case etaFieldsDone => intro _ hin; exact ⟨hin.2, .etaFieldsDone⟩
  case etaFieldsNext h1 _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨hin.2, o1⟩
    obtain ⟨o3, d3⟩ := ih3 hΔ ⟨hin.1, o2⟩
    exact ⟨o3, .etaFieldsNext h1 d1 d2 d3⟩
  case proofOnly h1 h2 h3 h4 _ _ _ ih5 ih6 ih7 =>
    intro hΔ hin
    obtain ⟨o5, d5⟩ := ih5 hΔ trivial
    obtain ⟨o6, d6⟩ := ih6 hΔ ⟨o5, hin.take _⟩
    obtain ⟨-, d7⟩ := ih7 hΔ o6
    exact ⟨trivial, .proofOnly h1 h2 h3 h4 d5 d6 d7⟩
  case fieldsEnd _ h2 ih =>
    intro hΔ hin
    obtain ⟨-, d⟩ := ih hΔ hin
    exact ⟨trivial, .fieldsEnd d h2⟩
  case fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih3 ih4 ih7 ih8 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin
    obtain ⟨o3, d3⟩ := ih3 hΔ o1
    obtain ⟨-, d4⟩ := ih4 hΔ o3
    obtain ⟨o7, d7⟩ := ih7 hΔ ⟨o1, by simp only [CVal.rigidVar, LitVal, LitHead, LitSpine]; exact ⟨o3, trivial⟩⟩
    obtain ⟨-, d8⟩ := ih8 hΔ o7
    exact ⟨trivial, .fieldsStep d1 h2 d3 d4 h5 h6 d7 d8⟩
  case instManyNil => intro _ hin; exact ⟨hin.1, .instManyNil⟩
  case instManyCons _ h2 _ _ ih1 ih3 ih4 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o3, d3⟩ := ih3 hΔ ⟨o1, hin.2.1⟩
    obtain ⟨o4, d4⟩ := ih4 hΔ ⟨o3, hin.2.2⟩
    exact ⟨o4, .instManyCons d1 h2 d3 d4⟩
  case majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih5 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ trivial
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨o1, hin⟩
    obtain ⟨o3, d3⟩ := ih3 hΔ o2
    obtain ⟨o5, d5⟩ := ih5 hΔ o3
    exact ⟨o5, .majorPremise d1 d2 d3 h4 d5⟩
  case sameFamily _ _ h3 _ ih1 ih2 ih4 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o2, d2⟩ := ih2 hΔ hin.2
    obtain ⟨-, d4⟩ := ih4 hΔ ⟨o1.2, o2.2⟩
    exact ⟨trivial, .sameFamily d1 d2 h3 d4⟩
  case convArgsNil => intro _ _; exact ⟨trivial, .convArgsNil⟩
  case convArgsCons _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    exact ⟨trivial, .convArgsCons (fun hd => (ih1 hd hΔ ⟨hin.1.1, hin.2.1⟩).2)
      (fun hd => (ih2 hd hΔ ⟨hin.2.1, hin.1.1⟩).2) (ih3 hΔ ⟨hin.1.2, hin.2.2⟩).2⟩
  case convRefl => intro _ _; exact ⟨trivial, .convRefl⟩
  case convCong _ ih => intro hΔ hin; exact ⟨trivial, .convCong (ih hΔ hin).2⟩
  case convStepL _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    exact ⟨trivial, .convStepL d1 (fun hd => (ih2 hd hΔ ⟨o1, hin.2⟩).2) (fun hd => (ih3 hd hΔ ⟨hin.2, o1⟩).2)⟩
  case convStepR _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.2
    exact ⟨trivial, .convStepR d1 (fun hd => (ih2 hd hΔ ⟨hin.1, o1⟩).2) (fun hd => (ih3 hd hΔ ⟨o1, hin.1⟩).2)⟩
  case convWhnfL _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    exact ⟨trivial, .convWhnfL d1 (fun hd => (ih2 hd hΔ ⟨o1, hin.2⟩).2) (fun hd => (ih3 hd hΔ ⟨hin.2, o1⟩).2)⟩
  case convWhnfR _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.2
    exact ⟨trivial, .convWhnfR d1 (fun hd => (ih2 hd hΔ ⟨hin.1, o1⟩).2) (fun hd => (ih3 hd hΔ ⟨o1, hin.1⟩).2)⟩
  case convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih9 ih10 ih12 ih13 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o2, d2⟩ := ih2 hΔ hin.2
    obtain ⟨o9, d9⟩ := ih9 hΔ ⟨hin.1, o1.rigidVar _⟩
    obtain ⟨o10, d10⟩ := ih10 hΔ ⟨hin.2, o1.rigidVar _⟩
    exact ⟨trivial, .convLam d1 d2 (fun hd => (ih3 hd hΔ ⟨o1, o2⟩).2) (fun hd => (ih4 hd hΔ ⟨o2, o1⟩).2)
      h5 h6 h7 h8 d9 d10 (fun hd => (ih12 hd hΔ ⟨o9, o10⟩).2) (fun hd => (ih13 hd hΔ ⟨o10, o9⟩).2)⟩
  case convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih3 ih4 ih5 ih6 ih11 ih12 ih13 ih14 =>
    intro hΔ hin
    obtain ⟨o3, d3⟩ := ih3 hΔ hin.1
    obtain ⟨o4, d4⟩ := ih4 hΔ hin.2
    obtain ⟨o11, d11⟩ := ih11 hΔ ⟨hin.1, o3.rigidVar _⟩
    obtain ⟨o12, d12⟩ := ih12 hΔ ⟨hin.2, o3.rigidVar _⟩
    exact ⟨trivial, .convPi h1 h2 d3 d4 (fun hd => (ih5 hd hΔ ⟨o3, o4⟩).2) (fun hd => (ih6 hd hΔ ⟨o4, o3⟩).2)
      h7 h8 h9 h10 d11 d12 (fun hd => (ih13 hd hΔ ⟨o11, o12⟩).2) (fun hd => (ih14 hd hΔ ⟨o12, o11⟩).2)⟩
  case convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 =>
    intro hΔ hin
    obtain ⟨o5, d5⟩ := ih5 hΔ hin.1
    obtain ⟨o6, d6⟩ := ih6 hΔ hin.2
    obtain ⟨o9, d9⟩ := ih9 hΔ ⟨hin.1, trivial⟩
    obtain ⟨o10, d10⟩ := ih10 hΔ ⟨hin.2, trivial⟩
    exact ⟨trivial, .convPiUnused h1 h2 h3.known h4.known d5 d6 (fun hd => (ih7 hd hΔ ⟨o5, o6⟩).2)
      (fun hd => (ih8 hd hΔ ⟨o6, o5⟩).2) d9 d10 (fun hd => (ih11 hd hΔ ⟨o9, o10⟩).2)
      (fun hd => (ih12 hd hΔ ⟨o10, o9⟩).2)⟩
  case convNeutral h1 _ ih =>
    intro hΔ hin
    exact ⟨trivial, .convNeutral h1 (ih hΔ ⟨hin.1.1, hin.1.2, hin.2.2⟩).2⟩
  case convProj _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    exact ⟨trivial, .convProj (fun hd => (ih1 hd hΔ ⟨hin.1.1, hin.2.1⟩).2) (fun hd => (ih2 hd hΔ ⟨hin.2.1, hin.1.1⟩).2)
      (ih3 hΔ ⟨hin.1.1, hin.1.2, hin.2.2⟩).2⟩
  case convStuck _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    exact ⟨trivial, .convStuck (fun hd => (ih1 hd hΔ ⟨hin.1.1, hin.2.1⟩).2) (fun hd => (ih2 hd hΔ ⟨hin.2.1, hin.1.1⟩).2)
      (ih3 hΔ ⟨hin.1.1, hin.1.2, hin.2.2⟩).2⟩
  case convStrEq h1 h2 => intro _ _; exact ⟨trivial, .convStrEq h1 h2⟩
  case convNatZero h1 h2 => intro _ _; exact ⟨trivial, .convNatZero (NatZeroV.known hZ h1) (NatZeroV.known hZ h2)⟩
  case convNatPred h1 h2 _ _ ih3 ih4 =>
    intro hΔ hin
    have px := h1.lit hin.1
    have py := h2.lit hin.2
    exact ⟨trivial, .convNatPred (NatPredV.known hS h1) (NatPredV.known hS h2) (fun hd => (ih3 hd hΔ ⟨px, py⟩).2)
      (fun hd => (ih4 hd hΔ ⟨py, px⟩).2)⟩
  case convProof h1 h2 _ _ _ _ _ ih3 ih4 ih5 ih6 ih7 =>
    intro hΔ hin
    obtain ⟨o3, d3⟩ := ih3 hΔ hin.1
    obtain ⟨-, d4⟩ := ih4 hΔ o3
    obtain ⟨o5, d5⟩ := ih5 hΔ hin.2
    exact ⟨trivial, .convProof h1 h2 d3 d4 d5 (fun hd => (ih6 hd hΔ ⟨o3, o5⟩).2) (fun hd => (ih7 hd hΔ ⟨o5, o3⟩).2)⟩
  case convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih4 ih5 ih6 ih7 ih13 ih14 ih15 ih16 ih17 ih18 ih19 ih20 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.2
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    obtain ⟨o4, d4⟩ := ih4 hΔ hin.1
    obtain ⟨o5, d5⟩ := ih5 hΔ o2
    obtain ⟨o13, d13⟩ := ih13 hΔ ⟨hin.1, o4.rigidVar _⟩
    obtain ⟨o14, d14⟩ := ih14 hΔ ⟨hin.2, o4.rigidVar _⟩
    obtain ⟨o15, d15⟩ := ih15 hΔ ⟨litEnvFor_push hin.1.2.2.2 (o4.rigidVar _), hin.1.2.1⟩
    obtain ⟨o16, d16⟩ := ih16 hΔ o14
    exact ⟨trivial, .convEta d1 d2 h3 d4 d5 (fun hd => (ih6 hd hΔ ⟨o4, o5⟩).2) (fun hd => (ih7 hd hΔ ⟨o5, o4⟩).2)
      h8 h9 h10 h11 h12 d13 d14 d15 d16 (fun hd => (ih17 hd hΔ ⟨o15, o16⟩).2) (fun hd => (ih18 hd hΔ ⟨o16, o15⟩).2)
      (fun hd => (ih19 hd hΔ ⟨o13, o14⟩).2) (fun hd => (ih20 hd hΔ ⟨o14, o13⟩).2)⟩
  case convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih4 ih5 ih6 ih7 ih13 ih14 ih15 ih16 ih17 ih18 ih19 ih20 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    obtain ⟨o4, d4⟩ := ih4 hΔ hin.2
    obtain ⟨o5, d5⟩ := ih5 hΔ o2
    obtain ⟨o13, d13⟩ := ih13 hΔ ⟨hin.2, o4.rigidVar _⟩
    obtain ⟨o14, d14⟩ := ih14 hΔ ⟨hin.1, o4.rigidVar _⟩
    obtain ⟨o15, d15⟩ := ih15 hΔ ⟨litEnvFor_push hin.2.2.2.2 (o4.rigidVar _), hin.2.2.1⟩
    obtain ⟨o16, d16⟩ := ih16 hΔ o14
    exact ⟨trivial, .convEtaR d1 d2 h3 d4 d5 (fun hd => (ih6 hd hΔ ⟨o4, o5⟩).2) (fun hd => (ih7 hd hΔ ⟨o5, o4⟩).2)
      h8 h9 h10 h11 h12 d13 d14 d15 d16 (fun hd => (ih17 hd hΔ ⟨o15, o16⟩).2) (fun hd => (ih18 hd hΔ ⟨o16, o15⟩).2)
      (fun hd => (ih19 hd hΔ ⟨o13, o14⟩).2) (fun hd => (ih20 hd hΔ ⟨o14, o13⟩).2)⟩
  case convNatL h1 _ ih =>
    intro hΔ hin
    exact ⟨trivial, .convNatL (NatCtor.known hZ hS h1) (ih hΔ ⟨NatCtor.lit hin.1 h1, hin.2⟩).2⟩
  case convNatR h1 _ ih =>
    intro hΔ hin
    exact ⟨trivial, .convNatR (NatCtor.known hZ hS h1) (ih hΔ ⟨hin.1, NatCtor.lit hin.2 h1⟩).2⟩
  case convStrL _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    exact ⟨trivial, .convStrL d1 d2 (ih3 hΔ ⟨o2, hin.2⟩).2⟩
  case convStrR _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.2
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    exact ⟨trivial, .convStrR d1 d2 (ih3 hΔ ⟨hin.1, o2⟩).2⟩
  case convStructEta _ ih => intro hΔ hin; exact ⟨trivial, .convStructEta (ih hΔ hin).2⟩
  case convStructEtaR _ ih => intro hΔ hin; exact ⟨trivial, .convStructEtaR (ih hΔ ⟨hin.2, hin.1⟩).2⟩
  case convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih3 ih4 ih12 ih13 ih14 =>
    intro hΔ hin
    obtain ⟨o3, d3⟩ := ih3 hΔ hin.1
    obtain ⟨o4, d4⟩ := ih4 hΔ o3
    obtain ⟨o12, d12⟩ := ih12 hΔ hin.2
    exact ⟨trivial, .convUnit h1 h2 d3 d4 h5 h6 h7 h8 h9 h10 h11 d12 (fun hd => (ih13 hd hΔ ⟨o4, o12⟩).2)
      (fun hd => (ih14 hd hΔ ⟨o12, o4⟩).2)⟩
  case etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih6 ih7 ih8 ih9 ih10 =>
    intro hΔ hin
    obtain ⟨o6, d6⟩ := ih6 hΔ hin.1
    obtain ⟨o7, d7⟩ := ih7 hΔ hin.2
    exact ⟨trivial, .etaConv h1 h2 h3 h4 h5 d6 d7 (fun hd => (ih8 hd hΔ ⟨o6, o7⟩).2)
      (fun hd => (ih9 hd hΔ ⟨o7, o6⟩).2) (ih10 hΔ ⟨hin.1, hin.2.2.drop _⟩).2⟩
  case etaConvFieldsNil => intro _ _; exact ⟨trivial, .etaConvFieldsNil⟩
  case etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    exact ⟨trivial, .etaConvFieldsCons d1 (fun hd => (ih2 hd hΔ ⟨o1, hin.2.1⟩).2)
      (fun hd => (ih3 hd hΔ ⟨hin.2.1, o1⟩).2) (ih4 hΔ ⟨hin.1, hin.2.2⟩).2⟩
  case etaConvPartial h1 h2 h3 h4 h5 _ _ _ _ _ ih6 ih7 ih8 ih9 ih10 =>
    intro hΔ hin
    obtain ⟨o6, d6⟩ := ih6 hΔ hin.1
    obtain ⟨o7, d7⟩ := ih7 hΔ hin.2
    exact ⟨trivial, .etaConvPartial h1 h2 h3 h4 h5 d6 d7 (fun hd => (ih8 hd hΔ ⟨o6, o7⟩).2)
      (fun hd => (ih9 hd hΔ ⟨o7, o6⟩).2) (ih10 hΔ ⟨hin.1, hin.2, o7⟩).2⟩
  case etaConvUnderStep _ h2 _ h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.2.2
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    obtain ⟨o3, d3⟩ := ih3 hΔ ⟨hin.1, o2.rigidVar _⟩
    obtain ⟨o4, d4⟩ := ih4 hΔ ⟨hin.2.1, o2.rigidVar _⟩
    obtain ⟨o5, d5⟩ := ih5 hΔ ⟨o1, o2.rigidVar _⟩
    exact ⟨trivial, .etaConvUnderStep d1 h2 d2 h4 h5 h6 h7 h8 d3 d4 d5 (ih6 hΔ ⟨o3, o4, o5⟩).2⟩
  case etaConvUnderDone h1 h2 h3 h4 _ ih1 =>
    intro hΔ hin
    exact ⟨trivial, .etaConvUnderDone h1 h2 h3 h4 (ih1 hΔ ⟨hin.1, hin.2.1.2.drop _⟩).2⟩
  case spinesNil => intro _ _; exact ⟨trivial, .spinesNil⟩
  case spinesApp _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨lxs, la⟩ := hin.2.1.split_last
    obtain ⟨lys, lb⟩ := hin.2.2.split_last
    exact ⟨trivial, .spinesApp (ih1 hΔ ⟨hin.1, lxs, lys⟩).2 (fun hd => (ih2 hd hΔ ⟨la, lb⟩).2)
      (fun hd => (ih3 hd hΔ ⟨lb, la⟩).2)⟩
  case spinesProof _ h2 _ ih1 ih3 =>
    intro hΔ hin
    exact ⟨trivial, .spinesProof (ih1 hΔ ⟨hin.1, hin.2.1.split_last.1, hin.2.2.split_last.1⟩).2 h2
      (ih3 hΔ trivial).2⟩
  case spinesAbsent _ h2 h3 ih1 =>
    intro hΔ hin
    exact ⟨trivial, .spinesAbsent (ih1 hΔ ⟨hin.1, hin.2.1.split_last.1, hin.2.2.split_last.1⟩).2 h2 h3.known⟩
  case sigArg h1 _ _ ih2 ih3 =>
    intro hΔ _
    obtain ⟨o2, d2⟩ := ih2 hΔ trivial
    exact ⟨trivial, .sigArg h1 d2 (ih3 hΔ o2).2⟩
  case teleHere _ h2 _ _ h5 ih1 ih3 ih4 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin
    obtain ⟨o3, d3⟩ := ih3 hΔ o1
    exact ⟨trivial, .teleHere d1 h2 d3 (ih4 hΔ o3).2 h5⟩
  case teleNext h1 _ h3 _ h5 h6 _ _ ih2 ih4 ih7 ih8 =>
    intro hΔ hin
    obtain ⟨o2, d2⟩ := ih2 hΔ hin
    obtain ⟨o4, d4⟩ := ih4 hΔ o2
    obtain ⟨o7, d7⟩ := ih7 hΔ ⟨o2, o4.rigidVar _⟩
    exact ⟨trivial, .teleNext h1 d2 h3 d4 h5 h6 d7 (ih8 hΔ o7).2⟩
  case congRefl => intro _ _; exact ⟨trivial, .congRefl⟩
  case congClosure h1 => intro _ _; exact ⟨trivial, .congClosure h1.known⟩
  case congConv _ _ ih1 ih2 =>
    intro hΔ hin
    exact ⟨trivial, .congConv (fun hd => (ih1 hd hΔ hin).2) (fun hd => (ih2 hd hΔ ⟨hin.2, hin.1⟩).2)⟩
  case congOfBody _ ih => intro hΔ hin; exact ⟨trivial, .congOfBody (ih hΔ hin).2⟩
  case congNeutral h1 _ ih => intro hΔ hin; exact ⟨trivial, .congNeutral h1 (ih hΔ ⟨hin.1.2, hin.2.2⟩).2⟩
  case congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih9 ih10 ih11 ih12 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o2, d2⟩ := ih2 hΔ hin.2
    obtain ⟨o9, d9⟩ := ih9 hΔ ⟨hin.1, o1.rigidVar _⟩
    obtain ⟨o10, d10⟩ := ih10 hΔ ⟨hin.2, o1.rigidVar _⟩
    exact ⟨trivial, .congPi d1 d2 (fun hd => (ih3 hd hΔ ⟨o1, o2⟩).2) (fun hd => (ih4 hd hΔ ⟨o2, o1⟩).2)
      h5 h6 h7 h8 d9 d10 (fun hd => (ih11 hd hΔ ⟨o9, o10⟩).2) (fun hd => (ih12 hd hΔ ⟨o10, o9⟩).2)⟩
  case congArgsNil => intro _ _; exact ⟨trivial, .congArgsNil⟩
  case congArgsCons _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    exact ⟨trivial, .congArgsCons (fun hd => (ih1 hd hΔ ⟨hin.1.1, hin.2.1⟩).2)
      (fun hd => (ih2 hd hΔ ⟨hin.2.1, hin.1.1⟩).2) (ih3 hΔ ⟨hin.1.2, hin.2.2⟩).2⟩
  case congBodyRefl => intro _ _; exact ⟨trivial, .congBodyRefl⟩
  case congBodyClosure h1 => intro _ _; exact ⟨trivial, .congBodyClosure h1.known⟩
  case congBodyNeutral h1 _ ih =>
    intro hΔ hin; exact ⟨trivial, .congBodyNeutral h1 (ih hΔ ⟨hin.1.2, hin.2.2⟩).2⟩
  case congBodyProj _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    exact ⟨trivial, .congBodyProj (fun hd => (ih1 hd hΔ ⟨hin.1.1, hin.2.1⟩).2)
      (fun hd => (ih2 hd hΔ ⟨hin.2.1, hin.1.1⟩).2) (ih3 hΔ ⟨hin.1.2, hin.2.2⟩).2⟩
  case congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih9 ih10 ih11 ih12 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o2, d2⟩ := ih2 hΔ hin.2
    obtain ⟨o9, d9⟩ := ih9 hΔ ⟨hin.1, o1.rigidVar _⟩
    obtain ⟨o10, d10⟩ := ih10 hΔ ⟨hin.2, o1.rigidVar _⟩
    exact ⟨trivial, .congBodyLam d1 d2 (fun hd => (ih3 hd hΔ ⟨o1, o2⟩).2) (fun hd => (ih4 hd hΔ ⟨o2, o1⟩).2)
      h5 h6 h7 h8 d9 d10 (fun hd => (ih11 hd hΔ ⟨o9, o10⟩).2) (fun hd => (ih12 hd hΔ ⟨o10, o9⟩).2)⟩
  case congBodyPi _ ih => intro hΔ hin; exact ⟨trivial, .congBodyPi (ih hΔ hin).2⟩
  case domLam _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ ⟨hin.2.2.1, hin.1⟩
    exact ⟨o, .domLam d⟩
  case domPi _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ ⟨hin.2.2.1, hin.1⟩
    exact ⟨o, .domPi d⟩
  case domLamType => intro _ hin; exact ⟨hin.1, .domLamType⟩
  case constType h1 h2 h3 _ ih =>
    intro hΔ _
    obtain ⟨o, d⟩ := ih hΔ ⟨IsRoot.lit h3, (hWorld _ _ h1).1⟩
    exact ⟨o, .constType h1 h2 h3 d⟩
  case headRigid => intro _ hin; exact ⟨hin, .headRigid⟩
  case headLoc => intro _ hin; exact ⟨hin.2.1, .headLoc⟩
  case headConst h1 h2 h3 _ ih =>
    intro hΔ _
    obtain ⟨o, d⟩ := ih hΔ trivial
    exact ⟨o, .headConst h1 h2 h3 d⟩
  case headProj _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨hin, o1⟩
    exact ⟨o2, .headProj d1 d2⟩
  case headStuck _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ hin
    exact ⟨o, .headStuck d⟩
  case headLet =>
    intro _ hin
    exact ⟨hin.2, .headLet⟩
  case inferBound h1 h2 _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ (litEnvFor_bound h1 h2 hin.1)
    exact ⟨o, .inferBound h1 h2 d⟩
  case inferFree h1 h2 h3 => intro hΔ hin; exact ⟨(hΔ _ _ h2 (h3 ▸ LitTerm.free h1 hin.2)).1, .inferFree h1 h2 h3⟩
  case inferSort h1 h2 h3 =>
    intro _ _
    exact ⟨trivial, .inferSort h1 h2 fun hg => ⟨(h3 hg).1, fun hs => ((h3 hg).2 hs).known⟩⟩
  case inferConst h1 h2 h3 h4 h5 _ ih =>
    intro hΔ _
    obtain ⟨o, d⟩ := ih hΔ trivial
    exact ⟨o, .inferConst h1 h2 h3 h4 (fun hg => ⟨(h5 hg).1, (h5 hg).2.1, fun hs j hj => ((h5 hg).2.2 hs j hj).known⟩) d⟩
  case inferNat h1 h2 h3 =>
    intro _ hin
    exact ⟨Named.lit h3, .inferNat h1 (ReservedSafe.known (hNat (LitTerm.nat h1 hin.2)) h2) h3⟩
  case inferStr h1 _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ (LitTerm.str h1 hin.2)
    exact ⟨o, .inferStr h1 d⟩
  case appIOUses h1 _ _ h4 _ _ ih2 ih3 ih5 ih6 =>
    intro hΔ hin
    obtain ⟨lf, la⟩ := LitTerm.app h1 hin.2
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨litEnvFor_appL h1 hin.1, lf⟩
    obtain ⟨o3, d3⟩ := ih3 hΔ o2
    obtain ⟨o5, d5⟩ := ih5 hΔ ⟨litEnvFor_appR h1 hin.1, la⟩
    obtain ⟨o6, d6⟩ := ih6 hΔ ⟨o3, o5⟩
    exact ⟨o6, .appIOUses h1 d2 d3 h4 d5 d6⟩
  case appIOAvoids h1 _ _ h4 h5 _ ih2 ih3 ih6 =>
    intro hΔ hin
    obtain ⟨lf, -⟩ := LitTerm.app h1 hin.2
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨litEnvFor_appL h1 hin.1, lf⟩
    obtain ⟨o3, d3⟩ := ih3 hΔ o2
    obtain ⟨o6, d6⟩ := ih6 hΔ ⟨o3, trivial⟩
    exact ⟨o6, .appIOAvoids h1 d2 d3 h4 h5.known d6⟩
  case appFullUses h1 _ _ h4 _ _ _ _ _ _ ih2 ih3 ih5 ih6 ih7 ih8 ih9 ih10 =>
    intro hΔ hin
    obtain ⟨lf, la⟩ := LitTerm.app h1 hin.2
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨litEnvFor_appL h1 hin.1, lf⟩
    obtain ⟨o3, d3⟩ := ih3 hΔ o2
    obtain ⟨o5, d5⟩ := ih5 hΔ o3
    obtain ⟨o6, d6⟩ := ih6 hΔ ⟨litEnvFor_appR h1 hin.1, la⟩
    obtain ⟨o9, d9⟩ := ih9 hΔ ⟨litEnvFor_appR h1 hin.1, la⟩
    obtain ⟨o10, d10⟩ := ih10 hΔ ⟨o3, o9⟩
    exact ⟨o10, .appFullUses h1 d2 d3 h4 d5 d6 (fun hd => (ih7 hd hΔ ⟨o5, o6⟩).2)
      (fun hd => (ih8 hd hΔ ⟨o6, o5⟩).2) d9 d10⟩
  case appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih2 ih3 ih5 ih6 ih7 ih8 ih10 =>
    intro hΔ hin
    obtain ⟨lf, la⟩ := LitTerm.app h1 hin.2
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨litEnvFor_appL h1 hin.1, lf⟩
    obtain ⟨o3, d3⟩ := ih3 hΔ o2
    obtain ⟨o5, d5⟩ := ih5 hΔ o3
    obtain ⟨o6, d6⟩ := ih6 hΔ ⟨litEnvFor_appR h1 hin.1, la⟩
    obtain ⟨o10, d10⟩ := ih10 hΔ ⟨o3, trivial⟩
    exact ⟨o10, .appFullAvoids h1 d2 d3 h4 d5 d6 (fun hd => (ih7 hd hΔ ⟨o5, o6⟩).2)
      (fun hd => (ih8 hd hΔ ⟨o6, o5⟩).2) h9.known d10⟩
  case appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih3 ih4 ih5 ih8 ih9 ih10 ih11 =>
    intro hΔ hin
    obtain ⟨lf, la⟩ := LitTerm.app h1 hin.2
    obtain ⟨ldom, lbody⟩ := LitTerm.lam h2 lf
    have hσf := litEnvFor_appL h1 hin.1
    obtain ⟨o3, d3⟩ := ih3 hΔ ⟨litEnvFor_lamDom h2 hσf, ldom⟩
    obtain ⟨-, d4⟩ := ih4 hΔ o3
    obtain ⟨o5, d5⟩ := ih5 hΔ ⟨litEnvFor_lamDom h2 hσf, ldom⟩
    obtain ⟨o8, d8⟩ := ih8 hΔ ⟨litEnvFor_push (litEnvFor_lamBody h2 hσf) (o5.rigidVar _), lbody⟩
    obtain ⟨o9, d9⟩ := ih9 hΔ ⟨litEnvFor_appR h1 hin.1, la⟩
    exact ⟨o8, .appFullLamClosed h1 h2 d3 d4 d5 h6 h7 d8 d9 (fun hd => (ih10 hd hΔ ⟨o5, o9⟩).2)
      (fun hd => (ih11 hd hΔ ⟨o9, o5⟩).2) h12⟩
  case inferAgree h1 h2 _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ ⟨litEnvFor_agree rfl h1 hin.1, hin.2⟩
    exact ⟨o, .inferAgree h1.known h2 d⟩
  case lamIO h1 _ h3 h4 ih2 =>
    intro hΔ hin
    obtain ⟨ldom, lbody⟩ := LitTerm.lam h1 hin.2
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨litEnvFor_lamDom h1 hin.1, ldom⟩
    exact ⟨⟨o2, lbody, litEnvFor_lamBody h1 (litEnvFor_agree_symm rfl h3 hin.1)⟩, .lamIO h1 d2 h3.known h4⟩
  case lamFull h1 _ _ _ h5 h6 _ h8 h9 ih2 ih3 ih4 ih7 =>
    intro hΔ hin
    obtain ⟨ldom, lbody⟩ := LitTerm.lam h1 hin.2
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨litEnvFor_lamDom h1 hin.1, ldom⟩
    obtain ⟨-, d3⟩ := ih3 hΔ o2
    obtain ⟨o4, d4⟩ := ih4 hΔ ⟨litEnvFor_lamDom h1 hin.1, ldom⟩
    obtain ⟨-, d7⟩ := ih7 hΔ ⟨litEnvFor_push (litEnvFor_lamBody h1 hin.1) (o4.rigidVar _), lbody⟩
    exact ⟨⟨o4, lbody, litEnvFor_lamBody h1 (litEnvFor_agree_symm rfl h8 hin.1)⟩,
      .lamFull h1 d2 d3 d4 h5 h6 d7 h8.known h9⟩
  case inferPi h1 _ _ _ h5 h6 _ _ ih2 ih3 ih4 ih7 ih8 =>
    intro hΔ hin
    obtain ⟨ldom, lbody⟩ := LitTerm.pi h1 hin.2
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨litEnvFor_piDom h1 hin.1, ldom⟩
    obtain ⟨-, d3⟩ := ih3 hΔ o2
    obtain ⟨o4, d4⟩ := ih4 hΔ ⟨litEnvFor_piDom h1 hin.1, ldom⟩
    obtain ⟨o7, d7⟩ := ih7 hΔ ⟨litEnvFor_push (litEnvFor_piBody h1 hin.1) (o4.rigidVar _), lbody⟩
    obtain ⟨-, d8⟩ := ih8 hΔ o7
    exact ⟨trivial, .inferPi h1 d2 d3 d4 h5 h6 d7 d8⟩
  case letIO h1 _ _ ih2 ih3 =>
    intro hΔ hin
    obtain ⟨-, lv, lb⟩ := LitTerm.letE h1 hin.2
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨litEnvFor_letVal h1 hin.1, lv⟩
    obtain ⟨o3, d3⟩ := ih3 hΔ ⟨litEnvFor_push (litEnvFor_letBody h1 hin.1) o2, lb⟩
    exact ⟨o3, .letIO h1 d2 d3⟩
  case letFull wrapped _ _ h1 _ _ _ _ _ _ _ _ ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    intro hΔ hin
    obtain ⟨lt, lv, lb⟩ := LitTerm.letE h1 hin.2
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨litEnvFor_letTy h1 hin.1, lt⟩
    obtain ⟨-, d3⟩ := ih3 hΔ o2
    obtain ⟨o4, d4⟩ := ih4 hΔ ⟨litEnvFor_letVal h1 hin.1, lv⟩
    obtain ⟨o5, d5⟩ := ih5 hΔ ⟨litEnvFor_letTy h1 hin.1, lt⟩
    obtain ⟨o8, d8⟩ := ih8 hΔ ⟨litEnvFor_letVal h1 hin.1, lv⟩
    obtain ⟨o9, d9⟩ := ih9 hΔ ⟨litEnvFor_push (litEnvFor_letBody h1 hin.1) (by
      cases wrapped with
      | false => exact o8
      | true => exact ⟨⟨o8, o5⟩, trivial⟩), lb⟩
    exact ⟨o9, .letFull h1 d2 d3 d4 d5 (fun hd => (ih6 hd hΔ ⟨o5, o4⟩).2) (fun hd => (ih7 hd hΔ ⟨o4, o5⟩).2) d8 d9⟩
  case inferProj h1 _ _ _ ih2 ih3 ih4 =>
    intro hΔ hin
    have ls := LitTerm.proj h1 hin.2
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨litEnvFor_projRecv h1 hin.1, ls⟩
    obtain ⟨o3, d3⟩ := ih3 hΔ ⟨litEnvFor_projRecv h1 hin.1, ls⟩
    obtain ⟨o4, d4⟩ := ih4 hΔ ⟨o3, o2⟩
    exact ⟨o4, .inferProj h1 d2 d3 d4⟩
  case ioOfFull _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ hin
    exact ⟨o, .ioOfFull d⟩
  case vSortIO => intro _ _; exact ⟨trivial, .vSortIO⟩
  case vSortFull h1 => intro _ _; exact ⟨trivial, .vSortFull h1⟩
  case vNat h1 h2 => intro _ hin; exact ⟨Named.lit h2, .vNat (ReservedSafe.known (hNat hin) h1) h2⟩
  case vStr _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ hin
    exact ⟨o, .vStr d⟩
  case vLamIO _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ hin
    exact ⟨⟨o, hin.2.1, hin.2.2.2⟩, .vLamIO d⟩
  case vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih6 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ ⟨hin.2.2.1, hin.1⟩
    obtain ⟨-, d2⟩ := ih2 hΔ o1
    obtain ⟨o3, d3⟩ := ih3 hΔ hin
    obtain ⟨-, d6⟩ := ih6 hΔ ⟨litEnvFor_push hin.2.2.2 (o3.rigidVar _), hin.2.1⟩
    exact ⟨⟨o3, hin.2.1, hin.2.2.2⟩, .vLamFull d1 d2 d3 h4 h5 d6⟩
  case vPiIO h1 _ ih =>
    intro hΔ hin
    exact ⟨trivial, .vPiIO h1 (ih hΔ hin).2⟩
  case vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih6 ih7 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ ⟨hin.2.2.1, hin.1⟩
    obtain ⟨-, d2⟩ := ih2 hΔ o1
    obtain ⟨o3, d3⟩ := ih3 hΔ hin
    obtain ⟨o6, d6⟩ := ih6 hΔ ⟨litEnvFor_push hin.2.2.2 (o3.rigidVar _), hin.2.1⟩
    obtain ⟨-, d7⟩ := ih7 hΔ o6
    exact ⟨trivial, .vPiFull d1 d2 d3 h4 h5 d6 d7⟩
  case vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih5 ih6 ih7 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨-, d2⟩ := ih2 hΔ o1
    obtain ⟨o5, d5⟩ := ih5 hΔ ⟨hin, hin.1.rigidVar _⟩
    obtain ⟨o6, d6⟩ := ih6 hΔ o5
    obtain ⟨-, d7⟩ := ih7 hΔ o6
    exact ⟨trivial, .vLamTypeFull d1 d2 h3 h4 d5 d6 d7⟩
  case vNeutral _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.1
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨hin.1.bare, o1, hin.2⟩
    exact ⟨o2, .vNeutral d1 d2⟩
  case vtypeVariant h1 _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ (litTag_tagRel (k := .val) h1 hin)
    exact ⟨o, .vtypeVariant h1 d⟩
  case vtypeIOOfFull _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ hin
    exact ⟨o, .vtypeIOOfFull d⟩
  case spineNil => intro _ hin; exact ⟨hin.2.1, .spineNil⟩
  case spineAppIO _ h2 _ _ ih1 ih3 ih4 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.2.1
    obtain ⟨o3, d3⟩ := ih3 hΔ ⟨o1, hin.2.2.1⟩
    obtain ⟨o4, d4⟩ := ih4 hΔ ⟨hin.1.snocApp hin.2.2.1, o3, hin.2.2.2⟩
    exact ⟨o4, .spineAppIO d1 h2 d3 d4⟩
  case spineAppFull _ h2 _ _ _ _ _ _ ih1 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.2.1
    obtain ⟨o3, d3⟩ := ih3 hΔ o1
    obtain ⟨o4, d4⟩ := ih4 hΔ hin.2.2.1
    obtain ⟨o7, d7⟩ := ih7 hΔ ⟨o1, hin.2.2.1⟩
    obtain ⟨o8, d8⟩ := ih8 hΔ ⟨hin.1.snocApp hin.2.2.1, o7, hin.2.2.2⟩
    exact ⟨o8, .spineAppFull d1 h2 d3 d4 (fun hd => (ih5 hd hΔ ⟨o3, o4⟩).2) (fun hd => (ih6 hd hΔ ⟨o4, o3⟩).2)
      d7 d8⟩
  case instPi _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ ⟨litEnvFor_push hin.1.2.2.2 hin.2, hin.1.2.1⟩
    exact ⟨o, .instPi d⟩
  case instLamType _ ih =>
    intro hΔ hin
    obtain ⟨o, d⟩ := ih hΔ ⟨litEnvFor_push hin.1.2.2 hin.2, hin.1.2.1⟩
    exact ⟨o, .instLamType d⟩
  case levelSort _ ih => intro hΔ hin; exact ⟨trivial, .levelSort (ih hΔ hin).2⟩
  case levelPi _ h2 _ _ h5 h6 _ _ ih1 ih3 ih4 ih7 ih8 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin
    obtain ⟨o3, d3⟩ := ih3 hΔ o1
    obtain ⟨-, d4⟩ := ih4 hΔ o3
    obtain ⟨o7, d7⟩ := ih7 hΔ ⟨o1, o3.rigidVar _⟩
    exact ⟨trivial, .levelPi d1 h2 d3 d4 h5 h6 d7 (ih8 hΔ o7).2⟩
  case levelNeutral _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    exact ⟨trivial, .levelNeutral d1 d2 (ih3 hΔ o2).2⟩
  case propSort _ ih => intro hΔ hin; exact ⟨trivial, .propSort (ih hΔ hin).2⟩
  case propPi _ h2 _ h4 h5 _ _ ih1 ih3 ih6 ih7 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin
    obtain ⟨o3, d3⟩ := ih3 hΔ o1
    obtain ⟨o6, d6⟩ := ih6 hΔ ⟨o1, o3.rigidVar _⟩
    exact ⟨trivial, .propPi d1 h2 d3 h4 h5 d6 (ih7 hΔ o6).2⟩
  case propYes _ _ _ h4 ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    exact ⟨trivial, .propYes d1 d2 (ih3 hΔ o2).2 h4⟩
  case propNo _ _ _ h4 ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin
    obtain ⟨o2, d2⟩ := ih2 hΔ o1
    exact ⟨trivial, .propNo d1 d2 (ih3 hΔ o2).2 h4⟩
  case propGuardSkip => intro _ _; exact ⟨trivial, .propGuardSkip⟩
  case propGuardCheck _ ih => intro hΔ hin; exact ⟨trivial, .propGuardCheck (ih hΔ hin).2⟩
  case projPropIO => intro _ _; exact ⟨trivial, .projPropIO⟩
  case projPropDeclared h1 => intro _ _; exact ⟨trivial, .projPropDeclared h1⟩
  case projPropCheck h1 _ ih => intro hΔ hin; exact ⟨trivial, .projPropCheck h1 (ih hΔ hin).2⟩
  case projType _ h2 h3 h4 h5 h6 _ _ _ _ _ h12 _ _ ih1 ih7 ih8 ih9 ih10 ih11 ih13 ih14 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ hin.2
    obtain ⟨-, d7⟩ := ih7 hΔ o1
    obtain ⟨o8, d8⟩ := ih8 hΔ trivial
    obtain ⟨o9, d9⟩ := ih9 hΔ ⟨o8, o1.2.take _⟩
    obtain ⟨o10, d10⟩ := ih10 hΔ ⟨hin.1, o9⟩
    obtain ⟨o11, d11⟩ := ih11 hΔ o10
    obtain ⟨o13, d13⟩ := ih13 hΔ o11
    obtain ⟨-, d14⟩ := ih14 hΔ o13
    exact ⟨o13, .projType d1 h2 h3 h4 h5 h6 d7 d8 d9 d10 d11 h12 d13 d14⟩
  case projFieldsDone => intro _ hin; exact ⟨hin.2, .projFieldsDone⟩
  case projFieldsUses h1 _ h3 _ _ _ _ _ ih2 ih4 ih5 ih6 ih7 ih8 =>
    intro hΔ hin
    obtain ⟨o2, d2⟩ := ih2 hΔ hin.2
    obtain ⟨o6, d6⟩ := ih6 hΔ hin.1
    obtain ⟨o7, d7⟩ := ih7 hΔ ⟨o2, o6⟩
    obtain ⟨o8, d8⟩ := ih8 hΔ ⟨hin.1, o7⟩
    exact ⟨o8, .projFieldsUses h1 d2 h3 (fun hp => (ih4 hp hΔ o2).2)
      (fun hp => (ih5 hp hΔ (ih4 hp hΔ o2).1).2) d6 d7 d8⟩
  case projFieldsAvoids h1 _ h3 h4 _ _ ih2 ih5 ih6 =>
    intro hΔ hin
    obtain ⟨o2, d2⟩ := ih2 hΔ hin.2
    obtain ⟨o5, d5⟩ := ih5 hΔ ⟨o2, trivial⟩
    obtain ⟨o6, d6⟩ := ih6 hΔ ⟨hin.1, o5⟩
    exact ⟨o6, .projFieldsAvoids h1 d2 h3 h4.known d5 d6⟩
  case checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ ⟨hin.1, hin.2.2.1⟩
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨hin.2.1, hin.2.2.2⟩
    exact ⟨trivial, .checkValueBase d1 d2 (fun hd => (ih3 hd hΔ ⟨o1, o2⟩).2) (fun hd => (ih4 hd hΔ ⟨o2, o1⟩).2)⟩
  case checkValueLamSame h1 h2 _ h4 h5 _ ih3 ih6 =>
    intro hΔ hin
    obtain ⟨la, lbody⟩ := LitTerm.lam h1 hin.2.2.1
    obtain ⟨-, ltb⟩ := LitTerm.pi h2 hin.2.2.2
    obtain ⟨o3, d3⟩ := ih3 hΔ ⟨litEnvFor_lamDom h1 hin.1, la⟩
    exact ⟨trivial, .checkValueLamSame h1 h2 d3 h4 h5
      (ih6 hΔ ⟨litEnvFor_push (litEnvFor_lamBody h1 hin.1) (o3.rigidVar _),
        litEnvFor_push (litEnvFor_piBody h2 hin.2.1) (o3.rigidVar _), lbody, ltb⟩).2⟩
  case checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih4 ih5 ih6 ih7 ih8 ih9 ih12 =>
    intro hΔ hin
    obtain ⟨la, lbody⟩ := LitTerm.lam h1 hin.2.2.1
    obtain ⟨lb, ltb⟩ := LitTerm.pi h2 hin.2.2.2
    obtain ⟨o4, d4⟩ := ih4 hΔ ⟨litEnvFor_lamDom h1 hin.1, la⟩
    obtain ⟨-, d5⟩ := ih5 hΔ o4
    obtain ⟨o6, d6⟩ := ih6 hΔ ⟨litEnvFor_lamDom h1 hin.1, la⟩
    obtain ⟨o7, d7⟩ := ih7 hΔ ⟨litEnvFor_piDom h2 hin.2.1, lb⟩
    exact ⟨trivial, .checkValueLamDiff h1 h2 h3 d4 d5 d6 d7 (fun hd => (ih8 hd hΔ ⟨o6, o7⟩).2)
      (fun hd => (ih9 hd hΔ ⟨o7, o6⟩).2) h10 h11
      (ih12 hΔ ⟨litEnvFor_push (litEnvFor_lamBody h1 hin.1) (o6.rigidVar _),
        litEnvFor_push (litEnvFor_piBody h2 hin.2.1) (o6.rigidVar _), lbody, ltb⟩).2⟩


end Layered.Nbe
