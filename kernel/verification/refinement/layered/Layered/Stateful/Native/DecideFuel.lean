import Model.ProofParts
import Layered.Stateful.Native.PrimRec

/-!
# Native Arithmetic Verifier Bridge — Decidability, `dite`, Fuel Recursion, `div`, and `mod` (Twin + Masked)

Mechanical builder, head-extraction, and schema-verifier soundness lemmas connecting Twin runs of:
- `native.Logic` / `Verifier.{dite_schemas, decides, decides_bool, decides_le}` to
  `Model.Native.{LogicHeads, DiteSchC, DecSchC, DecBoolSchC}` (`theory/Model/Native/Decide.lean`);
- `native.Fuel` / `native.Recursion` / `Verifier.{fuel_schemas, fuel_entry_branch_schemas,
  fuel_entry_schemas, fuel_step_branch_schemas, fuel_step_schemas, fuel_recursion,
  mod_branch_schemas, mod_unfold_schemas, modulo}` to `Model.Native.{FuelHeads, RecHeads,
  FuelSchC, RecSchC, ModSchC}` (`theory/Model/Native/FuelRec.lean`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical
open Model.Native

namespace Layered.Stateful.Native

open scoped Model.ProofParts

/-! ### 0. Generic `VRead` weakening and `MBody` stepping helpers -/

/-- `VExt` preserves term-index bounds across arbitrary ghost indices `G, G'`. -/
theorem termLen_mono_of_vext' {v w : native.Verifier} {G G' : Ghost} {Δ : Layered.Nbe.Ctx} {e : U32}
    (hst : VState G Δ v) (hst' : VState G' Δ w) (hx : VExt v w) (he : e.val < Leap.Refinement.Terms.termLen v.en.t.scope) :
    e.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  obtain ⟨r, hr⟩ := hst.storeOK.terms.decodes e he
  exact Layered.Check.rawTermDenotes_lt hst'.storeOK.terms.store (hr.mono hx.cells)

/-- Step a `MBody.bind (MBody.ofBody b) k` while preserving `AllReplies (LegalReply pureClosures o)`. -/
theorem mbody_bind_legal {I : Type} {In Out : I → Type} {α β : Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)}
    {b : Body pureSignature α} {k : α → MBody pureSignature I In Out β}
    {o : Option InputId} {q rest : Cursor pureSignature} {y : β}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (h : (MBody.bind (MBody.ofBody b) k).evalWith calls
      (MBody.bind (MBody.ofBody b) k).entry q = .ok (y, rest)) :
    ∃ a mid, b.eval b.entry q = .ok (a, mid) ∧
      AllReplies (LegalReply pureClosures o) mid ∧
      (k a).evalWith calls (k a).entry mid = .ok (y, rest) := by
  obtain ⟨a, mid, hb, hk⟩ := MBody.evalWith_bind_ok h
  have hb' := MBody.evalWith_ofBody_ok hb
  obtain ⟨_, cut⟩ := body_prefix _ _ hb'
  exact ⟨a, mid, hb', allReplies_suffix (cut ▸ legal), hk⟩

/-- Step a `MBody.bind (MBody.lift v) k`. -/
theorem mbody_bind_lift_ok {I : Type} {In Out : I → Type} {α β : Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)}
    {v : Result α} {k : α → MBody pureSignature I In Out β}
    {q rest : Cursor pureSignature} {y : β}
    (h : (MBody.bind (MBody.lift v) k).evalWith calls
      (MBody.bind (MBody.lift v) k).entry q = .ok (y, rest)) :
    ∃ a, v = .ok a ∧ (k a).evalWith calls (k a).entry q = .ok (y, rest) := by
  obtain ⟨a, mid, hv, hk⟩ := MBody.evalWith_bind_ok h
  obtain ⟨hv', rfl⟩ := MBody.evalWith_lift_ok hv
  exact ⟨a, hv', hk⟩

/-- Weaken a closed `VRead` (at `ps = []`) to any valid placeholder telescope `(ps, Γ)`. -/
theorem VRead.wkClosed {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {e : U32} {eE : Expr L.ζ 0 0}
    (h : VRead L v S_drop g K₀ List.nil .nil e eE) :
    ∀ {ps : List U32} (Γ : Metalean.Ctx L.ζ 0 0 ps.length),
      ps.Nodup → (∀ p ∈ ps, p.val < v.next.val) →
      VRead L v S_drop g K₀ ps Γ e (Model.Native.w eE) := by
  intro ps
  induction ps using List.reverseRecOn with
  | nil =>
    intro Γ _ _
    cases Γ
    simpa [Model.Native.w, Expr.wkClosed, Expr.rename_id] using h
  | append_singleton ps p ih =>
    intro Γ hnd hlt
    have hnd1 : ps.Nodup := (List.nodup_append.mp hnd).1
    have hfresh : p ∉ ps := fun hm => (List.nodup_append.mp hnd).2.2 p hm p (List.mem_singleton_self p) rfl
    have hlt1 : ∀ q ∈ ps, q.val < v.next.val := fun q hq => hlt q (List.mem_append_left [p] hq)
    have hp : p.val < v.next.val := hlt p (List.mem_append_right ps (List.mem_singleton_self p))
    have hlen : (ps ++ [p]).length = ps.length + 1 := by simp
    have step : ∀ {n : Nat} (hn : n = ps.length + 1) (Γ1 : Metalean.Ctx L.ζ 0 0 n),
        ∃ (Γ0 : Metalean.Ctx L.ζ 0 0 ps.length) (D0 : Expr L.ζ 0 ps.length),
          HEq Γ1 (Γ0.snoc D0) := by
      intro n hn Γ1; subst hn; cases Γ1 with | snoc Γ0 D0 => exact ⟨Γ0, D0, HEq.rfl⟩
    obtain ⟨Γ0, D0, hΓ⟩ := step hlen Γ
    have hwk := VRead.wk (D := D0) (ih Γ0 hnd1 hlt1) hfresh hp
    have hEqΓ : (by simpa [List.length_append] using Γ0.snoc D0 :
        Metalean.Ctx L.ζ 0 0 (ps ++ [p]).length) = Γ :=
      eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ (Γ0.snoc D0)).trans hΓ.symm)
    have hEqE : (by simpa [List.length_append] using (Model.Native.w (n := ps.length) eE).wk :
        Expr L.ζ 0 (ps ++ [p]).length) = Model.Native.w eE := by
      have h1 : (Model.Native.w (n := ps.length) eE).wk = Model.Native.w (n := ps.length + 1) eE := by
        simp [Model.Native.w, Expr.wkClosed, Expr.wk, Expr.wkFrom]
      have h2 : ∀ {m : Nat} (hm : ps.length + 1 = m),
          HEq (Model.Native.w (n := ps.length + 1) eE) (Model.Native.w (n := m) eE) := by
        intro m hm; subst hm; rfl
      have h3 : HEq ((Model.Native.w (n := ps.length) eE).wk) (Model.Native.w (n := (ps ++ [p]).length) eE) := by
        rw [h1]; exact h2 hlen.symm
      exact eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ ((Model.Native.w (n := ps.length) eE).wk)).trans h3)
    rw [← hEqΓ, ← hEqE]
    exact hwk

/-- Weaken a `VRead` of `Model.Native.v` by one variable, targeting `Γ' = Γ.snoc D` without casts. -/
theorem VRead.wkVar {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {p e : U32}
    {D : Expr L.ζ 0 ps.length} {i : Nat} {hi : i < ps.length}
    (h : VRead L v S_drop g K₀ ps Γ e (Model.Native.v (k := ps.length) i (hi := hi)))
    (hfresh : p ∉ ps) (hp : p.val < v.next.val)
    (Γ' : Metalean.Ctx L.ζ 0 0 (ps ++ [p]).length)
    (hΓ : HEq Γ' (Γ.snoc D) := by rfl) :
    VRead L v S_drop g K₀ (ps ++ [p]) Γ' e
      (Model.Native.v (k := (ps ++ [p]).length) i (hi := by simp; omega)) := by
  have hwk := VRead.wk (D := D) h hfresh hp
  have hEqΓ : (by simpa [List.length_append] using Γ.snoc D :
      Metalean.Ctx L.ζ 0 0 (ps ++ [p]).length) = Γ' :=
    eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ (Γ.snoc D)).trans hΓ.symm)
  have hwkV : (Model.Native.v (ζ := L.ζ) (k := ps.length) i (hi := hi)).wk =
      Model.Native.v (ζ := L.ζ) (k := ps.length + 1) i (hi := by omega) := by
    exact Expr.var_wk ⟨i, hi⟩
  have h1 : ∀ {m : Nat} (hm : ps.length + 1 = m),
      HEq (Model.Native.v (ζ := L.ζ) (k := ps.length + 1) i (hi := by omega))
        (Model.Native.v (ζ := L.ζ) (k := m) i (hi := by omega)) := by
    intro m hm; subst hm; rfl
  have hEqE : (by simpa [List.length_append] using (Model.Native.v (k := ps.length) i (hi := hi)).wk :
      Expr L.ζ 0 (ps ++ [p]).length) = Model.Native.v (k := (ps ++ [p]).length) i (hi := by simp; omega) :=
    eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ ((Model.Native.v (ζ := L.ζ) (k := ps.length) i (hi := hi)).wk)).trans
      (by rw [hwkV]; exact h1 (by simp)))
  rw [hEqΓ, hEqE] at hwk
  exact hwk

/-- Single-argument specialization of `v_appP` on a 1-element `Array.to_slice`. -/
theorem v_app1P {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f a i : U32} {fE aE : Expr L.ζ 0 ps.length}
    {h : ([a] : List U32).length = 1#usize.val}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hf : VRead L v S_drop g K₀ ps Γ f fE)
    (ha : VRead L v S_drop g K₀ ps Γ a aE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f (Array.make 1#usize ([a]) h).to_slice).eval
      (Twin.Body.Kernel.native.Verifier.app v f (Array.make 1#usize ([a]) h).to_slice).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (.app fE aE) :=
  v_appP (args := (Array.make 1#usize ([a]) h).to_slice) (argsE := [aE]) hst hf
    (by simpa [Array.to_slice, Array.make] using List.Forall₂.cons ha .nil) legal hcall

/-! ### 1. Head-coupling structures (`LogicMatch`, `FuelMatch`, `RecMatch`) -/

/-- Coupling of `native.Logic` handles to `Model.Native.LogicHeads L.E` (`dite` at level `1`,
the remaining 5 heads at level `0`), all inside `CFootprint` and kept by `S_drop`. -/
structure LogicMatch (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (l : native.Logic) (Lh : LogicHeads L.E) : Prop where
  footDite : CFootprint (maskedNatFree v S_drop) g K₀ l.dite
  keptDite : S_drop l.dite = false
  footDecidable : CFootprint (maskedNatFree v S_drop) g K₀ l.decidable
  keptDecidable : S_drop l.decidable = false
  footIntro : CFootprint (maskedNatFree v S_drop) g K₀ l.intro
  keptIntro : S_drop l.intro = false
  footFalse : CFootprint (maskedNatFree v S_drop) g K₀ l.false_
  keptFalse : S_drop l.false_ = false
  footReflects : CFootprint (maskedNatFree v S_drop) g K₀ l.reflects
  keptReflects : S_drop l.reflects = false
  footReflDec : CFootprint (maskedNatFree v S_drop) g K₀ l.reflects_decide
  keptReflDec : S_drop l.reflects_decide = false
  dite : DenotesHead L l.dite 1 Lh.dite
  decidable : DenotesHead L l.decidable 0 Lh.decidable
  intro : DenotesHead L l.intro 0 Lh.intro
  false_ : DenotesHead L l.false_ 0 Lh.false_
  reflects : DenotesHead L l.reflects 0 Lh.reflects
  reflectsDecide : DenotesHead L l.reflects_decide 0 Lh.reflectsDecide

/-- Coupling of `native.Fuel` handles to `Model.Native.FuelHeads L.E` (all at level `0`;
`decLe` is tracked separately only where `Nat.decLe` is schema-checked). -/
structure FuelMatch (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (f : native.Fuel) (Fh : FuelHeads L.E) : Prop where
  footLe : CFootprint (maskedNatFree v S_drop) g K₀ f.le
  keptLe : S_drop f.le = false
  footSub : CFootprint (maskedNatFree v S_drop) g K₀ f.sub
  keptSub : S_drop f.sub = false
  footLtSucc : CFootprint (maskedNatFree v S_drop) g K₀ f.lt_succ_self
  keptLtSucc : S_drop f.lt_succ_self = false
  footLemma : CFootprint (maskedNatFree v S_drop) g K₀ f.«lemma»
  keptLemma : S_drop f.«lemma» = false
  le : DenotesHead L f.le 0 Fh.le
  sub : DenotesHead L f.sub 0 Fh.sub
  ltSuccSelf : DenotesHead L f.lt_succ_self 0 Fh.ltSuccSelf
  «lemma» : DenotesHead L f.«lemma» 0 Fh.«lemma»

/-- Coupling of `native.Recursion` handles to `Model.Native.RecHeads L.E`. -/
structure RecMatch (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (r : native.Recursion) (Rh : RecHeads L.E) : Prop where
  footGo : CFootprint (maskedNatFree v S_drop) g K₀ r.go
  keptGo : S_drop r.go = false
  footEntry : CFootprint (maskedNatFree v S_drop) g K₀ r.entry
  keptEntry : S_drop r.entry = false
  go : DenotesHead L r.go 0 Rh.go
  entry : DenotesHead L r.entry 0 Rh.entry
  divEq : Rh.division = r.division

theorem LogicMatch.of_vext {v w : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {l : native.Logic} {Lh : LogicHeads L.E}
    (h : LogicMatch v S_drop g K₀ L l Lh) (hext : VExt v w) : LogicMatch w S_drop g K₀ L l Lh :=
  ⟨cfootprint_of_vext h.footDite hext, h.keptDite,
   cfootprint_of_vext h.footDecidable hext, h.keptDecidable,
   cfootprint_of_vext h.footIntro hext, h.keptIntro,
   cfootprint_of_vext h.footFalse hext, h.keptFalse,
   cfootprint_of_vext h.footReflects hext, h.keptReflects,
   cfootprint_of_vext h.footReflDec hext, h.keptReflDec,
   h.dite, h.decidable, h.intro, h.false_, h.reflects, h.reflectsDecide⟩

theorem FuelMatch.of_vext {v w : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {f : native.Fuel} {Fh : FuelHeads L.E}
    (h : FuelMatch v S_drop g K₀ L f Fh) (hext : VExt v w) : FuelMatch w S_drop g K₀ L f Fh :=
  ⟨cfootprint_of_vext h.footLe hext, h.keptLe,
   cfootprint_of_vext h.footSub hext, h.keptSub,
   cfootprint_of_vext h.footLtSucc hext, h.keptLtSucc,
   cfootprint_of_vext h.footLemma hext, h.keptLemma,
   h.le, h.sub, h.ltSuccSelf, h.«lemma»⟩

theorem RecMatch.of_vext {v w : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {r : native.Recursion} {Rh : RecHeads L.E}
    (h : RecMatch v S_drop g K₀ L r Rh) (hext : VExt v w) : RecMatch w S_drop g K₀ L r Rh :=
  ⟨cfootprint_of_vext h.footGo hext, h.keptGo,
   cfootprint_of_vext h.footEntry hext, h.keptEntry,
   h.go, h.entry, h.divEq⟩

/-! ### 2. Logic / decidability Twin builders -/

theorem v_notP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {l : native.Logic} {Lh : LogicHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {p i : U32} {pE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hp : VRead L v S_drop g K₀ ps Γ p pE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.not v l p).eval
      (Twin.Body.Kernel.native.Verifier.not v l p).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Lh.not pE) := by
  rw [Twin.Body.Kernel.native.Verifier.not.eq_body] at hcall
  obtain ⟨⟨f1, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨hst1, hx1, hn1, hrF⟩ := v_cP hst ⟨hp.1, hp.2.1⟩ hL.footFalse hL.keptFalse hL.false_ legal hc
  obtain ⟨hst2, hx2, hn2, hrA⟩ := v_arrowP hst1 (hp.mono hx1) hrF legal1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hrA⟩

theorem v_decidableP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {l : native.Logic} {Lh : LogicHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {p i : U32} {pE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hp : VRead L v S_drop g K₀ ps Γ p pE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decidable v l p).eval
      (Twin.Body.Kernel.native.Verifier.decidable v l p).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Lh.dec pE) := by
  rw [Twin.Body.Kernel.native.Verifier.decidable.eq_body] at hcall
  obtain ⟨⟨d1, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hrD⟩ := v_cP hst ⟨hp.1, hp.2.1⟩ hL.footDecidable hL.keptDecidable hL.decidable legal hc
  obtain ⟨hst2, hx2, hn2, hrA⟩ := v_appP (argsE := [pE]) hst1 hrD (.cons (hp.mono hx1) .nil) legal1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hrA⟩

theorem v_diteP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p d t e i : U32} {pE dE tE eE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hp : VRead L v S_drop g K₀ ps Γ p pE) (hd : VRead L v S_drop g K₀ ps Γ d dE)
    (ht : VRead L v S_drop g K₀ ps Γ t tE) (he : VRead L v S_drop g K₀ ps Γ e eE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.dite v l p d t e).eval
      (Twin.Body.Kernel.native.Verifier.dite v l p d t e).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Lh.diteNat P pE dE tE eE) := by
  rw [Twin.Body.Kernel.native.Verifier.dite.eq_body] at hcall
  obtain ⟨⟨f1, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨nat, v2⟩, _, hnat, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hrF⟩ :=
    v_c1P (k := 1#usize) hst hW ⟨hp.1, hp.2.1⟩ hL.footDite hL.keptDite hL.dite legal hc
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hst2, hx2, hn2, hrN⟩ :=
    v_natP hst1 hW1 ⟨hp.1, fun q hq => Nat.lt_of_lt_of_le (hp.2.1 q hq) hx1.nextLe⟩ legal1 hnat
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrA⟩ := v_appP (argsE := [P.N, pE, dE, tE, eE]) hst2 (hrF.mono hx2)
    (.cons hrN (.cons (hp.mono hx12) (.cons (hd.mono hx12) (.cons (ht.mono hx12) (.cons (he.mono hx12) .nil)))))
    legal2 hcall
  exact ⟨hst3, hx12.trans hx3, hn3.trans (hn2.trans hn1), hrA⟩

theorem v_cditeP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p d x y i : U32} {pE dE xE yE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hp : VRead L v S_drop g K₀ ps Γ p pE) (hd : VRead L v S_drop g K₀ ps Γ d dE)
    (hx : VRead L v S_drop g K₀ ps Γ x xE) (hy : VRead L v S_drop g K₀ ps Γ y yE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.cdite v l p d x y).eval
      (Twin.Body.Kernel.native.Verifier.cdite v l p d x y).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Lh.cditeNat P pE dE xE yE) := by
  rw [Twin.Body.Kernel.native.Verifier.cdite.eq_body] at hcall
  obtain ⟨⟨t, v1⟩, _, hk1, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨np, v2⟩, _, hnot, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨⟨e, v3⟩, _, hk2, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨hst1, hx1, hn1, hrT⟩ := v_konstP hst hp hx legal hk1
  obtain ⟨hst2, hx2, hn2, hrNP⟩ := v_notP hst1 (hL.of_vext hx1) (hp.mono hx1) legal1 hnot
  obtain ⟨hst3, hx3, hn3, hrE⟩ := v_konstP hst2 hrNP (hy.mono (hx1.trans hx2)) legal2 hk2
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨hst4, hx4, hn4, hrD⟩ := v_diteP hst3 (hst.vworld_mono hW hx13) (hL.of_vext hx13)
    (hp.mono hx13) (hd.mono hx13) (hrT.mono (hx2.trans hx3)) hrE legal3 hcall
  exact ⟨hst4, hx13.trans hx4, hn4.trans (hn3.trans (hn2.trans hn1)), hrD⟩

theorem v_introP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {l : native.Logic} {Lh : LogicHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p b r i : U32} {pE bE rE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hp : VRead L v S_drop g K₀ ps Γ p pE) (hb : VRead L v S_drop g K₀ ps Γ b bE)
    (hr : VRead L v S_drop g K₀ ps Γ r rE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.intro v l p b r).eval
      (Twin.Body.Kernel.native.Verifier.intro v l p b r).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Lh.introApp pE bE rE) := by
  rw [Twin.Body.Kernel.native.Verifier.intro.eq_body] at hcall
  obtain ⟨⟨f1, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hrF⟩ := v_cP hst ⟨hp.1, hp.2.1⟩ hL.footIntro hL.keptIntro hL.intro legal hc
  obtain ⟨hst2, hx2, hn2, hrA⟩ := v_appP (argsE := [pE, bE, rE]) hst1 hrF
    (.cons (hp.mono hx1) (.cons (hb.mono hx1) (.cons (hr.mono hx1) .nil))) legal1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hrA⟩

theorem v_reflectsP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {l : native.Logic} {Lh : LogicHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {b p i : U32} {bE pE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hb : VRead L v S_drop g K₀ ps Γ b bE) (hp : VRead L v S_drop g K₀ ps Γ p pE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.reflects v l b p).eval
      (Twin.Body.Kernel.native.Verifier.reflects v l b p).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Lh.reflApp bE pE) := by
  rw [Twin.Body.Kernel.native.Verifier.reflects.eq_body] at hcall
  exact v_app2P hst hL.footReflects hL.keptReflects hL.reflects hb hp legal hcall

theorem v_reflects_decideP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {l : native.Logic} {Lh : LogicHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p d i : U32} {pE dE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hp : VRead L v S_drop g K₀ ps Γ p pE) (hd : VRead L v S_drop g K₀ ps Γ d dE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.reflects_decide v l p d).eval
      (Twin.Body.Kernel.native.Verifier.reflects_decide v l p d).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Lh.reflDecApp pE dE) := by
  rw [Twin.Body.Kernel.native.Verifier.reflects_decide.eq_body] at hcall
  exact v_app2P hst hL.footReflDec hL.keptReflDec hL.reflectsDecide hp hd legal hcall

theorem v_eqP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {eq α x y i : U32} {eqH : Expr L.ζ 0 0} {αE xE yE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ eq) (hkept : S_drop eq = false)
    (hhead : DenotesHead L eq 1 eqH)
    (hα : VRead L v S_drop g K₀ ps Γ α αE) (hx : VRead L v S_drop g K₀ ps Γ x xE)
    (hy : VRead L v S_drop g K₀ ps Γ y yE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.eq v eq α x y).eval
      (Twin.Body.Kernel.native.Verifier.eq v eq α x y).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (ap (Model.Native.w eqH) ([αE, xE, yE])) := by
  rw [Twin.Body.Kernel.native.Verifier.eq.eq_body] at hcall
  obtain ⟨⟨f1, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hrF⟩ := v_c1P (k := 1#usize) hst hW ⟨hα.1, hα.2.1⟩ hfoot hkept hhead legal hc
  obtain ⟨hst2, hx2, hn2, hrA⟩ := v_appP (argsE := [αE, xE, yE]) hst1 hrF
    (.cons (hα.mono hx1) (.cons (hx.mono hx1) (.cons (hy.mono hx1) .nil))) legal1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hrA⟩

/-! ### 3. Fuel & recursion Twin builders -/

theorem v_leP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {a b i : U32} {aE bE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (ha : VRead L v S_drop g K₀ ps Γ a aE) (hb : VRead L v S_drop g K₀ ps Γ b bE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.le v f a b).eval
      (Twin.Body.Kernel.native.Verifier.le v f a b).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Fh.leApp aE bE) := by
  rw [Twin.Body.Kernel.native.Verifier.le.eq_body] at hcall
  exact v_app2P hst hF.footLe hF.keptLe hF.le ha hb legal hcall

theorem v_ltP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {a b i : U32} {aE bE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (ha : VRead L v S_drop g K₀ ps Γ a aE) (hb : VRead L v S_drop g K₀ ps Γ b bE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.lt v f a b).eval
      (Twin.Body.Kernel.native.Verifier.lt v f a b).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Fh.ltApp P aE bE) := by
  rw [Twin.Body.Kernel.native.Verifier.lt.eq_body] at hcall
  obtain ⟨⟨sa, v1⟩, _, hsc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨hst1, hx1, hn1, hrS⟩ := v_succP hst hW ha legal hsc
  obtain ⟨hst2, hx2, hn2, hrL⟩ := v_leP hst1 (hF.of_vext hx1) hrS (hb.mono hx1) legal1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hrL⟩

theorem v_lt_succ_selfP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {x i : U32} {xE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hx : VRead L v S_drop g K₀ ps Γ x xE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.lt_succ_self v f x).eval
      (Twin.Body.Kernel.native.Verifier.lt_succ_self v f x).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Fh.ltSuccApp xE) := by
  rw [Twin.Body.Kernel.native.Verifier.lt_succ_self.eq_body] at hcall
  obtain ⟨⟨c1, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hrC⟩ := v_cP hst ⟨hx.1, hx.2.1⟩ hF.footLtSucc hF.keptLtSucc hF.ltSuccSelf legal hc
  obtain ⟨hst2, hx2, hn2, hrA⟩ := v_appP (argsE := [xE]) hst1 hrC (.cons (hx.mono hx1) .nil) legal1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hrA⟩

theorem v_fuel_lemmaP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {a0 a1 a2 a3 a4 a5 i : U32} {xE yE fuE hyE hleE hE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (h0 : VRead L v S_drop g K₀ ps Γ a0 xE) (h1 : VRead L v S_drop g K₀ ps Γ a1 yE)
    (h2 : VRead L v S_drop g K₀ ps Γ a2 fuE) (h3 : VRead L v S_drop g K₀ ps Γ a3 hyE)
    (h4 : VRead L v S_drop g K₀ ps Γ a4 hleE) (h5 : VRead L v S_drop g K₀ ps Γ a5 hE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_lemma v f (Array.make 6#usize ([a0, a1, a2, a3, a4, a5]))).eval
      (Twin.Body.Kernel.native.Verifier.fuel_lemma v f (Array.make 6#usize ([a0, a1, a2, a3, a4, a5]))).entry q =
      .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (Fh.lemmaApp xE yE fuE hyE hleE hE) := by
  rw [Twin.Body.Kernel.native.Verifier.fuel_lemma.eq_body] at hcall
  obtain ⟨⟨c1, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hrC⟩ := v_cP hst ⟨h0.1, h0.2.1⟩ hF.footLemma hF.keptLemma hF.«lemma» legal hc
  obtain ⟨hst2, hx2, hn2, hrA⟩ := v_appP (argsE := [xE, yE, fuE, hyE, hleE, hE]) hst1 hrC
    (.cons (h0.mono hx1) (.cons (h1.mono hx1) (.cons (h2.mono hx1) (.cons (h3.mono hx1)
      (.cons (h4.mono hx1) (.cons (h5.mono hx1) .nil)))))) legal1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hrA⟩

theorem v_base_caseP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {x i : U32} {xE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hR : RecMatch v S_drop g K₀ L r Rh)
    (hx : VRead L v S_drop g K₀ ps Γ x xE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.base_case v r x).eval
      (Twin.Body.Kernel.native.Verifier.base_case v r x).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Rh.baseApp P xE) := by
  rcases r with ⟨go, entry, div⟩
  have hdiv := hR.divEq
  cases div with
  | true =>
    rw [Twin.Body.Kernel.native.Verifier.base_case.eq_body] at hcall
    rw [dite_eq_left (by rfl : true = true)] at hcall
    have h1 : Rh.baseApp P xE = P.Z := by simp [RecHeads.baseApp, hdiv]
    rw [h1]
    exact v_zeroP hst hW ⟨hx.1, hx.2.1⟩ legal hcall
  | false =>
    rw [Twin.Body.Kernel.native.Verifier.base_case.eq_body] at hcall
    rw [dite_eq_right (by decide : ¬ (false = true))] at hcall
    obtain ⟨fin, _⟩ := body_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    have h1 : Rh.baseApp P xE = xE := by simp [RecHeads.baseApp, hdiv]
    rw [h1]
    exact ⟨hst, VExt.refl _, rfl, hx⟩

theorem v_stepP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {e i : U32} {eE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hR : RecMatch v S_drop g K₀ L r Rh)
    (he : VRead L v S_drop g K₀ ps Γ e eE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.step v r e).eval
      (Twin.Body.Kernel.native.Verifier.step v r e).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Rh.stepApp P eE) := by
  rcases r with ⟨go, entry, div⟩
  have hdiv := hR.divEq
  cases div with
  | true =>
    rw [Twin.Body.Kernel.native.Verifier.step.eq_body] at hcall
    rw [dite_eq_left (by rfl : true = true)] at hcall
    have h1 : Rh.stepApp P eE = P.S eE := by simp [RecHeads.stepApp, hdiv]
    rw [h1]
    exact v_succP hst hW he legal hcall
  | false =>
    rw [Twin.Body.Kernel.native.Verifier.step.eq_body] at hcall
    rw [dite_eq_right (by decide : ¬ (false = true))] at hcall
    obtain ⟨fin, _⟩ := body_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    have h1 : Rh.stepApp P eE = eE := by simp [RecHeads.stepApp, hdiv]
    rw [h1]
    exact ⟨hst, VExt.refl _, rfl, he⟩

theorem v_goP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {r : native.Recursion} {Rh : RecHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {a0 a1 a2 a3 a4 i : U32} {yE hyE fuE xE hE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hR : RecMatch v S_drop g K₀ L r Rh)
    (h0 : VRead L v S_drop g K₀ ps Γ a0 yE) (h1 : VRead L v S_drop g K₀ ps Γ a1 hyE)
    (h2 : VRead L v S_drop g K₀ ps Γ a2 fuE) (h3 : VRead L v S_drop g K₀ ps Γ a3 xE)
    (h4 : VRead L v S_drop g K₀ ps Γ a4 hE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.go v r (Array.make 5#usize ([a0, a1, a2, a3, a4]))).eval
      (Twin.Body.Kernel.native.Verifier.go v r (Array.make 5#usize ([a0, a1, a2, a3, a4]))).entry q =
      .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (Rh.goApp yE hyE fuE xE hE) := by
  rw [Twin.Body.Kernel.native.Verifier.go.eq_body] at hcall
  obtain ⟨⟨c1, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hrC⟩ := v_cP hst ⟨h0.1, h0.2.1⟩ hR.footGo hR.keptGo hR.go legal hc
  obtain ⟨hst2, hx2, hn2, hrA⟩ := v_appP (argsE := [yE, hyE, fuE, xE, hE]) hst1 hrC
    (.cons (h0.mono hx1) (.cons (h1.mono hx1) (.cons (h2.mono hx1) (.cons (h3.mono hx1)
      (.cons (h4.mono hx1) .nil))))) legal1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hrA⟩

theorem v_on_positiveP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {r : native.Recursion} {Rh : RecHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {x y i : U32} {xE yE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hR : RecMatch v S_drop g K₀ L r Rh)
    (hx : VRead L v S_drop g K₀ ps Γ x xE) (hy : VRead L v S_drop g K₀ ps Γ y yE)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.on_positive v f r x y).eval
      (Twin.Body.Kernel.native.Verifier.on_positive v f r x y).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧
      VRead L w S_drop g K₀ ps Γ i (Fh.onPositive P Rh xE yE) := by
  rw [Twin.Body.Kernel.native.Verifier.on_positive.eq_body] at hcall
  obtain ⟨⟨one, v1⟩, _, hlit, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pp, p⟩, v2⟩, _, hhole, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨⟨dom, v3⟩, _, hdom, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨⟨sx, v4⟩, _, hsx, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨⟨lt, v5⟩, _, hlt, legal5, hcall⟩ := body_bind_legal legal4 hcall
  obtain ⟨⟨body, v6⟩, _, hgo, legal6, hcall⟩ := body_bind_legal legal5 hcall
  obtain ⟨hst1, hx1, hn1, hrOne⟩ := v_litP hst hW ⟨hx.1, hx.2.1⟩ legal hlit
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hst2, hx2, -, hfresh, hn2, hplt, hrP⟩ :=
    v_holeP (D := Fh.leApp (P.L 1) yE) hst1 ⟨hx.1, fun r hr => Nat.lt_of_lt_of_le (hx.2.1 r hr) hx1.nextLe⟩
      (by rw [hn1]; omega) legal1 hhole
  have hW2 := hst1.vworld_mono hW1 hx2
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrDom⟩ := v_leP hst2 (hF.of_vext hx12) (hrOne.mono hx2) (hy.mono hx12) legal2 hdom
  have hW3 := hst2.vworld_mono hW2 hx3
  have hx13 := hx12.trans hx3
  have hplt3 : pp.val < v3.next.val := Nat.lt_of_lt_of_le hplt hx3.nextLe
  have hrX3 := VRead.wk (D := Fh.leApp (P.L 1) yE) (hx.mono hx13) hfresh hplt3
  have hrY3 := VRead.wk (D := Fh.leApp (P.L 1) yE) (hy.mono hx13) hfresh hplt3
  obtain ⟨hst4, hx4, hn4, hrSX⟩ := v_succP hst3 hW3 hrX3 legal3 hsx
  have hW4 := hst3.vworld_mono hW3 hx4
  obtain ⟨hst5, hx5, hn5, hrLT⟩ := v_lt_succ_selfP hst4 (hF.of_vext (hx13.trans hx4)) (hrX3.mono hx4) legal4 hlt
  have hx45 := hx4.trans hx5
  have hrSX5 : VRead L v5 S_drop g K₀ (ps ++ [pp]) (by simpa [List.length_append] using Γ.snoc (Fh.leApp (P.L 1) yE))
      sx (by simpa [List.length_append] using P.S xE.wk) := by
    have hEq : (by simpa [List.length_append] using P.S xE.wk : Expr L.ζ 0 (ps ++ [pp]).length) =
        P.S (by simpa [List.length_append] using xE.wk : Expr L.ζ 0 (ps ++ [pp]).length) := by
      have h1 : ∀ {m : Nat} (hm : ps.length + 1 = m) (e0 : Expr L.ζ 0 m),
          HEq e0 xE.wk → HEq (P.S xE.wk) (P.S e0) := by
        intro m hm e0 he; subst hm; obtain rfl := eq_of_heq he; rfl
      exact eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ _).trans (h1 (by simp) _ (by simp [eq_mpr_eq_cast])))
    rw [hEq]; exact hrSX.mono hx5
  have hrLT5 : VRead L v5 S_drop g K₀ (ps ++ [pp]) (by simpa [List.length_append] using Γ.snoc (Fh.leApp (P.L 1) yE))
      lt (by simpa [List.length_append] using Fh.ltSuccApp xE.wk) := by
    have hEq : (by simpa [List.length_append] using Fh.ltSuccApp xE.wk : Expr L.ζ 0 (ps ++ [pp]).length) =
        Fh.ltSuccApp (by simpa [List.length_append] using xE.wk : Expr L.ζ 0 (ps ++ [pp]).length) := by
      have h1 : ∀ {m : Nat} (hm : ps.length + 1 = m) (e0 : Expr L.ζ 0 m),
          HEq e0 xE.wk → HEq (Fh.ltSuccApp xE.wk) (Fh.ltSuccApp e0) := by
        intro m hm e0 he; subst hm; obtain rfl := eq_of_heq he; rfl
      exact eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ _).trans (h1 (by simp) _ (by simp [eq_mpr_eq_cast])))
    rw [hEq]; exact hrLT
  obtain ⟨hst6, hx6, hn6, hrBody⟩ := v_goP hst5 (hR.of_vext (hx13.trans hx45))
    (hrY3.mono hx45) (hrP.mono (hx3.trans hx45)) hrSX5 (hrX3.mono hx45) hrLT5 legal5 hgo
  have hrBody' : VRead L v6 S_drop g K₀ (ps ++ [pp])
      (by simpa [List.length_append] using Γ.snoc (Fh.leApp (P.L 1) yE)) body
      (by simpa [List.length_append] using
        Rh.goApp yE.wk (.var (Fin.last ps.length)) (P.S xE.wk) xE.wk (Fh.ltSuccApp xE.wk)) := by
    have hEq : Rh.goApp (by simpa [List.length_append] using yE.wk : Expr L.ζ 0 (ps ++ [pp]).length)
        (by simpa [List.length_append] using (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1)))
        (by simpa [List.length_append] using P.S xE.wk)
        (by simpa [List.length_append] using xE.wk)
        (by simpa [List.length_append] using Fh.ltSuccApp xE.wk) =
      (by simpa [List.length_append] using
        Rh.goApp yE.wk (.var (Fin.last ps.length)) (P.S xE.wk) xE.wk (Fh.ltSuccApp xE.wk)) := by
      have h1 : ∀ {m : Nat} (hm : ps.length + 1 = m) (e1 e2 e3 e4 e5 : Expr L.ζ 0 m),
          HEq e1 yE.wk → HEq e2 (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1)) →
          HEq e3 (P.S xE.wk) → HEq e4 xE.wk → HEq e5 (Fh.ltSuccApp xE.wk) →
          HEq (Rh.goApp e1 e2 e3 e4 e5)
            (Rh.goApp yE.wk (.var (Fin.last ps.length)) (P.S xE.wk) xE.wk (Fh.ltSuccApp xE.wk)) := by
        intro m hm e1 e2 e3 e4 e5 h1 h2 h3 h4 h5
        subst hm; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; obtain rfl := eq_of_heq h3
        obtain rfl := eq_of_heq h4; obtain rfl := eq_of_heq h5; rfl
      exact eq_of_heq ((h1 (by simp) _ _ _ _ _ (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast])
        (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast])).trans
        (by simp [eq_mpr_eq_cast]))
    rw [← hEq]; exact hrBody
  obtain ⟨hst7, hx7, hn7, hrLam⟩ :=
    v_lamP hst6 hfresh (hrDom.mono (hx45.trans hx6)) hrBody' legal6 hcall
  exact ⟨hst7, ((hx13.trans hx45).trans hx6).trans hx7, by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1], hrLam⟩

theorem v_on_zeroP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {x y i : U32} {xE yE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L l Lh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hR : RecMatch v S_drop g K₀ L r Rh)
    (hx : VRead L v S_drop g K₀ ps Γ x xE) (hy : VRead L v S_drop g K₀ ps Γ y yE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.on_zero v f l r x y).eval
      (Twin.Body.Kernel.native.Verifier.on_zero v f l r x y).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Fh.onZero P Lh Rh xE yE) := by
  rw [Twin.Body.Kernel.native.Verifier.on_zero.eq_body] at hcall
  obtain ⟨⟨one, v1⟩, _, hlit, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨dom, v2⟩, _, hdom, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨⟨dom1, v3⟩, _, hnot, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨⟨body, v4⟩, _, hbase, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨hst1, hx1, hn1, hrOne⟩ := v_litP hst hW ⟨hx.1, hx.2.1⟩ legal hlit
  obtain ⟨hst2, hx2, hn2, hrDom⟩ := v_leP hst1 (hF.of_vext hx1) hrOne (hy.mono hx1) legal1 hdom
  obtain ⟨hst3, hx3, hn3, hrNot⟩ := v_notP hst2 (hL.of_vext (hx1.trans hx2)) hrDom legal2 hnot
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨hst4, hx4, hn4, hrBase⟩ := v_base_caseP hst3 (hst.vworld_mono hW hx13) (hR.of_vext hx13) (hx.mono hx13) legal3 hbase
  obtain ⟨hst5, hx5, hn5, hrK⟩ := v_konstP hst4 (hrNot.mono hx4) hrBase legal4 hcall
  exact ⟨hst5, (hx13.trans hx4).trans hx5, hn5.trans (hn4.trans (hn3.trans (hn2.trans hn1))), hrK⟩

theorem v_on_shortP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {y x i : U32} {yE xE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L l Lh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hR : RecMatch v S_drop g K₀ L r Rh)
    (hy : VRead L v S_drop g K₀ ps Γ y yE) (hx : VRead L v S_drop g K₀ ps Γ x xE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.on_short v f l r y x).eval
      (Twin.Body.Kernel.native.Verifier.on_short v f l r y x).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Fh.onShort P Lh Rh yE xE) := by
  rw [Twin.Body.Kernel.native.Verifier.on_short.eq_body] at hcall
  obtain ⟨⟨dom, v1⟩, _, hdom, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨dom1, v2⟩, _, hnot, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨⟨body, v3⟩, _, hbase, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨hst1, hx1, hn1, hrDom⟩ := v_leP hst hF hy hx legal hdom
  obtain ⟨hst2, hx2, hn2, hrNot⟩ := v_notP hst1 (hL.of_vext hx1) hrDom legal1 hnot
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrBase⟩ := v_base_caseP hst2 (hst.vworld_mono hW hx12) (hR.of_vext hx12) (hx.mono hx12) legal2 hbase
  obtain ⟨hst4, hx4, hn4, hrK⟩ := v_konstP hst3 (hrNot.mono hx3) hrBase legal3 hcall
  exact ⟨hst4, (hx12.trans hx3).trans hx4, hn4.trans (hn3.trans (hn2.trans hn1)), hrK⟩

theorem v_on_fitsP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {r : native.Recursion} {Rh : RecHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {a0 a1 a2 a3 a4 i : U32} {yE hyE fuE xE hE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hR : RecMatch v S_drop g K₀ L r Rh)
    (h0 : VRead L v S_drop g K₀ ps Γ a0 yE) (h1 : VRead L v S_drop g K₀ ps Γ a1 hyE)
    (h2 : VRead L v S_drop g K₀ ps Γ a2 fuE) (h3 : VRead L v S_drop g K₀ ps Γ a3 xE)
    (h4 : VRead L v S_drop g K₀ ps Γ a4 hE)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.on_fits v f r (Array.make 5#usize ([a0, a1, a2, a3, a4]))).eval
      (Twin.Body.Kernel.native.Verifier.on_fits v f r (Array.make 5#usize ([a0, a1, a2, a3, a4]))).entry q =
      .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧
      VRead L w S_drop g K₀ ps Γ i (Fh.onFits P Rh yE hyE fuE xE hE) := by
  rw [Twin.Body.Kernel.native.Verifier.on_fits.eq_body] at hcall
  obtain ⟨y, hyIdx, hcall1⟩ := body_bind_lift_ok hcall
  obtain ⟨hy, hhyIdx, hcall2⟩ := body_bind_lift_ok hcall1
  obtain ⟨fuel, hfuIdx, hcall3⟩ := body_bind_lift_ok hcall2
  obtain ⟨x, hxIdx, hcall4⟩ := body_bind_lift_ok hcall3
  obtain ⟨h, hhIdx, hcall5⟩ := body_bind_lift_ok hcall4
  have hyEq : y = a0 := (by simpa [Array.index_usize, Array.make] using hyIdx : a0 = y).symm
  have hhyEq : hy = a1 := (by simpa [Array.index_usize, Array.make] using hhyIdx : a1 = hy).symm
  have hfuEq : fuel = a2 := (by simpa [Array.index_usize, Array.make] using hfuIdx : a2 = fuel).symm
  have hxEq : x = a3 := (by simpa [Array.index_usize, Array.make] using hxIdx : a3 = x).symm
  have hhEq : h = a4 := (by simpa [Array.index_usize, Array.make] using hhIdx : a4 = h).symm
  subst hyEq; subst hhyEq; subst hfuEq; subst hxEq; subst hhEq
  obtain ⟨⟨⟨pp, p⟩, v1⟩, _, hhole, legal1, hcall6⟩ := body_bind_legal legal hcall5
  obtain ⟨⟨dom, v2⟩, _, hdom, legal2, hcall7⟩ := body_bind_legal legal1 hcall6
  obtain ⟨⟨xy, v3⟩, _, hsub, legal3, hcall8⟩ := body_bind_legal legal2 hcall7
  obtain ⟨⟨lem, v4⟩, _, hlem, legal4, hcall9⟩ := body_bind_legal legal3 hcall8
  obtain ⟨⟨call, v5⟩, _, hgo, legal5, hcall10⟩ := body_bind_legal legal4 hcall9
  obtain ⟨⟨body, v6⟩, _, hstep, legal6, hcall11⟩ := body_bind_legal legal5 hcall10
  obtain ⟨hst1, hx1, -, hfresh, hn1, hplt, hrP⟩ :=
    v_holeP (D := Fh.leApp yE xE) hst ⟨h0.1, h0.2.1⟩ hnext legal hhole
  obtain ⟨hst2, hx2, hn2, hrDom⟩ := v_leP hst1 (hF.of_vext hx1) (h0.mono hx1) (h3.mono hx1) legal1 hdom
  have hx12 := hx1.trans hx2
  have hplt2 : pp.val < v2.next.val := Nat.lt_of_lt_of_le hplt hx2.nextLe
  have hrY2 := VRead.wk (D := Fh.leApp yE xE) (h0.mono hx12) hfresh hplt2
  have hrHy2 := VRead.wk (D := Fh.leApp yE xE) (h1.mono hx12) hfresh hplt2
  have hrFu2 := VRead.wk (D := Fh.leApp yE xE) (h2.mono hx12) hfresh hplt2
  have hrX2 := VRead.wk (D := Fh.leApp yE xE) (h3.mono hx12) hfresh hplt2
  have hrH2 := VRead.wk (D := Fh.leApp yE xE) (h4.mono hx12) hfresh hplt2
  obtain ⟨hst3, hx3, hn3, hrSub⟩ := v_app2P hst2 (cfootprint_of_vext hF.footSub hx12) hF.keptSub hF.sub hrX2 hrY2 legal2 hsub
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrLem⟩ := v_fuel_lemmaP hst3 (hF.of_vext hx13)
    (hrX2.mono hx3) (hrY2.mono hx3) (hrFu2.mono hx3) (hrHy2.mono hx3) (hrP.mono (hx2.trans hx3)) (hrH2.mono hx3) legal3 hlem
  have hx34 := hx3.trans hx4
  obtain ⟨hst5, hx5, hn5, hrGo⟩ := v_goP hst4 (hR.of_vext (hx12.trans hx34))
    (hrY2.mono hx34) (hrHy2.mono hx34) (hrFu2.mono hx34) (hrSub.mono hx4) hrLem legal4 hgo
  have hx35 := hx34.trans hx5
  obtain ⟨hst6, hx6, hn6, hrStep⟩ := v_stepP hst5 (hst.vworld_mono hW (hx12.trans hx35))
    (hR.of_vext (hx12.trans hx35)) hrGo legal5 hstep
  have hrStep' : VRead L v6 S_drop g K₀ (ps ++ [pp])
      (by simpa [List.length_append] using Γ.snoc (Fh.leApp yE xE)) body
      (by simpa [List.length_append] using
        Rh.stepApp P (Rh.goApp yE.wk hyE.wk fuE.wk (ap₂ (Model.Native.w Fh.sub) xE.wk yE.wk)
          (Fh.lemmaApp xE.wk yE.wk fuE.wk hyE.wk (.var (Fin.last ps.length)) hE.wk))) := by
    have hEq : Rh.stepApp P (Rh.goApp (by simpa [List.length_append] using yE.wk : Expr L.ζ 0 (ps ++ [pp]).length)
        (by simpa [List.length_append] using hyE.wk) (by simpa [List.length_append] using fuE.wk)
        (ap₂ (Model.Native.w Fh.sub) (by simpa [List.length_append] using xE.wk) (by simpa [List.length_append] using yE.wk))
        (Fh.lemmaApp (by simpa [List.length_append] using xE.wk) (by simpa [List.length_append] using yE.wk)
          (by simpa [List.length_append] using fuE.wk) (by simpa [List.length_append] using hyE.wk)
          (by simpa [List.length_append] using (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1)))
          (by simpa [List.length_append] using hE.wk))) =
      (by simpa [List.length_append] using
        Rh.stepApp P (Rh.goApp yE.wk hyE.wk fuE.wk (ap₂ (Model.Native.w Fh.sub) xE.wk yE.wk)
          (Fh.lemmaApp xE.wk yE.wk fuE.wk hyE.wk (.var (Fin.last ps.length)) hE.wk))) := by
      have h1 : ∀ {m : Nat} (hm : ps.length + 1 = m) (e1 e2 e3 e4 e5 e6 : Expr L.ζ 0 m),
          HEq e1 yE.wk → HEq e2 hyE.wk → HEq e3 fuE.wk → HEq e4 xE.wk →
          HEq e5 (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1)) → HEq e6 hE.wk →
          HEq (Rh.stepApp P (Rh.goApp e1 e2 e3 (ap₂ (Model.Native.w Fh.sub) e4 e1) (Fh.lemmaApp e4 e1 e3 e2 e5 e6)))
            (Rh.stepApp P (Rh.goApp yE.wk hyE.wk fuE.wk (ap₂ (Model.Native.w Fh.sub) xE.wk yE.wk)
              (Fh.lemmaApp xE.wk yE.wk fuE.wk hyE.wk (.var (Fin.last ps.length)) hE.wk))) := by
        intro m hm e1 e2 e3 e4 e5 e6 h1 h2 h3 h4 h5 h6
        subst hm; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; obtain rfl := eq_of_heq h3
        obtain rfl := eq_of_heq h4; obtain rfl := eq_of_heq h5; obtain rfl := eq_of_heq h6; rfl
      exact eq_of_heq ((h1 (by simp) _ _ _ _ _ _ (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast])
        (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast])
        (by simp [eq_mpr_eq_cast])).trans (by simp [eq_mpr_eq_cast]))
    rw [← hEq]; exact hrStep
  obtain ⟨hst7, hx7, hn7, hrLam⟩ :=
    v_lamP hst6 hfresh (hrDom.mono (hx35.trans hx6)) hrStep' legal6 hcall11
  exact ⟨hst7, ((hx12.trans hx35).trans hx6).trans hx7, by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1], hrLam⟩

theorem v_mod_fitsP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {core1 x y i : U32} {hCore : Expr L.ζ 0 0} {xE yE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hfootCore : CFootprint (maskedNatFree v S_drop) g K₀ core1) (hkeptCore : S_drop core1 = false)
    (hheadCore : DenotesHead L core1 0 hCore)
    (hx : VRead L v S_drop g K₀ ps Γ x xE) (hy : VRead L v S_drop g K₀ ps Γ y yE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.mod_fits v f core1 x y).eval
      (Twin.Body.Kernel.native.Verifier.mod_fits v f core1 x y).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (ModHeads.modFits Fh hCore xE yE) := by
  rw [Twin.Body.Kernel.native.Verifier.mod_fits.eq_body] at hcall
  obtain ⟨⟨dom, v1⟩, _, hdom, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨body, v2⟩, _, hbody, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨hst1, hx1, hn1, hrDom⟩ := v_leP hst hF hy hx legal hdom
  obtain ⟨hst2, hx2, hn2, hrBody⟩ :=
    v_app2P hst1 (cfootprint_of_vext hfootCore hx1) hkeptCore hheadCore (hx.mono hx1) (hy.mono hx1) legal1 hbody
  obtain ⟨hst3, hx3, hn3, hrK⟩ := v_konstP hst2 (hrDom.mono hx2) hrBody legal2 hcall
  exact ⟨hst3, (hx1.trans hx2).trans hx3, hn3.trans (hn2.trans hn1), hrK⟩

theorem v_mod_shortP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {f : native.Fuel} {Fh : FuelHeads L.E}
    {l : native.Logic} {Lh : LogicHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {x y i : U32} {xE yE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hL : LogicMatch v S_drop g K₀ L l Lh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hx : VRead L v S_drop g K₀ ps Γ x xE) (hy : VRead L v S_drop g K₀ ps Γ y yE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.mod_short v f l x y).eval
      (Twin.Body.Kernel.native.Verifier.mod_short v f l x y).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (ModHeads.modShort Lh Fh xE yE) := by
  rw [Twin.Body.Kernel.native.Verifier.mod_short.eq_body] at hcall
  obtain ⟨⟨dom, v1⟩, _, hdom, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨dom1, v2⟩, _, hnot, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨hst1, hx1, hn1, hrDom⟩ := v_leP hst hF hy hx legal hdom
  obtain ⟨hst2, hx2, hn2, hrNot⟩ := v_notP hst1 (hL.of_vext hx1) hrDom legal1 hnot
  obtain ⟨hst3, hx3, hn3, hrK⟩ := v_konstP hst2 hrNot (hx.mono (hx1.trans hx2)) legal2 hcall
  exact ⟨hst3, (hx1.trans hx2).trans hx3, hn3.trans (hn2.trans hn1), hrK⟩

theorem v_mod_branchP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {core1 x y i : U32} {hCore : Expr L.ζ 0 0} {xE yE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L l Lh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hfootDecLe : CFootprint (maskedNatFree v S_drop) g K₀ f.dec_le) (hkeptDecLe : S_drop f.dec_le = false)
    (hdecLe : DenotesHead L f.dec_le 0 Fh.decLe)
    (hfootCore : CFootprint (maskedNatFree v S_drop) g K₀ core1) (hkeptCore : S_drop core1 = false)
    (hheadCore : DenotesHead L core1 0 hCore)
    (hx : VRead L v S_drop g K₀ ps Γ x xE) (hy : VRead L v S_drop g K₀ ps Γ y yE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.mod_branch v f l core1 x y).eval
      (Twin.Body.Kernel.native.Verifier.mod_branch v f l core1 x y).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (ModHeads.modBranch P Lh Fh hCore xE yE) := by
  rw [Twin.Body.Kernel.native.Verifier.mod_branch.eq_body] at hcall
  obtain ⟨⟨p, v1⟩, _, hp, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨d, v2⟩, _, hd, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨⟨t, v3⟩, _, ht, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨⟨e, v4⟩, _, he, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨hst1, hx1, hn1, hrP⟩ := v_leP hst hF hy hx legal hp
  obtain ⟨hst2, hx2, hn2, hrD⟩ :=
    v_app2P hst1 (cfootprint_of_vext hfootDecLe hx1) hkeptDecLe hdecLe (hy.mono hx1) (hx.mono hx1) legal1 hd
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrT⟩ :=
    v_mod_fitsP hst2 (hF.of_vext hx12) (cfootprint_of_vext hfootCore hx12) hkeptCore hheadCore
      (hx.mono hx12) (hy.mono hx12) legal2 ht
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrE⟩ :=
    v_mod_shortP hst3 (hL.of_vext hx13) (hF.of_vext hx13) (hx.mono hx13) (hy.mono hx13) legal3 he
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrB⟩ := v_diteP hst4 (hst.vworld_mono hW hx14) (hL.of_vext hx14)
    (hrP.mono ((hx2.trans hx3).trans hx4)) (hrD.mono (hx3.trans hx4)) (hrT.mono hx4) hrE legal4 hcall
  exact ⟨hst5, hx14.trans hx5, hn5.trans (hn4.trans (hn3.trans (hn2.trans hn1))), hrB⟩

start_proof v_fuel_contextP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E}
    {ctx : Array (U32 × U32) 5#usize} {args : Array U32 5#usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hnext : v.next.val + 5 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_context v f).eval
      (Twin.Body.Kernel.native.Verifier.fuel_context v f).entry q = .ok (((ctx, args), w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 5 ∧
    ∃ py y phy hy pf fuel px x ph h hy_ty h_ty nat,
      ctx = Array.make 5#usize ([(py, nat), (phy, hy_ty), (pf, nat), (px, nat), (ph, h_ty)]) ∧
      args = Array.make 5#usize ([y, hy, fuel, x, h]) ∧
      VTeles L w S_drop g K₀ ([(py, nat), (phy, hy_ty), (pf, nat), (px, nat), (ph, h_ty)]) (Fh.stepTele P) ∧
      VRead L w S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) y (Model.Native.v (k := 5) 0) ∧
      VRead L w S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) hy (Model.Native.v (k := 5) 1) ∧
      VRead L w S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) fuel (Model.Native.v (k := 5) 2) ∧
      VRead L w S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) x (Model.Native.v (k := 5) 3) ∧
      VRead L w S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) h (Model.Native.v (k := 5) 4) := by
  rw [Twin.Body.Kernel.native.Verifier.fuel_context.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨one, v2⟩, _, hone, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨⟨⟨py, y⟩, v3⟩, _, hh1, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨⟨⟨phy, hy⟩, v4⟩, _, hh2, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨⟨⟨pf, fuel⟩, v5⟩, _, hh3, legal5, hcall⟩ := body_bind_legal legal4 hcall
  obtain ⟨⟨⟨px, x⟩, v6⟩, _, hh4, legal6, hcall⟩ := body_bind_legal legal5 hcall
  obtain ⟨⟨⟨ph, h⟩, v7⟩, _, hh5, legal7, hcall⟩ := body_bind_legal legal6 hcall
  obtain ⟨⟨hy_ty, v8⟩, _, hhy, legal8, hcall⟩ := body_bind_legal legal7 hcall
  obtain ⟨⟨sf, v9⟩, _, hsf, legal9, hcall⟩ := body_bind_legal legal8 hcall
  obtain ⟨⟨h_ty, v10⟩, _, hht, _, hcall⟩ := body_bind_legal legal9 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hst2, hx2, hn2, hrOne⟩ := v_litP (ps := List.nil) (Γ := .nil) hst1 hW1 ⟨List.nodup_nil, by simp⟩ legal1 hone
  obtain ⟨hst3, hx3, -, -, hn3, hlt1, hrY⟩ :=
    v_holeP (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst2 ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) legal2 hh1
  obtain ⟨hst4, hx4, -, hf2, hn4, hlt2, hrHy⟩ :=
    v_holeP (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py]) (Γ := tele1 P.N) (D := Fh.leApp (P.L 1) (Model.Native.v (k := 1) 0)) hst3
      ⟨by simp, by simpa using hlt1⟩ (by rw [hn3, hn2, hn1]; omega) legal3 hh2
  have hlt1_4 : py.val < v4.next.val := Nat.lt_of_lt_of_le hlt1 hx4.nextLe
  have hnd2 : ([py, phy] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  obtain ⟨hst5, hx5, -, hf3, hn5, hlt3, hrFu⟩ :=
    v_holeP (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py, phy]) (Γ := tele2 P.N (Fh.leApp (P.L 1) (Model.Native.v 0))) (D := P.N) hst4
      ⟨hnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩
      (by rw [hn4, hn3, hn2, hn1]; omega) legal4 hh3
  have hlt1_5 : py.val < v5.next.val := Nat.lt_of_lt_of_le hlt1_4 hx5.nextLe
  have hlt2_5 : phy.val < v5.next.val := Nat.lt_of_lt_of_le hlt2 hx5.nextLe
  have hnd3 : ([py, phy, pf] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd2, List.nodup_singleton pf, fun a ha b hb => by
      simp at hb; subst hb; intro hEq; exact hf3 (hEq ▸ ha)⟩
  obtain ⟨hst6, hx6, -, hf4, hn6, hlt4, hrX⟩ :=
    v_holeP (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py, phy, pf]) (Γ := tele3 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N) (D := P.N) hst5
      ⟨hnd3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩
      (by rw [hn5, hn4, hn3, hn2, hn1]; omega) legal5 hh4
  have hlt1_6 : py.val < v6.next.val := Nat.lt_of_lt_of_le hlt1_5 hx6.nextLe
  have hlt2_6 : phy.val < v6.next.val := Nat.lt_of_lt_of_le hlt2_5 hx6.nextLe
  have hlt3_6 : pf.val < v6.next.val := Nat.lt_of_lt_of_le hlt3 hx6.nextLe
  have hnd4 : ([py, phy, pf, px] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd3, List.nodup_singleton px, fun a ha b hb => by
      simp at hb; subst hb; intro hEq; exact hf4 (hEq ▸ ha)⟩
  obtain ⟨hst7, hx7, -, hf5, hn7, hlt5, hrH⟩ :=
    v_holeP (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py, phy, pf, px])
      (Γ := tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N)
      (D := Fh.ltApp P (Model.Native.v (k := 4) 3) (P.S (Model.Native.v (k := 4) 2))) hst6
      ⟨hnd4, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption⟩
      (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal6 hh5
  revert nat one py y phy hy pf fuel px x ph h v7 legal7 hy_ty v8 hhy legal8 hsf legal9 h_ty v10 hht hx1 hn1
    hrN hx2 hn2 hrOne hx3 hn3 hrY hx4 hf2 hn4 hrHy hnd2 hx5 hf3 hn5 hrFu hnd3 hx6 hf4 hn6 hlt4 hrX hlt1_6
    hlt2_6 hlt3_6 hst7 hx7 hf5 hn7 hlt5 hrH hF

finish_proof v_fuel_contextP_parts := by
  have hx17 := (((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7
  have hlt1_7 : py.val < v7.next.val := Nat.lt_of_lt_of_le hlt1_6 hx7.nextLe
  have hlt2_7 : phy.val < v7.next.val := Nat.lt_of_lt_of_le hlt2_6 hx7.nextLe
  have hlt3_7 : pf.val < v7.next.val := Nat.lt_of_lt_of_le hlt3_6 hx7.nextLe
  have hlt4_7 : px.val < v7.next.val := Nat.lt_of_lt_of_le hlt4 hx7.nextLe
  have hrOne1 : VRead L v7 S_drop g K₀ ([py]) (tele1 P.N) one (P.L 1) :=
    (hrOne.mono ((((hx3.trans hx4).trans hx5).trans hx6).trans hx7)).wkClosed _ (List.nodup_singleton _) (by simpa using hlt1_7)
  have hrY1 : VRead L v7 S_drop g K₀ ([py]) (tele1 P.N) y (Model.Native.v (k := 1) 0) :=
    hrY.mono (((hx4.trans hx5).trans hx6).trans hx7)
  obtain ⟨hst8, hx8, hn8, hrHyTy⟩ := v_leP hst7 (hF.of_vext hx17) hrOne1 hrY1 legal7 hhy
  have hlt1_8 : py.val < v8.next.val := Nat.lt_of_lt_of_le hlt1_7 hx8.nextLe
  have hlt2_8 : phy.val < v8.next.val := Nat.lt_of_lt_of_le hlt2_7 hx8.nextLe
  have hlt3_8 : pf.val < v8.next.val := Nat.lt_of_lt_of_le hlt3_7 hx8.nextLe
  have hlt4_8 : px.val < v8.next.val := Nat.lt_of_lt_of_le hlt4_7 hx8.nextLe
  have hrFu4 : VRead L v8 S_drop g K₀ ([py, phy, pf, px])
      (tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N) fuel (Model.Native.v (k := 4) 2) :=
    VRead.wkVar (hrFu.mono ((hx6.trans hx7).trans hx8)) hf4 hlt4_8 (tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N)
  obtain ⟨hst9, hx9, hn9, hrSF⟩ := v_succP hst8 (hst.vworld_mono hW (hx17.trans hx8)) hrFu4 legal8 hsf
  have hx19 := (hx17.trans hx8).trans hx9
  obtain ⟨hst10, hx10, hn10, hrHTy⟩ :=
    v_ltP hst9 (hst.vworld_mono hW hx19) (hF.of_vext hx19) (hrX.mono ((hx7.trans hx8).trans hx9)) hrSF legal9 hht
  have hx8_10 := (hx8.trans hx9).trans hx10
  have hx1_10 := hx19.trans hx10
  have hlt1_10 : py.val < v10.next.val := Nat.lt_of_lt_of_le hlt1_7 hx8_10.nextLe
  have hlt2_10 : phy.val < v10.next.val := Nat.lt_of_lt_of_le hlt2_7 hx8_10.nextLe
  have hlt3_10 : pf.val < v10.next.val := Nat.lt_of_lt_of_le hlt3_7 hx8_10.nextLe
  have hlt4_10 : px.val < v10.next.val := Nat.lt_of_lt_of_le hlt4_7 hx8_10.nextLe
  have hlt5_10 : ph.val < v10.next.val := Nat.lt_of_lt_of_le hlt5 hx8_10.nextLe
  have hrN10 : VRead L v10 S_drop g K₀ List.nil .nil nat P.N :=
    hrN.mono (((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans (hx9.trans hx10))
  have htele : VTeles L v10 S_drop g K₀
      ([(py, nat), (phy, hy_ty), (pf, nat), (px, nat), (ph, h_ty)] : List (U32 × U32)) (Fh.stepTele P) := by
    refine VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hlt1_10 hrN10)
      (by simpa using hf2) hlt2_10 (hrHyTy.mono (hx9.trans hx10)))
      (by simpa using hf3) hlt3_10 (hrN10.wkClosed _ hnd2 fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption))
      (by simpa using hf4) hlt4_10 (hrN10.wkClosed _ hnd3 fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption))
      (by simpa using hf5) hlt5_10 hrHTy
  have hrY2 := VRead.wkVar (hrY1.mono hx8_10) hf2 hlt2_10 (tele2 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)))
  have hrY3 := VRead.wkVar hrY2 hf3 hlt3_10 (tele3 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N)
  have hrY4 := VRead.wkVar hrY3 hf4 hlt4_10 (tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N)
  have hrY5 : VRead L v10 S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) y (Model.Native.v (k := 5) 0) :=
    VRead.wkVar hrY4 hf5 hlt5_10 (Fh.stepTele P)
  have hrHy3 := VRead.wkVar (hrHy.mono ((((hx5.trans hx6).trans hx7).trans hx8_10))) hf3 hlt3_10
    (tele3 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N)
  have hrHy4 := VRead.wkVar hrHy3 hf4 hlt4_10 (tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N)
  have hrHy5 : VRead L v10 S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) hy (Model.Native.v (k := 5) 1) :=
    VRead.wkVar hrHy4 hf5 hlt5_10 (Fh.stepTele P)
  have hrFu5 : VRead L v10 S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) fuel (Model.Native.v (k := 5) 2) :=
    VRead.wkVar (hrFu4.mono (hx9.trans hx10)) hf5 hlt5_10 (Fh.stepTele P)
  have hrX5 : VRead L v10 S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) x (Model.Native.v (k := 5) 3) :=
    VRead.wkVar (hrX.mono (hx7.trans hx8_10)) hf5 hlt5_10 (Fh.stepTele P)
  have hrH5 : VRead L v10 S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) h (Model.Native.v (k := 5) 4) :=
    hrH.mono hx8_10
  exact ⟨hst10, hx1_10, by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1],
    py, y, phy, hy, pf, fuel, px, x, ph, h, hy_ty, h_ty, nat, rfl, rfl, htele, hrY5, hrHy5, hrFu5, hrX5, hrH5⟩

theorem v_fuel_contextP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E}
    {ctx : Array (U32 × U32) 5#usize} {args : Array U32 5#usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hnext : v.next.val + 5 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_context v f).eval
      (Twin.Body.Kernel.native.Verifier.fuel_context v f).entry q = .ok (((ctx, args), w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 5 ∧
    ∃ py y phy hy pf fuel px x ph h hy_ty h_ty nat,
      ctx = Array.make 5#usize ([(py, nat), (phy, hy_ty), (pf, nat), (px, nat), (ph, h_ty)]) ∧
      args = Array.make 5#usize ([y, hy, fuel, x, h]) ∧
      VTeles L w S_drop g K₀ ([(py, nat), (phy, hy_ty), (pf, nat), (px, nat), (ph, h_ty)]) (Fh.stepTele P) ∧
      VRead L w S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) y (Model.Native.v (k := 5) 0) ∧
      VRead L w S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) hy (Model.Native.v (k := 5) 1) ∧
      VRead L w S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) fuel (Model.Native.v (k := 5) 2) ∧
      VRead L w S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) x (Model.Native.v (k := 5) 3) ∧
      VRead L w S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) h (Model.Native.v (k := 5) 4) :=
  v_fuel_contextP_parts hst hW hF hnext legal hcall

/-! ### 4. Logic / decidability schema verifiers (`dite_schemas`, `decides`, `decides_bool`, `decides_le`) -/

start_proof dite_schemas_stepP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {B : Bools L.E}
    {l : native.Logic} {Lh : LogicHeads L.E}
    {nat prop : U32} {val : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P (some B))
    (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hrN : VRead L v S_drop g K₀ List.nil .nil nat P.N)
    (hrProp : VRead L v S_drop g K₀ List.nil .nil prop Model.Native.prop)
    (hnext : v.next.val + 5 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q) :
    ∀ {b1 v1 pp p v2 pr r v3 pt t v4 pe e v5 rt v6 tt v7 np v8 et v9 d v10 lhs v11 t1 rhs v12 v13
        pp1 p1 v14 lhs1 v15 v16 rhs1 v17}
        {q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16},
      (Twin.Body.Kernel.native.Verifier.bool_lit v val).eval
        (Twin.Body.Kernel.native.Verifier.bool_lit v val).entry q = .ok ((some b1, v1), q1) →
      (Twin.Body.Kernel.native.Verifier.hole v1).eval
        (Twin.Body.Kernel.native.Verifier.hole v1).entry q1 = .ok (((pp, p), v2), q2) →
      (Twin.Body.Kernel.native.Verifier.hole v2).eval
        (Twin.Body.Kernel.native.Verifier.hole v2).entry q2 = .ok (((pr, r), v3), q3) →
      (Twin.Body.Kernel.native.Verifier.hole v3).eval
        (Twin.Body.Kernel.native.Verifier.hole v3).entry q3 = .ok (((pt, t), v4), q4) →
      (Twin.Body.Kernel.native.Verifier.hole v4).eval
        (Twin.Body.Kernel.native.Verifier.hole v4).entry q4 = .ok (((pe, e), v5), q5) →
      (Twin.Body.Kernel.native.Verifier.reflects v5 l b1 p).eval
        (Twin.Body.Kernel.native.Verifier.reflects v5 l b1 p).entry q5 = .ok ((rt, v6), q6) →
      (Twin.Body.Kernel.native.Verifier.arrow v6 p nat).eval
        (Twin.Body.Kernel.native.Verifier.arrow v6 p nat).entry q6 = .ok ((tt, v7), q7) →
      (Twin.Body.Kernel.native.Verifier.not v7 l p).eval
        (Twin.Body.Kernel.native.Verifier.not v7 l p).entry q7 = .ok ((np, v8), q8) →
      (Twin.Body.Kernel.native.Verifier.arrow v8 np nat).eval
        (Twin.Body.Kernel.native.Verifier.arrow v8 np nat).entry q8 = .ok ((et, v9), q9) →
      (Twin.Body.Kernel.native.Verifier.intro v9 l p b1 r).eval
        (Twin.Body.Kernel.native.Verifier.intro v9 l p b1 r).entry q9 = .ok ((d, v10), q10) →
      (Twin.Body.Kernel.native.Verifier.dite v10 l p d t e).eval
        (Twin.Body.Kernel.native.Verifier.dite v10 l p d t e).entry q10 = .ok ((lhs, v11), q11) →
      t1 = (if val then t else e) →
      (Twin.Body.Kernel.native.Verifier.app v11 t1 (Array.to_slice (Array.make 1#usize ([r])))).eval
        (Twin.Body.Kernel.native.Verifier.app v11 t1 (Array.to_slice (Array.make 1#usize ([r])))).entry q11 =
        .ok ((rhs, v12), q12) →
      (Twin.Body.Kernel.native.Verifier.holds v12
          (Array.to_slice (Array.make 4#usize ([(pp, prop), (pr, rt), (pt, tt), (pe, et)]))) nat lhs rhs).eval
        (Twin.Body.Kernel.native.Verifier.holds v12
          (Array.to_slice (Array.make 4#usize ([(pp, prop), (pr, rt), (pt, tt), (pe, et)]))) nat lhs rhs).entry q12 =
        .ok ((some (), v13), q13) →
      (Twin.Body.Kernel.native.Verifier.hole v13).eval
        (Twin.Body.Kernel.native.Verifier.hole v13).entry q13 = .ok (((pp1, p1), v14), q14) →
      (Twin.Body.Kernel.native.Verifier.reflects v14 l b1 p1).eval
        (Twin.Body.Kernel.native.Verifier.reflects v14 l b1 p1).entry q14 = .ok ((lhs1, v15), q15) →
      (if val then (v16 = v15 ∧ rhs1 = p1 ∧ q16 = q15) else
        (Twin.Body.Kernel.native.Verifier.not v15 l p1).eval
          (Twin.Body.Kernel.native.Verifier.not v15 l p1).entry q15 = .ok ((rhs1, v16), q16)) →
      (Twin.Body.Kernel.native.Verifier.holds v16
          (Array.to_slice (Array.make 1#usize ([(pp1, prop)]))) prop lhs1 rhs1).eval
        (Twin.Body.Kernel.native.Verifier.holds v16
          (Array.to_slice (Array.make 1#usize ([(pp1, prop)]))) prop lhs1 rhs1).entry q16 =
        .ok ((some (), v17), rest) →
      v17 = w →
      ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 5 ∧
        ClosedCheck L.E (tele4 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0))
            (arrow (Model.Native.v 0) P.N) (arrow (Lh.not (Model.Native.v 0)) P.N)) P.N
          (Lh.diteNat P (Model.Native.v 0) (Lh.introApp (Model.Native.v 0) (B.BL val) (Model.Native.v 1))
            (Model.Native.v 2) (Model.Native.v 3))
          (.app (if val then Model.Native.v 2 else Model.Native.v 3) (Model.Native.v 1)) ∧
        ClosedCheck L.E (tele1 Model.Native.prop) Model.Native.prop
          (Lh.reflApp (B.BL val) (Model.Native.v 0)) (if val then Model.Native.v 0 else Lh.not (Model.Native.v 0)) := by
  intro b1 v1 pp p v2 pr r v3 pt t v4 pe e v5 rt v6 tt v7 np v8 et v9 d v10 lhs v11 t1 rhs v12 v13
    pp1 p1 v14 lhs1 v15 v16 rhs1 v17 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16
    hb1 hh1 hh2 hh3 hh4 hrt htt hnp het hint hdite ht1 happ hholds1 hh5 hlhs1 hrhs1 hholds2 hweq
  subst hweq
  obtain ⟨_, cut1⟩ := body_prefix _ _ hb1; have legal1 : AllReplies (LegalReply pureClosures o) q1 := allReplies_suffix (cut1 ▸ legal)
  obtain ⟨_, cut2⟩ := body_prefix _ _ hh1; have legal2 : AllReplies (LegalReply pureClosures o) q2 := allReplies_suffix (cut2 ▸ legal1)
  obtain ⟨_, cut3⟩ := body_prefix _ _ hh2; have legal3 : AllReplies (LegalReply pureClosures o) q3 := allReplies_suffix (cut3 ▸ legal2)
  obtain ⟨_, cut4⟩ := body_prefix _ _ hh3; have legal4 : AllReplies (LegalReply pureClosures o) q4 := allReplies_suffix (cut4 ▸ legal3)
  obtain ⟨_, cut5⟩ := body_prefix _ _ hh4; have legal5 : AllReplies (LegalReply pureClosures o) q5 := allReplies_suffix (cut5 ▸ legal4)
  obtain ⟨_, cut6⟩ := body_prefix _ _ hrt; have legal6 : AllReplies (LegalReply pureClosures o) q6 := allReplies_suffix (cut6 ▸ legal5)
  obtain ⟨_, cut7⟩ := body_prefix _ _ htt; have legal7 : AllReplies (LegalReply pureClosures o) q7 := allReplies_suffix (cut7 ▸ legal6)
  obtain ⟨_, cut8⟩ := body_prefix _ _ hnp; have legal8 : AllReplies (LegalReply pureClosures o) q8 := allReplies_suffix (cut8 ▸ legal7)
  obtain ⟨_, cut9⟩ := body_prefix _ _ het; have legal9 : AllReplies (LegalReply pureClosures o) q9 := allReplies_suffix (cut9 ▸ legal8)
  obtain ⟨_, cut10⟩ := body_prefix _ _ hint; have legal10 : AllReplies (LegalReply pureClosures o) q10 := allReplies_suffix (cut10 ▸ legal9)
  obtain ⟨_, cut11⟩ := body_prefix _ _ hdite; have legal11 : AllReplies (LegalReply pureClosures o) q11 := allReplies_suffix (cut11 ▸ legal10)
  obtain ⟨_, cut12⟩ := body_prefix _ _ happ; have legal12 : AllReplies (LegalReply pureClosures o) q12 := allReplies_suffix (cut12 ▸ legal11)
  obtain ⟨_, cut13⟩ := body_prefix _ _ hholds1; have legal13 : AllReplies (LegalReply pureClosures o) q13 := allReplies_suffix (cut13 ▸ legal12)
  obtain ⟨_, cut14⟩ := body_prefix _ _ hh5; have legal14 : AllReplies (LegalReply pureClosures o) q14 := allReplies_suffix (cut14 ▸ legal13)
  obtain ⟨_, cut15⟩ := body_prefix _ _ hlhs1; have legal15 : AllReplies (LegalReply pureClosures o) q15 := allReplies_suffix (cut15 ▸ legal14)
  obtain ⟨B', hB', hst1, hx1, hn1, hrB1⟩ := v_bool_litP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hb1
  cases Option.some.inj hB'
  obtain ⟨hst2, hx2, -, -, hn2, hlt1, hrP⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Model.Native.prop) hst1 ⟨List.nodup_nil, by simp⟩ (by rw [hn1]; omega) legal1 hh1
  obtain ⟨hst3, hx3, -, hf2, hn3, hlt2, hrR⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp]) (Γ := tele1 Model.Native.prop) (D := Lh.reflApp (B.BL val) (Model.Native.v (k := 1) 0)) hst2
      ⟨by simp, by simpa using hlt1⟩ (by rw [hn2, hn1]; omega) legal2 hh2
  have hlt1_3 : pp.val < v3.next.val := Nat.lt_of_lt_of_le hlt1 hx3.nextLe
  have hnd2 : ([pp, pr] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  obtain ⟨hst4, hx4, -, hf3, hn4, hlt3, hrT⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp, pr]) (Γ := tele2 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0)))
      (D := arrow (Model.Native.v (k := 2) 0) P.N) hst3
      ⟨hnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩
      (by rw [hn3, hn2, hn1]; omega) legal3 hh3
  have hlt1_4 : pp.val < v4.next.val := Nat.lt_of_lt_of_le hlt1_3 hx4.nextLe
  have hlt2_4 : pr.val < v4.next.val := Nat.lt_of_lt_of_le hlt2 hx4.nextLe
  have hnd3 : ([pp, pr, pt] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd2, List.nodup_singleton pt, fun a ha b hb => by
      simp at hb; subst hb; intro hEq; exact hf3 (hEq ▸ ha)⟩
  obtain ⟨hst5, hx5, -, hf4, hn5, hlt4, hrE⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp, pr, pt])
      (Γ := tele3 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N))
      (D := arrow (Lh.not (Model.Native.v (k := 3) 0)) P.N) hst4
      ⟨hnd3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩
      (by rw [hn4, hn3, hn2, hn1]; omega) legal4 hh4
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  have hlt1_5 : pp.val < v5.next.val := Nat.lt_of_lt_of_le hlt1_4 hx5.nextLe
  have hlt2_5 : pr.val < v5.next.val := Nat.lt_of_lt_of_le hlt2_4 hx5.nextLe
  have hlt3_5 : pt.val < v5.next.val := Nat.lt_of_lt_of_le hlt3 hx5.nextLe
  revert legal5 legal6 legal7 legal8 legal9 legal10 legal11 legal12 legal13 legal14 legal15 hn1 hrB1 hx2 hn2
    hrP hx3 hf2 hn3 hrR hnd2 hx4 hf3 hn4 hrT hnd3 hst5 hx5 hf4 hn5 hlt4 hrE hx15 hlt1_5 hlt2_5 hlt3_5 hL hrN
    hrProp ht1 hrhs1 hholds2

resume_proof dite_schemas_stepP := by
  have hrP1_5 : VRead L v5 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) p (Model.Native.v (k := 1) 0) :=
    hrP.mono ((hx3.trans hx4).trans hx5)
  have hrB1_1_5 : VRead L v5 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) b1 (B.BL val) :=
    (hrB1.mono (((hx2.trans hx3).trans hx4).trans hx5)).wkClosed _ (List.nodup_singleton _) (by simpa using hlt1_5)
  obtain ⟨hst6, hx6, hn6, hrRT⟩ := v_reflectsP hst5 (hL.of_vext hx15) hrB1_1_5 hrP1_5 legal5 hrt
  have hlt1_6 : pp.val < v6.next.val := Nat.lt_of_lt_of_le hlt1_5 hx6.nextLe
  have hlt2_6 : pr.val < v6.next.val := Nat.lt_of_lt_of_le hlt2_5 hx6.nextLe
  have hrP2_6 : VRead L v6 S_drop g K₀ ([pp, pr]) (tele2 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0))) p (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrP1_5.mono hx6) hf2 hlt2_6 (tele2 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0)))
  have hrN2_6 : VRead L v6 S_drop g K₀ ([pp, pr]) (tele2 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0))) nat P.N :=
    (hrN.mono (hx15.trans hx6)).wkClosed (ps := [pp, pr]) (tele2 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0))) hnd2
      fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption
  obtain ⟨hst7, hx7, hn7, hrTT⟩ := v_arrowP hst6 hrP2_6 hrN2_6 legal6 htt
  have hlt1_7 : pp.val < v7.next.val := Nat.lt_of_lt_of_le hlt1_6 hx7.nextLe
  have hlt2_7 : pr.val < v7.next.val := Nat.lt_of_lt_of_le hlt2_6 hx7.nextLe
  have hlt3_7 : pt.val < v7.next.val := Nat.lt_of_lt_of_le hlt3_5 (hx6.trans hx7).nextLe
  have hrP3_7 : VRead L v7 S_drop g K₀ ([pp, pr, pt]) (tele3 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N)) p (Model.Native.v (k := 3) 0) :=
    VRead.wkVar (hrP2_6.mono hx7) hf3 hlt3_7
      (tele3 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N))
  obtain ⟨hst8, hx8, hn8, hrNP⟩ := v_notP hst7 (hL.of_vext ((hx15.trans hx6).trans hx7)) hrP3_7 legal7 hnp
  have hlt1_8 : pp.val < v8.next.val := Nat.lt_of_lt_of_le hlt1_7 hx8.nextLe
  have hlt2_8 : pr.val < v8.next.val := Nat.lt_of_lt_of_le hlt2_7 hx8.nextLe
  have hlt3_8 : pt.val < v8.next.val := Nat.lt_of_lt_of_le hlt3_7 hx8.nextLe
  have hrN3_8 : VRead L v8 S_drop g K₀ ([pp, pr, pt]) (tele3 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N)) nat P.N :=
    (hrN.mono (((hx15.trans hx6).trans hx7).trans hx8)).wkClosed (ps := [pp, pr, pt])
      (tele3 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N)) hnd3
      fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption
  obtain ⟨hst9, hx9, hn9, hrET⟩ := v_arrowP hst8 hrNP hrN3_8 legal8 het
  have hx69 := ((hx6.trans hx7).trans hx8).trans hx9
  have hx19 := hx15.trans hx69
  have hlt1_9 : pp.val < v9.next.val := Nat.lt_of_lt_of_le hlt1_5 hx69.nextLe
  have hlt2_9 : pr.val < v9.next.val := Nat.lt_of_lt_of_le hlt2_5 hx69.nextLe
  have hlt3_9 : pt.val < v9.next.val := Nat.lt_of_lt_of_le hlt3_5 hx69.nextLe
  have hlt4_9 : pe.val < v9.next.val := Nat.lt_of_lt_of_le hlt4 hx69.nextLe
  have hnd4 : ([pp, pr, pt, pe] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd3, List.nodup_singleton pe, fun a ha b hb => by
      simp at hb; subst hb; intro hEq; exact hf4 (hEq ▸ ha)⟩
  let Γ4 := tele4 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0))
    (arrow (Model.Native.v 0) P.N) (arrow (Lh.not (Model.Native.v 0)) P.N)
  have hrP4_9 : VRead L v9 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 p (Model.Native.v (k := 4) 0) :=
    VRead.wkVar (hrP3_7.mono (hx8.trans hx9)) hf4 hlt4_9 Γ4
  have hrR4_9 : VRead L v9 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 r (Model.Native.v (k := 4) 1) :=
    VRead.wkVar (VRead.wkVar (hrR.mono ((hx4.trans hx5).trans hx69)) hf3 hlt3_9
      (tele3 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N))) hf4 hlt4_9 Γ4
  have hrT4_9 : VRead L v9 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 t (Model.Native.v (k := 4) 2) :=
    VRead.wkVar (hrT.mono (hx5.trans hx69)) hf4 hlt4_9 Γ4
  have hrE4_9 : VRead L v9 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 e (Model.Native.v (k := 4) 3) :=
    hrE.mono hx69
  have hrB1_4_9 : VRead L v9 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 b1 (B.BL val) :=
    (hrB1.mono ((((hx2.trans hx3).trans hx4).trans hx5).trans hx69)).wkClosed (ps := [pp, pr, pt, pe]) Γ4 hnd4
      fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption
  revert hn6 hrRT hx7 hn7 hrTT hx8 hn8 hst9 hx9 hn9 hrET hx69 hx19 hlt1_9 hlt2_9 hlt3_9 hlt4_9 hnd4 hrP4_9
    hrR4_9 hrT4_9 hrE4_9 hrB1_4_9

resume_proof dite_schemas_stepP := by
  obtain ⟨hst10, hx10, hn10, hrD⟩ := v_introP hst9 (hL.of_vext hx19) hrP4_9 hrB1_4_9 hrR4_9 legal9 hint
  have hx1_10 := hx19.trans hx10
  obtain ⟨hst11, hx11, hn11, hrLhs⟩ := v_diteP hst10 (hst.vworld_mono hW hx1_10) (hL.of_vext hx1_10)
    (hrP4_9.mono hx10) hrD (hrT4_9.mono hx10) (hrE4_9.mono hx10) legal10 hdite
  have hx9_11 := hx10.trans hx11
  have hrT1 : VRead L v11 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 t1 (if val then Model.Native.v (k := 4) 2 else Model.Native.v (k := 4) 3) := by
    rw [ht1]; cases val
    · exact hrE4_9.mono hx9_11
    · exact hrT4_9.mono hx9_11
  obtain ⟨hst12, hx12, hn12, hrRhs⟩ :=
    v_app1P hst11 hrT1 (hrR4_9.mono hx9_11) legal11 happ
  have hx9_12 := hx9_11.trans hx12
  have hx1_12 := hx19.trans hx9_12
  have hlt1_12 : pp.val < v12.next.val := Nat.lt_of_lt_of_le hlt1_9 hx9_12.nextLe
  have hlt2_12 : pr.val < v12.next.val := Nat.lt_of_lt_of_le hlt2_9 hx9_12.nextLe
  have hlt3_12 : pt.val < v12.next.val := Nat.lt_of_lt_of_le hlt3_9 hx9_12.nextLe
  have hlt4_12 : pe.val < v12.next.val := Nat.lt_of_lt_of_le hlt4_9 hx9_12.nextLe
  have htele4 : VTeles L v12 S_drop g K₀ ([(pp, prop), (pr, rt), (pt, tt), (pe, et)] : List (U32 × U32)) Γ4 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hlt1_12 (hrProp.mono hx1_12))
      (by simpa using hf2) hlt2_12 (hrRT.mono (((hx7.trans hx8).trans hx9).trans hx9_12)))
      (by simpa using hf3) hlt3_12 (hrTT.mono ((hx8.trans hx9).trans hx9_12)))
      (by simpa using hf4) hlt4_12 (hrET.mono hx9_12)
  have hrN4_12 : VRead L v12 S_drop g K₀ ([pp, pr, pt, pe]) Γ4 nat P.N :=
    (hrN.mono hx1_12).wkClosed (ps := [pp, pr, pt, pe]) Γ4 hnd4 fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption
  revert hn10 hn11 hrLhs hst12 hx12 hn12 hrRhs hx9_12 hx1_12 htele4 hrN4_12

resume_proof dite_schemas_stepP := by
  obtain ⟨G13, hst13, hx13, hn13, hLit⟩ := holds_listCheck (Γ := Γ4) (T := P.N)
    hst12 (hst.vworld_mono hW hx1_12) (by rfl) (by rfl) (htele4) (by exact hrN4_12)
    (by exact hrLhs.mono hx12) (by exact hrRhs) legal12 hholds1 rfl
  revert G13 hst13 hx13 hn13 hLit

finish_proof dite_schemas_stepP := by
  have hx1_13 := hx1_12.trans hx13
  obtain ⟨hst14, hx14, -, -, hn14, hlt5, hrP1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Model.Native.prop) hst13 ⟨List.nodup_nil, by simp⟩
      (by rw [hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal13 hh5
  have hx1_14 := hx1_13.trans hx14
  have hrB1_14 : VRead L v14 S_drop g K₀ ([pp1]) (tele1 Model.Native.prop) b1 (B.BL val) :=
    (hrB1.mono ((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx69).trans hx9_12).trans hx13).trans hx14))).wkClosed
      _ (List.nodup_singleton _) (by simpa using hlt5)
  obtain ⟨hst15, hx15, hn15, hrLhs1⟩ := v_reflectsP hst14 (hL.of_vext hx1_14) hrB1_14 hrP1 legal14 hlhs1
  have hx1_15 := hx1_14.trans hx15
  have hStep2 : VExt v15 v16 ∧ VState G13 Δ v16 ∧ v16.next = v15.next ∧
      AllReplies (LegalReply pureClosures o) q16 ∧
      VRead L v16 S_drop g K₀ ([pp1]) (tele1 Model.Native.prop) rhs1
        (if val then Model.Native.v (k := 1) 0 else Lh.not (Model.Native.v (k := 1) 0)) := by
    cases val with
    | true =>
      obtain ⟨rfl, rfl, rfl⟩ := hrhs1
      exact ⟨VExt.refl _, hst15, rfl, legal15, hrP1.mono hx15⟩
    | false =>
      obtain ⟨_, cut16⟩ := body_prefix _ _ hrhs1
      have legal16 := allReplies_suffix (cut16 ▸ legal15)
      obtain ⟨hst16, hx16, hn16, hrR1⟩ := v_notP hst15 (hL.of_vext hx1_15) (hrP1.mono hx15) legal15 hrhs1
      exact ⟨hx16, hst16, hn16, legal16, hrR1⟩
  obtain ⟨hx16, hst16, hn16, legal16, hrRhs1⟩ := hStep2
  have hx1_16 := hx1_15.trans hx16
  have hlt5_16 : pp1.val < v16.next.val := Nat.lt_of_lt_of_le hlt5 (hx15.trans hx16).nextLe
  have htele1 : VTeles L v16 S_drop g K₀ ([(pp1, prop)] : List (U32 × U32)) (tele1 Model.Native.prop) :=
    VTeles.snoc VTeles.nil (by simp) hlt5_16 (hrProp.mono hx1_16)
  have hrProp1 : VRead L v16 S_drop g K₀ ([pp1]) (tele1 Model.Native.prop) prop Model.Native.prop :=
    (hrProp.mono hx1_16).wkClosed _ (List.nodup_singleton _) (by simpa using hlt5_16)
  obtain ⟨G17, hst17, hx17, hn17, hReflLit⟩ := holds_listCheck (Γ := tele1 Model.Native.prop) (T := Model.Native.prop)
    hst16 (hst.vworld_mono hW hx1_16) (by rfl) (by rfl) (htele1) (by exact hrProp1)
    (by exact hrLhs1.mono hx16) (by exact hrRhs1) legal16 hholds2 rfl
  exact ⟨G17, hst17, hx1_16.trans hx17,
    by rw [hn17, hn16, hn15, hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1],
    hLit, hReflLit⟩

start_proof dite_schemas_loop_soundP {v : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {B : Bools L.E}
    {l : native.Logic} {Lh : LogicHeads L.E} {nat prop : U32}
    {s3 : Sum (Option Unit × native.Verifier) native.Verifier}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P (some B)) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hrN : VRead L v S_drop g K₀ List.nil .nil nat P.N)
    (hrProp : VRead L v S_drop g K₀ List.nil .nil prop Model.Native.prop)
    (hnext : v.next.val + 10 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hloop : (Twin.Body.Kernel.native.Verifier.dite_schemas_loop v l nat prop 0#i32).eval
      (Twin.Body.Kernel.native.Verifier.dite_schemas_loop v l nat prop 0#i32).entry q = .ok (s3, rest))
    (hnotFail : ∀ vFail, s3 ≠ Sum.inl (none, vFail)) :
    ∃ w G', s3 = Sum.inr w ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 10 ∧
      (∀ val : Bool, ClosedCheck L.E (tele4 Model.Native.prop (Lh.reflApp (B.BL val) (Model.Native.v 0))
          (arrow (Model.Native.v 0) P.N) (arrow (Lh.not (Model.Native.v 0)) P.N)) P.N
        (Lh.diteNat P (Model.Native.v 0) (Lh.introApp (Model.Native.v 0) (B.BL val) (Model.Native.v 1))
          (Model.Native.v 2) (Model.Native.v 3))
        (.app (if val then Model.Native.v 2 else Model.Native.v 3) (Model.Native.v 1))) ∧
      (∀ val : Bool, ClosedCheck L.E (tele1 Model.Native.prop) Model.Native.prop
        (Lh.reflApp (B.BL val) (Model.Native.v 0)) (if val then Model.Native.v 0 else Lh.not (Model.Native.v 0))) := by
  -- Iteration 0 (i = 0#i32, val = false)
  rw [Twin.Body.Kernel.native.Verifier.dite_schemas_loop.eq_body] at hloop
  obtain ⟨calls0, hcalls0, hloop0⟩ := Body.mutual_local_run _ hloop
  dsimp only at hloop0
  rw [dite_eq_left (by decide : 0#i32 < 2#i32)] at hloop0
  obtain ⟨⟨ob0, a1⟩, _, hb0, la1, hloop0⟩ := mbody_bind_legal legal hloop0
  rw [show decide (0#i32 = 1#i32) = false by decide] at hb0
  cases ob0
  case none =>
    obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hloop0
    exact absurd (Result.ok_injective f0).symm (hnotFail a1)
  rename_i b0
  obtain ⟨⟨⟨ap1, a_p⟩, a2⟩, _, ah1, la2, hloop0⟩ := mbody_bind_legal la1 hloop0
  obtain ⟨⟨⟨ap2, a_r⟩, a3⟩, _, ah2, la3, hloop0⟩ := mbody_bind_legal la2 hloop0
  obtain ⟨⟨⟨ap3, a_t⟩, a4⟩, _, ah3, la4, hloop0⟩ := mbody_bind_legal la3 hloop0
  obtain ⟨⟨⟨ap4, a_e⟩, a5⟩, _, ah4, la5, hloop0⟩ := mbody_bind_legal la4 hloop0
  obtain ⟨⟨a_rt, a6⟩, _, ah5, la6, hloop0⟩ := mbody_bind_legal la5 hloop0
  obtain ⟨⟨a_tt, a7⟩, _, ah6, la7, hloop0⟩ := mbody_bind_legal la6 hloop0
  obtain ⟨⟨a_np, a8⟩, _, ah7, la8, hloop0⟩ := mbody_bind_legal la7 hloop0
  obtain ⟨⟨a_et, a9⟩, _, ah8, la9, hloop0⟩ := mbody_bind_legal la8 hloop0
  obtain ⟨⟨a_d, a10⟩, _, ah9, la10, hloop0⟩ := mbody_bind_legal la9 hloop0
  obtain ⟨⟨a_lhs, a11⟩, _, ah10, la11, hloop0⟩ := mbody_bind_legal la10 hloop0
  obtain ⟨a_t1, hat1, hloop0⟩ := mbody_bind_lift_ok hloop0
  have hat1Eq : a_t1 = a_e := by
    rw [ite_eq_right (by decide : ¬ (0#i32 = 1#i32))] at hat1
    exact (Result.ok_injective hat1).symm
  obtain ⟨as0, has0, hloop0⟩ := mbody_bind_lift_ok hloop0
  simp only [lift] at has0; cases Result.ok_injective has0
  obtain ⟨⟨a_rhs, a12⟩, _, ah11, la12, hloop0⟩ := mbody_bind_legal la11 hloop0
  obtain ⟨as1, has1, hloop0⟩ := mbody_bind_lift_ok hloop0
  simp only [lift] at has1; cases Result.ok_injective has1
  obtain ⟨⟨ao1, a13⟩, _, ah12, la13, hloop0⟩ := mbody_bind_legal la12 hloop0
  cases ao1
  case none =>
    obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hloop0
    exact absurd (Result.ok_injective f0).symm (hnotFail a13)
  obtain ⟨⟨⟨ap5, a_p1⟩, a14⟩, _, ah13, la14, hloop0⟩ := mbody_bind_legal la13 hloop0
  obtain ⟨⟨a_lhs1, a15⟩, _, ah14, la15, hloop0⟩ := mbody_bind_legal la14 hloop0
  rw [dite_eq_right (by decide : ¬ (0#i32 = 1#i32))] at hloop0
  obtain ⟨⟨a16, a_rhs1⟩, _, hnot_bind, hloop0⟩ := MBody.evalWith_bind_ok hloop0
  obtain ⟨⟨a_rhs1', a16'⟩, _, ah15, la16, hnot_lift⟩ := mbody_bind_legal la15 hnot_bind
  obtain ⟨hswap, rfl⟩ := MBody.evalWith_lift_ok hnot_lift
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hswap)
  obtain ⟨as2, has2, hloop0⟩ := mbody_bind_lift_ok hloop0
  simp only [lift] at has2; cases Result.ok_injective has2
  obtain ⟨⟨ao2, a17⟩, _, ah16, la17, hloop0⟩ := mbody_bind_legal la16 hloop0
  cases ao2
  case none =>
    obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hloop0
    exact absurd (Result.ok_injective f0).symm (hnotFail a17)
  revert hcalls0 hb0 ah1 ah2 ah3 ah4 ah5 ah6 ah7 ah8 ah9 ah10 hat1Eq ah11 ah12 ah13 ah14 ah15 ah16 la17 hst hW
    hL hrN hrProp hnext hloop0

resume_proof dite_schemas_loop_soundP := by
  dsimp only at ah1 ah2 ah3 ah4 ah5 ah6 ah7 ah8 ah9 ah10 ah11 ah12 ah13 ah14 ah15 ah16
  obtain ⟨G_a, hst_a, hx_a, hn_a, hLitF, hReflF⟩ :=
    dite_schemas_stepP (val := false) hst hW hL hrN hrProp (by omega) legal
      hb0 ah1 ah2 ah3 ah4 ah5 ah6 ah7 ah8 ah9 ah10 hat1Eq ah11 ah12 ah13 ah14 ah15 ah16 rfl
  obtain ⟨i1, hi1, hloop0⟩ := mbody_bind_lift_ok hloop0
  have hi1Eq : i1 = 1#i32 :=
    (by simpa [lift] using (Result.ok_injective hi1).symm : i1 = I32.wrapping_add 0#i32 1#i32).trans (by decide)
  subst hi1Eq
  revert hloop0 hn_a hst_a hx_a hLitF hReflF

resume_proof dite_schemas_loop_soundP := by
  have hloop1_raw := hcalls0 () _ _ _ _ (MBody.evalWith_call_ok hloop0)
  -- Iteration 1 (i = 1#i32, val = true)
  obtain ⟨calls1, hcalls1, hloop1⟩ := Body.mutual_local_run _ hloop1_raw
  dsimp only at hloop1
  rw [dite_eq_left (by decide : 1#i32 < 2#i32)] at hloop1
  obtain ⟨⟨ob1, b1⟩, _, hb1, lb1, hloop1⟩ := mbody_bind_legal la17 hloop1
  rw [show decide (1#i32 = 1#i32) = true by decide] at hb1
  cases ob1
  case none =>
    obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hloop1
    exact absurd (Result.ok_injective f0).symm (hnotFail b1)
  rename_i bv1
  obtain ⟨⟨⟨bp1, b_p⟩, b2⟩, _, bh1, lb2, hloop1⟩ := mbody_bind_legal lb1 hloop1
  obtain ⟨⟨⟨bp2, b_r⟩, b3⟩, _, bh2, lb3, hloop1⟩ := mbody_bind_legal lb2 hloop1
  obtain ⟨⟨⟨bp3, b_t⟩, b4⟩, _, bh3, lb4, hloop1⟩ := mbody_bind_legal lb3 hloop1
  obtain ⟨⟨⟨bp4, b_e⟩, b5⟩, _, bh4, lb5, hloop1⟩ := mbody_bind_legal lb4 hloop1
  obtain ⟨⟨b_rt, b6⟩, _, bh5, lb6, hloop1⟩ := mbody_bind_legal lb5 hloop1
  obtain ⟨⟨b_tt, b7⟩, _, bh6, lb7, hloop1⟩ := mbody_bind_legal lb6 hloop1
  obtain ⟨⟨b_np, b8⟩, _, bh7, lb8, hloop1⟩ := mbody_bind_legal lb7 hloop1
  obtain ⟨⟨b_et, b9⟩, _, bh8, lb9, hloop1⟩ := mbody_bind_legal lb8 hloop1
  obtain ⟨⟨b_d, b10⟩, _, bh9, lb10, hloop1⟩ := mbody_bind_legal lb9 hloop1
  obtain ⟨⟨b_lhs, b11⟩, _, bh10, lb11, hloop1⟩ := mbody_bind_legal lb10 hloop1
  obtain ⟨b_t1, hbt1, hloop1⟩ := mbody_bind_lift_ok hloop1
  have hbt1Eq : b_t1 = b_t := by
    rw [ite_eq_left (rfl : 1#i32 = 1#i32)] at hbt1
    exact (Result.ok_injective hbt1).symm
  obtain ⟨bs0, hbs0, hloop1⟩ := mbody_bind_lift_ok hloop1
  simp only [lift] at hbs0; cases Result.ok_injective hbs0
  obtain ⟨⟨b_rhs, b12⟩, _, bh11, lb12, hloop1⟩ := mbody_bind_legal lb11 hloop1
  obtain ⟨bs1, hbs1, hloop1⟩ := mbody_bind_lift_ok hloop1
  simp only [lift] at hbs1; cases Result.ok_injective hbs1
  obtain ⟨⟨bo1, b13⟩, _, bh12, lb13, hloop1⟩ := mbody_bind_legal lb12 hloop1
  cases bo1
  case none =>
    obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hloop1
    exact absurd (Result.ok_injective f0).symm (hnotFail b13)
  obtain ⟨⟨⟨bp5, b_p1⟩, b14⟩, _, bh13, lb14, hloop1⟩ := mbody_bind_legal lb13 hloop1
  obtain ⟨⟨b_lhs1, b15⟩, _, bh14, lb15, hloop1⟩ := mbody_bind_legal lb14 hloop1
  rw [dite_eq_left (by rfl : 1#i32 = 1#i32)] at hloop1
  obtain ⟨⟨b_v16, b_rhs1⟩, hbr1, hloop1⟩ := mbody_bind_lift_ok hloop1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbr1)
  obtain ⟨bs2, hbs2, hloop1⟩ := mbody_bind_lift_ok hloop1
  simp only [lift] at hbs2; cases Result.ok_injective hbs2
  obtain ⟨⟨bo2, b17⟩, _, bh16, -, hloop1⟩ := mbody_bind_legal lb15 hloop1
  cases bo2
  case none =>
    obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hloop1
    exact absurd (Result.ok_injective f0).symm (hnotFail b17)
  obtain ⟨i2, hi2, hloop1⟩ := mbody_bind_lift_ok hloop1
  have hi2Eq : i2 = 2#i32 :=
    (by simpa [lift] using (Result.ok_injective hi2).symm : i2 = I32.wrapping_add 1#i32 1#i32).trans (by decide)
  subst hi2Eq
  revert hcalls1 hb1 bh1 bh2 bh3 bh4 bh5 bh6 bh7 bh8 bh9 bh10 hbt1Eq bh11 bh12 bh13 bh14 b17 bh16 hloop1

finish_proof dite_schemas_loop_soundP := by
  dsimp only at bh1 bh2 bh3 bh4 bh5 bh6 bh7 bh8 bh9 bh10 bh11 bh12 bh13 bh14 bh16
  have hloop2_raw := hcalls1 () _ _ _ _ (MBody.evalWith_call_ok hloop1)
  -- Exit (i = 2#i32)
  obtain ⟨_, _, hloop2⟩ := Body.mutual_local_run _ hloop2_raw
  dsimp only at hloop2
  rw [dite_eq_right (by decide : ¬ (2#i32 < 2#i32))] at hloop2
  obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hloop2
  have hs3Eq : s3 = Sum.inr b17 := (Result.ok_injective f0).symm
  obtain ⟨G_b, hst_b, hx_b, hn_b, hLitT, hReflT⟩ :=
    dite_schemas_stepP (val := true) hst_a (hst.vworld_mono hW hx_a) (hL.of_vext hx_a)
      (hrN.mono hx_a) (hrProp.mono hx_a) (by omega) la17
      hb1 bh1 bh2 bh3 bh4 bh5 bh6 bh7 bh8 bh9 bh10 hbt1Eq bh11 bh12 bh13 bh14 ⟨rfl, rfl, rfl⟩ bh16 rfl
  exact ⟨b17, G_b, hs3Eq, hst_b, hx_a.trans hx_b, by omega,
    fun b => by cases b; exact hLitF; exact hLitT,
    fun b => by cases b; exact hReflF; exact hReflT⟩

start_proof dite_schemas_introP {v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 : native.Verifier}
    {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {B : Bools L.E}
    {l : native.Logic} {Lh : LogicHeads L.E}
    {nat prop b pp1 p1 pb beta pr r pt1 t1 pe1 e1 rt tt2 np1 et1 d1 x1 : U32}
    {o : Option InputId}
    {q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 : Cursor pureSignature}
    (hst13 : VState G Δ v13) (hW : VWorld v13 S_drop g K₀ L P (some B))
    (hL : LogicMatch v13 S_drop g K₀ L l Lh)
    (hrN : VRead L v13 S_drop g K₀ List.nil .nil nat P.N)
    (hrProp : VRead L v13 S_drop g K₀ List.nil .nil prop Model.Native.prop)
    (hrB : VRead L v13 S_drop g K₀ List.nil .nil b B.B)
    (hnext : v13.next.val + 5 < 2 ^ 32)
    (legal13 : AllReplies (LegalReply pureClosures o) q13)
    (legal14 : AllReplies (LegalReply pureClosures o) q14)
    (legal15 : AllReplies (LegalReply pureClosures o) q15)
    (legal16 : AllReplies (LegalReply pureClosures o) q16)
    (legal17 : AllReplies (LegalReply pureClosures o) q17)
    (legal18 : AllReplies (LegalReply pureClosures o) q18)
    (legal19 : AllReplies (LegalReply pureClosures o) q19)
    (legal20 : AllReplies (LegalReply pureClosures o) q20)
    (legal21 : AllReplies (LegalReply pureClosures o) q21)
    (legal22 : AllReplies (LegalReply pureClosures o) q22)
    (legal23 : AllReplies (LegalReply pureClosures o) q23)
    (legal24 : AllReplies (LegalReply pureClosures o) q24)
    (hh5 : (Twin.Body.Kernel.native.Verifier.hole v13).eval (Twin.Body.Kernel.native.Verifier.hole v13).entry q13 = .ok (((pp1, p1), v14), r13))
    (hh6 : (Twin.Body.Kernel.native.Verifier.hole v14).eval (Twin.Body.Kernel.native.Verifier.hole v14).entry q14 = .ok (((pb, beta), v15), r14))
    (hh7 : (Twin.Body.Kernel.native.Verifier.hole v15).eval (Twin.Body.Kernel.native.Verifier.hole v15).entry q15 = .ok (((pr, r), v16), r15))
    (hh8 : (Twin.Body.Kernel.native.Verifier.hole v16).eval (Twin.Body.Kernel.native.Verifier.hole v16).entry q16 = .ok (((pt1, t1), v17), r16))
    (hh9 : (Twin.Body.Kernel.native.Verifier.hole v17).eval (Twin.Body.Kernel.native.Verifier.hole v17).entry q17 = .ok (((pe1, e1), v18), r17))
    (hrt : (Twin.Body.Kernel.native.Verifier.reflects v18 l beta p1).eval (Twin.Body.Kernel.native.Verifier.reflects v18 l beta p1).entry q18 = .ok ((rt, v19), r18))
    (htt2 : (Twin.Body.Kernel.native.Verifier.arrow v19 p1 nat).eval (Twin.Body.Kernel.native.Verifier.arrow v19 p1 nat).entry q19 = .ok ((tt2, v20), r19))
    (hnp1 : (Twin.Body.Kernel.native.Verifier.not v20 l p1).eval (Twin.Body.Kernel.native.Verifier.not v20 l p1).entry q20 = .ok ((np1, v21), r20))
    (het1 : (Twin.Body.Kernel.native.Verifier.arrow v21 np1 nat).eval (Twin.Body.Kernel.native.Verifier.arrow v21 np1 nat).entry q21 = .ok ((et1, v22), r21))
    (hint1 : (Twin.Body.Kernel.native.Verifier.intro v22 l p1 beta r).eval (Twin.Body.Kernel.native.Verifier.intro v22 l p1 beta r).entry q22 = .ok ((d1, v23), r22))
    (hdite2 : (Twin.Body.Kernel.native.Verifier.dite v23 l p1 d1 t1 e1).eval (Twin.Body.Kernel.native.Verifier.dite v23 l p1 d1 t1 e1).entry q23 = .ok ((x1, v24), r23))
    (hty2 : (Twin.Body.Kernel.native.Verifier.typed v24
        (Array.to_slice (Array.make 5#usize ([(pp1, prop), (pb, b), (pr, rt), (pt1, tt2), (pe1, et1)]))) nat x1).eval
      (Twin.Body.Kernel.native.Verifier.typed v24
        (Array.to_slice (Array.make 5#usize ([(pp1, prop), (pb, b), (pr, rt), (pt1, tt2), (pe1, et1)]))) nat x1).entry q24 = .ok ((some (), v25), r24)) :
    ∃ G25, VState G25 Δ v25 ∧ VExt v13 v25 ∧ v25.next.val = v13.next.val + 5 ∧
      ClosedCheck L.E (tele5 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0))
          (arrow (Model.Native.v 0) P.N) (arrow (Lh.not (Model.Native.v 0)) P.N)) P.N
        (Lh.diteNat P (Model.Native.v 0) (Lh.introApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2))
          (Model.Native.v 3) (Model.Native.v 4))
        (Lh.diteNat P (Model.Native.v 0) (Lh.introApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2))
          (Model.Native.v 3) (Model.Native.v 4)) := by
  obtain ⟨hst14, hx14, -, -, hn14, hl1, hrP1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Model.Native.prop) hst13 ⟨List.nodup_nil, by simp⟩ (by omega) legal13 hh5
  obtain ⟨hst15, hx15, -, hf2', hn15, hl2, hrBeta⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp1]) (Γ := tele1 Model.Native.prop) (D := B.B) hst14
      ⟨by simp, by simpa using hl1⟩ (by omega) legal14 hh6
  have hl1_15 : pp1.val < v15.next.val := Nat.lt_of_lt_of_le hl1 hx15.nextLe
  have hnd2' : ([pp1, pb] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2', List.nodup_singleton _⟩
  obtain ⟨hst16, hx16, -, hf3', hn16, hl3, hrR1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp1, pb]) (Γ := tele2 Model.Native.prop B.B)
      (D := Lh.reflApp (Model.Native.v (k := 2) 1) (Model.Native.v (k := 2) 0)) hst15
      ⟨hnd2', fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by omega) legal15 hh7
  have hl1_16 : pp1.val < v16.next.val := Nat.lt_of_lt_of_le hl1_15 hx16.nextLe
  have hl2_16 : pb.val < v16.next.val := Nat.lt_of_lt_of_le hl2 hx16.nextLe
  have hnd3' : ([pp1, pb, pr] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd2', List.nodup_singleton pr, fun a ha b hb => by
      simp at hb; subst hb; intro hEq; exact hf3' (hEq ▸ ha)⟩
  obtain ⟨hst17, hx17, -, hf4', hn17, hl4, hrT1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp1, pb, pr])
      (Γ := tele3 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0)))
      (D := arrow (Model.Native.v (k := 3) 0) P.N) hst16
      ⟨hnd3', fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩ (by omega) legal16 hh8
  have hl1_17 : pp1.val < v17.next.val := Nat.lt_of_lt_of_le hl1_16 hx17.nextLe
  have hl2_17 : pb.val < v17.next.val := Nat.lt_of_lt_of_le hl2_16 hx17.nextLe
  have hl3_17 : pr.val < v17.next.val := Nat.lt_of_lt_of_le hl3 hx17.nextLe
  have hnd4' : ([pp1, pb, pr, pt1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd3', List.nodup_singleton pt1, fun a ha b hb => by
      simp at hb; subst hb; intro hEq; exact hf4' (hEq ▸ ha)⟩
  obtain ⟨hst18, hx18, -, hf5', hn18, hl5, hrE1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp1, pb, pr, pt1])
      (Γ := tele4 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N))
      (D := arrow (Lh.not (Model.Native.v (k := 4) 0)) P.N) hst17
      ⟨hnd4', fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption⟩ (by omega) legal17 hh9
  have hx14_18 := (((hx14.trans hx15).trans hx16).trans hx17).trans hx18
  have hl1_18 : pp1.val < v18.next.val := Nat.lt_of_lt_of_le hl1_17 hx18.nextLe
  have hl2_18 : pb.val < v18.next.val := Nat.lt_of_lt_of_le hl2_17 hx18.nextLe
  have hl3_18 : pr.val < v18.next.val := Nat.lt_of_lt_of_le hl3_17 hx18.nextLe
  have hl4_18 : pt1.val < v18.next.val := Nat.lt_of_lt_of_le hl4 hx18.nextLe
  have hrP2_18 := VRead.wkVar (hrP1.mono (((hx15.trans hx16).trans hx17).trans hx18)) hf2' hl2_18 (tele2 Model.Native.prop B.B)
  have hrBeta2_18 := hrBeta.mono ((hx16.trans hx17).trans hx18)
  obtain ⟨hst19, hx19, hn19, hrRT⟩ := v_reflectsP hst18 (hL.of_vext hx14_18) hrBeta2_18 hrP2_18 legal18 hrt
  have hl1_19 : pp1.val < v19.next.val := Nat.lt_of_lt_of_le hl1_18 hx19.nextLe
  have hl2_19 : pb.val < v19.next.val := Nat.lt_of_lt_of_le hl2_18 hx19.nextLe
  have hl3_19 : pr.val < v19.next.val := Nat.lt_of_lt_of_le hl3_18 hx19.nextLe
  have hrP3_19 : VRead L v19 S_drop g K₀ ([pp1, pb, pr])
      (tele3 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0))) p1 (Model.Native.v (k := 3) 0) :=
    VRead.wkVar (hrP2_18.mono hx19) hf3' hl3_19
      (tele3 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0)))
  have hrN3_19 : VRead L v19 S_drop g K₀ ([pp1, pb, pr])
      (tele3 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0))) nat P.N :=
    (hrN.mono (hx14_18.trans hx19)).wkClosed (ps := [pp1, pb, pr])
      (tele3 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0))) hnd3'
      fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption
  obtain ⟨hst20, hx20, hn20, hrTT2⟩ := v_arrowP hst19 hrP3_19 hrN3_19 legal19 htt2
  have hl1_20 : pp1.val < v20.next.val := Nat.lt_of_lt_of_le hl1_19 hx20.nextLe
  have hl2_20 : pb.val < v20.next.val := Nat.lt_of_lt_of_le hl2_19 hx20.nextLe
  have hl3_20 : pr.val < v20.next.val := Nat.lt_of_lt_of_le hl3_19 hx20.nextLe
  have hl4_20 : pt1.val < v20.next.val := Nat.lt_of_lt_of_le hl4_18 (hx19.trans hx20).nextLe
  have hrP4_20 : VRead L v20 S_drop g K₀ ([pp1, pb, pr, pt1])
      (tele4 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N)) p1 (Model.Native.v (k := 4) 0) :=
    VRead.wkVar (hrP3_19.mono hx20) hf4' hl4_20
      (tele4 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N))
  obtain ⟨hst21, hx21, hn21, hrNP1⟩ := v_notP hst20 (hL.of_vext ((hx14_18.trans hx19).trans hx20)) hrP4_20 legal20 hnp1
  have hx19_21 := (hx19.trans hx20).trans hx21
  have hl1_21 : pp1.val < v21.next.val := Nat.lt_of_lt_of_le hl1_20 hx21.nextLe
  have hl2_21 : pb.val < v21.next.val := Nat.lt_of_lt_of_le hl2_20 hx21.nextLe
  have hl3_21 : pr.val < v21.next.val := Nat.lt_of_lt_of_le hl3_20 hx21.nextLe
  have hl4_21 : pt1.val < v21.next.val := Nat.lt_of_lt_of_le hl4_20 hx21.nextLe
  have hrN4_21 : VRead L v21 S_drop g K₀ ([pp1, pb, pr, pt1])
      (tele4 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N)) nat P.N :=
    (hrN.mono (hx14_18.trans hx19_21)).wkClosed (ps := [pp1, pb, pr, pt1])
      (tele4 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N)) hnd4'
      fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨hst22, hx22, hn22, hrET1⟩ := v_arrowP hst21 hrNP1 hrN4_21 legal21 het1
  have hx19_22 := hx19_21.trans hx22
  have hx13_22 := hx14_18.trans hx19_22
  have hl1_22 : pp1.val < v22.next.val := Nat.lt_of_lt_of_le hl1_18 hx19_22.nextLe
  have hl2_22 : pb.val < v22.next.val := Nat.lt_of_lt_of_le hl2_18 hx19_22.nextLe
  have hl3_22 : pr.val < v22.next.val := Nat.lt_of_lt_of_le hl3_18 hx19_22.nextLe
  have hl4_22 : pt1.val < v22.next.val := Nat.lt_of_lt_of_le hl4_18 hx19_22.nextLe
  have hl5_22 : pe1.val < v22.next.val := Nat.lt_of_lt_of_le hl5 hx19_22.nextLe
  have hnd5' : ([pp1, pb, pr, pt1, pe1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd4', List.nodup_singleton pe1, fun a ha b hb => by
      simp at hb; subst hb; intro hEq; exact hf5' (hEq ▸ ha)⟩
  revert hn14 hf2' hn15 hf3' hn16 hrR1 hx17 hf4' hn17 hrT1 hx18 hf5' hn18 hrE1 hrBeta2_18 hn19 hrRT hx20 hn20
    hrTT2 hrP4_20 hx21 hn21 hst22 hx22 hn22 hrET1 hx19_22 hx13_22 hl1_22 hl2_22 hl3_22 hl4_22 hl5_22 hnd5' hW
    hrProp hrB legal22 legal23 legal24 hint1 hdite2

resume_proof dite_schemas_introP := by
  let Γ2 := tele5 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0))
    (arrow (Model.Native.v 0) P.N) (arrow (Lh.not (Model.Native.v 0)) P.N)
  have hrP5_22 : VRead L v22 S_drop g K₀ ([pp1, pb, pr, pt1, pe1]) Γ2 p1 (Model.Native.v (k := 5) 0) :=
    VRead.wkVar (hrP4_20.mono (hx21.trans hx22)) hf5' hl5_22 Γ2
  have hrB5_22 : VRead L v22 S_drop g K₀ ([pp1, pb, pr, pt1, pe1]) Γ2 beta (Model.Native.v (k := 5) 1) :=
    VRead.wkVar (VRead.wkVar (VRead.wkVar (hrBeta2_18.mono hx19_22) hf3' hl3_22
      (tele3 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0)))) hf4' hl4_22
      (tele4 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N))) hf5' hl5_22 Γ2
  have hrR5_22 : VRead L v22 S_drop g K₀ ([pp1, pb, pr, pt1, pe1]) Γ2 r (Model.Native.v (k := 5) 2) :=
    VRead.wkVar (VRead.wkVar (hrR1.mono ((hx17.trans hx18).trans hx19_22)) hf4' hl4_22
      (tele4 Model.Native.prop B.B (Lh.reflApp (Model.Native.v 1) (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N))) hf5' hl5_22 Γ2
  have hrT5_22 : VRead L v22 S_drop g K₀ ([pp1, pb, pr, pt1, pe1]) Γ2 t1 (Model.Native.v (k := 5) 3) :=
    VRead.wkVar (hrT1.mono (hx18.trans hx19_22)) hf5' hl5_22 Γ2
  obtain ⟨hst23, hx23, hn23, hrD1⟩ := v_introP hst22 (hL.of_vext hx13_22) hrP5_22 hrB5_22 hrR5_22 legal22 hint1
  have hx13_23 := hx13_22.trans hx23
  obtain ⟨hst24, hx24, hn24, hrX1⟩ := v_diteP hst23 (hst13.vworld_mono hW hx13_23) (hL.of_vext hx13_23)
    (hrP5_22.mono hx23) hrD1 (hrT5_22.mono hx23) (hrE1.mono (hx19_22.trans hx23)) legal23 hdite2
  have hx22_24 := hx23.trans hx24
  have hx13_24 := hx13_22.trans hx22_24
  have hl1_24 : pp1.val < v24.next.val := Nat.lt_of_lt_of_le hl1_22 hx22_24.nextLe
  have hl2_24 : pb.val < v24.next.val := Nat.lt_of_lt_of_le hl2_22 hx22_24.nextLe
  have hl3_24 : pr.val < v24.next.val := Nat.lt_of_lt_of_le hl3_22 hx22_24.nextLe
  have hl4_24 : pt1.val < v24.next.val := Nat.lt_of_lt_of_le hl4_22 hx22_24.nextLe
  have hl5_24 : pe1.val < v24.next.val := Nat.lt_of_lt_of_le hl5_22 hx22_24.nextLe
  have hrProp24 : VRead L v24 S_drop g K₀ List.nil .nil prop Model.Native.prop := hrProp.mono hx13_24
  have hrB24 : VRead L v24 S_drop g K₀ List.nil .nil b B.B := hrB.mono hx13_24
  have hrN24 : VRead L v24 S_drop g K₀ List.nil .nil nat P.N := hrN.mono hx13_24
  have htele2 : VTeles L v24 S_drop g K₀
      ([(pp1, prop), (pb, b), (pr, rt), (pt1, tt2), (pe1, et1)] : List (U32 × U32)) Γ2 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hl1_24 hrProp24)
      (by simpa using hf2') hl2_24 (hrB24.wkClosed _ (List.nodup_singleton _) (by simpa using hl1_24)))
      (by simpa using hf3') hl3_24 (hrRT.mono (((hx20.trans hx21).trans hx22).trans hx22_24)))
      (by simpa using hf4') hl4_24 (hrTT2.mono ((hx21.trans hx22).trans hx22_24)))
      (by simpa using hf5') hl5_24 (hrET1.mono hx22_24)
  revert hn23 hst24 hn24 hrX1 hx13_24 hrN24 htele2

finish_proof dite_schemas_introP := by
  obtain ⟨G25, hst25, hx25, hn25, hIntro⟩ := typed_listCheck (Γ := Γ2) (T := P.N)
    hst24 (hst13.vworld_mono hW hx13_24) (by rfl) (by rfl) (htele2)
    (by exact hrN24.wkClosed (ps := [pp1, pb, pr, pt1, pe1]) Γ2 hnd5' fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by exact hrX1) legal24 hty2 rfl
  exact ⟨G25, hst25, hx13_24.trans hx25,
    by rw [hn25, hn24, hn23, hn22, hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14], hIntro⟩

start_proof verifier_dite_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hnext : v.next.val + 21 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.dite_schemas v l).eval
      (Twin.Body.Kernel.native.Verifier.dite_schemas v l).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 21 ∧ DiteSchC P B Lh := by
  rw [Twin.Body.Kernel.native.Verifier.dite_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨prop, v2⟩, _, hprop, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨o0, hbt, hcall⟩ := body_bind_lift_ok hcall
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rename_i bty
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hst2, hx2, hn2, hrProp⟩ := v_propP (ps := List.nil) (Γ := .nil) hst1 hW1 ⟨List.nodup_nil, by simp⟩ legal1 hprop
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨B, ff, tt, hBl, -, hBM⟩ := v_bool_type hW2 hbt
  subst hBl
  obtain ⟨⟨b, v3⟩, _, hb, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨hst3, hx3, hn3, hrB⟩ :=
    v_cP (ps := List.nil) (Γ := .nil) hst2 ⟨List.nodup_nil, by simp⟩ hBM.footBool hBM.keptBool hBM.bool legal2 hb
  have hx13 := (hx1.trans hx2).trans hx3
  -- Schema 1: dite congruence (4 holes)
  obtain ⟨⟨⟨pp, p⟩, v4⟩, _, hh1, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨⟨⟨pd, d⟩, v5⟩, _, hh2, legal5, hcall⟩ := body_bind_legal legal4 hcall
  obtain ⟨⟨⟨pt, t⟩, v6⟩, _, hh3, legal6, hcall⟩ := body_bind_legal legal5 hcall
  obtain ⟨⟨⟨pe, e⟩, v7⟩, _, hh4, legal7, hcall⟩ := body_bind_legal legal6 hcall
  obtain ⟨⟨dp, v8⟩, _, hdp, legal8, hcall⟩ := body_bind_legal legal7 hcall
  obtain ⟨⟨tt1, v9⟩, _, htt, legal9, hcall⟩ := body_bind_legal legal8 hcall
  obtain ⟨⟨np, v10⟩, _, hnp, legal10, hcall⟩ := body_bind_legal legal9 hcall
  obtain ⟨⟨et, v11⟩, _, het, legal11, hcall⟩ := body_bind_legal legal10 hcall
  obtain ⟨⟨x, v12⟩, _, hdite1, legal12, hcall⟩ := body_bind_legal legal11 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o1, v13⟩, _, hty1, legal13, hcall⟩ := body_bind_legal legal12 hcall
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst4, hx4, -, -, hn4, hlt1, hrP⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Model.Native.prop) hst3 ⟨List.nodup_nil, by simp⟩
      (by rw [hn3, hn2, hn1]; omega) legal3 hh1
  obtain ⟨hst5, hx5, -, hf2, hn5, hlt2, hrD⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp]) (Γ := tele1 Model.Native.prop) (D := Lh.dec (Model.Native.v (k := 1) 0)) hst4
      ⟨by simp, by simpa using hlt1⟩ (by rw [hn4, hn3, hn2, hn1]; omega) legal4 hh2
  have hlt1_5 : pp.val < v5.next.val := Nat.lt_of_lt_of_le hlt1 hx5.nextLe
  have hnd2 : ([pp, pd] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  revert nat prop hn1 hrN hx2 hn2 hrProp B b hb hx3 hn3 hrB hx13 pp p pd d legal5 pt t v6 hh3 legal6 pe v7 hh4
    legal7 dp v8 hdp legal8 tt1 v9 htt legal9 v10 hnp legal10 et v11 het legal11 v12 hdite1 legal12 v13 hty1
    legal13 hx4 hn4 hrP hst5 hx5 hf2 hn5 hlt2 hrD hlt1_5 hnd2 hL

resume_proof verifier_dite_schemas_soundP_parts := by
  obtain ⟨hst6, hx6, -, hf3, hn6, hlt3, hrT⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp, pd]) (Γ := tele2 Model.Native.prop (Lh.dec (Model.Native.v 0)))
      (D := arrow (Model.Native.v (k := 2) 0) P.N) hst5
      ⟨hnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩
      (by rw [hn5, hn4, hn3, hn2, hn1]; omega) legal5 hh3
  have hlt1_6 : pp.val < v6.next.val := Nat.lt_of_lt_of_le hlt1_5 hx6.nextLe
  have hlt2_6 : pd.val < v6.next.val := Nat.lt_of_lt_of_le hlt2 hx6.nextLe
  have hnd3 : ([pp, pd, pt] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd2, List.nodup_singleton pt, fun a ha b hb => by
      simp at hb; subst hb; intro hEq; exact hf3 (hEq ▸ ha)⟩
  obtain ⟨hst7, hx7, -, hf4, hn7, hlt4, hrE⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp, pd, pt]) (Γ := tele3 Model.Native.prop (Lh.dec (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N))
      (D := arrow (Lh.not (Model.Native.v (k := 3) 0)) P.N) hst6
      ⟨hnd3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩
      (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal6 hh4
  have hx17 := (((hx13.trans hx4).trans hx5).trans hx6).trans hx7
  have hlt1_7 : pp.val < v7.next.val := Nat.lt_of_lt_of_le hlt1_6 hx7.nextLe
  have hlt2_7 : pd.val < v7.next.val := Nat.lt_of_lt_of_le hlt2_6 hx7.nextLe
  have hlt3_7 : pt.val < v7.next.val := Nat.lt_of_lt_of_le hlt3 hx7.nextLe
  have hrP1_7 : VRead L v7 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) p (Model.Native.v (k := 1) 0) :=
    hrP.mono ((hx5.trans hx6).trans hx7)
  obtain ⟨hst8, hx8, hn8, hrDP⟩ := v_decidableP hst7 (hL.of_vext hx17) hrP1_7 legal7 hdp
  have hlt1_8 : pp.val < v8.next.val := Nat.lt_of_lt_of_le hlt1_7 hx8.nextLe
  have hlt2_8 : pd.val < v8.next.val := Nat.lt_of_lt_of_le hlt2_7 hx8.nextLe
  have hrP2_8 : VRead L v8 S_drop g K₀ ([pp, pd]) (tele2 Model.Native.prop (Lh.dec (Model.Native.v 0))) p (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrP1_7.mono hx8) hf2 hlt2_8 (tele2 Model.Native.prop (Lh.dec (Model.Native.v 0)))
  have hrN2_8 : VRead L v8 S_drop g K₀ ([pp, pd]) (tele2 Model.Native.prop (Lh.dec (Model.Native.v 0))) nat P.N :=
    (hrN.mono ((((hx2.trans hx3).trans hx4).trans ((hx5.trans hx6).trans hx7)).trans hx8)).wkClosed (ps := [pp, pd])
      (tele2 Model.Native.prop (Lh.dec (Model.Native.v 0))) hnd2
      (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  revert hx6 hf3 hn6 hrT hnd3 hx7 hf4 hn7 hlt4 hrE hx17 hlt1_7 hlt2_7 hlt3_7 hst8 hx8 hn8 hrDP hlt1_8 hlt2_8
    hrP2_8 hrN2_8

resume_proof verifier_dite_schemas_soundP_parts := by
  obtain ⟨hst9, hx9, hn9, hrTT⟩ := v_arrowP hst8 hrP2_8 hrN2_8 legal8 htt
  have hlt1_9 : pp.val < v9.next.val := Nat.lt_of_lt_of_le hlt1_8 hx9.nextLe
  have hlt2_9 : pd.val < v9.next.val := Nat.lt_of_lt_of_le hlt2_8 hx9.nextLe
  have hlt3_9 : pt.val < v9.next.val := Nat.lt_of_lt_of_le hlt3_7 (hx8.trans hx9).nextLe
  have hrP3_9 : VRead L v9 S_drop g K₀ ([pp, pd, pt]) (tele3 Model.Native.prop (Lh.dec (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N)) p (Model.Native.v (k := 3) 0) :=
    VRead.wkVar (hrP2_8.mono hx9) hf3 hlt3_9
      (tele3 Model.Native.prop (Lh.dec (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N))
  obtain ⟨hst10, hx10, hn10, hrNP⟩ := v_notP hst9 (hL.of_vext ((hx17.trans hx8).trans hx9)) hrP3_9 legal9 hnp
  have hlt1_10 : pp.val < v10.next.val := Nat.lt_of_lt_of_le hlt1_9 hx10.nextLe
  have hlt2_10 : pd.val < v10.next.val := Nat.lt_of_lt_of_le hlt2_9 hx10.nextLe
  have hlt3_10 : pt.val < v10.next.val := Nat.lt_of_lt_of_le hlt3_9 hx10.nextLe
  have hx8_10 := (hx8.trans hx9).trans hx10
  have hrN3_10 : VRead L v10 S_drop g K₀ ([pp, pd, pt]) (tele3 Model.Native.prop (Lh.dec (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N)) nat P.N :=
    (hrN.mono ((((hx2.trans hx3).trans hx4).trans ((hx5.trans hx6).trans hx7)).trans hx8_10)).wkClosed (ps := [pp, pd, pt])
      (tele3 Model.Native.prop (Lh.dec (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N)) hnd3
      fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption
  obtain ⟨hst11, hx11, hn11, hrET⟩ := v_arrowP hst10 hrNP hrN3_10 legal10 het
  have hx8_11 := hx8_10.trans hx11
  have hx1_11 := hx17.trans hx8_11
  have hlt1_11 : pp.val < v11.next.val := Nat.lt_of_lt_of_le hlt1_7 hx8_11.nextLe
  have hlt2_11 : pd.val < v11.next.val := Nat.lt_of_lt_of_le hlt2_7 hx8_11.nextLe
  have hlt3_11 : pt.val < v11.next.val := Nat.lt_of_lt_of_le hlt3_7 hx8_11.nextLe
  have hlt4_11 : pe.val < v11.next.val := Nat.lt_of_lt_of_le hlt4 hx8_11.nextLe
  have hnd4 : ([pp, pd, pt, pe] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd3, List.nodup_singleton pe, fun a ha b hb => by
      simp at hb; subst hb; intro hEq; exact hf4 (hEq ▸ ha)⟩
  revert hx9 hn9 hrTT hrP3_9 hx10 hn10 hst11 hx11 hn11 hrET hx8_11 hx1_11 hlt1_11 hlt2_11 hlt3_11 hlt4_11 hnd4

resume_proof verifier_dite_schemas_soundP_parts := by
  let Γ1 := tele4 Model.Native.prop (Lh.dec (Model.Native.v 0))
    (arrow (Model.Native.v 0) P.N) (arrow (Lh.not (Model.Native.v 0)) P.N)
  have hrP4_11 : VRead L v11 S_drop g K₀ ([pp, pd, pt, pe]) Γ1 p (Model.Native.v (k := 4) 0) :=
    VRead.wkVar (hrP3_9.mono (hx10.trans hx11)) hf4 hlt4_11 Γ1
  have hrD4_11 : VRead L v11 S_drop g K₀ ([pp, pd, pt, pe]) Γ1 d (Model.Native.v (k := 4) 1) :=
    VRead.wkVar (VRead.wkVar (hrD.mono ((hx6.trans hx7).trans hx8_11)) hf3 hlt3_11
      (tele3 Model.Native.prop (Lh.dec (Model.Native.v 0)) (arrow (Model.Native.v 0) P.N))) hf4 hlt4_11 Γ1
  have hrT4_11 : VRead L v11 S_drop g K₀ ([pp, pd, pt, pe]) Γ1 t (Model.Native.v (k := 4) 2) :=
    VRead.wkVar (hrT.mono (hx7.trans hx8_11)) hf4 hlt4_11 Γ1
  obtain ⟨hst12, hx12, hn12, hrX⟩ := v_diteP hst11 (hst.vworld_mono hW hx1_11) (hL.of_vext hx1_11)
    hrP4_11 hrD4_11 hrT4_11 (hrE.mono hx8_11) legal11 hdite1
  have hx1_12 := hx1_11.trans hx12
  have hlt1_12 : pp.val < v12.next.val := Nat.lt_of_lt_of_le hlt1_11 hx12.nextLe
  have hlt2_12 : pd.val < v12.next.val := Nat.lt_of_lt_of_le hlt2_11 hx12.nextLe
  have hlt3_12 : pt.val < v12.next.val := Nat.lt_of_lt_of_le hlt3_11 hx12.nextLe
  have hlt4_12 : pe.val < v12.next.val := Nat.lt_of_lt_of_le hlt4_11 hx12.nextLe
  have htele1 : VTeles L v12 S_drop g K₀ ([(pp, prop), (pd, dp), (pt, tt1), (pe, et)] : List (U32 × U32)) Γ1 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hlt1_12 (hrProp.mono ((((hx3.trans hx4).trans ((hx5.trans hx6).trans hx7)).trans hx8_11).trans hx12)))
      (by simpa using hf2) hlt2_12 (hrDP.mono (((hx9.trans hx10).trans hx11).trans hx12)))
      (by simpa using hf3) hlt3_12 (hrTT.mono ((hx10.trans hx11).trans hx12)))
      (by simpa using hf4) hlt4_12 (hrET.mono hx12)
  have hrN12 : VRead L v12 S_drop g K₀ List.nil .nil nat P.N :=
    hrN.mono ((((hx2.trans hx3).trans hx4).trans ((hx5.trans hx6).trans hx7)).trans (hx8_11.trans hx12))
  revert hst12 hx12 hn12 hrX hx1_12 htele1 hrN12

resume_proof verifier_dite_schemas_soundP_parts := by
  obtain ⟨G13, hst13, hx13, hn13, hCongr⟩ := typed_listCheck (Γ := Γ1) (T := P.N)
    hst12 (hst.vworld_mono hW hx1_12) (by rfl) (by rfl) (htele1)
    (by exact hrN12.wkClosed (ps := [pp, pd, pt, pe]) Γ1 hnd4 fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption)
    (by exact hrX) legal12 hty1 rfl
  have hx1_13 := hx1_12.trans hx13
  -- Schema 2: dite intro (5 holes)
  obtain ⟨⟨⟨pp1, p1⟩, v14⟩, _, hh5, legal14, hcall⟩ := body_bind_legal legal13 hcall
  revert hst13 hx13 hn13 hCongr hx1_13 hh5 legal14 hcall

resume_proof verifier_dite_schemas_soundP_parts := by
  obtain ⟨⟨⟨pb, beta⟩, v15⟩, _, hh6, legal15, hcall⟩ := body_bind_legal legal14 hcall
  obtain ⟨⟨⟨pr, r⟩, v16⟩, _, hh7, legal16, hcall⟩ := body_bind_legal legal15 hcall
  obtain ⟨⟨⟨pt1, t1⟩, v17⟩, _, hh8, legal17, hcall⟩ := body_bind_legal legal16 hcall
  obtain ⟨⟨⟨pe1, e1⟩, v18⟩, _, hh9, legal18, hcall⟩ := body_bind_legal legal17 hcall
  obtain ⟨⟨rt, v19⟩, _, hrt, legal19, hcall⟩ := body_bind_legal legal18 hcall
  obtain ⟨⟨tt2, v20⟩, _, htt2, legal20, hcall⟩ := body_bind_legal legal19 hcall
  obtain ⟨⟨np1, v21⟩, _, hnp1, legal21, hcall⟩ := body_bind_legal legal20 hcall
  obtain ⟨⟨et1, v22⟩, _, het1, legal22, hcall⟩ := body_bind_legal legal21 hcall
  obtain ⟨⟨d1, v23⟩, _, hint1, legal23, hcall⟩ := body_bind_legal legal22 hcall
  obtain ⟨⟨x1, v24⟩, _, hdite2, legal24, hcall⟩ := body_bind_legal legal23 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o2, v25⟩, _, hty2, legal25, hcall⟩ := body_bind_legal legal24 hcall
  cases o2
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hn13' : v13.next.val = v.next.val + 4 := by
    rw [hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  have hrProp13 : VRead L v13 S_drop g K₀ List.nil .nil prop Model.Native.prop :=
    hrProp.mono (((((hx3.trans hx4).trans ((hx5.trans hx6).trans hx7)).trans hx8_11).trans hx12).trans hx13)
  have hrB13 : VRead L v13 S_drop g K₀ List.nil .nil b B.B :=
    hrB.mono ((((hx4.trans ((hx5.trans hx6).trans hx7)).trans hx8_11).trans hx12).trans hx13)
  revert hh6 legal15 hh7 legal16 hh8 legal17 hh9 legal18 hrt legal19 htt2 legal20 hnp1 legal21 het1 legal22
    hint1 legal23 hdite2 legal24 v25 hty2 legal25 hn13' hrProp13 hrB13

resume_proof verifier_dite_schemas_soundP_parts := by
  dsimp only at hh5 hh6 hh7 hh8 hh9 hrt htt2 hnp1 het1 hint1 hdite2 hty2
  obtain ⟨G25, hst25, hx13_25, hn25, hIntro⟩ := dite_schemas_introP hst13
    (hst.vworld_mono hW hx1_13) (hL.of_vext hx1_13) (hrN12.mono hx13) hrProp13 hrB13 (by omega)
    legal13 legal14 legal15 legal16 legal17 legal18 legal19 legal20 legal21 legal22 legal23 legal24
    hh5 hh6 hh7 hh8 hh9 hrt htt2 hnp1 het1 hint1 hdite2 hty2
  have hx1_25 := hx1_13.trans hx13_25
  -- Schema 3: reflects congruence (2 holes)
  obtain ⟨⟨⟨pp2, p2⟩, v26⟩, _, hh10, legal26, hcall⟩ := body_bind_legal legal25 hcall
  revert hx1_25 pp2 hh10 legal26 hst25 hn25 hIntro

finish_proof verifier_dite_schemas_soundP_parts := by
  obtain ⟨⟨⟨pb1, beta1⟩, v27⟩, _, hh11, legal27, hcall⟩ := body_bind_legal legal26 hcall
  obtain ⟨⟨x2, v28⟩, _, hrefl, legal28, hcall⟩ := body_bind_legal legal27 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o3, v29⟩, _, hty3, legal29, hcall⟩ := body_bind_legal legal28 hcall
  cases o3
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hn25' : v25.next.val = v.next.val + 9 := by rw [hn25, hn13']
  obtain ⟨hst26, hx26, -, -, hn26, hm1, hrP2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Model.Native.prop) hst25 ⟨List.nodup_nil, by simp⟩ (by omega) legal25 hh10
  obtain ⟨hst27, hx27, -, hf2'', hn27, hm2, hrBeta1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp2]) (Γ := tele1 Model.Native.prop) (D := B.B) hst26
      ⟨by simp, by simpa using hm1⟩ (by omega) legal26 hh11
  have hx1_27 := (hx1_25.trans hx26).trans hx27
  have hm1_27 : pp2.val < v27.next.val := Nat.lt_of_lt_of_le hm1 hx27.nextLe
  have hnd2'' : ([pp2, pb1] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2'', List.nodup_singleton _⟩
  have hrP2_27 := VRead.wkVar (hrP2.mono hx27) hf2'' hm2 (tele2 Model.Native.prop B.B)
  obtain ⟨hst28, hx28, hn28, hrX2⟩ := v_reflectsP hst27 (hL.of_vext hx1_27) hrBeta1 hrP2_27 legal27 hrefl
  have hx25_28 := (hx26.trans hx27).trans hx28
  have hx1_28 := hx1_25.trans hx25_28
  have hm1_28 : pp2.val < v28.next.val := Nat.lt_of_lt_of_le hm1_27 hx28.nextLe
  have hm2_28 : pb1.val < v28.next.val := Nat.lt_of_lt_of_le hm2 hx28.nextLe
  have hrProp28 := hrProp13.mono (hx13_25.trans hx25_28)
  have hrB28 := hrB13.mono (hx13_25.trans hx25_28)
  have htele3 : VTeles L v28 S_drop g K₀ ([(pp2, prop), (pb1, b)] : List (U32 × U32)) (tele2 Model.Native.prop B.B) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hm1_28 hrProp28)
      (by simpa using hf2'') hm2_28 (hrB28.wkClosed _ (List.nodup_singleton _) (by simpa using hm1_28))
  obtain ⟨G29, hst29, hx29, hn29, hReflCongr⟩ := typed_listCheck (Γ := tele2 Model.Native.prop B.B)
    (T := Model.Native.prop) hst28 (hst.vworld_mono hW hx1_28) (by rfl) (by rfl) (htele3)
    (by exact hrProp28.wkClosed _ hnd2'' fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
    (by exact hrX2) legal28 hty3 rfl
  have hx1_29 := hx1_28.trans hx29
  have hn29' : v29.next.val = v.next.val + 11 := by rw [hn29, hn28, hn27, hn26, hn25']
  -- Loop: 2 iterations (i = 0#i32 => false, i = 1#i32 => true, i = 2#i32 => exit) via `dite_schemas_loop_soundP`
  obtain ⟨s3, _, hloop, _, hfin⟩ := body_bind_legal legal29 hcall
  have hnotFailDite : ∀ vFail, s3 ≠ Sum.inl (none, vFail) := by
    intro vFail hs
    rw [hs] at hfin
    obtain ⟨fin, _⟩ := body_lift_ok hfin
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨w0, G_b, hs3Eq, hst_b, hx_b, hn_b, hLit, hRefl⟩ :=
    dite_schemas_loop_soundP hst29 (hst.vworld_mono hW hx1_29) (hL.of_vext hx1_29)
      (hrN12.mono ((hx13.trans hx13_25).trans (hx25_28.trans hx29))) (hrProp28.mono hx29) (by omega) legal29 hloop hnotFailDite
  subst hs3Eq
  obtain ⟨fin, _⟩ := body_lift_ok hfin
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  exact ⟨G_b, B, rfl, hst_b, hx1_29.trans hx_b, by rw [hn_b, hn29'], ⟨hCongr, hIntro, hReflCongr, hLit, hRefl⟩⟩

/-- Twin `Verifier.dite_schemas` yields `DiteSchC P B Lh`. Consumes 21 hole IDs. -/
theorem verifier_dite_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hnext : v.next.val + 21 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.dite_schemas v l).eval
      (Twin.Body.Kernel.native.Verifier.dite_schemas v l).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 21 ∧ DiteSchC P B Lh :=
  verifier_dite_schemas_soundP_parts hst hW hL hnext legal hcall

start_proof verifier_decides_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {rel : native.Relation} {d op : U32}
    {relE : ∀ {n}, Expr L.ζ 0 n → Expr L.ζ 0 n → Expr L.ζ 0 n} {dH opH : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hrel : ∀ {G₀ : Ghost} {v' w' ps Γ a b i aE bE q' r'}, VExt v v' → VState G₀ Δ v' →
      VRead L v' S_drop g K₀ ps Γ a aE → VRead L v' S_drop g K₀ ps Γ b bE →
      AllReplies (LegalReply pureClosures o) q' →
      (Twin.Body.Kernel.native.Verifier.relation v' rel a b).eval
        (Twin.Body.Kernel.native.Verifier.relation v' rel a b).entry q' = .ok ((i, w'), r') →
      VState G₀ Δ w' ∧ VExt v' w' ∧ w'.next = v'.next ∧ VRead L w' S_drop g K₀ ps Γ i (relE aE bE))
    (hfootD : CFootprint (maskedNatFree v S_drop) g K₀ d) (hkeptD : S_drop d = false)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hheadD : DenotesHead L d 0 dH) (hheadOp : DenotesHead L op 0 opH)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decides v l rel d op).eval
      (Twin.Body.Kernel.native.Verifier.decides v l rel d op).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 6 ∧ DecSchC P Lh relE dH opH := by
  rw [Twin.Body.Kernel.native.Verifier.decides.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨prop, v2⟩, _, hprop, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨⟨⟨py, y⟩, v3⟩, _, hh1, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨⟨⟨px, x⟩, v4⟩, _, hh2, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨⟨e, v5⟩, _, hr1, legal5, hcall⟩ := body_bind_legal legal4 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o0, v6⟩, _, hty1, legal6, hcall⟩ := body_bind_legal legal5 hcall
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrProp⟩ := v_propP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ legal1 hprop
  obtain ⟨hst3, hx3, -, -, hn3, hl1, hrY⟩ :=
    v_holeP (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst2 ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) legal2 hh1
  obtain ⟨hst4, hx4, -, hf2, hn4, hl2, hrX⟩ :=
    v_holeP (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py]) (Γ := tele1 P.N) (D := P.N) hst3 ⟨by simp, by simpa using hl1⟩ (by rw [hn3, hn2, hn1]; omega) legal3 hh2
  have hx14 := ((hx1.trans hx2).trans hx3).trans hx4
  revert nat prop py px legal4 v5 hr1 legal5 v6 hty1 legal6 hn1 hrN hx2 hn2 hrProp hx3 hn3 hl1 hrY hst4 hx4
    hf2 hn4 hl2 hrX hx14 hL hrel hfootD hkeptD hfootOp hkeptOp hheadD hheadOp

resume_proof verifier_decides_soundP_parts := by
  have hrY4 := VRead.wkVar (hrY.mono hx4) hf2 hl2 (tele2 P.N P.N)
  obtain ⟨hst5, hx5, hn5, hrE1⟩ := hrel hx14 hst4 hrY4 hrX legal4 hr1
  have hx15 := hx14.trans hx5
  have hl1_5 : py.val < v5.next.val := Nat.lt_of_lt_of_le hl1 (hx4.trans hx5).nextLe
  have hl2_5 : px.val < v5.next.val := Nat.lt_of_lt_of_le hl2 hx5.nextLe
  have hnd2 : ([py, px] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  have hrN5 := hrN.mono (((hx2.trans hx3).trans hx4).trans hx5)
  have htele1 : VTeles L v5 S_drop g K₀ ([(py, nat), (px, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hl1_5 hrN5)
      (by simpa using hf2) hl2_5 (hrN5.wkClosed _ (List.nodup_singleton _) (by simpa using hl1_5))
  have hrProp2 : VRead L v5 S_drop g K₀ ([py, px]) (tele2 P.N P.N) prop Model.Native.prop :=
    (hrProp.mono ((hx3.trans hx4).trans hx5)).wkClosed _ hnd2
      (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  obtain ⟨G6, hst6, hx6, hn6, hPropType⟩ := typed_listCheck (Γ := tele2 P.N P.N) (T := Model.Native.prop)
    hst5 (hst.vworld_mono hW hx15) (by rfl) (by rfl) (htele1) (by exact hrProp2) (by exact hrE1) legal5 hty1 rfl
  have hx16 := hx15.trans hx6
  revert hn5 hx15 hrN5 hst6 hx6 hn6 hPropType hx16

resume_proof verifier_decides_soundP_parts := by
  have hn6' : v6.next.val = v.next.val + 2 := by rw [hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2: unfold (2 holes)
  obtain ⟨⟨⟨py1, y1⟩, v7⟩, _, hh3, legal7, hcall⟩ := body_bind_legal legal6 hcall
  obtain ⟨⟨⟨px1, x1⟩, v8⟩, _, hh4, legal8, hcall⟩ := body_bind_legal legal7 hcall
  obtain ⟨⟨prop_yx, v9⟩, _, hr2, legal9, hcall⟩ := body_bind_legal legal8 hcall
  obtain ⟨⟨dyx, v10⟩, _, hdyx, legal10, hcall⟩ := body_bind_legal legal9 hcall
  obtain ⟨⟨b, v11⟩, _, hb, legal11, hcall⟩ := body_bind_legal legal10 hcall
  obtain ⟨⟨r, v12⟩, _, hrd, legal12, hcall⟩ := body_bind_legal legal11 hcall
  obtain ⟨⟨rhs, v13⟩, _, hint, legal13, hcall⟩ := body_bind_legal legal12 hcall
  obtain ⟨⟨ty, v14⟩, _, hdec, legal14, hcall⟩ := body_bind_legal legal13 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o1, v15⟩, _, hholds, legal15, hcall⟩ := body_bind_legal legal14 hcall
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst7, hx7, -, -, hn7, hm1, hrY1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst6 ⟨List.nodup_nil, by simp⟩ (by omega) legal6 hh3
  obtain ⟨hst8, hx8, -, hf2', hn8, hm2, hrX1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py1]) (Γ := tele1 P.N) (D := P.N) hst7 ⟨by simp, by simpa using hm1⟩ (by omega) legal7 hh4
  have hx18 := (hx16.trans hx7).trans hx8
  have hrY1_8 := VRead.wkVar (hrY1.mono hx8) hf2' hm2 (tele2 P.N P.N)
  obtain ⟨hst9, hx9, hn9, hrPropYX⟩ := hrel hx18 hst8 hrY1_8 hrX1 legal8 hr2
  have hx19 := hx18.trans hx9
  obtain ⟨hst10, hx10, hn10, hrDyx⟩ :=
    v_app2P hst9 (cfootprint_of_vext hfootD hx19) hkeptD hheadD (hrY1_8.mono hx9) (hrX1.mono hx9) legal9 hdyx
  have hx1_10 := hx19.trans hx10
  obtain ⟨hst11, hx11, hn11, hrB⟩ :=
    v_app2P hst10 (cfootprint_of_vext hfootOp hx1_10) hkeptOp hheadOp
      (hrY1_8.mono (hx9.trans hx10)) (hrX1.mono (hx9.trans hx10)) legal10 hb
  have hx1_11 := hx1_10.trans hx11
  obtain ⟨hst12, hx12, hn12, hrR⟩ :=
    v_reflects_decideP hst11 (hL.of_vext hx1_11) (hrPropYX.mono (hx10.trans hx11)) (hrDyx.mono hx11) legal11 hrd
  have hx1_12 := hx1_11.trans hx12
  revert hn6' py1 px1 legal12 hint legal13 v14 hdec legal14 v15 hholds legal15 hx7 hn7 hm1 hx8 hf2' hn8 hm2
    hx18 hx9 hn9 hrPropYX hx19 hx10 hn10 hrDyx hx11 hn11 hrB hst12 hx12 hn12 hrR hx1_12

resume_proof verifier_decides_soundP_parts := by
  obtain ⟨hst13, hx13, hn13, hrRhs⟩ :=
    v_introP hst12 (hL.of_vext hx1_12) (hrPropYX.mono ((hx10.trans hx11).trans hx12)) (hrB.mono hx12) hrR legal12 hint
  have hx1_13 := hx1_12.trans hx13
  obtain ⟨hst14, hx14, hn14, hrTy⟩ :=
    v_decidableP hst13 (hL.of_vext hx1_13) (hrPropYX.mono (((hx10.trans hx11).trans hx12).trans hx13)) legal13 hdec
  have hx8_14 := ((((hx9.trans hx10).trans hx11).trans hx12).trans hx13).trans hx14
  have hx1_14 := hx18.trans hx8_14
  have hm1_14 : py1.val < v14.next.val := Nat.lt_of_lt_of_le hm1 (hx8.trans hx8_14).nextLe
  have hm2_14 : px1.val < v14.next.val := Nat.lt_of_lt_of_le hm2 hx8_14.nextLe
  have hrN14 := hrN5.mono ((((hx6.trans hx7).trans hx8).trans hx8_14))
  have htele2 : VTeles L v14 S_drop g K₀ ([(py1, nat), (px1, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hm1_14 hrN14)
      (by simpa using hf2') hm2_14 (hrN14.wkClosed _ (List.nodup_singleton _) (by simpa using hm1_14))
  obtain ⟨G15, hst15, hx15, hn15, hUnfold⟩ := holds_listCheck (Γ := tele2 P.N P.N)
    hst14 (hst.vworld_mono hW hx1_14) (by rfl) (by rfl) (htele2) (by exact hrTy)
    (by exact hrDyx.mono (((hx11.trans hx12).trans hx13).trans hx14)) (by exact hrRhs.mono hx14) legal14 hholds rfl
  revert hn13 hn14 hx1_14 hrN14 hst15 hx15 hn15 hUnfold

finish_proof verifier_decides_soundP_parts := by
  have hx1_15 := hx1_14.trans hx15
  have hn15' : v15.next.val = v.next.val + 4 := by
    rw [hn15, hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6']
  -- Check 3: reflects (2 holes)
  obtain ⟨⟨⟨py2, y2⟩, v16⟩, _, hh5, legal16, hcall⟩ := body_bind_legal legal15 hcall
  obtain ⟨⟨⟨px2, x2⟩, v17⟩, _, hh6, legal17, hcall⟩ := body_bind_legal legal16 hcall
  obtain ⟨⟨prop_yx1, v18⟩, _, hr3, legal18, hcall⟩ := body_bind_legal legal17 hcall
  obtain ⟨⟨dyx1, v19⟩, _, hdyx1, legal19, hcall⟩ := body_bind_legal legal18 hcall
  obtain ⟨⟨b1, v20⟩, _, hb1, legal20, hcall⟩ := body_bind_legal legal19 hcall
  obtain ⟨⟨r1, v21⟩, _, hrd1, legal21, hcall⟩ := body_bind_legal legal20 hcall
  obtain ⟨⟨ty1, v22⟩, _, hrefl1, legal22, hcall⟩ := body_bind_legal legal21 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨hst16, hx16, -, -, hn16, hk1, hrY2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst15 ⟨List.nodup_nil, by simp⟩ (by omega) legal15 hh5
  obtain ⟨hst17, hx17, -, hf2'', hn17, hk2, hrX2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py2]) (Γ := tele1 P.N) (D := P.N) hst16 ⟨by simp, by simpa using hk1⟩ (by omega) legal16 hh6
  have hx1_17 := (hx1_15.trans hx16).trans hx17
  have hrY2_17 := VRead.wkVar (hrY2.mono hx17) hf2'' hk2 (tele2 P.N P.N)
  obtain ⟨hst18, hx18, hn18, hrPropYX1⟩ := hrel hx1_17 hst17 hrY2_17 hrX2 legal17 hr3
  have hx1_18 := hx1_17.trans hx18
  obtain ⟨hst19, hx19, hn19, hrDyx1⟩ :=
    v_app2P hst18 (cfootprint_of_vext hfootD hx1_18) hkeptD hheadD (hrY2_17.mono hx18) (hrX2.mono hx18) legal18 hdyx1
  have hx1_19 := hx1_18.trans hx19
  obtain ⟨hst20, hx20, hn20, hrB1⟩ :=
    v_app2P hst19 (cfootprint_of_vext hfootOp hx1_19) hkeptOp hheadOp
      (hrY2_17.mono (hx18.trans hx19)) (hrX2.mono (hx18.trans hx19)) legal19 hb1
  have hx1_20 := hx1_19.trans hx20
  obtain ⟨hst21, hx21, hn21, hrR1⟩ :=
    v_reflects_decideP hst20 (hL.of_vext hx1_20) (hrPropYX1.mono (hx19.trans hx20)) (hrDyx1.mono hx20) legal20 hrd1
  have hx1_21 := hx1_20.trans hx21
  obtain ⟨hst22, hx22, hn22, hrTy1⟩ :=
    v_reflectsP hst21 (hL.of_vext hx1_21) (hrB1.mono hx21) (hrPropYX1.mono ((hx19.trans hx20).trans hx21)) legal21 hrefl1
  have hx17_22 := (((hx18.trans hx19).trans hx20).trans hx21).trans hx22
  have hx1_22 := hx1_17.trans hx17_22
  have hk1_22 : py2.val < v22.next.val := Nat.lt_of_lt_of_le hk1 (hx17.trans hx17_22).nextLe
  have hk2_22 : px2.val < v22.next.val := Nat.lt_of_lt_of_le hk2 hx17_22.nextLe
  have hrN22 := hrN14.mono (((hx15.trans hx16).trans hx17).trans hx17_22)
  have htele3 : VTeles L v22 S_drop g K₀ ([(py2, nat), (px2, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hk1_22 hrN22)
      (by simpa using hf2'') hk2_22 (hrN22.wkClosed _ (List.nodup_singleton _) (by simpa using hk1_22))
  obtain ⟨G23, hst23, hx23, hn23, hRefl⟩ := typed_listCheck (Γ := tele2 P.N P.N)
    hst22 (hst.vworld_mono hW hx1_22) (by rfl) (by rfl) (htele3) (by exact hrTy1) (by exact hrR1.mono hx22) legal22 hcall rfl
  exact ⟨G23, hst23, hx1_22.trans hx23,
    by rw [hn23, hn22, hn21, hn20, hn19, hn18, hn17, hn16, hn15'],
    ⟨hPropType, hUnfold, hRefl⟩⟩

/-- Twin `Verifier.decides` yields `DecSchC P Lh relE dH opH`. Consumes 6 hole IDs. -/
theorem verifier_decides_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {rel : native.Relation} {d op : U32}
    {relE : ∀ {n}, Expr L.ζ 0 n → Expr L.ζ 0 n → Expr L.ζ 0 n} {dH opH : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hrel : ∀ {G₀ : Ghost} {v' w' ps Γ a b i aE bE q' r'}, VExt v v' → VState G₀ Δ v' →
      VRead L v' S_drop g K₀ ps Γ a aE → VRead L v' S_drop g K₀ ps Γ b bE →
      AllReplies (LegalReply pureClosures o) q' →
      (Twin.Body.Kernel.native.Verifier.relation v' rel a b).eval
        (Twin.Body.Kernel.native.Verifier.relation v' rel a b).entry q' = .ok ((i, w'), r') →
      VState G₀ Δ w' ∧ VExt v' w' ∧ w'.next = v'.next ∧ VRead L w' S_drop g K₀ ps Γ i (relE aE bE))
    (hfootD : CFootprint (maskedNatFree v S_drop) g K₀ d) (hkeptD : S_drop d = false)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hheadD : DenotesHead L d 0 dH) (hheadOp : DenotesHead L op 0 opH)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decides v l rel d op).eval
      (Twin.Body.Kernel.native.Verifier.decides v l rel d op).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 6 ∧ DecSchC P Lh relE dH opH :=
  verifier_decides_soundP_parts hst hW hL hrel hfootD hkeptD hfootOp hkeptOp hheadD hheadOp hnext legal hcall

private theorem decides_bool_stepP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {B : Bools L.E}
    {l : native.Logic} {Lh : LogicHeads L.E}
    {eq decEqBool prop b1 : U32} {eqH decH : Expr L.ζ 0 0} {u bv : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P (some B))
    (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hfootEq : CFootprint (maskedNatFree v S_drop) g K₀ eq) (hkeptEq : S_drop eq = false)
    (hfootDec : CFootprint (maskedNatFree v S_drop) g K₀ decEqBool) (hkeptDec : S_drop decEqBool = false)
    (hheadEq : DenotesHead L eq 1 eqH) (hheadDec : DenotesHead L decEqBool 0 decH)
    (hrProp : VRead L v S_drop g K₀ List.nil .nil prop Model.Native.prop)
    (hrB : VRead L v S_drop g K₀ List.nil .nil b1 B.bool)
    (legal : AllReplies (LegalReply pureClosures o) q) :
    ∀ {v1 val0 v2 val1 v3 val2 v4 p v5 v6 d v7 r v8 rhs v9 ty v10 v11 ty1 v12}
      {q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11},
      (Twin.Body.Kernel.native.Verifier.bool_lit v u).eval
        (Twin.Body.Kernel.native.Verifier.bool_lit v u).entry q = .ok ((some val0, v1), q1) →
      (Twin.Body.Kernel.native.Verifier.bool_lit v1 bv).eval
        (Twin.Body.Kernel.native.Verifier.bool_lit v1 bv).entry q1 = .ok ((some val1, v2), q2) →
      (Twin.Body.Kernel.native.Verifier.bool_lit v2 (decide (u = bv))).eval
        (Twin.Body.Kernel.native.Verifier.bool_lit v2 (decide (u = bv))).entry q2 = .ok ((some val2, v3), q3) →
      (Twin.Body.Kernel.native.Verifier.eq v3 eq b1 val0 val1).eval
        (Twin.Body.Kernel.native.Verifier.eq v3 eq b1 val0 val1).entry q3 = .ok ((p, v4), q4) →
      (Twin.Body.Kernel.native.Verifier.typed v4 (Array.to_slice (Std.Array.empty (U32 × U32))) prop p).eval
        (Twin.Body.Kernel.native.Verifier.typed v4 (Array.to_slice (Std.Array.empty (U32 × U32))) prop p).entry q4 =
        .ok ((some (), v5), q5) →
      (Twin.Body.Kernel.native.Verifier.app2 v5 decEqBool val0 val1).eval
        (Twin.Body.Kernel.native.Verifier.app2 v5 decEqBool val0 val1).entry q5 = .ok ((d, v6), q6) →
      (Twin.Body.Kernel.native.Verifier.reflects_decide v6 l p d).eval
        (Twin.Body.Kernel.native.Verifier.reflects_decide v6 l p d).entry q6 = .ok ((r, v7), q7) →
      (Twin.Body.Kernel.native.Verifier.intro v7 l p val2 r).eval
        (Twin.Body.Kernel.native.Verifier.intro v7 l p val2 r).entry q7 = .ok ((rhs, v8), q8) →
      (Twin.Body.Kernel.native.Verifier.decidable v8 l p).eval
        (Twin.Body.Kernel.native.Verifier.decidable v8 l p).entry q8 = .ok ((ty, v9), q9) →
      (Twin.Body.Kernel.native.Verifier.holds v9 (Array.to_slice (Std.Array.empty (U32 × U32))) ty d rhs).eval
        (Twin.Body.Kernel.native.Verifier.holds v9 (Array.to_slice (Std.Array.empty (U32 × U32))) ty d rhs).entry q9 =
        .ok ((some (), v10), q10) →
      (Twin.Body.Kernel.native.Verifier.reflects v10 l val2 p).eval
        (Twin.Body.Kernel.native.Verifier.reflects v10 l val2 p).entry q10 = .ok ((ty1, v11), q11) →
      (Twin.Body.Kernel.native.Verifier.typed v11 (Array.to_slice (Std.Array.empty (U32 × U32))) ty1 r).eval
        (Twin.Body.Kernel.native.Verifier.typed v11 (Array.to_slice (Std.Array.empty (U32 × U32))) ty1 r).entry q11 =
        .ok ((some (), v12), rest) →
      v12 = w →
      ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next = v.next ∧
        ClosedCheck L.E tele0 Model.Native.prop (ap eqH ([B.bool, B.lit u, B.lit bv]))
          (ap eqH ([B.bool, B.lit u, B.lit bv])) ∧
        ClosedCheck L.E tele0 (Lh.dec (ap eqH ([B.bool, B.lit u, B.lit bv])))
          (ap₂ decH (B.lit u) (B.lit bv))
          (Lh.introApp (ap eqH ([B.bool, B.lit u, B.lit bv])) (B.lit (u == bv))
            (Lh.reflDecApp (ap eqH ([B.bool, B.lit u, B.lit bv])) (ap₂ decH (B.lit u) (B.lit bv)))) ∧
        ClosedCheck L.E tele0 (Lh.reflApp (B.lit (u == bv)) (ap eqH ([B.bool, B.lit u, B.lit bv])))
          (Lh.reflDecApp (ap eqH ([B.bool, B.lit u, B.lit bv])) (ap₂ decH (B.lit u) (B.lit bv)))
          (Lh.reflDecApp (ap eqH ([B.bool, B.lit u, B.lit bv])) (ap₂ decH (B.lit u) (B.lit bv))) := by
  intro v1 val0 v2 val1 v3 val2 v4 p v5 v6 d v7 r v8 rhs v9 ty v10 v11 ty1 v12
    q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hweq
  subst hweq
  obtain ⟨_, c1⟩ := body_prefix _ _ h1; have l1 := allReplies_suffix (c1 ▸ legal)
  obtain ⟨_, c2⟩ := body_prefix _ _ h2; have l2 := allReplies_suffix (c2 ▸ l1)
  obtain ⟨_, c3⟩ := body_prefix _ _ h3; have l3 := allReplies_suffix (c3 ▸ l2)
  obtain ⟨_, c4⟩ := body_prefix _ _ h4; have l4 := allReplies_suffix (c4 ▸ l3)
  obtain ⟨_, c5⟩ := body_prefix _ _ h5; have l5 := allReplies_suffix (c5 ▸ l4)
  obtain ⟨_, c6⟩ := body_prefix _ _ h6; have l6 := allReplies_suffix (c6 ▸ l5)
  obtain ⟨_, c7⟩ := body_prefix _ _ h7; have l7 := allReplies_suffix (c7 ▸ l6)
  obtain ⟨_, c8⟩ := body_prefix _ _ h8; have l8 := allReplies_suffix (c8 ▸ l7)
  obtain ⟨_, c9⟩ := body_prefix _ _ h9; have l9 := allReplies_suffix (c9 ▸ l8)
  obtain ⟨_, c10⟩ := body_prefix _ _ h10; have l10 := allReplies_suffix (c10 ▸ l9)
  obtain ⟨_, c11⟩ := body_prefix _ _ h11; have l11 := allReplies_suffix (c11 ▸ l10)
  obtain ⟨_, hB1, hst1, hx1, hn1, hrV0⟩ := v_bool_litP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal h1
  cases Option.some.inj hB1
  obtain ⟨_, hB2, hst2, hx2, hn2, hrV1⟩ := v_bool_litP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 h2
  cases Option.some.inj hB2
  obtain ⟨_, hB3, hst3, hx3, hn3, hrV2⟩ := v_bool_litP (ps := List.nil) (Γ := .nil) hst2 (hst.vworld_mono hW (hx1.trans hx2)) ⟨List.nodup_nil, by simp⟩ l2 h3
  cases Option.some.inj hB3
  have hx13 := (hx1.trans hx2).trans hx3
  have hdecEq : decide (u = bv) = (u == bv) := by cases u <;> cases bv <;> rfl
  rw [hdecEq] at hrV2
  obtain ⟨hst4, hx4, hn4, hrP⟩ := v_eqP hst3 (hst.vworld_mono hW hx13)
    (cfootprint_of_vext hfootEq hx13) hkeptEq hheadEq (hrB.mono hx13) (hrV0.mono (hx2.trans hx3)) (hrV1.mono hx3) l3 h4
  have hx14 := hx13.trans hx4
  have hweq0 : Model.Native.w (n := 0) eqH = eqH := by simp [Model.Native.w, Expr.wkClosed]
  have hdec0 : Model.Native.w (n := 0) decH = decH := by simp [Model.Native.w, Expr.wkClosed]
  have hlit0 : ∀ x : Bool, B.BL (n := 0) x = B.lit x := fun x => by simp [Bools.BL, Model.Native.w, Expr.wkClosed]
  rw [hweq0, hlit0 u, hlit0 bv] at hrP
  obtain ⟨G5, hst5, hx5, hn5, hPropTy⟩ := typed_closedCheckP (Γ := tele0) (T := Model.Native.prop)
    hst4 (hst.vworld_mono hW hx14) (by exact VTeles.nil) (by exact hrProp.mono hx14) (by exact hrP) l4 h5
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrD⟩ := v_app2P hst5 (cfootprint_of_vext hfootDec hx15) hkeptDec hheadDec
    (hrV0.mono (((hx2.trans hx3).trans hx4).trans hx5)) (hrV1.mono ((hx3.trans hx4).trans hx5)) l5 h6
  rw [hdec0, hlit0 u, hlit0 bv] at hrD
  have hx16 := hx15.trans hx6
  obtain ⟨hst7, hx7, hn7, hrR⟩ := v_reflects_decideP hst6 (hL.of_vext hx16) (hrP.mono (hx5.trans hx6)) hrD l6 h7
  have hx17 := hx16.trans hx7
  have hrV2_7 : VRead L v7 S_drop g K₀ List.nil .nil val2 (B.lit (u == bv)) := by
    rw [← hlit0 (u == bv)]; exact hrV2.mono (((hx4.trans hx5).trans hx6).trans hx7)
  obtain ⟨hst8, hx8, hn8, hrRhs⟩ := v_introP hst7 (hL.of_vext hx17) (hrP.mono ((hx5.trans hx6).trans hx7)) hrV2_7 hrR l7 h8
  have hx18 := hx17.trans hx8
  obtain ⟨hst9, hx9, hn9, hrTy⟩ := v_decidableP hst8 (hL.of_vext hx18) (hrP.mono (((hx5.trans hx6).trans hx7).trans hx8)) l8 h9
  have hx19 := hx18.trans hx9
  obtain ⟨G10, hst10, hx10, hn10, hUnf⟩ := holds_closedCheckP (Γ := tele0) hst9 (hst.vworld_mono hW hx19)
    (by exact VTeles.nil) (by exact hrTy) (by exact hrD.mono ((hx7.trans hx8).trans hx9)) (by exact hrRhs.mono hx9) l9 h10
  have hx1_10 := hx19.trans hx10
  obtain ⟨hst11, hx11, hn11, hrTy1⟩ := v_reflectsP hst10 (hL.of_vext hx1_10)
    (hrV2_7.mono ((hx8.trans hx9).trans hx10))
    (hrP.mono (((((hx5.trans hx6).trans hx7).trans hx8).trans hx9).trans hx10)) l10 h11
  have hx1_11 := hx1_10.trans hx11
  obtain ⟨G12, hst12, hx12, hn12, hRefl⟩ := typed_closedCheckP (Γ := tele0) hst11 (hst.vworld_mono hW hx1_11)
    (by exact VTeles.nil) (by exact hrTy1) (by exact hrR.mono (((hx8.trans hx9).trans hx10).trans hx11)) l11 h12
  exact ⟨G12, hst12, hx1_11.trans hx12,
    by rw [hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1],
    hPropTy, hUnf, hRefl⟩

start_proof verifier_decides_bool_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {eq decEqBool : U32} {eqH decH : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hfootEq : CFootprint (maskedNatFree v S_drop) g K₀ eq) (hkeptEq : S_drop eq = false)
    (hfootDec : CFootprint (maskedNatFree v S_drop) g K₀ decEqBool) (hkeptDec : S_drop decEqBool = false)
    (hheadEq : DenotesHead L eq 1 eqH) (hheadDec : DenotesHead L decEqBool 0 decH)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decides_bool v l eq decEqBool).eval
      (Twin.Body.Kernel.native.Verifier.decides_bool v l eq decEqBool).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next = v.next ∧ DecBoolSchC B Lh eqH decH := by
  rw [Twin.Body.Kernel.native.Verifier.decides_bool.eq_body] at hcall
  obtain ⟨⟨prop, v1⟩, _, hprop, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨o0, hbt, hcall⟩ := body_bind_lift_ok hcall
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rename_i bty
  obtain ⟨hst1, hx1, hn1, hrProp⟩ := v_propP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hprop
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨B, ff, tt, hBl, -, hBM⟩ := v_bool_type hW1 hbt
  subst hBl
  obtain ⟨⟨b1, v2⟩, _, hb, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨hst2, hx2, hn2, hrB⟩ :=
    v_cP (ps := List.nil) (Γ := .nil) hst1 ⟨List.nodup_nil, by simp⟩ hBM.footBool hBM.keptBool hBM.bool legal1 hb
  have hx12 := hx1.trans hx2
  obtain ⟨s, _, hloop, _, hfin⟩ := body_bind_legal legal2 hcall
  -- Prove the 4-iteration + 2-iteration loop invariant via Body.mutual_local_run
  have htail : ∀ {vt wt : native.Verifier} {Gt : Ghost} {qt rt : Cursor pureSignature}
      (_ : VState Gt Δ vt) (_ : VExt v2 vt)
      (_ : AllReplies (LegalReply pureClosures o) qt)
      (_ : (Twin.Body.Kernel.native.Verifier.decides_bool_loop0_loop0 vt b1 0#i32).eval
        (Twin.Body.Kernel.native.Verifier.decides_bool_loop0_loop0 vt b1 0#i32).entry qt = .ok (s, rt)),
      (∀ p, s ≠ Sum.inl (some (), p)) ∧
      (s = Sum.inr wt → ∃ G', VState G' Δ wt ∧ VExt vt wt ∧ wt.next = vt.next ∧
        ∀ bv : Bool, ClosedCheck L.E tele0 B.bool (B.lit bv) (B.lit bv)) := by
    intro vt wt Gt qt rt hstT hxT lT hcallT
    rw [Twin.Body.Kernel.native.Verifier.decides_bool_loop0_loop0.eq_body] at hcallT
    obtain ⟨calls0, hcalls0, h0⟩ := Body.mutual_local_run _ hcallT
    dsimp only at h0
    rw [dite_eq_left (by decide : 0#i32 < 2#i32)] at h0
    obtain ⟨⟨ob0, u1⟩, _, hb0, lu1, h0⟩ := mbody_bind_legal lT h0
    rw [show decide (0#i32 = 1#i32) = false by decide] at hb0
    cases ob0 with
    | none =>
      obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok h0
      have hEq := Result.ok_injective f0
      exact ⟨(fun p hp => by rw [hp] at hEq; cases Sum.inl.inj hEq), (fun h => by rw [h] at hEq; cases hEq)⟩
    | some val0 =>
    obtain ⟨s0, hs0, h0⟩ := mbody_bind_lift_ok h0; simp only [lift] at hs0; cases Result.ok_injective hs0
    obtain ⟨⟨ot0, u2⟩, _, ht0, lu2, h0⟩ := mbody_bind_legal lu1 h0
    cases ot0 with
    | none =>
      obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok h0
      have hEq := Result.ok_injective f0
      exact ⟨(fun p hp => by rw [hp] at hEq; cases Sum.inl.inj hEq), (fun h => by rw [h] at hEq; cases hEq)⟩
    | some _ =>
    obtain ⟨i1, hi1, h0⟩ := mbody_bind_lift_ok h0
    have hi1Eq : i1 = 1#i32 := (by simpa [lift] using (Result.ok_injective hi1).symm : i1 = I32.wrapping_add 0#i32 1#i32).trans (by decide)
    subst hi1Eq
    have h1_raw := hcalls0 () _ _ _ _ (MBody.evalWith_call_ok h0)
    obtain ⟨calls1, hcalls1, h1⟩ := Body.mutual_local_run _ h1_raw
    dsimp only at h1
    rw [dite_eq_left (by decide : 1#i32 < 2#i32)] at h1
    obtain ⟨⟨ob1, u3⟩, _, hb1, lu3, h1⟩ := mbody_bind_legal lu2 h1
    rw [show decide (1#i32 = 1#i32) = true by decide] at hb1
    cases ob1 with
    | none =>
      obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok h1
      have hEq := Result.ok_injective f0
      exact ⟨(fun p hp => by rw [hp] at hEq; cases Sum.inl.inj hEq), (fun h => by rw [h] at hEq; cases hEq)⟩
    | some val1 =>
    obtain ⟨s1, hs1, h1⟩ := mbody_bind_lift_ok h1; simp only [lift] at hs1; cases Result.ok_injective hs1
    obtain ⟨⟨ot1, u4⟩, _, ht1, -, h1⟩ := mbody_bind_legal lu3 h1
    cases ot1 with
    | none =>
      obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok h1
      have hEq := Result.ok_injective f0
      exact ⟨(fun p hp => by rw [hp] at hEq; cases Sum.inl.inj hEq), (fun h => by rw [h] at hEq; cases hEq)⟩
    | some _ =>
    obtain ⟨i2, hi2, h1⟩ := mbody_bind_lift_ok h1
    have hi2Eq : i2 = 2#i32 := (by simpa [lift] using (Result.ok_injective hi2).symm : i2 = I32.wrapping_add 1#i32 1#i32).trans (by decide)
    subst hi2Eq
    have h2_raw := hcalls1 () _ _ _ _ (MBody.evalWith_call_ok h1)
    obtain ⟨_, _, h2⟩ := Body.mutual_local_run _ h2_raw
    dsimp only at h2
    rw [dite_eq_right (by decide : ¬ (2#i32 < 2#i32))] at h2
    obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok h2
    have hEq := Result.ok_injective f0
    refine ⟨(fun p hp => by rw [hp] at hEq; cases hEq), fun h => ?_⟩
    rw [h] at hEq; cases Sum.inr.inj hEq
    have hW_T := hst.vworld_mono hW (hx12.trans hxT)
    obtain ⟨_, hBF, hstU1, hxU1, hnU1, hrF⟩ :=
      v_bool_litP (ps := List.nil) (Γ := .nil) hstT hW_T ⟨List.nodup_nil, by simp⟩ lT hb0
    cases Option.some.inj hBF
    have hlit0 : ∀ x : Bool, B.BL (n := 0) x = B.lit x := fun x => by simp [Bools.BL, Model.Native.w, Expr.wkClosed]
    rw [hlit0 false] at hrF
    obtain ⟨GU2, hstU2, hxU2, hnU2, hCheckF⟩ := typed_closedCheckP (Γ := tele0) (T := B.bool)
      hstU1 (hstT.vworld_mono hW_T hxU1) (by exact VTeles.nil) (by exact hrB.mono (hxT.trans hxU1)) (by exact hrF) lu1 ht0
    obtain ⟨_, hBT, hstU3, hxU3, hnU3, hrT⟩ :=
      v_bool_litP (ps := List.nil) (Γ := .nil) hstU2 (hstT.vworld_mono hW_T (hxU1.trans hxU2)) ⟨List.nodup_nil, by simp⟩ lu2 hb1
    cases Option.some.inj hBT
    rw [hlit0 true] at hrT
    obtain ⟨GU4, hstU4, hxU4, hnU4, hCheckT⟩ := typed_closedCheckP (Γ := tele0) (T := B.bool)
      hstU3 (hstT.vworld_mono hW_T ((hxU1.trans hxU2).trans hxU3)) (by exact VTeles.nil)
      (by exact hrB.mono (((hxT.trans hxU1).trans hxU2).trans hxU3)) (by exact hrT) lu3 ht1
    exact ⟨GU4, hstU4, ((hxU1.trans hxU2).trans hxU3).trans hxU4, by rw [hnU4, hnU3, hnU2, hnU1],
      fun bv => by cases bv; exact hCheckF; exact hCheckT⟩
  -- Unroll one step of decides_bool_loop0
  revert prop v1 hn1 hrProp B b1 v2 legal2 hst2 hx2 hn2 hrB hx12 s hloop hfin htail hL hfootEq hkeptEq
    hfootDec hkeptDec hheadEq hheadDec

resume_proof verifier_decides_bool_soundP_parts := by
  have hstepLoop : ∀ {vi : native.Verifier} {Gi : Ghost} {qi ri : Cursor pureSignature} {i : I32} {u bv : Bool}
      (_ : i < 4#i32) (_ : decide (i >= 2#i32) = u) (_ : ∀ i1, i % 2#i32 = Result.ok i1 → decide (i1 = 1#i32) = bv)
      (_ : VState Gi Δ vi) (_ : VExt v2 vi)
      (_ : AllReplies (LegalReply pureClosures o) qi)
      (_ : (Twin.Body.Kernel.native.Verifier.decides_bool_loop0 vi l eq decEqBool prop bty b1 i
          v1.en.packed v1.en.extra v1.en.decl_meta v1.en.env v1.en.context).eval
        (Twin.Body.Kernel.native.Verifier.decides_bool_loop0 vi l eq decEqBool prop bty b1 i
          v1.en.packed v1.en.extra v1.en.decl_meta v1.en.env v1.en.context).entry qi = .ok (s, ri)),
      (∃ (G' : Ghost) (vj : native.Verifier) (qj : Cursor pureSignature),
        VState G' Δ vj ∧ VExt vi vj ∧ vj.next = vi.next ∧
        AllReplies (LegalReply pureClosures o) qj ∧
        (ClosedCheck L.E tele0 Model.Native.prop (ap eqH ([B.bool, B.lit u, B.lit bv]))
           (ap eqH ([B.bool, B.lit u, B.lit bv])) ∧
         ClosedCheck L.E tele0 (Lh.dec (ap eqH ([B.bool, B.lit u, B.lit bv])))
           (ap₂ decH (B.lit u) (B.lit bv))
           (Lh.introApp (ap eqH ([B.bool, B.lit u, B.lit bv])) (B.lit (u == bv))
             (Lh.reflDecApp (ap eqH ([B.bool, B.lit u, B.lit bv])) (ap₂ decH (B.lit u) (B.lit bv)))) ∧
         ClosedCheck L.E tele0 (Lh.reflApp (B.lit (u == bv)) (ap eqH ([B.bool, B.lit u, B.lit bv])))
           (Lh.reflDecApp (ap eqH ([B.bool, B.lit u, B.lit bv])) (ap₂ decH (B.lit u) (B.lit bv)))
           (Lh.reflDecApp (ap eqH ([B.bool, B.lit u, B.lit bv])) (ap₂ decH (B.lit u) (B.lit bv)))) ∧
        (Twin.Body.Kernel.native.Verifier.decides_bool_loop0 vj l eq decEqBool prop bty b1
            (I32.wrapping_add i 1#i32) v1.en.packed v1.en.extra v1.en.decl_meta v1.en.env v1.en.context).eval
          (Twin.Body.Kernel.native.Verifier.decides_bool_loop0 vj l eq decEqBool prop bty b1
            (I32.wrapping_add i 1#i32) v1.en.packed v1.en.extra v1.en.decl_meta v1.en.env v1.en.context).entry qj =
          .ok (s, ri)) ∨
      (∃ vFail, s = Sum.inl (none, vFail)) := by
    intro vi Gi qi ri i u bv hi hu hbv hstI hxI lI hcallI
    rw [Twin.Body.Kernel.native.Verifier.decides_bool_loop0.eq_body] at hcallI
    obtain ⟨calls, hcalls, hstep⟩ := Body.mutual_local_run _ hcallI
    dsimp only at hstep
    rw [dite_eq_left hi] at hstep
    obtain ⟨i1, hi1, hstep⟩ := mbody_bind_lift_ok hstep
    obtain ⟨⟨ob0, a1⟩, _, hb0, la1, hstep⟩ := mbody_bind_legal lI hstep
    obtain ⟨s3, mid3, hs3, hcont⟩ := MBody.evalWith_bind_ok hstep
    cases ob0 with
    | none =>
      obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hs3
      have hEq : s3 = Sum.inl (none, a1) := (Result.ok_injective f0).symm
      subst hEq
      obtain ⟨f1, _⟩ := MBody.evalWith_lift_ok hcont
      exact .inr ⟨a1, (Result.ok_injective f1).symm⟩
    | some val0 =>
      obtain ⟨⟨ob1, a2⟩, _, hb1, la2, hs3⟩ := mbody_bind_legal la1 hs3
      cases ob1 with
      | none =>
        obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hs3
        have hEq : s3 = Sum.inl (none, a2) := (Result.ok_injective f0).symm
        subst hEq; obtain ⟨f1, _⟩ := MBody.evalWith_lift_ok hcont; exact .inr ⟨a2, (Result.ok_injective f1).symm⟩
      | some val1 =>
      obtain ⟨⟨ob2, a3⟩, _, hb2, la3, hs3⟩ := mbody_bind_legal la2 hs3
      cases ob2 with
      | none =>
        obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hs3
        have hEq : s3 = Sum.inl (none, a3) := (Result.ok_injective f0).symm
        subst hEq; obtain ⟨f1, _⟩ := MBody.evalWith_lift_ok hcont; exact .inr ⟨a3, (Result.ok_injective f1).symm⟩
      | some val2 =>
      obtain ⟨⟨p, a4⟩, _, hp, la4, hs3⟩ := mbody_bind_legal la3 hs3
      obtain ⟨as4, has4, hs3⟩ := mbody_bind_lift_ok hs3; simp only [lift] at has4; cases Result.ok_injective has4
      obtain ⟨⟨ot3, a5⟩, _, ht3, la5, hs3⟩ := mbody_bind_legal la4 hs3
      cases ot3 with
      | none =>
        obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hs3
        have hEq : s3 = Sum.inl (none, a5) := (Result.ok_injective f0).symm
        subst hEq; obtain ⟨f1, _⟩ := MBody.evalWith_lift_ok hcont; exact .inr ⟨a5, (Result.ok_injective f1).symm⟩
      | some _ =>
      obtain ⟨⟨d, a6⟩, _, hd, la6, hs3⟩ := mbody_bind_legal la5 hs3
      obtain ⟨⟨r, a7⟩, _, hr, la7, hs3⟩ := mbody_bind_legal la6 hs3
      obtain ⟨⟨rhs, a8⟩, _, hrhs, la8, hs3⟩ := mbody_bind_legal la7 hs3
      obtain ⟨⟨ty, a9⟩, _, hty, la9, hs3⟩ := mbody_bind_legal la8 hs3
      obtain ⟨as5, has5, hs3⟩ := mbody_bind_lift_ok hs3; simp only [lift] at has5; cases Result.ok_injective has5
      obtain ⟨⟨ot4, a10⟩, _, ht4, la10, hs3⟩ := mbody_bind_legal la9 hs3
      cases ot4 with
      | none =>
        obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hs3
        have hEq : s3 = Sum.inl (none, a10) := (Result.ok_injective f0).symm
        subst hEq; obtain ⟨f1, _⟩ := MBody.evalWith_lift_ok hcont; exact .inr ⟨a10, (Result.ok_injective f1).symm⟩
      | some _ =>
      obtain ⟨⟨ty1, a11⟩, _, hty1, la11, hs3⟩ := mbody_bind_legal la10 hs3
      obtain ⟨as6, has6, hs3⟩ := mbody_bind_lift_ok hs3; simp only [lift] at has6; cases Result.ok_injective has6
      obtain ⟨⟨ot5, a12⟩, _, ht5, la12, hs3⟩ := mbody_bind_legal la11 hs3
      cases ot5 with
      | none =>
        obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hs3
        have hEq : s3 = Sum.inl (none, a12) := (Result.ok_injective f0).symm
        subst hEq; obtain ⟨f1, _⟩ := MBody.evalWith_lift_ok hcont; exact .inr ⟨a12, (Result.ok_injective f1).symm⟩
      | some _ =>
      obtain ⟨f0, hqEq⟩ := MBody.evalWith_lift_ok hs3
      subst hqEq
      have f0' : (do
          let i2 ← lift (I32.wrapping_add i 1#i32)
          Result.ok (Sum.inr (a12, l, eq, decEqBool, prop, bty, b1, i2,
            v1.en.packed, v1.en.extra, v1.en.decl_meta, v1.en.env, v1.en.context))) = Result.ok s3 := f0
      rw [lift, bind_ok] at f0'
      have hs3Eq : s3 = Sum.inr (a12, l, eq, decEqBool, prop, bty, b1, I32.wrapping_add i 1#i32,
          v1.en.packed, v1.en.extra, v1.en.decl_meta, v1.en.env, v1.en.context) := (Result.ok_injective f0').symm
      subst hs3Eq
      have hnextRun := hcalls () _ _ _ _ (MBody.evalWith_call_ok hcont)
      rw [← Twin.Body.Kernel.native.Verifier.decides_bool_loop0.eq_body] at hnextRun
      have hbv' : decide (i1 = 1#i32) = bv := hbv i1 hi1
      rw [hu] at hb0 hb2
      rw [hbv'] at hb1 hb2
      have hx1I := hx12.trans hxI
      obtain ⟨G', hst', hx', hn', hC1, hC2, hC3⟩ :=
        decides_bool_stepP hstI (hst.vworld_mono hW hx1I) (hL.of_vext hx1I)
          (cfootprint_of_vext hfootEq hx1I) hkeptEq (cfootprint_of_vext hfootDec hx1I) hkeptDec
          hheadEq hheadDec (hrProp.mono (hx2.trans hxI)) (hrB.mono hxI) lI
          hb0 hb1 hb2 hp ht3 hd hr hrhs hty ht4 hty1 ht5 rfl
      exact .inl ⟨G', a12, _, hst', hx', hn', la12, ⟨hC1, hC2, hC3⟩, hnextRun⟩
  -- Unroll the 4 concrete steps i = 0, 1, 2, 3!
  revert hstepLoop

finish_proof verifier_decides_bool_soundP_parts := by
  have hnotFail : ∀ vFail, s ≠ Sum.inl (none, vFail) := by
    intro vFail hs
    rw [hs] at hfin
    obtain ⟨fin, _⟩ := body_lift_ok hfin
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hrem0 : ∀ i1, 0#i32 % 2#i32 = Result.ok i1 → decide (i1 = 1#i32) = false := fun i1 h => by
    have h0 : (0#i32 % 2#i32) = Result.ok 0#i32 := by rfl
    rw [h0] at h; cases Result.ok_injective h; decide
  have hrem1 : ∀ i1, 1#i32 % 2#i32 = Result.ok i1 → decide (i1 = 1#i32) = true := fun i1 h => by
    have h1 : (1#i32 % 2#i32) = Result.ok 1#i32 := by rfl
    rw [h1] at h; cases Result.ok_injective h; decide
  have hrem2 : ∀ i1, 2#i32 % 2#i32 = Result.ok i1 → decide (i1 = 1#i32) = false := fun i1 h => by
    have h2 : (2#i32 % 2#i32) = Result.ok 0#i32 := by rfl
    rw [h2] at h; cases Result.ok_injective h; decide
  have hrem3 : ∀ i1, 3#i32 % 2#i32 = Result.ok i1 → decide (i1 = 1#i32) = true := fun i1 h => by
    have h3 : (3#i32 % 2#i32) = Result.ok 1#i32 := by rfl
    rw [h3] at h; cases Result.ok_injective h; decide
  rcases hstepLoop (u := false) (bv := false) (by decide) (by decide) hrem0 hst2 (VExt.refl _) legal2 hloop with
    ⟨G_1, u_1, q_1, hst_1, hx_1, hn_1, l_1, ⟨hp00, hu00, hr00⟩, hloop1⟩ | ⟨vf, hvf⟩
  · have hadd0 : I32.wrapping_add 0#i32 1#i32 = 1#i32 := by decide
    rw [hadd0] at hloop1
    rcases hstepLoop (u := false) (bv := true) (by decide) (by decide) hrem1 hst_1 hx_1 l_1 hloop1 with
      ⟨G_2, u_2, q_2, hst_2, hx_2, hn_2, l_2, ⟨hp01, hu01, hr01⟩, hloop2⟩ | ⟨vf, hvf⟩
    · have hadd1 : I32.wrapping_add 1#i32 1#i32 = 2#i32 := by decide
      rw [hadd1] at hloop2
      rcases hstepLoop (u := true) (bv := false) (by decide) (by decide) hrem2 hst_2 (hx_1.trans hx_2) l_2 hloop2 with
        ⟨G_3, u_3, q_3, hst_3, hx_3, hn_3, l_3, ⟨hp10, hu10, hr10⟩, hloop3⟩ | ⟨vf, hvf⟩
      · have hadd2 : I32.wrapping_add 2#i32 1#i32 = 3#i32 := by decide
        rw [hadd2] at hloop3
        rcases hstepLoop (u := true) (bv := true) (by decide) (by decide) hrem3 hst_3 ((hx_1.trans hx_2).trans hx_3) l_3 hloop3 with
          ⟨G_4, u_4, q_4, hst_4, hx_4, hn_4, l_4, ⟨hp11, hu11, hr11⟩, hloop4⟩ | ⟨vf, hvf⟩
        · have hadd3 : I32.wrapping_add 3#i32 1#i32 = 4#i32 := by decide
          rw [hadd3] at hloop4
          rw [Twin.Body.Kernel.native.Verifier.decides_bool_loop0.eq_body] at hloop4
          obtain ⟨_, _, hloop4'⟩ := Body.mutual_local_run _ hloop4
          dsimp only at hloop4'
          rw [dite_eq_right (by decide : ¬ (4#i32 < 4#i32))] at hloop4'
          obtain ⟨sT, _, hloopT, _, hfinT⟩ := mbody_bind_legal l_4 hloop4'
          have hsEq : sT = s := by
            cases sT <;> (obtain ⟨f0, _⟩ := MBody.evalWith_lift_ok hfinT; exact Result.ok_injective f0)
          subst hsEq
          obtain ⟨hNoInl, hInr⟩ := htail hst_4 (((hx_1.trans hx_2).trans hx_3).trans hx_4) l_4 hloopT
          cases sT with
          | inl p3 =>
            obtain ⟨f1, _⟩ := body_lift_ok hfin
            have hp3 : p3 = (some (), w) := Result.ok_injective f1
            exact absurd (congrArg Sum.inl hp3) (hNoInl w)
          | inr vw =>
            obtain ⟨f1, _⟩ := body_lift_ok hfin
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective f1)
            obtain ⟨G', hst', hx', hn', hLit⟩ := hInr rfl
            exact ⟨G', B, rfl, hst', hx12.trans ((((hx_1.trans hx_2).trans hx_3).trans hx_4).trans hx'),
              by rw [hn', hn_4, hn_3, hn_2, hn_1, hn2, hn1],
              ⟨fun u bv => by cases u <;> cases bv; exact hp00; exact hp01; exact hp10; exact hp11,
               fun u bv => by cases u <;> cases bv; exact hu00; exact hu01; exact hu10; exact hu11,
               fun u bv => by cases u <;> cases bv; exact hr00; exact hr01; exact hr10; exact hr11,
               hLit⟩⟩
        · exact absurd hvf (hnotFail vf)
      · exact absurd hvf (hnotFail vf)
    · exact absurd hvf (hnotFail vf)
  · exact absurd hvf (hnotFail vf)

/-- Twin `Verifier.decides_bool` yields `DecBoolSchC B Lh eqH decH`. Consumes 0 hole IDs. -/
theorem verifier_decides_bool_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {eq decEqBool : U32} {eqH decH : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hfootEq : CFootprint (maskedNatFree v S_drop) g K₀ eq) (hkeptEq : S_drop eq = false)
    (hfootDec : CFootprint (maskedNatFree v S_drop) g K₀ decEqBool) (hkeptDec : S_drop decEqBool = false)
    (hheadEq : DenotesHead L eq 1 eqH) (hheadDec : DenotesHead L decEqBool 0 decH)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decides_bool v l eq decEqBool).eval
      (Twin.Body.Kernel.native.Verifier.decides_bool v l eq decEqBool).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next = v.next ∧ DecBoolSchC B Lh eqH decH :=
  verifier_decides_bool_soundP_parts hst hW hL hfootEq hkeptEq hfootDec hkeptDec hheadEq hheadDec legal hcall

start_proof decides_le_ble_headP {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {v v1 : native.Verifier} {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {f : native.Fuel} {ble : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfBle : CFootprint (maskedNatFree v S_drop) g K₀ ble) (hkBle : S_drop ble = false)
    (hnext : v.next.val + 27 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hdec : (Twin.Body.Kernel.native.Verifier.decides v l (native.Relation.Le f) f.dec_le ble).eval
      (Twin.Body.Kernel.native.Verifier.decides v l (native.Relation.Le f) f.dec_le ble).entry q = .ok ((some (), v1), rest)) :
    ∃ bleH, DenotesHead L ble 0 bleH := by
  rw [Twin.Body.Kernel.native.Verifier.decides.eq_body] at hdec
  obtain ⟨⟨nat, u1⟩, _, hnat, lu1, hdec⟩ := body_bind_legal legal hdec
  obtain ⟨⟨prop, u2⟩, _, hprop, lu2, hdec⟩ := body_bind_legal lu1 hdec
  obtain ⟨⟨⟨py, y⟩, u3⟩, _, hh1, lu3, hdec⟩ := body_bind_legal lu2 hdec
  obtain ⟨⟨⟨px, x⟩, u4⟩, _, hh2, lu4, hdec⟩ := body_bind_legal lu3 hdec
  obtain ⟨⟨e, u5⟩, _, hrel1, lu5, hdec⟩ := body_bind_legal lu4 hdec
  obtain ⟨s0, hs0, hdec⟩ := body_bind_lift_ok hdec; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨ot0, u6⟩, _, hty1, lu6, hdec⟩ := body_bind_legal lu5 hdec
  cases ot0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hdec; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨⟨py1, y1⟩, u7⟩, _, hh3, lu7, hdec⟩ := body_bind_legal lu6 hdec
  obtain ⟨⟨⟨px1, x1⟩, u8⟩, _, hh4, lu8, hdec⟩ := body_bind_legal lu7 hdec
  obtain ⟨⟨prop_yx, u9⟩, _, hrel2, lu9, hdec⟩ := body_bind_legal lu8 hdec
  obtain ⟨⟨dyx, u10⟩, _, hdyx, lu10, hdec⟩ := body_bind_legal lu9 hdec
  obtain ⟨⟨b, u11⟩, _, hb, lu11, hdec⟩ := body_bind_legal lu10 hdec
  obtain ⟨⟨r, u12⟩, _, hr, lu12, hdec⟩ := body_bind_legal lu11 hdec
  obtain ⟨⟨rhs, u13⟩, _, hint, lu13, hdec⟩ := body_bind_legal lu12 hdec
  obtain ⟨⟨ty, u14⟩, _, hdecd, lu14, hdec⟩ := body_bind_legal lu13 hdec
  obtain ⟨s1, hs1, hdec⟩ := body_bind_lift_ok hdec; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨ot1, u15⟩, _, hhold, _, hdec⟩ := body_bind_legal lu14 hdec
  cases ot1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hdec; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrP⟩ := v_propP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ lu1 hprop
  obtain ⟨hst3, hx3, hn3, hyB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) lu2 hh1
  obtain ⟨hst4, hx4, hn4, hxB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) lu3 hh2
  rw [Twin.Body.Kernel.native.Verifier.relation.eq_body] at hrel1 hrel2
  dsimp only at hrel1 hrel2
  rw [Twin.Body.Kernel.native.Verifier.le.eq_body] at hrel1 hrel2
  obtain ⟨hst5, hx5, hn5, heB, -, -⟩ := v_app2_rawP hst4 (termLen_mono_of_vext hst3 hst4 hx4 hyB) hxB lu4 hrel1
  have hN5 : nat.val < Leap.Refinement.Terms.termLen u5.en.t.scope := termLen_mono_of_vext hst1 hst5 (((hx2.trans hx3).trans hx4).trans hx5) (hrN.lt hst1)
  have hP5 : prop.val < Leap.Refinement.Terms.termLen u5.en.t.scope := termLen_mono_of_vext hst2 hst5 ((hx3.trans hx4).trans hx5) (hrP.lt hst2)
  obtain ⟨G6, hst6, hx6, hn6⟩ := v_typed_rawP hst5 hP5 heB
    (fun pr hpr => by have h1 : pr = (py, nat) ∨ pr = (px, nat) := by simpa [Array.to_slice, Array.make] using hpr
                      rcases h1 with rfl | rfl <;> exact hN5) lu5 hty1
  have hn6' : u6.next.val = v.next.val + 2 := by rw [hn6, hn5, hn4, hn3, hn2, hn1]
  have hx1_6 := ((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6
  have hx2_6 := (((hx2.trans hx3).trans hx4).trans hx5).trans hx6
  revert hfBle hkBle hrN hst1 G6 hst6 hn6' hx1_6 hx2_6

finish_proof decides_le_ble_headP := by
  obtain ⟨hst7, hx7, hn7, hy1B⟩ := v_hole_rawP hst6 (by omega) lu6 hh3
  obtain ⟨hst8, hx8, hn8, hx1B⟩ := v_hole_rawP hst7 (by omega) lu7 hh4
  have hy1_8 := termLen_mono_of_vext hst7 hst8 hx8 hy1B
  obtain ⟨hst9, hx9, hn9, hpyxB, -, -⟩ := v_app2_rawP hst8 hy1_8 hx1B lu8 hrel2
  obtain ⟨hst10, hx10, hn10, hdyxB, -, -⟩ :=
    v_app2_rawP hst9 (termLen_mono_of_vext hst8 hst9 hx9 hy1_8) (termLen_mono_of_vext hst8 hst9 hx9 hx1B) lu9 hdyx
  obtain ⟨hst11, hx11, hn11, hbB, hscBle, -⟩ :=
    v_app2_rawP hst10 (termLen_mono_of_vext hst8 hst10 (hx9.trans hx10) hy1_8)
      (termLen_mono_of_vext hst8 hst10 (hx9.trans hx10) hx1B) lu10 hb
  rw [Twin.Body.Kernel.native.Verifier.reflects_decide.eq_body] at hr
  obtain ⟨hst12, hx12, hn12, hrB, -, -⟩ :=
    v_app2_rawP hst11 (termLen_mono_of_vext hst9 hst11 (hx10.trans hx11) hpyxB)
      (termLen_mono_of_vext hst10 hst11 hx11 hdyxB) lu11 hr
  rw [Twin.Body.Kernel.native.Verifier.intro.eq_body] at hint
  obtain ⟨⟨ci, u12a⟩, _, hci, lu12a, hint⟩ := body_bind_legal lu12 hint
  obtain ⟨si, hsi, hint⟩ := body_bind_lift_ok hint; simp only [lift] at hsi; cases Result.ok_injective hsi
  obtain ⟨hst12a, hx12a, hn12a, hciB, -⟩ := v_c_rawP hst12 lu12 hci
  have hpyx12a := termLen_mono_of_vext hst9 hst12a (((hx10.trans hx11).trans hx12).trans hx12a) hpyxB
  have hb12a := termLen_mono_of_vext hst11 hst12a (hx12.trans hx12a) hbB
  have hr12a := termLen_mono_of_vext hst12 hst12a hx12a hrB
  obtain ⟨hst13, hx13, hn13, hrhsB, hscIntro⟩ := v_app_rawP hst12a hciB (fun a ha => by
    have h1 : a = prop_yx ∨ a = b ∨ a = r := by simpa [Array.to_slice, Array.make] using ha
    rcases h1 with rfl | rfl | rfl <;> assumption) lu12a hint
  have hscBle13 : SchemaConstArity (fun z => termCell u13.en.t.scope z.val) ble 0 rhs :=
    hscIntro ble 0 (.inr ⟨b, by simp [Array.to_slice, Array.make],
      schemaConstArity_mono (fun j z hz => (hx12.trans hx12a).cells j.val z hz) hscBle⟩)
  rw [Twin.Body.Kernel.native.Verifier.decidable.eq_body] at hdecd
  obtain ⟨⟨cd, u13a⟩, _, hcd, lu13a, hdecd⟩ := body_bind_legal lu13 hdecd
  obtain ⟨sd, hsd, hdecd⟩ := body_bind_lift_ok hdecd; simp only [lift] at hsd; cases Result.ok_injective hsd
  obtain ⟨hst13a, hx13a, -, hcdB, -⟩ := v_c_rawP hst13 lu13 hcd
  have hpyx13a := termLen_mono_of_vext hst12a hst13a (hx13.trans hx13a) hpyx12a
  obtain ⟨hst14, hx14, -, htyB, -⟩ := v_app_rawP hst13a hcdB (fun a ha => by
    have h1 : a = prop_yx := by simpa [Array.to_slice, Array.make] using ha
    subst h1; exact hpyx13a) lu13a hdecd
  have hx1_14 := (((((((hx1_6.trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans (hx12a.trans hx13)).trans (hx13a.trans hx14)
  have hN14 := termLen_mono_of_vext' hst1 hst14
    ((((((((hx2_6.trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans (hx12a.trans hx13)).trans (hx13a.trans hx14))
    (hrN.lt hst1)
  exact holds_const_arityP hst14 (hst.vworld_mono hW hx1_14)
    (cfootprint_of_vext hfBle hx1_14) hkBle htyB
    (termLen_mono_of_vext hst10 hst14 ((((hx11.trans hx12).trans (hx12a.trans hx13)).trans (hx13a.trans hx14))) hdyxB)
    (termLen_mono_of_vext hst13 hst14 (hx13a.trans hx14) hrhsB)
    (fun pr hpr => by have h1 : pr = (py1, nat) ∨ pr = (px1, nat) := by simpa [Array.to_slice, Array.make] using hpr
                      rcases h1 with rfl | rfl <;> exact hN14)
    (.inr (.inr (.inl (schemaConstArity_mono (fun j z hz => (hx13a.trans hx14).cells j.val z hz) hscBle13))))
    lu14 hhold

private theorem holeBound {n : Nat} (h : n + 27 < 2 ^ 32) (k : Nat) (hk : k ≤ 27) :
    n + k < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl n) hk) h

private theorem argumentBounds {x y z : U32} {n : Nat}
    (hx : x.val < n) (hy : y.val < n) (hz : z.val < n) :
    ∀ a ∈ [x, y, z], a.val < n := by
  simp [hx, hy, hz]

private theorem argumentBound {x : U32} {n : Nat} (hx : x.val < n) :
    ∀ a ∈ [x], a.val < n := by
  simp [hx]

/-- The term for Decidable preserves the verifier and exposes its head at arity zero. -/
private theorem v_decidable_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {l : native.Logic} {p i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hp : p.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decidable v l p).eval
      (Twin.Body.Kernel.native.Verifier.decidable v l p).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) l.decidable 0 i := by
  rw [Twin.Body.Kernel.native.Verifier.decidable.eq_body] at hcall
  obtain ⟨⟨d, first⟩, _, hc, valid, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨_, hs, hcall⟩ := body_bind_lift_ok hcall
  cases Result.ok_injective hs
  obtain ⟨hs1, hx1, hn1, bound, head⟩ := v_c_rawP hst legal hc
  obtain ⟨hs2, hx2, hn2, hi, app⟩ := v_app_rawP hs1 bound
    (by exact argumentBound (termLen_mono_of_vext hst hs1 hx1 hp)) valid hcall
  exact ⟨hs2, hx1.trans hx2, hn2.trans hn1, hi, app _ _ (.inl head)⟩

private theorem twoBinderBounds (x y : U32) {ty : U32} {n : Nat} (bound : ty.val < n) :
    ∀ p ∈ [(x, ty), (y, ty)], p.2.val < n := by
  simp [bound]

start_proof verifier_decides_le_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {c : native.Closure} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L l Lh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hfootDecLe : CFootprint (maskedNatFree v S_drop) g K₀ f.dec_le) (hkeptDecLe : S_drop f.dec_le = false)
    (hdecLe : DenotesHead L f.dec_le 0 Fh.decLe)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hnext : v.next.val + 27 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decides_le v l f c).eval
      (Twin.Body.Kernel.native.Verifier.decides_le v l f c).entry q = .ok ((some (), w), rest)) :
    ∃ G' B ble bleH,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 27 ∧
      native.Closure.get c (toStr "Nat.ble") = Result.ok (some ble) ∧
      DenotesHead L ble 0 bleH ∧
      DiteSchC P B Lh ∧ DecSchC P Lh (fun a b => Fh.leApp a b) Fh.decLe bleH := by
  rw [Twin.Body.Kernel.native.Verifier.decides_le.eq_body] at hcall
  obtain ⟨o0, hget, hcall⟩ := body_bind_lift_ok hcall
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rename_i ble
  obtain ⟨hfBle, hkBle⟩ := hclos _ _ hget
  obtain ⟨⟨o1, v1⟩, _, hdec, legal1, hcall⟩ := body_bind_legal legal hcall
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hbleHead : ∃ bleH, DenotesHead L ble 0 bleH :=
    decides_le_ble_headP hst hW hfBle hkBle hnext legal hdec
  revert hget hfBle hkBle hdec legal1 hbleHead hL hF hfootDecLe hkeptDecLe hdecLe

finish_proof verifier_decides_le_soundP_parts := by
  obtain ⟨bleH, hbleH⟩ := hbleHead
  obtain ⟨G1, hst1, hx1, hn1, hDec⟩ :=
    verifier_decides_soundP hst hW hL (rel := native.Relation.Le f) (relE := fun a b => Fh.leApp a b)
      (fun hx' hst' ha hb lq hr => by
        rw [Twin.Body.Kernel.native.Verifier.relation.eq_body] at hr
        exact v_leP hst' (hF.of_vext hx') ha hb lq hr)
      hfootDecLe hkeptDecLe hfBle hkBle hdecLe hbleH (by omega) legal hdec
  obtain ⟨G2, B, hBl, hst2, hx2, hn2, hDite⟩ :=
    verifier_dite_schemas_soundP hst1 (hst.vworld_mono hW hx1) (hL.of_vext hx1) (by omega) legal1 hcall
  exact ⟨G2, B, ble, bleH, hBl, hst2, hx1.trans hx2, by rw [hn2, hn1], hget, hbleH, hDite, hDec⟩

/-- Twin `Verifier.decides_le`: looks up `"Nat.ble"` in `c` and combines `decides` + `dite_schemas`.
Consumes 27 hole IDs. -/
theorem verifier_decides_le_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {c : native.Closure} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L l Lh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hfootDecLe : CFootprint (maskedNatFree v S_drop) g K₀ f.dec_le) (hkeptDecLe : S_drop f.dec_le = false)
    (hdecLe : DenotesHead L f.dec_le 0 Fh.decLe)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hnext : v.next.val + 27 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decides_le v l f c).eval
      (Twin.Body.Kernel.native.Verifier.decides_le v l f c).entry q = .ok ((some (), w), rest)) :
    ∃ G' B ble bleH,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 27 ∧
      native.Closure.get c (toStr "Nat.ble") = Result.ok (some ble) ∧
      DenotesHead L ble 0 bleH ∧
      DiteSchC P B Lh ∧ DecSchC P Lh (fun a b => Fh.leApp a b) Fh.decLe bleH :=
  verifier_decides_le_soundP_parts hst hW hL hF hfootDecLe hkeptDecLe hdecLe hclos hnext legal hcall

/-! ### 5. Pure closure lookups and lightweight `DenotesHead` extractors -/

/-- `Verifier.logic` lookups all land in `CFootprint` and are kept by `S_drop`. -/
theorem v_logic_closure {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {c : native.Closure} {l : native.Logic}
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hcall : native.Verifier.logic v c = .ok (some l)) :
    (CFootprint (maskedNatFree v S_drop) g K₀ l.dite ∧ S_drop l.dite = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ l.decidable ∧ S_drop l.decidable = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ l.intro ∧ S_drop l.intro = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ l.false_ ∧ S_drop l.false_ = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ l.reflects ∧ S_drop l.reflects = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ l.reflects_decide ∧ S_drop l.reflects_decide = false) := by
  unfold native.Verifier.logic at hcall
  obtain ⟨o0, hg0, hcall⟩ := bind_eq_ok hcall
  cases o0 with | none => cases Result.ok_injective hcall | some v0 =>
  obtain ⟨o1, hg1, hcall⟩ := bind_eq_ok hcall
  cases o1 with | none => cases Result.ok_injective hcall | some v1 =>
  obtain ⟨o2, hg2, hcall⟩ := bind_eq_ok hcall
  cases o2 with | none => cases Result.ok_injective hcall | some v2 =>
  obtain ⟨o3, hg3, hcall⟩ := bind_eq_ok hcall
  cases o3 with | none => cases Result.ok_injective hcall | some v3 =>
  obtain ⟨o4, hg4, hcall⟩ := bind_eq_ok hcall
  cases o4 with | none => cases Result.ok_injective hcall | some v4 =>
  obtain ⟨o5, hg5, hcall⟩ := bind_eq_ok hcall
  cases o5 with | none => cases Result.ok_injective hcall | some v5 =>
  cases Option.some.inj (Result.ok_injective hcall)
  exact ⟨hclos _ _ hg0, hclos _ _ hg1, hclos _ _ hg2, hclos _ _ hg3, hclos _ _ hg4, hclos _ _ hg5⟩

/-- `Verifier.fuel` lookups all land in `CFootprint`, are kept by `S_drop`, and record `Nat.sub`. -/
theorem v_fuel_closure {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {c : native.Closure} {f : native.Fuel}
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hcall : native.Verifier.fuel v c = .ok (some f)) :
    (CFootprint (maskedNatFree v S_drop) g K₀ f.le ∧ S_drop f.le = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ f.dec_le ∧ S_drop f.dec_le = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ f.sub ∧ S_drop f.sub = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ f.lt_succ_self ∧ S_drop f.lt_succ_self = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ f.«lemma» ∧ S_drop f.«lemma» = false) ∧
    native.Closure.get c (toStr "Nat.sub") = .ok (some f.sub) := by
  unfold native.Verifier.fuel at hcall
  obtain ⟨o0, hg0, hcall⟩ := bind_eq_ok hcall
  cases o0 with | none => cases Result.ok_injective hcall | some v0 =>
  obtain ⟨o1, hg1, hcall⟩ := bind_eq_ok hcall
  cases o1 with | none => cases Result.ok_injective hcall | some v1 =>
  obtain ⟨o2, hg2, hcall⟩ := bind_eq_ok hcall
  cases o2 with | none => cases Result.ok_injective hcall | some v2 =>
  obtain ⟨o3, hg3, hcall⟩ := bind_eq_ok hcall
  cases o3 with | none => cases Result.ok_injective hcall | some v3 =>
  obtain ⟨o4, hg4, hcall⟩ := bind_eq_ok hcall
  cases o4 with | none => cases Result.ok_injective hcall | some v4 =>
  cases Option.some.inj (Result.ok_injective hcall)
  exact ⟨hclos _ _ hg0, hclos _ _ hg1, hclos _ _ hg2, hclos _ _ hg3, hclos _ _ hg4, hg2⟩

/-- Raw helper: `Verifier.impl.succ` preserves `VState`/`VExt`/`next` and yields term-bound. -/
theorem v_succ_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {e i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (he : e.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.impl.succ v e).eval
      (Twin.Body.Kernel.native.Verifier.impl.succ v e).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.impl.succ.eq_body] at hcall
  obtain ⟨⟨c1, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hcB, -⟩ := v_c_rawP hst legal hc
  have he1 := termLen_mono_of_vext hst hst1 hx1 he
  obtain ⟨hst2, hx2, hn2, hiB, -⟩ := v_app_rawP hst1 hcB (fun a ha => by
    have h1 : a = e := by simpa [Array.to_slice, Array.make] using ha
    subst h1; exact he1) legal1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hiB⟩

/-- Raw helper: `Verifier.le` preserves `VState`/`VExt`/`next` and records `f.le` at arity 0. -/
theorem v_le_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {f : native.Fuel} {a b i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (ha : a.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hb : b.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.le v f a b).eval
      (Twin.Body.Kernel.native.Verifier.le v f a b).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) f.le 0 i ∧
      ∀ c k, (SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k a ∨
        SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k b) →
        SchemaConstArity (fun z => termCell w.en.t.scope z.val) c k i := by
  rw [Twin.Body.Kernel.native.Verifier.le.eq_body] at hcall
  exact v_app2_rawP hst ha hb legal hcall

/-- Raw helper: `Verifier.lt` preserves `VState`/`VExt`/`next` and records `f.le` at arity 0 + propagates `a, b`. -/
theorem v_lt_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {f : native.Fuel} {a b i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (ha : a.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hb : b.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.lt v f a b).eval
      (Twin.Body.Kernel.native.Verifier.lt v f a b).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) f.le 0 i ∧
      ∀ c k, SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k a →
        SchemaConstArity (fun z => termCell w.en.t.scope z.val) c k i := by
  rw [Twin.Body.Kernel.native.Verifier.lt.eq_body] at hcall
  obtain ⟨⟨sa, v1⟩, _, hsa, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨hst1, hx1, hn1, hsaB, hscA⟩ : VState G Δ v1 ∧ VExt v v1 ∧ v1.next = v.next ∧
      sa.val < Leap.Refinement.Terms.termLen v1.en.t.scope ∧
      ∀ c k, SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k a →
        SchemaConstArity (fun z => termCell v1.en.t.scope z.val) c k sa := by
    rw [Twin.Body.Kernel.native.Verifier.impl.succ.eq_body] at hsa
    obtain ⟨⟨cs, va⟩, _, hcs, la, hsa⟩ := body_bind_legal legal hsa
    obtain ⟨ss, hss, hsa⟩ := body_bind_lift_ok hsa; simp only [lift] at hss; cases Result.ok_injective hss
    obtain ⟨hsta, hxa, hna, hcsB, -⟩ := v_c_rawP hst legal hcs
    have haA := termLen_mono_of_vext hst hsta hxa ha
    obtain ⟨hstb, hxb, hnb, hsaB, hscApp⟩ := v_app_rawP hsta hcsB (fun z hz => by
      have h1 : z = a := by simpa [Array.to_slice, Array.make] using hz
      subst h1; exact haA) la hsa
    exact ⟨hstb, hxa.trans hxb, hnb.trans hna, hsaB, fun c k h =>
      hscApp c k (.inr ⟨a, by simp [Array.to_slice, Array.make],
        schemaConstArity_mono (fun j z hz => hxa.cells j.val z hz) h⟩)⟩
  obtain ⟨hst2, hx2, hn2, hiB, hscLe, hprop⟩ :=
    v_le_rawP hst1 hsaB (termLen_mono_of_vext hst hst1 hx1 hb) legal1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hiB, hscLe, fun c k h => hprop c k (.inl (hscA c k h))⟩

/-- Raw helper: `Verifier.relation` preserves `VState`/`VExt`/`next` and yields term-bound (for both `Le` and `EqNat`). -/
theorem v_relation_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {rel : native.Relation} {a b i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (ha : a.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hb : b.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.relation v rel a b).eval
      (Twin.Body.Kernel.native.Verifier.relation v rel a b).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.relation.eq_body] at hcall
  cases rel with
  | Le f =>
    dsimp only at hcall
    obtain ⟨hst1, hx1, hn1, hiB, -, -⟩ := v_le_rawP hst ha hb legal hcall
    exact ⟨hst1, hx1, hn1, hiB⟩
  | Eq x =>
    dsimp only at hcall
    rw [Twin.Body.Kernel.native.Verifier.eq_nat.eq_body] at hcall
    obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
    rw [Twin.Body.Kernel.native.Verifier.impl.nat.eq_body] at hnat
    obtain ⟨hst1, hx1, hn1, hnatB, -⟩ := v_c_rawP hst legal hnat
    rw [Twin.Body.Kernel.native.Verifier.eq.eq_body] at hcall
    obtain ⟨⟨ce, v2⟩, _, hce, legal2, hcall⟩ := body_bind_legal legal1 hcall
    obtain ⟨se, hse, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hse; cases Result.ok_injective hse
    obtain ⟨hst2, hx2, hn2, hceB, -⟩ := v_c1_rawP hst1 legal1 hce
    have hx12 := hx1.trans hx2
    have hnat2 := termLen_mono_of_vext hst1 hst2 hx2 hnatB
    have ha2 := termLen_mono_of_vext hst hst2 hx12 ha
    have hb2 := termLen_mono_of_vext hst hst2 hx12 hb
    obtain ⟨hst3, hx3, hn3, hiB, -⟩ := v_app_rawP hst2 hceB (fun z hz => by
      have h1 : z = nat ∨ z = a ∨ z = b := by simpa [Array.to_slice, Array.make] using hz
      rcases h1 with rfl | rfl | rfl <;> assumption) legal2 hcall
    exact ⟨hst3, hx12.trans hx3, by rw [hn3, hn2, hn1], hiB⟩

start_proof fuel_schemas_headsP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfLe : CFootprint (maskedNatFree v S_drop) g K₀ f.le) (hkLe : S_drop f.le = false)
    (hfLt : CFootprint (maskedNatFree v S_drop) g K₀ f.lt_succ_self) (hkLt : S_drop f.lt_succ_self = false)
    (hfLem : CFootprint (maskedNatFree v S_drop) g K₀ f.«lemma») (hkLem : S_drop f.«lemma» = false)
    (hfSub : CFootprint (maskedNatFree v S_drop) g K₀ f.sub) (hkSub : S_drop f.sub = false)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_schemas v f).eval
      (Twin.Body.Kernel.native.Verifier.fuel_schemas v f).entry q = .ok ((some (), w), rest)) :
    ∃ G' leH ltSuccH lemH subH,
      VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧
      DenotesHead L f.le 0 leH ∧ DenotesHead L f.lt_succ_self 0 ltSuccH ∧
      DenotesHead L f.«lemma» 0 lemH ∧ DenotesHead L f.sub 0 subH := by
  rw [Twin.Body.Kernel.native.Verifier.fuel_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨prop, v2⟩, _, hprop, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨px, x⟩, v3⟩, _, hh1, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pf, fuel⟩, v4⟩, _, hh2, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨e, v5⟩, _, hlt1, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o0, v6⟩, _, hty1, l6, hcall⟩ := body_bind_legal l5 hcall
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrP⟩ := v_propP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hprop
  obtain ⟨hst3, hx3, hn3, hxB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) l2 hh1
  obtain ⟨hst4, hx4, hn4, hfuB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) l3 hh2
  obtain ⟨hst5, hx5, hn5, heB, hscLe, -⟩ := v_lt_rawP hst4 (termLen_mono_of_vext hst3 hst4 hx4 hxB) hfuB l4 hlt1
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  have hN5 := termLen_mono_of_vext hst1 hst5 (((hx2.trans hx3).trans hx4).trans hx5) (hrN.lt hst1)
  have hP5 := termLen_mono_of_vext hst2 hst5 ((hx3.trans hx4).trans hx5) (hrP.lt hst2)
  obtain ⟨leH, hleH⟩ := typed_const_arityP hst5 (hst.vworld_mono hW hx15) (cfootprint_of_vext hfLe hx15) hkLe
    hP5 heB (fun pr hpr => by have h1 : pr = (px, nat) ∨ pr = (pf, nat) := by simpa [Array.to_slice, Array.make] using hpr
                              rcases h1 with rfl | rfl <;> exact hN5) (.inr (.inl hscLe)) l5 hty1
  obtain ⟨G6, hst6, hx6, hn6⟩ := v_typed_rawP hst5 hP5 heB
    (fun pr hpr => by have h1 : pr = (px, nat) ∨ pr = (pf, nat) := by simpa [Array.to_slice, Array.make] using hpr
                      rcases h1 with rfl | rfl <;> exact hN5) l5 hty1
  have hx16 := hx15.trans hx6
  have hn6' : v6.next.val = v.next.val + 2 := by rw [hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2: lt_succ_self
  obtain ⟨⟨⟨px1, x1⟩, v7⟩, _, hh3, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨e1, v8⟩, _, hlts, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨sx, v9⟩, _, hsx, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨ty, v10⟩, _, hle2, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o1, v11⟩, _, hty2, l11, hcall⟩ := body_bind_legal l10 hcall
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst7, hx7, hn7, hx1B⟩ := v_hole_rawP hst6 (by omega) l6 hh3
  obtain ⟨hst8, hx8, hn8, he1B, hscLt⟩ : VState G6 Δ v8 ∧ VExt v7 v8 ∧ v8.next = v7.next ∧
      e1.val < Leap.Refinement.Terms.termLen v8.en.t.scope ∧
      SchemaConstArity (fun z => termCell v8.en.t.scope z.val) f.lt_succ_self 0 e1 := by
    rw [Twin.Body.Kernel.native.Verifier.lt_succ_self.eq_body] at hlts
    obtain ⟨⟨clt, va⟩, _, hclt, la, hlts⟩ := body_bind_legal l7 hlts
    obtain ⟨sa, hsa, hlts⟩ := body_bind_lift_ok hlts; simp only [lift] at hsa; cases Result.ok_injective hsa
    obtain ⟨hsta, hxa, hna, hcltB, hscC⟩ := v_c_rawP hst7 l7 hclt
    obtain ⟨hstb, hxb, hnb, he1B, hscApp⟩ := v_app_rawP hsta hcltB (fun z hz => by
      have h1 : z = x1 := by simpa [Array.to_slice, Array.make] using hz
      subst h1; exact termLen_mono_of_vext hst7 hsta hxa hx1B) la hlts
    exact ⟨hstb, hxa.trans hxb, hnb.trans hna, he1B, hscApp _ 0 (.inl hscC)⟩
  obtain ⟨hst9, hx9, hn9, hsxB⟩ := v_succ_rawP hst8 (termLen_mono_of_vext hst7 hst8 hx8 hx1B) l8 hsx
  obtain ⟨hst10, hx10, hn10, htyB, -, -⟩ := v_le_rawP hst9 hsxB hsxB l9 hle2
  have hx6_10 := ((hx7.trans hx8).trans hx9).trans hx10
  revert nat hst1 hrN hx2 hx3 hx4 hx5 hx15 leH hleH hx6 hx16 hn6' px1 l10 v11 hty2 l11 hn7 hx9 hn9 hst10 hx10
    hn10 htyB hx6_10 hfLt hkLt hfLem hkLem hfSub hkSub hn8 he1B hscLt

resume_proof fuel_schemas_headsP_parts := by
  have hx1_10 := hx16.trans hx6_10
  have hN10 := termLen_mono_of_vext' hst1 hst10 (((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx6_10) (hrN.lt hst1)
  have he1_10 := termLen_mono_of_vext hst8 hst10 (hx9.trans hx10) he1B
  obtain ⟨ltSuccH, hltSuccH⟩ := typed_const_arityP hst10 (hst.vworld_mono hW hx1_10) (cfootprint_of_vext hfLt hx1_10) hkLt
    htyB he1_10 (fun pr hpr => by have h1 : pr = (px1, nat) := by simpa [Array.to_slice, Array.make] using hpr
                                  subst h1; exact hN10)
    (.inr (.inl (schemaConstArity_mono (fun j z hz => (hx9.trans hx10).cells j.val z hz) hscLt))) l10 hty2
  obtain ⟨G11, hst11, hx11, hn11⟩ := v_typed_rawP hst10 htyB he1_10
    (fun pr hpr => by have h1 : pr = (px1, nat) := by simpa [Array.to_slice, Array.make] using hpr
                      subst h1; exact hN10) l10 hty2
  have hx1_11 := hx1_10.trans hx11
  have hn11' : v11.next.val = v.next.val + 3 := by rw [hn11, hn10, hn9, hn8, hn7, hn6']
  -- Check 3: fuel_lemma + sub
  obtain ⟨⟨⟨py, y⟩, v12⟩, _, hh4, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨⟨⟨phy, hy⟩, v13⟩, _, hh5, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨⟨pf1, fuel1⟩, v14⟩, _, hh6, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨⟨⟨px2, x2⟩, v15⟩, _, hh7, l15, hcall⟩ := body_bind_legal l14 hcall
  obtain ⟨⟨⟨ph, h⟩, v16⟩, _, hh8, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨⟨phle, hle⟩, v17⟩, _, hh9, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨⟨one, v18⟩, _, hone, l18, hcall⟩ := body_bind_legal l17 hcall
  obtain ⟨⟨hy_ty, v19⟩, _, hhy, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨⟨sf, v20⟩, _, hsf, l20, hcall⟩ := body_bind_legal l19 hcall
  obtain ⟨⟨h_ty, v21⟩, _, hht, l21, hcall⟩ := body_bind_legal l20 hcall
  obtain ⟨⟨hle_ty, v22⟩, _, hlet, l22, hcall⟩ := body_bind_legal l21 hcall
  obtain ⟨⟨e2, v23⟩, _, hfl, l23, hcall⟩ := body_bind_legal l22 hcall
  obtain ⟨⟨xy, v24⟩, _, hsub, l24, hcall⟩ := body_bind_legal l23 hcall
  obtain ⟨⟨ty1, v25⟩, _, hlt2, l25, hcall⟩ := body_bind_legal l24 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨hst12, hx12, hn12, hyB⟩ := v_hole_rawP hst11 (by omega) l11 hh4
  obtain ⟨hst13, hx13, hn13, hhyB⟩ := v_hole_rawP hst12 (by omega) l12 hh5
  obtain ⟨hst14, hx14, hn14, hfu1B⟩ := v_hole_rawP hst13 (by omega) l13 hh6
  obtain ⟨hst15, hx15, hn15, hx2B⟩ := v_hole_rawP hst14 (by omega) l14 hh7
  obtain ⟨hst16, hx16, hn16, hhB⟩ := v_hole_rawP hst15 (by omega) l15 hh8
  obtain ⟨hst17, hx17, hn17, hhleB⟩ := v_hole_rawP hst16 (by omega) l16 hh9
  have hx11_17 := ((((hx12.trans hx13).trans hx14).trans hx15).trans hx16).trans hx17
  obtain ⟨hst18, hx18, hn18, hrOne⟩ := v_litP (ps := List.nil) (Γ := .nil) hst17 (hst.vworld_mono hW (hx1_11.trans hx11_17))
    ⟨List.nodup_nil, by simp⟩ l17 hone
  have hy18 := termLen_mono_of_vext hst12 hst18 (((((hx13.trans hx14).trans hx15).trans hx16).trans hx17).trans hx18) hyB
  obtain ⟨hst19, hx19, hn19, hhyTyB, -, -⟩ := v_le_rawP hst18 (hrOne.lt hst18) hy18 l18 hhy
  have hfu19 := termLen_mono_of_vext hst14 hst19 ((((hx15.trans hx16).trans hx17).trans hx18).trans hx19) hfu1B
  obtain ⟨hst20, hx20, hn20, hsfB⟩ := v_succ_rawP hst19 hfu19 l19 hsf
  have hx2_20 := termLen_mono_of_vext hst15 hst20 ((((hx16.trans hx17).trans hx18).trans hx19).trans hx20) hx2B
  obtain ⟨hst21, hx21, hn21, hhTyB, -, -⟩ := v_lt_rawP hst20 hx2_20 hsfB l20 hht
  have hy21 := termLen_mono_of_vext hst18 hst21 ((hx19.trans hx20).trans hx21) hy18
  have hx2_21 := termLen_mono_of_vext hst20 hst21 hx21 hx2_20
  obtain ⟨hst22, hx22, hn22, hleTyB, -, -⟩ := v_le_rawP hst21 hy21 hx2_21 l21 hlet
  have hx18_22 := (((hx19.trans hx20).trans hx21).trans hx22)
  have hx2_22 := termLen_mono_of_vext hst21 hst22 hx22 hx2_21
  have hy22 := termLen_mono_of_vext hst21 hst22 hx22 hy21
  have hfu22 := termLen_mono_of_vext hst19 hst22 ((hx20.trans hx21).trans hx22) hfu19
  revert ltSuccH hltSuccH G11 hx11 hx1_11 hn11' py y phy hy pf1 fuel1 px2 x2 ph h phle hle hy_ty h_ty hle_ty
    v22 l22 e2 v23 hfl l23 hsub l24 v25 hlt2 l25 hn12 hst13 hn13 hhyB hx14 hn14 hx15 hn15 hst16 hx16 hn16 hhB
    hst17 hx17 hn17 hhleB hx11_17 hx18 hn18 hst19 hn19 hhyTyB hx20 hn20 hst21 hx21 hn21 hhTyB hst22 hx22 hn22
    hleTyB hx18_22 hx2_22 hy22 hfu22

finish_proof fuel_schemas_headsP_parts := by
  have hhy22 := termLen_mono_of_vext hst13 hst22 (((((hx14.trans hx15).trans hx16).trans hx17).trans hx18).trans hx18_22) hhyB
  have hhle22 := termLen_mono_of_vext hst17 hst22 (hx18.trans hx18_22) hhleB
  have hh22 := termLen_mono_of_vext hst16 hst22 ((hx17.trans hx18).trans hx18_22) hhB
  obtain ⟨hst23, hx23, hn23, he2B, hscLem⟩ : VState G11 Δ v23 ∧ VExt v22 v23 ∧ v23.next = v22.next ∧
      e2.val < Leap.Refinement.Terms.termLen v23.en.t.scope ∧
      SchemaConstArity (fun z => termCell v23.en.t.scope z.val) f.«lemma» 0 e2 := by
    rw [Twin.Body.Kernel.native.Verifier.fuel_lemma.eq_body] at hfl
    obtain ⟨⟨clm, va⟩, _, hclm, la, hfl⟩ := body_bind_legal l22 hfl
    obtain ⟨sa, hsa, hfl⟩ := body_bind_lift_ok hfl; simp only [lift] at hsa; cases Result.ok_injective hsa
    obtain ⟨hsta, hxa, hna, hclmB, hscC⟩ := v_c_rawP hst22 l22 hclm
    obtain ⟨hstb, hxb, hnb, he2B, hscApp⟩ := v_app_rawP hsta hclmB (fun z hz => by
      have h1 : z = x2 ∨ z = y ∨ z = fuel1 ∨ z = hy ∨ z = hle ∨ z = h := by
        simpa [Array.to_slice, Array.make] using hz
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact termLen_mono_of_vext hst22 hsta hxa ‹_›) la hfl
    exact ⟨hstb, hxa.trans hxb, hnb.trans hna, he2B, hscApp _ 0 (.inl hscC)⟩
  obtain ⟨hst24, hx24, hn24, hxyB, hscSub, -⟩ :=
    v_app2_rawP hst23 (termLen_mono_of_vext hst22 hst23 hx23 hx2_22) (termLen_mono_of_vext hst22 hst23 hx23 hy22) l23 hsub
  obtain ⟨hst25, hx25, hn25, hty1B, -, hpropSub⟩ :=
    v_lt_rawP hst24 hxyB (termLen_mono_of_vext hst22 hst24 (hx23.trans hx24) hfu22) l24 hlt2
  have hx11_25 := ((hx11_17.trans (hx18.trans hx18_22)).trans (hx23.trans hx24)).trans hx25
  have hx1_25 := hx1_11.trans hx11_25
  have hctxB : ∀ pr ∈ (Array.make 6#usize ([(py, nat), (phy, hy_ty), (pf1, nat), (px2, nat), (ph, h_ty), (phle, hle_ty)])).to_slice.val,
      pr.2.val < Leap.Refinement.Terms.termLen v25.en.t.scope := by
    intro pr hpr
    have h1 : pr = (py, nat) ∨ pr = (phy, hy_ty) ∨ pr = (pf1, nat) ∨ pr = (px2, nat) ∨ pr = (ph, h_ty) ∨ pr = (phle, hle_ty) := by
      simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact termLen_mono_of_vext' hst1 hst25 ((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans (hx6_10.trans hx11)).trans hx11_25) (hrN.lt hst1)
    · exact termLen_mono_of_vext hst19 hst25 (((((hx20.trans hx21).trans hx22).trans hx23).trans hx24).trans hx25) hhyTyB
    · exact termLen_mono_of_vext' hst1 hst25 ((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans (hx6_10.trans hx11)).trans hx11_25) (hrN.lt hst1)
    · exact termLen_mono_of_vext' hst1 hst25 ((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans (hx6_10.trans hx11)).trans hx11_25) (hrN.lt hst1)
    · exact termLen_mono_of_vext hst21 hst25 (((hx22.trans hx23).trans hx24).trans hx25) hhTyB
    · exact termLen_mono_of_vext hst22 hst25 ((hx23.trans hx24).trans hx25) hleTyB
  have he2_25 := termLen_mono_of_vext hst23 hst25 (hx24.trans hx25) he2B
  obtain ⟨lemH, hlemH⟩ := typed_const_arityP hst25 (hst.vworld_mono hW hx1_25) (cfootprint_of_vext hfLem hx1_25) hkLem
    hty1B he2_25 hctxB (.inr (.inl (schemaConstArity_mono (fun j z hz => (hx24.trans hx25).cells j.val z hz) hscLem))) l25 hcall
  obtain ⟨subH, hsubH⟩ := typed_const_arityP hst25 (hst.vworld_mono hW hx1_25) (cfootprint_of_vext hfSub hx1_25) hkSub
    hty1B he2_25 hctxB (.inl (hpropSub _ 0 hscSub)) l25 hcall
  obtain ⟨G26, hst26, hx26, hn26⟩ := v_typed_rawP hst25 hty1B he2_25 hctxB l25 hcall
  exact ⟨G26, leH, ltSuccH, lemH, subH, hst26, hx1_25.trans hx26,
    by rw [hn26, hn25, hn24, hn23, hn22, hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14, hn13, hn12, hn11'],
    hleH, hltSuccH, hlemH, hsubH⟩

/-- Extract `DenotesHead` witnesses for `f.le`, `f.lt_succ_self`, `f.lemma`, `f.sub` (all arity 0)
from a successful Twin `Verifier.fuel_schemas` run (reused in `FixOps.lean`). -/
theorem fuel_schemas_headsP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfLe : CFootprint (maskedNatFree v S_drop) g K₀ f.le) (hkLe : S_drop f.le = false)
    (hfLt : CFootprint (maskedNatFree v S_drop) g K₀ f.lt_succ_self) (hkLt : S_drop f.lt_succ_self = false)
    (hfLem : CFootprint (maskedNatFree v S_drop) g K₀ f.«lemma») (hkLem : S_drop f.«lemma» = false)
    (hfSub : CFootprint (maskedNatFree v S_drop) g K₀ f.sub) (hkSub : S_drop f.sub = false)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_schemas v f).eval
      (Twin.Body.Kernel.native.Verifier.fuel_schemas v f).entry q = .ok ((some (), w), rest)) :
    ∃ G' leH ltSuccH lemH subH,
      VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧
      DenotesHead L f.le 0 leH ∧ DenotesHead L f.lt_succ_self 0 ltSuccH ∧
      DenotesHead L f.«lemma» 0 lemH ∧ DenotesHead L f.sub 0 subH :=
  fuel_schemas_headsP_parts hst hW hfLe hkLe hfLt hkLt hfLem hkLem hfSub hkSub hnext legal hcall

start_proof decides_headsP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {rel : native.Relation} {d op : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfD : CFootprint (maskedNatFree v S_drop) g K₀ d) (hkD : S_drop d = false)
    (hfOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkOp : S_drop op = false)
    (hfDec : CFootprint (maskedNatFree v S_drop) g K₀ l.decidable) (hkDec : S_drop l.decidable = false)
    (hfInt : CFootprint (maskedNatFree v S_drop) g K₀ l.intro) (hkInt : S_drop l.intro = false)
    (hfRd : CFootprint (maskedNatFree v S_drop) g K₀ l.reflects_decide) (hkRd : S_drop l.reflects_decide = false)
    (hfRefl : CFootprint (maskedNatFree v S_drop) g K₀ l.reflects) (hkRefl : S_drop l.reflects = false)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decides v l rel d op).eval
      (Twin.Body.Kernel.native.Verifier.decides v l rel d op).entry q = .ok ((some (), w), rest)) :
    ∃ G' dH opH decH introH rdH reflH,
      VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 6 ∧
      DenotesHead L d 0 dH ∧ DenotesHead L op 0 opH ∧
      DenotesHead L l.decidable 0 decH ∧ DenotesHead L l.intro 0 introH ∧
      DenotesHead L l.reflects_decide 0 rdH ∧ DenotesHead L l.reflects 0 reflH := by
  rw [Twin.Body.Kernel.native.Verifier.decides.eq_body] at hcall
  obtain ⟨⟨nat, u1⟩, _, hnat, lu1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨prop, u2⟩, _, hprop, lu2, hcall⟩ := body_bind_legal lu1 hcall
  obtain ⟨⟨⟨py, y⟩, u3⟩, _, hh1, lu3, hcall⟩ := body_bind_legal lu2 hcall
  obtain ⟨⟨⟨px, x⟩, u4⟩, _, hh2, lu4, hcall⟩ := body_bind_legal lu3 hcall
  obtain ⟨⟨e, u5⟩, _, hrel1, lu5, hcall⟩ := body_bind_legal lu4 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨ot0, u6⟩, _, hty1, lu6, hcall⟩ := body_bind_legal lu5 hcall
  cases ot0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨⟨py1, y1⟩, u7⟩, _, hh3, lu7, hcall⟩ := body_bind_legal lu6 hcall
  obtain ⟨⟨⟨px1, x1⟩, u8⟩, _, hh4, lu8, hcall⟩ := body_bind_legal lu7 hcall
  obtain ⟨⟨prop_yx, u9⟩, _, hrel2, lu9, hcall⟩ := body_bind_legal lu8 hcall
  obtain ⟨⟨dyx, u10⟩, _, hdyx, lu10, hcall⟩ := body_bind_legal lu9 hcall
  obtain ⟨⟨b, u11⟩, _, hb, lu11, hcall⟩ := body_bind_legal lu10 hcall
  obtain ⟨⟨r, u12⟩, _, hr, lu12, hcall⟩ := body_bind_legal lu11 hcall
  obtain ⟨⟨rhs, u13⟩, _, hint, lu13, hcall⟩ := body_bind_legal lu12 hcall
  obtain ⟨⟨ty, u14⟩, _, hdecd, lu14, hcall⟩ := body_bind_legal lu13 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨ot1, u15⟩, _, hhold, lu15, hcall⟩ := body_bind_legal lu14 hcall
  cases ot1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrP⟩ := v_propP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ lu1 hprop
  obtain ⟨hst3, hx3, hn3, hyB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) lu2 hh1
  obtain ⟨hst4, hx4, hn4, hxB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) lu3 hh2
  obtain ⟨hst5, hx5, hn5, heB⟩ := v_relation_rawP hst4 (termLen_mono_of_vext hst3 hst4 hx4 hyB) hxB lu4 hrel1
  have hN5 := termLen_mono_of_vext hst1 hst5 (((hx2.trans hx3).trans hx4).trans hx5) (hrN.lt hst1)
  have hP5 := termLen_mono_of_vext hst2 hst5 ((hx3.trans hx4).trans hx5) (hrP.lt hst2)
  obtain ⟨G6, hst6, hx6, hn6⟩ := v_typed_rawP hst5 hP5 heB
    (fun pr hpr => by have h1 : pr = (py, nat) ∨ pr = (px, nat) := by simpa [Array.to_slice, Array.make] using hpr
                      rcases h1 with rfl | rfl <;> exact hN5) lu5 hty1
  have hn6' : u6.next.val = v.next.val + 2 := by rw [hn6, hn5, hn4, hn3, hn2, hn1]
  obtain ⟨hst7, hx7, hn7, hy1B⟩ := v_hole_rawP hst6 (by omega) lu6 hh3
  obtain ⟨hst8, hx8, hn8, hx1B⟩ := v_hole_rawP hst7 (by omega) lu7 hh4
  have hy1_8 := termLen_mono_of_vext hst7 hst8 hx8 hy1B
  obtain ⟨hst9, hx9, hn9, hpyxB⟩ := v_relation_rawP hst8 hy1_8 hx1B lu8 hrel2
  obtain ⟨hst10, hx10, hn10, hdyxB, hscD, -⟩ :=
    v_app2_rawP hst9 (termLen_mono_of_vext hst8 hst9 hx9 hy1_8) (termLen_mono_of_vext hst8 hst9 hx9 hx1B) lu9 hdyx
  obtain ⟨hst11, hx11, hn11, hbB, hscOp, -⟩ :=
    v_app2_rawP hst10 (termLen_mono_of_vext hst8 hst10 (hx9.trans hx10) hy1_8)
      (termLen_mono_of_vext hst8 hst10 (hx9.trans hx10) hx1B) lu10 hb
  rw [Twin.Body.Kernel.native.Verifier.reflects_decide.eq_body] at hr
  obtain ⟨hst12, hx12, hn12, hrB, hscRd, -⟩ :=
    v_app2_rawP hst11 (termLen_mono_of_vext hst9 hst11 (hx10.trans hx11) hpyxB)
      (termLen_mono_of_vext hst10 hst11 hx11 hdyxB) lu11 hr
  rw [Twin.Body.Kernel.native.Verifier.intro.eq_body] at hint
  obtain ⟨⟨ci, u12a⟩, _, hci, lu12a, hint⟩ := body_bind_legal lu12 hint
  obtain ⟨si, hsi, hint⟩ := body_bind_lift_ok hint; simp only [lift] at hsi; cases Result.ok_injective hsi
  obtain ⟨hst12a, hx12a, hn12a, hciB, hscIntC⟩ := v_c_rawP hst12 lu12 hci
  have hpyx12a := termLen_mono_of_vext hst9 hst12a (((hx10.trans hx11).trans hx12).trans hx12a) hpyxB
  have hb12a := termLen_mono_of_vext hst11 hst12a (hx12.trans hx12a) hbB
  have hr12a := termLen_mono_of_vext hst12 hst12a hx12a hrB
  revert nat py1 px1 prop_yx b r rhs u13 hint lu13 u14 hdecd lu14 u15 hhold lu15 hst1 hx1 hrN hx2 hx3 hx4 hx5
    hx6 hn6' hx7 hn7 hx8 hn8 hx9 hn9 hst10 hx10 hn10 hdyxB hscD hx11 hn11 hscOp hx12 hn12 hscRd lu12a hst12a
    hx12a hn12a hciB hscIntC hpyx12a hfD hkD hfOp hkOp hfDec hkDec hfInt hkInt hfRd hkRd hfRefl hkRefl

finish_proof decides_headsP_parts := by
  obtain ⟨hst13, hx13, hn13, hrhsB, hscIntro⟩ := v_app_rawP hst12a hciB (fun a ha => by
    have h1 : a = prop_yx ∨ a = b ∨ a = r := by simpa [Array.to_slice, Array.make] using ha
    rcases h1 with rfl | rfl | rfl <;> assumption) lu12a hint
  have hscInt13 : SchemaConstArity (fun z => termCell u13.en.t.scope z.val) l.intro 0 rhs := hscIntro _ 0 (.inl hscIntC)
  have hscOp13 : SchemaConstArity (fun z => termCell u13.en.t.scope z.val) op 0 rhs :=
    hscIntro op 0 (.inr ⟨b, by simp [Array.to_slice, Array.make],
      schemaConstArity_mono (fun j z hz => (hx12.trans hx12a).cells j.val z hz) hscOp⟩)
  have hscRd13 : SchemaConstArity (fun z => termCell u13.en.t.scope z.val) l.reflects_decide 0 rhs :=
    hscIntro l.reflects_decide 0 (.inr ⟨r, by simp [Array.to_slice, Array.make],
      schemaConstArity_mono (fun j z hz => hx12a.cells j.val z hz) hscRd⟩)
  obtain ⟨hst14, hx14, hn14, htyB, hscDecApp⟩ := v_decidable_rawP hst13
    (termLen_mono_of_vext hst12a hst13 hx13 hpyx12a) lu13 hdecd
  have hx1_14 := ((((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans (hx12a.trans hx13)).trans hx14
  have hN14 := termLen_mono_of_vext' hst1 hst14
    ((((((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans (hx12a.trans hx13)).trans hx14)
    (hrN.lt hst1)
  have hdyx14 := termLen_mono_of_vext hst10 hst14 (((hx11.trans hx12).trans (hx12a.trans hx13)).trans hx14) hdyxB
  have hrhs14 := termLen_mono_of_vext hst13 hst14 hx14 hrhsB
  have hctx14 : ∀ pr ∈ (Array.make 2#usize ([(py1, nat), (px1, nat)])).to_slice.val,
      pr.2.val < Leap.Refinement.Terms.termLen u14.en.t.scope := fun pr hpr => by
    have h1 : pr = (py1, nat) ∨ pr = (px1, nat) := by simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl <;> exact hN14
  have hW14 := hst.vworld_mono hW hx1_14
  obtain ⟨dH, hdH⟩ := holds_const_arityP hst14 hW14 (cfootprint_of_vext hfD hx1_14) hkD htyB hdyx14 hrhs14 hctx14
    (.inr (.inl (schemaConstArity_mono (fun j z hz => (((hx11.trans hx12).trans (hx12a.trans hx13)).trans hx14).cells j.val z hz) hscD))) lu14 hhold
  obtain ⟨opH, hopH⟩ := holds_const_arityP hst14 hW14 (cfootprint_of_vext hfOp hx1_14) hkOp htyB hdyx14 hrhs14 hctx14
    (.inr (.inr (.inl (schemaConstArity_mono (fun j z hz => hx14.cells j.val z hz) hscOp13)))) lu14 hhold
  obtain ⟨decH, hdecH⟩ := holds_const_arityP hst14 hW14 (cfootprint_of_vext hfDec hx1_14) hkDec htyB hdyx14 hrhs14 hctx14
    (.inl hscDecApp) lu14 hhold
  obtain ⟨introH, hintroH⟩ := holds_const_arityP hst14 hW14 (cfootprint_of_vext hfInt hx1_14) hkInt htyB hdyx14 hrhs14 hctx14
    (.inr (.inr (.inl (schemaConstArity_mono (fun j z hz => hx14.cells j.val z hz) hscInt13)))) lu14 hhold
  obtain ⟨rdH, hrdH⟩ := holds_const_arityP hst14 hW14 (cfootprint_of_vext hfRd hx1_14) hkRd htyB hdyx14 hrhs14 hctx14
    (.inr (.inr (.inl (schemaConstArity_mono (fun j z hz => hx14.cells j.val z hz) hscRd13)))) lu14 hhold
  -- Check 3: reflects
  obtain ⟨G15, hst15, hx15, hn15⟩ := v_holds_rawP hst14 htyB hdyx14 hrhs14 hctx14 lu14 hhold
  have hx1_15 := hx1_14.trans hx15
  have hn15' : u15.next.val = v.next.val + 4 := by
    rw [hn15, hn14, hn13, hn12a, hn12, hn11, hn10, hn9, hn8, hn7, hn6']
  obtain ⟨⟨⟨py2, y2⟩, u16⟩, _, hh5, lu16, hcall⟩ := body_bind_legal lu15 hcall
  obtain ⟨⟨⟨px2, x2⟩, u17⟩, _, hh6, lu17, hcall⟩ := body_bind_legal lu16 hcall
  obtain ⟨⟨prop_yx1, u18⟩, _, hrel3, lu18, hcall⟩ := body_bind_legal lu17 hcall
  obtain ⟨⟨dyx1, u19⟩, _, hdyx1, lu19, hcall⟩ := body_bind_legal lu18 hcall
  obtain ⟨⟨b1, u20⟩, _, hb1, lu20, hcall⟩ := body_bind_legal lu19 hcall
  obtain ⟨⟨r1, u21⟩, _, hr1, lu21, hcall⟩ := body_bind_legal lu20 hcall
  obtain ⟨⟨ty1, u22⟩, _, hrefl1, lu22, hcall⟩ := body_bind_legal lu21 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨hst16, hx16, hn16, hy2B⟩ := v_hole_rawP hst15 (by omega) lu15 hh5
  obtain ⟨hst17, hx17, hn17, hx2B⟩ := v_hole_rawP hst16 (by omega) lu16 hh6
  have hy2_17 := termLen_mono_of_vext hst16 hst17 hx17 hy2B
  obtain ⟨hst18, hx18, hn18, hpyx1B⟩ := v_relation_rawP hst17 hy2_17 hx2B lu17 hrel3
  obtain ⟨hst19, hx19, hn19, hdyx1B, -, -⟩ :=
    v_app2_rawP hst18 (termLen_mono_of_vext hst17 hst18 hx18 hy2_17) (termLen_mono_of_vext hst17 hst18 hx18 hx2B) lu18 hdyx1
  obtain ⟨hst20, hx20, hn20, hb1B, -, -⟩ :=
    v_app2_rawP hst19 (termLen_mono_of_vext hst17 hst19 (hx18.trans hx19) hy2_17)
      (termLen_mono_of_vext hst17 hst19 (hx18.trans hx19) hx2B) lu19 hb1
  rw [Twin.Body.Kernel.native.Verifier.reflects_decide.eq_body] at hr1
  obtain ⟨hst21, hx21, hn21, hr1B, -, -⟩ :=
    v_app2_rawP hst20 (termLen_mono_of_vext hst18 hst20 (hx19.trans hx20) hpyx1B)
      (termLen_mono_of_vext hst19 hst20 hx20 hdyx1B) lu20 hr1
  rw [Twin.Body.Kernel.native.Verifier.reflects.eq_body] at hrefl1
  obtain ⟨hst22, hx22, hn22, hty1B, hscRefl, -⟩ :=
    v_app2_rawP hst21 (termLen_mono_of_vext hst20 hst21 hx21 hb1B)
      (termLen_mono_of_vext hst18 hst21 ((hx19.trans hx20).trans hx21) hpyx1B) lu21 hrefl1
  have hx15_22 := (((((hx16.trans hx17).trans hx18).trans hx19).trans hx20).trans hx21).trans hx22
  have hx1_22 := hx1_15.trans hx15_22
  have hN22 := termLen_mono_of_vext' hst1 hst22
    (((((((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans (hx12a.trans hx13)).trans (hx14.trans hx15)).trans hx15_22)
    (hrN.lt hst1)
  obtain ⟨reflH, hreflH⟩ := typed_const_arityP hst22 (hst.vworld_mono hW hx1_22) (cfootprint_of_vext hfRefl hx1_22) hkRefl
    hty1B (termLen_mono_of_vext hst21 hst22 hx22 hr1B)
    (fun pr hpr => by have h1 : pr = (py2, nat) ∨ pr = (px2, nat) := by simpa [Array.to_slice, Array.make] using hpr
                      rcases h1 with rfl | rfl <;> exact hN22)
    (.inl hscRefl) lu22 hcall
  obtain ⟨G23, hst23, hx23, hn23⟩ := v_typed_rawP hst22 hty1B (termLen_mono_of_vext hst21 hst22 hx22 hr1B)
    (fun pr hpr => by have h1 : pr = (py2, nat) ∨ pr = (px2, nat) := by simpa [Array.to_slice, Array.make] using hpr
                      rcases h1 with rfl | rfl <;> exact hN22) lu22 hcall
  exact ⟨G23, dH, opH, decH, introH, rdH, reflH, hst23, hx1_22.trans hx23,
    by rw [hn23, hn22, hn21, hn20, hn19, hn18, hn17, hn16, hn15'],
    hdH, hopH, hdecH, hintroH, hrdH, hreflH⟩

/-- Extract `DenotesHead` witnesses for `d`, `op`, `l.decidable`, `l.intro`, `l.reflects_decide`,
and `l.reflects` (all arity 0) from a successful Twin `Verifier.decides` run (reused in `FixOps.lean`). -/
theorem decides_headsP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {rel : native.Relation} {d op : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfD : CFootprint (maskedNatFree v S_drop) g K₀ d) (hkD : S_drop d = false)
    (hfOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkOp : S_drop op = false)
    (hfDec : CFootprint (maskedNatFree v S_drop) g K₀ l.decidable) (hkDec : S_drop l.decidable = false)
    (hfInt : CFootprint (maskedNatFree v S_drop) g K₀ l.intro) (hkInt : S_drop l.intro = false)
    (hfRd : CFootprint (maskedNatFree v S_drop) g K₀ l.reflects_decide) (hkRd : S_drop l.reflects_decide = false)
    (hfRefl : CFootprint (maskedNatFree v S_drop) g K₀ l.reflects) (hkRefl : S_drop l.reflects = false)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decides v l rel d op).eval
      (Twin.Body.Kernel.native.Verifier.decides v l rel d op).entry q = .ok ((some (), w), rest)) :
    ∃ G' dH opH decH introH rdH reflH,
      VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 6 ∧
      DenotesHead L d 0 dH ∧ DenotesHead L op 0 opH ∧
      DenotesHead L l.decidable 0 decH ∧ DenotesHead L l.intro 0 introH ∧
      DenotesHead L l.reflects_decide 0 rdH ∧ DenotesHead L l.reflects 0 reflH :=
  decides_headsP_parts hst hW hfD hkD hfOp hkOp hfDec hkDec hfInt hkInt hfRd hkRd hfRefl hkRefl hnext legal hcall

start_proof dite_schemas_headsP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfDite : CFootprint (maskedNatFree v S_drop) g K₀ l.dite) (hkDite : S_drop l.dite = false)
    (hfFalse : CFootprint (maskedNatFree v S_drop) g K₀ l.false_) (hkFalse : S_drop l.false_ = false)
    (hnext : v.next.val + 4 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.dite_schemas v l).eval
      (Twin.Body.Kernel.native.Verifier.dite_schemas v l).entry q = .ok ((some (), w), rest)) :
    ∃ diteH falseH, DenotesHead L l.dite 1 diteH ∧ DenotesHead L l.false_ 0 falseH := by
  rw [Twin.Body.Kernel.native.Verifier.dite_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨prop, v2⟩, _, hprop, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨o0, hbt, hcall⟩ := body_bind_lift_ok hcall
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rename_i bty
  obtain ⟨⟨b, v3⟩, _, hb, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pp, p⟩, v4⟩, _, hh1, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨⟨pd, d⟩, v5⟩, _, hh2, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨⟨pt, t⟩, v6⟩, _, hh3, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨⟨pe, e⟩, v7⟩, _, hh4, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨dp, v8⟩, _, hdp, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨tt1, v9⟩, _, htt, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨np, v10⟩, _, hnp, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨⟨et, v11⟩, _, het, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨⟨x, v12⟩, _, hdite, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o1, v13⟩, _, hty1, _, hcall⟩ := body_bind_legal l12 hcall
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrP⟩ := v_propP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hprop
  obtain ⟨hst3, hx3, hn3, -, -⟩ := v_c_rawP hst2 l2 hb
  obtain ⟨hst4, hx4, hn4, hpB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) l3 hh1
  obtain ⟨hst5, hx5, hn5, hdB⟩ := v_hole_rawP hst4 (by rw [hn4, hn3, hn2, hn1]; omega) l4 hh2
  obtain ⟨hst6, hx6, hn6, htB⟩ := v_hole_rawP hst5 (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hh3
  obtain ⟨hst7, hx7, hn7, heB⟩ := v_hole_rawP hst6 (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hh4
  have hx17 := (((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7
  have hp7 := termLen_mono_of_vext hst4 hst7 ((hx5.trans hx6).trans hx7) hpB
  -- dp = decidable p
  obtain ⟨hst8, hx8, hn8, hdpB⟩ : VState G Δ v8 ∧ VExt v7 v8 ∧ v8.next = v7.next ∧
      dp.val < Leap.Refinement.Terms.termLen v8.en.t.scope := by
    rw [Twin.Body.Kernel.native.Verifier.decidable.eq_body] at hdp
    obtain ⟨⟨cd, va⟩, _, hcd, la, hdp⟩ := body_bind_legal l7 hdp
    obtain ⟨sa, hsa, hdp⟩ := body_bind_lift_ok hdp; simp only [lift] at hsa; cases Result.ok_injective hsa
    obtain ⟨hsta, hxa, hna, hcdB, -⟩ := v_c_rawP hst7 l7 hcd
    obtain ⟨hstb, hxb, hnb, hdpB, -⟩ := v_app_rawP hsta hcdB (fun z hz => by
      have h1 : z = p := by simpa [Array.to_slice, Array.make] using hz
      subst h1; exact termLen_mono_of_vext hst7 hsta hxa hp7) la hdp
    exact ⟨hstb, hxa.trans hxb, hnb.trans hna, hdpB⟩
  revert nat prop pp p pd d pt t pe e dp l8 tt1 v9 htt l9 np v10 hnp l10 et v11 het l11 x v12 hdite l12 hty1
    hst1 hrN hst2 hx2 hrP hx3 hx4 hst5 hx5 hdB hst6 hx6 htB hst7 hx7 heB hx17 hp7 hfDite hkDite hfFalse
    hkFalse hst8 hx8 hn8

private theorem v_not_rawP {G : Ghost} {Δ : Layered.Nbe.Ctx} {v v' : native.Verifier} {l : native.Logic}
    {p np : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hp : p.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.not v l p).eval
      (Twin.Body.Kernel.native.Verifier.not v l p).entry q = .ok ((np, v'), rest)) :
    VState G Δ v' ∧ VExt v v' ∧ v'.next = v.next ∧
      np.val < Leap.Refinement.Terms.termLen v'.en.t.scope ∧
      SchemaConstArity (fun z => termCell v'.en.t.scope z.val) l.false_ 0 np := by
  rw [Twin.Body.Kernel.native.Verifier.not.eq_body] at hcall
  obtain ⟨⟨cf, va⟩, _, hcf, la, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨hsta, hxa, hna, hcfB, hscC⟩ := v_c_rawP hst legal hcf
  obtain ⟨hstb, hxb, hnb, hnpB, hscArr⟩ := v_arrow_rawP hsta
    (termLen_mono_of_vext hst hsta hxa hp) hcfB la hcall
  exact ⟨hstb, hxa.trans hxb, hnb.trans hna, hnpB, hscArr _ 0 (.inr hscC)⟩

resume_proof dite_schemas_headsP_parts := by
  have hN8 := termLen_mono_of_vext hst1 hst8 ((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8) (hrN.lt hst1)
  obtain ⟨hst9, hx9, _, httB, -⟩ := v_arrow_rawP hst8 (termLen_mono_of_vext hst7 hst8 hx8 hp7) hN8 l8 htt
  obtain ⟨hst10, hx10, hn10, hnpB, hscF10⟩ :=
    v_not_rawP hst9 (termLen_mono_of_vext hst7 hst9 (hx8.trans hx9) hp7) l9 hnp
  obtain ⟨hst11, hx11, hn11, hetB, hscEt⟩ :=
    v_arrow_rawP hst10 hnpB (termLen_mono_of_vext hst8 hst10 (hx9.trans hx10) hN8) l10 het
  have hscF11 : SchemaConstArity (fun z => termCell v11.en.t.scope z.val) l.false_ 0 et := hscEt _ 0 (.inl hscF10)
  -- x = dite p d t e = app (c1 l.dite 1) [nat, p, d, t, e]
  revert hN8 hst9 hx9 httB hst11 hx11 hetB hscF11 hn10 hn11

resume_proof dite_schemas_headsP_parts := by
  obtain ⟨hst12, hx12, hn12, hxB, hscDite⟩ : VState G Δ v12 ∧ VExt v11 v12 ∧ v12.next = v11.next ∧
      x.val < Leap.Refinement.Terms.termLen v12.en.t.scope ∧
      SchemaConstArity (fun z => termCell v12.en.t.scope z.val) l.dite 1 x := by
    rw [Twin.Body.Kernel.native.Verifier.dite.eq_body] at hdite
    obtain ⟨⟨cd, va⟩, _, hcd, la, hdite⟩ := body_bind_legal l11 hdite
    obtain ⟨⟨nt, vb⟩, _, hnt, lb, hdite⟩ := body_bind_legal la hdite
    obtain ⟨sd, hsd, hdite⟩ := body_bind_lift_ok hdite; simp only [lift] at hsd; cases Result.ok_injective hsd
    obtain ⟨hsta, hxa, hna, hcdB, hscC1⟩ := v_c1_rawP hst11 l11 hcd
    rw [Twin.Body.Kernel.native.Verifier.impl.nat.eq_body] at hnt
    obtain ⟨hstb, hxb, hnb, hntB, -⟩ := v_c_rawP hsta la hnt
    have hxab := hxa.trans hxb
    have hx7_11 := ((hx8.trans hx9).trans hx10).trans hx11
    obtain ⟨hstc, hxc, hnc, hxB, hscApp⟩ := v_app_rawP hstb (termLen_mono_of_vext hsta hstb hxb hcdB) (fun z hz => by
      have h1 : z = nt ∨ z = p ∨ z = d ∨ z = t ∨ z = e := by simpa [Array.to_slice, Array.make] using hz
      rcases h1 with rfl | rfl | rfl | rfl | rfl
      · exact hntB
      · exact termLen_mono_of_vext hst7 hstb (hx7_11.trans hxab) hp7
      · exact termLen_mono_of_vext hst5 hstb (((hx6.trans hx7).trans hx7_11).trans hxab) hdB
      · exact termLen_mono_of_vext hst6 hstb ((hx7.trans hx7_11).trans hxab) htB
      · exact termLen_mono_of_vext hst7 hstb (hx7_11.trans hxab) heB) lb hdite
    exact ⟨hstc, hxab.trans hxc, by rw [hnc, hnb, hna], hxB,
      hscApp _ 1 (.inl (schemaConstArity_mono (fun j z hz => hxb.cells j.val z hz) hscC1))⟩
  revert hst12 hx12 hn12 hxB hscDite

finish_proof dite_schemas_headsP_parts := by
  have hx1_12 := hx17.trans ((((hx8.trans hx9).trans hx10).trans hx11).trans hx12)
  have hN12 := termLen_mono_of_vext hst8 hst12 (((hx9.trans hx10).trans hx11).trans hx12) hN8
  have hP12 := termLen_mono_of_vext hst2 hst12
    ((((((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans (hx11.trans hx12)) (hrP.lt hst2)
  have hctx12 : ∀ pr ∈ (Array.make 4#usize ([(pp, prop), (pd, dp), (pt, tt1), (pe, et)])).to_slice.val,
      pr.2.val < Leap.Refinement.Terms.termLen v12.en.t.scope := fun pr hpr => by
    have h1 : pr = (pp, prop) ∨ pr = (pd, dp) ∨ pr = (pt, tt1) ∨ pr = (pe, et) := by
      simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl | rfl | rfl
    · exact hP12
    · exact termLen_mono_of_vext hst8 hst12 (((hx9.trans hx10).trans hx11).trans hx12) hdpB
    · exact termLen_mono_of_vext hst9 hst12 ((hx10.trans hx11).trans hx12) httB
    · exact termLen_mono_of_vext hst11 hst12 hx12 hetB
  have hW12 := hst.vworld_mono hW hx1_12
  obtain ⟨diteH, hditeH⟩ := typed_const_arityP hst12 hW12 (cfootprint_of_vext hfDite hx1_12) hkDite
    hN12 hxB hctx12 (.inr (.inl hscDite)) l12 hty1
  obtain ⟨falseH, hfalseH⟩ := typed_const_arityP hst12 hW12 (cfootprint_of_vext hfFalse hx1_12) hkFalse
    hN12 hxB hctx12 (.inr (.inr ⟨(pe, et), by simp [Array.to_slice, Array.make],
      schemaConstArity_mono (fun j z hz => hx12.cells j.val z hz) hscF11⟩)) l12 hty1
  exact ⟨diteH, falseH, hditeH, hfalseH⟩

/-- Extract `DenotesHead` witnesses for `l.dite` (arity **1**) and `l.false_` (arity **0**)
from Check 1 of a successful Twin `Verifier.dite_schemas` run (reused in `FixOps.lean`). -/
theorem dite_schemas_headsP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfDite : CFootprint (maskedNatFree v S_drop) g K₀ l.dite) (hkDite : S_drop l.dite = false)
    (hfFalse : CFootprint (maskedNatFree v S_drop) g K₀ l.false_) (hkFalse : S_drop l.false_ = false)
    (hnext : v.next.val + 4 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.dite_schemas v l).eval
      (Twin.Body.Kernel.native.Verifier.dite_schemas v l).entry q = .ok ((some (), w), rest)) :
    ∃ diteH falseH, DenotesHead L l.dite 1 diteH ∧ DenotesHead L l.false_ 0 falseH :=
  dite_schemas_headsP_parts hst hW hfDite hkDite hfFalse hkFalse hnext legal hcall

private theorem v_on_positive_rawP {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {v7 v8 : native.Verifier} {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {r : native.Recursion} {x y t : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst7 : VState G Δ v7) (hW7 : VWorld v7 S_drop g K₀ L P Bl)
    (hx7 : x.val < Leap.Refinement.Terms.termLen v7.en.t.scope)
    (hy7 : y.val < Leap.Refinement.Terms.termLen v7.en.t.scope)
    (hnext : v7.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (ht : (Twin.Body.Kernel.native.Verifier.on_positive v7 f r x y).eval
      (Twin.Body.Kernel.native.Verifier.on_positive v7 f r x y).entry q = .ok ((t, v8), rest)) :
    VState G Δ v8 ∧ VExt v7 v8 ∧ v8.next.val = v7.next.val + 1 ∧
      t.val < Leap.Refinement.Terms.termLen v8.en.t.scope ∧
      SchemaConstArity (fun z => termCell v8.en.t.scope z.val) r.go 0 t := by
  rw [Twin.Body.Kernel.native.Verifier.on_positive.eq_body] at ht
  obtain ⟨⟨one', va⟩, _, hone', la, ht⟩ := body_bind_legal legal ht
  obtain ⟨⟨⟨pp, pv⟩, vb⟩, _, hhp, lb, ht⟩ := body_bind_legal la ht
  obtain ⟨⟨dom, vc⟩, _, hdom, lc, ht⟩ := body_bind_legal lb ht
  obtain ⟨⟨sx, vd⟩, _, hsx, ld, ht⟩ := body_bind_legal lc ht
  obtain ⟨⟨lt, ve⟩, _, hlt, le, ht⟩ := body_bind_legal ld ht
  obtain ⟨⟨body, vf⟩, _, hgo, lf, ht⟩ := body_bind_legal le ht
  obtain ⟨hsta, hxa, hna, hrOne'⟩ := v_litP (ps := List.nil) (Γ := .nil) hst7 hW7 ⟨List.nodup_nil, by simp⟩ legal hone'
  obtain ⟨hstb, hxb, hnb, hpvB⟩ := v_hole_rawP hsta (by rw [hna]; omega) la hhp
  have hyb := termLen_mono_of_vext hst7 hstb (hxa.trans hxb) hy7
  obtain ⟨hstc, hxc, hnc, hdomB, -, -⟩ := v_le_rawP hstb (termLen_mono_of_vext hsta hstb hxb (hrOne'.lt hsta)) hyb lb hdom
  have hxcB := termLen_mono_of_vext hst7 hstc ((hxa.trans hxb).trans hxc) hx7
  obtain ⟨hstd, hxd, hnd, hsxB⟩ := v_succ_rawP hstc hxcB lc hsx
  obtain ⟨hste, hxe, hne, hltB⟩ : VState G Δ ve ∧ VExt vd ve ∧ ve.next = vd.next ∧
      lt.val < Leap.Refinement.Terms.termLen ve.en.t.scope := by
    rw [Twin.Body.Kernel.native.Verifier.lt_succ_self.eq_body] at hlt
    obtain ⟨⟨cl, vm⟩, _, hcl, lm, hlt⟩ := body_bind_legal ld hlt
    obtain ⟨sm, hsm, hlt⟩ := body_bind_lift_ok hlt; simp only [lift] at hsm; cases Result.ok_injective hsm
    obtain ⟨hstm, hxm, hnm, hclB, -⟩ := v_c_rawP hstd ld hcl
    obtain ⟨hste, hxe, hne, hltB, -⟩ := v_app_rawP hstm hclB (fun z hz => by
      have h1 : z = x := by simpa [Array.to_slice, Array.make] using hz
      subst h1; exact termLen_mono_of_vext hstc hstm (hxd.trans hxm) hxcB) lm hlt
    exact ⟨hste, hxm.trans hxe, hne.trans hnm, hltB⟩
  obtain ⟨hstf, hxf, hnf, hbodyB, hscGoF⟩ : VState G Δ vf ∧ VExt ve vf ∧ vf.next = ve.next ∧
      body.val < Leap.Refinement.Terms.termLen vf.en.t.scope ∧
      SchemaConstArity (fun z => termCell vf.en.t.scope z.val) r.go 0 body := by
    rw [Twin.Body.Kernel.native.Verifier.go.eq_body] at hgo
    obtain ⟨⟨cg, vm⟩, _, hcg, lm, hgo⟩ := body_bind_legal le hgo
    obtain ⟨sm, hsm, hgo⟩ := body_bind_lift_ok hgo; simp only [lift] at hsm; cases Result.ok_injective hsm
    obtain ⟨hstm, hxm, hnm, hcgB, hscG⟩ := v_c_rawP hste le hcg
    obtain ⟨hstf, hxf, hnf, hbodyB, hscApp⟩ := v_app_rawP hstm hcgB (fun z hz => by
      have h1 : z = y ∨ z = pv ∨ z = sx ∨ z = x ∨ z = lt := by simpa [Array.to_slice, Array.make] using hz
      rcases h1 with rfl | rfl | rfl | rfl | rfl
      · exact termLen_mono_of_vext hstb hstm (((hxc.trans hxd).trans hxe).trans hxm) hyb
      · exact termLen_mono_of_vext hstb hstm (((hxc.trans hxd).trans hxe).trans hxm) hpvB
      · exact termLen_mono_of_vext hstd hstm (hxe.trans hxm) hsxB
      · exact termLen_mono_of_vext hstc hstm ((hxd.trans hxe).trans hxm) hxcB
      · exact termLen_mono_of_vext hste hstm hxm hltB) lm hgo
    exact ⟨hstf, hxm.trans hxf, hnf.trans hnm, hbodyB, hscApp _ 0 (.inl hscG)⟩
  have hdomF := termLen_mono_of_vext hstc hstf ((hxd.trans hxe).trans hxf) hdomB
  obtain ⟨hst8, hx8, hn8, htB, hscLam⟩ := v_lam_rawP hstf hdomF hbodyB lf ht
  exact ⟨hst8, (((((hxa.trans hxb).trans hxc).trans hxd).trans hxe).trans hxf).trans hx8,
    by rw [hn8, hnf, hne, hnd, hnc, hnb, hna], htB, hscLam _ 0 hscGoF⟩

start_proof fuel_entry_schemas_headsP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {l : native.Logic} {r : native.Recursion}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfEntry : CFootprint (maskedNatFree v S_drop) g K₀ r.entry) (hkEntry : S_drop r.entry = false)
    (hfGo : CFootprint (maskedNatFree v S_drop) g K₀ r.go) (hkGo : S_drop r.go = false)
    (hnext : v.next.val + 3 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_entry_schemas v f l r).eval
      (Twin.Body.Kernel.native.Verifier.fuel_entry_schemas v f l r).entry q = .ok ((some (), w), rest)) :
    ∃ entryH goH, DenotesHead L r.entry 0 entryH ∧ DenotesHead L r.go 0 goH := by
  rw [Twin.Body.Kernel.native.Verifier.fuel_entry_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨one, v2⟩, _, hone, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨px, x⟩, v3⟩, _, hh1, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨py, y⟩, v4⟩, _, hh2, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨lhs, v5⟩, _, hlhs, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨p, v6⟩, _, hp, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨d, v7⟩, _, hd, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨t, v8⟩, _, ht, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨e, v9⟩, _, he, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨rhs, v10⟩, _, hdite, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o0, v11⟩, _, hhold, _, hcall⟩ := body_bind_legal l10 hcall
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrOne⟩ := v_litP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hone
  obtain ⟨hst3, hx3, hn3, hxB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) l2 hh1
  obtain ⟨hst4, hx4, hn4, hyB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) l3 hh2
  have hx4B := termLen_mono_of_vext hst3 hst4 hx4 hxB
  obtain ⟨hst5, hx5, hn5, hlhsB, hscEntry, -⟩ := v_app2_rawP hst4 hx4B hyB l4 hlhs
  have hOne5 := termLen_mono_of_vext hst2 hst5 ((hx3.trans hx4).trans hx5) (hrOne.lt hst2)
  have hy5 := termLen_mono_of_vext hst4 hst5 hx5 hyB
  obtain ⟨hst6, hx6, hn6, hpB, -, -⟩ := v_le_rawP hst5 hOne5 hy5 l5 hp
  obtain ⟨hst7, hx7, hn7, hdB, -, -⟩ :=
    v_app2_rawP hst6 (termLen_mono_of_vext hst5 hst6 hx6 hOne5) (termLen_mono_of_vext hst5 hst6 hx6 hy5) l6 hd
  have hx17 := (((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7
  obtain ⟨hst8, hx8, hn8, htB, hscGo⟩ :=
    v_on_positive_rawP hst7 (hst.vworld_mono hW hx17)
      (termLen_mono_of_vext hst4 hst7 ((hx5.trans hx6).trans hx7) hx4B)
      (termLen_mono_of_vext hst5 hst7 (hx6.trans hx7) hy5)
      (by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l7 ht
  -- e = on_zero x y
  revert nat px py p d t v8 l8 e v9 he l9 rhs v10 hdite l10 hhold hst1 hrN hx2 hx3 hst4 hx4 hx4B hst5 hx5
    hlhsB hscEntry hy5 hst6 hx6 hpB hst7 hx7 hdB hx17 hfEntry hkEntry hfGo hkGo

resume_proof fuel_entry_schemas_headsP_parts := by
  obtain ⟨hst9, hx9, hn9, heB⟩ : VState G Δ v9 ∧ VExt v8 v9 ∧ v9.next = v8.next ∧
      e.val < Leap.Refinement.Terms.termLen v9.en.t.scope := by
    rw [Twin.Body.Kernel.native.Verifier.on_zero.eq_body] at he
    obtain ⟨⟨one', va⟩, _, hone', la, he⟩ := body_bind_legal l8 he
    obtain ⟨⟨dom, vb⟩, _, hdom, lb, he⟩ := body_bind_legal la he
    obtain ⟨⟨dom1, vc⟩, _, hdom1, lc, he⟩ := body_bind_legal lb he
    obtain ⟨⟨body, vd⟩, _, hbc, ld, he⟩ := body_bind_legal lc he
    obtain ⟨hsta, hxa, hna, hrOne'⟩ := v_litP (ps := List.nil) (Γ := .nil) hst8 (hst.vworld_mono hW (hx17.trans hx8)) ⟨List.nodup_nil, by simp⟩ l8 hone'
    obtain ⟨hstb, hxb, hnb, hdomB, -, -⟩ :=
      v_le_rawP hsta (hrOne'.lt hsta) (termLen_mono_of_vext hst5 hsta (((hx6.trans hx7).trans hx8).trans hxa) hy5) la hdom
    obtain ⟨hstc, hxc, hnc, hdom1B⟩ : VState G Δ vc ∧ VExt vb vc ∧ vc.next = vb.next ∧
        dom1.val < Leap.Refinement.Terms.termLen vc.en.t.scope := by
      rw [Twin.Body.Kernel.native.Verifier.not.eq_body] at hdom1
      obtain ⟨⟨cf, vm⟩, _, hcf, lm, hdom1⟩ := body_bind_legal lb hdom1
      obtain ⟨hstm, hxm, hnm, hcfB, -⟩ := v_c_rawP hstb lb hcf
      obtain ⟨hstc, hxc, hnc, hdom1B, -⟩ := v_arrow_rawP hstm (termLen_mono_of_vext hstb hstm hxm hdomB) hcfB lm hdom1
      exact ⟨hstc, hxm.trans hxc, hnc.trans hnm, hdom1B⟩
    obtain ⟨hstd, hxd, hnd, hbodyB⟩ : VState G Δ vd ∧ VExt vc vd ∧ vd.next = vc.next ∧
        body.val < Leap.Refinement.Terms.termLen vd.en.t.scope := by
      rcases r with ⟨rgo, rent, rdiv⟩
      cases rdiv with
      | true =>
        rw [Twin.Body.Kernel.native.Verifier.base_case.eq_body, dite_eq_left (by rfl)] at hbc
        rw [Twin.Body.Kernel.native.Verifier.impl.zero.eq_body] at hbc
        obtain ⟨hstd, hxd, hnd, hbodyB, -⟩ := v_c_rawP hstc lc hbc
        exact ⟨hstd, hxd, hnd, hbodyB⟩
      | false =>
        rw [Twin.Body.Kernel.native.Verifier.base_case.eq_body, dite_eq_right (by simp)] at hbc
        obtain ⟨fin, _⟩ := body_lift_ok hbc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨hstc, VExt.refl _, rfl,
          termLen_mono_of_vext hst4 hstc ((((hx5.trans hx6).trans hx7).trans hx8).trans ((hxa.trans hxb).trans hxc)) hx4B⟩
    obtain ⟨hst9, hx9, hn9, heB, -⟩ := v_konst_rawP hstd (termLen_mono_of_vext hstc hstd hxd hdom1B) hbodyB ld he
    exact ⟨hst9, (((hxa.trans hxb).trans hxc).trans hxd).trans hx9, by rw [hn9, hnd, hnc, hnb, hna], heB⟩
  -- rhs = dite p d t e (contains t, hence r.go!)
  revert hst9 hx9 hn9 heB

finish_proof fuel_entry_schemas_headsP_parts := by
  obtain ⟨hst10, hx10, -, hrhsB, hscGo10⟩ : VState G Δ v10 ∧ VExt v9 v10 ∧ v10.next = v9.next ∧
      rhs.val < Leap.Refinement.Terms.termLen v10.en.t.scope ∧
      SchemaConstArity (fun z => termCell v10.en.t.scope z.val) r.go 0 rhs := by
    rw [Twin.Body.Kernel.native.Verifier.dite.eq_body] at hdite
    obtain ⟨⟨cd, va⟩, _, hcd, la, hdite⟩ := body_bind_legal l9 hdite
    obtain ⟨⟨nt, vb⟩, _, hnt, lb, hdite⟩ := body_bind_legal la hdite
    obtain ⟨sd, hsd, hdite⟩ := body_bind_lift_ok hdite; simp only [lift] at hsd; cases Result.ok_injective hsd
    obtain ⟨hsta, hxa, hna, hcdB, -⟩ := v_c1_rawP hst9 l9 hcd
    rw [Twin.Body.Kernel.native.Verifier.impl.nat.eq_body] at hnt
    obtain ⟨hstb, hxb, hnb, hntB, -⟩ := v_c_rawP hsta la hnt
    have hxab := hxa.trans hxb
    obtain ⟨hstc, hxc, hnc, hrhsB, hscApp⟩ := v_app_rawP hstb (termLen_mono_of_vext hsta hstb hxb hcdB) (fun z hz => by
      have h1 : z = nt ∨ z = p ∨ z = d ∨ z = t ∨ z = e := by simpa [Array.to_slice, Array.make] using hz
      rcases h1 with rfl | rfl | rfl | rfl | rfl
      · exact hntB
      · exact termLen_mono_of_vext hst6 hstb (((hx7.trans hx8).trans hx9).trans hxab) hpB
      · exact termLen_mono_of_vext hst7 hstb ((hx8.trans hx9).trans hxab) hdB
      · exact termLen_mono_of_vext hst8 hstb (hx9.trans hxab) htB
      · exact termLen_mono_of_vext hst9 hstb hxab heB) lb hdite
    exact ⟨hstc, hxab.trans hxc, by rw [hnc, hnb, hna], hrhsB,
      hscApp r.go 0 (.inr ⟨t, by simp [Array.to_slice, Array.make],
        schemaConstArity_mono (fun j z hz => (hx9.trans hxab).cells j.val z hz) hscGo⟩)⟩
  have hx1_10 := hx17.trans ((hx8.trans hx9).trans hx10)
  have hN10 := termLen_mono_of_vext hst1 hst10
    ((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10) (hrN.lt hst1)
  have hlhs10 := termLen_mono_of_vext hst5 hst10 ((((hx6.trans hx7).trans hx8).trans hx9).trans hx10) hlhsB
  have hctx10 : ∀ pr ∈ (Array.make 2#usize ([(px, nat), (py, nat)])).to_slice.val,
      pr.2.val < Leap.Refinement.Terms.termLen v10.en.t.scope := fun pr hpr => by
    have h1 : pr = (px, nat) ∨ pr = (py, nat) := by simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl <;> exact hN10
  have hW10 := hst.vworld_mono hW hx1_10
  obtain ⟨entryH, hentryH⟩ := holds_const_arityP hst10 hW10 (cfootprint_of_vext hfEntry hx1_10) hkEntry
    hN10 hlhs10 hrhsB hctx10
    (.inr (.inl (schemaConstArity_mono (fun j z hz => ((((hx6.trans hx7).trans hx8).trans hx9).trans hx10).cells j.val z hz) hscEntry)))
    l10 hhold
  obtain ⟨goH, hgoH⟩ := holds_const_arityP hst10 hW10 (cfootprint_of_vext hfGo hx1_10) hkGo
    hN10 hlhs10 hrhsB hctx10 (.inr (.inr (.inl hscGo10))) l10 hhold
  exact ⟨entryH, goH, hentryH, hgoH⟩

/-- Extract `DenotesHead` witnesses for `r.entry` and `r.go` (both arity 0) from Check 1 of
a successful Twin `Verifier.fuel_entry_schemas` run. -/
theorem fuel_entry_schemas_headsP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {l : native.Logic} {r : native.Recursion}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfEntry : CFootprint (maskedNatFree v S_drop) g K₀ r.entry) (hkEntry : S_drop r.entry = false)
    (hfGo : CFootprint (maskedNatFree v S_drop) g K₀ r.go) (hkGo : S_drop r.go = false)
    (hnext : v.next.val + 3 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_entry_schemas v f l r).eval
      (Twin.Body.Kernel.native.Verifier.fuel_entry_schemas v f l r).entry q = .ok ((some (), w), rest)) :
    ∃ entryH goH, DenotesHead L r.entry 0 entryH ∧ DenotesHead L r.go 0 goH :=
  fuel_entry_schemas_headsP_parts hst hW hfEntry hkEntry hfGo hkGo hnext legal hcall

/-! ### 6. Fuel-recursion and modulo schema verifiers -/

start_proof verifier_fuel_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_schemas v f).eval
      (Twin.Body.Kernel.native.Verifier.fuel_schemas v f).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧ FuelSchC P Fh := by
  rw [Twin.Body.Kernel.native.Verifier.fuel_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨prop, v2⟩, _, hprop, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨px, x⟩, v3⟩, _, hh1, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pf, fuel⟩, v4⟩, _, hh2, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨e, v5⟩, _, hlt1, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o0, v6⟩, _, hty1, l6, hcall⟩ := body_bind_legal l5 hcall
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrP⟩ := v_propP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hprop
  obtain ⟨hst3, hx3, -, -, hn3, hl1, hrX⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst2 ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) l2 hh1
  obtain ⟨hst4, hx4, -, hf2, hn4, hl2, hrFu⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px]) (Γ := tele1 P.N) (D := P.N) hst3 ⟨by simp, by simpa using hl1⟩ (by rw [hn3, hn2, hn1]; omega) l3 hh2
  have hx14 := ((hx1.trans hx2).trans hx3).trans hx4
  have hrX4 := VRead.wkVar (hrX.mono hx4) hf2 hl2 (tele2 P.N P.N)
  obtain ⟨hst5, hx5, hn5, hrE⟩ := v_ltP hst4 (hst.vworld_mono hW hx14) (hF.of_vext hx14) hrX4 hrFu l4 hlt1
  have hx15 := hx14.trans hx5
  have hl1_5 : px.val < v5.next.val := Nat.lt_of_lt_of_le hl1 (hx4.trans hx5).nextLe
  have hl2_5 : pf.val < v5.next.val := Nat.lt_of_lt_of_le hl2 hx5.nextLe
  revert nat prop px pf v5 l5 v6 hty1 l6 hn1 hrN hx2 hn2 hrP hx3 hn3 hx4 hf2 hn4 hx14 hst5 hx5 hn5 hrE hx15
    hl1_5 hl2_5

resume_proof verifier_fuel_schemas_soundP_parts := by
  have hnd2 : ([px, pf] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  have hrN5 := hrN.mono (((hx2.trans hx3).trans hx4).trans hx5)
  have htele1 : VTeles L v5 S_drop g K₀ ([(px, nat), (pf, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hl1_5 hrN5)
      (by simpa using hf2) hl2_5 (hrN5.wkClosed _ (List.nodup_singleton _) (by simpa using hl1_5))
  have hrP5 : VRead L v5 S_drop g K₀ ([px, pf]) (tele2 P.N P.N) prop Model.Native.prop :=
    (hrP.mono ((hx3.trans hx4).trans hx5)).wkClosed _ hnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  obtain ⟨G6, hst6, hx6, hn6, hLtCongr⟩ := typed_listCheck (Γ := tele2 P.N P.N) (T := Model.Native.prop)
    hst5 (hst.vworld_mono hW hx15) (by rfl) (by rfl) (htele1) (by exact hrP5) (by exact hrE) l5 hty1 rfl
  have hx16 := hx15.trans hx6
  have hn6' : v6.next.val = v.next.val + 2 := by rw [hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2: lt_succ_self (1 hole)
  revert hrN5 hst6 hx6 hLtCongr hx16 hn6'

resume_proof verifier_fuel_schemas_soundP_parts := by
  obtain ⟨⟨⟨px1, x1⟩, v7⟩, _, hh3, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨e1, v8⟩, _, hlts, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨sx, v9⟩, _, hsx, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨ty, v10⟩, _, hle2, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o1, v11⟩, _, hty2, l11, hcall⟩ := body_bind_legal l10 hcall
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst7, hx7, -, -, hn7, hm1, hrX1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst6 ⟨List.nodup_nil, by simp⟩ (by omega) l6 hh3
  obtain ⟨hst8, hx8, hn8, hrE1⟩ := v_lt_succ_selfP hst7 (hF.of_vext (hx16.trans hx7)) hrX1 l7 hlts
  obtain ⟨hst9, hx9, hn9, hrSX⟩ := v_succP hst8 (hst.vworld_mono hW ((hx16.trans hx7).trans hx8)) (hrX1.mono hx8) l8 hsx
  obtain ⟨hst10, hx10, hn10, hrTy⟩ := v_leP hst9 (hF.of_vext (((hx16.trans hx7).trans hx8).trans hx9)) hrSX hrSX l9 hle2
  have hx6_10 := ((hx7.trans hx8).trans hx9).trans hx10
  have hx1_10 := hx16.trans hx6_10
  have hm1_10 : px1.val < v10.next.val := Nat.lt_of_lt_of_le hm1 ((hx8.trans hx9).trans hx10).nextLe
  have hrN10 := hrN5.mono (hx6.trans hx6_10)
  have htele2 : VTeles L v10 S_drop g K₀ ([(px1, nat)] : List (U32 × U32)) (tele1 P.N) :=
    VTeles.snoc VTeles.nil (by simp) hm1_10 hrN10
  obtain ⟨G11, hst11, hx11, hn11, hLtSucc⟩ := typed_listCheck (Γ := tele1 P.N)
    hst10 (hst.vworld_mono hW hx1_10) (by rfl) (by rfl) (htele2) (by exact hrTy) (by exact hrE1.mono (hx9.trans hx10)) l10 hty2 rfl
  have hx1_11 := hx1_10.trans hx11
  revert v11 l11 hn7 hn8 hn9 hn10 hrN10 hst11 hx11 hn11 hLtSucc hx1_11

resume_proof verifier_fuel_schemas_soundP_parts := by
  have hn11' : v11.next.val = v.next.val + 3 := by rw [hn11, hn10, hn9, hn8, hn7, hn6']
  -- Check 3: fuel_lemma (6 holes)
  obtain ⟨⟨⟨py, y⟩, v12⟩, _, hh4, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨⟨⟨phy, hy⟩, v13⟩, _, hh5, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨⟨pf1, fuel1⟩, v14⟩, _, hh6, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨⟨⟨px2, x2⟩, v15⟩, _, hh7, l15, hcall⟩ := body_bind_legal l14 hcall
  obtain ⟨⟨⟨ph, h⟩, v16⟩, _, hh8, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨⟨phle, hle⟩, v17⟩, _, hh9, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨⟨one, v18⟩, _, hone, l18, hcall⟩ := body_bind_legal l17 hcall
  obtain ⟨⟨hy_ty, v19⟩, _, hhy, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨⟨sf, v20⟩, _, hsf, l20, hcall⟩ := body_bind_legal l19 hcall
  obtain ⟨⟨h_ty, v21⟩, _, hht, l21, hcall⟩ := body_bind_legal l20 hcall
  obtain ⟨⟨hle_ty, v22⟩, _, hlet, l22, hcall⟩ := body_bind_legal l21 hcall
  obtain ⟨⟨e2, v23⟩, _, hfl, l23, hcall⟩ := body_bind_legal l22 hcall
  obtain ⟨⟨xy, v24⟩, _, hsub, l24, hcall⟩ := body_bind_legal l23 hcall
  obtain ⟨⟨ty1, v25⟩, _, hlt2, l25, hcall⟩ := body_bind_legal l24 hcall
  revert hn11' py y hh4 l12 phy v13 hh5 l13 pf1 fuel1 v14 hh6 l14 px2 x2 v15 hh7 l15 ph v16 hh8 l16 phle hle
    hh9 l17 one v18 hone l18 hy_ty v19 hhy l19 hsf l20 h_ty v21 hht l21 hle_ty v22 hlet l22 hfl l23 hsub l24
    v25 hlt2 l25

resume_proof verifier_fuel_schemas_soundP_parts := by
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨hst12, hx12, -, -, hn12, hk1, hrY⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst11 ⟨List.nodup_nil, by simp⟩ (by omega) l11 hh4
  obtain ⟨hst13, hx13, -, kf2, hn13, hk2, hrHy⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py]) (Γ := tele1 P.N) (D := Fh.leApp (P.L 1) (Model.Native.v (k := 1) 0)) hst12
      ⟨by simp, by simpa using hk1⟩ (by omega) l12 hh5
  have hk1_13 : py.val < v13.next.val := Nat.lt_of_lt_of_le hk1 hx13.nextLe
  have knd2 : ([py, phy] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using kf2, List.nodup_singleton _⟩
  obtain ⟨hst14, hx14, -, kf3, hn14, hk3, hrFu1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py, phy]) (Γ := tele2 P.N (Fh.leApp (P.L 1) (Model.Native.v 0))) (D := P.N) hst13
      ⟨knd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by omega) l13 hh6
  have hk1_14 : py.val < v14.next.val := Nat.lt_of_lt_of_le hk1_13 hx14.nextLe
  have hk2_14 : phy.val < v14.next.val := Nat.lt_of_lt_of_le hk2 hx14.nextLe
  have knd3 : ([py, phy, pf1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨knd2, List.nodup_singleton pf1, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact kf3 (hEq ▸ ha)⟩
  obtain ⟨hst15, hx15, -, kf4, hn15, hk4, hrX2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py, phy, pf1]) (Γ := tele3 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N) (D := P.N) hst14
      ⟨knd3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩ (by omega) l14 hh7
  have hk1_15 : py.val < v15.next.val := Nat.lt_of_lt_of_le hk1_14 hx15.nextLe
  have hk2_15 : phy.val < v15.next.val := Nat.lt_of_lt_of_le hk2_14 hx15.nextLe
  have hk3_15 : pf1.val < v15.next.val := Nat.lt_of_lt_of_le hk3 hx15.nextLe
  have knd4 : ([py, phy, pf1, px2] : List U32).Nodup :=
    List.nodup_append.mpr ⟨knd3, List.nodup_singleton px2, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact kf4 (hEq ▸ ha)⟩
  obtain ⟨hst16, hx16, -, kf5, hn16, hk5, hrH⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py, phy, pf1, px2])
      (Γ := tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N)
      (D := Fh.ltApp P (Model.Native.v (k := 4) 3) (P.S (Model.Native.v (k := 4) 2))) hst15
      ⟨knd4, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption⟩ (by omega) l15 hh8
  have hk1_16 : py.val < v16.next.val := Nat.lt_of_lt_of_le hk1_15 hx16.nextLe
  have hk2_16 : phy.val < v16.next.val := Nat.lt_of_lt_of_le hk2_15 hx16.nextLe
  have hk3_16 : pf1.val < v16.next.val := Nat.lt_of_lt_of_le hk3_15 hx16.nextLe
  have hk4_16 : px2.val < v16.next.val := Nat.lt_of_lt_of_le hk4 hx16.nextLe
  have knd5 : ([py, phy, pf1, px2, ph] : List U32).Nodup :=
    List.nodup_append.mpr ⟨knd4, List.nodup_singleton ph, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact kf5 (hEq ▸ ha)⟩
  obtain ⟨hst17, hx17, -, kf6, hn17, hk6, hrHle⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py, phy, pf1, px2, ph])
      (Γ := Fh.stepTele P) (D := Fh.leApp (Model.Native.v (k := 5) 0) (Model.Native.v (k := 5) 3)) hst16
      ⟨knd5, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption⟩ (by omega) l16 hh9
  revert hx12 hn12 hrY hx13 kf2 hn13 hrHy knd2 hx14 kf3 hn14 hrFu1 knd3 hx15 kf4 hn15 hrX2 hx16 kf5 hn16 hk5
    hrH hk1_16 hk2_16 hk3_16 hk4_16 hst17 hx17 kf6 hn17 hk6 hrHle

resume_proof verifier_fuel_schemas_soundP_parts := by
  have hx11_17 := ((((hx12.trans hx13).trans hx14).trans hx15).trans hx16).trans hx17
  have hx1_17 := hx1_11.trans hx11_17
  obtain ⟨hst18, hx18, hn18, hrOne⟩ := v_litP (ps := List.nil) (Γ := .nil) hst17 (hst.vworld_mono hW hx1_17) ⟨List.nodup_nil, by simp⟩ l17 hone
  have hk1_18 : py.val < v18.next.val := Nat.lt_of_lt_of_le hk1_16 (hx17.trans hx18).nextLe
  have hk2_18 : phy.val < v18.next.val := Nat.lt_of_lt_of_le hk2_16 (hx17.trans hx18).nextLe
  have hk3_18 : pf1.val < v18.next.val := Nat.lt_of_lt_of_le hk3_16 (hx17.trans hx18).nextLe
  have hk4_18 : px2.val < v18.next.val := Nat.lt_of_lt_of_le hk4_16 (hx17.trans hx18).nextLe
  have hk5_18 : ph.val < v18.next.val := Nat.lt_of_lt_of_le hk5 (hx17.trans hx18).nextLe
  have hk6_18 : phle.val < v18.next.val := Nat.lt_of_lt_of_le hk6 hx18.nextLe
  have hrOne1 : VRead L v18 S_drop g K₀ ([py]) (tele1 P.N) one (P.L 1) :=
    hrOne.wkClosed _ (List.nodup_singleton _) (by simpa using hk1_18)
  have hrY1_18 : VRead L v18 S_drop g K₀ ([py]) (tele1 P.N) y (Model.Native.v (k := 1) 0) :=
    hrY.mono (((((hx13.trans hx14).trans hx15).trans hx16).trans hx17).trans hx18)
  obtain ⟨hst19, hx19, hn19, hrHyTy⟩ := v_leP hst18 (hF.of_vext (hx1_17.trans hx18)) hrOne1 hrY1_18 l18 hhy
  have hk4_19 : px2.val < v19.next.val := Nat.lt_of_lt_of_le hk4_18 hx19.nextLe
  have hrFu4 : VRead L v19 S_drop g K₀ ([py, phy, pf1, px2]) (tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N) fuel1 (Model.Native.v (k := 4) 2) :=
    VRead.wkVar (hrFu1.mono ((((hx15.trans hx16).trans hx17).trans hx18).trans hx19)) kf4 hk4_19
      (tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N)
  obtain ⟨hst20, hx20, hn20, hrSF⟩ := v_succP hst19 (hst.vworld_mono hW ((hx1_17.trans hx18).trans hx19)) hrFu4 l19 hsf
  revert hx11_17 hx1_17 hx18 hn18 hk1_18 hk2_18 hk3_18 hk4_18 hk5_18 hk6_18 hrY1_18 hx19 hn19 hrHyTy hrFu4
    hst20 hx20 hn20 hrSF

resume_proof verifier_fuel_schemas_soundP_parts := by
  have hx18_20 := hx19.trans hx20
  obtain ⟨hst21, hx21, hn21, hrHTy⟩ :=
    v_ltP hst20 (hst.vworld_mono hW ((hx1_17.trans hx18).trans hx18_20)) (hF.of_vext ((hx1_17.trans hx18).trans hx18_20))
      (hrX2.mono (((hx16.trans hx17).trans hx18).trans hx18_20)) hrSF l20 hht
  have hx18_21 := hx18_20.trans hx21
  have hk2_21 : phy.val < v21.next.val := Nat.lt_of_lt_of_le hk2_18 hx18_21.nextLe
  have hk3_21 : pf1.val < v21.next.val := Nat.lt_of_lt_of_le hk3_18 hx18_21.nextLe
  have hk4_21 : px2.val < v21.next.val := Nat.lt_of_lt_of_le hk4_18 hx18_21.nextLe
  have hk5_21 : ph.val < v21.next.val := Nat.lt_of_lt_of_le hk5_18 hx18_21.nextLe
  have hrY2_21 := VRead.wkVar (hrY1_18.mono hx18_21) kf2 hk2_21 (tele2 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)))
  have hrY3_21 := VRead.wkVar hrY2_21 kf3 hk3_21 (tele3 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N)
  have hrY4_21 := VRead.wkVar hrY3_21 kf4 hk4_21 (tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N)
  have hrY5_21 : VRead L v21 S_drop g K₀ ([py, phy, pf1, px2, ph]) (Fh.stepTele P) y (Model.Native.v (k := 5) 0) :=
    VRead.wkVar hrY4_21 kf5 hk5_21 (Fh.stepTele P)
  have hrX5_21 : VRead L v21 S_drop g K₀ ([py, phy, pf1, px2, ph]) (Fh.stepTele P) x2 (Model.Native.v (k := 5) 3) :=
    VRead.wkVar (hrX2.mono (((hx16.trans hx17).trans hx18).trans hx18_21)) kf5 hk5_21 (Fh.stepTele P)
  obtain ⟨hst22, hx22, hn22, hrHleTy⟩ := v_leP hst21 (hF.of_vext ((hx1_17.trans hx18).trans hx18_21)) hrY5_21 hrX5_21 l21 hlet
  have hx18_22 := hx18_21.trans hx22
  have hx1_22 := (hx1_17.trans hx18).trans hx18_22
  have hk3_22 : pf1.val < v22.next.val := Nat.lt_of_lt_of_le hk3_18 hx18_22.nextLe
  have hk4_22 : px2.val < v22.next.val := Nat.lt_of_lt_of_le hk4_18 hx18_22.nextLe
  have hk5_22 : ph.val < v22.next.val := Nat.lt_of_lt_of_le hk5_18 hx18_22.nextLe
  have hk6_22 : phle.val < v22.next.val := Nat.lt_of_lt_of_le hk6_18 hx18_22.nextLe
  let Γ6 := (Fh.stepTele P).snoc (Fh.leApp (Model.Native.v (k := 5) 0) (Model.Native.v (k := 5) 3))
  have hrY6 := VRead.wkVar (hrY5_21.mono hx22) kf6 hk6_22 Γ6
  have hrHy3 := VRead.wkVar (hrHy.mono (((((hx14.trans hx15).trans hx16).trans hx17).trans hx18).trans hx18_22)) kf3 hk3_22
    (tele3 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N)
  have hrHy4 := VRead.wkVar hrHy3 kf4 hk4_22 (tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N)
  have hrHy5 := VRead.wkVar hrHy4 kf5 hk5_22 (Fh.stepTele P)
  have hrHy6 := VRead.wkVar hrHy5 kf6 hk6_22 Γ6
  have hrFu5 := VRead.wkVar (hrFu4.mono ((hx20.trans hx21).trans hx22)) kf5 hk5_22 (Fh.stepTele P)
  have hrFu6 := VRead.wkVar hrFu5 kf6 hk6_22 Γ6
  have hrX6 := VRead.wkVar (hrX5_21.mono hx22) kf6 hk6_22 Γ6
  have hrH6 := VRead.wkVar (hrH.mono ((hx17.trans hx18).trans hx18_22)) kf6 hk6_22 Γ6
  have hrHle6 : VRead L v22 S_drop g K₀ ([py, phy, pf1, px2, ph, phle]) Γ6 hle (Model.Native.v (k := 6) 5) :=
    hrHle.mono (hx18.trans hx18_22)
  obtain ⟨hst23, hx23, hn23, hrE2⟩ := v_fuel_lemmaP hst22 (hF.of_vext hx1_22) hrX6 hrY6 hrFu6 hrHy6 hrHle6 hrH6 l22 hfl
  have hx1_23 := hx1_22.trans hx23
  obtain ⟨hst24, hx24, hn24, hrXY⟩ := v_app2P hst23 (cfootprint_of_vext hF.footSub hx1_23) hF.keptSub hF.sub (hrX6.mono hx23) (hrY6.mono hx23) l23 hsub
  revert hx21 hn21 hrHTy hk2_21 hx22 hn22 hrHleTy hx18_22 hx1_22 hk3_22 hk4_22 hk5_22 hk6_22 hrFu6 hx23 hn23
    hrE2 hx1_23 hst24 hx24 hn24 hrXY

finish_proof verifier_fuel_schemas_soundP_parts := by
  have hx1_24 := hx1_23.trans hx24
  obtain ⟨hst25, hx25, hn25, hrTy1⟩ := v_ltP hst24 (hst.vworld_mono hW hx1_24) (hF.of_vext hx1_24) hrXY (hrFu6.mono (hx23.trans hx24)) l24 hlt2
  have hx22_25 := (hx23.trans hx24).trans hx25
  have hx1_25 := hx1_22.trans hx22_25
  have hk1_25 : py.val < v25.next.val := Nat.lt_of_lt_of_le hk1_18 (hx18_22.trans hx22_25).nextLe
  have hk2_25 : phy.val < v25.next.val := Nat.lt_of_lt_of_le hk2_21 (hx22.trans hx22_25).nextLe
  have hk3_25 : pf1.val < v25.next.val := Nat.lt_of_lt_of_le hk3_22 hx22_25.nextLe
  have hk4_25 : px2.val < v25.next.val := Nat.lt_of_lt_of_le hk4_22 hx22_25.nextLe
  have hk5_25 : ph.val < v25.next.val := Nat.lt_of_lt_of_le hk5_22 hx22_25.nextLe
  have hk6_25 : phle.val < v25.next.val := Nat.lt_of_lt_of_le hk6_22 hx22_25.nextLe
  have hrN25 := hrN10.mono ((hx11.trans hx11_17).trans ((hx18.trans hx18_22).trans hx22_25))
  have htele3 : VTeles L v25 S_drop g K₀
      ([(py, nat), (phy, hy_ty), (pf1, nat), (px2, nat), (ph, h_ty), (phle, hle_ty)] : List (U32 × U32)) Γ6 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hk1_25 hrN25)
      (by simpa using kf2) hk2_25 (hrHyTy.mono (((hx20.trans hx21).trans hx22).trans hx22_25)))
      (by simpa using kf3) hk3_25 (hrN25.wkClosed _ knd2 fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption))
      (by simpa using kf4) hk4_25 (hrN25.wkClosed _ knd3 fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption))
      (by simpa using kf5) hk5_25 (hrHTy.mono (hx22.trans hx22_25)))
      (by simpa using kf6) hk6_25 (hrHleTy.mono hx22_25)
  obtain ⟨G26, hst26, hx26, hn26, hFuelLem⟩ := typed_listCheck (Γ := Γ6)
    hst25 (hst.vworld_mono hW hx1_25) (by rfl) (by rfl) (htele3) (by exact hrTy1) (by exact hrE2.mono (hx24.trans hx25)) l25 hcall rfl
  exact ⟨G26, hst26, hx1_25.trans hx26,
    by rw [hn26, hn25, hn24, hn23, hn22, hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14, hn13, hn12, hn11'],
    ⟨hLtCongr, hLtSucc, hFuelLem⟩⟩

/-- Twin `Verifier.fuel_schemas` yields `FuelSchC P Fh`. Consumes 9 hole IDs. -/
theorem verifier_fuel_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_schemas v f).eval
      (Twin.Body.Kernel.native.Verifier.fuel_schemas v f).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧ FuelSchC P Fh :=
  verifier_fuel_schemas_soundP_parts hst hW hF hnext legal hcall

start_proof verifier_fuel_entry_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hfootDecLe : CFootprint (maskedNatFree v S_drop) g K₀ f.dec_le) (hkeptDecLe : S_drop f.dec_le = false)
    (hdecLe : DenotesHead L f.dec_le 0 Fh.decLe)
    (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hR : RecMatch v S_drop g K₀ L r Rh)
    (hnext : v.next.val + 8 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_entry_schemas v f l r).eval
      (Twin.Body.Kernel.native.Verifier.fuel_entry_schemas v f l r).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 8 ∧
      ClosedCheck L.E (tele2 P.N P.N) P.N (ap₂ (Model.Native.w Rh.entry) (Model.Native.v 0) (Model.Native.v 1))
        (Lh.diteNat P (Fh.leApp (P.L 1) (Model.Native.v 1)) (ap₂ (Model.Native.w Fh.decLe) (P.L 1) (Model.Native.v 1))
          (Fh.onPositive P Rh (Model.Native.v 0) (Model.Native.v 1)) (Fh.onZero P Lh Rh (Model.Native.v 0) (Model.Native.v 1))) ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Fh.leApp (P.L 1) (Model.Native.v 1)) P.N)
        (Fh.onPositive P Rh (Model.Native.v 0) (Model.Native.v 1)) (Fh.onPositive P Rh (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Lh.not (Fh.leApp (P.L 1) (Model.Native.v 1))) P.N)
        (Fh.onZero P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) (Fh.onZero P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) := by
  rw [Twin.Body.Kernel.native.Verifier.fuel_entry_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨one, v2⟩, _, hone, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨px, x⟩, v3⟩, _, hh1, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨py, y⟩, v4⟩, _, hh2, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨lhs, v5⟩, _, hlhs, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨p, v6⟩, _, hp, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨d, v7⟩, _, hd, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨t, v8⟩, _, ht, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨e, v9⟩, _, he, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨rhs, v10⟩, _, hdite, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o0, v11⟩, _, hhold, l11, hcall⟩ := body_bind_legal l10 hcall
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrOne⟩ := v_litP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hone
  obtain ⟨hst3, hx3, -, -, hn3, hl1, hrX⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst2 ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) l2 hh1
  obtain ⟨hst4, hx4, -, hf2, hn4, hl2, hrY⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px]) (Γ := tele1 P.N) (D := P.N) hst3 ⟨by simp, by simpa using hl1⟩ (by rw [hn3, hn2, hn1]; omega) l3 hh2
  have hx14 := ((hx1.trans hx2).trans hx3).trans hx4
  have hl1_4 : px.val < v4.next.val := Nat.lt_of_lt_of_le hl1 hx4.nextLe
  have hnd2 : ([px, py] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  have hrX4 := VRead.wkVar (hrX.mono hx4) hf2 hl2 (tele2 P.N P.N)
  obtain ⟨hst5, hx5, hn5, hrLhs⟩ := v_app2P hst4 (cfootprint_of_vext hR.footEntry hx14) hR.keptEntry hR.entry hrX4 hrY l4 hlhs
  have hx15 := hx14.trans hx5
  have hl1_5 : px.val < v5.next.val := Nat.lt_of_lt_of_le hl1_4 hx5.nextLe
  have hl2_5 : py.val < v5.next.val := Nat.lt_of_lt_of_le hl2 hx5.nextLe
  have hrOne5 : VRead L v5 S_drop g K₀ ([px, py]) (tele2 P.N P.N) one (P.L 1) :=
    (hrOne.mono ((hx3.trans hx4).trans hx5)).wkClosed _ hnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  obtain ⟨hst6, hx6, hn6, hrP⟩ := v_leP hst5 (hF.of_vext hx15) hrOne5 (hrY.mono hx5) l5 hp
  have hx16 := hx15.trans hx6
  obtain ⟨hst7, hx7, hn7, hrD⟩ :=
    v_app2P hst6 (cfootprint_of_vext hfootDecLe hx16) hkeptDecLe hdecLe (hrOne5.mono hx6) (hrY.mono (hx5.trans hx6)) l6 hd
  revert nat one px py l7 ht l8 he l9 v10 hdite l10 v11 hhold l11 hn1 hrN hx2 hn2 hrOne hx3 hn3 hx4 hf2 hn4
    hrY hx14 hnd2 hrX4 hx5 hn5 hrLhs hx15 hl1_5 hl2_5 hx6 hn6 hrP hx16 hst7 hx7 hn7 hrD hfootDecLe hkeptDecLe
    hdecLe hL hR hF

resume_proof verifier_fuel_entry_schemas_soundP_parts := by
  have hx17 := hx16.trans hx7
  have hx47 := (hx5.trans hx6).trans hx7
  obtain ⟨hst8, hx8, hn8, hrT⟩ := v_on_positiveP hst7 (hst.vworld_mono hW hx17) (hF.of_vext hx17) (hR.of_vext hx17)
    (hrX4.mono hx47) (hrY.mono hx47) (by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l7 ht
  have hx18 := hx17.trans hx8
  obtain ⟨hst9, hx9, hn9, hrE⟩ := v_on_zeroP hst8 (hst.vworld_mono hW hx18) (hL.of_vext hx18) (hF.of_vext hx18) (hR.of_vext hx18)
    (hrX4.mono (hx47.trans hx8)) (hrY.mono (hx47.trans hx8)) l8 he
  have hx19 := hx18.trans hx9
  obtain ⟨hst10, hx10, hn10, hrRhs⟩ := v_diteP hst9 (hst.vworld_mono hW hx19) (hL.of_vext hx19)
    (hrP.mono ((hx7.trans hx8).trans hx9)) (hrD.mono (hx8.trans hx9)) (hrT.mono hx9) hrE l9 hdite
  have hx5_10 := (((hx6.trans hx7).trans hx8).trans hx9).trans hx10
  have hx1_10 := hx15.trans hx5_10
  have hl1_10 : px.val < v10.next.val := Nat.lt_of_lt_of_le hl1_5 hx5_10.nextLe
  have hl2_10 : py.val < v10.next.val := Nat.lt_of_lt_of_le hl2_5 hx5_10.nextLe
  have hrN10 := hrN.mono (((hx2.trans hx3).trans (hx4.trans hx5)).trans hx5_10)
  have htele1 : VTeles L v10 S_drop g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hl1_10 hrN10)
      (by simpa using hf2) hl2_10 (hrN10.wkClosed _ (List.nodup_singleton _) (by simpa using hl1_10))
  have hrN2_10 : VRead L v10 S_drop g K₀ ([px, py]) (tele2 P.N P.N) nat P.N :=
    hrN10.wkClosed _ hnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  revert hx17 hn8 hx18 hn9 hx19 hst10 hn10 hrRhs hx5_10 hx1_10 hrN10 htele1 hrN2_10

resume_proof verifier_fuel_entry_schemas_soundP_parts := by
  obtain ⟨G11, hst11, hx11, hn11, hUnfold⟩ := holds_listCheck (Γ := tele2 P.N P.N) (T := P.N)
    hst10 (hst.vworld_mono hW hx1_10) (by rfl) (by rfl) (htele1) (by exact hrN2_10) (by exact hrLhs.mono hx5_10) (by exact hrRhs) l10 hhold rfl
  have hx1_11 := hx1_10.trans hx11
  revert hst11 hx11 hn11 hUnfold hx1_11

resume_proof verifier_fuel_entry_schemas_soundP_parts := by
  have hn11' : v11.next.val = v.next.val + 3 := by rw [hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2: onTrueType (2 + 1 holes)
  obtain ⟨⟨⟨px1, x1⟩, v12⟩, _, hh3, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨⟨⟨py1, y1⟩, v13⟩, _, hh4, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨t1, v14⟩, _, ht1, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨⟨p1, v15⟩, _, hp1, l15, hcall⟩ := body_bind_legal l14 hcall
  obtain ⟨⟨ty, v16⟩, _, harr1, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o1, v17⟩, _, hty1, l17, hcall⟩ := body_bind_legal l16 hcall
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst12, hx12, -, -, hn12, hm1, hrX1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst11 ⟨List.nodup_nil, by simp⟩ (by omega) l11 hh3
  obtain ⟨hst13, hx13, -, mf2, hn13, hm2, hrY1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px1]) (Γ := tele1 P.N) (D := P.N) hst12 ⟨by simp, by simpa using hm1⟩ (by omega) l12 hh4
  have hx1_13 := (hx1_11.trans hx12).trans hx13
  have hm1_13 : px1.val < v13.next.val := Nat.lt_of_lt_of_le hm1 hx13.nextLe
  have mnd2 : ([px1, py1] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using mf2, List.nodup_singleton _⟩
  have hrX1_13 := VRead.wkVar (hrX1.mono hx13) mf2 hm2 (tele2 P.N P.N)
  obtain ⟨hst14, hx14, hn14, hrT1⟩ := v_on_positiveP hst13 (hst.vworld_mono hW hx1_13) (hF.of_vext hx1_13) (hR.of_vext hx1_13)
    hrX1_13 hrY1 (by rw [hn13, hn12, hn11']; omega) l13 ht1
  have hx1_14 := hx1_13.trans hx14
  have hm1_14 : px1.val < v14.next.val := Nat.lt_of_lt_of_le hm1_13 hx14.nextLe
  have hm2_14 : py1.val < v14.next.val := Nat.lt_of_lt_of_le hm2 hx14.nextLe
  have hrOne14 : VRead L v14 S_drop g K₀ ([px1, py1]) (tele2 P.N P.N) one (P.L 1) :=
    (hrOne.mono (((((hx3.trans hx4).trans hx5).trans hx5_10).trans hx11).trans ((hx12.trans hx13).trans hx14))).wkClosed _ mnd2
      (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  obtain ⟨hst15, hx15, hn15, hrP1⟩ := v_leP hst14 (hF.of_vext hx1_14) hrOne14 (hrY1.mono hx14) l14 hp1
  have hx11_15 := ((hx12.trans hx13).trans hx14).trans hx15
  have hm1_15 : px1.val < v15.next.val := Nat.lt_of_lt_of_le hm1_14 hx15.nextLe
  have hm2_15 : py1.val < v15.next.val := Nat.lt_of_lt_of_le hm2_14 hx15.nextLe
  have hrN15 := hrN10.mono (hx11.trans hx11_15)
  obtain ⟨hst16, hx16, hn16, hrTy1⟩ := v_arrowP hst15 hrP1
    (hrN15.wkClosed _ mnd2 fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption) l15 harr1
  have hx1_16 := hx1_11.trans (hx11_15.trans hx16)
  have hm1_16 : px1.val < v16.next.val := Nat.lt_of_lt_of_le hm1_15 hx16.nextLe
  have hm2_16 : py1.val < v16.next.val := Nat.lt_of_lt_of_le hm2_15 hx16.nextLe
  have hrN16 := hrN15.mono hx16
  revert hn11' px1 py1 v16 l16 v17 hty1 l17 hn12 mf2 hn13 hn14 hrT1 hx15 hn15 hx11_15 hst16 hx16 hn16 hrTy1
    hx1_16 hm1_16 hm2_16 hrN16

resume_proof verifier_fuel_entry_schemas_soundP_parts := by
  have htele2 : VTeles L v16 S_drop g K₀ ([(px1, nat), (py1, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hm1_16 hrN16)
      (by simpa using mf2) hm2_16 (hrN16.wkClosed _ (List.nodup_singleton _) (by simpa using hm1_16))
  obtain ⟨G17, hst17, hx17, hn17, hOnTrueTy⟩ := typed_listCheck (Γ := tele2 P.N P.N)
    hst16 (hst.vworld_mono hW hx1_16) (by rfl) (by rfl) (htele2) (by exact hrTy1) (by exact hrT1.mono (hx15.trans hx16)) l16 hty1 rfl
  have hx1_17 := hx1_16.trans hx17
  have hn17' : v17.next.val = v.next.val + 6 := by rw [hn17, hn16, hn15, hn14, hn13, hn12, hn11']
  -- Check 3: onFalseType (2 holes)
  revert hst17 hx17 hOnTrueTy hx1_17 hn17'

resume_proof verifier_fuel_entry_schemas_soundP_parts := by
  obtain ⟨⟨⟨px2, x2⟩, v18⟩, _, hh5, l18, hcall⟩ := body_bind_legal l17 hcall
  obtain ⟨⟨⟨py2, y2⟩, v19⟩, _, hh6, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨⟨e1, v20⟩, _, he1, l20, hcall⟩ := body_bind_legal l19 hcall
  obtain ⟨⟨p2, v21⟩, _, hp2, l21, hcall⟩ := body_bind_legal l20 hcall
  obtain ⟨⟨np, v22⟩, _, hnp, l22, hcall⟩ := body_bind_legal l21 hcall
  obtain ⟨⟨ty1, v23⟩, _, harr2, l23, hcall⟩ := body_bind_legal l22 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o2, v24⟩, _, hty2, _, hcall⟩ := body_bind_legal l23 hcall
  cases o2
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hst18, hx18, -, -, hn18, hk1, hrX2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst17 ⟨List.nodup_nil, by simp⟩ (by omega) l17 hh5
  obtain ⟨hst19, hx19, -, kf2, hn19, hk2, hrY2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px2]) (Γ := tele1 P.N) (D := P.N) hst18 ⟨by simp, by simpa using hk1⟩ (by omega) l18 hh6
  have hx1_19 := (hx1_17.trans hx18).trans hx19
  have hk1_19 : px2.val < v19.next.val := Nat.lt_of_lt_of_le hk1 hx19.nextLe
  have knd2 : ([px2, py2] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using kf2, List.nodup_singleton _⟩
  have hrX2_19 := VRead.wkVar (hrX2.mono hx19) kf2 hk2 (tele2 P.N P.N)
  obtain ⟨hst20, hx20, hn20, hrE1⟩ :=
    v_on_zeroP hst19 (hst.vworld_mono hW hx1_19) (hL.of_vext hx1_19) (hF.of_vext hx1_19) (hR.of_vext hx1_19) hrX2_19 hrY2 l19 he1
  have hx1_20 := hx1_19.trans hx20
  have hk1_20 : px2.val < v20.next.val := Nat.lt_of_lt_of_le hk1_19 hx20.nextLe
  have hk2_20 : py2.val < v20.next.val := Nat.lt_of_lt_of_le hk2 hx20.nextLe
  revert px2 py2 v20 l20 hp2 l21 v22 hnp l22 v23 harr2 l23 hty2 hx18 hn18 hx19 kf2 hn19 hrY2 knd2 hst20 hx20
    hn20 hrE1 hx1_20 hk1_20 hk2_20

finish_proof verifier_fuel_entry_schemas_soundP_parts := by
  have hrOne20 : VRead L v20 S_drop g K₀ ([px2, py2]) (tele2 P.N P.N) one (P.L 1) :=
    (hrOne.mono (((((((hx3.trans hx4).trans hx5).trans hx5_10).trans hx11).trans ((hx11_15.trans hx16).trans hx17)).trans ((hx18.trans hx19).trans hx20)))).wkClosed
      _ knd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  obtain ⟨hst21, hx21, hn21, hrP2⟩ := v_leP hst20 (hF.of_vext hx1_20) hrOne20 (hrY2.mono hx20) l20 hp2
  obtain ⟨hst22, hx22, hn22, hrNP⟩ := v_notP hst21 (hL.of_vext (hx1_20.trans hx21)) hrP2 l21 hnp
  have hx17_22 := (((hx18.trans hx19).trans hx20).trans hx21).trans hx22
  have hk1_22 : px2.val < v22.next.val := Nat.lt_of_lt_of_le hk1_20 (hx21.trans hx22).nextLe
  have hk2_22 : py2.val < v22.next.val := Nat.lt_of_lt_of_le hk2_20 (hx21.trans hx22).nextLe
  have hrN22 := hrN16.mono (hx17.trans hx17_22)
  obtain ⟨hst23, hx23, hn23, hrTy2⟩ := v_arrowP hst22 hrNP
    (hrN22.wkClosed _ knd2 fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption) l22 harr2
  have hx1_23 := hx1_17.trans (hx17_22.trans hx23)
  have hk1_23 : px2.val < v23.next.val := Nat.lt_of_lt_of_le hk1_22 hx23.nextLe
  have hk2_23 : py2.val < v23.next.val := Nat.lt_of_lt_of_le hk2_22 hx23.nextLe
  have hrN23 := hrN22.mono hx23
  have htele3 : VTeles L v23 S_drop g K₀ ([(px2, nat), (py2, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hk1_23 hrN23)
      (by simpa using kf2) hk2_23 (hrN23.wkClosed _ (List.nodup_singleton _) (by simpa using hk1_23))
  obtain ⟨G24, hst24, hx24, hn24, hOnFalseTy⟩ := typed_listCheck (Γ := tele2 P.N P.N)
    hst23 (hst.vworld_mono hW hx1_23) (by rfl) (by rfl) (htele3) (by exact hrTy2) (by exact hrE1.mono ((hx21.trans hx22).trans hx23)) l23 hty2 rfl
  exact ⟨G24, hst24, hx1_23.trans hx24,
    by rw [hn24, hn23, hn22, hn21, hn20, hn19, hn18, hn17'],
    hUnfold, hOnTrueTy, hOnFalseTy⟩

/-- Twin `Verifier.fuel_entry_schemas` yields `unfold`, `onTrueType`, `onFalseType`. Consumes 8 hole IDs. -/
theorem verifier_fuel_entry_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hfootDecLe : CFootprint (maskedNatFree v S_drop) g K₀ f.dec_le) (hkeptDecLe : S_drop f.dec_le = false)
    (hdecLe : DenotesHead L f.dec_le 0 Fh.decLe)
    (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hR : RecMatch v S_drop g K₀ L r Rh)
    (hnext : v.next.val + 8 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_entry_schemas v f l r).eval
      (Twin.Body.Kernel.native.Verifier.fuel_entry_schemas v f l r).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 8 ∧
      ClosedCheck L.E (tele2 P.N P.N) P.N (ap₂ (Model.Native.w Rh.entry) (Model.Native.v 0) (Model.Native.v 1))
        (Lh.diteNat P (Fh.leApp (P.L 1) (Model.Native.v 1)) (ap₂ (Model.Native.w Fh.decLe) (P.L 1) (Model.Native.v 1))
          (Fh.onPositive P Rh (Model.Native.v 0) (Model.Native.v 1)) (Fh.onZero P Lh Rh (Model.Native.v 0) (Model.Native.v 1))) ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Fh.leApp (P.L 1) (Model.Native.v 1)) P.N)
        (Fh.onPositive P Rh (Model.Native.v 0) (Model.Native.v 1)) (Fh.onPositive P Rh (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Lh.not (Fh.leApp (P.L 1) (Model.Native.v 1))) P.N)
        (Fh.onZero P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) (Fh.onZero P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) :=
  verifier_fuel_entry_schemas_soundP_parts hst hW hF hfootDecLe hkeptDecLe hdecLe hL hR hnext legal hcall

start_proof verifier_fuel_entry_branch_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hR : RecMatch v S_drop g K₀ L r Rh)
    (hnext : v.next.val + 7 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_entry_branch_schemas v f l r).eval
      (Twin.Body.Kernel.native.Verifier.fuel_entry_branch_schemas v f l r).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 7 ∧
      ClosedCheck L.E (tele3 P.N P.N (Fh.leApp (P.L 1) (Model.Native.v 1))) P.N
        (.app (Fh.onPositive P Rh (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (Rh.goApp (Model.Native.v 1) (Model.Native.v 2) (P.S (Model.Native.v 0)) (Model.Native.v 0) (Fh.ltSuccApp (Model.Native.v 0))) ∧
      ClosedCheck L.E (tele3 P.N P.N (Lh.not (Fh.leApp (P.L 1) (Model.Native.v 1)))) P.N
        (.app (Fh.onZero P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (Rh.baseApp P (Model.Native.v 0)) := by
  rw [Twin.Body.Kernel.native.Verifier.fuel_entry_branch_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨one, v2⟩, _, hone, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨px, x⟩, v3⟩, _, hh1, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨py, y⟩, v4⟩, _, hh2, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨⟨pp, p⟩, v5⟩, _, hh3, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨t, v6⟩, _, ht, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨lhs, v7⟩, _, hlhs, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨sx, v8⟩, _, hsx, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨lt, v9⟩, _, hlt, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨rhs, v10⟩, _, hgo, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨⟨p_ty, v11⟩, _, hpty, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o0, v12⟩, _, hhold1, l12, hcall⟩ := body_bind_legal l11 hcall
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrOne⟩ := v_litP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hone
  obtain ⟨hst3, hx3, -, -, hn3, hl1, hrX⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst2 ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) l2 hh1
  obtain ⟨hst4, hx4, -, hf2, hn4, hl2, hrY⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px]) (Γ := tele1 P.N) (D := P.N) hst3 ⟨by simp, by simpa using hl1⟩ (by rw [hn3, hn2, hn1]; omega) l3 hh2
  have hl1_4 : px.val < v4.next.val := Nat.lt_of_lt_of_le hl1 hx4.nextLe
  have hnd2 : ([px, py] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  let Γ3a := tele3 P.N P.N (Fh.leApp (P.L 1) (Model.Native.v 1))
  obtain ⟨hst5, hx5, -, hf3, hn5, hl3, hrP⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px, py]) (Γ := tele2 P.N P.N)
      (D := Fh.leApp (P.L 1) (Model.Native.v (k := 2) 1)) hst4
      ⟨hnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by rw [hn4, hn3, hn2, hn1]; omega) l4 hh3
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  have hl1_5 : px.val < v5.next.val := Nat.lt_of_lt_of_le hl1_4 hx5.nextLe
  have hl2_5 : py.val < v5.next.val := Nat.lt_of_lt_of_le hl2 hx5.nextLe
  have hnd3 : ([px, py, pp] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd2, List.nodup_singleton pp, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact hf3 (hEq ▸ ha)⟩
  have hrX3_5 : VRead L v5 S_drop g K₀ ([px, py, pp]) Γ3a x (Model.Native.v (k := 3) 0) :=
    VRead.wkVar (VRead.wkVar (hrX.mono (hx4.trans hx5)) hf2 hl2_5 (tele2 P.N P.N)) hf3 hl3 Γ3a
  have hrY3_5 : VRead L v5 S_drop g K₀ ([px, py, pp]) Γ3a y (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrY.mono hx5) hf3 hl3 Γ3a
  have hrP_3 : VRead L v5 S_drop g K₀ ([px, py, pp]) Γ3a p (Model.Native.v (k := 3) 2) := hrP
  obtain ⟨hst6, hx6, hn6, hrT⟩ := v_on_positiveP hst5 (hst.vworld_mono hW hx15) (hF.of_vext hx15) (hR.of_vext hx15)
    hrX3_5 hrY3_5 (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 ht
  obtain ⟨hst7, hx7, hn7, hrLhs⟩ := v_app1P hst6 hrT (hrP_3.mono hx6) l6 hlhs
  have hx57 := hx6.trans hx7
  revert nat one px py pp l7 hsx l8 hlt l9 v10 hgo l10 p_ty v11 hpty l11 v12 hhold1 l12 hn1 hrN hx2 hn2 hrOne
    hx3 hn3 hx4 hf2 hn4 hrY hnd2 hx5 hf3 hn5 hl3 hx15 hl1_5 hl2_5 hnd3 hrX3_5 hrY3_5 hrP_3 hn6 hst7 hn7 hrLhs
    hx57 hL hR

resume_proof verifier_fuel_entry_branch_schemas_soundP_parts := by
  obtain ⟨hst8, hx8, hn8, hrSX⟩ := v_succP hst7 (hst.vworld_mono hW (hx15.trans hx57)) (hrX3_5.mono hx57) l7 hsx
  obtain ⟨hst9, hx9, hn9, hrLt⟩ := v_lt_succ_selfP hst8 (hF.of_vext ((hx15.trans hx57).trans hx8)) (hrX3_5.mono (hx57.trans hx8)) l8 hlt
  have hx59 := (hx57.trans hx8).trans hx9
  obtain ⟨hst10, hx10, hn10, hrRhs⟩ := v_goP hst9 (hR.of_vext (hx15.trans hx59))
    (hrY3_5.mono hx59) (hrP_3.mono hx59) (hrSX.mono hx9) (hrX3_5.mono hx59) hrLt l9 hgo
  have hx5_10 := hx59.trans hx10
  have hx1_10 := hx15.trans hx5_10
  have hl1_10 : px.val < v10.next.val := Nat.lt_of_lt_of_le hl1_5 hx5_10.nextLe
  have hl2_10 : py.val < v10.next.val := Nat.lt_of_lt_of_le hl2_5 hx5_10.nextLe
  have hrOne2_10 : VRead L v10 S_drop g K₀ ([px, py]) (tele2 P.N P.N) one (P.L 1) :=
    (hrOne.mono ((((hx3.trans hx4).trans hx5).trans hx5_10))).wkClosed _ hnd2
      (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  obtain ⟨hst11, hx11, hn11, hrPTy⟩ := v_leP hst10 (hF.of_vext hx1_10) hrOne2_10 (hrY.mono (hx5.trans hx5_10)) l10 hpty
  have hx1_11 := hx1_10.trans hx11
  have hl1_11 : px.val < v11.next.val := Nat.lt_of_lt_of_le hl1_10 hx11.nextLe
  have hl2_11 : py.val < v11.next.val := Nat.lt_of_lt_of_le hl2_10 hx11.nextLe
  have hl3_11 : pp.val < v11.next.val := Nat.lt_of_lt_of_le hl3 (hx5_10.trans hx11).nextLe
  have hrN11 := hrN.mono ((((hx2.trans hx3).trans hx4).trans hx5).trans (hx5_10.trans hx11))
  have htele1 : VTeles L v11 S_drop g K₀ ([(px, nat), (py, nat), (pp, p_ty)] : List (U32 × U32)) Γ3a :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hl1_11 hrN11)
      (by simpa using hf2) hl2_11 (hrN11.wkClosed _ (List.nodup_singleton _) (by simpa using hl1_11)))
      (by simpa using hf3) hl3_11 hrPTy
  have hrN3_11 : VRead L v11 S_drop g K₀ ([px, py, pp]) Γ3a nat P.N :=
    hrN11.wkClosed (ps := [px, py, pp]) Γ3a hnd3 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption)
  revert hx8 hn8 hx9 hn9 hx10 hn10 hrRhs hx5_10 hst11 hx11 hn11 hx1_11 hrN11 htele1 hrN3_11

resume_proof verifier_fuel_entry_branch_schemas_soundP_parts := by
  obtain ⟨G12, hst12, hx12, hn12, hTrueBeta⟩ := holds_listCheck (Γ := Γ3a) (T := P.N)
    hst11 (hst.vworld_mono hW hx1_11) (by rfl) (by rfl) (htele1) (by exact hrN3_11)
    (by exact hrLhs.mono (((hx8.trans hx9).trans hx10).trans hx11)) (by exact hrRhs.mono hx11) l11 hhold1 rfl
  revert hst12 hx12 hn12 hTrueBeta

resume_proof verifier_fuel_entry_branch_schemas_soundP_parts := by
  have hx1_12 := hx1_11.trans hx12
  have hn12' : v12.next.val = v.next.val + 4 := by rw [hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2: onFalseBeta (3 holes)
  obtain ⟨⟨⟨px1, x1⟩, v13⟩, _, hh4, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨⟨py1, y1⟩, v14⟩, _, hh5, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨⟨⟨pp1, p1⟩, v15⟩, _, hh6, l15, hcall⟩ := body_bind_legal l14 hcall
  obtain ⟨⟨e, v16⟩, _, he, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨lhs1, v17⟩, _, hlhs1, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨⟨rhs1, v18⟩, _, hrhs1, l18, hcall⟩ := body_bind_legal l17 hcall
  obtain ⟨⟨p_ty1, v19⟩, _, hpty1, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨⟨p_ty2, v20⟩, _, hpty2, l20, hcall⟩ := body_bind_legal l19 hcall
  obtain ⟨s3, hs3, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨o1, v21⟩, _, hhold2, _, hcall⟩ := body_bind_legal l20 hcall
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hst13, hx13, -, -, hn13, hm1, hrX1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst12 ⟨List.nodup_nil, by simp⟩ (by omega) l12 hh4
  obtain ⟨hst14, hx14, -, mf2, hn14, hm2, hrY1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px1]) (Γ := tele1 P.N) (D := P.N) hst13 ⟨by simp, by simpa using hm1⟩ (by omega) l13 hh5
  have hm1_14 : px1.val < v14.next.val := Nat.lt_of_lt_of_le hm1 hx14.nextLe
  have mnd2 : ([px1, py1] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using mf2, List.nodup_singleton _⟩
  revert hx1_12 hn12' px1 x1 py1 y1 l14 pp1 p1 v15 hh6 l15 he l16 hlhs1 l17 v18 hrhs1 l18 hpty1 l19 p_ty2 v20
    hpty2 l20 hhold2 hx13 hn13 hrX1 hst14 hx14 mf2 hn14 hm2 hrY1 hm1_14 mnd2

resume_proof verifier_fuel_entry_branch_schemas_soundP_parts := by
  let Γ3b := tele3 P.N P.N (Lh.not (Fh.leApp (P.L 1) (Model.Native.v 1)))
  obtain ⟨hst15, hx15, -, mf3, hn15, hm3, hrP1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px1, py1]) (Γ := tele2 P.N P.N)
      (D := Lh.not (Fh.leApp (P.L 1) (Model.Native.v (k := 2) 1))) hst14
      ⟨mnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by omega) l14 hh6
  have hx1_15 := ((hx1_12.trans hx13).trans hx14).trans hx15
  have hm1_15 : px1.val < v15.next.val := Nat.lt_of_lt_of_le hm1_14 hx15.nextLe
  have hm2_15 : py1.val < v15.next.val := Nat.lt_of_lt_of_le hm2 hx15.nextLe
  have mnd3 : ([px1, py1, pp1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨mnd2, List.nodup_singleton pp1, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact mf3 (hEq ▸ ha)⟩
  have hrX1_3 : VRead L v15 S_drop g K₀ ([px1, py1, pp1]) Γ3b x1 (Model.Native.v (k := 3) 0) :=
    VRead.wkVar (VRead.wkVar (hrX1.mono (hx14.trans hx15)) mf2 hm2_15 (tele2 P.N P.N)) mf3 hm3 Γ3b
  have hrY1_3 : VRead L v15 S_drop g K₀ ([px1, py1, pp1]) Γ3b y1 (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrY1.mono hx15) mf3 hm3 Γ3b
  have hrP1_3 : VRead L v15 S_drop g K₀ ([px1, py1, pp1]) Γ3b p1 (Model.Native.v (k := 3) 2) := hrP1
  obtain ⟨hst16, hx16, hn16, hrE⟩ :=
    v_on_zeroP hst15 (hst.vworld_mono hW hx1_15) (hL.of_vext hx1_15) (hF.of_vext hx1_15) (hR.of_vext hx1_15) hrX1_3 hrY1_3 l15 he
  obtain ⟨hst17, hx17, hn17, hrLhs1⟩ := v_app1P hst16 hrE (hrP1_3.mono hx16) l16 hlhs1
  have hx15_17 := hx16.trans hx17
  obtain ⟨hst18, hx18, hn18, hrRhs1⟩ := v_base_caseP hst17 (hst.vworld_mono hW (hx1_15.trans hx15_17)) (hR.of_vext (hx1_15.trans hx15_17))
    (hrX1_3.mono hx15_17) l17 hrhs1
  have hx15_18 := hx15_17.trans hx18
  have hx1_18 := hx1_15.trans hx15_18
  have hm1_18 : px1.val < v18.next.val := Nat.lt_of_lt_of_le hm1_15 hx15_18.nextLe
  have hm2_18 : py1.val < v18.next.val := Nat.lt_of_lt_of_le hm2_15 hx15_18.nextLe
  have hrOne18 : VRead L v18 S_drop g K₀ ([px1, py1]) (tele2 P.N P.N) one (P.L 1) :=
    (hrOne.mono ((((((hx3.trans hx4).trans hx5).trans (hx5_10.trans hx11)).trans hx12).trans ((hx13.trans hx14).trans hx15)).trans hx15_18)).wkClosed
      _ mnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  obtain ⟨hst19, hx19, hn19, hrPTy1⟩ := v_leP hst18 (hF.of_vext hx1_18) hrOne18 (hrY1.mono (hx15.trans hx15_18)) l18 hpty1
  obtain ⟨hst20, hx20, hn20, hrPTy2⟩ := v_notP hst19 (hL.of_vext (hx1_18.trans hx19)) hrPTy1 l19 hpty2
  have hx1_20 := (hx1_18.trans hx19).trans hx20
  revert hx15 mf3 hn15 hm3 mnd3 hn16 hn17 hrLhs1 hx18 hn18 hrRhs1 hx15_18 hm1_18 hm2_18 hx19 hn19 hst20 hx20
    hn20 hrPTy2 hx1_20

finish_proof verifier_fuel_entry_branch_schemas_soundP_parts := by
  have hm1_20 : px1.val < v20.next.val := Nat.lt_of_lt_of_le hm1_18 (hx19.trans hx20).nextLe
  have hm2_20 : py1.val < v20.next.val := Nat.lt_of_lt_of_le hm2_18 (hx19.trans hx20).nextLe
  have hm3_20 : pp1.val < v20.next.val := Nat.lt_of_lt_of_le hm3 ((hx15_18.trans hx19).trans hx20).nextLe
  have hrN20 := hrN11.mono ((hx12.trans ((hx13.trans hx14).trans hx15)).trans ((hx15_18.trans hx19).trans hx20))
  have htele2 : VTeles L v20 S_drop g K₀ ([(px1, nat), (py1, nat), (pp1, p_ty2)] : List (U32 × U32)) Γ3b :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hm1_20 hrN20)
      (by simpa using mf2) hm2_20 (hrN20.wkClosed _ (List.nodup_singleton _) (by simpa using hm1_20)))
      (by simpa using mf3) hm3_20 hrPTy2
  have hrN3_20 : VRead L v20 S_drop g K₀ ([px1, py1, pp1]) Γ3b nat P.N :=
    hrN20.wkClosed (ps := [px1, py1, pp1]) Γ3b mnd3 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption)
  obtain ⟨G21, hst21, hx21, hn21, hFalseBeta⟩ := holds_listCheck (Γ := Γ3b) (T := P.N)
    hst20 (hst.vworld_mono hW hx1_20) (by rfl) (by rfl) (htele2) (by exact hrN3_20)
    (by exact hrLhs1.mono ((hx18.trans hx19).trans hx20)) (by exact hrRhs1.mono (hx19.trans hx20)) l20 hhold2 rfl
  exact ⟨G21, hst21, hx1_20.trans hx21,
    by rw [hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14, hn13, hn12'],
    hTrueBeta, hFalseBeta⟩

/-- Twin `Verifier.fuel_entry_branch_schemas` yields `onTrueBeta` and `onFalseBeta`. Consumes 7 hole IDs. -/
theorem verifier_fuel_entry_branch_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hR : RecMatch v S_drop g K₀ L r Rh)
    (hnext : v.next.val + 7 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_entry_branch_schemas v f l r).eval
      (Twin.Body.Kernel.native.Verifier.fuel_entry_branch_schemas v f l r).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 7 ∧
      ClosedCheck L.E (tele3 P.N P.N (Fh.leApp (P.L 1) (Model.Native.v 1))) P.N
        (.app (Fh.onPositive P Rh (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (Rh.goApp (Model.Native.v 1) (Model.Native.v 2) (P.S (Model.Native.v 0)) (Model.Native.v 0) (Fh.ltSuccApp (Model.Native.v 0))) ∧
      ClosedCheck L.E (tele3 P.N P.N (Lh.not (Fh.leApp (P.L 1) (Model.Native.v 1)))) P.N
        (.app (Fh.onZero P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (Rh.baseApp P (Model.Native.v 0)) :=
  verifier_fuel_entry_branch_schemas_soundP_parts hst hW hF hL hR hnext legal hcall

start_proof verifier_fuel_step_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hfootDecLe : CFootprint (maskedNatFree v S_drop) g K₀ f.dec_le) (hkeptDecLe : S_drop f.dec_le = false)
    (hdecLe : DenotesHead L f.dec_le 0 Fh.decLe)
    (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hR : RecMatch v S_drop g K₀ L r Rh)
    (hnext : v.next.val + 14 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_step_schemas v f l r).eval
      (Twin.Body.Kernel.native.Verifier.fuel_step_schemas v f l r).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 14 ∧
      ClosedCheck L.E (Fh.stepTele P) P.N
        (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (P.S (Model.Native.v 2)) (Model.Native.v 3) (Model.Native.v 4))
        (Lh.diteNat P (Fh.leApp (Model.Native.v 0) (Model.Native.v 3)) (ap₂ (Model.Native.w Fh.decLe) (Model.Native.v 0) (Model.Native.v 3))
          (Fh.onFits P Rh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
          (Fh.onShort P Lh Rh (Model.Native.v 0) (Model.Native.v 3))) ∧
      ClosedCheck L.E (Fh.stepTele P) (arrow (Fh.leApp (Model.Native.v 0) (Model.Native.v 3)) P.N)
        (Fh.onFits P Rh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
        (Fh.onFits P Rh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Lh.not (Fh.leApp (Model.Native.v 0) (Model.Native.v 1))) P.N)
        (Fh.onShort P Lh Rh (Model.Native.v 0) (Model.Native.v 1))
        (Fh.onShort P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) := by
  rw [Twin.Body.Kernel.native.Verifier.fuel_step_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall1⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨ctx, a⟩, v2⟩, _, hfc1, l2, hcall2⟩ := body_bind_legal l1 hcall1
  obtain ⟨y, hyIdx, hcall3⟩ := body_bind_lift_ok hcall2
  obtain ⟨hy, hhyIdx, hcall4⟩ := body_bind_lift_ok hcall3
  obtain ⟨fuel, hfuIdx, hcall5⟩ := body_bind_lift_ok hcall4
  obtain ⟨x, hxIdx, hcall6⟩ := body_bind_lift_ok hcall5
  obtain ⟨h, hhIdx, hcall7⟩ := body_bind_lift_ok hcall6
  obtain ⟨⟨sf, v3⟩, _, hsf, l3, hcall8⟩ := body_bind_legal l2 hcall7
  obtain ⟨⟨lhs, v4⟩, _, hlhs, l4, hcall9⟩ := body_bind_legal l3 hcall8
  obtain ⟨⟨p, v5⟩, _, hp, l5, hcall10⟩ := body_bind_legal l4 hcall9
  obtain ⟨⟨d, v6⟩, _, hd, l6, hcall11⟩ := body_bind_legal l5 hcall10
  obtain ⟨⟨t, v7⟩, _, ht, l7, hcall12⟩ := body_bind_legal l6 hcall11
  obtain ⟨⟨e, v8⟩, _, he, l8, hcall13⟩ := body_bind_legal l7 hcall12
  obtain ⟨⟨rhs, v9⟩, _, hdite, l9, hcall14⟩ := body_bind_legal l8 hcall13
  obtain ⟨s0, hs0, hcall15⟩ := body_bind_lift_ok hcall14; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o0, v10⟩, _, hhold, l10, hcall16⟩ := body_bind_legal l9 hcall15
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall16; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, py, y', phy, hy', pf, fuel', px, x', ph, h', hy_ty, h_ty, nat', hctxEq, haEq, htele1,
    hrY, hrHy, hrFu, hrX, hrH⟩ :=
    v_fuel_contextP hst1 (hst.vworld_mono hW hx1) (hF.of_vext hx1) (by rw [hn1]; omega) l1 hfc1
  subst hctxEq; subst haEq
  have hyEq : y = y' := (by simpa [Array.index_usize, Array.make] using hyIdx : y' = y).symm
  have hhyEq : hy = hy' := (by simpa [Array.index_usize, Array.make] using hhyIdx : hy' = hy).symm
  have hfuEq : fuel = fuel' := (by simpa [Array.index_usize, Array.make] using hfuIdx : fuel' = fuel).symm
  have hxEq : x = x' := (by simpa [Array.index_usize, Array.make] using hxIdx : x' = x).symm
  have hhEq : h = h' := (by simpa [Array.index_usize, Array.make] using hhIdx : h' = h).symm
  subst hyEq; subst hhyEq; subst hfuEq; subst hxEq; subst hhEq
  revert nat l2 hsf l3 hlhs l4 hp l5 hd l6 ht l7 he l8 v9 hdite l9 v10 hhold l10 hcall16 hx1 hn1 hrN
    hfootDecLe hkeptDecLe hdecLe hL hR hst2 hx2 hn2 htele1 hF

resume_proof verifier_fuel_step_schemas_soundP_parts := by
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrSF⟩ := v_succP hst2 (hst.vworld_mono hW hx12) hrFu l2 hsf
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrLhs⟩ := v_goP hst3 (hR.of_vext hx13)
    (hrY.mono hx3) (hrHy.mono hx3) hrSF (hrX.mono hx3) (hrH.mono hx3) l3 hlhs
  have hx24 := hx3.trans hx4
  have hx14 := hx12.trans hx24
  obtain ⟨hst5, hx5, hn5, hrP⟩ := v_leP hst4 (hF.of_vext hx14) (hrY.mono hx24) (hrX.mono hx24) l4 hp
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrD⟩ := v_app2P hst5 (cfootprint_of_vext hfootDecLe hx15) hkeptDecLe hdecLe
    (hrY.mono (hx24.trans hx5)) (hrX.mono (hx24.trans hx5)) l5 hd
  have hx26 := (hx24.trans hx5).trans hx6
  have hx16 := hx12.trans hx26
  obtain ⟨hst7, hx7, hn7, hrT⟩ := v_on_fitsP hst6 (hst.vworld_mono hW hx16) (hF.of_vext hx16) (hR.of_vext hx16)
    (hrY.mono hx26) (hrHy.mono hx26) (hrFu.mono hx26) (hrX.mono hx26) (hrH.mono hx26)
    (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 ht
  have hx27 := hx26.trans hx7
  have hx17 := hx12.trans hx27
  obtain ⟨hst8, hx8, hn8, hrE⟩ := v_on_shortP hst7 (hst.vworld_mono hW hx17) (hL.of_vext hx17) (hF.of_vext hx17) (hR.of_vext hx17)
    (hrY.mono hx27) (hrX.mono hx27) l7 he
  have hx28 := hx27.trans hx8
  have hx18 := hx12.trans hx28
  obtain ⟨hst9, hx9, hn9, hrRhs⟩ := v_diteP hst8 (hst.vworld_mono hW hx18) (hL.of_vext hx18)
    (hrP.mono ((hx6.trans hx7).trans hx8)) (hrD.mono (hx7.trans hx8)) (hrT.mono hx8) hrE l8 hdite
  have hx29 := hx28.trans hx9
  have hx19 := hx12.trans hx29
  have hrY9 := hrY.mono hx29
  have hrN9 : VRead L v9 S_drop g K₀ ([py, phy, pf, px, ph]) (Fh.stepTele P) nat P.N :=
    (hrN.mono (hx2.trans hx29)).wkClosed (ps := [py, phy, pf, px, ph]) (Fh.stepTele P) hrY9.1 hrY9.2.1
  revert hx12 hn3 hx13 hn4 hrLhs hx14 hx5 hn5 hx15 hx6 hn6 hx16 hx7 hn7 hx17 hx8 hn8 hx18 hst9 hx9 hn9 hrRhs
    hx29 hx19 hrN9

resume_proof verifier_fuel_step_schemas_soundP_parts := by
  obtain ⟨G10, hst10, hx10, hn10, hStep⟩ := holds_listCheck (Γ := Fh.stepTele P) (T := P.N)
    hst9 (hst.vworld_mono hW hx19) (by rfl) (by rfl) (htele1.mono hx29)
    (by exact hrN9) (by exact hrLhs.mono ((((hx5.trans hx6).trans hx7).trans hx8).trans hx9)) (by exact hrRhs) l9 hhold rfl
  revert hst10 hx10 hn10 hStep

resume_proof verifier_fuel_step_schemas_soundP_parts := by
  have hx1_10 := hx19.trans hx10
  have hn10' : v10.next.val = v.next.val + 6 := by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2: stepTrueType (5 + 1 holes)
  obtain ⟨⟨⟨ctx1, args1⟩, v11⟩, _, hfc2, l11, hcall17⟩ := body_bind_legal l10 hcall16
  obtain ⟨⟨t1, v12⟩, _, ht1, l12, hcall18⟩ := body_bind_legal l11 hcall17
  obtain ⟨i0, hi0, hcall19⟩ := body_bind_lift_ok hcall18
  obtain ⟨i1, hi1, hcall20⟩ := body_bind_lift_ok hcall19
  obtain ⟨⟨p1, v13⟩, _, hp1, l13, hcall21⟩ := body_bind_legal l12 hcall20
  obtain ⟨⟨ty, v14⟩, _, harr1, l14, hcall22⟩ := body_bind_legal l13 hcall21
  obtain ⟨s1, hs1, hcall23⟩ := body_bind_lift_ok hcall22; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o1, v15⟩, _, hty1, l15, hcall24⟩ := body_bind_legal l14 hcall23
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall24; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst11, hx11, hn11, py1, y1, phy1, hy1, pf1, fuel1, px1, x1, ph1, h1, hy_ty1, h_ty1, nat1, hctx1Eq, hargs1Eq, htele2,
    hrY1, hrHy1, hrFu1, hrX1, hrH1⟩ :=
    v_fuel_contextP hst10 (hst.vworld_mono hW hx1_10) (hF.of_vext hx1_10) (by omega) l10 hfc2
  subst hctx1Eq; subst hargs1Eq
  have hi0Eq : i0 = y1 := (by simpa [Array.index_usize, Array.make] using hi0 : y1 = i0).symm
  have hi1Eq : i1 = x1 := (by simpa [Array.index_usize, Array.make] using hi1 : x1 = i1).symm
  subst hi0Eq; subst hi1Eq
  have hx1_11 := hx1_10.trans hx11
  revert hn10' l11 ht1 l12 v13 hp1 l13 harr1 l14 v15 hty1 l15 hcall24 hx1_11 hst11 hn11 htele2 hrHy1 hrFu1
    hrH1

resume_proof verifier_fuel_step_schemas_soundP_parts := by
  obtain ⟨hst12, hx12, hn12, hrT1⟩ := v_on_fitsP hst11 (hst.vworld_mono hW hx1_11) (hF.of_vext hx1_11) (hR.of_vext hx1_11)
    hrY1 hrHy1 hrFu1 hrX1 hrH1 (by rw [hn11, hn10']; omega) l11 ht1
  have hx1_12 := hx1_11.trans hx12
  obtain ⟨hst13, hx13, hn13, hrP1⟩ := v_leP hst12 (hF.of_vext hx1_12) (hrY1.mono hx12) (hrX1.mono hx12) l12 hp1
  have hrY1_13 := hrY1.mono (hx12.trans hx13)
  have hrN13 : VRead L v13 S_drop g K₀ ([py1, phy1, pf1, px1, ph1]) (Fh.stepTele P) nat P.N :=
    (hrN.mono (((hx2.trans (hx29.trans hx10)).trans hx11).trans (hx12.trans hx13))).wkClosed (ps := [py1, phy1, pf1, px1, ph1]) (Fh.stepTele P) hrY1_13.1 hrY1_13.2.1
  obtain ⟨hst14, hx14, hn14, hrTy1⟩ := v_arrowP hst13 hrP1 hrN13 l13 harr1
  have hx11_14 := (hx12.trans hx13).trans hx14
  have hx1_14 := hx1_11.trans hx11_14
  obtain ⟨G15, hst15, hx15, hn15, hStepTrueTy⟩ := typed_listCheck (Γ := Fh.stepTele P)
    hst14 (hst.vworld_mono hW hx1_14) (by rfl) (by rfl) (htele2.mono hx11_14)
    (by exact hrTy1) (by exact hrT1.mono (hx13.trans hx14)) l14 hty1 rfl
  have hx1_15 := hx1_14.trans hx15
  have hn15' : v15.next.val = v.next.val + 12 := by rw [hn15, hn14, hn13, hn12, hn11, hn10']
  -- Check 3: stepFalseType (2 holes)
  obtain ⟨⟨⟨py2, y2⟩, v16⟩, _, hh1, l16, hcall25⟩ := body_bind_legal l15 hcall24
  revert hx11_14 hst15 hx15 hStepTrueTy hx1_15 hn15' py2 hh1 l16 hcall25

resume_proof verifier_fuel_step_schemas_soundP_parts := by
  obtain ⟨⟨⟨px2, x2⟩, v17⟩, _, hh2, l17, hcall26⟩ := body_bind_legal l16 hcall25
  obtain ⟨⟨e1, v18⟩, _, he1, l18, hcall27⟩ := body_bind_legal l17 hcall26
  obtain ⟨⟨p2, v19⟩, _, hp2, l19, hcall28⟩ := body_bind_legal l18 hcall27
  obtain ⟨⟨np, v20⟩, _, hnp, l20, hcall29⟩ := body_bind_legal l19 hcall28
  obtain ⟨⟨ty1, v21⟩, _, harr2, l21, hcall30⟩ := body_bind_legal l20 hcall29
  obtain ⟨s2, hs2, hcall31⟩ := body_bind_lift_ok hcall30; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o2, v22⟩, _, hty2, _, hcall32⟩ := body_bind_legal l21 hcall31
  cases o2
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall32; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall32
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hst16, hx16, -, -, hn16, hk1, hrY2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst15 ⟨List.nodup_nil, by simp⟩ (by omega) l15 hh1
  obtain ⟨hst17, hx17, -, kf2, hn17, hk2, hrX2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py2]) (Γ := tele1 P.N) (D := P.N) hst16 ⟨by simp, by simpa using hk1⟩ (by omega) l16 hh2
  have hx1_17 := (hx1_15.trans hx16).trans hx17
  have hk1_17 : py2.val < v17.next.val := Nat.lt_of_lt_of_le hk1 hx17.nextLe
  have knd2 : ([py2, px2] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using kf2, List.nodup_singleton _⟩
  have hrY2_17 := VRead.wkVar (hrY2.mono hx17) kf2 hk2 (tele2 P.N P.N)
  obtain ⟨hst18, hx18, hn18, hrE1⟩ :=
    v_on_shortP hst17 (hst.vworld_mono hW hx1_17) (hL.of_vext hx1_17) (hF.of_vext hx1_17) (hR.of_vext hx1_17) hrY2_17 hrX2 l17 he1
  have hx1_18 := hx1_17.trans hx18
  obtain ⟨hst19, hx19, hn19, hrP2⟩ := v_leP hst18 (hF.of_vext hx1_18) (hrY2_17.mono hx18) (hrX2.mono hx18) l18 hp2
  obtain ⟨hst20, hx20, hn20, hrNP⟩ := v_notP hst19 (hL.of_vext (hx1_18.trans hx19)) hrP2 l19 hnp
  have hx15_20 := (((hx16.trans hx17).trans hx18).trans hx19).trans hx20
  have hk1_20 : py2.val < v20.next.val := Nat.lt_of_lt_of_le hk1_17 ((hx18.trans hx19).trans hx20).nextLe
  revert px2 v20 l20 v21 harr2 l21 hty2 hn16 kf2 hn17 hk2 knd2 hx18 hn18 hrE1 hx19 hn19 hst20 hx20 hn20 hrNP
    hx15_20 hk1_20

finish_proof verifier_fuel_step_schemas_soundP_parts := by
  have hk2_20 : px2.val < v20.next.val := Nat.lt_of_lt_of_le hk2 ((hx18.trans hx19).trans hx20).nextLe
  have hrN20 := hrN.mono (((((hx2.trans (hx29.trans hx10)).trans hx11).trans (hx11_14.trans hx15)).trans hx15_20))
  obtain ⟨hst21, hx21, hn21, hrTy2⟩ := v_arrowP hst20 hrNP
    (hrN20.wkClosed _ knd2 fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption) l20 harr2
  have hx1_21 := hx1_15.trans (hx15_20.trans hx21)
  have hk1_21 : py2.val < v21.next.val := Nat.lt_of_lt_of_le hk1_20 hx21.nextLe
  have hk2_21 : px2.val < v21.next.val := Nat.lt_of_lt_of_le hk2_20 hx21.nextLe
  have hrN21 := hrN20.mono hx21
  have htele3 : VTeles L v21 S_drop g K₀ ([(py2, nat), (px2, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hk1_21 hrN21)
      (by simpa using kf2) hk2_21 (hrN21.wkClosed _ (List.nodup_singleton _) (by simpa using hk1_21))
  obtain ⟨G22, hst22, hx22, hn22, hStepFalseTy⟩ := typed_listCheck (Γ := tele2 P.N P.N)
    hst21 (hst.vworld_mono hW hx1_21) (by rfl) (by rfl) (htele3) (by exact hrTy2) (by exact hrE1.mono ((hx19.trans hx20).trans hx21)) l21 hty2 rfl
  exact ⟨G22, hst22, hx1_21.trans hx22,
    by rw [hn22, hn21, hn20, hn19, hn18, hn17, hn16, hn15'],
    hStep, hStepTrueTy, hStepFalseTy⟩

/-- Twin `Verifier.fuel_step_schemas` yields `step`, `stepTrueType`, `stepFalseType`. Consumes 14 hole IDs. -/
theorem verifier_fuel_step_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hfootDecLe : CFootprint (maskedNatFree v S_drop) g K₀ f.dec_le) (hkeptDecLe : S_drop f.dec_le = false)
    (hdecLe : DenotesHead L f.dec_le 0 Fh.decLe)
    (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hR : RecMatch v S_drop g K₀ L r Rh)
    (hnext : v.next.val + 14 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_step_schemas v f l r).eval
      (Twin.Body.Kernel.native.Verifier.fuel_step_schemas v f l r).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 14 ∧
      ClosedCheck L.E (Fh.stepTele P) P.N
        (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (P.S (Model.Native.v 2)) (Model.Native.v 3) (Model.Native.v 4))
        (Lh.diteNat P (Fh.leApp (Model.Native.v 0) (Model.Native.v 3)) (ap₂ (Model.Native.w Fh.decLe) (Model.Native.v 0) (Model.Native.v 3))
          (Fh.onFits P Rh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
          (Fh.onShort P Lh Rh (Model.Native.v 0) (Model.Native.v 3))) ∧
      ClosedCheck L.E (Fh.stepTele P) (arrow (Fh.leApp (Model.Native.v 0) (Model.Native.v 3)) P.N)
        (Fh.onFits P Rh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
        (Fh.onFits P Rh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Lh.not (Fh.leApp (Model.Native.v 0) (Model.Native.v 1))) P.N)
        (Fh.onShort P Lh Rh (Model.Native.v 0) (Model.Native.v 1))
        (Fh.onShort P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) :=
  verifier_fuel_step_schemas_soundP_parts hst hW hF hfootDecLe hkeptDecLe hdecLe hL hR hnext legal hcall

start_proof fuel_step_go_congrP {v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 : native.Verifier}
    {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {r : native.Recursion} {Rh : RecHeads L.E}
    {nat one py2 y2 phy1 hy1 pf1 fuel1 px2 x2 ph1 h1 hy_ty1 h_ty1 e1 : U32}
    {o : Option InputId}
    {q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 r21 r22 r23 r24 r25 r26 r27 r28 : Cursor pureSignature}
    (hst21 : VState G Δ v21) (hW : VWorld v21 S_drop g K₀ L P Bl)
    (hF : FuelMatch v21 S_drop g K₀ L f Fh) (hR : RecMatch v21 S_drop g K₀ L r Rh)
    (hrN : VRead L v21 S_drop g K₀ List.nil .nil nat P.N)
    (hrOne : VRead L v21 S_drop g K₀ List.nil .nil one (P.L 1))
    (hnext : v21.next.val + 5 < 2 ^ 32)
    (l21 : AllReplies (LegalReply pureClosures o) q21)
    (l22 : AllReplies (LegalReply pureClosures o) q22)
    (l23 : AllReplies (LegalReply pureClosures o) q23)
    (l24 : AllReplies (LegalReply pureClosures o) q24)
    (l25 : AllReplies (LegalReply pureClosures o) q25)
    (l26 : AllReplies (LegalReply pureClosures o) q26)
    (l27 : AllReplies (LegalReply pureClosures o) q27)
    (l28 : AllReplies (LegalReply pureClosures o) q28)
    (l29 : AllReplies (LegalReply pureClosures o) q29)
    (hh5 : (Twin.Body.Kernel.native.Verifier.hole v21).eval (Twin.Body.Kernel.native.Verifier.hole v21).entry q21 = .ok (((py2, y2), v22), r21))
    (hh6 : (Twin.Body.Kernel.native.Verifier.hole v22).eval (Twin.Body.Kernel.native.Verifier.hole v22).entry q22 = .ok (((phy1, hy1), v23), r22))
    (hh7 : (Twin.Body.Kernel.native.Verifier.hole v23).eval (Twin.Body.Kernel.native.Verifier.hole v23).entry q23 = .ok (((pf1, fuel1), v24), r23))
    (hh8 : (Twin.Body.Kernel.native.Verifier.hole v24).eval (Twin.Body.Kernel.native.Verifier.hole v24).entry q24 = .ok (((px2, x2), v25), r24))
    (hh9 : (Twin.Body.Kernel.native.Verifier.hole v25).eval (Twin.Body.Kernel.native.Verifier.hole v25).entry q25 = .ok (((ph1, h1), v26), r25))
    (hhy1 : (Twin.Body.Kernel.native.Verifier.le v26 f one y2).eval (Twin.Body.Kernel.native.Verifier.le v26 f one y2).entry q26 = .ok ((hy_ty1, v27), r26))
    (hht1 : (Twin.Body.Kernel.native.Verifier.lt v27 f x2 fuel1).eval (Twin.Body.Kernel.native.Verifier.lt v27 f x2 fuel1).entry q27 = .ok ((h_ty1, v28), r27))
    (hgo1 : (Twin.Body.Kernel.native.Verifier.go v28 r (Array.make 5#usize ([y2, hy1, fuel1, x2, h1]))).eval
      (Twin.Body.Kernel.native.Verifier.go v28 r (Array.make 5#usize ([y2, hy1, fuel1, x2, h1]))).entry q28 = .ok ((e1, v29), r28))
    (hty1 : (Twin.Body.Kernel.native.Verifier.typed v29
        (Array.to_slice (Array.make 5#usize ([(py2, nat), (phy1, hy_ty1), (pf1, nat), (px2, nat), (ph1, h_ty1)]))) nat e1).eval
      (Twin.Body.Kernel.native.Verifier.typed v29
        (Array.to_slice (Array.make 5#usize ([(py2, nat), (phy1, hy_ty1), (pf1, nat), (px2, nat), (ph1, h_ty1)]))) nat e1).entry q29 = .ok ((some (), v30), q30)) :
    ∃ G30, VState G30 Δ v30 ∧ VExt v21 v30 ∧ v30.next.val = v21.next.val + 5 ∧
      ClosedCheck L.E (tele5 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N (Fh.ltApp P (Model.Native.v 3) (Model.Native.v 2))) P.N
        (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
        (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) := by
  obtain ⟨hst22, hx22, -, -, hn22, hk1, hrY2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst21 ⟨List.nodup_nil, by simp⟩ (by omega) l21 hh5
  obtain ⟨hst23, hx23, -, kf2, hn23, hk2, hrHy1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py2]) (Γ := tele1 P.N)
      (D := Fh.leApp (P.L 1) (Model.Native.v (k := 1) 0)) hst22 ⟨by simp, by simpa using hk1⟩ (by omega) l22 hh6
  have hk1_23 : py2.val < v23.next.val := Nat.lt_of_lt_of_le hk1 hx23.nextLe
  have knd2 : ([py2, phy1] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using kf2, List.nodup_singleton _⟩
  obtain ⟨hst24, hx24, -, kf3, hn24, hk3, hrFu1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py2, phy1]) (Γ := tele2 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)))
      (D := P.N) hst23 ⟨knd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by omega) l23 hh7
  have hk1_24 : py2.val < v24.next.val := Nat.lt_of_lt_of_le hk1_23 hx24.nextLe
  have hk2_24 : phy1.val < v24.next.val := Nat.lt_of_lt_of_le hk2 hx24.nextLe
  have knd3 : ([py2, phy1, pf1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨knd2, List.nodup_singleton pf1, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact kf3 (hEq ▸ ha)⟩
  obtain ⟨hst25, hx25, -, kf4, hn25, hk4, hrX2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py2, phy1, pf1]) (Γ := tele3 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N)
      (D := P.N) hst24 ⟨knd3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩ (by omega) l24 hh8
  have hk1_25 : py2.val < v25.next.val := Nat.lt_of_lt_of_le hk1_24 hx25.nextLe
  have hk2_25 : phy1.val < v25.next.val := Nat.lt_of_lt_of_le hk2_24 hx25.nextLe
  have hk3_25 : pf1.val < v25.next.val := Nat.lt_of_lt_of_le hk3 hx25.nextLe
  have knd4 : ([py2, phy1, pf1, px2] : List U32).Nodup :=
    List.nodup_append.mpr ⟨knd3, List.nodup_singleton px2, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact kf4 (hEq ▸ ha)⟩
  obtain ⟨hst26, hx26, -, kf5, hn26, hk5, hrH1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py2, phy1, pf1, px2])
      (Γ := tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N)
      (D := Fh.ltApp P (Model.Native.v (k := 4) 3) (Model.Native.v (k := 4) 2)) hst25
      ⟨knd4, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption⟩ (by omega) l25 hh9
  have hx21_26 := (((hx22.trans hx23).trans hx24).trans hx25).trans hx26
  have hk1_26 : py2.val < v26.next.val := Nat.lt_of_lt_of_le hk1_25 hx26.nextLe
  have hk2_26 : phy1.val < v26.next.val := Nat.lt_of_lt_of_le hk2_25 hx26.nextLe
  have hk3_26 : pf1.val < v26.next.val := Nat.lt_of_lt_of_le hk3_25 hx26.nextLe
  have hk4_26 : px2.val < v26.next.val := Nat.lt_of_lt_of_le hk4 hx26.nextLe
  have knd5 : ([py2, phy1, pf1, px2, ph1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨knd4, List.nodup_singleton ph1, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact kf5 (hEq ▸ ha)⟩
  have hrOne26 : VRead L v26 S_drop g K₀ ([py2]) (tele1 P.N) one (P.L 1) :=
    (hrOne.mono hx21_26).wkClosed _ (List.nodup_singleton _) (by simpa using hk1_26)
  have hrY2_1 : VRead L v26 S_drop g K₀ ([py2]) (tele1 P.N) y2 (Model.Native.v (k := 1) 0) :=
    hrY2.mono (((hx23.trans hx24).trans hx25).trans hx26)
  obtain ⟨hst27, hx27, hn27, hrHyTy1⟩ := v_leP hst26 (hF.of_vext hx21_26) hrOne26 hrY2_1 l26 hhy1
  have hx21_27 := hx21_26.trans hx27
  have hk4_27 : px2.val < v27.next.val := Nat.lt_of_lt_of_le hk4_26 hx27.nextLe
  have hrFu1_4 := VRead.wkVar (hrFu1.mono ((hx25.trans hx26).trans hx27)) kf4 hk4_27
    (tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N)
  obtain ⟨hst28, hx28, hn28, hrHTy1⟩ := v_ltP hst27 (hst21.vworld_mono hW hx21_27) (hF.of_vext hx21_27)
    (hrX2.mono (hx26.trans hx27)) hrFu1_4 l27 hht1
  have hx26_28 := hx27.trans hx28
  have hx21_28 := hx21_26.trans hx26_28
  have hk2_28 : phy1.val < v28.next.val := Nat.lt_of_lt_of_le hk2_26 hx26_28.nextLe
  have hk3_28 : pf1.val < v28.next.val := Nat.lt_of_lt_of_le hk3_26 hx26_28.nextLe
  have hk4_28 : px2.val < v28.next.val := Nat.lt_of_lt_of_le hk4_26 hx26_28.nextLe
  have hk5_28 : ph1.val < v28.next.val := Nat.lt_of_lt_of_le hk5 hx26_28.nextLe
  revert hn22 kf2 hn23 hrHy1 knd2 hx24 kf3 hn24 knd3 hx25 kf4 hn25 hrX2 hx26 kf5 hn26 hrH1 hk1_26 knd5 hrY2_1
    hn27 hrHyTy1 hrFu1_4 hst28 hx28 hn28 hrHTy1 hx26_28 hx21_28 hk2_28 hk3_28 hk4_28 hk5_28 hR hrN l28 l29
    hgo1

resume_proof fuel_step_go_congrP := by
  let Γ5 := tele5 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N (Fh.ltApp P (Model.Native.v 3) (Model.Native.v 2))
  have hrY2_5 : VRead L v28 S_drop g K₀ ([py2, phy1, pf1, px2, ph1]) Γ5 y2 (Model.Native.v (k := 5) 0) :=
    VRead.wkVar (VRead.wkVar (VRead.wkVar (VRead.wkVar (hrY2_1.mono hx26_28) kf2 hk2_28
      (tele2 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)))) kf3 hk3_28
      (tele3 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N)) kf4 hk4_28
      (tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N)) kf5 hk5_28 Γ5
  have hrHy1_5 : VRead L v28 S_drop g K₀ ([py2, phy1, pf1, px2, ph1]) Γ5 hy1 (Model.Native.v (k := 5) 1) :=
    VRead.wkVar (VRead.wkVar (VRead.wkVar (hrHy1.mono (((hx24.trans hx25).trans hx26).trans hx26_28)) kf3 hk3_28
      (tele3 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N)) kf4 hk4_28
      (tele4 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N)) kf5 hk5_28 Γ5
  have hrFu1_5 : VRead L v28 S_drop g K₀ ([py2, phy1, pf1, px2, ph1]) Γ5 fuel1 (Model.Native.v (k := 5) 2) :=
    VRead.wkVar (hrFu1_4.mono hx28) kf5 hk5_28 Γ5
  have hrX2_5 : VRead L v28 S_drop g K₀ ([py2, phy1, pf1, px2, ph1]) Γ5 x2 (Model.Native.v (k := 5) 3) :=
    VRead.wkVar (hrX2.mono (hx26.trans hx26_28)) kf5 hk5_28 Γ5
  have hrH1_5 : VRead L v28 S_drop g K₀ ([py2, phy1, pf1, px2, ph1]) Γ5 h1 (Model.Native.v (k := 5) 4) :=
    hrH1.mono hx26_28
  obtain ⟨hst29, hx29, hn29, hrGo1⟩ := v_goP hst28 (hR.of_vext hx21_28)
    hrY2_5 hrHy1_5 hrFu1_5 hrX2_5 hrH1_5 l28 hgo1
  have hx21_29 := hx21_28.trans hx29
  have hk1_29 : py2.val < v29.next.val := Nat.lt_of_lt_of_le hk1_26 (hx26_28.trans hx29).nextLe
  have hk2_29 : phy1.val < v29.next.val := Nat.lt_of_lt_of_le hk2_28 hx29.nextLe
  have hk3_29 : pf1.val < v29.next.val := Nat.lt_of_lt_of_le hk3_28 hx29.nextLe
  have hk4_29 : px2.val < v29.next.val := Nat.lt_of_lt_of_le hk4_28 hx29.nextLe
  have hk5_29 : ph1.val < v29.next.val := Nat.lt_of_lt_of_le hk5_28 hx29.nextLe
  have hrN29 := hrN.mono hx21_29
  revert hst29 hx29 hn29 hrGo1 hx21_29 hk1_29 hk2_29 hk3_29 hk4_29 hk5_29 hrN29

finish_proof fuel_step_go_congrP := by
  have htele3 : VTeles L v29 S_drop g K₀
      ([(py2, nat), (phy1, hy_ty1), (pf1, nat), (px2, nat), (ph1, h_ty1)] : List (U32 × U32)) Γ5 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hk1_29 hrN29)
      (by simpa using kf2) hk2_29 (hrHyTy1.mono (hx28.trans hx29)))
      (by simpa using kf3) hk3_29 (hrN29.wkClosed _ knd2 fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption))
      (by simpa using kf4) hk4_29 (hrN29.wkClosed _ knd3 fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption))
      (by simpa using kf5) hk5_29 (hrHTy1.mono hx29)
  have hrN5_29 : VRead L v29 S_drop g K₀ ([py2, phy1, pf1, px2, ph1]) Γ5 nat P.N :=
    hrN29.wkClosed (ps := [py2, phy1, pf1, px2, ph1]) Γ5 knd5 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption)
  obtain ⟨G30, hst30, hx30, hn30, hGoCongr⟩ := typed_listCheck (Γ := Γ5) (T := P.N)
    hst29 (hst21.vworld_mono hW hx21_29) (by rfl) (by rfl) (htele3) (by exact hrN5_29) (by exact hrGo1) l29 hty1 rfl
  exact ⟨G30, hst30, hx21_29.trans hx30, by rw [hn30, hn29, hn28, hn27, hn26, hn25, hn24, hn23, hn22], hGoCongr⟩

start_proof verifier_fuel_step_branch_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hR : RecMatch v S_drop g K₀ L r Rh)
    (hnext : v.next.val + 16 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas v f l r).eval
      (Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas v f l r).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 16 ∧
      ClosedCheck L.E ((Fh.stepTele P).snoc (Fh.leApp (Model.Native.v 0) (Model.Native.v 3))) P.N
        (.app (Fh.onFits P Rh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) (Model.Native.v 5))
        (Rh.stepApp P (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2)
          (ap₂ (Model.Native.w Fh.sub) (Model.Native.v 3) (Model.Native.v 0))
          (Fh.lemmaApp (Model.Native.v 3) (Model.Native.v 0) (Model.Native.v 2) (Model.Native.v 1) (Model.Native.v 5) (Model.Native.v 4)))) ∧
      ClosedCheck L.E (tele3 P.N P.N (Lh.not (Fh.leApp (Model.Native.v 0) (Model.Native.v 1)))) P.N
        (.app (Fh.onShort P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2)) (Rh.baseApp P (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele5 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N (Fh.ltApp P (Model.Native.v 3) (Model.Native.v 2))) P.N
        (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
        (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) ∧
      ClosedCheck L.E (tele1 P.N) P.N (Rh.stepApp P (Model.Native.v 0)) (Rh.stepApp P (Model.Native.v 0)) := by
  rw [Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall1⟩ := body_bind_legal legal hcall
  obtain ⟨⟨one, v2⟩, _, hone, l2, hcall2⟩ := body_bind_legal l1 hcall1
  obtain ⟨⟨⟨ctx, a⟩, v3⟩, _, hfc, l3, hcall3⟩ := body_bind_legal l2 hcall2
  obtain ⟨y, hyIdx, hcall4⟩ := body_bind_lift_ok hcall3
  obtain ⟨hy, hhyIdx, hcall5⟩ := body_bind_lift_ok hcall4
  obtain ⟨fuel, hfuIdx, hcall6⟩ := body_bind_lift_ok hcall5
  obtain ⟨x, hxIdx, hcall7⟩ := body_bind_lift_ok hcall6
  obtain ⟨h, hhIdx, hcall8⟩ := body_bind_lift_ok hcall7
  obtain ⟨⟨⟨pp, p⟩, v4⟩, _, hh1, l4, hcall9⟩ := body_bind_legal l3 hcall8
  obtain ⟨⟨t, v5⟩, _, ht, l5, hcall10⟩ := body_bind_legal l4 hcall9
  obtain ⟨s0, hs0, hcall11⟩ := body_bind_lift_ok hcall10; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨lhs, v6⟩, _, hlhs, l6, hcall12⟩ := body_bind_legal l5 hcall11
  obtain ⟨⟨xy, v7⟩, _, hsub, l7, hcall13⟩ := body_bind_legal l6 hcall12
  obtain ⟨⟨lem, v8⟩, _, hlem, l8, hcall14⟩ := body_bind_legal l7 hcall13
  obtain ⟨⟨call, v9⟩, _, hgo, l9, hcall15⟩ := body_bind_legal l8 hcall14
  obtain ⟨⟨rhs, v10⟩, _, hstep, l10, hcall16⟩ := body_bind_legal l9 hcall15
  obtain ⟨⟨p_ty, v11⟩, _, hpty, l11, hcall17⟩ := body_bind_legal l10 hcall16
  obtain ⟨p1, hp1Idx, hcall18⟩ := body_bind_lift_ok hcall17
  obtain ⟨p2, hp2Idx, hcall19⟩ := body_bind_lift_ok hcall18
  obtain ⟨p3, hp3Idx, hcall20⟩ := body_bind_lift_ok hcall19
  obtain ⟨p4, hp4Idx, hcall21⟩ := body_bind_lift_ok hcall20
  obtain ⟨p5, hp5Idx, hcall22⟩ := body_bind_lift_ok hcall21
  obtain ⟨s1, hs1, hcall23⟩ := body_bind_lift_ok hcall22; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o0, v12⟩, _, hhold1, l12, hcall24⟩ := body_bind_legal l11 hcall23
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall24; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrOne⟩ := v_litP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hone
  obtain ⟨hst3, hx3, hn3, py, y', phy, hy', pf, fuel', px, x', ph, h', hy_ty, h_ty, nat', hctxEq, haEq, htele0,
    hrY, hrHy, hrFu, hrX, hrH⟩ :=
    v_fuel_contextP hst2 (hst.vworld_mono hW (hx1.trans hx2)) (hF.of_vext (hx1.trans hx2)) (by rw [hn2, hn1]; omega) l2 hfc
  subst hctxEq; subst haEq
  have hyEq : y = y' := (by simpa [Array.index_usize, Array.make] using hyIdx : y' = y).symm
  have hhyEq : hy = hy' := (by simpa [Array.index_usize, Array.make] using hhyIdx : hy' = hy).symm
  have hfuEq : fuel = fuel' := (by simpa [Array.index_usize, Array.make] using hfuIdx : fuel' = fuel).symm
  have hxEq : x = x' := (by simpa [Array.index_usize, Array.make] using hxIdx : x' = x).symm
  have hhEq : h = h' := (by simpa [Array.index_usize, Array.make] using hhIdx : h' = h).symm
  have hp1Eq : p1 = (py, nat') := (by simpa [Array.index_usize, Array.make] using hp1Idx : (py, nat') = p1).symm
  have hp2Eq : p2 = (phy, hy_ty) := (by simpa [Array.index_usize, Array.make] using hp2Idx : (phy, hy_ty) = p2).symm
  have hp3Eq : p3 = (pf, nat') := (by simpa [Array.index_usize, Array.make] using hp3Idx : (pf, nat') = p3).symm
  have hp4Eq : p4 = (px, nat') := (by simpa [Array.index_usize, Array.make] using hp4Idx : (px, nat') = p4).symm
  have hp5Eq : p5 = (ph, h_ty) := (by simpa [Array.index_usize, Array.make] using hp5Idx : (ph, h_ty) = p5).symm
  subst hyEq; subst hhyEq; subst hfuEq; subst hxEq; subst hhEq
  subst hp1Eq; subst hp2Eq; subst hp3Eq; subst hp4Eq; subst hp5Eq
  revert nat l3 pp p v4 hh1 l4 ht l5 hlhs l6 hsub l7 hlem l8 hgo l9 hstep l10 p_ty v11 hpty l11 v12 hhold1 l12
    hcall24 hx1 hn1 hrN hst2 hx2 hn2 hrOne hL hR hst3 hx3 hn3 htele0 hrY hrHy hrFu hrX hrH

resume_proof verifier_fuel_step_branch_schemas_soundP_parts := by
  have hx13 := (hx1.trans hx2).trans hx3
  let Γ6 := (Fh.stepTele P).snoc (Fh.leApp (Model.Native.v (k := 5) 0) (Model.Native.v (k := 5) 3))
  obtain ⟨hst4, hx4, -, hf6, hn4, hl6, hrP⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py, phy, pf, px, ph]) (Γ := Fh.stepTele P)
      (D := Fh.leApp (Model.Native.v (k := 5) 0) (Model.Native.v (k := 5) 3)) hst3 ⟨hrY.1, hrY.2.1⟩ (by rw [hn3, hn2, hn1]; omega) l3 hh1
  have hx14 := hx13.trans hx4
  have hrY6 : VRead L v4 S_drop g K₀ ([py, phy, pf, px, ph, pp]) Γ6 y (Model.Native.v (k := 6) 0) :=
    VRead.wkVar (hrY.mono hx4) hf6 hl6 Γ6
  have hrHy6 : VRead L v4 S_drop g K₀ ([py, phy, pf, px, ph, pp]) Γ6 hy (Model.Native.v (k := 6) 1) :=
    VRead.wkVar (hrHy.mono hx4) hf6 hl6 Γ6
  have hrFu6 : VRead L v4 S_drop g K₀ ([py, phy, pf, px, ph, pp]) Γ6 fuel (Model.Native.v (k := 6) 2) :=
    VRead.wkVar (hrFu.mono hx4) hf6 hl6 Γ6
  have hrX6 : VRead L v4 S_drop g K₀ ([py, phy, pf, px, ph, pp]) Γ6 x (Model.Native.v (k := 6) 3) :=
    VRead.wkVar (hrX.mono hx4) hf6 hl6 Γ6
  have hrH6 : VRead L v4 S_drop g K₀ ([py, phy, pf, px, ph, pp]) Γ6 h (Model.Native.v (k := 6) 4) :=
    VRead.wkVar (hrH.mono hx4) hf6 hl6 Γ6
  have hrP_6 : VRead L v4 S_drop g K₀ ([py, phy, pf, px, ph, pp]) Γ6 p (Model.Native.v (k := 6) 5) := hrP
  obtain ⟨hst5, hx5, hn5, hrT⟩ := v_on_fitsP hst4 (hst.vworld_mono hW hx14) (hF.of_vext hx14) (hR.of_vext hx14)
    hrY6 hrHy6 hrFu6 hrX6 hrH6 (by rw [hn4, hn3, hn2, hn1]; omega) l4 ht
  obtain ⟨hst6, hx6, hn6, hrLhs⟩ := v_app1P hst5 hrT (hrP_6.mono hx5) l5 hlhs
  have hx46 := hx5.trans hx6
  revert hx13 hx4 hf6 hn4 hl6 hx14 hrY6 hrHy6 hrFu6 hrX6 hrH6 hrP_6 hn5 hst6 hn6 hrLhs hx46

resume_proof verifier_fuel_step_branch_schemas_soundP_parts := by
  have hx16 := hx14.trans hx46
  obtain ⟨hst7, hx7, hn7, hrXY⟩ := v_app2P hst6 (cfootprint_of_vext hF.footSub hx16) hF.keptSub hF.sub (hrX6.mono hx46) (hrY6.mono hx46) l6 hsub
  have hx47 := hx46.trans hx7
  have hx17 := hx14.trans hx47
  obtain ⟨hst8, hx8, hn8, hrLem⟩ := v_fuel_lemmaP hst7 (hF.of_vext hx17)
    (hrX6.mono hx47) (hrY6.mono hx47) (hrFu6.mono hx47) (hrHy6.mono hx47) (hrP_6.mono hx47) (hrH6.mono hx47) l7 hlem
  have hx48 := hx47.trans hx8
  have hx18 := hx14.trans hx48
  obtain ⟨hst9, hx9, hn9, hrGo⟩ := v_goP hst8 (hR.of_vext hx18)
    (hrY6.mono hx48) (hrHy6.mono hx48) (hrFu6.mono hx48) (hrXY.mono hx8) hrLem l8 hgo
  have hx49 := hx48.trans hx9
  have hx19 := hx14.trans hx49
  obtain ⟨hst10, hx10, hn10, hrRhs⟩ := v_stepP hst9 (hst.vworld_mono hW hx19) (hR.of_vext hx19) hrGo l9 hstep
  have hx3_10 := hx4.trans (hx49.trans hx10)
  have hx1_10 := hx13.trans hx3_10
  obtain ⟨hst11, hx11, hn11, hrPTy⟩ := v_leP hst10 (hF.of_vext hx1_10) (hrY.mono hx3_10) (hrX.mono hx3_10) l10 hpty
  have hx1_11 := hx1_10.trans hx11
  have hl6_11 : pp.val < v11.next.val := Nat.lt_of_lt_of_le hl6 ((hx49.trans hx10).trans hx11).nextLe
  have hrY6_11 := hrY6.mono ((hx49.trans hx10).trans hx11)
  have htele1 : VTeles L v11 S_drop g K₀
      ([(py, nat'), (phy, hy_ty), (pf, nat'), (px, nat'), (ph, h_ty), (pp, p_ty)] : List (U32 × U32)) Γ6 :=
    VTeles.snoc (htele0.mono (hx3_10.trans hx11)) (by simpa using hf6) hl6_11 hrPTy
  have hrN6_11 : VRead L v11 S_drop g K₀ ([py, phy, pf, px, ph, pp]) Γ6 nat P.N :=
    (hrN.mono ((hx2.trans hx3).trans (hx3_10.trans hx11))).wkClosed (ps := [py, phy, pf, px, ph, pp]) Γ6 hrY6_11.1 hrY6_11.2.1
  revert hx16 hx7 hn7 hx17 hx8 hn8 hx18 hx9 hn9 hx19 hx10 hn10 hrRhs hx3_10 hst11 hx11 hn11 hx1_11 htele1
    hrN6_11

resume_proof verifier_fuel_step_branch_schemas_soundP_parts := by
  obtain ⟨G12, hst12, hx12, hn12, hStepTrueBeta⟩ := holds_listCheck (Γ := Γ6) (T := P.N)
    hst11 (hst.vworld_mono hW hx1_11) (by rfl) (by rfl) (htele1) (by exact hrN6_11)
    (by exact hrLhs.mono ((((hx7.trans hx8).trans hx9).trans hx10).trans hx11)) (by exact hrRhs.mono hx11) l11 hhold1 rfl
  have hx1_12 := hx1_11.trans hx12
  revert hst12 hx12 hn12 hStepTrueBeta hx1_12

resume_proof verifier_fuel_step_branch_schemas_soundP_parts := by
  have hn12' : v12.next.val = v.next.val + 7 := by rw [hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2: stepFalseBeta (3 holes)
  obtain ⟨⟨⟨py1, y1⟩, v13⟩, _, hh2, l13, hcall25⟩ := body_bind_legal l12 hcall24
  obtain ⟨⟨⟨px1, x1⟩, v14⟩, _, hh3, l14, hcall26⟩ := body_bind_legal l13 hcall25
  obtain ⟨⟨⟨pp1, p6⟩, v15⟩, _, hh4, l15, hcall27⟩ := body_bind_legal l14 hcall26
  obtain ⟨⟨e, v16⟩, _, he, l16, hcall28⟩ := body_bind_legal l15 hcall27
  obtain ⟨s2, hs2, hcall29⟩ := body_bind_lift_ok hcall28; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨lhs1, v17⟩, _, hlhs1, l17, hcall30⟩ := body_bind_legal l16 hcall29
  obtain ⟨⟨rhs1, v18⟩, _, hrhs1, l18, hcall31⟩ := body_bind_legal l17 hcall30
  obtain ⟨⟨p_ty1, v19⟩, _, hpty1, l19, hcall32⟩ := body_bind_legal l18 hcall31
  obtain ⟨⟨p_ty2, v20⟩, _, hpty2, l20, hcall33⟩ := body_bind_legal l19 hcall32
  obtain ⟨s3, hs3, hcall34⟩ := body_bind_lift_ok hcall33; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨o1, v21⟩, _, hhold2, l21, hcall35⟩ := body_bind_legal l20 hcall34
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall35; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst13, hx13, -, -, hn13, hm1, hrY1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst12 ⟨List.nodup_nil, by simp⟩ (by omega) l12 hh2
  obtain ⟨hst14, hx14, -, mf2, hn14, hm2, hrX1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py1]) (Γ := tele1 P.N) (D := P.N) hst13 ⟨by simp, by simpa using hm1⟩ (by omega) l13 hh3
  have hm1_14 : py1.val < v14.next.val := Nat.lt_of_lt_of_le hm1 hx14.nextLe
  have mnd2 : ([py1, px1] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using mf2, List.nodup_singleton _⟩
  revert hn12' py1 y1 px1 x1 l14 pp1 p6 v15 hh4 l15 he l16 hlhs1 l17 hrhs1 l18 hpty1 l19 p_ty2 v20 hpty2 l20
    v21 hhold2 l21 hcall35 hx13 hn13 hrY1 hst14 hx14 mf2 hn14 hm2 hrX1 hm1_14 mnd2

resume_proof verifier_fuel_step_branch_schemas_soundP_parts := by
  let Γ3 := tele3 P.N P.N (Lh.not (Fh.leApp (Model.Native.v 0) (Model.Native.v 1)))
  obtain ⟨hst15, hx15, -, mf3, hn15, hm3, hrP6⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py1, px1]) (Γ := tele2 P.N P.N)
      (D := Lh.not (Fh.leApp (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1))) hst14
      ⟨mnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by omega) l14 hh4
  have hx1_15 := ((hx1_12.trans hx13).trans hx14).trans hx15
  have hm1_15 : py1.val < v15.next.val := Nat.lt_of_lt_of_le hm1_14 hx15.nextLe
  have hm2_15 : px1.val < v15.next.val := Nat.lt_of_lt_of_le hm2 hx15.nextLe
  have mnd3 : ([py1, px1, pp1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨mnd2, List.nodup_singleton pp1, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact mf3 (hEq ▸ ha)⟩
  have hrY1_2 : VRead L v15 S_drop g K₀ ([py1, px1]) (tele2 P.N P.N) y1 (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrY1.mono (hx14.trans hx15)) mf2 hm2_15 (tele2 P.N P.N)
  have hrY1_3 : VRead L v15 S_drop g K₀ ([py1, px1, pp1]) Γ3 y1 (Model.Native.v (k := 3) 0) :=
    VRead.wkVar hrY1_2 mf3 hm3 Γ3
  have hrX1_3 : VRead L v15 S_drop g K₀ ([py1, px1, pp1]) Γ3 x1 (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrX1.mono hx15) mf3 hm3 Γ3
  have hrP6_3 : VRead L v15 S_drop g K₀ ([py1, px1, pp1]) Γ3 p6 (Model.Native.v (k := 3) 2) := hrP6
  obtain ⟨hst16, hx16, hn16, hrE⟩ :=
    v_on_shortP hst15 (hst.vworld_mono hW hx1_15) (hL.of_vext hx1_15) (hF.of_vext hx1_15) (hR.of_vext hx1_15) hrY1_3 hrX1_3 l15 he
  obtain ⟨hst17, hx17, hn17, hrLhs1⟩ := v_app1P hst16 hrE (hrP6_3.mono hx16) l16 hlhs1
  have hx15_17 := hx16.trans hx17
  obtain ⟨hst18, hx18, hn18, hrRhs1⟩ := v_base_caseP hst17 (hst.vworld_mono hW (hx1_15.trans hx15_17)) (hR.of_vext (hx1_15.trans hx15_17))
    (hrX1_3.mono hx15_17) l17 hrhs1
  have hx15_18 := hx15_17.trans hx18
  have hx1_18 := hx1_15.trans hx15_18
  obtain ⟨hst19, hx19, hn19, hrPTy1⟩ := v_leP hst18 (hF.of_vext hx1_18) (hrY1_2.mono hx15_18) (hrX1.mono (hx15.trans hx15_18)) l18 hpty1
  obtain ⟨hst20, hx20, hn20, hrPTy2⟩ := v_notP hst19 (hL.of_vext (hx1_18.trans hx19)) hrPTy1 l19 hpty2
  have hx12_20 := (((hx13.trans hx14).trans hx15).trans hx15_18).trans (hx19.trans hx20)
  have hx1_20 := hx1_12.trans hx12_20
  revert mf3 hn15 hm3 hm1_15 hm2_15 mnd3 hn16 hn17 hrLhs1 hx18 hn18 hrRhs1 hx15_18 hx19 hn19 hst20 hx20 hn20
    hrPTy2 hx12_20 hx1_20

resume_proof verifier_fuel_step_branch_schemas_soundP_parts := by
  have hm1_20 : py1.val < v20.next.val := Nat.lt_of_lt_of_le hm1_15 ((hx15_18.trans hx19).trans hx20).nextLe
  have hm2_20 : px1.val < v20.next.val := Nat.lt_of_lt_of_le hm2_15 ((hx15_18.trans hx19).trans hx20).nextLe
  have hm3_20 : pp1.val < v20.next.val := Nat.lt_of_lt_of_le hm3 ((hx15_18.trans hx19).trans hx20).nextLe
  have hrN20 := hrN.mono (((hx2.trans hx3).trans ((hx3_10.trans hx11).trans hx12)).trans hx12_20)
  have htele2 : VTeles L v20 S_drop g K₀ ([(py1, nat), (px1, nat), (pp1, p_ty2)] : List (U32 × U32)) Γ3 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hm1_20 hrN20)
      (by simpa using mf2) hm2_20 (hrN20.wkClosed _ (List.nodup_singleton _) (by simpa using hm1_20)))
      (by simpa using mf3) hm3_20 hrPTy2
  have hrN3_20 : VRead L v20 S_drop g K₀ ([py1, px1, pp1]) Γ3 nat P.N :=
    hrN20.wkClosed (ps := [py1, px1, pp1]) Γ3 mnd3 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption)
  obtain ⟨G21, hst21, hx21, hn21, hStepFalseBeta⟩ := holds_listCheck (Γ := Γ3) (T := P.N)
    hst20 (hst.vworld_mono hW hx1_20) (by rfl) (by rfl) (htele2) (by exact hrN3_20)
    (by exact hrLhs1.mono ((hx18.trans hx19).trans hx20)) (by exact hrRhs1.mono (hx19.trans hx20)) l20 hhold2 rfl
  have hx1_21 := hx1_20.trans hx21
  have hn21' : v21.next.val = v.next.val + 10 := by rw [hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14, hn13, hn12']
  -- Check 3: goCongr (5 holes) via `fuel_step_go_congrP`
  revert hrN20 hst21 hx21 hStepFalseBeta hx1_21 hn21'

resume_proof verifier_fuel_step_branch_schemas_soundP_parts := by
  obtain ⟨⟨⟨py2, y2⟩, v22⟩, _, hh5, l22, hcall36⟩ := body_bind_legal l21 hcall35
  obtain ⟨⟨⟨phy1, hy1⟩, v23⟩, _, hh6, l23, hcall37⟩ := body_bind_legal l22 hcall36
  obtain ⟨⟨⟨pf1, fuel1⟩, v24⟩, _, hh7, l24, hcall38⟩ := body_bind_legal l23 hcall37
  obtain ⟨⟨⟨px2, x2⟩, v25⟩, _, hh8, l25, hcall39⟩ := body_bind_legal l24 hcall38
  obtain ⟨⟨⟨ph1, h1⟩, v26⟩, _, hh9, l26, hcall40⟩ := body_bind_legal l25 hcall39
  obtain ⟨⟨hy_ty1, v27⟩, _, hhy1, l27, hcall41⟩ := body_bind_legal l26 hcall40
  obtain ⟨⟨h_ty1, v28⟩, _, hht1, l28, hcall42⟩ := body_bind_legal l27 hcall41
  obtain ⟨⟨e1, v29⟩, _, hgo1, l29, hcall43⟩ := body_bind_legal l28 hcall42
  obtain ⟨s4, hs4, hcall44⟩ := body_bind_lift_ok hcall43; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨o2, v30⟩, _, hty1, l30, hcall45⟩ := body_bind_legal l29 hcall44
  cases o2
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall45; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨G30, hst30, hx21_30, hn30, hGoCongr⟩ := fuel_step_go_congrP hst21
    (hst.vworld_mono hW hx1_21) (hF.of_vext hx1_21) (hR.of_vext hx1_21)
    (hrN20.mono hx21) (hrOne.mono ((hx3.trans ((hx3_10.trans hx11).trans hx12)).trans (hx12_20.trans hx21)))
    (by omega) l21 l22 l23 l24 l25 l26 l27 l28 l29 hh5 hh6 hh7 hh8 hh9 hhy1 hht1 hgo1 hty1
  have hx1_30 := hx1_21.trans hx21_30
  have hn30' : v30.next.val = v.next.val + 15 := by omega
  -- Check 4: stepCongr (1 hole)
  revert l30 hcall45 hst30 hx21_30 hGoCongr hx1_30 hn30'

finish_proof verifier_fuel_step_branch_schemas_soundP_parts := by
  obtain ⟨⟨⟨pr, rr⟩, v31⟩, _, hh10, l31, hcall46⟩ := body_bind_legal l30 hcall45
  obtain ⟨⟨e2, v32⟩, _, hst2, l32, hcall47⟩ := body_bind_legal l31 hcall46
  obtain ⟨s5, hs5, hcall48⟩ := body_bind_lift_ok hcall47; simp only [lift] at hs5; cases Result.ok_injective hs5
  obtain ⟨⟨o3, v33⟩, _, hty2, _, hcall49⟩ := body_bind_legal l32 hcall48
  cases o3
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall49; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall49
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hst31, hx31, -, -, hn31, hrl, hrRR⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst30 ⟨List.nodup_nil, by simp⟩ (by omega) l30 hh10
  obtain ⟨hst32, hx32, hn32, hrE2⟩ := v_stepP hst31 (hst.vworld_mono hW (hx1_30.trans hx31)) (hR.of_vext (hx1_30.trans hx31)) hrRR l31 hst2
  have hx1_32 := (hx1_30.trans hx31).trans hx32
  have hrl_32 : pr.val < v32.next.val := Nat.lt_of_lt_of_le hrl hx32.nextLe
  have hrN32 := hrN20.mono ((hx21.trans hx21_30).trans (hx31.trans hx32))
  have htele4 : VTeles L v32 S_drop g K₀ ([(pr, nat)] : List (U32 × U32)) (tele1 P.N) :=
    VTeles.snoc VTeles.nil (by simp) hrl_32 hrN32
  have hrN1_32 : VRead L v32 S_drop g K₀ ([pr]) (tele1 P.N) nat P.N :=
    hrN32.wkClosed _ (List.nodup_singleton _) (by simpa using hrl_32)
  obtain ⟨G33, hst33, hx33, hn33, hStepCongr⟩ := typed_listCheck (Γ := tele1 P.N) (T := P.N)
    hst32 (hst.vworld_mono hW hx1_32) (by rfl) (by rfl) (htele4) (by exact hrN1_32) (by exact hrE2) l32 hty2 rfl
  exact ⟨G33, hst33, hx1_32.trans hx33, by rw [hn33, hn32, hn31, hn30'],
    hStepTrueBeta, hStepFalseBeta, hGoCongr, hStepCongr⟩

/-- Twin `Verifier.fuel_step_branch_schemas` yields `stepTrueBeta`, `stepFalseBeta`, `goCongr`, `stepCongr`. Consumes 16 hole IDs. -/
theorem verifier_fuel_step_branch_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hR : RecMatch v S_drop g K₀ L r Rh)
    (hnext : v.next.val + 16 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas v f l r).eval
      (Twin.Body.Kernel.native.Verifier.fuel_step_branch_schemas v f l r).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 16 ∧
      ClosedCheck L.E ((Fh.stepTele P).snoc (Fh.leApp (Model.Native.v 0) (Model.Native.v 3))) P.N
        (.app (Fh.onFits P Rh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) (Model.Native.v 5))
        (Rh.stepApp P (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2)
          (ap₂ (Model.Native.w Fh.sub) (Model.Native.v 3) (Model.Native.v 0))
          (Fh.lemmaApp (Model.Native.v 3) (Model.Native.v 0) (Model.Native.v 2) (Model.Native.v 1) (Model.Native.v 5) (Model.Native.v 4)))) ∧
      ClosedCheck L.E (tele3 P.N P.N (Lh.not (Fh.leApp (Model.Native.v 0) (Model.Native.v 1)))) P.N
        (.app (Fh.onShort P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2)) (Rh.baseApp P (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele5 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N (Fh.ltApp P (Model.Native.v 3) (Model.Native.v 2))) P.N
        (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
        (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) ∧
      ClosedCheck L.E (tele1 P.N) P.N (Rh.stepApp P (Model.Native.v 0)) (Rh.stepApp P (Model.Native.v 0)) :=
  verifier_fuel_step_branch_schemas_soundP_parts hst hW hF hL hR hnext legal hcall

/-- Twin `Verifier.fuel_recursion` yields `FuelSchC`, `DiteSchC`, `DecSchC`, and `RecSchC`
(plus `LogicMatch`, `FuelMatch`, and `Nat.sub`/`Nat.ble` lookup equations). Consumes 81 hole IDs. -/
theorem verifier_fuel_recursion_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {c : native.Closure} {r : native.Recursion}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hfGo : CFootprint (maskedNatFree v S_drop) g K₀ r.go) (hkGo : S_drop r.go = false)
    (hfEntry : CFootprint (maskedNatFree v S_drop) g K₀ r.entry) (hkEntry : S_drop r.entry = false)
    (hnext : v.next.val + 81 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_recursion v c r).eval
      (Twin.Body.Kernel.native.Verifier.fuel_recursion v c r).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, ∃ (Lh : LogicHeads L.E) (Fh : FuelHeads L.E) (hGo hEntry : Expr L.ζ 0 0)
      (f : native.Fuel) (l : native.Logic) (ble : U32) (bleH : Expr L.ζ 0 0),
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 81 ∧
      native.Verifier.fuel v c = .ok (some f) ∧ native.Verifier.logic v c = .ok (some l) ∧
      FuelMatch w S_drop g K₀ L f Fh ∧
      CFootprint (maskedNatFree w S_drop) g K₀ f.dec_le ∧ S_drop f.dec_le = false ∧ DenotesHead L f.dec_le 0 Fh.decLe ∧
      LogicMatch w S_drop g K₀ L l Lh ∧
      DenotesHead L r.entry 0 hEntry ∧
      native.Closure.get c (toStr "Nat.sub") = .ok (some f.sub) ∧ DenotesHead L f.sub 0 Fh.sub ∧
      native.Closure.get c (toStr "Nat.ble") = .ok (some ble) ∧ DenotesHead L ble 0 bleH ∧
      FuelSchC P Fh ∧ DiteSchC P B Lh ∧
      DecSchC P Lh (fun a b => Fh.leApp a b) Fh.decLe bleH ∧
      RecSchC P Lh Fh ⟨hGo, hEntry, r.division⟩ := by
  rw [Twin.Body.Kernel.native.Verifier.fuel_recursion.eq_body] at hcall
  obtain ⟨of, hfuel, hcall⟩ := body_bind_lift_ok hcall
  cases of with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some f =>
  obtain ⟨ol, hlogic, hcall⟩ := body_bind_lift_ok hcall
  cases ol with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some l =>
  obtain ⟨⟨o2, v1⟩, _, hfsch, l1, hcall⟩ := body_bind_legal legal hcall
  cases o2 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨o3, v2⟩, _, hdle, l2, hcall⟩ := body_bind_legal l1 hcall
  cases o3 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨o4, v3⟩, _, hentry, l3, hcall⟩ := body_bind_legal l2 hcall
  cases o4 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨o5, v4⟩, _, hentryB, l4, hcall⟩ := body_bind_legal l3 hcall
  cases o5 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨o6, v5⟩, _, hstep, l5, hcall⟩ := body_bind_legal l4 hcall
  cases o6 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨hfDite, hkDite⟩, ⟨hfDec, hkDec⟩, ⟨hfInt, hkInt⟩, ⟨hfFalse, hkFalse⟩, ⟨hfRefl, hkRefl⟩, ⟨hfRd, hkRd⟩⟩ :=
    v_logic_closure hclos hlogic
  obtain ⟨⟨hfLe, hkLe⟩, ⟨hfDecLe, hkDecLe⟩, ⟨hfSub, hkSub⟩, ⟨hfLt, hkLt⟩, ⟨hfLem, hkLem⟩, hsubGet⟩ :=
    v_fuel_closure hclos hfuel
  -- Pass 1: extract all FuelHeads (from fuel_schemas + decides_le) and LogicHeads (from decides_le)
  obtain ⟨G1r, leH, ltSuccH, lemH, subH, hst1r, hx1r, hn1r, hleH, hltSuccH, hlemH, hsubH⟩ :=
    fuel_schemas_headsP hst hW hfLe hkLe hfLt hkLt hfLem hkLem hfSub hkSub (by omega) legal hfsch
  have hdecLeAndLogic : ∃ decLeH diteH decH introH falseH reflH rdH,
      DenotesHead L f.dec_le 0 decLeH ∧
      DenotesHead L l.dite 1 diteH ∧ DenotesHead L l.decidable 0 decH ∧
      DenotesHead L l.intro 0 introH ∧ DenotesHead L l.false_ 0 falseH ∧
      DenotesHead L l.reflects 0 reflH ∧ DenotesHead L l.reflects_decide 0 rdH := by
    have hdle' := hdle
    rw [Twin.Body.Kernel.native.Verifier.decides_le.eq_body] at hdle'
    obtain ⟨ob, hgetB, hdle'⟩ := body_bind_lift_ok hdle'
    cases ob with | none => obtain ⟨fin, _⟩ := body_lift_ok hdle'; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some ble0 =>
    obtain ⟨⟨o1, v1a⟩, _, hdec0, l1a, hdle'⟩ := body_bind_legal l1 hdle'
    cases o1 with | none => obtain ⟨fin, _⟩ := body_lift_ok hdle'; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
    obtain ⟨hfBle0, hkBle0⟩ := hclos _ _ hgetB
    have hW1r := hst.vworld_mono hW hx1r
    obtain ⟨G1a, decLeH, -, decH, introH, rdH, reflH, hst1a, hx1a, hn1a, hdecLeH, -, hdecH, hintroH, hrdH, hreflH⟩ :=
      decides_headsP hst1r hW1r (cfootprint_of_vext hfDecLe hx1r) hkDecLe (cfootprint_of_vext hfBle0 hx1r) hkBle0
        (cfootprint_of_vext hfDec hx1r) hkDec (cfootprint_of_vext hfInt hx1r) hkInt
        (cfootprint_of_vext hfRd hx1r) hkRd (cfootprint_of_vext hfRefl hx1r) hkRefl (by omega) l1 hdec0
    have hx1_1a := hx1r.trans hx1a
    obtain ⟨diteH, falseH, hditeH, hfalseH⟩ :=
      dite_schemas_headsP hst1a (hst.vworld_mono hW hx1_1a) (cfootprint_of_vext hfDite hx1_1a) hkDite
        (cfootprint_of_vext hfFalse hx1_1a) hkFalse (by omega) l1a hdle'
    exact ⟨decLeH, diteH, decH, introH, falseH, reflH, rdH, hdecLeH, hditeH, hdecH, hintroH, hfalseH, hreflH, hrdH⟩
  obtain ⟨decLeH, diteH, decH, introH, falseH, reflH, rdH,
    hdecLeH, hditeH, hdecH, hintroH, hfalseH, hreflH, hrdH⟩ := hdecLeAndLogic
  let Fh : FuelHeads L.E := ⟨leH, decLeH, subH, ltSuccH, lemH⟩
  let Lh : LogicHeads L.E := ⟨diteH, decH, introH, falseH, reflH, rdH⟩
  have hFM : FuelMatch v S_drop g K₀ L f Fh :=
    ⟨hfLe, hkLe, hfSub, hkSub, hfLt, hkLt, hfLem, hkLem, hleH, hsubH, hltSuccH, hlemH⟩
  have hLM : LogicMatch v S_drop g K₀ L l Lh :=
    ⟨hfDite, hkDite, hfDec, hkDec, hfInt, hkInt, hfFalse, hkFalse, hfRefl, hkRefl, hfRd, hkRd,
      hditeH, hdecH, hintroH, hfalseH, hreflH, hrdH⟩
  -- Pass 2: run all 6 schema soundness theorems!
  obtain ⟨G1, hst1, hx1, hn1, hFuelSch⟩ := verifier_fuel_schemas_soundP hst hW hFM (by omega) legal hfsch
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨G2, B, ble, bleH, hBl, hst2, hx2, hn2, hbleGet, hbleH, hDiteSch, hDecSch⟩ :=
    verifier_decides_le_soundP hst1 hW1 (hLM.of_vext hx1) (hFM.of_vext hx1)
      (cfootprint_of_vext hfDecLe hx1) hkDecLe hdecLeH (hclos.of_vext hx1) (by omega) l1 hdle
  have hx12 := hx1.trans hx2
  have hW2 := hst.vworld_mono hW hx12
  obtain ⟨hEntry, hGo, hEntryH, hGoH⟩ :=
    fuel_entry_schemas_headsP hst2 hW2 (cfootprint_of_vext hfEntry hx12) hkEntry (cfootprint_of_vext hfGo hx12) hkGo
      (by omega) l2 hentry
  let Rh : RecHeads L.E := ⟨hGo, hEntry, r.division⟩
  have hRM2 : RecMatch v2 S_drop g K₀ L r Rh :=
    ⟨cfootprint_of_vext hfGo hx12, hkGo, cfootprint_of_vext hfEntry hx12, hkEntry, hGoH, hEntryH, rfl⟩
  obtain ⟨G3, hst3, hx3, hn3, hUnf, hOnTrueTy, hOnFalseTy⟩ :=
    verifier_fuel_entry_schemas_soundP hst2 hW2 (hFM.of_vext hx12)
      (cfootprint_of_vext hfDecLe hx12) hkDecLe hdecLeH (hLM.of_vext hx12) hRM2 (by omega) l2 hentry
  have hx13 := hx12.trans hx3
  have hW3 := hst.vworld_mono hW hx13
  obtain ⟨G4, hst4, hx4, hn4, hOnTrueBeta, hOnFalseBeta⟩ :=
    verifier_fuel_entry_branch_schemas_soundP hst3 hW3 (hFM.of_vext hx13) (hLM.of_vext hx13) (hRM2.of_vext hx3)
      (by omega) l3 hentryB
  have hx14 := hx13.trans hx4
  have hW4 := hst.vworld_mono hW hx14
  obtain ⟨G5, hst5, hx5, hn5, hStep, hStepTrueTy, hStepFalseTy⟩ :=
    verifier_fuel_step_schemas_soundP hst4 hW4 (hFM.of_vext hx14)
      (cfootprint_of_vext hfDecLe hx14) hkDecLe hdecLeH (hLM.of_vext hx14) (hRM2.of_vext (hx3.trans hx4))
      (by omega) l4 hstep
  have hx15 := hx14.trans hx5
  have hW5 := hst.vworld_mono hW hx15
  obtain ⟨G6, hst6, hx6, hn6, hStepTrueBeta, hStepFalseBeta, hGoCongr, hStepCongr⟩ :=
    verifier_fuel_step_branch_schemas_soundP hst5 hW5 (hFM.of_vext hx15) (hLM.of_vext hx15)
      (hRM2.of_vext ((hx3.trans hx4).trans hx5)) (by omega) l5 hcall
  have hx16 := hx15.trans hx6
  exact ⟨G6, B, Lh, Fh, hGo, hEntry, f, l, ble, bleH, hBl, hst6, hx16, by omega,
    hfuel, hlogic, hFM.of_vext hx16, cfootprint_of_vext hfDecLe hx16, hkDecLe, hdecLeH, hLM.of_vext hx16, hEntryH, hsubGet, hsubH, hbleGet, hbleH,
    hFuelSch, hDiteSch, hDecSch,
    ⟨hUnf, hOnTrueTy, hOnFalseTy, hOnTrueBeta, hOnFalseBeta, hStep, hStepTrueTy, hStepFalseTy,
      hStepTrueBeta, hStepFalseBeta, hGoCongr, hStepCongr⟩⟩

start_proof verifier_mod_unfold_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {core1 op : U32} {hCore hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hfootDecLe : CFootprint (maskedNatFree v S_drop) g K₀ f.dec_le) (hkeptDecLe : S_drop f.dec_le = false)
    (hdecLe : DenotesHead L f.dec_le 0 Fh.decLe)
    (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hfCore : CFootprint (maskedNatFree v S_drop) g K₀ core1) (hkCore : S_drop core1 = false)
    (hCoreH : DenotesHead L core1 0 hCore)
    (hfOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkOp : S_drop op = false)
    (hOpH : DenotesHead L op 0 hOp)
    (hnext : v.next.val + 5 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.mod_unfold_schemas v f l core1 op).eval
      (Twin.Body.Kernel.native.Verifier.mod_unfold_schemas v f l core1 op).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 5 ∧
      ClosedCheck L.E (tele1 P.N) P.N (ap₂ (Model.Native.w hOp) P.Z (Model.Native.v 0)) P.Z ∧
      ClosedCheck L.E (tele2 P.N P.N) P.N (ap₂ (Model.Native.w hOp) (P.S (Model.Native.v 0)) (Model.Native.v 1))
        (ModHeads.modBranch P Lh Fh hCore (P.S (Model.Native.v 0)) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 P.N P.N) P.N
        (ModHeads.modBranch P Lh Fh hCore (Model.Native.v 0) (Model.Native.v 1))
        (ModHeads.modBranch P Lh Fh hCore (Model.Native.v 0) (Model.Native.v 1)) := by
  rw [Twin.Body.Kernel.native.Verifier.mod_unfold_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨py, y⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨zero, v3⟩, _, hzero, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨lhs, v4⟩, _, hlhs, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o0, v5⟩, _, hhold1, l5, hcall⟩ := body_bind_legal l4 hcall
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, -, -, hn2, hl1, hrY⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst1 ⟨List.nodup_nil, by simp⟩ (by rw [hn1]; omega) l1 hh1
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrZ⟩ := v_zeroP (ps := [py]) (Γ := tele1 P.N) hst2 (hst.vworld_mono hW hx12) ⟨by simp, by simpa using hl1⟩ l2 hzero
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrLhs⟩ := v_app2P hst3 (cfootprint_of_vext hfOp hx13) hkOp hOpH hrZ (hrY.mono hx3) l3 hlhs
  have hx14 := hx13.trans hx4
  have hl1_4 : py.val < v4.next.val := Nat.lt_of_lt_of_le hl1 (hx3.trans hx4).nextLe
  revert nat py v4 l4 v5 hhold1 l5 hn1 hrN hx2 hn2 hx12 hx3 hn3 hrZ hx13 hst4 hx4 hn4 hrLhs hx14 hl1_4
    hfootDecLe hkeptDecLe hdecLe hfOp hkOp hL hF hfCore hkCore hCoreH

resume_proof verifier_mod_unfold_schemas_soundP_parts := by
  have hrN4 := hrN.mono ((hx2.trans hx3).trans hx4)
  have htele1 : VTeles L v4 S_drop g K₀ ([(py, nat)] : List (U32 × U32)) (tele1 P.N) :=
    VTeles.snoc VTeles.nil (by simp) hl1_4 hrN4
  have hrN1_4 : VRead L v4 S_drop g K₀ ([py]) (tele1 P.N) nat P.N :=
    hrN4.wkClosed _ (List.nodup_singleton _) (by simpa using hl1_4)
  obtain ⟨G5, hst5, hx5, hn5, hZeroUnf⟩ := holds_listCheck (Γ := tele1 P.N) (T := P.N)
    hst4 (hst.vworld_mono hW hx14) (by rfl) (by rfl) (htele1) (by exact hrN1_4) (by exact hrLhs) (by exact hrZ.mono hx4) l4 hhold1 rfl
  have hx15 := hx14.trans hx5
  have hn5' : v5.next.val = v.next.val + 1 := by rw [hn5, hn4, hn3, hn2, hn1]
  -- Check 2: succUnfold (2 holes)
  revert hrN4 hst5 hx5 hZeroUnf hx15 hn5'

resume_proof verifier_mod_unfold_schemas_soundP_parts := by
  obtain ⟨⟨⟨pn, n⟩, v6⟩, _, hh2, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨⟨py1, y1⟩, v7⟩, _, hh3, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨sn, v8⟩, _, hsn, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨lhs1, v9⟩, _, hlhs1, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨rhs, v10⟩, _, hmb, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o1, v11⟩, _, hhold2, l11, hcall⟩ := body_bind_legal l10 hcall
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst6, hx6, -, -, hn6, hm1, hrNvar⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst5 ⟨List.nodup_nil, by simp⟩ (by omega) l5 hh2
  obtain ⟨hst7, hx7, -, mf2, hn7, hm2, hrY1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pn]) (Γ := tele1 P.N) (D := P.N) hst6 ⟨by simp, by simpa using hm1⟩ (by omega) l6 hh3
  have hx17 := (hx15.trans hx6).trans hx7
  have hm1_7 : pn.val < v7.next.val := Nat.lt_of_lt_of_le hm1 hx7.nextLe
  have mnd2 : ([pn, py1] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using mf2, List.nodup_singleton _⟩
  have hrNvar7 := VRead.wkVar (hrNvar.mono hx7) mf2 hm2 (tele2 P.N P.N)
  obtain ⟨hst8, hx8, hn8, hrSN⟩ := v_succP hst7 (hst.vworld_mono hW hx17) hrNvar7 l7 hsn
  have hx18 := hx17.trans hx8
  obtain ⟨hst9, hx9, hn9, hrLhs1⟩ := v_app2P hst8 (cfootprint_of_vext hfOp hx18) hkOp hOpH hrSN (hrY1.mono hx8) l8 hlhs1
  have hx19 := hx18.trans hx9
  obtain ⟨hst10, hx10, hn10, hrRhs⟩ := v_mod_branchP hst9 (hst.vworld_mono hW hx19) (hL.of_vext hx19) (hF.of_vext hx19)
    (cfootprint_of_vext hfootDecLe hx19) hkeptDecLe hdecLe
    (cfootprint_of_vext hfCore hx19) hkCore hCoreH (hrSN.mono hx9) (hrY1.mono (hx8.trans hx9)) l9 hmb
  have hx5_10 := (((hx6.trans hx7).trans hx8).trans hx9).trans hx10
  have hx1_10 := hx15.trans hx5_10
  have hm1_10 : pn.val < v10.next.val := Nat.lt_of_lt_of_le hm1_7 ((hx8.trans hx9).trans hx10).nextLe
  have hm2_10 : py1.val < v10.next.val := Nat.lt_of_lt_of_le hm2 ((hx8.trans hx9).trans hx10).nextLe
  have hrN10 := hrN4.mono (hx5.trans hx5_10)
  have htele2 : VTeles L v10 S_drop g K₀ ([(pn, nat), (py1, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hm1_10 hrN10)
      (by simpa using mf2) hm2_10 (hrN10.wkClosed _ (List.nodup_singleton _) (by simpa using hm1_10))
  have hrN2_10 : VRead L v10 S_drop g K₀ ([pn, py1]) (tele2 P.N P.N) nat P.N :=
    hrN10.wkClosed _ mnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  obtain ⟨G11, hst11, hx11, hn11, hSuccUnf⟩ := holds_listCheck (Γ := tele2 P.N P.N) (T := P.N)
    hst10 (hst.vworld_mono hW hx1_10) (by rfl) (by rfl) (htele2) (by exact hrN2_10) (by exact hrLhs1.mono hx10) (by exact hrRhs) l10 hhold2 rfl
  revert v11 l11 hn6 hn7 hn8 hn9 hn10 hx1_10 hrN10 hst11 hx11 hn11 hSuccUnf

finish_proof verifier_mod_unfold_schemas_soundP_parts := by
  have hx1_11 := hx1_10.trans hx11
  have hn11' : v11.next.val = v.next.val + 3 := by rw [hn11, hn10, hn9, hn8, hn7, hn6, hn5']
  -- Check 3: diteCongr (2 holes)
  obtain ⟨⟨⟨px, x⟩, v12⟩, _, hh4, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨⟨⟨py2, y2⟩, v13⟩, _, hh5, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨e, v14⟩, _, hmb2, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o2, v15⟩, _, hty, _, hcall⟩ := body_bind_legal l14 hcall
  cases o2
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hst12, hx12, -, -, hn12, hk1, hrX⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst11 ⟨List.nodup_nil, by simp⟩ (by omega) l11 hh4
  obtain ⟨hst13, hx13, -, kf2, hn13, hk2, hrY2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px]) (Γ := tele1 P.N) (D := P.N) hst12 ⟨by simp, by simpa using hk1⟩ (by omega) l12 hh5
  have hx1_13 := (hx1_11.trans hx12).trans hx13
  have hk1_13 : px.val < v13.next.val := Nat.lt_of_lt_of_le hk1 hx13.nextLe
  have knd2 : ([px, py2] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using kf2, List.nodup_singleton _⟩
  have hrX13 := VRead.wkVar (hrX.mono hx13) kf2 hk2 (tele2 P.N P.N)
  obtain ⟨hst14, hx14, hn14, hrE⟩ := v_mod_branchP hst13 (hst.vworld_mono hW hx1_13) (hL.of_vext hx1_13) (hF.of_vext hx1_13)
    (cfootprint_of_vext hfootDecLe hx1_13) hkeptDecLe hdecLe
    (cfootprint_of_vext hfCore hx1_13) hkCore hCoreH hrX13 hrY2 l13 hmb2
  have hx1_14 := hx1_13.trans hx14
  have hk1_14 : px.val < v14.next.val := Nat.lt_of_lt_of_le hk1_13 hx14.nextLe
  have hk2_14 : py2.val < v14.next.val := Nat.lt_of_lt_of_le hk2 hx14.nextLe
  have hrN14 := hrN10.mono (((hx11.trans hx12).trans hx13).trans hx14)
  have htele3 : VTeles L v14 S_drop g K₀ ([(px, nat), (py2, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hk1_14 hrN14)
      (by simpa using kf2) hk2_14 (hrN14.wkClosed _ (List.nodup_singleton _) (by simpa using hk1_14))
  have hrN2_14 : VRead L v14 S_drop g K₀ ([px, py2]) (tele2 P.N P.N) nat P.N :=
    hrN14.wkClosed _ knd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  obtain ⟨G15, hst15, hx15, hn15, hDiteCongr⟩ := typed_listCheck (Γ := tele2 P.N P.N) (T := P.N)
    hst14 (hst.vworld_mono hW hx1_14) (by rfl) (by rfl) (htele3) (by exact hrN2_14) (by exact hrE) l14 hty rfl
  exact ⟨G15, hst15, hx1_14.trans hx15, by rw [hn15, hn14, hn13, hn12, hn11'],
    hZeroUnf, hSuccUnf, hDiteCongr⟩

/-- Twin `Verifier.mod_unfold_schemas` yields `zeroUnfold`, `succUnfold`, `diteCongr`. Consumes 5 hole IDs. -/
theorem verifier_mod_unfold_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {core1 op : U32} {hCore hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hfootDecLe : CFootprint (maskedNatFree v S_drop) g K₀ f.dec_le) (hkeptDecLe : S_drop f.dec_le = false)
    (hdecLe : DenotesHead L f.dec_le 0 Fh.decLe)
    (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hfCore : CFootprint (maskedNatFree v S_drop) g K₀ core1) (hkCore : S_drop core1 = false)
    (hCoreH : DenotesHead L core1 0 hCore)
    (hfOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkOp : S_drop op = false)
    (hOpH : DenotesHead L op 0 hOp)
    (hnext : v.next.val + 5 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.mod_unfold_schemas v f l core1 op).eval
      (Twin.Body.Kernel.native.Verifier.mod_unfold_schemas v f l core1 op).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 5 ∧
      ClosedCheck L.E (tele1 P.N) P.N (ap₂ (Model.Native.w hOp) P.Z (Model.Native.v 0)) P.Z ∧
      ClosedCheck L.E (tele2 P.N P.N) P.N (ap₂ (Model.Native.w hOp) (P.S (Model.Native.v 0)) (Model.Native.v 1))
        (ModHeads.modBranch P Lh Fh hCore (P.S (Model.Native.v 0)) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 P.N P.N) P.N
        (ModHeads.modBranch P Lh Fh hCore (Model.Native.v 0) (Model.Native.v 1))
        (ModHeads.modBranch P Lh Fh hCore (Model.Native.v 0) (Model.Native.v 1)) :=
  verifier_mod_unfold_schemas_soundP_parts hst hW hF hfootDecLe hkeptDecLe hdecLe hL hfCore hkCore hCoreH hfOp hkOp hOpH hnext legal hcall

start_proof verifier_mod_branch_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {core1 : U32} {hCore : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hfCore : CFootprint (maskedNatFree v S_drop) g K₀ core1) (hkCore : S_drop core1 = false)
    (hCoreH : DenotesHead L core1 0 hCore)
    (hnext : v.next.val + 10 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.mod_branch_schemas v f l core1).eval
      (Twin.Body.Kernel.native.Verifier.mod_branch_schemas v f l core1).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 10 ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Fh.leApp (Model.Native.v 1) (Model.Native.v 0)) P.N)
        (ModHeads.modFits Fh hCore (Model.Native.v 0) (Model.Native.v 1))
        (ModHeads.modFits Fh hCore (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Lh.not (Fh.leApp (Model.Native.v 1) (Model.Native.v 0))) P.N)
        (ModHeads.modShort Lh Fh (Model.Native.v 0) (Model.Native.v 1))
        (ModHeads.modShort Lh Fh (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 P.N P.N (Fh.leApp (Model.Native.v 1) (Model.Native.v 0))) P.N
        (.app (ModHeads.modFits Fh hCore (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (ap₂ (Model.Native.w hCore) (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 P.N P.N (Lh.not (Fh.leApp (Model.Native.v 1) (Model.Native.v 0)))) P.N
        (.app (ModHeads.modShort Lh Fh (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (Model.Native.v 0) := by
  rw [Twin.Body.Kernel.native.Verifier.mod_branch_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  -- Check 1: onTrueType (2 holes)
  obtain ⟨⟨⟨px, x⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨py, y⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨t, v4⟩, _, ht, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨p, v5⟩, _, hp, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨ty, v6⟩, _, harr1, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o0, v7⟩, _, hty1, l7, hcall⟩ := body_bind_legal l6 hcall
  cases o0
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, -, -, hn2, hl1, hrX⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst1 ⟨List.nodup_nil, by simp⟩ (by rw [hn1]; omega) l1 hh1
  obtain ⟨hst3, hx3, -, hf2, hn3, hl2, hrY⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px]) (Γ := tele1 P.N) (D := P.N) hst2 ⟨by simp, by simpa using hl1⟩ (by rw [hn2, hn1]; omega) l2 hh2
  have hx13 := (hx1.trans hx2).trans hx3
  have hl1_3 : px.val < v3.next.val := Nat.lt_of_lt_of_le hl1 hx3.nextLe
  have hnd2 : ([px, py] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  have hrX3 := VRead.wkVar (hrX.mono hx3) hf2 hl2 (tele2 P.N P.N)
  obtain ⟨hst4, hx4, hn4, hrT⟩ := v_mod_fitsP hst3 (hF.of_vext hx13) (cfootprint_of_vext hfCore hx13) hkCore hCoreH hrX3 hrY l3 ht
  revert nat px py l4 v5 hp l5 v6 harr1 l6 v7 hty1 l7 hn1 hrN hx2 hn2 hx3 hf2 hn3 hl2 hrY hx13 hl1_3 hnd2 hrX3
    hst4 hx4 hn4 hrT hL hF hfCore hkCore hCoreH

resume_proof verifier_mod_branch_schemas_soundP_parts := by
  obtain ⟨hst5, hx5, hn5, hrP⟩ := v_leP hst4 (hF.of_vext (hx13.trans hx4)) (hrY.mono hx4) (hrX3.mono hx4) l4 hp
  have hx35 := hx4.trans hx5
  have hl1_5 : px.val < v5.next.val := Nat.lt_of_lt_of_le hl1_3 hx35.nextLe
  have hl2_5 : py.val < v5.next.val := Nat.lt_of_lt_of_le hl2 hx35.nextLe
  have hrN5 := hrN.mono ((hx2.trans hx3).trans hx35)
  obtain ⟨hst6, hx6, hn6, hrTy⟩ := v_arrowP hst5 hrP
    (hrN5.wkClosed _ hnd2 fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption) l5 harr1
  have hx16 := (hx13.trans hx35).trans hx6
  have hl1_6 : px.val < v6.next.val := Nat.lt_of_lt_of_le hl1_5 hx6.nextLe
  have hl2_6 : py.val < v6.next.val := Nat.lt_of_lt_of_le hl2_5 hx6.nextLe
  have hrN6 := hrN5.mono hx6
  have htele1 : VTeles L v6 S_drop g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hl1_6 hrN6)
      (by simpa using hf2) hl2_6 (hrN6.wkClosed _ (List.nodup_singleton _) (by simpa using hl1_6))
  obtain ⟨G7, hst7, hx7, hn7, hTrueTy⟩ := typed_listCheck (Γ := tele2 P.N P.N)
    hst6 (hst.vworld_mono hW hx16) (by rfl) (by rfl) (htele1) (by exact hrTy) (by exact hrT.mono (hx5.trans hx6)) l6 hty1 rfl
  have hx17 := hx16.trans hx7
  revert hn5 hn6 hx16 hrN6 hst7 hx7 hn7 hTrueTy hx17

resume_proof verifier_mod_branch_schemas_soundP_parts := by
  have hn7' : v7.next.val = v.next.val + 2 := by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2: onFalseType (2 holes)
  obtain ⟨⟨⟨px1, x1⟩, v8⟩, _, hh3, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨⟨py1, y1⟩, v9⟩, _, hh4, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨e, v10⟩, _, he, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨⟨p1, v11⟩, _, hp1, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨⟨np, v12⟩, _, hnp, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨⟨ty1, v13⟩, _, harr2, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o1, v14⟩, _, hty2, l14, hcall⟩ := body_bind_legal l13 hcall
  cases o1
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  revert hn7' px1 x1 hh3 l8 py1 y1 v9 hh4 l9 e v10 he l10 p1 v11 hp1 l11 np v12 hnp l12 ty1 v13 harr2 l13 v14 hty2 l14

resume_proof verifier_mod_branch_schemas_soundP_parts := by
  obtain ⟨hst8, hx8, -, -, hn8, hm1, hrX1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst7 ⟨List.nodup_nil, by simp⟩ (by omega) l7 hh3
  obtain ⟨hst9, hx9, -, mf2, hn9, hm2, hrY1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px1]) (Γ := tele1 P.N) (D := P.N) hst8 ⟨by simp, by simpa using hm1⟩ (by omega) l8 hh4
  have hx19 := (hx17.trans hx8).trans hx9
  have hm1_9 : px1.val < v9.next.val := Nat.lt_of_lt_of_le hm1 hx9.nextLe
  have mnd2 : ([px1, py1] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using mf2, List.nodup_singleton _⟩
  have hrX1_9 := VRead.wkVar (hrX1.mono hx9) mf2 hm2 (tele2 P.N P.N)
  obtain ⟨hst10, hx10, hn10, hrE⟩ := v_mod_shortP hst9 (hL.of_vext hx19) (hF.of_vext hx19) hrX1_9 hrY1 l9 he
  obtain ⟨hst11, hx11, hn11, hrP1⟩ := v_leP hst10 (hF.of_vext (hx19.trans hx10)) (hrY1.mono hx10) (hrX1_9.mono hx10) l10 hp1
  obtain ⟨hst12, hx12, hn12, hrNP⟩ := v_notP hst11 (hL.of_vext ((hx19.trans hx10).trans hx11)) hrP1 l11 hnp
  have hx9_12 := (hx10.trans hx11).trans hx12
  have hm1_12 : px1.val < v12.next.val := Nat.lt_of_lt_of_le hm1_9 hx9_12.nextLe
  have hm2_12 : py1.val < v12.next.val := Nat.lt_of_lt_of_le hm2 hx9_12.nextLe
  have hrN12 := hrN6.mono (((hx7.trans hx8).trans hx9).trans hx9_12)
  obtain ⟨hst13, hx13, hn13, hrTy1⟩ := v_arrowP hst12 hrNP
    (hrN12.wkClosed _ mnd2 fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption) l12 harr2
  have hx1_13 := (hx19.trans hx9_12).trans hx13
  have hm1_13 : px1.val < v13.next.val := Nat.lt_of_lt_of_le hm1_12 hx13.nextLe
  have hm2_13 : py1.val < v13.next.val := Nat.lt_of_lt_of_le hm2_12 hx13.nextLe
  have hrN13 := hrN12.mono hx13
  have htele2 : VTeles L v13 S_drop g K₀ ([(px1, nat), (py1, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hm1_13 hrN13)
      (by simpa using mf2) hm2_13 (hrN13.wkClosed _ (List.nodup_singleton _) (by simpa using hm1_13))
  obtain ⟨G14, hst14, hx14, hn14, hFalseTy⟩ := typed_listCheck (Γ := tele2 P.N P.N)
    hst13 (hst.vworld_mono hW hx1_13) (by rfl) (by rfl) (htele2) (by exact hrTy1) (by exact hrE.mono ((hx11.trans hx12).trans hx13)) l13 hty2 rfl
  revert hn7' v14 l14 hn8 hn9 hx19 hn10 hn11 hn12 hn13 hx1_13 hrN13 hst14 hx14 hn14 hFalseTy

resume_proof verifier_mod_branch_schemas_soundP_parts := by
  have hx1_14 := hx1_13.trans hx14
  have hn14' : v14.next.val = v.next.val + 4 := by rw [hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7']
  -- Check 3: onTrueBeta (3 holes)
  obtain ⟨⟨⟨px2, x2⟩, v15⟩, _, hh5, l15, hcall⟩ := body_bind_legal l14 hcall
  obtain ⟨⟨⟨py2, y2⟩, v16⟩, _, hh6, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨⟨pp, p2⟩, v17⟩, _, hh7, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨⟨t1, v18⟩, _, ht1, l18, hcall⟩ := body_bind_legal l17 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨lhs, v19⟩, _, hlhs, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨⟨rhs, v20⟩, _, hrhs, l20, hcall⟩ := body_bind_legal l19 hcall
  obtain ⟨⟨p_ty, v21⟩, _, hpty, l21, hcall⟩ := body_bind_legal l20 hcall
  revert hx1_14 hn14' px2 x2 hh5 l15 py2 y2 v16 hh6 l16 pp p2 v17 hh7 l17 ht1 l18 hlhs l19 hrhs l20 p_ty v21
    hpty l21

resume_proof verifier_mod_branch_schemas_soundP_parts := by
  obtain ⟨s3, hs3, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨o2, v22⟩, _, hhold1, l22, hcall⟩ := body_bind_legal l21 hcall
  cases o2
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst15, hx15, -, -, hn15, hk1, hrX2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst14 ⟨List.nodup_nil, by simp⟩ (by omega) l14 hh5
  obtain ⟨hst16, hx16, -, kf2, hn16, hk2, hrY2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px2]) (Γ := tele1 P.N) (D := P.N) hst15 ⟨by simp, by simpa using hk1⟩ (by omega) l15 hh6
  have hk1_16 : px2.val < v16.next.val := Nat.lt_of_lt_of_le hk1 hx16.nextLe
  have knd2 : ([px2, py2] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using kf2, List.nodup_singleton _⟩
  let Γ3a := tele3 P.N P.N (Fh.leApp (Model.Native.v 1) (Model.Native.v 0))
  obtain ⟨hst17, hx17, -, kf3, hn17, hk3, hrP2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px2, py2]) (Γ := tele2 P.N P.N)
      (D := Fh.leApp (Model.Native.v (k := 2) 1) (Model.Native.v (k := 2) 0)) hst16
      ⟨knd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by omega) l16 hh7
  have hx1_17 := ((hx1_14.trans hx15).trans hx16).trans hx17
  have hk1_17 : px2.val < v17.next.val := Nat.lt_of_lt_of_le hk1_16 hx17.nextLe
  have hk2_17 : py2.val < v17.next.val := Nat.lt_of_lt_of_le hk2 hx17.nextLe
  have knd3 : ([px2, py2, pp] : List U32).Nodup :=
    List.nodup_append.mpr ⟨knd2, List.nodup_singleton pp, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact kf3 (hEq ▸ ha)⟩
  have hrX2_2 : VRead L v17 S_drop g K₀ ([px2, py2]) (tele2 P.N P.N) x2 (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrX2.mono (hx16.trans hx17)) kf2 hk2_17 (tele2 P.N P.N)
  have hrX2_3 : VRead L v17 S_drop g K₀ ([px2, py2, pp]) Γ3a x2 (Model.Native.v (k := 3) 0) :=
    VRead.wkVar hrX2_2 kf3 hk3 Γ3a
  have hrY2_3 : VRead L v17 S_drop g K₀ ([px2, py2, pp]) Γ3a y2 (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrY2.mono hx17) kf3 hk3 Γ3a
  have hrP2_3 : VRead L v17 S_drop g K₀ ([px2, py2, pp]) Γ3a p2 (Model.Native.v (k := 3) 2) := hrP2
  revert v22 hhold1 l22 hx15 hn15 hx16 kf2 hn16 hrY2 hst17 hx17 kf3 hn17 hk3 hx1_17 hk1_17 hk2_17 knd3 hrX2_2
    hrX2_3 hrY2_3 hrP2_3

resume_proof verifier_mod_branch_schemas_soundP_parts := by
  obtain ⟨hst18, hx18, hn18, hrT1⟩ := v_mod_fitsP hst17 (hF.of_vext hx1_17) (cfootprint_of_vext hfCore hx1_17) hkCore hCoreH hrX2_3 hrY2_3 l17 ht1
  obtain ⟨hst19, hx19, hn19, hrLhs⟩ := v_app1P hst18 hrT1 (hrP2_3.mono hx18) l18 hlhs
  have hx17_19 := hx18.trans hx19
  have hx1_19 := hx1_17.trans hx17_19
  obtain ⟨hst20, hx20, hn20, hrRhs⟩ :=
    v_app2P hst19 (cfootprint_of_vext hfCore hx1_19) hkCore hCoreH (hrX2_3.mono hx17_19) (hrY2_3.mono hx17_19) l19 hrhs
  have hx17_20 := hx17_19.trans hx20
  have hx1_20 := hx1_17.trans hx17_20
  obtain ⟨hst21, hx21, hn21, hrPTy⟩ := v_leP hst20 (hF.of_vext hx1_20) (hrY2.mono (hx17.trans hx17_20)) (hrX2_2.mono hx17_20) l20 hpty
  have hx1_21 := hx1_20.trans hx21
  have hk1_21 : px2.val < v21.next.val := Nat.lt_of_lt_of_le hk1_17 (hx17_20.trans hx21).nextLe
  have hk2_21 : py2.val < v21.next.val := Nat.lt_of_lt_of_le hk2_17 (hx17_20.trans hx21).nextLe
  have hk3_21 : pp.val < v21.next.val := Nat.lt_of_lt_of_le hk3 (hx17_20.trans hx21).nextLe
  have hrN21 := hrN13.mono ((((hx14.trans hx15).trans hx16).trans hx17).trans (hx17_20.trans hx21))
  have htele3 : VTeles L v21 S_drop g K₀ ([(px2, nat), (py2, nat), (pp, p_ty)] : List (U32 × U32)) Γ3a :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hk1_21 hrN21)
      (by simpa using kf2) hk2_21 (hrN21.wkClosed _ (List.nodup_singleton _) (by simpa using hk1_21)))
      (by simpa using kf3) hk3_21 hrPTy
  have hrN3_21 : VRead L v21 S_drop g K₀ ([px2, py2, pp]) Γ3a nat P.N :=
    hrN21.wkClosed (ps := [px2, py2, pp]) Γ3a knd3 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption)
  obtain ⟨G22, hst22, hx22, hn22, hTrueBeta⟩ := holds_listCheck (Γ := Γ3a) (T := P.N)
    hst21 (hst.vworld_mono hW hx1_21) (by rfl) (by rfl) (htele3) (by exact hrN3_21) (by exact hrLhs.mono (hx20.trans hx21)) (by exact hrRhs.mono hx21) l21 hhold1 rfl
  have hx1_22 := hx1_21.trans hx22
  have hn22' : v22.next.val = v.next.val + 7 := by rw [hn22, hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14']
  -- Check 4: onFalseBeta (3 holes)
  obtain ⟨⟨⟨px3, x3⟩, v23⟩, _, hh8, l23, hcall⟩ := body_bind_legal l22 hcall
  revert hrN21 hst22 hx22 hTrueBeta hx1_22 hn22' px3 x3 hh8 l23

resume_proof verifier_mod_branch_schemas_soundP_parts := by
  obtain ⟨⟨⟨py3, y3⟩, v24⟩, _, hh9, l24, hcall⟩ := body_bind_legal l23 hcall
  obtain ⟨⟨⟨pp1, p3⟩, v25⟩, _, hh10, l25, hcall⟩ := body_bind_legal l24 hcall
  obtain ⟨⟨e1, v26⟩, _, he1, l26, hcall⟩ := body_bind_legal l25 hcall
  obtain ⟨s4, hs4, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨lhs1, v27⟩, _, hlhs1, l27, hcall⟩ := body_bind_legal l26 hcall
  obtain ⟨⟨p_ty1, v28⟩, _, hpty1, l28, hcall⟩ := body_bind_legal l27 hcall
  obtain ⟨⟨p_ty2, v29⟩, _, hpty2, l29, hcall⟩ := body_bind_legal l28 hcall
  obtain ⟨s5, hs5, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs5; cases Result.ok_injective hs5
  obtain ⟨⟨o3, v30⟩, _, hhold2, _, hcall⟩ := body_bind_legal l29 hcall
  cases o3
  case none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hst23, hx23, -, -, hn23, hj1, hrX3⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst22 ⟨List.nodup_nil, by simp⟩ (by omega) l22 hh8
  obtain ⟨hst24, hx24, -, jf2, hn24, hj2, hrY3⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px3]) (Γ := tele1 P.N) (D := P.N) hst23 ⟨by simp, by simpa using hj1⟩ (by omega) l23 hh9
  have hj1_24 : px3.val < v24.next.val := Nat.lt_of_lt_of_le hj1 hx24.nextLe
  have jnd2 : ([px3, py3] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using jf2, List.nodup_singleton _⟩
  let Γ3b := tele3 P.N P.N (Lh.not (Fh.leApp (Model.Native.v 1) (Model.Native.v 0)))
  obtain ⟨hst25, hx25, -, jf3, hn25, hj3, hrP3⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [px3, py3]) (Γ := tele2 P.N P.N)
      (D := Lh.not (Fh.leApp (Model.Native.v (k := 2) 1) (Model.Native.v (k := 2) 0))) hst24
      ⟨jnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by omega) l24 hh10
  have hx1_25 := ((hx1_22.trans hx23).trans hx24).trans hx25
  have hj1_25 : px3.val < v25.next.val := Nat.lt_of_lt_of_le hj1_24 hx25.nextLe
  have hj2_25 : py3.val < v25.next.val := Nat.lt_of_lt_of_le hj2 hx25.nextLe
  have jnd3 : ([px3, py3, pp1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨jnd2, List.nodup_singleton pp1, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact jf3 (hEq ▸ ha)⟩
  have hrX3_2 : VRead L v25 S_drop g K₀ ([px3, py3]) (tele2 P.N P.N) x3 (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrX3.mono (hx24.trans hx25)) jf2 hj2_25 (tele2 P.N P.N)
  have hrX3_3 : VRead L v25 S_drop g K₀ ([px3, py3, pp1]) Γ3b x3 (Model.Native.v (k := 3) 0) :=
    VRead.wkVar hrX3_2 jf3 hj3 Γ3b
  have hrY3_3 : VRead L v25 S_drop g K₀ ([px3, py3, pp1]) Γ3b y3 (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrY3.mono hx25) jf3 hj3 Γ3b
  revert py3 pp1 p3 v25 l25 he1 l26 hlhs1 l27 hpty1 l28 p_ty2 v29 hpty2 l29 hhold2 hx23 hn23 hx24 jf2 hn24
    hrY3 hst25 hx25 jf3 hn25 hj3 hrP3 hx1_25 hj1_25 hj2_25 jnd3 hrX3_2 hrX3_3 hrY3_3

finish_proof verifier_mod_branch_schemas_soundP_parts := by
  have hrP3_3 : VRead L v25 S_drop g K₀ ([px3, py3, pp1]) Γ3b p3 (Model.Native.v (k := 3) 2) := hrP3
  obtain ⟨hst26, hx26, hn26, hrE1⟩ := v_mod_shortP hst25 (hL.of_vext hx1_25) (hF.of_vext hx1_25) hrX3_3 hrY3_3 l25 he1
  obtain ⟨hst27, hx27, hn27, hrLhs1⟩ := v_app1P hst26 hrE1 (hrP3_3.mono hx26) l26 hlhs1
  have hx25_27 := hx26.trans hx27
  have hx1_27 := hx1_25.trans hx25_27
  obtain ⟨hst28, hx28, hn28, hrPTy1⟩ := v_leP hst27 (hF.of_vext hx1_27) (hrY3.mono (hx25.trans hx25_27)) (hrX3_2.mono hx25_27) l27 hpty1
  obtain ⟨hst29, hx29, hn29, hrPTy2⟩ := v_notP hst28 (hL.of_vext (hx1_27.trans hx28)) hrPTy1 l28 hpty2
  have hx25_29 := (hx25_27.trans hx28).trans hx29
  have hx1_29 := hx1_25.trans hx25_29
  have hj1_29 : px3.val < v29.next.val := Nat.lt_of_lt_of_le hj1_25 hx25_29.nextLe
  have hj2_29 : py3.val < v29.next.val := Nat.lt_of_lt_of_le hj2_25 hx25_29.nextLe
  have hj3_29 : pp1.val < v29.next.val := Nat.lt_of_lt_of_le hj3 hx25_29.nextLe
  have hrN29 := hrN21.mono ((((hx22.trans hx23).trans hx24).trans hx25).trans hx25_29)
  have htele4 : VTeles L v29 S_drop g K₀ ([(px3, nat), (py3, nat), (pp1, p_ty2)] : List (U32 × U32)) Γ3b :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hj1_29 hrN29)
      (by simpa using jf2) hj2_29 (hrN29.wkClosed _ (List.nodup_singleton _) (by simpa using hj1_29)))
      (by simpa using jf3) hj3_29 hrPTy2
  have hrN3_29 : VRead L v29 S_drop g K₀ ([px3, py3, pp1]) Γ3b nat P.N :=
    hrN29.wkClosed (ps := [px3, py3, pp1]) Γ3b jnd3 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption)
  obtain ⟨G30, hst30, hx30, hn30, hFalseBeta⟩ := holds_listCheck (Γ := Γ3b) (T := P.N)
    hst29 (hst.vworld_mono hW hx1_29) (by rfl) (by rfl) (htele4) (by exact hrN3_29)
    (by exact hrLhs1.mono (hx28.trans hx29)) (by exact hrX3_3.mono hx25_29) l29 hhold2 rfl
  exact ⟨G30, hst30, hx1_29.trans hx30, by rw [hn30, hn29, hn28, hn27, hn26, hn25, hn24, hn23, hn22'],
    hTrueTy, hFalseTy, hTrueBeta, hFalseBeta⟩

/-- Twin `Verifier.mod_branch_schemas` yields `onTrueType`, `onFalseType`, `onTrueBeta`, `onFalseBeta`. Consumes 10 hole IDs. -/
theorem verifier_mod_branch_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {l : native.Logic} {Lh : LogicHeads L.E}
    {core1 : U32} {hCore : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hL : LogicMatch v S_drop g K₀ L l Lh)
    (hfCore : CFootprint (maskedNatFree v S_drop) g K₀ core1) (hkCore : S_drop core1 = false)
    (hCoreH : DenotesHead L core1 0 hCore)
    (hnext : v.next.val + 10 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.mod_branch_schemas v f l core1).eval
      (Twin.Body.Kernel.native.Verifier.mod_branch_schemas v f l core1).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 10 ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Fh.leApp (Model.Native.v 1) (Model.Native.v 0)) P.N)
        (ModHeads.modFits Fh hCore (Model.Native.v 0) (Model.Native.v 1))
        (ModHeads.modFits Fh hCore (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Lh.not (Fh.leApp (Model.Native.v 1) (Model.Native.v 0))) P.N)
        (ModHeads.modShort Lh Fh (Model.Native.v 0) (Model.Native.v 1))
        (ModHeads.modShort Lh Fh (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 P.N P.N (Fh.leApp (Model.Native.v 1) (Model.Native.v 0))) P.N
        (.app (ModHeads.modFits Fh hCore (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (ap₂ (Model.Native.w hCore) (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 P.N P.N (Lh.not (Fh.leApp (Model.Native.v 1) (Model.Native.v 0)))) P.N
        (.app (ModHeads.modShort Lh Fh (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (Model.Native.v 0) :=
  verifier_mod_branch_schemas_soundP_parts hst hW hF hL hfCore hkCore hCoreH hnext legal hcall

/-- Twin `Verifier.modulo` yields `FuelSchC`, `DiteSchC`, `DecSchC`, `RecSchC`, and `ModSchC`. Consumes 98 hole IDs. -/
theorem verifier_modulo_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {c : native.Closure} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hheadOp : DenotesHead L op 0 hOp)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hnext : v.next.val + 98 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.modulo v op c).eval
      (Twin.Body.Kernel.native.Verifier.modulo v op c).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, ∃ (Lh : LogicHeads L.E) (Fh : FuelHeads L.E) (hGo hCore : Expr L.ζ 0 0)
      (sub ble : U32) (bleH : Expr L.ζ 0 0),
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 98 ∧
      native.Closure.get c (toStr "Nat.sub") = .ok (some sub) ∧ DenotesHead L sub 0 Fh.sub ∧
      native.Closure.get c (toStr "Nat.ble") = .ok (some ble) ∧ DenotesHead L ble 0 bleH ∧
      FuelSchC P Fh ∧ DiteSchC P B Lh ∧
      DecSchC P Lh (fun a b => Fh.leApp a b) Fh.decLe bleH ∧
      RecSchC P Lh Fh ⟨hGo, hCore, false⟩ ∧
      ModSchC P Lh Fh hOp hCore := by
  rw [Twin.Body.Kernel.native.Verifier.modulo.eq_body] at hcall
  obtain ⟨oc, hgetCore, hcall⟩ := body_bind_lift_ok hcall
  cases oc with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some core1 =>
  obtain ⟨og, hgetGo, hcall⟩ := body_bind_lift_ok hcall
  cases og with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some go1 =>
  obtain ⟨⟨o2, v1⟩, _, hfr, l1, hcall⟩ := body_bind_legal legal hcall
  cases o2 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨of, hfuel2, hcall⟩ := body_bind_lift_ok hcall
  cases of with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some f2 =>
  obtain ⟨ol, hlogic2, hcall⟩ := body_bind_lift_ok hcall
  cases ol with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some l2 =>
  obtain ⟨⟨nat, v2⟩, _, hnat, l2q, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨o5, v3⟩, _, hcong, l3q, hcall⟩ := body_bind_legal l2q hcall
  cases o5 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨o6, v4⟩, _, hunf, l4q, hcall⟩ := body_bind_legal l3q hcall
  cases o6 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨hfCore, hkCore⟩ := hclos _ _ hgetCore
  obtain ⟨hfGo, hkGo⟩ := hclos _ _ hgetGo
  obtain ⟨G1, B, Lh, Fh, hGo, hCore, f1, l1', ble, bleH, hBl, hst1, hx1, hn1,
    hfuel1, hlogic1, hFM1, hfDecLe1, hkDecLe1, hdecLe1, hLM1, hCoreH, hsubGet, hsubH, hbleGet, hbleH, hFuel, hDite, hDec, hRec⟩ :=
    verifier_fuel_recursion_soundP hst hW hclos hfGo hkGo hfCore hkCore (by omega) legal hfr
  -- `Verifier.fuel` and `Verifier.logic` ignore `self`, so `f2 = f1` and `l2 = l1'`!
  have hfEq : f2 = f1 := by
    have h1 : native.Verifier.fuel v1 c = native.Verifier.fuel v c := rfl
    rw [h1, hfuel1] at hfuel2; exact Option.some.inj (Result.ok_injective hfuel2).symm
  have hlEq : l2 = l1' := by
    have h1 : native.Verifier.logic v1 c = native.Verifier.logic v c := rfl
    rw [h1, hlogic1] at hlogic2; exact Option.some.inj (Result.ok_injective hlogic2).symm
  subst hfEq; subst hlEq
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hst2, hx2, hn2, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst1 hW1 ⟨List.nodup_nil, by simp⟩ l1 hnat
  have hx12 := hx1.trans hx2
  obtain ⟨G3, hst3, hx3, hn3, hModCongr⟩ := congruence_closedCheckP hst2 (hst.vworld_mono hW hx12)
    (cfootprint_of_vext hfootOp hx12) hkeptOp hheadOp hrN (by rw [hn2, hn1]; omega) l2q hcong
  have hx13 := hx12.trans hx3
  have hx23 := hx2.trans hx3
  obtain ⟨G4, hst4, hx4, hn4, hZeroUnf, hSuccUnf, hDiteCongr⟩ :=
    verifier_mod_unfold_schemas_soundP hst3 (hst.vworld_mono hW hx13) (hFM1.of_vext hx23)
      (cfootprint_of_vext hfDecLe1 hx23) hkDecLe1 hdecLe1 (hLM1.of_vext hx23)
      (cfootprint_of_vext hfCore hx13) hkCore hCoreH (cfootprint_of_vext hfootOp hx13) hkeptOp hheadOp
      (by rw [hn3, hn2, hn1]; omega) l3q hunf
  have hx14 := hx13.trans hx4
  have hx24 := hx23.trans hx4
  obtain ⟨G5, hst5, hx5, hn5, hOnTrueTy, hOnFalseTy, hOnTrueBeta, hOnFalseBeta⟩ :=
    verifier_mod_branch_schemas_soundP hst4 (hst.vworld_mono hW hx14) (hFM1.of_vext hx24) (hLM1.of_vext hx24)
      (cfootprint_of_vext hfCore hx14) hkCore hCoreH (by rw [hn4, hn3, hn2, hn1]; omega) l4q hcall
  exact ⟨G5, B, Lh, Fh, hGo, hCore, f2.sub, ble, bleH, hBl, hst5, hx14.trans hx5,
    by rw [hn5, hn4, hn3, hn2, hn1], hsubGet, hsubH, hbleGet, hbleH,
    hFuel, hDite, hDec, hRec,
    ⟨hModCongr, hZeroUnf, hSuccUnf, hDiteCongr, hOnTrueTy, hOnFalseTy, hOnTrueBeta, hOnFalseBeta⟩⟩

end Layered.Stateful.Native
