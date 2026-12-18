import Model.ProofParts
import Layered.Stateful.Native.Core

/-!
# Native Arithmetic Verifier Bridge — Primitive-Recursive Operations (Twin + Masked)

Mechanical per-operation schema soundness theorems connecting Twin runs of
`Twin.Body.Kernel.native.Verifier.{add, sub, beq, ble, power, shift_left, shift_right}`
to `Model.Native.{AddSchC, SubSchC, BeqSchC, BleSchC, PowerSchC, ShlSchC, ShrSchC}`
(`theory/Model/Native/PrimRec.lean`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical
open Model.Native

namespace Layered.Stateful.Native

/-- Twin `Verifier.base op rhs`: verifies `∀ x : Nat, op x 0 ≡ rhs(x) : Nat` (`rhs = none` means
`x`, `rhs = some k` means constant literal `k`). Consumes 1 hole ID. -/
theorem verifier_base_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {rhs : Option U32} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkept : S_drop op = false)
    (hhead : DenotesHead L op 0 hOp)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.base v op rhs).eval
      (Twin.Body.Kernel.native.Verifier.base v op rhs).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧
      match rhs with
      | none => ClosedCheck L.E (tele1 P.N) P.N (ap₂ (Model.Native.w hOp) (Model.Native.v 0) P.Z) (Model.Native.v 0)
      | some k => ClosedCheck L.E (tele1 P.N) P.N (ap₂ (Model.Native.w hOp) (Model.Native.v 0) P.Z) (P.L k.val) := by
  rw [Twin.Body.Kernel.native.Verifier.base.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨px, x⟩, v2⟩, _, hhole, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨⟨zero, v3⟩, _, hzero, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨⟨lhs, v4⟩, _, happ, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hst2, hx2, -, -, hn2, hplt, hrX⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst1 ⟨List.nodup_nil, by simp⟩ (by rw [hn1]; omega) legal1 hhole
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨hst3, hx3, hn3, hrZ⟩ :=
    v_zeroP (ps := ([px] : List U32)) (Γ := tele1 P.N) hst2 hW2 ⟨by simp, by simpa using hplt⟩ legal2 hzero
  have hW3 := hst2.vworld_mono hW2 hx3
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨hst4, hx4, hn4, hrL⟩ :=
    v_app2P hst3 (cfootprint_of_vext hfoot hx13) hkept hhead (hrX.mono hx3) hrZ legal3 happ
  have hW4 := hst3.vworld_mono hW3 hx4
  have hx24 := hx3.trans hx4
  have hplt4 : px.val < v4.next.val := Nat.lt_of_lt_of_le hplt hx24.nextLe
  have htele : VTeles L v4 S_drop g K₀ ([(px, nat)] : List (U32 × U32)) (tele1 P.N) :=
    VTeles.snoc VTeles.nil (by simp) hplt4 (hrN.mono (hx2.trans hx24))
  have hty : VRead L v4 S_drop g K₀ ([px] : List U32) (tele1 P.N) nat P.N :=
    VRead.wk (hrN.mono (hx2.trans hx24)) (by simp) hplt4
  have hxr : VRead L v4 S_drop g K₀ ([px] : List U32) (tele1 P.N) x (Model.Native.v (k := 1) 0) := hrX.mono hx24
  cases rhs with
  | none =>
    obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
    simp only [lift] at hs; cases Result.ok_injective hs
    obtain ⟨G', hst', hx', hn', hcc⟩ := holds_listCheck (Γ := tele1 P.N) (T := P.N)
      (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 1) 0) P.Z) (rhsE := Model.Native.v (k := 1) 0)
      hst4 hW4 (by rfl) (by rfl) htele (by exact hty) (by exact hrL) (by exact hxr) legal4 hcall rfl
    exact ⟨G', hst', (hx13.trans hx4).trans hx', by rw [hn', hn4, hn3, hn2, hn1], hcc⟩
  | some k =>
    obtain ⟨⟨rhs1, v5⟩, _, hlit, legal5, hcall⟩ := body_bind_legal legal4 hcall
    obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
    simp only [lift] at hs; cases Result.ok_injective hs
    obtain ⟨hst5, hx5, hn5, hrK⟩ :=
      v_litP (ps := ([px] : List U32)) (Γ := tele1 P.N) hst4 hW4 ⟨by simp, by simpa using hplt4⟩ legal4 hlit
    have hW5 := hst4.vworld_mono hW4 hx5
    obtain ⟨G', hst', hx', hn', hcc⟩ := holds_listCheck (Γ := tele1 P.N) (T := P.N)
      (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 1) 0) P.Z) (rhsE := P.L k.val)
      hst5 hW5 (by rfl) (by rfl) (htele.mono hx5) (by exact hty.mono hx5) (by exact hrL.mono hx5)
      (by exact hrK) legal5 hcall rfl
    exact ⟨G', hst', ((hx13.trans hx4).trans hx5).trans hx', by rw [hn', hn5, hn4, hn3, hn2, hn1], hcc⟩

/-- Twin `Verifier.succ_succ op ty`: verifies `∀ a b : Nat, op (succ a) (succ b) ≡ op a b : ty`.
Consumes 2 hole IDs. -/
theorem verifier_succ_succ_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op ty : U32} {hOp tyE : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkept : S_drop op = false)
    (hhead : DenotesHead L op 0 hOp)
    (hty : VRead L v S_drop g K₀ List.nil .nil ty tyE)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.succ_succ v op ty).eval
      (Twin.Body.Kernel.native.Verifier.succ_succ v op ty).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧
      ClosedCheck L.E (tele2 P.N P.N) (Model.Native.w tyE)
        (ap₂ (Model.Native.w hOp) (P.S (Model.Native.v 0)) (P.S (Model.Native.v 1)))
        (ap₂ (Model.Native.w hOp) (Model.Native.v 0) (Model.Native.v 1)) := by
  rw [Twin.Body.Kernel.native.Verifier.succ_succ.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨px, x⟩, v2⟩, _, hh1, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨⟨⟨py, y⟩, v3⟩, _, hh2, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨⟨sx, v4⟩, _, hsx, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨⟨sy, v5⟩, _, hsy, legal5, hcall⟩ := body_bind_legal legal4 hcall
  obtain ⟨⟨lhs, v6⟩, _, hl, legal6, hcall⟩ := body_bind_legal legal5 hcall
  obtain ⟨⟨rhs, v7⟩, _, hr, legal7, hcall⟩ := body_bind_legal legal6 hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hst2, hx2, -, -, hn2, hplt, hrX⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst1 ⟨List.nodup_nil, by simp⟩ (by rw [hn1]; omega) legal1 hh1
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨hst3, hx3, -, hpy, hn3, hplt2, hrY⟩ :=
    v_holeP (ps := ([px] : List U32)) (Γ := tele1 P.N) (D := P.N) hst2 ⟨by simp, by simpa using hplt⟩
      (by rw [hn2, hn1]; omega) legal2 hh2
  have hW3 := hst2.vworld_mono hW2 hx3
  have hrX3 : VRead L v3 S_drop g K₀ ([px, py] : List U32) (tele2 P.N P.N) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX.mono hx3) hpy hplt2
  obtain ⟨hst4, hx4, hn4, hrSX⟩ := v_succP hst3 hW3 hrX3 legal3 hsx
  have hW4 := hst3.vworld_mono hW3 hx4
  obtain ⟨hst5, hx5, hn5, hrSY⟩ := v_succP hst4 hW4 (hrY.mono hx4) legal4 hsy
  have hW5 := hst4.vworld_mono hW4 hx5
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨hst6, hx6, hn6, hrL⟩ := v_app2P hst5 (cfootprint_of_vext hfoot hx15) hkept hhead (hrSX.mono hx5) hrSY legal5 hl
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨hst7, hx7, hn7, hrR⟩ := v_app2P hst6 (cfootprint_of_vext hfoot (hx15.trans hx6)) hkept hhead
    ((hrX3.mono (hx4.trans hx5)).mono hx6) (hrY.mono ((hx4.trans hx5).trans hx6)) legal6 hr
  have hW7 := hst6.vworld_mono hW6 hx7
  have hx37 := ((hx4.trans hx5).trans hx6).trans hx7
  have hx27 := hx3.trans hx37
  have hpx7 : px.val < v7.next.val := Nat.lt_of_lt_of_le hplt hx27.nextLe
  have hpy7 : py.val < v7.next.val := Nat.lt_of_lt_of_le hplt2 hx37.nextLe
  have htele : VTeles L v7 S_drop g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hpx7 (hrN.mono (hx2.trans hx27)))
      (by simpa using hpy) hpy7 (VRead.wk (hrN.mono (hx2.trans hx27)) (by simp) hpx7)
  have hty7 := hty.mono (hx15.trans (hx6.trans hx7))
  have hty2 : VRead L v7 S_drop g K₀ ([px, py] : List U32) (tele2 P.N P.N) ty (Model.Native.w tyE) :=
    VRead.wk (VRead.wk hty7 (by simp) hpx7) (by simpa using hpy) hpy7
  obtain ⟨G', hst', hx', hn', hcc⟩ := holds_listCheck (Γ := tele2 P.N P.N) (T := Model.Native.w tyE)
    (lhsE := ap₂ (Model.Native.w hOp) (P.S (Model.Native.v (k := 2) 0)) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1))
    hst7 hW7 (by rfl) (by rfl) htele (by exact hty2) (by exact hrL.mono hx7) (by exact hrR) legal7 hcall rfl
  exact ⟨G', hst', (hx15.trans (hx6.trans hx7)).trans hx', by rw [hn', hn7, hn6, hn5, hn4, hn3, hn2, hn1], hcc⟩

/-- Twin `Verifier.add` yields `Model.Native.AddSchC P hOp`. Consumes 6 hole IDs. -/
theorem verifier_add_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkept : S_drop op = false)
    (hhead : DenotesHead L op 0 hOp)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.add v op).eval
      (Twin.Body.Kernel.native.Verifier.add v op).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 6 ∧ AddSchC P hOp := by
  rw [Twin.Body.Kernel.native.Verifier.add.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨o0, v2⟩, _, hbase, legal2, hcall⟩ := body_bind_legal legal1 hcall
  cases o0 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨G2, hst2, hx2, hn2, hB⟩ :=
    verifier_base_soundP hst1 hW1 (cfootprint_of_vext hfoot hx1) hkept hhead (by rw [hn1]; omega) legal1 hbase
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨⟨px, x⟩, v3⟩, _, hh1, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨⟨⟨py, y⟩, v4⟩, _, hh2, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨⟨sy, v5⟩, _, hsy, legal5, hcall⟩ := body_bind_legal legal4 hcall
  obtain ⟨⟨lhs, v6⟩, _, hl, legal6, hcall⟩ := body_bind_legal legal5 hcall
  obtain ⟨⟨xy, v7⟩, _, hxy, legal7, hcall⟩ := body_bind_legal legal6 hcall
  obtain ⟨⟨rhs, v8⟩, _, hr, legal8, hcall⟩ := body_bind_legal legal7 hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨⟨o1, v9⟩, _, hholds, legal9, hcall⟩ := body_bind_legal legal8 hcall
  cases o1 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨⟨o2, v10⟩, _, hcong, legal10, hcall⟩ := body_bind_legal legal9 hcall
  cases o2 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨⟨⟨px1, x1⟩, v11⟩, _, hh3, legal11, hcall⟩ := body_bind_legal legal10 hcall
  obtain ⟨⟨sx, v12⟩, _, hsx, legal12, hcall⟩ := body_bind_legal legal11 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨hst3, hx3, -, -, hn3, hplt, hrX⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst2 ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) legal2 hh1
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨hst4, hx4, -, hpy, hn4, hplt2, hrY⟩ :=
    v_holeP (ps := ([px] : List U32)) (Γ := tele1 P.N) (D := P.N) hst3 ⟨by simp, by simpa using hplt⟩
      (by rw [hn3, hn2, hn1]; omega) legal3 hh2
  have hW4 := hst3.vworld_mono hW3 hx4
  have hrX4 : VRead L v4 S_drop g K₀ ([px, py] : List U32) (tele2 P.N P.N) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX.mono hx4) hpy hplt2
  obtain ⟨hst5, hx5, hn5, hrSY⟩ := v_succP hst4 hW4 hrY legal4 hsy
  have hW5 := hst4.vworld_mono hW4 hx5
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨hst6, hx6, hn6, hrL⟩ := v_app2P hst5 (cfootprint_of_vext hfoot hx15) hkept hhead (hrX4.mono hx5) hrSY legal5 hl
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨hst7, hx7, hn7, hrXY⟩ := v_app2P hst6 (cfootprint_of_vext hfoot (hx15.trans hx6)) hkept hhead
    (hrX4.mono (hx5.trans hx6)) (hrY.mono (hx5.trans hx6)) legal6 hxy
  have hW7 := hst6.vworld_mono hW6 hx7
  obtain ⟨hst8, hx8, hn8, hrR⟩ := v_succP hst7 hW7 hrXY legal7 hr
  have hW8 := hst7.vworld_mono hW7 hx8
  have hx48 := ((hx5.trans hx6).trans hx7).trans hx8
  have hx38 := hx4.trans hx48
  have hpx8 : px.val < v8.next.val := Nat.lt_of_lt_of_le hplt hx38.nextLe
  have hpy8 : py.val < v8.next.val := Nat.lt_of_lt_of_le hplt2 hx48.nextLe
  have hrN8 := hrN.mono ((hx2.trans hx3).trans hx38)
  have htele : VTeles L v8 S_drop g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hpx8 hrN8) (by simpa using hpy) hpy8
      (VRead.wk hrN8 (by simp) hpx8)
  have hty2 : VRead L v8 S_drop g K₀ ([px, py] : List U32) (tele2 P.N P.N) nat P.N :=
    VRead.wk (VRead.wk hrN8 (by simp) hpx8) (by simpa using hpy) hpy8
  obtain ⟨G9, hst9, hx9, hn9, hStep⟩ := holds_listCheck (Γ := tele2 P.N P.N) (T := P.N)
    (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := P.S (ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1)))
    hst8 hW8 (by rfl) (by rfl) htele (by exact hty2) (by exact hrL.mono (hx7.trans hx8)) (by exact hrR) legal8 hholds rfl
  have hW9 := hst8.vworld_mono hW8 hx9
  have hx19 := (((hx15.trans hx6).trans hx7).trans hx8).trans hx9
  obtain ⟨G10, hst10, hx10, hn10, hCong⟩ :=
    congruence_closedCheckP hst9 hW9 (cfootprint_of_vext hfoot hx19) hkept hhead (hrN8.mono hx9)
      (by rw [hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal9 hcong
  have hW10 := hst9.vworld_mono hW9 hx10
  obtain ⟨hst11, hx11, -, -, hn11, hplt3, hrX1⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst10 ⟨List.nodup_nil, by simp⟩
      (by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal10 hh3
  have hW11 := hst10.vworld_mono hW10 hx11
  obtain ⟨hst12, hx12, hn12, hrSX⟩ := v_succP hst11 hW11 hrX1 legal11 hsx
  have hW12 := hst11.vworld_mono hW11 hx12
  have hx9_12 := (hx10.trans hx11).trans hx12
  have hpx12 : px1.val < v12.next.val := Nat.lt_of_lt_of_le hplt3 hx12.nextLe
  have hrN12 := hrN8.mono (hx9.trans hx9_12)
  have htele1 : VTeles L v12 S_drop g K₀ ([(px1, nat)] : List (U32 × U32)) (tele1 P.N) :=
    VTeles.snoc VTeles.nil (by simp) hpx12 hrN12
  have hty1 : VRead L v12 S_drop g K₀ ([px1] : List U32) (tele1 P.N) nat P.N := VRead.wk hrN12 (by simp) hpx12
  obtain ⟨G13, hst13, hx13, hn13, hSucc⟩ := typed_listCheck (Γ := tele1 P.N) (T := P.N)
    (eE := P.S (Model.Native.v (k := 1) 0))
    hst12 hW12 (by rfl) (by rfl) htele1 (by exact hty1) (by exact hrSX) legal12 hcall rfl
  exact ⟨G13, hst13, (hx19.trans hx9_12).trans hx13,
    by rw [hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1],
    ⟨hB, hStep, hCong, hSucc⟩⟩

open scoped Model.ProofParts in
start_proof verifier_sub_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {c : native.Closure} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkept : S_drop op = false)
    (hhead : DenotesHead L op 0 hOp)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hnext : v.next.val + 7 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.sub v op c).eval
      (Twin.Body.Kernel.native.Verifier.sub v op c).entry q = .ok ((some (), w), rest)) :
    ∃ G' hPred, VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 7 ∧ SubSchC P hOp hPred := by
  rw [Twin.Body.Kernel.native.Verifier.sub.eq_body] at hcall
  obtain ⟨o0, hget, hcall⟩ := body_bind_lift_ok hcall
  cases o0
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rename_i pr
  obtain ⟨hfP, hkP⟩ := hclos _ _ hget
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨⟨zero, v2⟩, _, hz, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨hst2, hx2, hn2, hrZ⟩ := v_zeroP (ps := List.nil) (Γ := .nil) hst1 hW1 ⟨List.nodup_nil, by simp⟩ legal1 hz
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨pp, v3⟩, _, hc, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨lhs, v4⟩, _, happ, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o1, v5⟩, _, hh1, legal5, hcall⟩ := body_bind_legal legal4 hcall
  cases o1
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hcSrc := verifier_c_srcP hst2.storeOK hst2.levelsWF legal2 hc
  obtain ⟨hw3, b3⟩ := Layered.Check.verifier_c_term hst2.privBase hcSrc
  have hst3Tmp := hst2.of_privExt (w := v3) (hw := by rw [hw3]) b3.growth b3.u
  have happSrc := verifier_app_srcP hst3Tmp.storeOK hst3Tmp.levelsWF legal3 happ
  obtain ⟨rz, hrz⟩ := hst2.storeOK.terms.decodes zero (hrZ.lt hst2)
  obtain ⟨_, b4⟩ := Layered.Check.verifier_app_term hst3Tmp.privBase b3.reads
    (by exact .cons (hrz.mono b3.growth.nodesExt.cells) .nil) happSrc
  have x34 := b3.growth.trans b4.growth
  obtain ⟨hPred, hhP⟩ :=
    holds_const_app_zero_arityP hst2 hW2 (cfootprint_of_vext hfP (hx1.trans hx2)) hkP
      (fun a ha => by
        have hEq : a = zero := by simpa [Array.to_slice, Array.make] using ha
        subst hEq; exact Layered.Check.nodes_mono hst2.storeOK b3.growth (hrZ.lt hst2))
      (Layered.Check.nodes_mono hst2.storeOK x34 ((hrN.mono hx2).lt hst2))
      (Layered.Check.nodes_mono hst2.storeOK x34 (hrZ.lt hst2))
      (by simp [Array.to_slice, Std.Array.empty])
      legal2 hc legal3 happ legal4 hh1
  obtain ⟨hst3, hx3, hn3, hrP⟩ := v_cP (ps := List.nil) (Γ := .nil) hst2 ⟨List.nodup_nil, by simp⟩
    (cfootprint_of_vext hfP (hx1.trans hx2)) hkP hhP legal2 hc
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨hst4, hx4, hn4, hrL⟩ := v_appP hst3 hrP (by exact .cons (hrZ.mono hx3) .nil) legal3 happ
  have hW4 := hst3.vworld_mono hW3 hx4
  obtain ⟨G5, hst5, hx5, hn5, hPB⟩ := holds_closedCheckP (Γ := tele0) (T := P.N)
    (lhsE := .app (Model.Native.w hPred) P.Z) (rhsE := P.Z) hst4 hW4
    (by exact VTeles.nil) (by exact hrN.mono ((hx2.trans hx3).trans hx4)) (by exact hrL)
    (by exact hrZ.mono (hx3.trans hx4)) legal4 hh1
  have hW5 := hst4.vworld_mono hW4 hx5
  obtain ⟨⟨⟨py, y⟩, v6⟩, _, hh2, legal6, hcall⟩ := body_bind_legal legal5 hcall
  obtain ⟨hst6, hx6, -, -, hn6, hplt, hrY⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst5 ⟨List.nodup_nil, by simp⟩
      (by rw [hn5, hn4, hn3, hn2, hn1]; omega) legal5 hh2
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨⟨sy, v7⟩, _, hsy, legal7, hcall⟩ := body_bind_legal legal6 hcall
  obtain ⟨hst7, hx7, hn7, hrSY⟩ := v_succP hst6 hW6 hrY legal6 hsy
  have hW7 := hst6.vworld_mono hW6 hx7
  have hpy7 : py.val < v7.next.val := Nat.lt_of_lt_of_le hplt hx7.nextLe
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨lhs1, v8⟩, _, happ1, legal8, hcall⟩ := body_bind_legal legal7 hcall
  obtain ⟨hst8, hx8, hn8, hrL1⟩ := v_appP hst7
    (VRead.wk (D := P.N) (hrP.mono (((hx4.trans hx5).trans hx6).trans hx7)) (by simp) hpy7)
    (by exact .cons hrSY .nil) legal7 happ1
  have hW8 := hst7.vworld_mono hW7 hx8
  obtain ⟨s3, hs3, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨o2, v9⟩, _, hh3, legal9, hcall⟩ := body_bind_legal legal8 hcall
  cases o2
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hpy8 : py.val < v8.next.val := Nat.lt_of_lt_of_le hplt (hx7.trans hx8).nextLe
  have hx28 := (((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8
  obtain ⟨G9, hst9, hx9, hn9, hPS⟩ := holds_listCheck (Γ := tele1 P.N) (T := P.N)
    (lhsE := .app (Model.Native.w hPred) (P.S (Model.Native.v (k := 1) 0))) (rhsE := Model.Native.v (k := 1) 0)
    hst8 hW8 (by rfl) (by rfl)
    (VTeles.snoc VTeles.nil (by simp) hpy8 (hrN.mono hx28))
    (by exact VRead.wk (hrN.mono hx28) (by simp) hpy8) (by exact hrL1) (by exact hrY.mono (hx7.trans hx8)) legal8 hh3 rfl
  have hW9 := hst8.vworld_mono hW8 hx9
  revert hfoot hkept hhead hnext hcall hx28 hW9 hPS hPB legal9 hst9 hx9 hn9 hn8 hn7 hn6 hn5 hn4 hn3 hn2 hn1

open scoped Model.ProofParts in
finish_proof verifier_sub_soundP_parts := by
  obtain ⟨⟨⟨px, x⟩, v10⟩, _, hh4, legal10, hcall⟩ := body_bind_legal legal9 hcall
  obtain ⟨hst10, hx10, -, -, hn10, hplt', hrX⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst9 ⟨List.nodup_nil, by simp⟩
      (by rw [hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal9 hh4
  have hW10 := hst9.vworld_mono hW9 hx10
  obtain ⟨s4, hs4, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨e1, v11⟩, _, happ2, legal11, hcall⟩ := body_bind_legal legal10 hcall
  have hx4_10 := (((((hx4.trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10
  obtain ⟨hst11, hx11, hn11, hrE⟩ := v_appP hst10
    (VRead.wk (D := P.N) (hrP.mono hx4_10) (by simp) hplt') (by exact .cons hrX .nil) legal10 happ2
  have hW11 := hst10.vworld_mono hW10 hx11
  obtain ⟨s5, hs5, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs5; cases Result.ok_injective hs5
  obtain ⟨⟨o3, v12⟩, _, htyped, legal12, hcall⟩ := body_bind_legal legal11 hcall
  cases o3 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  have hpx11 : px.val < v11.next.val := Nat.lt_of_lt_of_le hplt' hx11.nextLe
  have hx2_11 := ((hx28.trans hx9).trans hx10).trans hx11
  obtain ⟨G12, hst12, hx12, hn12, hPC⟩ := typed_listCheck (Γ := tele1 P.N) (T := P.N)
    (eE := .app (Model.Native.w hPred) (Model.Native.v (k := 1) 0)) hst11 hW11 (by rfl) (by rfl)
    (VTeles.snoc VTeles.nil (by simp) hpx11 (hrN.mono hx2_11))
    (by exact VRead.wk (hrN.mono hx2_11) (by simp) hpx11) (by exact hrE) legal11 htyped rfl
  have hW12 := hst11.vworld_mono hW11 hx12
  obtain ⟨⟨o4, v13⟩, _, hbase, legal13, hcall⟩ := body_bind_legal legal12 hcall
  cases o4 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  have hx1_12 := (hx1.trans hx2_11).trans hx12
  obtain ⟨G13, hst13, hx13, hn13, hB⟩ :=
    verifier_base_soundP (rhs := none) hst12 hW12 (cfootprint_of_vext hfoot hx1_12) hkept hhead
      (by rw [hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal12 hbase
  have hW13 := hst12.vworld_mono hW12 hx13
  obtain ⟨⟨⟨qx, x1⟩, v14⟩, _, hh5, legal14, hcall⟩ := body_bind_legal legal13 hcall
  obtain ⟨⟨⟨qy, y1⟩, v15⟩, _, hh6, legal15, hcall⟩ := body_bind_legal legal14 hcall
  obtain ⟨⟨sy1, v16⟩, _, hsy1, legal16, hcall⟩ := body_bind_legal legal15 hcall
  obtain ⟨hst14, hx14, -, -, hn14, hqlt, hrX1⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst13 ⟨List.nodup_nil, by simp⟩
      (by rw [hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal13 hh5
  have hW14 := hst13.vworld_mono hW13 hx14
  obtain ⟨hst15, hx15, -, hqy, hn15, hqlt2, hrY1⟩ :=
    v_holeP (ps := ([qx] : List U32)) (Γ := tele1 P.N) (D := P.N) hst14 ⟨by simp, by simpa using hqlt⟩
      (by rw [hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal14 hh6
  have hW15 := hst14.vworld_mono hW14 hx15
  have hrX15 : VRead L v15 S_drop g K₀ ([qx, qy] : List U32) (tele2 P.N P.N) x1 (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX1.mono hx15) hqy hqlt2
  obtain ⟨hst16, hx16, hn16, hrSY1⟩ := v_succP hst15 hW15 hrY1 legal15 hsy1
  have hW16 := hst15.vworld_mono hW15 hx16
  obtain ⟨⟨lhs2, v17⟩, _, hl2, legal17, hcall⟩ := body_bind_legal legal16 hcall
  have hx1_16 := (((hx1_12.trans hx13).trans hx14).trans hx15).trans hx16
  obtain ⟨hst17, hx17, hn17, hrL2⟩ :=
    v_app2P hst16 (cfootprint_of_vext hfoot hx1_16) hkept hhead (hrX15.mono hx16) hrSY1 legal16 hl2
  have hW17 := hst16.vworld_mono hW16 hx17
  obtain ⟨⟨xy, v18⟩, _, hxy, legal18, hcall⟩ := body_bind_legal legal17 hcall
  obtain ⟨hst18, hx18, hn18, hrXY⟩ := v_app2P hst17 (cfootprint_of_vext hfoot (hx1_16.trans hx17)) hkept hhead
    (hrX15.mono (hx16.trans hx17)) (hrY1.mono (hx16.trans hx17)) legal17 hxy
  have hW18 := hst17.vworld_mono hW17 hx18
  have hqx18 : qx.val < v18.next.val := Nat.lt_of_lt_of_le hqlt (((hx15.trans hx16).trans hx17).trans hx18).nextLe
  have hqy18 : qy.val < v18.next.val := Nat.lt_of_lt_of_le hqlt2 ((hx16.trans hx17).trans hx18).nextLe
  have hx4_18 := (((((((hx4_10.trans hx11).trans hx12).trans hx13).trans hx14).trans hx15).trans hx16).trans hx17).trans hx18
  have hrP18 : VRead L v18 S_drop g K₀ ([qx, qy] : List U32) (tele2 P.N P.N) pp (Model.Native.w hPred) :=
    VRead.wk (VRead.wk (hrP.mono hx4_18) (by simp) hqx18) (by simpa using hqy) hqy18
  obtain ⟨s6, hs6, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs6; cases Result.ok_injective hs6
  obtain ⟨⟨rhs, v19⟩, _, hr, legal19, hcall⟩ := body_bind_legal legal18 hcall
  obtain ⟨hst19, hx19, hn19, hrR⟩ := v_appP hst18 hrP18 (by exact .cons hrXY .nil) legal18 hr
  have hW19 := hst18.vworld_mono hW18 hx19
  obtain ⟨s7, hs7, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs7; cases Result.ok_injective hs7
  obtain ⟨⟨o5, v20⟩, _, hh7, legal20, hcall⟩ := body_bind_legal legal19 hcall
  cases o5 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  have hqx19 : qx.val < v19.next.val := Nat.lt_of_lt_of_le hqlt ((((hx15.trans hx16).trans hx17).trans hx18).trans hx19).nextLe
  have hqy19 : qy.val < v19.next.val := Nat.lt_of_lt_of_le hqlt2 (((hx16.trans hx17).trans hx18).trans hx19).nextLe
  have hx2_19 := (((((((hx2_11.trans hx12).trans hx13).trans hx14).trans hx15).trans hx16).trans hx17).trans hx18).trans hx19
  have hrN19 := hrN.mono hx2_19
  have htele19 : VTeles L v19 S_drop g K₀ ([(qx, nat), (qy, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hqx19 hrN19) (by simpa using hqy) hqy19
      (VRead.wk hrN19 (by simp) hqx19)
  have hty19 : VRead L v19 S_drop g K₀ ([qx, qy] : List U32) (tele2 P.N P.N) nat P.N :=
    VRead.wk (VRead.wk hrN19 (by simp) hqx19) (by simpa using hqy) hqy19
  obtain ⟨G20, hst20, hx20, hn20, hStep⟩ := holds_listCheck (Γ := tele2 P.N P.N) (T := P.N)
    (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := .app (Model.Native.w hPred) (ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0)
      (Model.Native.v (k := 2) 1)))
    hst19 hW19 (by rfl) (by rfl) htele19 (by exact hty19)
    (by exact hrL2.mono (hx18.trans hx19)) (by exact hrR) legal19 hh7 rfl
  have hW20 := hst19.vworld_mono hW19 hx20
  have hx1_20 := (hx1.trans hx2_19).trans hx20
  obtain ⟨G21, hst21, hx21, hn21, hCong⟩ :=
    congruence_closedCheckP hst20 hW20 (cfootprint_of_vext hfoot hx1_20) hkept hhead (hrN19.mono hx20)
      (by rw [hn20, hn19, hn18, hn17, hn16, hn15, hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega)
      legal20 hcall
  exact ⟨G21, hPred, hst21, hx1_20.trans hx21,
    by rw [hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1],
    ⟨hPB, hPS, hPC, hB, hStep, hCong⟩⟩

/-- Twin `Verifier.sub` looks up `"Nat.pred"` in `c` and yields `∃ hPred, SubSchC P hOp hPred`.
Consumes 7 hole IDs. -/
theorem verifier_sub_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {c : native.Closure} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkept : S_drop op = false)
    (hhead : DenotesHead L op 0 hOp)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hnext : v.next.val + 7 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.sub v op c).eval
      (Twin.Body.Kernel.native.Verifier.sub v op c).entry q = .ok ((some (), w), rest)) :
    ∃ G' hPred, VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 7 ∧ SubSchC P hOp hPred :=
  verifier_sub_soundP_parts hst hW hfoot hkept hhead hclos hnext legal hcall

open scoped Model.ProofParts in
start_proof verifier_beq_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkept : S_drop op = false)
    (hhead : DenotesHead L op 0 hOp)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.beq v op).eval
      (Twin.Body.Kernel.native.Verifier.beq v op).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 6 ∧ BeqSchC P B hOp := by
  rw [Twin.Body.Kernel.native.Verifier.beq.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨o0, hbt, hcall⟩ := body_bind_lift_ok hcall
  cases o0
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rename_i bty
  obtain ⟨B, ff, tt, hBl, -, hBM⟩ := v_bool_type hW1 hbt
  obtain ⟨⟨b, v2⟩, _, hc, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨hst2, hx2, hn2, hrB⟩ :=
    v_cP (ps := List.nil) (Γ := .nil) hst1 ⟨List.nodup_nil, by simp⟩ hBM.footBool hBM.keptBool hBM.bool legal1 hc
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨o1, v3⟩, _, hlt, legal3, hcall⟩ := body_bind_legal legal2 hcall
  cases o1
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨B1, hB1, hst3, hx3, hn3, hrT⟩ :=
    v_bool_litP (ps := List.nil) (Γ := .nil) hst2 hW2 ⟨List.nodup_nil, by simp⟩ legal2 hlt
  rw [Option.some.inj (hB1.symm.trans hBl)] at hrT
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨⟨o2, v4⟩, _, hlf, legal4, hcall⟩ := body_bind_legal legal3 hcall
  cases o2
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨B2, hB2, hst4, hx4, hn4, hrF⟩ :=
    v_bool_litP (ps := List.nil) (Γ := .nil) hst3 hW3 ⟨List.nodup_nil, by simp⟩ legal3 hlf
  rw [Option.some.inj (hB2.symm.trans hBl)] at hrF
  have hW4 := hst3.vworld_mono hW3 hx4
  obtain ⟨⟨zero, v5⟩, _, hz, legal5, hcall⟩ := body_bind_legal legal4 hcall
  obtain ⟨hst5, hx5, hn5, hrZ⟩ := v_zeroP (ps := List.nil) (Γ := .nil) hst4 hW4 ⟨List.nodup_nil, by simp⟩ legal4 hz
  have hW5 := hst4.vworld_mono hW4 hx5
  obtain ⟨⟨lhs, v6⟩, _, hl, legal6, hcall⟩ := body_bind_legal legal5 hcall
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨hst6, hx6, hn6, hrL⟩ := v_app2P hst5 (cfootprint_of_vext hfoot hx15) hkept hhead hrZ hrZ legal5 hl
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o3, v7⟩, _, hh0, legal7, hcall⟩ := body_bind_legal legal6 hcall
  cases o3
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨G7, hst7, hx7, hn7, hZZ⟩ := holds_closedCheckP (Γ := tele0) (T := B.bool)
    (lhsE := ap₂ (Model.Native.w hOp) P.Z P.Z) (rhsE := B.BL true) hst6 hW6 (by exact VTeles.nil)
    (by exact hrB.mono (((hx3.trans hx4).trans hx5).trans hx6)) (by exact hrL)
    (by exact hrT.mono ((hx4.trans hx5).trans hx6)) legal6 hh0
  revert hnext hcall hx15 hW6 hZZ legal7 hst7 hx7 hn7 hn6 hn5 hn4 hn3 hn2 hn1 hBl hrF hrB hrZ hrN

open scoped Model.ProofParts in
finish_proof verifier_beq_soundP_parts := by
  have hW7 := hst6.vworld_mono hW6 hx7
  obtain ⟨⟨⟨py, y⟩, v8⟩, _, hh1, legal8, hcall⟩ := body_bind_legal legal7 hcall
  obtain ⟨hst8, hx8, -, -, hn8, hplt, hrY⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst7 ⟨List.nodup_nil, by simp⟩
      (by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal7 hh1
  have hW8 := hst7.vworld_mono hW7 hx8
  obtain ⟨⟨sy, v9⟩, _, hsy, legal9, hcall⟩ := body_bind_legal legal8 hcall
  obtain ⟨hst9, hx9, hn9, hrSY⟩ := v_succP hst8 hW8 hrY legal8 hsy
  have hW9 := hst8.vworld_mono hW8 hx9
  obtain ⟨⟨lhs1, v10⟩, _, hl1, legal10, hcall⟩ := body_bind_legal legal9 hcall
  have hpy9 : py.val < v9.next.val := Nat.lt_of_lt_of_le hplt hx9.nextLe
  have hx69 := ((hx6.trans hx7).trans hx8).trans hx9
  have hrZ9 : VRead L v9 S_drop g K₀ ([py] : List U32) (tele1 P.N) zero P.Z :=
    VRead.wk (hrZ.mono hx69) (by simp) hpy9
  obtain ⟨hst10, hx10, hn10, hrL1⟩ :=
    v_app2P hst9 (cfootprint_of_vext hfoot (hx15.trans hx69)) hkept hhead hrZ9 hrSY legal9 hl1
  have hW10 := hst9.vworld_mono hW9 hx10
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o4, v11⟩, _, hh2, legal11, hcall⟩ := body_bind_legal legal10 hcall
  cases o4 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  have hpy10 : py.val < v10.next.val := Nat.lt_of_lt_of_le hplt (hx9.trans hx10).nextLe
  have hx5_10 := (hx5.trans hx69).trans hx10
  obtain ⟨G11, hst11, hx11, hn11, hZS⟩ := holds_listCheck (Γ := tele1 P.N) (T := B.B)
    (lhsE := ap₂ (Model.Native.w hOp) P.Z (P.S (Model.Native.v (k := 1) 0))) (rhsE := B.BL false) hst10 hW10 (by rfl) (by rfl)
    (VTeles.snoc VTeles.nil (by simp) hpy10 (hrN.mono (((hx2.trans hx3).trans hx4).trans hx5_10)))
    (by exact VRead.wk (hrB.mono ((hx3.trans hx4).trans hx5_10)) (by simp) hpy10) (by exact hrL1)
    (by exact VRead.wk (hrF.mono hx5_10) (by simp) hpy10) legal10 hh2 rfl
  have hW11 := hst10.vworld_mono hW10 hx11
  obtain ⟨⟨⟨px, x⟩, v12⟩, _, hh3, legal12, hcall⟩ := body_bind_legal legal11 hcall
  obtain ⟨hst12, hx12, -, -, hn12, hplt', hrX⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst11 ⟨List.nodup_nil, by simp⟩
      (by rw [hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal11 hh3
  have hW12 := hst11.vworld_mono hW11 hx12
  obtain ⟨⟨sx, v13⟩, _, hsx, legal13, hcall⟩ := body_bind_legal legal12 hcall
  obtain ⟨hst13, hx13, hn13, hrSX⟩ := v_succP hst12 hW12 hrX legal12 hsx
  have hW13 := hst12.vworld_mono hW12 hx13
  obtain ⟨⟨lhs2, v14⟩, _, hl2, legal14, hcall⟩ := body_bind_legal legal13 hcall
  have hpx13 : px.val < v13.next.val := Nat.lt_of_lt_of_le hplt' hx13.nextLe
  have hx6_13 := (((hx69.trans hx10).trans hx11).trans hx12).trans hx13
  have hrZ13 : VRead L v13 S_drop g K₀ ([px] : List U32) (tele1 P.N) zero P.Z :=
    VRead.wk (hrZ.mono hx6_13) (by simp) hpx13
  obtain ⟨hst14, hx14, hn14, hrL2⟩ :=
    v_app2P hst13 (cfootprint_of_vext hfoot (hx15.trans hx6_13)) hkept hhead hrSX hrZ13 legal13 hl2
  have hW14 := hst13.vworld_mono hW13 hx14
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o5, v15⟩, _, hh4, legal15, hcall⟩ := body_bind_legal legal14 hcall
  cases o5 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  have hpx14 : px.val < v14.next.val := Nat.lt_of_lt_of_le hplt' (hx13.trans hx14).nextLe
  have hx5_14 := (hx5.trans hx6_13).trans hx14
  obtain ⟨G15, hst15, hx15, hn15, hSZ⟩ := holds_listCheck (Γ := tele1 P.N) (T := B.B)
    (lhsE := ap₂ (Model.Native.w hOp) (P.S (Model.Native.v (k := 1) 0)) P.Z) (rhsE := B.BL false) hst14 hW14 (by rfl) (by rfl)
    (VTeles.snoc VTeles.nil (by simp) hpx14 (hrN.mono (((hx2.trans hx3).trans hx4).trans hx5_14)))
    (by exact VRead.wk (hrB.mono ((hx3.trans hx4).trans hx5_14)) (by simp) hpx14) (by exact hrL2)
    (by exact VRead.wk (hrF.mono hx5_14) (by simp) hpx14) legal14 hh4 rfl
  have hW15 := hst14.vworld_mono hW14 hx15
  obtain ⟨⟨o6, v16⟩, _, hss, legal16, hcall⟩ := body_bind_legal legal15 hcall
  cases o6 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  have hx3_15 := ((hx3.trans hx4).trans hx5_14).trans hx15
  have hx1_15 := (hx1.trans hx2).trans hx3_15
  obtain ⟨G16, hst16, hx16, hn16, hSS⟩ :=
    verifier_succ_succ_soundP hst15 hW15 (cfootprint_of_vext hfoot hx1_15) hkept hhead (hrB.mono hx3_15)
      (by rw [hn15, hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal15 hss
  have hW16 := hst15.vworld_mono hW15 hx16
  obtain ⟨G17, hst17, hx17, hn17, hCong⟩ :=
    congruence_closedCheckP hst16 hW16 (cfootprint_of_vext hfoot (hx1_15.trans hx16)) hkept hhead
      (hrB.mono (hx3_15.trans hx16))
      (by rw [hn16, hn15, hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega)
      legal16 hcall
  exact ⟨G17, B, hBl, hst17, (hx1_15.trans hx16).trans hx17,
    by rw [hn17, hn16, hn15, hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1],
    ⟨hZZ, hZS, hSZ, hSS, hCong⟩⟩

/-- Twin `Verifier.beq` yields `∃ B, Bl = some B ∧ BeqSchC P B hOp`. Consumes 6 hole IDs. -/
theorem verifier_beq_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkept : S_drop op = false)
    (hhead : DenotesHead L op 0 hOp)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.beq v op).eval
      (Twin.Body.Kernel.native.Verifier.beq v op).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 6 ∧ BeqSchC P B hOp :=
  verifier_beq_soundP_parts hst hW hfoot hkept hhead hnext legal hcall

/-- Twin `Verifier.ble` yields `∃ B, Bl = some B ∧ BleSchC P B hOp`. Consumes 6 hole IDs. -/
theorem verifier_ble_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkept : S_drop op = false)
    (hhead : DenotesHead L op 0 hOp)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.ble v op).eval
      (Twin.Body.Kernel.native.Verifier.ble v op).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 6 ∧ BleSchC P B hOp := by
  rw [Twin.Body.Kernel.native.Verifier.ble.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨o0, hbt, hcall⟩ := body_bind_lift_ok hcall
  cases o0 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some bty =>
  obtain ⟨B, ff, tt, hBl, -, hBM⟩ := v_bool_type hW1 hbt
  obtain ⟨⟨b, v2⟩, _, hc, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨hst2, hx2, hn2, hrB⟩ :=
    v_cP (ps := List.nil) (Γ := .nil) hst1 ⟨List.nodup_nil, by simp⟩ hBM.footBool hBM.keptBool hBM.bool legal1 hc
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨o1, v3⟩, _, hlt, legal3, hcall⟩ := body_bind_legal legal2 hcall
  cases o1 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨B1, hB1, hst3, hx3, hn3, hrT⟩ :=
    v_bool_litP (ps := List.nil) (Γ := .nil) hst2 hW2 ⟨List.nodup_nil, by simp⟩ legal2 hlt
  rw [Option.some.inj (hB1.symm.trans hBl)] at hrT
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨⟨o2, v4⟩, _, hlf, legal4, hcall⟩ := body_bind_legal legal3 hcall
  cases o2 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨B2, hB2, hst4, hx4, hn4, hrF⟩ :=
    v_bool_litP (ps := List.nil) (Γ := .nil) hst3 hW3 ⟨List.nodup_nil, by simp⟩ legal3 hlf
  rw [Option.some.inj (hB2.symm.trans hBl)] at hrF
  have hW4 := hst3.vworld_mono hW3 hx4
  obtain ⟨⟨zero, v5⟩, _, hz, legal5, hcall⟩ := body_bind_legal legal4 hcall
  obtain ⟨hst5, hx5, hn5, hrZ⟩ := v_zeroP (ps := List.nil) (Γ := .nil) hst4 hW4 ⟨List.nodup_nil, by simp⟩ legal4 hz
  have hW5 := hst4.vworld_mono hW4 hx5
  obtain ⟨⟨⟨py, y⟩, v6⟩, _, hh1, legal6, hcall⟩ := body_bind_legal legal5 hcall
  obtain ⟨hst6, hx6, -, -, hn6, hplt, hrY⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst5 ⟨List.nodup_nil, by simp⟩
      (by rw [hn5, hn4, hn3, hn2, hn1]; omega) legal5 hh1
  have hW6 := hst5.vworld_mono hW5 hx6
  have hrZ6 : VRead L v6 S_drop g K₀ ([py] : List U32) (tele1 P.N) zero P.Z :=
    VRead.wk (hrZ.mono hx6) (by simp) hplt
  obtain ⟨⟨lhs, v7⟩, _, hl, legal7, hcall⟩ := body_bind_legal legal6 hcall
  have hx16 := ((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6
  obtain ⟨hst7, hx7, hn7, hrL⟩ := v_app2P hst6 (cfootprint_of_vext hfoot hx16) hkept hhead hrZ6 hrY legal6 hl
  have hW7 := hst6.vworld_mono hW6 hx7
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o3, v8⟩, _, hh0, legal8, hcall⟩ := body_bind_legal legal7 hcall
  cases o3 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  have hpy7 : py.val < v7.next.val := Nat.lt_of_lt_of_le hplt hx7.nextLe
  have hx47 := ((hx4.trans hx5).trans hx6).trans hx7
  obtain ⟨G8, hst8, hx8, hn8, hZ⟩ := holds_listCheck (Γ := tele1 P.N) (T := B.B)
    (lhsE := ap₂ (Model.Native.w hOp) P.Z (Model.Native.v (k := 1) 0)) (rhsE := B.BL true) hst7 hW7 (by rfl) (by rfl)
    (VTeles.snoc VTeles.nil (by simp) hpy7 (hrN.mono ((hx2.trans hx3).trans hx47)))
    (by exact VRead.wk (hrB.mono (hx3.trans hx47)) (by simp) hpy7) (by exact hrL)
    (by exact VRead.wk (hrT.mono hx47) (by simp) hpy7) legal7 hh0 rfl
  have hW8 := hst7.vworld_mono hW7 hx8
  obtain ⟨⟨⟨px, x⟩, v9⟩, _, hh3, legal9, hcall⟩ := body_bind_legal legal8 hcall
  obtain ⟨hst9, hx9, -, -, hn9, hplt', hrX⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst8 ⟨List.nodup_nil, by simp⟩
      (by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal8 hh3
  have hW9 := hst8.vworld_mono hW8 hx9
  obtain ⟨⟨sx, v10⟩, _, hsx, legal10, hcall⟩ := body_bind_legal legal9 hcall
  obtain ⟨hst10, hx10, hn10, hrSX⟩ := v_succP hst9 hW9 hrX legal9 hsx
  have hW10 := hst9.vworld_mono hW9 hx10
  obtain ⟨⟨lhs1, v11⟩, _, hl1, legal11, hcall⟩ := body_bind_legal legal10 hcall
  have hpx10 : px.val < v10.next.val := Nat.lt_of_lt_of_le hplt' hx10.nextLe
  have hx6_10 := (((hx6.trans hx7).trans hx8).trans hx9).trans hx10
  have hrZ10 : VRead L v10 S_drop g K₀ ([px] : List U32) (tele1 P.N) zero P.Z :=
    VRead.wk (hrZ.mono hx6_10) (by simp) hpx10
  have hx1_10 := (((hx16.trans hx7).trans hx8).trans hx9).trans hx10
  obtain ⟨hst11, hx11, hn11, hrL1⟩ :=
    v_app2P hst10 (cfootprint_of_vext hfoot hx1_10) hkept hhead hrSX hrZ10 legal10 hl1
  have hW11 := hst10.vworld_mono hW10 hx11
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o4, v12⟩, _, hh4, legal12, hcall⟩ := body_bind_legal legal11 hcall
  cases o4 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  have hpx11 : px.val < v11.next.val := Nat.lt_of_lt_of_le hplt' (hx10.trans hx11).nextLe
  have hx5_11 := (hx5.trans hx6_10).trans hx11
  obtain ⟨G12, hst12, hx12, hn12, hSZ⟩ := holds_listCheck (Γ := tele1 P.N) (T := B.B)
    (lhsE := ap₂ (Model.Native.w hOp) (P.S (Model.Native.v (k := 1) 0)) P.Z) (rhsE := B.BL false) hst11 hW11 (by rfl) (by rfl)
    (VTeles.snoc VTeles.nil (by simp) hpx11 (hrN.mono (((hx2.trans hx3).trans hx4).trans hx5_11)))
    (by exact VRead.wk (hrB.mono ((hx3.trans hx4).trans hx5_11)) (by simp) hpx11) (by exact hrL1)
    (by exact VRead.wk (hrF.mono hx5_11) (by simp) hpx11) legal11 hh4 rfl
  have hW12 := hst11.vworld_mono hW11 hx12
  obtain ⟨⟨o5, v13⟩, _, hss, legal13, hcall⟩ := body_bind_legal legal12 hcall
  cases o5 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  have hx3_12 := ((hx3.trans hx4).trans hx5_11).trans hx12
  have hx1_12 := (hx1.trans hx2).trans hx3_12
  obtain ⟨G13, hst13, hx13, hn13, hSS⟩ :=
    verifier_succ_succ_soundP hst12 hW12 (cfootprint_of_vext hfoot hx1_12) hkept hhead (hrB.mono hx3_12)
      (by rw [hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal12 hss
  have hW13 := hst12.vworld_mono hW12 hx13
  obtain ⟨G14, hst14, hx14, hn14, hCong⟩ :=
    congruence_closedCheckP hst13 hW13 (cfootprint_of_vext hfoot (hx1_12.trans hx13)) hkept hhead
      (hrB.mono (hx3_12.trans hx13))
      (by rw [hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega)
      legal13 hcall
  exact ⟨G14, B, hBl, hst14, (hx1_12.trans hx13).trans hx14,
    by rw [hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1],
    ⟨hZ, hSZ, hSS, hCong⟩⟩

/-- Twin `Verifier.power` yields `PowerSchC P hOp hStep unit.val` (`unit = 0` for `Mul` over `Add`,
`unit = 1` for `Pow` over `Mul`). Consumes 7 hole IDs. -/
theorem verifier_power_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op step unit : U32} {hOp hStep : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hfootStep : CFootprint (maskedNatFree v S_drop) g K₀ step) (hkeptStep : S_drop step = false)
    (hheadOp : DenotesHead L op 0 hOp) (hheadStep : DenotesHead L step 0 hStep)
    (hnext : v.next.val + 7 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.power v op step unit).eval
      (Twin.Body.Kernel.native.Verifier.power v op step unit).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 7 ∧ PowerSchC P hOp hStep unit.val := by
  rw [Twin.Body.Kernel.native.Verifier.power.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨o0, v2⟩, _, hbase, legal2, hcall⟩ := body_bind_legal legal1 hcall
  cases o0 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨G2, hst2, hx2, hn2, hB⟩ :=
    verifier_base_soundP (rhs := some unit) hst1 hW1 (cfootprint_of_vext hfootOp hx1) hkeptOp hheadOp
      (by rw [hn1]; omega) legal1 hbase
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨⟨px, x⟩, v3⟩, _, hh1, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨⟨⟨py, y⟩, v4⟩, _, hh2, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨⟨sy, v5⟩, _, hsy, legal5, hcall⟩ := body_bind_legal legal4 hcall
  obtain ⟨hst3, hx3, -, -, hn3, hplt, hrX⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst2 ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) legal2 hh1
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨hst4, hx4, -, hpy, hn4, hplt2, hrY⟩ :=
    v_holeP (ps := ([px] : List U32)) (Γ := tele1 P.N) (D := P.N) hst3 ⟨by simp, by simpa using hplt⟩
      (by rw [hn3, hn2, hn1]; omega) legal3 hh2
  have hW4 := hst3.vworld_mono hW3 hx4
  have hrX4 : VRead L v4 S_drop g K₀ ([px, py] : List U32) (tele2 P.N P.N) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX.mono hx4) hpy hplt2
  obtain ⟨hst5, hx5, hn5, hrSY⟩ := v_succP hst4 hW4 hrY legal4 hsy
  have hW5 := hst4.vworld_mono hW4 hx5
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨⟨lhs, v6⟩, _, hl, legal6, hcall⟩ := body_bind_legal legal5 hcall
  obtain ⟨⟨xy, v7⟩, _, hxy, legal7, hcall⟩ := body_bind_legal legal6 hcall
  obtain ⟨⟨rhs, v8⟩, _, hr, legal8, hcall⟩ := body_bind_legal legal7 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o1, v9⟩, _, hholds, legal9, hcall⟩ := body_bind_legal legal8 hcall
  cases o1 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨⟨o2, v10⟩, _, hcong, legal10, hcall⟩ := body_bind_legal legal9 hcall
  cases o2 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨hst6, hx6, hn6, hrL⟩ :=
    v_app2P hst5 (cfootprint_of_vext hfootOp hx15) hkeptOp hheadOp (hrX4.mono hx5) hrSY legal5 hl
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨hst7, hx7, hn7, hrXY⟩ :=
    v_app2P hst6 (cfootprint_of_vext hfootOp (hx15.trans hx6)) hkeptOp hheadOp
      (hrX4.mono (hx5.trans hx6)) (hrY.mono (hx5.trans hx6)) legal6 hxy
  have hW7 := hst6.vworld_mono hW6 hx7
  obtain ⟨hst8, hx8, hn8, hrR⟩ :=
    v_app2P hst7 (cfootprint_of_vext hfootStep ((hx15.trans hx6).trans hx7)) hkeptStep hheadStep
      hrXY (hrX4.mono ((hx5.trans hx6).trans hx7)) legal7 hr
  have hW8 := hst7.vworld_mono hW7 hx8
  have hx48 := ((hx5.trans hx6).trans hx7).trans hx8
  have hx38 := hx4.trans hx48
  have hpx8 : px.val < v8.next.val := Nat.lt_of_lt_of_le hplt hx38.nextLe
  have hpy8 : py.val < v8.next.val := Nat.lt_of_lt_of_le hplt2 hx48.nextLe
  have hrN8 := hrN.mono ((hx2.trans hx3).trans hx38)
  have htele : VTeles L v8 S_drop g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hpx8 hrN8) (by simpa using hpy) hpy8
      (VRead.wk hrN8 (by simp) hpx8)
  have hty2 : VRead L v8 S_drop g K₀ ([px, py] : List U32) (tele2 P.N P.N) nat P.N :=
    VRead.wk (VRead.wk hrN8 (by simp) hpx8) (by simpa using hpy) hpy8
  obtain ⟨G9, hst9, hx9, hn9, hStep⟩ := holds_listCheck (Γ := tele2 P.N P.N) (T := P.N)
    (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := ap₂ (Model.Native.w hStep) (ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0)
      (Model.Native.v (k := 2) 1)) (Model.Native.v (k := 2) 0))
    hst8 hW8 (by rfl) (by rfl) htele (by exact hty2) (by exact hrL.mono (hx7.trans hx8)) (by exact hrR) legal8 hholds rfl
  have hW9 := hst8.vworld_mono hW8 hx9
  have hx19 := (((hx15.trans hx6).trans hx7).trans hx8).trans hx9
  obtain ⟨G10, hst10, hx10, hn10, hCong⟩ :=
    congruence_closedCheckP hst9 hW9 (cfootprint_of_vext hfootOp hx19) hkeptOp hheadOp (hrN8.mono hx9)
      (by rw [hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal9 hcong
  have hW10 := hst9.vworld_mono hW9 hx10
  obtain ⟨G11, hst11, hx11, hn11, hStepCong⟩ :=
    congruence_closedCheckP hst10 hW10 (cfootprint_of_vext hfootStep (hx19.trans hx10)) hkeptStep hheadStep
      (hrN8.mono (hx9.trans hx10))
      (by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal10 hcall
  exact ⟨G11, hst11, (hx19.trans hx10).trans hx11,
    by rw [hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1],
    ⟨hB, hStep, hCong, hStepCong⟩⟩

/-- Twin `Verifier.shift_left` yields `ShlSchC P hOp hMul`. Consumes 5 hole IDs. -/
theorem verifier_shift_left_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op mul : U32} {hOp hMul : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hfootMul : CFootprint (maskedNatFree v S_drop) g K₀ mul) (hkeptMul : S_drop mul = false)
    (hheadOp : DenotesHead L op 0 hOp) (hheadMul : DenotesHead L mul 0 hMul)
    (hnext : v.next.val + 5 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.shift_left v op mul).eval
      (Twin.Body.Kernel.native.Verifier.shift_left v op mul).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 5 ∧ ShlSchC P hOp hMul := by
  rw [Twin.Body.Kernel.native.Verifier.shift_left.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨o0, v2⟩, _, hbase, legal2, hcall⟩ := body_bind_legal legal1 hcall
  cases o0 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨G2, hst2, hx2, hn2, hB⟩ :=
    verifier_base_soundP (rhs := none) hst1 hW1 (cfootprint_of_vext hfootOp hx1) hkeptOp hheadOp
      (by rw [hn1]; omega) legal1 hbase
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨⟨px, x⟩, v3⟩, _, hh1, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨⟨⟨py, y⟩, v4⟩, _, hh2, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨⟨sy, v5⟩, _, hsy, legal5, hcall⟩ := body_bind_legal legal4 hcall
  obtain ⟨hst3, hx3, -, -, hn3, hplt, hrX⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst2 ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) legal2 hh1
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨hst4, hx4, -, hpy, hn4, hplt2, hrY⟩ :=
    v_holeP (ps := ([px] : List U32)) (Γ := tele1 P.N) (D := P.N) hst3 ⟨by simp, by simpa using hplt⟩
      (by rw [hn3, hn2, hn1]; omega) legal3 hh2
  have hW4 := hst3.vworld_mono hW3 hx4
  have hrX4 : VRead L v4 S_drop g K₀ ([px, py] : List U32) (tele2 P.N P.N) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX.mono hx4) hpy hplt2
  obtain ⟨hst5, hx5, hn5, hrSY⟩ := v_succP hst4 hW4 hrY legal4 hsy
  have hW5 := hst4.vworld_mono hW4 hx5
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨⟨lhs, v6⟩, _, hl, legal6, hcall⟩ := body_bind_legal legal5 hcall
  obtain ⟨⟨two, v7⟩, _, hlit, legal7, hcall⟩ := body_bind_legal legal6 hcall
  obtain ⟨⟨dbl, v8⟩, _, hdbl, legal8, hcall⟩ := body_bind_legal legal7 hcall
  obtain ⟨⟨rhs, v9⟩, _, hr, legal9, hcall⟩ := body_bind_legal legal8 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o1, v10⟩, _, hholds, legal10, hcall⟩ := body_bind_legal legal9 hcall
  cases o1 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨hst6, hx6, hn6, hrL⟩ :=
    v_app2P hst5 (cfootprint_of_vext hfootOp hx15) hkeptOp hheadOp (hrX4.mono hx5) hrSY legal5 hl
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨hst7, hx7, hn7, hrTwo⟩ := v_litP (ps := ([px, py] : List U32)) (Γ := tele2 P.N P.N) hst6 hW6
    ⟨List.nodup_cons.mpr ⟨by simpa [eq_comm] using hpy, List.nodup_singleton _⟩, by
      intro r hrMem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrMem
      rcases hrMem with rfl | rfl
      · exact Nat.lt_of_lt_of_le hplt (hx4.trans (hx5.trans hx6)).nextLe
      · exact Nat.lt_of_lt_of_le hplt2 (hx5.trans hx6).nextLe⟩ legal6 hlit
  have hW7 := hst6.vworld_mono hW6 hx7
  obtain ⟨hst8, hx8, hn8, hrD⟩ :=
    v_app2P hst7 (cfootprint_of_vext hfootMul ((hx15.trans hx6).trans hx7)) hkeptMul hheadMul
      hrTwo (hrX4.mono ((hx5.trans hx6).trans hx7)) legal7 hdbl
  have hW8 := hst7.vworld_mono hW7 hx8
  obtain ⟨hst9, hx9, hn9, hrR⟩ :=
    v_app2P hst8 (cfootprint_of_vext hfootOp (((hx15.trans hx6).trans hx7).trans hx8)) hkeptOp hheadOp
      hrD (hrY.mono (((hx5.trans hx6).trans hx7).trans hx8)) legal8 hr
  have hW9 := hst8.vworld_mono hW8 hx9
  have hx49 := (((hx5.trans hx6).trans hx7).trans hx8).trans hx9
  have hx39 := hx4.trans hx49
  have hpx9 : px.val < v9.next.val := Nat.lt_of_lt_of_le hplt hx39.nextLe
  have hpy9 : py.val < v9.next.val := Nat.lt_of_lt_of_le hplt2 hx49.nextLe
  have hrN9 := hrN.mono ((hx2.trans hx3).trans hx39)
  have htele : VTeles L v9 S_drop g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hpx9 hrN9) (by simpa using hpy) hpy9
      (VRead.wk hrN9 (by simp) hpx9)
  have hty2 : VRead L v9 S_drop g K₀ ([px, py] : List U32) (tele2 P.N P.N) nat P.N :=
    VRead.wk (VRead.wk hrN9 (by simp) hpx9) (by simpa using hpy) hpy9
  obtain ⟨G10, hst10, hx10, hn10, hStep⟩ := holds_listCheck (Γ := tele2 P.N P.N) (T := P.N)
    (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := ap₂ (Model.Native.w hOp) (ap₂ (Model.Native.w hMul) (P.L 2) (Model.Native.v (k := 2) 0))
      (Model.Native.v (k := 2) 1))
    hst9 hW9 (by rfl) (by rfl) htele (by exact hty2) (by exact hrL.mono ((hx7.trans hx8).trans hx9)) (by exact hrR) legal9 hholds rfl
  have hW10 := hst9.vworld_mono hW9 hx10
  have hx1_10 := ((((hx15.trans hx6).trans hx7).trans hx8).trans hx9).trans hx10
  obtain ⟨G11, hst11, hx11, hn11, hCong⟩ :=
    congruence_closedCheckP hst10 hW10 (cfootprint_of_vext hfootOp hx1_10) hkeptOp hheadOp (hrN9.mono hx10)
      (by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal10 hcall
  exact ⟨G11, hst11, hx1_10.trans hx11,
    by rw [hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1],
    ⟨hB, hStep, hCong⟩⟩

/-- Twin `Verifier.shift_right` yields `ShrSchC P hOp hDiv`. Consumes 7 hole IDs. -/
theorem verifier_shift_right_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op div : U32} {hOp hDiv : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hfootDiv : CFootprint (maskedNatFree v S_drop) g K₀ div) (hkeptDiv : S_drop div = false)
    (hheadOp : DenotesHead L op 0 hOp) (hheadDiv : DenotesHead L div 0 hDiv)
    (hnext : v.next.val + 7 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.shift_right v op div).eval
      (Twin.Body.Kernel.native.Verifier.shift_right v op div).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 7 ∧ ShrSchC P hOp hDiv := by
  rw [Twin.Body.Kernel.native.Verifier.shift_right.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨o0, v2⟩, _, hbase, legal2, hcall⟩ := body_bind_legal legal1 hcall
  cases o0 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨G2, hst2, hx2, hn2, hB⟩ :=
    verifier_base_soundP (rhs := none) hst1 hW1 (cfootprint_of_vext hfootOp hx1) hkeptOp hheadOp
      (by rw [hn1]; omega) legal1 hbase
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨⟨px, x⟩, v3⟩, _, hh1, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨⟨⟨py, y⟩, v4⟩, _, hh2, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨⟨sy, v5⟩, _, hsy, legal5, hcall⟩ := body_bind_legal legal4 hcall
  obtain ⟨hst3, hx3, -, -, hn3, hplt, hrX⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst2 ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) legal2 hh1
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨hst4, hx4, -, hpy, hn4, hplt2, hrY⟩ :=
    v_holeP (ps := ([px] : List U32)) (Γ := tele1 P.N) (D := P.N) hst3 ⟨by simp, by simpa using hplt⟩
      (by rw [hn3, hn2, hn1]; omega) legal3 hh2
  have hW4 := hst3.vworld_mono hW3 hx4
  have hrX4 : VRead L v4 S_drop g K₀ ([px, py] : List U32) (tele2 P.N P.N) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX.mono hx4) hpy hplt2
  obtain ⟨hst5, hx5, hn5, hrSY⟩ := v_succP hst4 hW4 hrY legal4 hsy
  have hW5 := hst4.vworld_mono hW4 hx5
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨⟨lhs, v6⟩, _, hl, legal6, hcall⟩ := body_bind_legal legal5 hcall
  obtain ⟨⟨xy, v7⟩, _, hxy, legal7, hcall⟩ := body_bind_legal legal6 hcall
  obtain ⟨⟨two, v8⟩, _, hlit, legal8, hcall⟩ := body_bind_legal legal7 hcall
  obtain ⟨⟨rhs, v9⟩, _, hr, legal9, hcall⟩ := body_bind_legal legal8 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o1, v10⟩, _, hholds, legal10, hcall⟩ := body_bind_legal legal9 hcall
  cases o1 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨⟨o2, v11⟩, _, hcong, legal11, hcall⟩ := body_bind_legal legal10 hcall
  cases o2 with
  | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some _ =>
  obtain ⟨hst6, hx6, hn6, hrL⟩ :=
    v_app2P hst5 (cfootprint_of_vext hfootOp hx15) hkeptOp hheadOp (hrX4.mono hx5) hrSY legal5 hl
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨hst7, hx7, hn7, hrXY⟩ :=
    v_app2P hst6 (cfootprint_of_vext hfootOp (hx15.trans hx6)) hkeptOp hheadOp
      (hrX4.mono (hx5.trans hx6)) (hrY.mono (hx5.trans hx6)) legal6 hxy
  have hW7 := hst6.vworld_mono hW6 hx7
  obtain ⟨hst8, hx8, hn8, hrTwo⟩ := v_litP (ps := ([px, py] : List U32)) (Γ := tele2 P.N P.N) hst7 hW7
    ⟨List.nodup_cons.mpr ⟨by simpa [eq_comm] using hpy, List.nodup_singleton _⟩, by
      intro r hrMem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrMem
      rcases hrMem with rfl | rfl
      · exact Nat.lt_of_lt_of_le hplt (hx4.trans ((hx5.trans hx6).trans hx7)).nextLe
      · exact Nat.lt_of_lt_of_le hplt2 ((hx5.trans hx6).trans hx7).nextLe⟩ legal7 hlit
  have hW8 := hst7.vworld_mono hW7 hx8
  obtain ⟨hst9, hx9, hn9, hrR⟩ :=
    v_app2P hst8 (cfootprint_of_vext hfootDiv (((hx15.trans hx6).trans hx7).trans hx8)) hkeptDiv hheadDiv
      (hrXY.mono hx8) hrTwo legal8 hr
  have hW9 := hst8.vworld_mono hW8 hx9
  have hx49 := (((hx5.trans hx6).trans hx7).trans hx8).trans hx9
  have hx39 := hx4.trans hx49
  have hpx9 : px.val < v9.next.val := Nat.lt_of_lt_of_le hplt hx39.nextLe
  have hpy9 : py.val < v9.next.val := Nat.lt_of_lt_of_le hplt2 hx49.nextLe
  have hrN9 := hrN.mono ((hx2.trans hx3).trans hx39)
  have htele : VTeles L v9 S_drop g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hpx9 hrN9) (by simpa using hpy) hpy9
      (VRead.wk hrN9 (by simp) hpx9)
  have hty2 : VRead L v9 S_drop g K₀ ([px, py] : List U32) (tele2 P.N P.N) nat P.N :=
    VRead.wk (VRead.wk hrN9 (by simp) hpx9) (by simpa using hpy) hpy9
  obtain ⟨G10, hst10, hx10, hn10, hStep⟩ := holds_listCheck (Γ := tele2 P.N P.N) (T := P.N)
    (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := ap₂ (Model.Native.w hDiv) (ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0)
      (Model.Native.v (k := 2) 1)) (P.L 2))
    hst9 hW9 (by rfl) (by rfl) htele (by exact hty2) (by exact hrL.mono ((hx7.trans hx8).trans hx9)) (by exact hrR) legal9 hholds rfl
  have hW10 := hst9.vworld_mono hW9 hx10
  have hx1_10 := ((((hx15.trans hx6).trans hx7).trans hx8).trans hx9).trans hx10
  obtain ⟨G11, hst11, hx11, hn11, hCong⟩ :=
    congruence_closedCheckP hst10 hW10 (cfootprint_of_vext hfootOp hx1_10) hkeptOp hheadOp (hrN9.mono hx10)
      (by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal10 hcong
  have hW11 := hst10.vworld_mono hW10 hx11
  obtain ⟨G12, hst12, hx12, hn12, hDivCong⟩ :=
    congruence_closedCheckP hst11 hW11 (cfootprint_of_vext hfootDiv (hx1_10.trans hx11)) hkeptDiv hheadDiv
      (hrN9.mono (hx10.trans hx11))
      (by rw [hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) legal11 hcall
  exact ⟨G12, hst12, (hx1_10.trans hx11).trans hx12,
    by rw [hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1],
    ⟨hB, hStep, hCong, hDivCong⟩⟩

end Layered.Stateful.Native
