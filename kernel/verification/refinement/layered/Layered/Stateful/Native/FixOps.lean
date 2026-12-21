import Model.ProofParts
import Layered.Stateful.Native.DecideFuel
import Layered.Check.VerifierRowReads
import Layered.Check.VerifierOpFrameP

/-!
# Native Arithmetic Verifier Bridge — `WellFounded.Nat.fix`, `gcd`, and Bitwise Operations

Mechanical Twin builder, operand-reading, and schema-verifier soundness lemmas connecting:
- `native.Fix` / `Twin.Body.Kernel.native.Verifier.{fix_recursion_schemas, fix_measure_schemas,
  fix_logic_schemas, fix_step_schemas, fix_schemas, fix_common, unfolds_to_fix}` to
  `Model.Native.{FixHeads, FixSchC, UnfoldSchC}` (`theory/Model/Native/NatFix.lean`);
- `Twin.Body.Kernel.native.{fix_functional, bitwise_function}` (packed-store `termCell` readers);
- `Twin.Body.Kernel.native.Verifier.{euclid_schemas, gcd, bits_schemas, bits_function_schemas,
  bitwise}` to `Model.Native.{EuclidSchC, BitsHeads, BitsSchC}` (`theory/Model/Native/Ops.lean`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Host Leap.Host.PureRun Leap.Statement
open Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical
open Model.Native

namespace Layered.Stateful.Native

open scoped Model.ProofParts

/-! ### 1. Head-coupling structures (`FixMatch`, `BitsMatch`) and closure lookup -/

/-- Coupling of `native.Fix` handles to `Model.Native.FixHeads L.E` (`sigma`/`mk`/`go` at level
arity `2`, `cases` at `3`, `descent`/`eq` at `1`, remaining 4 heads at `0`), all in `CFootprint`
and retained under `S_drop`. -/
structure FixMatch (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (x : native.Fix) (Xh : FixHeads L.E) : Prop where
  build ::
  footSigma : CFootprint (maskedNatFree v S_drop) g K₀ x.sigma
  keptSigma : S_drop x.sigma = false
  footMk : CFootprint (maskedNatFree v S_drop) g K₀ x.mk
  keptMk : S_drop x.mk = false
  footCases : CFootprint (maskedNatFree v S_drop) g K₀ x.cases
  keptCases : S_drop x.cases = false
  footGo : CFootprint (maskedNatFree v S_drop) g K₀ x.go
  keptGo : S_drop x.go = false
  footEager : CFootprint (maskedNatFree v S_drop) g K₀ x.eager
  keptEager : S_drop x.eager = false
  footDescent : CFootprint (maskedNatFree v S_drop) g K₀ x.descent
  keptDescent : S_drop x.descent = false
  footEq : CFootprint (maskedNatFree v S_drop) g K₀ x.eq
  keptEq : S_drop x.eq = false
  footDecEqNat : CFootprint (maskedNatFree v S_drop) g K₀ x.dec_eq_nat
  keptDecEqNat : S_drop x.dec_eq_nat = false
  footDecEqBool : CFootprint (maskedNatFree v S_drop) g K₀ x.dec_eq_bool
  keptDecEqBool : S_drop x.dec_eq_bool = false
  footBeq : CFootprint (maskedNatFree v S_drop) g K₀ x.beq
  keptBeq : S_drop x.beq = false
  sigma : DenotesHead L x.sigma 2 Xh.sigma
  mk : DenotesHead L x.mk 2 Xh.mk
  cases : DenotesHead L x.cases 3 Xh.cases
  go : DenotesHead L x.go 2 Xh.go
  eager : DenotesHead L x.eager 0 Xh.eager
  descent : DenotesHead L x.descent 1 Xh.descent
  eq : DenotesHead L x.eq 1 Xh.eq
  decEqNat : DenotesHead L x.dec_eq_nat 0 Xh.decEqNat
  decEqBool : DenotesHead L x.dec_eq_bool 0 Xh.decEqBool
  beq : DenotesHead L x.beq 0 Xh.beq

open Layered.Check.VFP (bitwiseProofGet)

private def bitwiseProofArgs (takesM : Bool) (n m h : U32) : Slice U32 :=
  if takesM then (Array.make 3#usize ([n, m, h])).to_slice else (Array.make 2#usize ([n, h])).to_slice

/-- Couple the five level-zero handles in `native.Bits` to `Model.Native.BitsHeads L.E` and the stored
proof shape flag to the argument list. All five handles lie in `CFootprint` and survive `S_drop`. -/
structure BitsMatch (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (b : native.Bits) (Bh : BitsHeads L.E) : Prop where
  footMod : CFootprint (maskedNatFree v S_drop) g K₀ b.modulo
  keptMod : S_drop b.modulo = false
  footDiv : CFootprint (maskedNatFree v S_drop) g K₀ b.div
  keptDiv : S_drop b.div = false
  footAdd : CFootprint (maskedNatFree v S_drop) g K₀ b.add
  keptAdd : S_drop b.add = false
  footDecide : CFootprint (maskedNatFree v S_drop) g K₀ b.decide
  keptDecide : S_drop b.decide = false
  footProof : CFootprint (maskedNatFree v S_drop) g K₀ b.proof
  keptProof : S_drop b.proof = false
  mod : DenotesHead L b.modulo 0 Bh.mod
  div : DenotesHead L b.div 0 Bh.div
  add : DenotesHead L b.add 0 Bh.add
  decide : DenotesHead L b.decide 0 Bh.decide
  proof : DenotesHead L b.proof 0 Bh.proof
  proofShape : Bh.proofTakesM = b.proof_takes_m

theorem FixMatch.of_vext {v w : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {x : native.Fix} {Xh : FixHeads L.E}
    (h : FixMatch v S_drop g K₀ L x Xh) (hext : VExt v w) : FixMatch w S_drop g K₀ L x Xh :=
  .build (cfootprint_of_vext h.footSigma hext) h.keptSigma
    (cfootprint_of_vext h.footMk hext) h.keptMk
    (cfootprint_of_vext h.footCases hext) h.keptCases
    (cfootprint_of_vext h.footGo hext) h.keptGo
    (cfootprint_of_vext h.footEager hext) h.keptEager
    (cfootprint_of_vext h.footDescent hext) h.keptDescent
    (cfootprint_of_vext h.footEq hext) h.keptEq
    (cfootprint_of_vext h.footDecEqNat hext) h.keptDecEqNat
    (cfootprint_of_vext h.footDecEqBool hext) h.keptDecEqBool
    (cfootprint_of_vext h.footBeq hext) h.keptBeq
    h.sigma h.mk h.cases h.go h.eager h.descent h.eq h.decEqNat h.decEqBool h.beq

theorem BitsMatch.of_vext {v w : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {b : native.Bits} {Bh : BitsHeads L.E}
    (h : BitsMatch v S_drop g K₀ L b Bh) (hext : VExt v w) : BitsMatch w S_drop g K₀ L b Bh :=
  ⟨cfootprint_of_vext h.footMod hext, h.keptMod,
   cfootprint_of_vext h.footDiv hext, h.keptDiv,
   cfootprint_of_vext h.footAdd hext, h.keptAdd,
   cfootprint_of_vext h.footDecide hext, h.keptDecide,
   cfootprint_of_vext h.footProof hext, h.keptProof,
   h.mod, h.div, h.add, h.decide, h.proof, h.proofShape⟩

/-- Unpack `native.Verifier.fix v c = ok (some x)` into footprint + retention for all 10 fields
plus the `Nat.beq` closure lookup equation. -/
theorem v_fix_closure {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {c : native.Closure} {x : native.Fix}
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hcall : native.Verifier.fix v c = Result.ok (some x)) :
    (CFootprint (maskedNatFree v S_drop) g K₀ x.sigma ∧ S_drop x.sigma = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ x.mk ∧ S_drop x.mk = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ x.cases ∧ S_drop x.cases = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ x.go ∧ S_drop x.go = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ x.eager ∧ S_drop x.eager = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ x.descent ∧ S_drop x.descent = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ x.eq ∧ S_drop x.eq = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ x.dec_eq_nat ∧ S_drop x.dec_eq_nat = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ x.dec_eq_bool ∧ S_drop x.dec_eq_bool = false) ∧
    (CFootprint (maskedNatFree v S_drop) g K₀ x.beq ∧ S_drop x.beq = false) ∧
    native.Closure.get c (toStr "Nat.beq") = Result.ok (some x.beq) := by
  unfold native.Verifier.fix at hcall
  obtain ⟨o0, h0, hcall⟩ := bind_eq_ok hcall
  cases o0 with | none => cases Result.ok_injective hcall | some v0 =>
  obtain ⟨o1, h1, hcall⟩ := bind_eq_ok hcall
  cases o1 with | none => cases Result.ok_injective hcall | some v1 =>
  obtain ⟨o2, h2, hcall⟩ := bind_eq_ok hcall
  cases o2 with | none => cases Result.ok_injective hcall | some v2 =>
  obtain ⟨o3, h3, hcall⟩ := bind_eq_ok hcall
  cases o3 with | none => cases Result.ok_injective hcall | some v3 =>
  obtain ⟨o4, h4, hcall⟩ := bind_eq_ok hcall
  cases o4 with | none => cases Result.ok_injective hcall | some v4 =>
  obtain ⟨o5, h5, hcall⟩ := bind_eq_ok hcall
  cases o5 with | none => cases Result.ok_injective hcall | some v5 =>
  obtain ⟨o6, h6, hcall⟩ := bind_eq_ok hcall
  cases o6 with | none => cases Result.ok_injective hcall | some v6 =>
  obtain ⟨o7, h7, hcall⟩ := bind_eq_ok hcall
  cases o7 with | none => cases Result.ok_injective hcall | some v7 =>
  obtain ⟨o8, h8, hcall⟩ := bind_eq_ok hcall
  cases o8 with | none => cases Result.ok_injective hcall | some v8 =>
  obtain ⟨o9, h9, hcall⟩ := bind_eq_ok hcall
  cases o9 with | none => cases Result.ok_injective hcall | some v9 =>
  cases Option.some.inj (Result.ok_injective hcall)
  exact ⟨hclos _ _ h0, hclos _ _ h1, hclos _ _ h2, hclos _ _ h3, hclos _ _ h4,
    hclos _ _ h5, hclos _ _ h6, hclos _ _ h7, hclos _ _ h8, hclos _ _ h9, h9⟩

/-! ### 2. `WellFounded.Nat.fix`, Euclid, and Bitwise Twin builders -/

private theorem vread_wk_cast {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {p : U32}
    {D : Expr L.ζ 0 ps.length} {e : U32} {E_e : Expr L.ζ 0 ps.length}
    {E_e' : Expr L.ζ 0 (ps ++ [p]).length}
    (h : VRead L v S_drop g K₀ ps Γ e E_e) (hfresh : p ∉ ps) (hp : p.val < v.next.val)
    (hE : HEq E_e.wk E_e') :
    VRead L v S_drop g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc D) e E_e' := by
  have hEq : (by simpa [List.length_append] using E_e.wk : Expr L.ζ 0 (ps ++ [p]).length) = E_e' :=
    eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ E_e.wk).trans hE)
  exact hEq ▸ VRead.wk (D := D) h hfresh hp

private theorem v_app2sP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f a0 a1 i : U32} {fE e0 e1 : Expr L.ζ 0 ps.length}
    {h : ([a0, a1] : List U32).length = 2#usize.val}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hf : VRead L v S_drop g K₀ ps Γ f fE)
    (h0 : VRead L v S_drop g K₀ ps Γ a0 e0) (h1 : VRead L v S_drop g K₀ ps Γ a1 e1)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f (Array.make 2#usize ([a0, a1]) h).to_slice).eval
      (Twin.Body.Kernel.native.Verifier.app v f (Array.make 2#usize ([a0, a1]) h).to_slice).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.ap fE ([e0, e1])) :=
  v_appP (args := (Array.make 2#usize ([a0, a1]) h).to_slice) (argsE := [e0, e1]) hst hf
    (by simpa [Array.to_slice, Array.make] using List.Forall₂.cons h0 (.cons h1 .nil)) legal hcall

private theorem v_app3sP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f a0 a1 a2 i : U32} {fE e0 e1 e2 : Expr L.ζ 0 ps.length}
    {h : ([a0, a1, a2] : List U32).length = 3#usize.val}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hf : VRead L v S_drop g K₀ ps Γ f fE)
    (h0 : VRead L v S_drop g K₀ ps Γ a0 e0) (h1 : VRead L v S_drop g K₀ ps Γ a1 e1)
    (h2 : VRead L v S_drop g K₀ ps Γ a2 e2)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f (Array.make 3#usize ([a0, a1, a2]) h).to_slice).eval
      (Twin.Body.Kernel.native.Verifier.app v f (Array.make 3#usize ([a0, a1, a2]) h).to_slice).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.ap fE ([e0, e1, e2])) :=
  v_appP (args := (Array.make 3#usize ([a0, a1, a2]) h).to_slice) (argsE := [e0, e1, e2]) hst hf
    (by simpa [Array.to_slice, Array.make] using List.Forall₂.cons h0 (.cons h1 (.cons h2 .nil))) legal hcall

private theorem v_app4sP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f a0 a1 a2 a3 i : U32} {fE e0 e1 e2 e3 : Expr L.ζ 0 ps.length}
    {h : ([a0, a1, a2, a3] : List U32).length = 4#usize.val}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hf : VRead L v S_drop g K₀ ps Γ f fE)
    (h0 : VRead L v S_drop g K₀ ps Γ a0 e0) (h1 : VRead L v S_drop g K₀ ps Γ a1 e1)
    (h2 : VRead L v S_drop g K₀ ps Γ a2 e2) (h3 : VRead L v S_drop g K₀ ps Γ a3 e3)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f (Array.make 4#usize ([a0, a1, a2, a3]) h).to_slice).eval
      (Twin.Body.Kernel.native.Verifier.app v f (Array.make 4#usize ([a0, a1, a2, a3]) h).to_slice).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.ap fE ([e0, e1, e2, e3])) :=
  v_appP (args := (Array.make 4#usize ([a0, a1, a2, a3]) h).to_slice) (argsE := [e0, e1, e2, e3]) hst hf
    (by simpa [Array.to_slice, Array.make] using List.Forall₂.cons h0 (.cons h1 (.cons h2 (.cons h3 .nil)))) legal hcall

private theorem v_app5sP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f a0 a1 a2 a3 a4 i : U32} {fE e0 e1 e2 e3 e4 : Expr L.ζ 0 ps.length}
    {h : ([a0, a1, a2, a3, a4] : List U32).length = 5#usize.val}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hf : VRead L v S_drop g K₀ ps Γ f fE)
    (h0 : VRead L v S_drop g K₀ ps Γ a0 e0) (h1 : VRead L v S_drop g K₀ ps Γ a1 e1)
    (h2 : VRead L v S_drop g K₀ ps Γ a2 e2) (h3 : VRead L v S_drop g K₀ ps Γ a3 e3)
    (h4 : VRead L v S_drop g K₀ ps Γ a4 e4)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f (Array.make 5#usize ([a0, a1, a2, a3, a4]) h).to_slice).eval
      (Twin.Body.Kernel.native.Verifier.app v f (Array.make 5#usize ([a0, a1, a2, a3, a4]) h).to_slice).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.ap fE ([e0, e1, e2, e3, e4])) :=
  v_appP (args := (Array.make 5#usize ([a0, a1, a2, a3, a4]) h).to_slice) (argsE := [e0, e1, e2, e3, e4]) hst hf
    (by simpa [Array.to_slice, Array.make] using List.Forall₂.cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))))) legal hcall

private theorem v_app7sP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f a0 a1 a2 a3 a4 a5 a6 i : U32} {fE e0 e1 e2 e3 e4 e5 e6 : Expr L.ζ 0 ps.length}
    {h : ([a0, a1, a2, a3, a4, a5, a6] : List U32).length = 7#usize.val}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hf : VRead L v S_drop g K₀ ps Γ f fE)
    (h0 : VRead L v S_drop g K₀ ps Γ a0 e0) (h1 : VRead L v S_drop g K₀ ps Γ a1 e1)
    (h2 : VRead L v S_drop g K₀ ps Γ a2 e2) (h3 : VRead L v S_drop g K₀ ps Γ a3 e3)
    (h4 : VRead L v S_drop g K₀ ps Γ a4 e4) (h5 : VRead L v S_drop g K₀ ps Γ a5 e5)
    (h6 : VRead L v S_drop g K₀ ps Γ a6 e6)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f (Array.make 7#usize ([a0, a1, a2, a3, a4, a5, a6]) h).to_slice).eval
      (Twin.Body.Kernel.native.Verifier.app v f (Array.make 7#usize ([a0, a1, a2, a3, a4, a5, a6]) h).to_slice).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.ap fE ([e0, e1, e2, e3, e4, e5, e6])) :=
  v_appP (args := (Array.make 7#usize ([a0, a1, a2, a3, a4, a5, a6]) h).to_slice) (argsE := [e0, e1, e2, e3, e4, e5, e6]) hst hf
    (by simpa [Array.to_slice, Array.make] using List.Forall₂.cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 .nil))))))) legal hcall

private theorem model_w_eq_subst {ζ : Sigs} {n : Nat} (e : Expr ζ 0 0) :
    Model.Native.w (n := n) e = e.subst (fun v => v.elim0) := by
  rw [Model.Native.w, Expr.wkClosed_eq_rename, ← Expr.subst_vars]
  congr 1; funext v; exact v.elim0

private theorem model_w_w {ζ : Sigs} {n : Nat} (e : Expr ζ 0 0) :
    Model.Native.w (n := n) (Model.Native.w (n := 0) e) = Model.Native.w (n := n) e := by
  simp only [Model.Native.w, Expr.wkClosed_eq_rename, Expr.rename_rename]
  exact congrArg (Expr.rename · e) (funext (fun v => v.elim0))

private theorem expr_wk_eq_subst {ζ : Sigs} {n : Nat} (e : Expr ζ 0 n) :
    e.wk = e.subst (fun i : Fin n => Expr.var i.castSucc) := by
  rw [Expr.wk, Expr.wkFrom, ← Expr.subst_vars]
  congr 1; funext i; simp [Ren.wkFrom]

private abbrev ctxSnoc {ζ : Sigs} {ps : List U32} (Γ : Metalean.Ctx ζ 0 0 ps.length)
    (p : U32) (D : Expr ζ 0 ps.length) : Metalean.Ctx ζ 0 0 (ps ++ [p]).length :=
  by simpa [List.length_append] using Γ.snoc D

private abbrev exprSnoc {ζ : Sigs} {ps : List U32} (p : U32) (e : Expr ζ 0 (ps.length + 1)) :
    Expr ζ 0 (ps ++ [p]).length :=
  by simpa [List.length_append] using e

private theorem ctxSnoc_heq {ζ : Sigs} {ps : List U32} {p : U32}
    {Γ : Metalean.Ctx ζ 0 0 ps.length} {D : Expr ζ 0 ps.length} :
    HEq (ctxSnoc Γ p D) (Γ.snoc D) := by
  simp [ctxSnoc, eq_mpr_eq_cast]

private theorem ctx_snoc_heq {ζ : Sigs} {n m : Nat} (h : n = m)
    {Γ₁ : Metalean.Ctx ζ 0 0 n} {Γ₂ : Metalean.Ctx ζ 0 0 m}
    {D₁ : Expr ζ 0 n} {D₂ : Expr ζ 0 m}
    (hΓ : HEq Γ₁ Γ₂) (hD : HEq D₁ D₂) : HEq (Γ₁.snoc D₁) (Γ₂.snoc D₂) := by
  subst h; obtain rfl := eq_of_heq hΓ; obtain rfl := eq_of_heq hD; rfl

private theorem exprSnoc_heq {ζ : Sigs} {ps : List U32} {p : U32} (e : Expr ζ 0 (ps.length + 1)) :
    HEq (exprSnoc p e) e := by
  simp [exprSnoc, eq_mpr_eq_cast]

private theorem expr_wk_heq {ζ : Sigs} {n m : Nat} (h : n = m)
    {e₁ : Expr ζ 0 n} {e₂ : Expr ζ 0 m} (he : HEq e₁ e₂) : HEq e₁.wk e₂.wk := by
  subst h; obtain rfl := eq_of_heq he; rfl

private theorem VRead.cast_expr {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {e : U32} {E₁ E₂ : Expr L.ζ 0 ps.length}
    (h : VRead L v S_drop g K₀ ps Γ e E₁) (heq : E₁ = E₂) : VRead L v S_drop g K₀ ps Γ e E₂ :=
  heq ▸ h

private theorem VRead.wkExpr {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {p e : U32}
    {D : Expr L.ζ 0 ps.length} {E_e : Expr L.ζ 0 ps.length}
    (h : VRead L v S_drop g K₀ ps Γ e E_e) (hfresh : p ∉ ps) (hp : p.val < v.next.val)
    (Γ' : Metalean.Ctx L.ζ 0 0 (ps ++ [p]).length)
    {E' : Expr L.ζ 0 (ps ++ [p]).length}
    (hΓ : HEq Γ' (Γ.snoc D) := by rfl)
    (heq : HEq E_e.wk E') :
    VRead L v S_drop g K₀ (ps ++ [p]) Γ' e E' := by
  have hwk := VRead.wk (D := D) h hfresh hp
  have hEqΓ : (by simpa [List.length_append] using Γ.snoc D :
      Metalean.Ctx L.ζ 0 0 (ps ++ [p]).length) = Γ' :=
    eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ (Γ.snoc D)).trans hΓ.symm)
  have hEqE : (by simpa [List.length_append] using E_e.wk :
      Expr L.ζ 0 (ps ++ [p]).length) = E' :=
    eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ E_e.wk).trans heq)
  simpa [hEqΓ, hEqE] using hwk

private theorem VRead.wkClosedEq {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {e : U32} {e0 : Expr L.ζ 0 0}
    (h : VRead L v S_drop g K₀ List.nil .nil e e0)
    {ps : List U32} {n : Nat} (Γ : Metalean.Ctx L.ζ 0 0 n)
    {e1 : Expr L.ζ 0 n}
    (hnd : ps.Nodup) (hlt : ∀ p ∈ ps, p.val < v.next.val)
    (hlen : n = ps.length := by rfl)
    (heq : Model.Native.w (n := n) e0 = e1 := by
      first | exact model_w_w _ | (rw [model_w_eq_subst]; simp)) :
    VRead L v S_drop g K₀ ps (hlen ▸ Γ) e (hlen ▸ e1) := by
  subst hlen; rw [← heq]; exact h.wkClosed Γ hnd hlt

private theorem vteles_snoc_inv_aux {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {xs ctx : List (U32 × U32)} {p dom : U32}
    {Γ' : Metalean.Ctx L.ζ 0 0 xs.length} {Γ : Metalean.Ctx L.ζ 0 0 ctx.length} {D : Expr L.ζ 0 ctx.length}
    (h : VTeles L v S_drop g K₀ xs Γ') (hxs : xs = ctx ++ [(p, dom)]) (hG : HEq Γ' (Γ.snoc D)) :
    VTeles L v S_drop g K₀ ctx Γ ∧ p ∉ ctx.map Prod.fst ∧ p.val < v.next.val ∧
      VRead L v S_drop g K₀ (ctx.map Prod.fst) (by simpa using Γ) dom (by simpa using D) := by
  cases h with
  | nil => simp at hxs
  | @snoc ctx0 Γ0 p0 dom0 D0 h0 hf0 hl0 hd0 =>
    have h1 := List.append_inj_left' hxs rfl
    have h2 := List.append_inj_right' hxs rfl
    cases h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj h2).1
    have hEq : Γ0.snoc D0 = Γ.snoc D := eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ (Γ0.snoc D0)).symm.trans hG)
    cases hEq
    exact ⟨h0, hf0, hl0, hd0⟩

private theorem vteles_snoc_inv {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {ctx : List (U32 × U32)} {p dom : U32}
    {Γ : Metalean.Ctx L.ζ 0 0 ctx.length} {D : Expr L.ζ 0 ctx.length}
    (h : VTeles L v S_drop g K₀ (ctx ++ [(p, dom)]) (by simpa [List.length_append] using Γ.snoc D)) :
    VTeles L v S_drop g K₀ ctx Γ ∧ p ∉ ctx.map Prod.fst ∧ p.val < v.next.val ∧
      VRead L v S_drop g K₀ (ctx.map Prod.fst) (by simpa using Γ) dom (by simpa using D) :=
  vteles_snoc_inv_aux h rfl (by simp [eq_mpr_eq_cast])

theorem v_familyP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.family v).eval
      (Twin.Body.Kernel.native.Verifier.family v).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (FixHeads.family P) := by
  rw [Twin.Body.Kernel.native.Verifier.family.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP hst hW hps legal hnat
  obtain ⟨hst2, hx2, hn2, hrK⟩ := v_konstP hst1 hrN hrN l1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hrK⟩

theorem v_sigP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.sig v x).eval
      (Twin.Body.Kernel.native.Verifier.sig v x).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Xh.sig P) := by
  rw [Twin.Body.Kernel.native.Verifier.sig.eq_body] at hcall
  obtain ⟨⟨cs, v1⟩, _, hcs, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨nat, v2⟩, _, hnat, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨fam, v3⟩, _, hfam, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨hst1, hx1, hn1, hrS⟩ := v_c1P (k := 2#usize) hst hW hps hX.footSigma hX.keptSigma hX.sigma legal hcs
  have hps1 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v1.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx1.nextLe⟩
  obtain ⟨hst2, hx2, hn2, hrN⟩ := v_natP hst1 (hst.vworld_mono hW hx1) hps1 l1 hnat
  have hx12 := hx1.trans hx2
  have hps2 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v2.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx12.nextLe⟩
  obtain ⟨hst3, hx3, hn3, hrF⟩ := v_familyP hst2 (hst.vworld_mono hW hx12) hps2 l2 hfam
  obtain ⟨hst4, hx4, hn4, hrA⟩ := v_app2sP hst3 (hrS.mono (hx2.trans hx3)) (hrN.mono hx3) hrF l3 hcall
  exact ⟨hst4, (hx12.trans hx3).trans hx4, by rw [hn4, hn3, hn2, hn1], hrA⟩

theorem v_pairP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {m n i : U32} {mE nE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh)
    (hm : VRead L v S_drop g K₀ ps Γ m mE) (hn : VRead L v S_drop g K₀ ps Γ n nE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.pair v x m n).eval
      (Twin.Body.Kernel.native.Verifier.pair v x m n).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Xh.pair P mE nE) := by
  rw [Twin.Body.Kernel.native.Verifier.pair.eq_body] at hcall
  obtain ⟨⟨mk, v1⟩, _, hmk, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨nat, v2⟩, _, hnat, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨fam, v3⟩, _, hfam, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  have hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val := ⟨hm.1, hm.2.1⟩
  obtain ⟨hst1, hx1, hn1, hrMk⟩ := v_c1P (k := 2#usize) hst hW hps hX.footMk hX.keptMk hX.mk legal hmk
  have hps1 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v1.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx1.nextLe⟩
  obtain ⟨hst2, hx2, hn2, hrN⟩ := v_natP hst1 (hst.vworld_mono hW hx1) hps1 l1 hnat
  have hx12 := hx1.trans hx2
  have hps2 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v2.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx12.nextLe⟩
  obtain ⟨hst3, hx3, hn3, hrF⟩ := v_familyP hst2 (hst.vworld_mono hW hx12) hps2 l2 hfam
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrA⟩ := v_app4sP hst3 (hrMk.mono (hx2.trans hx3))
    (hrN.mono hx3) hrF (hm.mono hx13) (hn.mono hx13) l3 hcall
  exact ⟨hst4, hx13.trans hx4, by rw [hn4, hn3, hn2, hn1], hrA⟩

start_proof v_measureP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.measure v x).eval
      (Twin.Body.Kernel.native.Verifier.measure v x).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.measure P) := by
  rw [Twin.Body.Kernel.native.Verifier.measure.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨cases, v3⟩, _, hcases, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨fam, v4⟩, _, hfam, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨motive, v5⟩, _, hmot, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨⟨psH, s⟩, v6⟩, _, hh1, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨⟨pmH, m⟩, v7⟩, _, hh2, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨second, v8⟩, _, hsec, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨first, v9⟩, _, hfir, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨body, v10⟩, _, hbody, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrSig⟩ := v_sigP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) (hX.of_vext hx1) ⟨List.nodup_nil, by simp⟩ l1 hsig
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrCases⟩ := v_c1P (ps := List.nil) (Γ := .nil) (k := 3#usize) hst2 (hst.vworld_mono hW hx12) ⟨List.nodup_nil, by simp⟩
    (cfootprint_of_vext hX.footCases hx12) hX.keptCases hX.cases l2 hcases
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrFam⟩ := v_familyP (ps := List.nil) (Γ := .nil) hst3 (hst.vworld_mono hW hx13) ⟨List.nodup_nil, by simp⟩ l3 hfam
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrMot⟩ := v_konstP hst4 (hrSig.mono (hx3.trans hx4)) (hrN.mono ((hx2.trans hx3).trans hx4)) l4 hmot
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, -, hf1, hn6, hl1, hrS⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Xh.sig P)
      hst5 ⟨List.nodup_nil, by simp⟩ (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hh1
  obtain ⟨hst7, hx7, -, hf2, hn7, hl2, hrM⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [psH]) (Γ := tele1 (Xh.sig P)) (D := P.N)
      hst6 ⟨by simp, by simpa using hl1⟩ (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hh2
  have hx17 := (hx15.trans hx6).trans hx7
  have hlt1_7 : psH.val < v7.next.val := Nat.lt_of_lt_of_le hl1 hx7.nextLe
  have hnd2 : ([psH, pmH] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  have hrN1_7 : VRead L v7 S_drop g K₀ ([psH]) (tele1 (Xh.sig P)) nat P.N :=
    (hrN.mono ((((hx2.trans hx3).trans hx4).trans hx5).trans (hx6.trans hx7))).wkClosedEq (tele1 (Xh.sig P))
      (List.nodup_singleton _) (by simpa using hlt1_7)
  revert hl2 hps hcall l7 hsec l8 hfir l9 hbody l10 hn1 hrN hx2 hn2 hrSig hx3 hn3 hrCases hx4 hn4 hrFam hx5
    hn5 hrMot hx6 hf1 hn6 hl1 hrS hst7 hx7 hf2 hn7 hrM hx17 hnd2 hrN1_7

finish_proof v_measureP_parts := by
  have hrN2_7 : VRead L v7 S_drop g K₀ ([psH, pmH]) (tele2 (Xh.sig P) P.N) nat P.N :=
    (hrN.mono ((((hx2.trans hx3).trans hx4).trans hx5).trans (hx6.trans hx7))).wkClosedEq (tele2 (Xh.sig P) P.N)
      hnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  obtain ⟨hst8, hx8, hn8, hrSec⟩ := v_konstP hst7 hrN2_7 hrM l7 hsec
  obtain ⟨hst9, hx9, hn9, hrFir⟩ := v_lamP hst8 hf2 (hrN1_7.mono hx8) (by exact hrSec) l8 hfir
  have hx69 := (hx7.trans hx8).trans hx9
  have hlt1_9 : psH.val < v9.next.val := Nat.lt_of_lt_of_le hl1 hx69.nextLe
  have hrCases1_9 : VRead L v9 S_drop g K₀ ([psH]) (tele1 (Xh.sig P)) cases (Model.Native.w Xh.cases) :=
    (hrCases.mono (((hx4.trans hx5).trans hx6).trans hx69)).wkClosed (ps := [psH]) (tele1 (Xh.sig P)) (List.nodup_singleton _) (by simpa using hlt1_9)
  have hrN1_9 : VRead L v9 S_drop g K₀ ([psH]) (tele1 (Xh.sig P)) nat P.N := hrN1_7.mono (hx8.trans hx9)
  have hrFam1_9 : VRead L v9 S_drop g K₀ ([psH]) (tele1 (Xh.sig P)) fam (FixHeads.family P) :=
    (hrFam.mono ((hx5.trans hx6).trans hx69)).wkClosedEq (tele1 (Xh.sig P)) (List.nodup_singleton _) (by simpa using hlt1_9)
  have hrMot1_9 : VRead L v9 S_drop g K₀ ([psH]) (tele1 (Xh.sig P)) motive (konst (Xh.sig P) P.N) :=
    (hrMot.mono (hx6.trans hx69)).wkClosedEq (tele1 (Xh.sig P)) (List.nodup_singleton _) (by simpa using hlt1_9)
      (heq := by rw [model_w_eq_subst, konst_subst, FixHeads.sig_subst]; exact congrArg (konst _) (w_subst P.nat _))
  obtain ⟨hst10, hx10, hn10, hrBody⟩ := v_app5sP hst9 hrCases1_9 hrN1_9 hrFam1_9 hrMot1_9 (hrS.mono hx69) hrFir l9 hbody
  obtain ⟨hst11, hx11, hn11, hrLam⟩ := v_lamP hst10 hf1
    (hrSig.mono ((((hx3.trans hx4).trans hx5).trans hx6).trans (hx69.trans hx10))) (by exact hrBody) l10 hcall
  have hxAll := ((hx17.trans (hx8.trans hx9)).trans hx10).trans hx11
  have hrLam0 : VRead L w S_drop g K₀ List.nil .nil i (Xh.measure P) := hrLam
  have hrClosed : VRead L w S_drop g K₀ ps Γ i (Xh.measure P) :=
    hrLam0.wkClosedEq Γ hps.1 (fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hxAll.nextLe)
  exact ⟨hst11, hxAll, by rw [hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hrClosed⟩

/-- Twin `Verifier.measure`: builds `fun s => PSigma.casesOn s fun m _ => m`. Consumes 2 holes. -/
theorem v_measureP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.measure v x).eval
      (Twin.Body.Kernel.native.Verifier.measure v x).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.measure P) :=
  v_measureP_parts hst hW hX hps hnext legal hcall

theorem v_muP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {s i : U32} {sE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh)
    (hs : VRead L v S_drop g K₀ ps Γ s sE)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.mu v x s).eval
      (Twin.Body.Kernel.native.Verifier.mu v x s).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.mu P sE) := by
  rw [Twin.Body.Kernel.native.Verifier.mu.eq_body] at hcall
  obtain ⟨⟨m, v1⟩, _, hm, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨hst1, hx1, hn1, hrM⟩ := v_measureP hst hW hX ⟨hs.1, hs.2.1⟩ hnext legal hm
  obtain ⟨hst2, hx2, hn2, hrA⟩ := v_app1P hst1 hrM (hs.mono hx1) l1 hcall
  exact ⟨hst2, hx1.trans hx2, by rw [hn2, hn1], hrA⟩

/-- Twin `Verifier.rec_ty`: builds `(y : sig) → μ y < μ s → Nat`. Consumes 5 holes. -/
theorem v_rec_tyP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {s i : U32} {sE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hs : VRead L v S_drop g K₀ ps Γ s sE)
    (hnext : v.next.val + 5 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.rec_ty v x f s).eval
      (Twin.Body.Kernel.native.Verifier.rec_ty v x f s).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 5 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.recTy P Fh sE) := by
  rw [Twin.Body.Kernel.native.Verifier.rec_ty.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨py, y⟩, v3⟩, _, hh, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨my, v4⟩, _, hmy, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨ms, v5⟩, _, hms, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨lt, v6⟩, _, hlt, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨body, v7⟩, _, harr, l7, hcall⟩ := body_bind_legal l6 hcall
  have hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val := ⟨hs.1, hs.2.1⟩
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP hst hW hps legal hnat
  have hps1 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v1.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx1.nextLe⟩
  obtain ⟨hst2, hx2, hn2, hrSig⟩ := v_sigP hst1 (hst.vworld_mono hW hx1) (hX.of_vext hx1) hps1 l1 hsig
  have hx12 := hx1.trans hx2
  have hps2 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v2.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx12.nextLe⟩
  let Γ1 : Metalean.Ctx L.ζ 0 0 (ps ++ [py]).length := by simpa [List.length_append] using Γ.snoc (Xh.sig P)
  obtain ⟨hst3, hx3, -, hf1, hn3, hl1, hrY⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := ps) (Γ := Γ) (D := Xh.sig P)
      hst2 hps2 (by rw [hn2, hn1]; omega) l2 hh
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrMy⟩ := v_muP hst3 (hst.vworld_mono hW hx13) (hX.of_vext hx13) hrY (by rw [hn3, hn2, hn1]; omega) l3 hmy
  have hx14 := hx13.trans hx4
  have hl1_4 : py.val < v4.next.val := Nat.lt_of_lt_of_le hl1 hx4.nextLe
  have hrS4 : VRead L v4 S_drop g K₀ (ps ++ [py]) Γ1 s (by simpa [List.length_append] using sE.wk) :=
    VRead.wk (D := Xh.sig P) (hs.mono hx14) hf1 hl1_4
  obtain ⟨hst5, hx5, hn5, hrMs⟩ := v_muP hst4 (hst.vworld_mono hW hx14) (hX.of_vext hx14) hrS4 (by rw [hn4, hn3, hn2, hn1]; omega) l4 hms
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrLt⟩ := v_ltP hst5 (hst.vworld_mono hW hx15) (hF.of_vext hx15) (hrMy.mono hx5) hrMs l5 hlt
  have hx16 := hx15.trans hx6
  have hl1_6 : py.val < v6.next.val := Nat.lt_of_lt_of_le hl1_4 (hx5.trans hx6).nextLe
  have hrN6 : VRead L v6 S_drop g K₀ (ps ++ [py]) Γ1 nat P.N :=
    vread_wk_cast (D := Xh.sig P) (hrN.mono ((((hx2.trans hx3).trans hx4).trans hx5).trans hx6)) hf1 hl1_6 (by
      have h1 : ∀ {m : Nat} (hm : ps.length + 1 = m), HEq (P.N : Expr L.ζ 0 (ps.length + 1)) (P.N : Expr L.ζ 0 m) := fun hm => by subst hm; rfl
      have hwk : (P.N : Expr L.ζ 0 ps.length).wk = (P.N : Expr L.ζ 0 (ps.length + 1)) := by
        rw [expr_wk_eq_subst]; simp
      rw [hwk]; exact h1 (by simp))
  obtain ⟨hst7, hx7, hn7, hrArr⟩ := v_arrowP hst6 hrLt hrN6 l6 harr
  have hrArr' : VRead L v7 S_drop g K₀ (ps ++ [py]) Γ1 body
      (by simpa [List.length_append] using arrow (Fh.ltApp P (Xh.mu P (.var (Fin.last ps.length))) (Xh.mu P sE.wk)) P.N) := by
    have h1 : ∀ {m : Nat} (hm : ps.length + 1 = m) (e1 e2 : Expr L.ζ 0 m),
        HEq e1 (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1)) → HEq e2 sE.wk →
        HEq (arrow (Fh.ltApp P (Xh.mu P e1) (Xh.mu P e2)) P.N)
          (arrow (Fh.ltApp P (Xh.mu P (.var (Fin.last ps.length))) (Xh.mu P sE.wk)) P.N) := by
      intro m hm e1 e2 h1 h2; subst hm; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; rfl
    refine hrArr.cast_expr (eq_of_heq ((h1 (by simp) _ _ ?_ ?_).trans (by simp [eq_mpr_eq_cast])))
    · simp [eq_mpr_eq_cast]
    · simp [eq_mpr_eq_cast]
  obtain ⟨hst8, hx8, hn8, hrPi⟩ := v_piP hst7 hf1
    (hrSig.mono ((((hx3.trans hx4).trans hx5).trans hx6).trans hx7)) hrArr' l7 hcall
  exact ⟨hst8, (hx16.trans hx7).trans hx8, by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hrPi⟩

/-- Twin `Verifier.fun_ty`: builds `(s : sig) → recTy s → Nat`. Consumes 6 holes. -/
theorem v_fun_tyP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fun_ty v x f).eval
      (Twin.Body.Kernel.native.Verifier.fun_ty v x f).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 6 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.funTy P Fh) := by
  rw [Twin.Body.Kernel.native.Verifier.fun_ty.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨psH, s⟩, v3⟩, _, hh, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨rt, v4⟩, _, hrt, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨body, v5⟩, _, harr, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrSig⟩ := v_sigP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) (hX.of_vext hx1) ⟨List.nodup_nil, by simp⟩ l1 hsig
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, -, hf1, hn3, hl1, hrS⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Xh.sig P)
      hst2 ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) l2 hh
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrRt⟩ := v_rec_tyP hst3 (hst.vworld_mono hW hx13) (hX.of_vext hx13) (hF.of_vext hx13)
    hrS (by rw [hn3, hn2, hn1]; omega) l3 hrt
  have hl1_4 : psH.val < v4.next.val := Nat.lt_of_lt_of_le hl1 hx4.nextLe
  have hrN4 : VRead L v4 S_drop g K₀ ([psH]) (tele1 (Xh.sig P)) nat P.N :=
    (hrN.mono ((hx2.trans hx3).trans hx4)).wkClosedEq (tele1 (Xh.sig P)) (List.nodup_singleton _) (by simpa using hl1_4)
  obtain ⟨hst5, hx5, hn5, hrArr⟩ := v_arrowP hst4 hrRt hrN4 l4 harr
  obtain ⟨hst6, hx6, hn6, hrPi⟩ := v_piP hst5 hf1 (hrSig.mono ((hx3.trans hx4).trans hx5)) (by exact hrArr) l5 hcall
  have hxAll := ((hx13.trans hx4).trans hx5).trans hx6
  have hrPi0 : VRead L w S_drop g K₀ List.nil .nil i (Xh.funTy P Fh) := hrPi
  have hrClosed : VRead L w S_drop g K₀ ps Γ i (Xh.funTy P Fh) :=
    hrPi0.wkClosedEq Γ hps.1 (fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hxAll.nextLe)
  exact ⟨hst6, hxAll, by rw [hn6, hn5, hn4, hn3, hn2, hn1], hrClosed⟩

theorem v_eagerP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {x : native.Fix} {Xh : FixHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {e i : U32} {eE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hX : FixMatch v S_drop g K₀ L x Xh)
    (he : VRead L v S_drop g K₀ ps Γ e eE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.eager v x e).eval
      (Twin.Body.Kernel.native.Verifier.eager v x e).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Xh.eagerApp eE) := by
  rw [Twin.Body.Kernel.native.Verifier.eager.eq_body] at hcall
  obtain ⟨⟨ce, v1⟩, _, hce, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨hst1, hx1, hn1, hrC⟩ := v_cP hst ⟨he.1, he.2.1⟩ hX.footEager hX.keptEager hX.eager legal hce
  obtain ⟨hst2, hx2, hn2, hrA⟩ := v_app1P hst1 hrC (he.mono hx1) l1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hrA⟩

theorem v_startP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {m i : U32} {mE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hm : VRead L v S_drop g K₀ ps Γ m mE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.start v x f m).eval
      (Twin.Body.Kernel.native.Verifier.start v x f m).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Xh.start P Fh mE) := by
  rw [Twin.Body.Kernel.native.Verifier.start.eq_body] at hcall
  obtain ⟨⟨sm, v1⟩, _, hsm, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨e, v2⟩, _, he, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨hst1, hx1, hn1, hrSM⟩ := v_succP hst hW hm legal hsm
  obtain ⟨hst2, hx2, hn2, hrE⟩ := v_eagerP hst1 (hX.of_vext hx1) hrSM l1 he
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrLt⟩ := v_ltP hst2 (hst.vworld_mono hW hx12) (hF.of_vext hx12) (hm.mono hx12) hrE l2 hcall
  exact ⟨hst3, hx12.trans hx3, by rw [hn3, hn2, hn1], hrLt⟩

theorem v_eq_natP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {a b i : U32} {aE bE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh)
    (ha : VRead L v S_drop g K₀ ps Γ a aE) (hb : VRead L v S_drop g K₀ ps Γ b bE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.eq_nat v x a b).eval
      (Twin.Body.Kernel.native.Verifier.eq_nat v x a b).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Xh.eqNat P aE bE) := by
  rw [Twin.Body.Kernel.native.Verifier.eq_nat.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP hst hW ⟨ha.1, ha.2.1⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrEq⟩ := v_eqP hst1 (hst.vworld_mono hW hx1)
    (cfootprint_of_vext hX.footEq hx1) hX.keptEq hX.eq hrN (ha.mono hx1) (hb.mono hx1) l1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hrEq⟩

theorem v_if_trueP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {t a b i : U32} {tE aE bE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L l Lh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (ht : VRead L v S_drop g K₀ ps Γ t tE) (ha : VRead L v S_drop g K₀ ps Γ a aE)
    (hb : VRead L v S_drop g K₀ ps Γ b bE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.if_true v l x t a b).eval
      (Twin.Body.Kernel.native.Verifier.if_true v l x t a b).entry q = .ok ((some i, w), rest)) :
    ∃ B, Bl = some B ∧ VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (Xh.ifTrue P B Lh tE aE bE) := by
  rw [Twin.Body.Kernel.native.Verifier.if_true.eq_body] at hcall
  obtain ⟨o0, hbt, hcall⟩ := body_bind_lift_ok hcall
  cases o0 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some bty =>
  obtain ⟨B, ff, tt, hBl, -, hBM⟩ := v_bool_type hW hbt
  subst hBl
  obtain ⟨⟨bt, v1⟩, _, hbc, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨o1, v2⟩, _, hbl, l2, hcall⟩ := body_bind_legal l1 hcall
  cases o1 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some tr =>
  obtain ⟨⟨p, v3⟩, _, hp, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨d, v4⟩, _, hd, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨res, v5⟩, _, hcd, _, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨hRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  cases Option.some.inj hRes
  obtain ⟨hst1, hx1, hn1, hrBt⟩ := v_cP hst ⟨ht.1, ht.2.1⟩ hBM.footBool hBM.keptBool hBM.bool legal hbc
  have hps1 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v1.next.val := ⟨ht.1, fun p hp => Nat.lt_of_lt_of_le (ht.2.1 p hp) hx1.nextLe⟩
  obtain ⟨B', hB', hst2, hx2, hn2, hrTr⟩ := v_bool_litP hst1 (hst.vworld_mono hW hx1) hps1 l1 hbl
  cases Option.some.inj hB'
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrP⟩ := v_eqP hst2 (hst.vworld_mono hW hx12)
    (cfootprint_of_vext hX.footEq hx12) hX.keptEq hX.eq (hrBt.mono hx2) (ht.mono hx12) hrTr l2 hp
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrD⟩ := v_app2P hst3 (cfootprint_of_vext hX.footDecEqBool hx13) hX.keptDecEqBool hX.decEqBool
    (ht.mono hx13) (hrTr.mono hx3) l3 hd
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrCd⟩ := v_cditeP hst4 (hst.vworld_mono hW hx14) (hL.of_vext hx14)
    (hrP.mono hx4) hrD (ha.mono hx14) (hb.mono hx14) l4 hcd
  exact ⟨B, rfl, hst5, hx14.trans hx5, by rw [hn5, hn4, hn3, hn2, hn1], hrCd⟩

/-- Twin `Verifier.fix_go`. Consumes 2 holes. -/
theorem v_fix_goP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv fuel s h i : U32} {gE fuE sE hE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE) (hfu : VRead L v S_drop g K₀ ps Γ fuel fuE)
    (hs : VRead L v S_drop g K₀ ps Γ s sE) (hh : VRead L v S_drop g K₀ ps Γ h hE)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_go v x gv fuel s h).eval
      (Twin.Body.Kernel.native.Verifier.fix_go v x gv fuel s h).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.fixGo P gE fuE sE hE) := by
  rw [Twin.Body.Kernel.native.Verifier.fix_go.eq_body] at hcall
  obtain ⟨⟨go, v1⟩, _, hgo, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨nat, v3⟩, _, hnat, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨motive, v4⟩, _, hmot, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨meas, v5⟩, _, hmeas, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  have hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val := ⟨hg.1, hg.2.1⟩
  obtain ⟨hst1, hx1, hn1, hrGo⟩ := v_c1P (k := 2#usize) hst hW hps hX.footGo hX.keptGo hX.go legal hgo
  have hps1 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v1.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx1.nextLe⟩
  obtain ⟨hst2, hx2, hn2, hrSig⟩ := v_sigP hst1 (hst.vworld_mono hW hx1) (hX.of_vext hx1) hps1 l1 hsig
  have hx12 := hx1.trans hx2
  have hps2 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v2.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx12.nextLe⟩
  obtain ⟨hst3, hx3, hn3, hrN⟩ := v_natP hst2 (hst.vworld_mono hW hx12) hps2 l2 hnat
  obtain ⟨hst4, hx4, hn4, hrMot⟩ := v_konstP hst3 (hrSig.mono hx3) hrN l3 hmot
  have hx14 := (hx12.trans hx3).trans hx4
  have hps4 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v4.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx14.nextLe⟩
  obtain ⟨hst5, hx5, hn5, hrMeas⟩ := v_measureP hst4 (hst.vworld_mono hW hx14) (hX.of_vext hx14) hps4
    (by rw [hn4, hn3, hn2, hn1]; omega) l4 hmeas
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrA⟩ := v_app7sP hst5 (hrGo.mono ((((hx2.trans hx3).trans hx4).trans hx5)))
    (hrSig.mono ((hx3.trans hx4).trans hx5)) (hrMot.mono hx5) hrMeas
    (hg.mono hx15) (hfu.mono hx15) (hs.mono hx15) (hh.mono hx15) l5 hcall
  exact ⟨hst6, hx15.trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1], hrA⟩

/-- Twin `Verifier.descent`. Consumes 2 holes. -/
theorem v_descentP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {k s hs y hy i : U32} {kE sE hsE yE hyE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh)
    (hk : VRead L v S_drop g K₀ ps Γ k kE) (hsR : VRead L v S_drop g K₀ ps Γ s sE)
    (hhs : VRead L v S_drop g K₀ ps Γ hs hsE) (hyR : VRead L v S_drop g K₀ ps Γ y yE)
    (hhy : VRead L v S_drop g K₀ ps Γ hy hyE)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.descent v x (Array.make 5#usize ([k, s, hs, y, hy]))).eval
      (Twin.Body.Kernel.native.Verifier.descent v x (Array.make 5#usize ([k, s, hs, y, hy]))).entry q =
      .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧
      VRead L w S_drop g K₀ ps Γ i (Xh.descentApp P kE sE hsE yE hyE) := by
  rw [Twin.Body.Kernel.native.Verifier.descent.eq_body] at hcall
  obtain ⟨⟨d, v1⟩, _, hd, l1, hcall1⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall2⟩ := body_bind_legal l1 hcall1
  obtain ⟨⟨meas, v3⟩, _, hmeas, l3, hcall3⟩ := body_bind_legal l2 hcall2
  obtain ⟨k', hk', hcall4⟩ := body_bind_lift_ok hcall3
  obtain ⟨s', hs', hcall5⟩ := body_bind_lift_ok hcall4
  obtain ⟨hs'', hhs', hcall6⟩ := body_bind_lift_ok hcall5
  obtain ⟨y', hy', hcall7⟩ := body_bind_lift_ok hcall6
  obtain ⟨hy'', hhy', hcall8⟩ := body_bind_lift_ok hcall7
  obtain ⟨s1, hs1, hcall9⟩ := body_bind_lift_ok hcall8; simp only [lift] at hs1; cases Result.ok_injective hs1
  have hkEq : k' = k := (by simpa [Array.index_usize, Array.make] using hk' : k = k').symm
  have hsEq : s' = s := (by simpa [Array.index_usize, Array.make] using hs' : s = s').symm
  have hhsEq : hs'' = hs := (by simpa [Array.index_usize, Array.make] using hhs' : hs = hs'').symm
  have hyEq : y' = y := (by simpa [Array.index_usize, Array.make] using hy' : y = y').symm
  have hhyEq : hy'' = hy := (by simpa [Array.index_usize, Array.make] using hhy' : hy = hy'').symm
  subst hkEq; subst hsEq; subst hhsEq; subst hyEq; subst hhyEq
  have hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val := ⟨hk.1, hk.2.1⟩
  obtain ⟨hst1, hx1, hn1, hrD⟩ := v_c1P (k := 1#usize) hst hW hps hX.footDescent hX.keptDescent hX.descent legal hd
  have hps1 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v1.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx1.nextLe⟩
  obtain ⟨hst2, hx2, hn2, hrSig⟩ := v_sigP hst1 (hst.vworld_mono hW hx1) (hX.of_vext hx1) hps1 l1 hsig
  have hx12 := hx1.trans hx2
  have hps2 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v2.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx12.nextLe⟩
  obtain ⟨hst3, hx3, hn3, hrMeas⟩ := v_measureP hst2 (hst.vworld_mono hW hx12) (hX.of_vext hx12) hps2
    (by rw [hn2, hn1]; omega) l2 hmeas
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrA⟩ := v_app7sP hst3 (hrD.mono (hx2.trans hx3))
    (hrSig.mono hx3) hrMeas (hk.mono hx13) (hsR.mono hx13) (hhs.mono hx13) (hyR.mono hx13) (hhy.mono hx13) l3 hcall9
  exact ⟨hst4, hx13.trans hx4, by rw [hn4, hn3, hn2, hn1], hrA⟩

start_proof v_recursionP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv k s hs i : U32} {gE kE sE hsE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE) (hk : VRead L v S_drop g K₀ ps Γ k kE)
    (hsR : VRead L v S_drop g K₀ ps Γ s sE) (hhs : VRead L v S_drop g K₀ ps Γ hs hsE)
    (hnext : v.next.val + 10 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.recursion v x f gv k s hs).eval
      (Twin.Body.Kernel.native.Verifier.recursion v x f gv k s hs).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 10 ∧
      VRead L w S_drop g K₀ ps Γ i (Xh.recursion P Fh gE kE sE hsE) := by
  rw [Twin.Body.Kernel.native.Verifier.recursion.eq_body] at hcall
  obtain ⟨⟨sig, v1⟩, _, hsig, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨py, y⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨phy, hy⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨my, v4⟩, _, hmy, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨ms, v5⟩, _, hms, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨hy_ty, v6⟩, _, hlt, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨prf, v7⟩, _, hdesc, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨body, v8⟩, _, hgo, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨inner, v9⟩, _, hlam1, l9, hcall⟩ := body_bind_legal l8 hcall
  have hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val := ⟨hg.1, hg.2.1⟩
  obtain ⟨hst1, hx1, hn1, hrSig⟩ := v_sigP (Γ := Γ) hst hW hX hps legal hsig
  have hps1 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v1.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx1.nextLe⟩
  revert hnext hF hk hsR hhs l1 hcall hh1 l2 hh2 l3 hmy l4 hms l5 hlt l6 hdesc l7 hgo l8 hlam1 l9 hst1 hx1 hn1
    hrSig hps1

resume_proof v_recursionP_parts := by
  let Γ1 : Metalean.Ctx L.ζ 0 0 (ps ++ [py]).length := ctxSnoc Γ py (Xh.sig P)
  obtain ⟨hst2, hx2, -, hf1, hn2, hl1, hrY⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := ps) (Γ := Γ) (D := Xh.sig P)
      hst1 hps1 (by rw [hn1]; omega) l1 hh1
  have hx12 := hx1.trans hx2
  let D2 : Expr L.ζ 0 (ps ++ [py]).length :=
    Fh.ltApp P (Xh.mu P (exprSnoc py (Expr.var (Fin.last ps.length)))) (Xh.mu P (exprSnoc py sE.wk))
  let Γ2 : Metalean.Ctx L.ζ 0 0 ((ps ++ [py]) ++ [phy]).length := ctxSnoc Γ1 phy D2
  obtain ⟨hst3, hx3, -, hf2, hn3, hl2, hrHy⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := ps ++ [py]) (Γ := Γ1) (D := D2)
      hst2 ⟨hrY.1, hrY.2.1⟩ (by rw [hn2, hn1]; omega) l2 hh2
  have hx13 := hx12.trans hx3
  have hl1_3 : py.val < v3.next.val := Nat.lt_of_lt_of_le hl1 hx3.nextLe
  obtain ⟨hst4, hx4, hn4, hrMy⟩ := v_muP hst3 (hst.vworld_mono hW hx13) (hX.of_vext hx13) (hrY.mono hx3)
    (by rw [hn3, hn2, hn1]; omega) l3 hmy
  have hx14 := hx13.trans hx4
  have hl1_4 : py.val < v4.next.val := Nat.lt_of_lt_of_le hl1_3 hx4.nextLe
  have hrS1_4 : VRead L v4 S_drop g K₀ (ps ++ [py]) Γ1 s (exprSnoc py sE.wk) :=
    VRead.wk (D := Xh.sig P) (hsR.mono hx14) hf1 hl1_4
  obtain ⟨hst5, hx5, hn5, hrMs⟩ := v_muP hst4 (hst.vworld_mono hW hx14) (hX.of_vext hx14) hrS1_4
    (by rw [hn4, hn3, hn2, hn1]; omega) l4 hms
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrHyTy⟩ := v_ltP hst5 (hst.vworld_mono hW hx15) (hF.of_vext hx15) (hrMy.mono hx5) hrMs l5 hlt
  have hx16 := hx15.trans hx6
  have hx36 := (hx4.trans hx5).trans hx6
  have hl1_6 : py.val < v6.next.val := Nat.lt_of_lt_of_le hl1_4 (hx5.trans hx6).nextLe
  have hl2_6 : phy.val < v6.next.val := Nat.lt_of_lt_of_le hl2 hx36.nextLe
  have hrG2 := VRead.wk (D := D2) (VRead.wk (D := Xh.sig P) (hg.mono hx16) hf1 hl1_6) hf2 hl2_6
  have hrK2 := VRead.wk (D := D2) (VRead.wk (D := Xh.sig P) (hk.mono hx16) hf1 hl1_6) hf2 hl2_6
  have hrS2 := VRead.wk (D := D2) (hrS1_4.mono (hx5.trans hx6)) hf2 hl2_6
  have hrHs2 := VRead.wk (D := D2) (VRead.wk (D := Xh.sig P) (hhs.mono hx16) hf1 hl1_6) hf2 hl2_6
  have hrY2 := VRead.wk (D := D2) (hrY.mono (hx3.trans hx36)) hf2 hl2_6
  obtain ⟨hst7, hx7, hn7, hrDesc⟩ := v_descentP hst6 (hst.vworld_mono hW hx16) (hX.of_vext hx16)
    hrK2 hrS2 hrHs2 hrY2 (hrHy.mono hx36) (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hdesc
  have hx17 := hx16.trans hx7
  obtain ⟨hst8, hx8, hn8, hrGo⟩ := v_fix_goP hst7 (hst.vworld_mono hW hx17) (hX.of_vext hx17)
    (hrG2.mono hx7) (hrK2.mono hx7) (hrY2.mono hx7) hrDesc (by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l7 hgo
  revert Γ2 hx2 hf1 hn2 hx3 hf2 hn3 hn4 hn5 hn6 hrHyTy hx36 hx7 hn7 hx17 hst8 hx8 hn8 hrGo

resume_proof v_recursionP_parts := by
  let goBody : Expr L.ζ 0 ((ps ++ [py]).length + 1) :=
    Xh.fixGo P (exprSnoc py gE.wk).wk (exprSnoc py kE.wk).wk
      (exprSnoc py (Expr.var (Fin.last ps.length))).wk
      (Xh.descentApp P (exprSnoc py kE.wk).wk (exprSnoc py sE.wk).wk (exprSnoc py hsE.wk).wk
        (exprSnoc py (Expr.var (Fin.last ps.length))).wk (.var (Fin.last (ps ++ [py]).length)))
  have hrGo' : VRead L v8 S_drop g K₀ ((ps ++ [py]) ++ [phy]) Γ2 body (exprSnoc phy goBody) := by
    have h1 : ∀ {m : Nat} (_ : (ps ++ [py]).length + 1 = m) (e1 e2 e3 e4 e5 e6 : Expr L.ζ 0 m),
        HEq e1 (exprSnoc py gE.wk).wk → HEq e2 (exprSnoc py kE.wk).wk →
        HEq e3 (exprSnoc py sE.wk).wk → HEq e4 (exprSnoc py hsE.wk).wk →
        HEq e5 (exprSnoc py (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))).wk →
        HEq e6 (Expr.var (Fin.last (ps ++ [py]).length) : Expr L.ζ 0 ((ps ++ [py]).length + 1)) →
        HEq (Xh.fixGo P e1 e2 e5 (Xh.descentApp P e2 e3 e4 e5 e6)) goBody := by
      intro m hm e1 e2 e3 e4 e5 e6 h1 h2 h3 h4 h5 h6
      subst hm; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; obtain rfl := eq_of_heq h3
      obtain rfl := eq_of_heq h4; obtain rfl := eq_of_heq h5; obtain rfl := eq_of_heq h6; rfl
    refine hrGo.cast_expr (eq_of_heq ((h1 (by simp) _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_).trans (exprSnoc_heq goBody).symm))
    all_goals simp [exprSnoc, eq_mpr_eq_cast]
  obtain ⟨hst9, hx9, hn9, hrInner⟩ := v_lamP hst8 hf2 (hrHyTy.mono (hx7.trans hx8)) hrGo' l8 hlam1
  revert hst9 hx9 hn9 hrInner

finish_proof v_recursionP_parts := by
  let innerBody : Expr L.ζ 0 (ps.length + 1) :=
    Expr.lam (Fh.ltApp P (Xh.mu P (.var (Fin.last ps.length))) (Xh.mu P sE.wk))
      (Xh.fixGo P gE.wk.wk kE.wk.wk (.var (Fin.last ps.length).castSucc)
        (Xh.descentApp P kE.wk.wk sE.wk.wk hsE.wk.wk (.var (Fin.last ps.length).castSucc) (.var (Fin.last (ps.length + 1)))))
  have hrInner' : VRead L v9 S_drop g K₀ (ps ++ [py]) Γ1 inner (exprSnoc py innerBody) := by
    have h1 : ∀ {m : Nat} (_ : ps.length + 1 = m) (d1 : Expr L.ζ 0 m)
        (b1 b2 b3 b4 b5 b6 : Expr L.ζ 0 (m + 1)),
        HEq d1 (Fh.ltApp P (Xh.mu P (.var (Fin.last ps.length))) (Xh.mu P sE.wk)) →
        HEq b1 gE.wk.wk → HEq b2 kE.wk.wk → HEq b3 sE.wk.wk → HEq b4 hsE.wk.wk →
        HEq b5 (Expr.var (Fin.last ps.length).castSucc : Expr L.ζ 0 (ps.length + 1 + 1)) →
        HEq b6 (Expr.var (Fin.last (ps.length + 1)) : Expr L.ζ 0 (ps.length + 1 + 1)) →
        HEq (Expr.lam d1 (Xh.fixGo P b1 b2 b5 (Xh.descentApp P b2 b3 b4 b5 b6))) innerBody := by
      intro m hm d1 b1 b2 b3 b4 b5 b6 hd h1 h2 h3 h4 h5 h6
      subst hm; obtain rfl := eq_of_heq hd; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2
      obtain rfl := eq_of_heq h3; obtain rfl := eq_of_heq h4; obtain rfl := eq_of_heq h5; obtain rfl := eq_of_heq h6; rfl
    have hcastVar : HEq (exprSnoc py (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))).wk
        (Expr.var (Fin.last ps.length).castSucc : Expr L.ζ 0 (ps.length + 1 + 1)) := by
      simpa using expr_wk_heq (by simp) (exprSnoc_heq (p := py) (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1)))
    have hlastVar : HEq (Expr.var (Fin.last (ps ++ [py]).length) : Expr L.ζ 0 ((ps ++ [py]).length + 1))
        (Expr.var (Fin.last (ps.length + 1)) : Expr L.ζ 0 (ps.length + 1 + 1)) := by
      have hlast : ∀ {a : Nat} (_ : ps.length + 1 = a),
          HEq (Expr.var (Fin.last a) : Expr L.ζ 0 (a + 1))
            (Expr.var (Fin.last (ps.length + 1)) : Expr L.ζ 0 (ps.length + 1 + 1)) := fun ha => by subst ha; rfl
      exact hlast (by simp)
    have hdEq : HEq D2 (Fh.ltApp P (Xh.mu P (.var (Fin.last ps.length))) (Xh.mu P sE.wk)) := by
      dsimp only [D2]
      have h2 : ∀ {m : Nat} (_ : ps.length + 1 = m) (e1 e2 : Expr L.ζ 0 m),
          HEq e1 (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1)) → HEq e2 sE.wk →
          HEq (Fh.ltApp P (Xh.mu P e1) (Xh.mu P e2))
            (Fh.ltApp P (Xh.mu P (.var (Fin.last ps.length))) (Xh.mu P sE.wk)) := by
        intro m hm e1 e2 h1 h2; subst hm; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; rfl
      exact h2 (by simp) _ _ (exprSnoc_heq _) (exprSnoc_heq _)
    exact hrInner.cast_expr (eq_of_heq ((h1 (by simp) _ _ _ _ _ _ _ hdEq
      (expr_wk_heq (by simp) (exprSnoc_heq _)) (expr_wk_heq (by simp) (exprSnoc_heq _))
      (expr_wk_heq (by simp) (exprSnoc_heq _)) (expr_wk_heq (by simp) (exprSnoc_heq _))
      hcastVar hlastVar).trans (exprSnoc_heq innerBody).symm))
  obtain ⟨hst10, hx10, hn10, hrOuter⟩ := v_lamP hst9 hf1
    (hrSig.mono ((((hx2.trans hx3).trans hx36).trans (hx7.trans hx8)).trans hx9)) hrInner' l9 hcall
  exact ⟨hst10, ((hx17.trans hx8).trans hx9).trans hx10,
    by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hrOuter⟩

/-- Twin `Verifier.recursion`. Consumes 10 holes. -/
theorem v_recursionP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv k s hs i : U32} {gE kE sE hsE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE) (hk : VRead L v S_drop g K₀ ps Γ k kE)
    (hsR : VRead L v S_drop g K₀ ps Γ s sE) (hhs : VRead L v S_drop g K₀ ps Γ hs hsE)
    (hnext : v.next.val + 10 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.recursion v x f gv k s hs).eval
      (Twin.Body.Kernel.native.Verifier.recursion v x f gv k s hs).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 10 ∧
      VRead L w S_drop g K₀ ps Γ i (Xh.recursion P Fh gE kE sE hsE) :=
  v_recursionP_parts hst hW hX hF hg hk hsR hhs hnext legal hcall

/-- Twin `Verifier.fuel_ty`. Consumes 2 holes. -/
theorem v_fuel_tyP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_ty v x f).eval
      (Twin.Body.Kernel.native.Verifier.fuel_ty v x f).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.fuelTy P Fh) := by
  rw [Twin.Body.Kernel.native.Verifier.fuel_ty.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pm, m⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pn, _n⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨st, v4⟩, _, hst_, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨body, v5⟩, _, harr, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨body1, v6⟩, _, hpi1, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, -, hf1, hn2, hl1, hrM⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N)
      hst1 ⟨List.nodup_nil, by simp⟩ (by rw [hn1]; omega) l1 hh1
  obtain ⟨hst3, hx3, -, hf2, hn3, hl2, _⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm]) (Γ := tele1 P.N) (D := P.N)
      hst2 ⟨by simp, by simpa using hl1⟩ (by rw [hn2, hn1]; omega) l2 hh2
  have hx13 := (hx1.trans hx2).trans hx3
  have hrM2 : VRead L v3 S_drop g K₀ ([pm, pn]) (tele2 P.N P.N) m (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrM.mono hx3) hf2 hl2 (tele2 P.N P.N)
  obtain ⟨hst4, hx4, hn4, hrSt⟩ := v_startP hst3 (hst.vworld_mono hW hx13) (hX.of_vext hx13) (hF.of_vext hx13) hrM2 l3 hst_
  have hl1_4 : pm.val < v4.next.val := Nat.lt_of_lt_of_le hl1 (hx3.trans hx4).nextLe
  have hl2_4 : pn.val < v4.next.val := Nat.lt_of_lt_of_le hl2 hx4.nextLe
  have hnd2 : ([pm, pn] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  have hrN1_4 : VRead L v4 S_drop g K₀ ([pm]) (tele1 P.N) nat P.N :=
    (hrN.mono ((hx2.trans hx3).trans hx4)).wkClosedEq (tele1 P.N) (List.nodup_singleton _) (by simpa using hl1_4)
  have hrN2_4 : VRead L v4 S_drop g K₀ ([pm, pn]) (tele2 P.N P.N) nat P.N :=
    (hrN.mono ((hx2.trans hx3).trans hx4)).wkClosedEq (tele2 P.N P.N) hnd2 (fun q hq => by
      simp at hq; rcases hq with rfl | rfl <;> assumption)
  obtain ⟨hst5, hx5, hn5, hrArr⟩ := v_arrowP hst4 hrSt hrN2_4 l4 harr
  obtain ⟨hst6, hx6, hn6, hrPi1⟩ := v_piP hst5 hf2 (hrN1_4.mono hx5) (by exact hrArr) l5 hpi1
  obtain ⟨hst7, hx7, hn7, hrPi2⟩ := v_piP hst6 hf1 (hrN.mono ((((hx2.trans hx3).trans hx4).trans hx5).trans hx6)) (by exact hrPi1) l6 hcall
  have hxAll := (((hx13.trans hx4).trans hx5).trans hx6).trans hx7
  have hrPi20 : VRead L w S_drop g K₀ List.nil .nil i (Xh.fuelTy P Fh) := hrPi2
  have hrClosed : VRead L w S_drop g K₀ ps Γ i (Xh.fuelTy P Fh) :=
    hrPi20.wkClosedEq Γ hps.1 (fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hxAll.nextLe)
  exact ⟨hst7, hxAll, by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1], hrClosed⟩

/-- Twin `Verifier.op_lam`. Consumes 2 holes. -/
theorem v_op_lamP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {op i : U32} {opH : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hheadOp : DenotesHead L op 0 opH)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.op_lam v x f op).eval
      (Twin.Body.Kernel.native.Verifier.op_lam v x f op).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.opLam P Fh opH) := by
  rw [Twin.Body.Kernel.native.Verifier.op_lam.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pm, m⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pn, n⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨st, v4⟩, _, hst_, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨body, v5⟩, _, happ, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨body1, v6⟩, _, hkon, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨body2, v7⟩, _, hlam1, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, -, hf1, hn2, hl1, hrM⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N)
      hst1 ⟨List.nodup_nil, by simp⟩ (by rw [hn1]; omega) l1 hh1
  obtain ⟨hst3, hx3, -, hf2, hn3, hl2, hrNvar⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm]) (Γ := tele1 P.N) (D := P.N)
      hst2 ⟨by simp, by simpa using hl1⟩ (by rw [hn2, hn1]; omega) l2 hh2
  have hx13 := (hx1.trans hx2).trans hx3
  have hrM2 : VRead L v3 S_drop g K₀ ([pm, pn]) (tele2 P.N P.N) m (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrM.mono hx3) hf2 hl2 (tele2 P.N P.N)
  obtain ⟨hst4, hx4, hn4, hrSt⟩ := v_startP hst3 (hst.vworld_mono hW hx13) (hX.of_vext hx13) (hF.of_vext hx13) hrM2 l3 hst_
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrBody⟩ := v_app2P hst4 (cfootprint_of_vext hfootOp hx14) hkeptOp hheadOp
    (hrM2.mono hx4) (hrNvar.mono hx4) l4 happ
  obtain ⟨hst6, hx6, hn6, hrBody1⟩ := v_konstP hst5 (hrSt.mono hx5) hrBody l5 hkon
  have hl1_6 : pm.val < v6.next.val := Nat.lt_of_lt_of_le hl1 (((hx3.trans hx4).trans hx5).trans hx6).nextLe
  have hrN1_6 : VRead L v6 S_drop g K₀ ([pm]) (tele1 P.N) nat P.N :=
    (hrN.mono ((((hx2.trans hx3).trans hx4).trans hx5).trans hx6)).wkClosedEq (tele1 P.N) (List.nodup_singleton _) (by simpa using hl1_6)
  obtain ⟨hst7, hx7, hn7, hrLam1⟩ := v_lamP hst6 hf2 hrN1_6 (by exact hrBody1) l6 hlam1
  obtain ⟨hst8, hx8, hn8, hrLam2⟩ := v_lamP hst7 hf1
    (hrN.mono (((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7)) (by exact hrLam1) l7 hcall
  have hxAll := (((hx14.trans hx5).trans hx6).trans hx7).trans hx8
  have hrLam20 : VRead L w S_drop g K₀ List.nil .nil i (Xh.opLam P Fh opH) := hrLam2
  have hrClosed : VRead L w S_drop g K₀ ps Γ i (Xh.opLam P Fh opH) :=
    hrLam20.wkClosedEq Γ hps.1 (fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hxAll.nextLe)
  exact ⟨hst8, hxAll, by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hrClosed⟩

/-- Twin `Verifier.step_ty`. Consumes 7 holes. -/
theorem v_step_tyP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hnext : v.next.val + 7 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.step_ty v x f).eval
      (Twin.Body.Kernel.native.Verifier.step_ty v x f).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 7 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.stepTy P Fh) := by
  rw [Twin.Body.Kernel.native.Verifier.step_ty.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pm, m⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pn, n⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨mn, v4⟩, _, hmn, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨rt, v5⟩, _, hrt, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨body, v6⟩, _, harr, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨body1, v7⟩, _, hpi1, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, -, hf1, hn2, hl1, hrM⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N)
      hst1 ⟨List.nodup_nil, by simp⟩ (by rw [hn1]; omega) l1 hh1
  obtain ⟨hst3, hx3, -, hf2, hn3, hl2, hrNvar⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm]) (Γ := tele1 P.N) (D := P.N)
      hst2 ⟨by simp, by simpa using hl1⟩ (by rw [hn2, hn1]; omega) l2 hh2
  have hx13 := (hx1.trans hx2).trans hx3
  have hrM2 : VRead L v3 S_drop g K₀ ([pm, pn]) (tele2 P.N P.N) m (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrM.mono hx3) hf2 hl2 (tele2 P.N P.N)
  obtain ⟨hst4, hx4, hn4, hrMN⟩ := v_pairP hst3 (hst.vworld_mono hW hx13) (hX.of_vext hx13) hrM2 hrNvar l3 hmn
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrRt⟩ := v_rec_tyP hst4 (hst.vworld_mono hW hx14) (hX.of_vext hx14) (hF.of_vext hx14) hrMN
    (by rw [hn4, hn3, hn2, hn1]; omega) l4 hrt
  have hl1_5 : pm.val < v5.next.val := Nat.lt_of_lt_of_le hl1 ((hx3.trans hx4).trans hx5).nextLe
  have hl2_5 : pn.val < v5.next.val := Nat.lt_of_lt_of_le hl2 (hx4.trans hx5).nextLe
  have hnd2 : ([pm, pn] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  have hrN1_5 : VRead L v5 S_drop g K₀ ([pm]) (tele1 P.N) nat P.N :=
    (hrN.mono (((hx2.trans hx3).trans hx4).trans hx5)).wkClosedEq (tele1 P.N) (List.nodup_singleton _) (by simpa using hl1_5)
  have hrN2_5 : VRead L v5 S_drop g K₀ ([pm, pn]) (tele2 P.N P.N) nat P.N :=
    (hrN.mono (((hx2.trans hx3).trans hx4).trans hx5)).wkClosedEq (tele2 P.N P.N) hnd2 (fun q hq => by
      simp at hq; rcases hq with rfl | rfl <;> assumption)
  obtain ⟨hst6, hx6, hn6, hrArr⟩ := v_arrowP hst5 hrRt hrN2_5 l5 harr
  obtain ⟨hst7, hx7, hn7, hrPi1⟩ := v_piP hst6 hf2 (hrN1_5.mono hx6) (by exact hrArr) l6 hpi1
  obtain ⟨hst8, hx8, hn8, hrPi2⟩ := v_piP hst7 hf1
    (hrN.mono (((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7)) (by exact hrPi1) l7 hcall
  have hxAll := (((hx14.trans hx5).trans hx6).trans hx7).trans hx8
  have hrPi20 : VRead L w S_drop g K₀ List.nil .nil i (Xh.stepTy P Fh) := hrPi2
  have hrClosed : VRead L w S_drop g K₀ ps Γ i (Xh.stepTy P Fh) :=
    hrPi20.wkClosedEq Γ hps.1 (fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hxAll.nextLe)
  exact ⟨hst8, hxAll, by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hrClosed⟩

start_proof v_step_lamP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv i : U32} {gE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE)
    (hnext : v.next.val + 8 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.step_lam v x f gv).eval
      (Twin.Body.Kernel.native.Verifier.step_lam v x f gv).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 8 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.stepLam P Fh gE) := by
  rw [Twin.Body.Kernel.native.Verifier.step_lam.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pm, m⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pn, n⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pr, r⟩, v4⟩, _, hh3, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨mn, v5⟩, _, hmn, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨rt, v6⟩, _, hrt, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨body, v7⟩, _, happ, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨body1, v8⟩, _, hlam1, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨body2, v9⟩, _, hlam2, l9, hcall⟩ := body_bind_legal l8 hcall
  have hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val := ⟨hg.1, hg.2.1⟩
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (Γ := Γ) hst hW hps legal hnat
  have hps1 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v1.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx1.nextLe⟩
  revert hnext hX hF l1 hcall hh1 l2 hh2 l3 hh3 l4 hmn l5 hrt l6 happ l7 hlam1 l8 hlam2 l9 hst1 hx1 hn1 hrN
    hps1

resume_proof v_step_lamP_parts := by
  let Γ1 : Metalean.Ctx L.ζ 0 0 (ps ++ [pm]).length := ctxSnoc Γ pm P.N
  obtain ⟨hst2, hx2, -, hf1, hn2, hl1, hrM⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := ps) (Γ := Γ) (D := P.N) hst1 hps1 (by rw [hn1]; omega) l1 hh1
  let Γ2 : Metalean.Ctx L.ζ 0 0 ((ps ++ [pm]) ++ [pn]).length := ctxSnoc Γ1 pn P.N
  obtain ⟨hst3, hx3, -, hf2, hn3, hl2, hrNvar⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := ps ++ [pm]) (Γ := Γ1) (D := P.N)
      hst2 ⟨hrM.1, hrM.2.1⟩ (by rw [hn2, hn1]; omega) l2 hh2
  let D3 : Expr L.ζ 0 ((ps ++ [pm]) ++ [pn]).length :=
    Xh.recTy P Fh (Xh.pair P
      (exprSnoc pn (exprSnoc pm (Expr.var (Fin.last ps.length))).wk)
      (exprSnoc pn (Expr.var (Fin.last (ps ++ [pm]).length))))
  let Γ3 : Metalean.Ctx L.ζ 0 0 (((ps ++ [pm]) ++ [pn]) ++ [pr]).length := ctxSnoc Γ2 pr D3
  obtain ⟨hst4, hx4, -, hf3, hn4, hl3, hrR⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := (ps ++ [pm]) ++ [pn]) (Γ := Γ2) (D := D3)
      hst3 ⟨hrNvar.1, hrNvar.2.1⟩ (by rw [hn3, hn2, hn1]; omega) l3 hh3
  have hx14 := ((hx1.trans hx2).trans hx3).trans hx4
  have hl1_4 : pm.val < v4.next.val := Nat.lt_of_lt_of_le hl1 (hx3.trans hx4).nextLe
  have hl2_4 : pn.val < v4.next.val := Nat.lt_of_lt_of_le hl2 hx4.nextLe
  have hrM2_4 := VRead.wk (D := P.N) (hrM.mono (hx3.trans hx4)) hf2 hl2_4
  obtain ⟨hst5, hx5, hn5, hrMN2⟩ := v_pairP hst4 (hst.vworld_mono hW hx14) (hX.of_vext hx14) hrM2_4 (hrNvar.mono hx4) l4 hmn
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrRt2⟩ := v_rec_tyP hst5 (hst.vworld_mono hW hx15) (hX.of_vext hx15) (hF.of_vext hx15) hrMN2
    (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hrt
  have hx16 := hx15.trans hx6
  have hx46 := hx5.trans hx6
  have hl1_6 : pm.val < v6.next.val := Nat.lt_of_lt_of_le hl1_4 hx46.nextLe
  have hl2_6 : pn.val < v6.next.val := Nat.lt_of_lt_of_le hl2_4 hx46.nextLe
  have hl3_6 : pr.val < v6.next.val := Nat.lt_of_lt_of_le hl3 hx46.nextLe
  have hrG3 := VRead.wk (D := D3) (VRead.wk (D := P.N) (VRead.wk (D := P.N) (hg.mono hx16) hf1 hl1_6) hf2 hl2_6) hf3 hl3_6
  have hrMN3 := VRead.wk (D := D3) (hrMN2.mono hx6) hf3 hl3_6
  obtain ⟨hst7, hx7, hn7, hrBody⟩ := v_app2sP hst6 hrG3 hrMN3 (hrR.mono hx46) l6 happ
  revert Γ3 hx2 hf1 hn2 hx3 hf2 hn3 hx4 hf3 hn4 hn5 hn6 hrRt2 hx16 hx46 hl1_6 hst7 hx7 hn7 hrBody

resume_proof v_step_lamP_parts := by
  let stepBody : Expr L.ζ 0 (((ps ++ [pm]) ++ [pn]).length + 1) :=
    ap (exprSnoc pn (exprSnoc pm gE.wk).wk).wk
      ([Xh.pair P (exprSnoc pn (exprSnoc pm (Expr.var (Fin.last ps.length))).wk).wk
        (exprSnoc pn (Expr.var (Fin.last (ps ++ [pm]).length))).wk,
        .var (Fin.last ((ps ++ [pm]) ++ [pn]).length)])
  have hrBody' : VRead L v7 S_drop g K₀ (((ps ++ [pm]) ++ [pn]) ++ [pr]) Γ3 body (exprSnoc pr stepBody) := by
    have h1 : ∀ {m : Nat} (_ : ((ps ++ [pm]) ++ [pn]).length + 1 = m) (e0 e1 e2 : Expr L.ζ 0 m),
        HEq e0 (exprSnoc pn (exprSnoc pm gE.wk).wk).wk →
        HEq e1 (Xh.pair P (exprSnoc pn (exprSnoc pm (Expr.var (Fin.last ps.length))).wk)
          (exprSnoc pn (Expr.var (Fin.last (ps ++ [pm]).length)))).wk →
        HEq e2 (Expr.var (Fin.last ((ps ++ [pm]) ++ [pn]).length) : Expr L.ζ 0 (((ps ++ [pm]) ++ [pn]).length + 1)) →
        HEq (ap e0 ([e1, e2])) stepBody := by
      intro m hm e0 e1 e2 h0 h1 h2
      subst hm; obtain rfl := eq_of_heq h0; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2
      have hwkP : ∀ {k : Nat} (a b : Expr L.ζ 0 k), (Xh.pair P a b).wk = Xh.pair P a.wk b.wk := fun a b => by
        simp only [expr_wk_eq_subst, FixHeads.pair_subst]
      rw [hwkP]
    refine hrBody.cast_expr (eq_of_heq ((h1 (by simp) _ _ _ ?_ ?_ ?_).trans (exprSnoc_heq stepBody).symm))
    all_goals simp [exprSnoc, eq_mpr_eq_cast]
  obtain ⟨hst8, hx8, hn8, hrLam1⟩ := v_lamP hst7 hf3 (hrRt2.mono hx7) hrBody' l7 hlam1
  revert hst8 hx8 hn8 hrLam1

resume_proof v_step_lamP_parts := by
  let stepLam1Body : Expr L.ζ 0 ((ps ++ [pm]).length + 1) :=
    Expr.lam (Xh.recTy P Fh (Xh.pair P (exprSnoc pm (Expr.var (Fin.last ps.length))).wk (.var (Fin.last (ps ++ [pm]).length))))
      (ap (exprSnoc pm gE.wk).wk.wk
        ([Xh.pair P (exprSnoc pm (Expr.var (Fin.last ps.length))).wk.wk (.var (Fin.last (ps ++ [pm]).length).castSucc),
          .var (Fin.last ((ps ++ [pm]).length + 1))]))
  have hrLam1' : VRead L v8 S_drop g K₀ ((ps ++ [pm]) ++ [pn]) Γ2 body1 (exprSnoc pn stepLam1Body) := by
    have h1 : ∀ {m : Nat} (_ : (ps ++ [pm]).length + 1 = m) (d1 d2 : Expr L.ζ 0 m) (e0 e1 e2 e3 : Expr L.ζ 0 (m + 1)),
        HEq d1 (exprSnoc pm (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))).wk →
        HEq d2 (Expr.var (Fin.last (ps ++ [pm]).length) : Expr L.ζ 0 ((ps ++ [pm]).length + 1)) →
        HEq e0 (exprSnoc pm gE.wk).wk.wk →
        HEq e1 (exprSnoc pm (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))).wk.wk →
        HEq e2 (Expr.var (Fin.last (ps ++ [pm]).length).castSucc : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1)) →
        HEq e3 (Expr.var (Fin.last ((ps ++ [pm]).length + 1)) : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1)) →
        HEq (Expr.lam (Xh.recTy P Fh (Xh.pair P d1 d2)) (ap e0 ([Xh.pair P e1 e2, e3]))) stepLam1Body := by
      intro m hm d1 d2 e0 e1 e2 e3 hd1 hd2 h0 h1 h2 h3
      subst hm; obtain rfl := eq_of_heq hd1; obtain rfl := eq_of_heq hd2
      obtain rfl := eq_of_heq h0; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; obtain rfl := eq_of_heq h3; rfl
    have hcast2 : HEq (exprSnoc pn (Expr.var (Fin.last (ps ++ [pm]).length) : Expr L.ζ 0 ((ps ++ [pm]).length + 1))).wk
        (Expr.var (Fin.last (ps ++ [pm]).length).castSucc : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1)) := by
      simpa using expr_wk_heq (by simp) (exprSnoc_heq (p := pn) (Expr.var (Fin.last (ps ++ [pm]).length) : Expr L.ζ 0 ((ps ++ [pm]).length + 1)))
    have hlast2 : HEq (Expr.var (Fin.last ((ps ++ [pm]) ++ [pn]).length) : Expr L.ζ 0 (((ps ++ [pm]) ++ [pn]).length + 1))
        (Expr.var (Fin.last ((ps ++ [pm]).length + 1)) : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1)) := by
      have hlast : ∀ {a : Nat} (_ : (ps ++ [pm]).length + 1 = a),
          HEq (Expr.var (Fin.last a) : Expr L.ζ 0 (a + 1))
            (Expr.var (Fin.last ((ps ++ [pm]).length + 1)) : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1)) := fun ha => by subst ha; rfl
      exact hlast (by simp)
    exact hrLam1.cast_expr (eq_of_heq ((h1 (by simp) _ _ _ _ _ _ (exprSnoc_heq _) (exprSnoc_heq _)
      (expr_wk_heq (by simp) (exprSnoc_heq _)) (expr_wk_heq (by simp) (exprSnoc_heq _))
      hcast2 hlast2).trans (exprSnoc_heq stepLam1Body).symm))
  have hl1_8 : pm.val < v8.next.val := Nat.lt_of_lt_of_le hl1_6 (hx7.trans hx8).nextLe
  have hrN1_8 : VRead L v8 S_drop g K₀ (ps ++ [pm]) Γ1 nat P.N :=
    vread_wk_cast (D := P.N) (hrN.mono (((((hx2.trans hx3).trans hx4).trans hx46).trans hx7).trans hx8)) hf1 hl1_8 (by
      have h1 : ∀ {m : Nat} (_ : ps.length + 1 = m), HEq (P.N : Expr L.ζ 0 (ps.length + 1)) (P.N : Expr L.ζ 0 m) := fun hm => by subst hm; rfl
      have hwk : (P.N : Expr L.ζ 0 ps.length).wk = (P.N : Expr L.ζ 0 (ps.length + 1)) := by rw [expr_wk_eq_subst]; simp
      rw [hwk]; exact h1 (by simp))
  obtain ⟨hst9, hx9, hn9, hrLam2⟩ := v_lamP hst8 hf2 hrN1_8 hrLam1' l8 hlam2
  revert hst9 hx9 hn9 hrLam2

finish_proof v_step_lamP_parts := by
  let stepLam2Body : Expr L.ζ 0 (ps.length + 1) :=
    Expr.lam P.N (Expr.lam (Xh.recTy P Fh (Xh.pair P (.var (Fin.last ps.length).castSucc) (.var (Fin.last (ps.length + 1)))))
      (ap gE.wk.wk.wk ([Xh.pair P (.var (Fin.last ps.length).castSucc.castSucc) (.var (Fin.last (ps.length + 1)).castSucc),
        .var (Fin.last (ps.length + 2))])))
  have hrLam2' : VRead L v9 S_drop g K₀ (ps ++ [pm]) Γ1 body2 (exprSnoc pm stepLam2Body) := by
    have h1 : ∀ {m : Nat} (_ : ps.length + 1 = m) (d1 d2 : Expr L.ζ 0 (m + 1)) (e0 e1 e2 e3 : Expr L.ζ 0 (m + 1 + 1)),
        HEq d1 (Expr.var (Fin.last ps.length).castSucc : Expr L.ζ 0 (ps.length + 1 + 1)) →
        HEq d2 (Expr.var (Fin.last (ps.length + 1)) : Expr L.ζ 0 (ps.length + 1 + 1)) →
        HEq e0 gE.wk.wk.wk →
        HEq e1 (Expr.var (Fin.last ps.length).castSucc.castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) →
        HEq e2 (Expr.var (Fin.last (ps.length + 1)).castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) →
        HEq e3 (Expr.var (Fin.last (ps.length + 2)) : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) →
        HEq (Expr.lam P.N (Expr.lam (Xh.recTy P Fh (Xh.pair P d1 d2)) (ap e0 ([Xh.pair P e1 e2, e3])))) stepLam2Body := by
      intro m hm d1 d2 e0 e1 e2 e3 hd1 hd2 h0 h1 h2 h3
      subst hm; obtain rfl := eq_of_heq hd1; obtain rfl := eq_of_heq hd2
      obtain rfl := eq_of_heq h0; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; obtain rfl := eq_of_heq h3; rfl
    have hd1 : HEq (exprSnoc pm (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))).wk
        (Expr.var (Fin.last ps.length).castSucc : Expr L.ζ 0 (ps.length + 1 + 1)) := by
      simpa using expr_wk_heq (by simp) (exprSnoc_heq (p := pm) (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1)))
    have hd2 : HEq (Expr.var (Fin.last (ps ++ [pm]).length) : Expr L.ζ 0 ((ps ++ [pm]).length + 1))
        (Expr.var (Fin.last (ps.length + 1)) : Expr L.ζ 0 (ps.length + 1 + 1)) := by
      have hlast : ∀ {a : Nat} (_ : ps.length + 1 = a),
          HEq (Expr.var (Fin.last a) : Expr L.ζ 0 (a + 1))
            (Expr.var (Fin.last (ps.length + 1)) : Expr L.ζ 0 (ps.length + 1 + 1)) := fun ha => by subst ha; rfl
      exact hlast (by simp)
    have he1 : HEq (exprSnoc pm (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))).wk.wk
        (Expr.var (Fin.last ps.length).castSucc.castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) := by
      simpa using expr_wk_heq (by simp) (expr_wk_heq (by simp) (exprSnoc_heq (p := pm) (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))))
    have he2 : HEq (Expr.var (Fin.last (ps ++ [pm]).length).castSucc : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1))
        (Expr.var (Fin.last (ps.length + 1)).castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) := by
      have hlast : ∀ {a : Nat} (_ : ps.length + 1 = a),
          HEq (Expr.var (Fin.last a).castSucc : Expr L.ζ 0 (a + 1 + 1))
            (Expr.var (Fin.last (ps.length + 1)).castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) := fun ha => by subst ha; rfl
      exact hlast (by simp)
    have he3 : HEq (Expr.var (Fin.last ((ps ++ [pm]).length + 1)) : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1))
        (Expr.var (Fin.last (ps.length + 2)) : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) := by
      have hlast : ∀ {a : Nat} (_ : ps.length + 1 = a),
          HEq (Expr.var (Fin.last (a + 1)) : Expr L.ζ 0 (a + 1 + 1))
            (Expr.var (Fin.last (ps.length + 2)) : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) := fun ha => by subst ha; rfl
      exact hlast (by simp)
    exact hrLam2.cast_expr (eq_of_heq ((h1 (by simp) _ _ _ _ _ _ hd1 hd2
      (expr_wk_heq (by simp) (expr_wk_heq (by simp) (exprSnoc_heq _))) he1 he2 he3).trans (exprSnoc_heq stepLam2Body).symm))
  obtain ⟨hst10, hx10, hn10, hrLam3⟩ := v_lamP hst9 hf1
    (hrN.mono ((((((hx2.trans hx3).trans hx4).trans hx46).trans hx7).trans hx8).trans hx9)) hrLam2' l9 hcall
  exact ⟨hst10, (((hx16.trans hx7).trans hx8).trans hx9).trans hx10,
    by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hrLam3⟩

/-- Twin `Verifier.step_lam`. Consumes 8 holes. -/
theorem v_step_lamP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv i : U32} {gE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE)
    (hnext : v.next.val + 8 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.step_lam v x f gv).eval
      (Twin.Body.Kernel.native.Verifier.step_lam v x f gv).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 8 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.stepLam P Fh gE) :=
  v_step_lamP_parts hst hW hX hF hg hnext legal hcall

start_proof v_go_lamP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv i : U32} {gE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE)
    (hnext : v.next.val + 5 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.go_lam v x f gv).eval
      (Twin.Body.Kernel.native.Verifier.go_lam v x f gv).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 5 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.goLam P Fh gE) := by
  rw [Twin.Body.Kernel.native.Verifier.go_lam.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pm, m⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pn, n⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pp, p⟩, v4⟩, _, hh3, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨st, v5⟩, _, hst_, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨sm, v6⟩, _, hsm, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨fuel, v7⟩, _, heag, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨mn, v8⟩, _, hmn, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨body, v9⟩, _, hgo, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨body1, v10⟩, _, hlam1, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨⟨body2, v11⟩, _, hlam2, l11, hcall⟩ := body_bind_legal l10 hcall
  have hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val := ⟨hg.1, hg.2.1⟩
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (Γ := Γ) hst hW hps legal hnat
  have hps1 : ps.Nodup ∧ ∀ p ∈ ps, p.val < v1.next.val := ⟨hps.1, fun p hp => Nat.lt_of_lt_of_le (hps.2 p hp) hx1.nextLe⟩
  revert hnext hX hF l1 hcall hh1 l2 hh2 l3 hh3 l4 hst_ l5 hsm l6 heag l7 hmn l8 hgo l9 hlam1 l10 hlam2 l11
    hst1 hx1 hn1 hrN hps1

resume_proof v_go_lamP_parts := by
  let Γ1 : Metalean.Ctx L.ζ 0 0 (ps ++ [pm]).length := ctxSnoc Γ pm P.N
  obtain ⟨hst2, hx2, -, hf1, hn2, hl1, hrM⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := ps) (Γ := Γ) (D := P.N) hst1 hps1 (by rw [hn1]; omega) l1 hh1
  let Γ2 : Metalean.Ctx L.ζ 0 0 ((ps ++ [pm]) ++ [pn]).length := ctxSnoc Γ1 pn P.N
  obtain ⟨hst3, hx3, -, hf2, hn3, hl2, hrNvar⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := ps ++ [pm]) (Γ := Γ1) (D := P.N)
      hst2 ⟨hrM.1, hrM.2.1⟩ (by rw [hn2, hn1]; omega) l2 hh2
  let D3 : Expr L.ζ 0 ((ps ++ [pm]) ++ [pn]).length :=
    Xh.start P Fh (exprSnoc pn (exprSnoc pm (Expr.var (Fin.last ps.length))).wk)
  let Γ3 : Metalean.Ctx L.ζ 0 0 (((ps ++ [pm]) ++ [pn]) ++ [pp]).length := ctxSnoc Γ2 pp D3
  obtain ⟨hst4, hx4, -, hf3, hn4, hl3, hrP⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := (ps ++ [pm]) ++ [pn]) (Γ := Γ2) (D := D3)
      hst3 ⟨hrNvar.1, hrNvar.2.1⟩ (by rw [hn3, hn2, hn1]; omega) l3 hh3
  have hx14 := ((hx1.trans hx2).trans hx3).trans hx4
  have hl1_4 : pm.val < v4.next.val := Nat.lt_of_lt_of_le hl1 (hx3.trans hx4).nextLe
  have hl2_4 : pn.val < v4.next.val := Nat.lt_of_lt_of_le hl2 hx4.nextLe
  have hrM2_4 := VRead.wk (D := P.N) (hrM.mono (hx3.trans hx4)) hf2 hl2_4
  obtain ⟨hst5, hx5, hn5, hrSt2⟩ := v_startP hst4 (hst.vworld_mono hW hx14) (hX.of_vext hx14) (hF.of_vext hx14) hrM2_4 l4 hst_
  have hx15 := hx14.trans hx5
  have hl3_5 : pp.val < v5.next.val := Nat.lt_of_lt_of_le hl3 hx5.nextLe
  have hrM3_5 := VRead.wk (D := D3) (hrM2_4.mono hx5) hf3 hl3_5
  obtain ⟨hst6, hx6, hn6, hrSM3⟩ := v_succP hst5 (hst.vworld_mono hW hx15) hrM3_5 l5 hsm
  have hx16 := hx15.trans hx6
  obtain ⟨hst7, hx7, hn7, hrFuel3⟩ := v_eagerP hst6 (hX.of_vext hx16) hrSM3 l6 heag
  have hx17 := hx16.trans hx7
  have hx47 := (hx5.trans hx6).trans hx7
  have hl1_7 : pm.val < v7.next.val := Nat.lt_of_lt_of_le hl1_4 hx47.nextLe
  have hl2_7 : pn.val < v7.next.val := Nat.lt_of_lt_of_le hl2_4 hx47.nextLe
  have hl3_7 : pp.val < v7.next.val := Nat.lt_of_lt_of_le hl3 hx47.nextLe
  have hrNvar3_7 := VRead.wk (D := D3) (hrNvar.mono (hx4.trans hx47)) hf3 hl3_7
  obtain ⟨hst8, hx8, hn8, hrMN3⟩ := v_pairP hst7 (hst.vworld_mono hW hx17) (hX.of_vext hx17) (hrM3_5.mono (hx6.trans hx7)) hrNvar3_7 l7 hmn
  have hx18 := hx17.trans hx8
  have hx48 := hx47.trans hx8
  have hl1_8 : pm.val < v8.next.val := Nat.lt_of_lt_of_le hl1_7 hx8.nextLe
  have hl2_8 : pn.val < v8.next.val := Nat.lt_of_lt_of_le hl2_7 hx8.nextLe
  have hl3_8 : pp.val < v8.next.val := Nat.lt_of_lt_of_le hl3_7 hx8.nextLe
  have hrG3_8 := VRead.wk (D := D3) (VRead.wk (D := P.N) (VRead.wk (D := P.N) (hg.mono hx18) hf1 hl1_8) hf2 hl2_8) hf3 hl3_8
  obtain ⟨hst9, hx9, hn9, hrBody⟩ := v_fix_goP hst8 (hst.vworld_mono hW hx18) (hX.of_vext hx18)
    hrG3_8 (hrFuel3.mono hx8) hrMN3 (hrP.mono hx48) (by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l8 hgo
  revert Γ3 hx2 hf1 hn2 hx3 hf2 hn3 hx4 hf3 hn4 hn5 hrSt2 hx6 hn6 hx7 hn7 hx8 hn8 hx18 hx48 hl1_8 hst9 hx9 hn9
    hrBody

resume_proof v_go_lamP_parts := by
  let goLamBody : Expr L.ζ 0 (((ps ++ [pm]) ++ [pn]).length + 1) :=
    Xh.fixGo P (exprSnoc pn (exprSnoc pm gE.wk).wk).wk
      (Xh.eagerApp (P.S (exprSnoc pn (exprSnoc pm (Expr.var (Fin.last ps.length))).wk).wk))
      (Xh.pair P (exprSnoc pn (exprSnoc pm (Expr.var (Fin.last ps.length))).wk).wk
        (exprSnoc pn (Expr.var (Fin.last (ps ++ [pm]).length))).wk)
      (.var (Fin.last ((ps ++ [pm]) ++ [pn]).length))
  have hrBody' : VRead L v9 S_drop g K₀ (((ps ++ [pm]) ++ [pn]) ++ [pp]) Γ3 body (exprSnoc pp goLamBody) := by
    have h1 : ∀ {m : Nat} (_ : ((ps ++ [pm]) ++ [pn]).length + 1 = m) (e0 e1 e2 e3 : Expr L.ζ 0 m),
        HEq e0 (exprSnoc pn (exprSnoc pm gE.wk).wk).wk →
        HEq e1 (exprSnoc pn (exprSnoc pm (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))).wk).wk →
        HEq e2 (exprSnoc pn (Expr.var (Fin.last (ps ++ [pm]).length) : Expr L.ζ 0 ((ps ++ [pm]).length + 1))).wk →
        HEq e3 (Expr.var (Fin.last ((ps ++ [pm]) ++ [pn]).length) : Expr L.ζ 0 (((ps ++ [pm]) ++ [pn]).length + 1)) →
        HEq (Xh.fixGo P e0 (Xh.eagerApp (P.S e1)) (Xh.pair P e1 e2) e3) goLamBody := by
      intro m hm e0 e1 e2 e3 h0 h1 h2 h3
      subst hm; obtain rfl := eq_of_heq h0; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; obtain rfl := eq_of_heq h3; rfl
    refine hrBody.cast_expr (eq_of_heq ((h1 (by simp) _ _ _ _ ?_ ?_ ?_ ?_).trans (exprSnoc_heq goLamBody).symm))
    all_goals simp [exprSnoc, eq_mpr_eq_cast]
  obtain ⟨hst10, hx10, hn10, hrLam1⟩ := v_lamP hst9 hf3 (hrSt2.mono (((hx6.trans hx7).trans hx8).trans hx9)) hrBody' l9 hlam1
  revert hst10 hx10 hn10 hrLam1

resume_proof v_go_lamP_parts := by
  let goLam1Body : Expr L.ζ 0 ((ps ++ [pm]).length + 1) :=
    Expr.lam (Xh.start P Fh (exprSnoc pm (Expr.var (Fin.last ps.length))).wk)
      (Xh.fixGo P (exprSnoc pm gE.wk).wk.wk
        (Xh.eagerApp (P.S (exprSnoc pm (Expr.var (Fin.last ps.length))).wk.wk))
        (Xh.pair P (exprSnoc pm (Expr.var (Fin.last ps.length))).wk.wk (.var (Fin.last (ps ++ [pm]).length).castSucc))
        (.var (Fin.last ((ps ++ [pm]).length + 1))))
  have hrLam1' : VRead L v10 S_drop g K₀ ((ps ++ [pm]) ++ [pn]) Γ2 body1 (exprSnoc pn goLam1Body) := by
    have h1 : ∀ {m : Nat} (_ : (ps ++ [pm]).length + 1 = m) (d1 : Expr L.ζ 0 m) (e0 e1 e2 e3 : Expr L.ζ 0 (m + 1)),
        HEq d1 (exprSnoc pm (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))).wk →
        HEq e0 (exprSnoc pm gE.wk).wk.wk →
        HEq e1 (exprSnoc pm (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))).wk.wk →
        HEq e2 (Expr.var (Fin.last (ps ++ [pm]).length).castSucc : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1)) →
        HEq e3 (Expr.var (Fin.last ((ps ++ [pm]).length + 1)) : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1)) →
        HEq (Expr.lam (Xh.start P Fh d1) (Xh.fixGo P e0 (Xh.eagerApp (P.S e1)) (Xh.pair P e1 e2) e3)) goLam1Body := by
      intro m hm d1 e0 e1 e2 e3 hd1 h0 h1 h2 h3
      subst hm; obtain rfl := eq_of_heq hd1
      obtain rfl := eq_of_heq h0; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; obtain rfl := eq_of_heq h3; rfl
    have hcast2 : HEq (exprSnoc pn (Expr.var (Fin.last (ps ++ [pm]).length) : Expr L.ζ 0 ((ps ++ [pm]).length + 1))).wk
        (Expr.var (Fin.last (ps ++ [pm]).length).castSucc : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1)) := by
      simpa using expr_wk_heq (by simp) (exprSnoc_heq (p := pn) (Expr.var (Fin.last (ps ++ [pm]).length) : Expr L.ζ 0 ((ps ++ [pm]).length + 1)))
    have hlast2 : HEq (Expr.var (Fin.last ((ps ++ [pm]) ++ [pn]).length) : Expr L.ζ 0 (((ps ++ [pm]) ++ [pn]).length + 1))
        (Expr.var (Fin.last ((ps ++ [pm]).length + 1)) : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1)) := by
      have hlast : ∀ {a : Nat} (_ : (ps ++ [pm]).length + 1 = a),
          HEq (Expr.var (Fin.last a) : Expr L.ζ 0 (a + 1))
            (Expr.var (Fin.last ((ps ++ [pm]).length + 1)) : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1)) := fun ha => by subst ha; rfl
      exact hlast (by simp)
    exact hrLam1.cast_expr (eq_of_heq ((h1 (by simp) _ _ _ _ _ (exprSnoc_heq _)
      (expr_wk_heq (by simp) (exprSnoc_heq _)) (expr_wk_heq (by simp) (exprSnoc_heq _))
      hcast2 hlast2).trans (exprSnoc_heq goLam1Body).symm))
  have hl1_10 : pm.val < v10.next.val := Nat.lt_of_lt_of_le hl1_8 (hx9.trans hx10).nextLe
  have hrN1_10 : VRead L v10 S_drop g K₀ (ps ++ [pm]) Γ1 nat P.N :=
    vread_wk_cast (D := P.N) (hrN.mono (((((hx2.trans hx3).trans hx4).trans hx48).trans hx9).trans hx10)) hf1 hl1_10 (by
      have h1 : ∀ {m : Nat} (_ : ps.length + 1 = m), HEq (P.N : Expr L.ζ 0 (ps.length + 1)) (P.N : Expr L.ζ 0 m) := fun hm => by subst hm; rfl
      have hwk : (P.N : Expr L.ζ 0 ps.length).wk = (P.N : Expr L.ζ 0 (ps.length + 1)) := by rw [expr_wk_eq_subst]; simp
      rw [hwk]; exact h1 (by simp))
  obtain ⟨hst11, hx11, hn11, hrLam2⟩ := v_lamP hst10 hf2 hrN1_10 hrLam1' l10 hlam2
  revert hst11 hx11 hn11 hrLam2

finish_proof v_go_lamP_parts := by
  let goLam2Body : Expr L.ζ 0 (ps.length + 1) :=
    Expr.lam P.N (Expr.lam (Xh.start P Fh (.var (Fin.last ps.length).castSucc))
      (Xh.fixGo P gE.wk.wk.wk (Xh.eagerApp (P.S (.var (Fin.last ps.length).castSucc.castSucc)))
        (Xh.pair P (.var (Fin.last ps.length).castSucc.castSucc) (.var (Fin.last (ps.length + 1)).castSucc))
        (.var (Fin.last (ps.length + 2)))))
  have hrLam2' : VRead L v11 S_drop g K₀ (ps ++ [pm]) Γ1 body2 (exprSnoc pm goLam2Body) := by
    have h1 : ∀ {m : Nat} (_ : ps.length + 1 = m) (d1 : Expr L.ζ 0 (m + 1)) (e0 e1 e2 e3 : Expr L.ζ 0 (m + 1 + 1)),
        HEq d1 (Expr.var (Fin.last ps.length).castSucc : Expr L.ζ 0 (ps.length + 1 + 1)) →
        HEq e0 gE.wk.wk.wk →
        HEq e1 (Expr.var (Fin.last ps.length).castSucc.castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) →
        HEq e2 (Expr.var (Fin.last (ps.length + 1)).castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) →
        HEq e3 (Expr.var (Fin.last (ps.length + 2)) : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) →
        HEq (Expr.lam P.N (Expr.lam (Xh.start P Fh d1) (Xh.fixGo P e0 (Xh.eagerApp (P.S e1)) (Xh.pair P e1 e2) e3))) goLam2Body := by
      intro m hm d1 e0 e1 e2 e3 hd1 h0 h1 h2 h3
      subst hm; obtain rfl := eq_of_heq hd1
      obtain rfl := eq_of_heq h0; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; obtain rfl := eq_of_heq h3; rfl
    have hd1 : HEq (exprSnoc pm (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))).wk
        (Expr.var (Fin.last ps.length).castSucc : Expr L.ζ 0 (ps.length + 1 + 1)) := by
      simpa using expr_wk_heq (by simp) (exprSnoc_heq (p := pm) (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1)))
    have he1 : HEq (exprSnoc pm (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))).wk.wk
        (Expr.var (Fin.last ps.length).castSucc.castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) := by
      simpa using expr_wk_heq (by simp) (expr_wk_heq (by simp) (exprSnoc_heq (p := pm) (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))))
    have he2 : HEq (Expr.var (Fin.last (ps ++ [pm]).length).castSucc : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1))
        (Expr.var (Fin.last (ps.length + 1)).castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) := by
      have hlast : ∀ {a : Nat} (_ : ps.length + 1 = a),
          HEq (Expr.var (Fin.last a).castSucc : Expr L.ζ 0 (a + 1 + 1))
            (Expr.var (Fin.last (ps.length + 1)).castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) := fun ha => by subst ha; rfl
      exact hlast (by simp)
    have he3 : HEq (Expr.var (Fin.last ((ps ++ [pm]).length + 1)) : Expr L.ζ 0 ((ps ++ [pm]).length + 1 + 1))
        (Expr.var (Fin.last (ps.length + 2)) : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) := by
      have hlast : ∀ {a : Nat} (_ : ps.length + 1 = a),
          HEq (Expr.var (Fin.last (a + 1)) : Expr L.ζ 0 (a + 1 + 1))
            (Expr.var (Fin.last (ps.length + 2)) : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) := fun ha => by subst ha; rfl
      exact hlast (by simp)
    exact hrLam2.cast_expr (eq_of_heq ((h1 (by simp) _ _ _ _ _ hd1
      (expr_wk_heq (by simp) (expr_wk_heq (by simp) (exprSnoc_heq _))) he1 he2 he3).trans (exprSnoc_heq goLam2Body).symm))
  obtain ⟨hst12, hx12, hn12, hrLam3⟩ := v_lamP hst11 hf1
    (hrN.mono ((((((hx2.trans hx3).trans hx4).trans hx48).trans (hx9.trans hx10)).trans hx11))) hrLam2' l11 hcall
  exact ⟨hst12, (((hx18.trans hx9).trans hx10).trans hx11).trans hx12,
    by rw [hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hrLam3⟩

/-- Twin `Verifier.go_lam`. Consumes 5 holes. -/
theorem v_go_lamP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv i : U32} {gE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE)
    (hnext : v.next.val + 5 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.go_lam v x f gv).eval
      (Twin.Body.Kernel.native.Verifier.go_lam v x f gv).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 5 ∧ VRead L w S_drop g K₀ ps Γ i (Xh.goLam P Fh gE) :=
  v_go_lamP_parts hst hW hX hF hg hnext legal hcall

start_proof v_fix_contextP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ctx : Array (U32 × U32) 4#usize} {args : Array U32 4#usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hnext : v.next.val + 12 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_context v x f).eval
      (Twin.Body.Kernel.native.Verifier.fix_context v x f).entry q = .ok (((ctx, args), w), rest)) :
    ∃ (pg gv pk k ps s phs hs nat sig fun_ty hs_ty : U32),
      VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 12 ∧
      ctx = Array.make 4#usize ([(pg, fun_ty), (pk, nat), (ps, sig), (phs, hs_ty)]) ∧
      args = Array.make 4#usize ([gv, k, s, hs]) ∧
      VTeles L w S_drop g K₀ ([(pg, fun_ty), (pk, nat), (ps, sig), (phs, hs_ty)] : List (U32 × U32)) (Xh.fixTele P Fh) ∧
      VTeles L w S_drop g K₀ ([(pk, nat), (ps, sig), (phs, hs_ty)] : List (U32 × U32))
        (tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))) ∧
      VRead L w S_drop g K₀ ([pg, pk, ps, phs]) (Xh.fixTele P Fh) gv (Model.Native.v (k := 4) 0) ∧
      VRead L w S_drop g K₀ ([pg, pk, ps, phs]) (Xh.fixTele P Fh) k (Model.Native.v (k := 4) 1) ∧
      VRead L w S_drop g K₀ ([pg, pk, ps, phs]) (Xh.fixTele P Fh) s (Model.Native.v (k := 4) 2) ∧
      VRead L w S_drop g K₀ ([pg, pk, ps, phs]) (Xh.fixTele P Fh) hs (Model.Native.v (k := 4) 3) ∧
      VRead L w S_drop g K₀ ([pk, ps, phs]) (tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))) k (Model.Native.v (k := 3) 0) ∧
      VRead L w S_drop g K₀ ([pk, ps, phs]) (tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))) s (Model.Native.v (k := 3) 1) ∧
      VRead L w S_drop g K₀ ([pk, ps, phs]) (tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))) hs (Model.Native.v (k := 3) 2) := by
  rw [Twin.Body.Kernel.native.Verifier.fix_context.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨fun_ty, v3⟩, _, hfty, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pg, gv⟩, v4⟩, _, hh1, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨⟨pk, k⟩, v5⟩, _, hh2, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨⟨ps, s⟩, v6⟩, _, hh3, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨⟨phs, hs⟩, v7⟩, _, hh4, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨ms, v8⟩, _, hms, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨sk, v9⟩, _, hsk, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨hs_ty, v10⟩, _, hlt, _, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨hRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hctxEq, hargsEq⟩ := Prod.mk.inj hRes
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrSig⟩ := v_sigP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) (hX.of_vext hx1) ⟨List.nodup_nil, by simp⟩ l1 hsig
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrFty⟩ := v_fun_tyP (ps := List.nil) (Γ := .nil) hst2 (hst.vworld_mono hW hx12) (hX.of_vext hx12) (hF.of_vext hx12)
    ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) l2 hfty
  obtain ⟨hst4, hx4, -, -, hn4, hl1, hrG⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Xh.funTy P Fh)
      hst3 ⟨List.nodup_nil, by simp⟩ (by rw [hn3, hn2, hn1]; omega) l3 hh1
  obtain ⟨hst5, hx5, -, hf2, hn5, hl2, hrK⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg]) (Γ := tele1 (Xh.funTy P Fh)) (D := P.N)
      hst4 ⟨by simp, by simpa using hl1⟩ (by rw [hn4, hn3, hn2, hn1]; omega) l4 hh2
  have hl1_5 : pg.val < v5.next.val := Nat.lt_of_lt_of_le hl1 hx5.nextLe
  have hnd2 : ([pg, pk] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  obtain ⟨hst6, hx6, -, hf3, hn6, hl3, hrS⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg, pk]) (Γ := tele2 (Xh.funTy P Fh) P.N) (D := Xh.sig P)
      hst5 ⟨hnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hh3
  have hl1_6 : pg.val < v6.next.val := Nat.lt_of_lt_of_le hl1_5 hx6.nextLe
  have hl2_6 : pk.val < v6.next.val := Nat.lt_of_lt_of_le hl2 hx6.nextLe
  have hnd3 : ([pg, pk, ps] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd2, List.nodup_singleton ps, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact hf3 (hEq ▸ ha)⟩
  revert l4 hh2 l5 hh3 l6 hs hh4 l7 hms l8 hsk l9 hs_ty hlt hctxEq hargsEq hn1 hrN hx2 hn2 hrSig hx12 hx3 hn3
    hrFty hst4 hx4 hn4 hrG hst5 hx5 hf2 hn5 hl2 hrK hnd2 hst6 hx6 hf3 hn6 hl3 hrS hl1_6 hl2_6 hnd3

resume_proof v_fix_contextP_parts := by
  obtain ⟨hst7, hx7, -, hf4, hn7, hl4, hrHs⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg, pk, ps]) (Γ := tele3 (Xh.funTy P Fh) P.N (Xh.sig P))
      (D := Fh.ltApp P (Xh.mu P (Model.Native.v (k := 3) 2)) (P.S (Model.Native.v (k := 3) 1)))
      hst6 ⟨hnd3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩ (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hh4
  -- Also build the 3-var views (dropping pg) for Check 4 (`recProofType`)!
  have hf3_k : ps ≠ pk := fun h => hf3 (by simp [h])
  have hf4_ks : phs ∉ ([pk, ps] : List U32) := fun h => hf4 (by simp at h ⊢; exact Or.inr h)
  have hnd2_ks : ([pk, ps] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa using hf3_k.symm, List.nodup_singleton _⟩
  have hnd3_ksh : ([pk, ps, phs] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd2_ks, List.nodup_singleton phs, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact hf4_ks (hEq ▸ ha)⟩
  obtain ⟨hst5', _, -, -, -, -, hrK_1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N)
      hst4 ⟨List.nodup_nil, by simp⟩ (by rw [hn4, hn3, hn2, hn1]; omega) l4 hh2
  obtain ⟨hst6', _, -, -, -, -, hrS_2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pk]) (Γ := tele1 P.N) (D := Xh.sig P)
      hst5 ⟨by simp, by simpa using hl2⟩ (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hh3
  obtain ⟨hst7', _, -, -, -, -, hrHs_3⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pk, ps]) (Γ := tele2 P.N (Xh.sig P))
      (D := Fh.ltApp P (Xh.mu P (Model.Native.v (k := 2) 1)) (P.S (Model.Native.v (k := 2) 0)))
      hst6 ⟨hnd2_ks, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hh4
  have hx17 := ((((hx12.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7
  have hrS3_7 : VRead L v7 S_drop g K₀ ([pg, pk, ps]) (tele3 (Xh.funTy P Fh) P.N (Xh.sig P)) s (Model.Native.v (k := 3) 2) :=
    hrS.mono hx7
  have hrS2_7 : VRead L v7 S_drop g K₀ ([pk, ps]) (tele2 P.N (Xh.sig P)) s (Model.Native.v (k := 2) 1) :=
    hrS_2.mono hx7
  obtain ⟨hst8, hx8, hn8, hrMs3⟩ := v_muP hst7 (hst.vworld_mono hW hx17) (hX.of_vext hx17) hrS3_7
    (by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l7 hms
  obtain ⟨_, _, _, hrMs2⟩ := v_muP hst7 (hst.vworld_mono hW hx17) (hX.of_vext hx17) hrS2_7
    (by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l7 hms
  have hx18 := hx17.trans hx8
  have hl3_8 : ps.val < v8.next.val := Nat.lt_of_lt_of_le hl3 (hx7.trans hx8).nextLe
  have hrK3_8 : VRead L v8 S_drop g K₀ ([pg, pk, ps]) (tele3 (Xh.funTy P Fh) P.N (Xh.sig P)) k (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrK.mono ((hx6.trans hx7).trans hx8)) hf3 hl3_8 (tele3 (Xh.funTy P Fh) P.N (Xh.sig P))
  revert hst5' hst6' hst7' hx7 hf4 hn7 hl4 hrHs hf3_k hf4_ks hrK_1 hrHs_3 hx17 hrS3_7 hrS2_7 hst8 hx8 hn8
    hrMs3 hrMs2 hx18 hl3_8 hrK3_8

resume_proof v_fix_contextP_parts := by
  have hrK2_8 : VRead L v8 S_drop g K₀ ([pk, ps]) (tele2 P.N (Xh.sig P)) k (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrK_1.mono ((hx6.trans hx7).trans hx8)) (by simpa using hf3_k) hl3_8 (tele2 P.N (Xh.sig P))
  obtain ⟨hst9, hx9, hn9, hrSK3⟩ := v_succP hst8 (hst.vworld_mono hW hx18) hrK3_8 l8 hsk
  obtain ⟨_, _, _, hrSK2⟩ := v_succP hst8 (hst.vworld_mono hW hx18) hrK2_8 l8 hsk
  have hx19 := hx18.trans hx9
  obtain ⟨hst10, hx10, hn10, hrHsTy3⟩ := v_ltP hst9 (hst.vworld_mono hW hx19) (hF.of_vext hx19) (hrMs3.mono hx9) hrSK3 l9 hlt
  obtain ⟨_, _, _, hrHsTy2⟩ := v_ltP hst9 (hst.vworld_mono hW hx19) (hF.of_vext hx19) (hrMs2.mono hx9) hrSK2 l9 hlt
  have hx7_10 := (hx8.trans hx9).trans hx10
  have hx1_10 := hx17.trans hx7_10
  have hl1_10 : pg.val < v10.next.val := Nat.lt_of_lt_of_le hl1_6 (hx7.trans hx7_10).nextLe
  have hl2_10 : pk.val < v10.next.val := Nat.lt_of_lt_of_le hl2_6 (hx7.trans hx7_10).nextLe
  have hl3_10 : ps.val < v10.next.val := Nat.lt_of_lt_of_le hl3 (hx7.trans hx7_10).nextLe
  have hl4_10 : phs.val < v10.next.val := Nat.lt_of_lt_of_le hl4 hx7_10.nextLe
  have hrN10 := hrN.mono ((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx7_10)
  have hrSig10 := hrSig.mono (((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx7_10)
  have hrFty10 := hrFty.mono ((((hx4.trans hx5).trans hx6).trans hx7).trans hx7_10)
  have htele4 : VTeles L v10 S_drop g K₀ ([(pg, fun_ty), (pk, nat), (ps, sig), (phs, hs_ty)] : List (U32 × U32)) (Xh.fixTele P Fh) :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hl1_10 hrFty10)
      (by simpa using hf2) hl2_10 (hrN10.wkClosedEq (tele1 (Xh.funTy P Fh)) (e1 := P.N) (List.nodup_singleton _) (by simpa using hl1_10)))
      (by simpa using hf3) hl3_10 (hrSig10.wkClosedEq (tele2 (Xh.funTy P Fh) P.N) (e1 := Xh.sig P) hnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)))
      (by simpa using hf4) hl4_10 hrHsTy3
  have htele3 : VTeles L v10 S_drop g K₀ ([(pk, nat), (ps, sig), (phs, hs_ty)] : List (U32 × U32))
      (tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))) :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hl2_10 hrN10)
      (by simpa using hf3_k) hl3_10 (hrSig10.wkClosedEq (tele1 P.N) (e1 := Xh.sig P) (List.nodup_singleton _) (by simpa using hl2_10)))
      (by simpa using hf4_ks) hl4_10 hrHsTy2
  have hrG4 : VRead L v10 S_drop g K₀ ([pg, pk, ps, phs]) (Xh.fixTele P Fh) gv (Model.Native.v (k := 4) 0) :=
    VRead.wkVar (VRead.wkVar (VRead.wkVar (hrG.mono (((hx5.trans hx6).trans hx7).trans hx7_10)) hf2 hl2_10
      (tele2 (Xh.funTy P Fh) P.N)) hf3 hl3_10 (tele3 (Xh.funTy P Fh) P.N (Xh.sig P))) hf4 hl4_10 (Xh.fixTele P Fh)
  have hrK4 : VRead L v10 S_drop g K₀ ([pg, pk, ps, phs]) (Xh.fixTele P Fh) k (Model.Native.v (k := 4) 1) :=
    VRead.wkVar (hrK3_8.mono (hx9.trans hx10)) hf4 hl4_10 (Xh.fixTele P Fh)
  revert hrK2_8 hx9 hn9 hst10 hx10 hn10 hx7_10 hx1_10 hl4_10 htele4 htele3 hrG4 hrK4

finish_proof v_fix_contextP_parts := by
  have hrS4 : VRead L v10 S_drop g K₀ ([pg, pk, ps, phs]) (Xh.fixTele P Fh) s (Model.Native.v (k := 4) 2) :=
    VRead.wkVar (hrS3_7.mono hx7_10) hf4 hl4_10 (Xh.fixTele P Fh)
  have hrHs4 : VRead L v10 S_drop g K₀ ([pg, pk, ps, phs]) (Xh.fixTele P Fh) hs (Model.Native.v (k := 4) 3) :=
    hrHs.mono hx7_10
  have hrK3' : VRead L v10 S_drop g K₀ ([pk, ps, phs])
      (tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))) k (Model.Native.v (k := 3) 0) :=
    VRead.wkVar (hrK2_8.mono (hx9.trans hx10)) hf4_ks hl4_10 _
  have hrS3' : VRead L v10 S_drop g K₀ ([pk, ps, phs])
      (tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))) s (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrS2_7.mono hx7_10) hf4_ks hl4_10 _
  have hrHs3' : VRead L v10 S_drop g K₀ ([pk, ps, phs])
      (tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))) hs (Model.Native.v (k := 3) 2) :=
    hrHs_3.mono hx7_10
  exact ⟨pg, gv, pk, k, ps, s, phs, hs, nat, sig, fun_ty, hs_ty, hst10, hx1_10,
    by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1],
    hctxEq.symm, hargsEq.symm, htele4, htele3, hrG4, hrK4, hrS4, hrHs4, hrK3', hrS3', hrHs3'⟩

/-- Twin `Verifier.fix_context`. Consumes 12 holes. -/
theorem v_fix_contextP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ctx : Array (U32 × U32) 4#usize} {args : Array U32 4#usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hnext : v.next.val + 12 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_context v x f).eval
      (Twin.Body.Kernel.native.Verifier.fix_context v x f).entry q = .ok (((ctx, args), w), rest)) :
    ∃ (pg gv pk k ps s phs hs nat sig fun_ty hs_ty : U32),
      VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 12 ∧
      ctx = Array.make 4#usize ([(pg, fun_ty), (pk, nat), (ps, sig), (phs, hs_ty)]) ∧
      args = Array.make 4#usize ([gv, k, s, hs]) ∧
      VTeles L w S_drop g K₀ ([(pg, fun_ty), (pk, nat), (ps, sig), (phs, hs_ty)] : List (U32 × U32)) (Xh.fixTele P Fh) ∧
      VTeles L w S_drop g K₀ ([(pk, nat), (ps, sig), (phs, hs_ty)] : List (U32 × U32))
        (tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))) ∧
      VRead L w S_drop g K₀ ([pg, pk, ps, phs]) (Xh.fixTele P Fh) gv (Model.Native.v (k := 4) 0) ∧
      VRead L w S_drop g K₀ ([pg, pk, ps, phs]) (Xh.fixTele P Fh) k (Model.Native.v (k := 4) 1) ∧
      VRead L w S_drop g K₀ ([pg, pk, ps, phs]) (Xh.fixTele P Fh) s (Model.Native.v (k := 4) 2) ∧
      VRead L w S_drop g K₀ ([pg, pk, ps, phs]) (Xh.fixTele P Fh) hs (Model.Native.v (k := 4) 3) ∧
      VRead L w S_drop g K₀ ([pk, ps, phs]) (tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))) k (Model.Native.v (k := 3) 0) ∧
      VRead L w S_drop g K₀ ([pk, ps, phs]) (tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))) s (Model.Native.v (k := 3) 1) ∧
      VRead L w S_drop g K₀ ([pk, ps, phs]) (tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))) hs (Model.Native.v (k := 3) 2) :=
  v_fix_contextP_parts hst hW hX hF hnext legal hcall

/-- Twin `Verifier.step_context` (at empty outer context). Consumes 8 holes. -/
theorem v_step_contextP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {Xh : FixHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {ctx : Array (U32 × U32) 3#usize} {args : Array U32 3#usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L x Xh) (hF : FuelMatch v S_drop g K₀ L f Fh)
    (hnext : v.next.val + 8 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.step_context v x f).eval
      (Twin.Body.Kernel.native.Verifier.step_context v x f).entry q = .ok (((ctx, args), w), rest)) :
    ∃ (pm m pn n pr r nat rt : U32),
      VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 8 ∧
      ctx = Array.make 3#usize ([(pm, nat), (pn, nat), (pr, rt)]) ∧
      args = Array.make 3#usize ([m, n, r]) ∧
      VTeles L w S_drop g K₀ ([(pm, nat), (pn, nat), (pr, rt)] : List (U32 × U32)) (Xh.stepCtx P Fh) ∧
      VRead L w S_drop g K₀ ([pm, pn, pr]) (Xh.stepCtx P Fh) m (Model.Native.v (k := 3) 0) ∧
      VRead L w S_drop g K₀ ([pm, pn, pr]) (Xh.stepCtx P Fh) n (Model.Native.v (k := 3) 1) ∧
      VRead L w S_drop g K₀ ([pm, pn, pr]) (Xh.stepCtx P Fh) r (Model.Native.v (k := 3) 2) := by
  rw [Twin.Body.Kernel.native.Verifier.step_context.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pm, m⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pn, n⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pr, r⟩, v4⟩, _, hh3, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨mn, v5⟩, _, hmn, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨rt, v6⟩, _, hrt, _, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨hRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hctxEq, hargsEq⟩ := Prod.mk.inj hRes
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, -, -, hn2, hl1, hrM⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst1 ⟨List.nodup_nil, by simp⟩ (by rw [hn1]; omega) l1 hh1
  obtain ⟨hst3, hx3, -, hf2, hn3, hl2, hrNvar⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm]) (Γ := tele1 P.N) (D := P.N) hst2 ⟨by simp, by simpa using hl1⟩ (by rw [hn2, hn1]; omega) l2 hh2
  have hl1_3 : pm.val < v3.next.val := Nat.lt_of_lt_of_le hl1 hx3.nextLe
  have hnd2 : ([pm, pn] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  obtain ⟨hst4, hx4, -, hf3, hn4, hl3, hrR⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm, pn]) (Γ := tele2 P.N P.N)
      (D := Xh.recTy P Fh (Xh.pair P (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1))) hst3
      ⟨hnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by rw [hn3, hn2, hn1]; omega) l3 hh3
  have hx14 := ((hx1.trans hx2).trans hx3).trans hx4
  have hl2_4 : pn.val < v4.next.val := Nat.lt_of_lt_of_le hl2 hx4.nextLe
  have hrM2_4 : VRead L v4 S_drop g K₀ ([pm, pn]) (tele2 P.N P.N) m (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrM.mono (hx3.trans hx4)) hf2 hl2_4 (tele2 P.N P.N)
  obtain ⟨hst5, hx5, hn5, hrMN⟩ := v_pairP hst4 (hst.vworld_mono hW hx14) (hX.of_vext hx14) hrM2_4 (hrNvar.mono hx4) l4 hmn
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrRt⟩ := v_rec_tyP hst5 (hst.vworld_mono hW hx15) (hX.of_vext hx15) (hF.of_vext hx15) hrMN
    (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hrt
  have hx46 := hx5.trans hx6
  have hl1_6 : pm.val < v6.next.val := Nat.lt_of_lt_of_le hl1_3 (hx4.trans hx46).nextLe
  have hl2_6 : pn.val < v6.next.val := Nat.lt_of_lt_of_le hl2_4 hx46.nextLe
  have hl3_6 : pr.val < v6.next.val := Nat.lt_of_lt_of_le hl3 hx46.nextLe
  have hrN6 := hrN.mono (((hx2.trans hx3).trans hx4).trans hx46)
  have htele : VTeles L v6 S_drop g K₀ ([(pm, nat), (pn, nat), (pr, rt)] : List (U32 × U32)) (Xh.stepCtx P Fh) :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hl1_6 hrN6)
      (by simpa using hf2) hl2_6 (hrN6.wkClosedEq (tele1 P.N) (e1 := P.N) (List.nodup_singleton _) (by simpa using hl1_6)))
      (by simpa using hf3) hl3_6 hrRt
  have hrM3 : VRead L v6 S_drop g K₀ ([pm, pn, pr]) (Xh.stepCtx P Fh) m (Model.Native.v (k := 3) 0) :=
    VRead.wkVar (hrM2_4.mono hx46) hf3 hl3_6 (Xh.stepCtx P Fh)
  have hrN3 : VRead L v6 S_drop g K₀ ([pm, pn, pr]) (Xh.stepCtx P Fh) n (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrNvar.mono (hx4.trans hx46)) hf3 hl3_6 (Xh.stepCtx P Fh)
  have hrR3 : VRead L v6 S_drop g K₀ ([pm, pn, pr]) (Xh.stepCtx P Fh) r (Model.Native.v (k := 3) 2) :=
    hrR.mono hx46
  exact ⟨pm, m, pn, n, pr, r, nat, rt, hst6, hx15.trans hx6,
    by rw [hn6, hn5, hn4, hn3, hn2, hn1], hctxEq.symm, hargsEq.symm, htele, hrM3, hrN3, hrR3⟩

start_proof v_bits_contextP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Xh : FixHeads L.E} {Fh : FuelHeads L.E}
    {ctx : Array (U32 × U32) 4#usize} {gv : U32} {args : Array U32 3#usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L b.x Xh) (hF : FuelMatch v S_drop g K₀ L b.f Fh)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_context v b).eval
      (Twin.Body.Kernel.native.Verifier.bits_context v b).entry q = .ok ((some (ctx, gv, args), w), rest)) :
    ∃ B, ∃ (pg pm m pn n pr r ba2 nat rt : U32),
      Bl = some B ∧ VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧
      ctx = Array.make 4#usize ([(pg, ba2), (pm, nat), (pn, nat), (pr, rt)]) ∧
      args = Array.make 3#usize ([m, n, r]) ∧
      VTeles L w S_drop g K₀ ([(pg, ba2), (pm, nat), (pn, nat), (pr, rt)] : List (U32 × U32)) (BitsHeads.bitsCtx P B Fh Xh) ∧
      VRead L w S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) gv (Model.Native.v (k := 4) 0) ∧
      VRead L w S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) m (Model.Native.v (k := 4) 1) ∧
      VRead L w S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) n (Model.Native.v (k := 4) 2) ∧
      VRead L w S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) r (Model.Native.v (k := 4) 3) := by
  rw [Twin.Body.Kernel.native.Verifier.bits_context.eq_body] at hcall
  obtain ⟨⟨o0, v1⟩, _, hba2, l1, hcall1⟩ := body_bind_legal legal hcall
  rcases o0 with _ | ba2
  · obtain ⟨fin, _⟩ := body_lift_ok hcall1; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨⟨pg, gv'⟩, v2⟩, _, hh0, l2, hcall2⟩ := body_bind_legal l1 hcall1
  obtain ⟨⟨⟨vars, args'⟩, v3⟩, _, hsc, _, hcall3⟩ := body_bind_legal l2 hcall2
  obtain ⟨fin, _⟩ := body_lift_ok hcall3
  dsimp only at fin
  obtain ⟨p0, hp0, fin⟩ := bind_eq_ok fin
  obtain ⟨p1, hp1, fin⟩ := bind_eq_ok fin
  obtain ⟨p2, hp2, fin⟩ := bind_eq_ok fin
  obtain ⟨hRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  have hRes' := Option.some.inj hRes
  obtain ⟨hctxEq, hrest⟩ := Prod.mk.inj hRes'
  obtain ⟨hgvEq, hargsEq⟩ := Prod.mk.inj hrest
  subst hgvEq
  obtain ⟨B, hBl, hst1, hx1, hn1, hrBa2⟩ := v_bool_arrow2P (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hba2
  subst hBl
  obtain ⟨hst2, hx2, -, -, hn2, hl0, hrG⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := BitsHeads.boolArrow2 B)
      hst1 ⟨List.nodup_nil, by simp⟩ (by rw [hn1]; omega) l1 hh0
  have hx12 := hx1.trans hx2
  -- Unfold `step_context` directly on top of `[pg]` so we get the 4-var telescope!
  rw [Twin.Body.Kernel.native.Verifier.step_context.eq_body] at hsc
  obtain ⟨⟨nat, v2a⟩, _, hnat, l2a, hsc⟩ := body_bind_legal l2 hsc
  obtain ⟨⟨⟨pm, m⟩, v2b⟩, _, hh1, l2b, hsc⟩ := body_bind_legal l2a hsc
  obtain ⟨⟨⟨pn, n⟩, v2c⟩, _, hh2, l2c, hsc⟩ := body_bind_legal l2b hsc
  obtain ⟨⟨⟨pr, r⟩, v2d⟩, _, hh3, l2d, hsc⟩ := body_bind_legal l2c hsc
  obtain ⟨⟨mn, v2e⟩, _, hmn, l2e, hsc⟩ := body_bind_legal l2d hsc
  obtain ⟨⟨rt, v2f⟩, _, hrt, _, hsc⟩ := body_bind_legal l2e hsc
  obtain ⟨fin2, _⟩ := body_lift_ok hsc
  obtain ⟨hScRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin2)
  obtain ⟨hvarsEq, hargs'Eq⟩ := Prod.mk.inj hScRes
  subst hvarsEq; subst hargs'Eq
  revert hX hF l2 hp0 hp1 hp2 hctxEq hargsEq hn1 hrBa2 hst2 hx2 hn2 hl0 hrG hx12 hnat l2a hh1 l2b hh2 l2c hh3
    l2d hmn l2e hrt

resume_proof v_bits_contextP_parts := by
  have hp0Eq : p0 = (pm, nat) := (by simpa [Array.index_usize, Array.make] using hp0 : (pm, nat) = p0).symm
  have hp1Eq : p1 = (pn, nat) := (by simpa [Array.index_usize, Array.make] using hp1 : (pn, nat) = p1).symm
  have hp2Eq : p2 = (pr, rt) := (by simpa [Array.index_usize, Array.make] using hp2 : (pr, rt) = p2).symm
  subst hp0Eq; subst hp1Eq; subst hp2Eq
  obtain ⟨hst2a, hx2a, hn2a, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst2 (hst.vworld_mono hW hx12) ⟨List.nodup_nil, by simp⟩ l2 hnat
  have hl0_a : pg.val < v2a.next.val := Nat.lt_of_lt_of_le hl0 hx2a.nextLe
  obtain ⟨hst2b, hx2b, -, hf1, hn2b, hl1, hrM⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg]) (Γ := tele1 (BitsHeads.boolArrow2 B)) (D := P.N)
      hst2a ⟨by simp, by simpa using hl0_a⟩ (by rw [hn2a, hn2, hn1]; omega) l2a hh1
  have hl0_b : pg.val < v2b.next.val := Nat.lt_of_lt_of_le hl0_a hx2b.nextLe
  have hnd2 : ([pg, pm] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf1, List.nodup_singleton _⟩
  obtain ⟨hst2c, hx2c, -, hf2, hn2c, hl2, hrNvar⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg, pm]) (Γ := tele2 (BitsHeads.boolArrow2 B) P.N) (D := P.N)
      hst2b ⟨hnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by rw [hn2b, hn2a, hn2, hn1]; omega) l2b hh2
  have hl0_c : pg.val < v2c.next.val := Nat.lt_of_lt_of_le hl0_b hx2c.nextLe
  have hl1_c : pm.val < v2c.next.val := Nat.lt_of_lt_of_le hl1 hx2c.nextLe
  have hnd3 : ([pg, pm, pn] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hnd2, List.nodup_singleton pn, fun a ha b hb => by simp at hb; subst hb; intro hEq; exact hf2 (hEq ▸ ha)⟩
  obtain ⟨hst2d, hx2d, -, hf3, hn2d, hl3, hrR⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg, pm, pn]) (Γ := tele3 (BitsHeads.boolArrow2 B) P.N P.N)
      (D := Xh.recTy P Fh (Xh.pair P (Model.Native.v (k := 3) 1) (Model.Native.v (k := 3) 2)))
      hst2c ⟨hnd3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩ (by rw [hn2c, hn2b, hn2a, hn2, hn1]; omega) l2c hh3
  have hx2_d := ((hx2a.trans hx2b).trans hx2c).trans hx2d
  have hx1_d := hx12.trans hx2_d
  have hl2_d : pn.val < v2d.next.val := Nat.lt_of_lt_of_le hl2 hx2d.nextLe
  have hrM3_d : VRead L v2d S_drop g K₀ ([pg, pm, pn]) (tele3 (BitsHeads.boolArrow2 B) P.N P.N) m (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrM.mono (hx2c.trans hx2d)) hf2 hl2_d (tele3 (BitsHeads.boolArrow2 B) P.N P.N)
  obtain ⟨hst2e, hx2e, hn2e, hrMN⟩ := v_pairP hst2d (hst.vworld_mono hW hx1_d) (hX.of_vext hx1_d) hrM3_d (hrNvar.mono hx2d) l2d hmn
  have hx1_e := hx1_d.trans hx2e
  obtain ⟨hst2f, hx2f, hn2f, hrRt⟩ := v_rec_tyP hst2e (hst.vworld_mono hW hx1_e) (hX.of_vext hx1_e) (hF.of_vext hx1_e) hrMN
    (by rw [hn2e, hn2d, hn2c, hn2b, hn2a, hn2, hn1]; omega) l2e hrt
  have hx_df := hx2e.trans hx2f
  have hx_af := ((hx2b.trans hx2c).trans hx2d).trans hx_df
  revert hx2a hn2a hrN hf1 hn2b hnd2 hf2 hn2c hrNvar hl0_c hl1_c hx2d hf3 hn2d hl3 hrR hl2_d hrM3_d hn2e hx1_e
    hst2f hx2f hn2f hrRt hx_df hx_af

finish_proof v_bits_contextP_parts := by
  have hl0_f : pg.val < v2f.next.val := Nat.lt_of_lt_of_le hl0_c (hx2d.trans hx_df).nextLe
  have hl1_f : pm.val < v2f.next.val := Nat.lt_of_lt_of_le hl1_c (hx2d.trans hx_df).nextLe
  have hl2_f : pn.val < v2f.next.val := Nat.lt_of_lt_of_le hl2_d hx_df.nextLe
  have hl3_f : pr.val < v2f.next.val := Nat.lt_of_lt_of_le hl3 hx_df.nextLe
  have hrBa2_f := hrBa2.mono (hx2.trans (hx2a.trans hx_af))
  have hrN_f := hrN.mono hx_af
  have htele : VTeles L v2f S_drop g K₀ ([(pg, ba2), (pm, nat), (pn, nat), (pr, rt)] : List (U32 × U32)) (BitsHeads.bitsCtx P B Fh Xh) :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hl0_f hrBa2_f)
      (by simpa using hf1) hl1_f (hrN_f.wkClosedEq (tele1 (BitsHeads.boolArrow2 B)) (e1 := P.N) (List.nodup_singleton _) (by simpa using hl0_f)))
      (by simpa using hf2) hl2_f (hrN_f.wkClosedEq (tele2 (BitsHeads.boolArrow2 B) P.N) (e1 := P.N) hnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)))
      (by simpa using hf3) hl3_f hrRt
  have hrG4 : VRead L v2f S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) gv' (Model.Native.v (k := 4) 0) :=
    VRead.wkVar (VRead.wkVar (VRead.wkVar (hrG.mono (hx2a.trans hx_af)) hf1 hl1_f
      (tele2 (BitsHeads.boolArrow2 B) P.N)) hf2 hl2_f (tele3 (BitsHeads.boolArrow2 B) P.N P.N)) hf3 hl3_f (BitsHeads.bitsCtx P B Fh Xh)
  have hrM4 : VRead L v2f S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) m (Model.Native.v (k := 4) 1) :=
    VRead.wkVar (hrM3_d.mono hx_df) hf3 hl3_f (BitsHeads.bitsCtx P B Fh Xh)
  have hrN4 : VRead L v2f S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) n (Model.Native.v (k := 4) 2) :=
    VRead.wkVar (hrNvar.mono (hx2d.trans hx_df)) hf3 hl3_f (BitsHeads.bitsCtx P B Fh Xh)
  have hrR4 : VRead L v2f S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) r (Model.Native.v (k := 4) 3) :=
    hrR.mono hx_df
  exact ⟨B, pg, pm, m, pn, n, pr, r, ba2, nat, rt, rfl, hst2f, hx1_e.trans hx2f,
    by rw [hn2f, hn2e, hn2d, hn2c, hn2b, hn2a, hn2, hn1],
    hctxEq.symm, hargsEq.symm, htele, hrG4, hrM4, hrN4, hrR4⟩

/-- Twin `Verifier.bits_context`. Consumes 9 holes. -/
theorem v_bits_contextP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Xh : FixHeads L.E} {Fh : FuelHeads L.E}
    {ctx : Array (U32 × U32) 4#usize} {gv : U32} {args : Array U32 3#usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L b.x Xh) (hF : FuelMatch v S_drop g K₀ L b.f Fh)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_context v b).eval
      (Twin.Body.Kernel.native.Verifier.bits_context v b).entry q = .ok ((some (ctx, gv, args), w), rest)) :
    ∃ B, ∃ (pg pm m pn n pr r ba2 nat rt : U32),
      Bl = some B ∧ VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧
      ctx = Array.make 4#usize ([(pg, ba2), (pm, nat), (pn, nat), (pr, rt)]) ∧
      args = Array.make 3#usize ([m, n, r]) ∧
      VTeles L w S_drop g K₀ ([(pg, ba2), (pm, nat), (pn, nat), (pr, rt)] : List (U32 × U32)) (BitsHeads.bitsCtx P B Fh Xh) ∧
      VRead L w S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) gv (Model.Native.v (k := 4) 0) ∧
      VRead L w S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) m (Model.Native.v (k := 4) 1) ∧
      VRead L w S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) n (Model.Native.v (k := 4) 2) ∧
      VRead L w S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) r (Model.Native.v (k := 4) 3) :=
  v_bits_contextP_parts hst hW hX hF hnext legal hcall
/-! ### 2B. Euclid and Bitwise builders (`step_abstraction`, `euclid_*`, `odd`, `bits_*`) -/

theorem v_step_abstractionP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E}
    {Xh : FixHeads L.E} {Fh : FuelHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {pm pn pr nat rt body i : U32}
    {bodyE : Expr L.ζ 0 (((ps ++ [pm]) ++ [pn]) ++ [pr]).length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hf1 : pm ∉ ps) (hf2 : pn ∉ ps ++ [pm]) (hf3 : pr ∉ (ps ++ [pm]) ++ [pn])
    (hrN : VRead L v S_drop g K₀ ps Γ nat P.N)
    (hrN1 : VRead L v S_drop g K₀ (ps ++ [pm])
      (by simpa [List.length_append] using Γ.snoc P.N) nat P.N)
    (hrRt : VRead L v S_drop g K₀ ((ps ++ [pm]) ++ [pn])
      (by simpa [List.length_append] using (Γ.snoc P.N).snoc P.N) rt
      (by
        simpa [List.length_append] using
          (Xh.recTy P Fh (Xh.pair P (.var (Fin.last ps.length).castSucc) (.var (Fin.last (ps.length + 1)))))))
    (hrBody : VRead L v S_drop g K₀ (((ps ++ [pm]) ++ [pn]) ++ [pr])
      (by
        simpa [List.length_append] using
          ((Γ.snoc P.N).snoc P.N).snoc
            (Xh.recTy P Fh (Xh.pair P (.var (Fin.last ps.length).castSucc) (.var (Fin.last (ps.length + 1))))))
      body bodyE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.step_abstraction v
        (Array.make 3#usize ([(pm, nat), (pn, nat), (pr, rt)])) body).eval
      (Twin.Body.Kernel.native.Verifier.step_abstraction v
        (Array.make 3#usize ([(pm, nat), (pn, nat), (pr, rt)])) body).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i
        (.lam P.N (.lam P.N
          (.lam (Xh.recTy P Fh (Xh.pair P (.var (Fin.last ps.length).castSucc) (.var (Fin.last (ps.length + 1)))))
            (by simpa [List.length_append] using bodyE)))) := by
  rw [Twin.Body.Kernel.native.Verifier.step_abstraction.eq_body] at hcall
  obtain ⟨a0, ha0, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨a1, ha1, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨a2, ha2, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨a3, ha3, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨a4, ha4, hcall⟩ := body_bind_lift_ok hcall
  have ha0Eq : a0 = (pm, nat) := (by simpa [Array.index_usize, Array.make] using ha0 : (pm, nat) = a0).symm
  have ha1Eq : a1 = (pm, nat) := (by simpa [Array.index_usize, Array.make] using ha1 : (pm, nat) = a1).symm
  have ha2Eq : a2 = (pn, nat) := (by simpa [Array.index_usize, Array.make] using ha2 : (pn, nat) = a2).symm
  have ha3Eq : a3 = (pr, rt) := (by simpa [Array.index_usize, Array.make] using ha3 : (pr, rt) = a3).symm
  have ha4Eq : a4 = (pr, rt) := (by simpa [Array.index_usize, Array.make] using ha4 : (pr, rt) = a4).symm
  subst ha0Eq; subst ha1Eq; subst ha2Eq; subst ha3Eq; subst ha4Eq
  obtain ⟨⟨e, v1⟩, _, hlam1, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨e1, v2⟩, _, hlam2, l2, hcall⟩ := body_bind_legal l1 hcall
  let D2 : Expr L.ζ 0 ((ps ++ [pm]) ++ [pn]).length := by
    simpa [List.length_append] using
      (Xh.recTy P Fh (Xh.pair P (.var (Fin.last ps.length).castSucc) (.var (Fin.last (ps.length + 1)))))
  let Γ1 : Metalean.Ctx L.ζ 0 0 (ps ++ [pm]).length := ctxSnoc Γ pm P.N
  let Γ2 : Metalean.Ctx L.ζ 0 0 ((ps ++ [pm]) ++ [pn]).length := ctxSnoc Γ1 pn P.N
  have hNheq : ∀ {a b : Nat} (h : a = b), HEq (P.N : Expr L.ζ 0 a) (P.N : Expr L.ζ 0 b) := fun h => by subst h; rfl
  have hΓ2Eq : (by simpa [List.length_append] using (Γ.snoc P.N).snoc P.N : Metalean.Ctx L.ζ 0 0 ((ps ++ [pm]) ++ [pn]).length) = Γ2 :=
    eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ ((Γ.snoc P.N).snoc P.N)).trans
      (ctxSnoc_heq.trans (ctx_snoc_heq (by simp) ctxSnoc_heq (hNheq (by simp)))).symm)
  let Γ3raw : Metalean.Ctx L.ζ 0 0 (ps.length + 1 + 1 + 1) :=
    ((Γ.snoc P.N).snoc P.N).snoc
      (Xh.recTy P Fh (Xh.pair P (.var (Fin.last ps.length).castSucc) (.var (Fin.last (ps.length + 1)))))
  have hΓ3Eq : (by simpa [List.length_append] using Γ3raw : Metalean.Ctx L.ζ 0 0 (((ps ++ [pm]) ++ [pn]) ++ [pr]).length) =
      ctxSnoc Γ2 pr D2 :=
    eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ Γ3raw).trans
      (ctxSnoc_heq.trans (ctx_snoc_heq (by simp)
        (ctxSnoc_heq.trans (ctx_snoc_heq (by simp) ctxSnoc_heq (hNheq (by simp))))
        (by simp [D2, eq_mpr_eq_cast]))).symm)
  let B2 : Expr L.ζ 0 (((ps ++ [pm]) ++ [pn]).length + 1) := by simpa [List.length_append] using bodyE
  have hrBody' : VRead L v S_drop g K₀ (((ps ++ [pm]) ++ [pn]) ++ [pr])
      (ctxSnoc Γ2 pr D2) body (exprSnoc pr B2) := by
    have hB : exprSnoc pr B2 = bodyE := eq_of_heq ((exprSnoc_heq B2).trans (by simp [B2, eq_mpr_eq_cast]))
    rw [hB, ← hΓ3Eq]; exact hrBody
  obtain ⟨hst1, hx1, hn1, hrE⟩ := v_lamP (Γ := Γ2) (dE := D2) (bE := B2) hst hf3 (hΓ2Eq ▸ hrRt) hrBody' legal hlam1
  let B1 : Expr L.ζ 0 ((ps ++ [pm]).length + 1) := by simpa [List.length_append] using Expr.lam D2 B2
  have hrE' : VRead L v1 S_drop g K₀ ((ps ++ [pm]) ++ [pn]) (ctxSnoc Γ1 pn P.N) e
      (exprSnoc pn B1) := by
    have hB : exprSnoc pn B1 = Expr.lam D2 B2 := eq_of_heq ((exprSnoc_heq B1).trans (by simp [B1, eq_mpr_eq_cast]))
    rw [hB]; exact hrE
  obtain ⟨hst2, hx2, hn2, hrE1⟩ := v_lamP (Γ := Γ1) (dE := P.N) (bE := B1) hst1 hf2 (hrN1.mono hx1) hrE' l1 hlam2
  have hx12 := hx1.trans hx2
  let B0 : Expr L.ζ 0 (ps.length + 1) :=
    .lam P.N (.lam (Xh.recTy P Fh (Xh.pair P (.var (Fin.last ps.length).castSucc) (.var (Fin.last (ps.length + 1)))))
      (by simpa [List.length_append] using bodyE))
  have hrE1' : VRead L v2 S_drop g K₀ (ps ++ [pm]) (ctxSnoc Γ pm P.N) e1
      (exprSnoc pm B0) := by
    have hlam_heq : ∀ {a b : Nat} (h : a = b) (d₁ : Expr L.ζ 0 a) (b₁ : Expr L.ζ 0 (a + 1))
        (d₂ : Expr L.ζ 0 b) (b₂ : Expr L.ζ 0 (b + 1)), HEq d₁ d₂ → HEq b₁ b₂ → HEq (Expr.lam d₁ b₁) (Expr.lam d₂ b₂) := by
      intro a b h d₁ b₁ d₂ b₂ hd hb; subst h; obtain rfl := eq_of_heq hd; obtain rfl := eq_of_heq hb; rfl
    have hB : exprSnoc pm B0 = Expr.lam P.N B1 := by
      refine eq_of_heq ((exprSnoc_heq B0).trans ?_)
      refine (hlam_heq (by simp) P.N B1 P.N _ (hNheq (by simp)) ?_).symm
      refine (by simp [B1, eq_mpr_eq_cast] : HEq B1 (Expr.lam D2 B2)).trans ?_
      exact hlam_heq (by simp) D2 B2 _ _ (by simp [D2, eq_mpr_eq_cast])
        ((by simp [B2, eq_mpr_eq_cast] : HEq B2 bodyE).trans (by simp : HEq _ bodyE).symm)
    rw [hB]; exact hrE1
  obtain ⟨hst3, hx3, hn3, hrE2⟩ := v_lamP (Γ := Γ) (dE := P.N) (bE := B0) hst2 hf1 (hrN.mono hx12) hrE1' l2 hcall
  exact ⟨hst3, hx12.trans hx3, by rw [hn3, hn2, hn1], hrE2⟩

theorem v_euclid_callP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {e : native.Euclid} {Xh : FixHeads L.E} {hMod hPrf : Expr L.ζ 0 0}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {m n r h i : U32} {mE nE rE hE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L e.x Xh)
    (hfMod : CFootprint (maskedNatFree v S_drop) g K₀ e.modulo) (hkMod : S_drop e.modulo = false) (hModH : DenotesHead L e.modulo 0 hMod)
    (hfPrf : CFootprint (maskedNatFree v S_drop) g K₀ e.proof) (hkPrf : S_drop e.proof = false) (hPrfH : DenotesHead L e.proof 0 hPrf)
    (hm : VRead L v S_drop g K₀ ps Γ m mE) (hn : VRead L v S_drop g K₀ ps Γ n nE)
    (hr : VRead L v S_drop g K₀ ps Γ r rE) (hh : VRead L v S_drop g K₀ ps Γ h hE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.euclid_call v e m n r h).eval
      (Twin.Body.Kernel.native.Verifier.euclid_call v e m n r h).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (EuclidHeads.call P Xh hMod hPrf mE nE rE hE) := by
  rw [Twin.Body.Kernel.native.Verifier.euclid_call.eq_body] at hcall
  obtain ⟨⟨nm, v1⟩, _, hnm, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨next, v2⟩, _, hnext, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨pc, v3⟩, _, hpc, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨lem, v4⟩, _, hlem, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨hst1, hx1, hn1, hrNM⟩ := v_app2P hst hfMod hkMod hModH hn hm legal hnm
  obtain ⟨hst2, hx2, hn2, hrNext⟩ := v_pairP hst1 (hst.vworld_mono hW hx1) (hX.of_vext hx1) hrNM (hm.mono hx1) l1 hnext
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrPc⟩ := v_cP hst2 ⟨hm.1, fun q hq => Nat.lt_of_lt_of_le (hm.2.1 q hq) hx12.nextLe⟩
    (cfootprint_of_vext hfPrf hx12) hkPrf hPrfH l2 hpc
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrLem⟩ := v_app3sP hst3 hrPc (hm.mono hx13) (hn.mono hx13) (hh.mono hx13) l3 hlem
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrRes⟩ := v_app2sP hst4 (hr.mono hx14) (hrNext.mono (hx3.trans hx4)) hrLem l4 hcall
  exact ⟨hst5, hx14.trans hx5, by rw [hn5, hn4, hn3, hn2, hn1], hrRes⟩

/-- Twin `Verifier.euclid_on_false`. Consumes 1 hole. -/
theorem v_euclid_on_falseP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {e : native.Euclid} {Lh : LogicHeads L.E} {Xh : FixHeads L.E} {hMod hPrf : Expr L.ζ 0 0}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {m n r i : U32} {mE nE rE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L e.l Lh) (hX : FixMatch v S_drop g K₀ L e.x Xh)
    (hfMod : CFootprint (maskedNatFree v S_drop) g K₀ e.modulo) (hkMod : S_drop e.modulo = false) (hModH : DenotesHead L e.modulo 0 hMod)
    (hfPrf : CFootprint (maskedNatFree v S_drop) g K₀ e.proof) (hkPrf : S_drop e.proof = false) (hPrfH : DenotesHead L e.proof 0 hPrf)
    (hm : VRead L v S_drop g K₀ ps Γ m mE) (hn : VRead L v S_drop g K₀ ps Γ n nE)
    (hr : VRead L v S_drop g K₀ ps Γ r rE)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.euclid_on_false v e m n r).eval
      (Twin.Body.Kernel.native.Verifier.euclid_on_false v e m n r).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧
      VRead L w S_drop g K₀ ps Γ i (EuclidHeads.onFalse P Lh Xh hMod hPrf mE nE rE) := by
  rw [Twin.Body.Kernel.native.Verifier.euclid_on_false.eq_body] at hcall
  obtain ⟨⟨zero, v1⟩, _, hzero, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨ph, h⟩, v2⟩, _, hh, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨m0, v3⟩, _, hm0, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨dom, v4⟩, _, hdom, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨body, v5⟩, _, hbody, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨hst1, hx1, hn1, hrZ⟩ := v_litP hst hW ⟨hm.1, hm.2.1⟩ legal hzero
  have hps1 : ps.Nodup ∧ ∀ q ∈ ps, q.val < v1.next.val := ⟨hm.1, fun q hq => Nat.lt_of_lt_of_le (hm.2.1 q hq) hx1.nextLe⟩
  let D : Expr L.ζ 0 ps.length := Lh.not (Xh.eqNat P mE (P.L 0))
  let Γ1 : Metalean.Ctx L.ζ 0 0 (ps ++ [ph]).length := by simpa [List.length_append] using Γ.snoc D
  obtain ⟨hst2, hx2, -, hf1, hn2, hl1, hrH⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := ps) (Γ := Γ) (D := D)
      hst1 hps1 (by rw [hn1]; omega) l1 hh
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrM0⟩ := v_eq_natP hst2 (hst.vworld_mono hW hx12) (hX.of_vext hx12) (hm.mono hx12) (hrZ.mono hx2) l2 hm0
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrDom⟩ := v_notP hst3 (hL.of_vext hx13) hrM0 l3 hdom
  have hx14 := hx13.trans hx4
  have hl1_4 : ph.val < v4.next.val := Nat.lt_of_lt_of_le hl1 (hx3.trans hx4).nextLe
  have hrM1 := VRead.wk (D := D) (hm.mono hx14) hf1 hl1_4
  have hrN1 := VRead.wk (D := D) (hn.mono hx14) hf1 hl1_4
  have hrR1 := VRead.wk (D := D) (hr.mono hx14) hf1 hl1_4
  have hrH1 : VRead L v4 S_drop g K₀ (ps ++ [ph]) Γ1 h (by simpa [List.length_append] using Expr.var (Fin.last ps.length)) :=
    hrH.mono (hx3.trans hx4)
  obtain ⟨hst5, hx5, hn5, hrBody⟩ := v_euclid_callP hst4 (hst.vworld_mono hW hx14) (hX.of_vext hx14)
    (cfootprint_of_vext hfMod hx14) hkMod hModH (cfootprint_of_vext hfPrf hx14) hkPrf hPrfH
    hrM1 hrN1 hrR1 hrH1 l4 hbody
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrLam⟩ := v_lamP (Γ := Γ) (dE := D)
    (bE := EuclidHeads.call P Xh hMod hPrf mE.wk nE.wk rE.wk (.var (Fin.last ps.length)))
    hst5 hf1 (hrDom.mono hx5)
    (by
      have h1 : ∀ {a : Nat} (ha : ps.length + 1 = a) (e1 e2 e3 e4 : Expr L.ζ 0 a),
          HEq e1 mE.wk → HEq e2 nE.wk → HEq e3 rE.wk → HEq e4 (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1)) →
          HEq (EuclidHeads.call P Xh hMod hPrf e1 e2 e3 e4)
            (EuclidHeads.call P Xh hMod hPrf mE.wk nE.wk rE.wk (.var (Fin.last ps.length))) := by
        intro a ha e1 e2 e3 e4 h1 h2 h3 h4
        subst ha; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; obtain rfl := eq_of_heq h3; obtain rfl := eq_of_heq h4; rfl
      have hB : (by simpa [List.length_append] using
          EuclidHeads.call P Xh hMod hPrf mE.wk nE.wk rE.wk (.var (Fin.last ps.length)) :
          Expr L.ζ 0 (ps ++ [ph]).length) =
        EuclidHeads.call P Xh hMod hPrf
          (by simpa [List.length_append] using mE.wk)
          (by simpa [List.length_append] using nE.wk)
          (by simpa [List.length_append] using rE.wk)
          (by simpa [List.length_append] using Expr.var (Fin.last ps.length)) :=
        eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ (EuclidHeads.call P Xh hMod hPrf mE.wk nE.wk rE.wk (.var (Fin.last ps.length)))).trans
          (h1 (by simp) _ _ _ _ (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast])).symm)
      rw [hB]; exact hrBody) l5 hcall
  exact ⟨hst6, hx15.trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1], hrLam⟩

/-- Twin `Verifier.euclid_body`. Consumes 1 hole. -/
theorem v_euclid_bodyP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {e : native.Euclid} {Lh : LogicHeads L.E} {Xh : FixHeads L.E} {hMod hPrf : Expr L.ζ 0 0}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {m n r i : U32} {mE nE rE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L e.l Lh) (hX : FixMatch v S_drop g K₀ L e.x Xh)
    (hfMod : CFootprint (maskedNatFree v S_drop) g K₀ e.modulo) (hkMod : S_drop e.modulo = false) (hModH : DenotesHead L e.modulo 0 hMod)
    (hfPrf : CFootprint (maskedNatFree v S_drop) g K₀ e.proof) (hkPrf : S_drop e.proof = false) (hPrfH : DenotesHead L e.proof 0 hPrf)
    (hm : VRead L v S_drop g K₀ ps Γ m mE) (hn : VRead L v S_drop g K₀ ps Γ n nE)
    (hr : VRead L v S_drop g K₀ ps Γ r rE)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.euclid_body v e m n r).eval
      (Twin.Body.Kernel.native.Verifier.euclid_body v e m n r).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧
      VRead L w S_drop g K₀ ps Γ i (EuclidHeads.body P Lh Xh hMod hPrf mE nE rE) := by
  rw [Twin.Body.Kernel.native.Verifier.euclid_body.eq_body] at hcall
  obtain ⟨⟨zero, v1⟩, _, hzero, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨m0, v2⟩, _, hm0, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨d, v3⟩, _, hd, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨t, v4⟩, _, ht, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨f, v5⟩, _, hf, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨hst1, hx1, hn1, hrZ⟩ := v_litP hst hW ⟨hm.1, hm.2.1⟩ legal hzero
  obtain ⟨hst2, hx2, hn2, hrM0⟩ := v_eq_natP hst1 (hst.vworld_mono hW hx1) (hX.of_vext hx1) (hm.mono hx1) hrZ l1 hm0
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrD⟩ := v_app2P hst2 (cfootprint_of_vext hX.footDecEqNat hx12) hX.keptDecEqNat hX.decEqNat
    (hm.mono hx12) (hrZ.mono hx2) l2 hd
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrT⟩ := v_konstP hst3 (hrM0.mono hx3) (hn.mono hx13) l3 ht
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrF⟩ := v_euclid_on_falseP hst4 (hst.vworld_mono hW hx14)
    (hL.of_vext hx14) (hX.of_vext hx14) (cfootprint_of_vext hfMod hx14) hkMod hModH
    (cfootprint_of_vext hfPrf hx14) hkPrf hPrfH (hm.mono hx14) (hn.mono hx14) (hr.mono hx14)
    (by rw [hn4, hn3, hn2, hn1]; omega) l4 hf
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrRes⟩ := v_diteP hst5 (hst.vworld_mono hW hx15) (hL.of_vext hx15)
    (hrM0.mono ((hx3.trans hx4).trans hx5)) (hrD.mono (hx4.trans hx5)) (hrT.mono hx5) hrF l5 hcall
  exact ⟨hst6, hx15.trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1], hrRes⟩

/-- Twin `Verifier.euclid_lam` (at empty context; closed term). Consumes 9 holes. -/
theorem v_euclid_lamP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {e : native.Euclid} {Lh : LogicHeads L.E} {Fh : FuelHeads L.E} {Xh : FixHeads L.E}
    {hMod hPrf : Expr L.ζ 0 0} {i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L e.l Lh) (hF : FuelMatch v S_drop g K₀ L e.f Fh)
    (hX : FixMatch v S_drop g K₀ L e.x Xh)
    (hfMod : CFootprint (maskedNatFree v S_drop) g K₀ e.modulo) (hkMod : S_drop e.modulo = false) (hModH : DenotesHead L e.modulo 0 hMod)
    (hfPrf : CFootprint (maskedNatFree v S_drop) g K₀ e.proof) (hkPrf : S_drop e.proof = false) (hPrfH : DenotesHead L e.proof 0 hPrf)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.euclid_lam v e).eval
      (Twin.Body.Kernel.native.Verifier.euclid_lam v e).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧
      VRead L w S_drop g K₀ List.nil .nil i (EuclidHeads.lam P Lh Fh Xh hMod hPrf) := by
  rw [Twin.Body.Kernel.native.Verifier.euclid_lam.eq_body] at hcall
  obtain ⟨⟨⟨vars, a⟩, v1⟩, _, hsc, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨m, hmIdx, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨n, hnIdx, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨r, hrIdx, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨body, v2⟩, _, hbody, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨pm, m', pn, n', pr, r', nat, rt, hst1, hx1, hn1, hvarsEq, haEq, htele, hrM, hrN, hrR⟩ :=
    v_step_contextP hst hW hX hF (by omega) legal hsc
  subst hvarsEq; subst haEq
  have hmEq : m = m' := (by simpa [Array.index_usize, Array.make] using hmIdx : m' = m).symm
  have hnEq : n = n' := (by simpa [Array.index_usize, Array.make] using hnIdx : n' = n).symm
  have hrEq : r = r' := (by simpa [Array.index_usize, Array.make] using hrIdx : r' = r).symm
  subst hmEq; subst hnEq; subst hrEq
  obtain ⟨hst2, hx2, hn2, hrBody⟩ := v_euclid_bodyP hst1 (hst.vworld_mono hW hx1)
    (hL.of_vext hx1) (hX.of_vext hx1) (cfootprint_of_vext hfMod hx1) hkMod hModH
    (cfootprint_of_vext hfPrf hx1) hkPrf hPrfH hrM hrN hrR (by omega) l1 hbody
  have htele2 := htele.mono hx2
  obtain ⟨htele2', hf3, hl3, hrRt⟩ := vteles_snoc_inv (ctx := [(pm, nat), (pn, nat)]) (Γ := tele2 P.N P.N) htele2
  obtain ⟨htele1', hf2, hl2, hrNat1⟩ := vteles_snoc_inv (ctx := [(pm, nat)]) (Γ := tele1 P.N) htele2'
  obtain ⟨_, _, hl1, hrNat0⟩ := vteles_snoc_inv (ctx := []) (Γ := .nil) htele1'
  obtain ⟨hst3, hx3, hn3, hrLam⟩ :=
    v_step_abstractionP (ps := List.nil) (Γ := .nil) (Xh := Xh) (Fh := Fh)
      hst2 (by simp) (by simpa using hf2) (by simpa using hf3) hrNat0 hrNat1 hrRt
      (by exact hrBody) l2 hcall
  exact ⟨hst3, (hx1.trans hx2).trans hx3, by rw [hn3, hn2, hn1], hrLam⟩

theorem v_oddP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Xh : FixHeads L.E} {Bh : BitsHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {e i : U32} {eE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L b.x Xh) (hB : BitsMatch v S_drop g K₀ L b Bh)
    (he : VRead L v S_drop g K₀ ps Γ e eE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.odd v b e).eval
      (Twin.Body.Kernel.native.Verifier.odd v b e).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (Bh.odd P Xh eE) := by
  rw [Twin.Body.Kernel.native.Verifier.odd.eq_body] at hcall
  obtain ⟨⟨one, v1⟩, _, hone, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨two, v2⟩, _, htwo, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨em, v3⟩, _, hem, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨p, v4⟩, _, hp, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨d, v5⟩, _, hd, l5, hcall⟩ := body_bind_legal l4 hcall
  have hps : ps.Nodup ∧ ∀ q ∈ ps, q.val < v.next.val := ⟨he.1, he.2.1⟩
  obtain ⟨hst1, hx1, hn1, hrOne⟩ := v_litP hst hW hps legal hone
  obtain ⟨hst2, hx2, hn2, hrTwo⟩ := v_litP hst1 (hst.vworld_mono hW hx1)
    ⟨hps.1, fun q hq => Nat.lt_of_lt_of_le (hps.2 q hq) hx1.nextLe⟩ l1 htwo
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrEm⟩ := v_app2P hst2 (cfootprint_of_vext hB.footMod hx12) hB.keptMod hB.mod
    (he.mono hx12) hrTwo l2 hem
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrP⟩ := v_eq_natP hst3 (hst.vworld_mono hW hx13) (hX.of_vext hx13)
    hrEm (hrOne.mono (hx2.trans hx3)) l3 hp
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrD⟩ := v_app2P hst4 (cfootprint_of_vext hX.footDecEqNat hx14) hX.keptDecEqNat hX.decEqNat
    (hrEm.mono hx4) (hrOne.mono ((hx2.trans hx3).trans hx4)) l4 hd
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrRes⟩ := v_app2P hst5 (cfootprint_of_vext hB.footDecide hx15) hB.keptDecide hB.decide
    (hrP.mono hx5) hrD l5 hcall
  exact ⟨hst6, hx15.trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1], hrRes⟩

/-- The selected argument slice is the only difference between the two extracted branches.
The slice conversion consumes no replies. -/
private theorem bitwiseProofBranch {α : Type} (takesM : Bool) (n m h : U32)
    {k : Slice U32 → Leap.Host.Occurrence.Body pureSignature α}
    {q rest : Cursor pureSignature} {result : α} :
    let branch :=
      if takesM then (Leap.Host.Occurrence.Body.lift (lift (Array.make 3#usize ([n, m, h])).to_slice)).bind k
      else (Leap.Host.Occurrence.Body.lift (lift (Array.make 2#usize ([n, h])).to_slice)).bind k
    let selected := k (bitwiseProofArgs takesM n m h)
    branch.eval branch.entry q = .ok (result, rest) → selected.eval selected.entry q = .ok (result, rest) := by
  dsimp only
  cases takesM <;> intro run
  all_goals
    obtain ⟨s, hs, hrun⟩ := body_bind_lift_ok run
    cases Result.ok_injective hs
    exact hrun

/-- The step and its typing check apply the same proof to the same selection of operands. -/
private theorem v_bits_proofP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {b : native.Bits} {Bh : BitsHeads L.E}
    {pc n m h i : U32} {nE mE hE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hpc : VRead L v S_drop g K₀ ps Γ pc (Model.Native.w Bh.proof))
    (hn : VRead L v S_drop g K₀ ps Γ n nE) (hm : VRead L v S_drop g K₀ ps Γ m mE)
    (hh : VRead L v S_drop g K₀ ps Γ h hE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v pc (bitwiseProofArgs b.proof_takes_m n m h)).eval
      (Twin.Body.Kernel.native.Verifier.app v pc (bitwiseProofArgs b.proof_takes_m n m h)).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (Bh.proofApp nE mE hE) := by
  unfold BitsHeads.proofApp
  rw [hB.proofShape]
  cases hs : b.proof_takes_m <;> rw [hs] at hcall
  · exact v_app2sP (h := rfl) hst hpc hn hh legal hcall
  · exact v_app3sP (h := rfl) hst hpc hn hm hh legal hcall

theorem v_bits_stepP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Lh : LogicHeads L.E} {Xh : FixHeads L.E} {Bh : BitsHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv n m r h i : U32} {gE nE mE rE hE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L b.l Lh) (hX : FixMatch v S_drop g K₀ L b.x Xh)
    (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE) (hn : VRead L v S_drop g K₀ ps Γ n nE)
    (hm : VRead L v S_drop g K₀ ps Γ m mE) (hr : VRead L v S_drop g K₀ ps Γ r rE)
    (hh : VRead L v S_drop g K₀ ps Γ h hE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_step v b gv (Array.make 4#usize ([n, m, r, h]))).eval
      (Twin.Body.Kernel.native.Verifier.bits_step v b gv (Array.make 4#usize ([n, m, r, h]))).entry q =
      .ok ((some i, w), rest)) :
    ∃ B, Bl = some B ∧ VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (Bh.step P B Lh Xh gE nE mE rE hE) := by
  rw [Twin.Body.Kernel.native.Verifier.bits_step.eq_body] at hcall
  obtain ⟨n', hn', hcall1⟩ := body_bind_lift_ok hcall
  obtain ⟨m', hm', hcall2⟩ := body_bind_lift_ok hcall1
  obtain ⟨r', hr', hcall3⟩ := body_bind_lift_ok hcall2
  obtain ⟨h', hh', hcall4⟩ := body_bind_lift_ok hcall3
  have hnEq : n' = n := (by simpa [Array.index_usize, Array.make] using hn' : n = n').symm
  have hmEq : m' = m := (by simpa [Array.index_usize, Array.make] using hm' : m = m').symm
  have hrEq : r' = r := (by simpa [Array.index_usize, Array.make] using hr' : r = r').symm
  have hhEq : h' = h := (by simpa [Array.index_usize, Array.make] using hh' : h = h').symm
  subst n'; subst m'; subst r'; subst h'
  obtain ⟨⟨one, v1⟩, _, hone, l1, hcall⟩ := body_bind_legal legal hcall4
  obtain ⟨⟨two, v2⟩, _, htwo, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨n2, v3⟩, _, hn2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨m2, v4⟩, _, hm2, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨next, v5⟩, _, hnext, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨pc, v6⟩, _, hpc, l6, hcall⟩ := body_bind_legal l5 hcall
  replace hcall := bitwiseProofBranch b.proof_takes_m n m h hcall
  obtain ⟨⟨lem, v7⟩, _, hlem, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨call, v8⟩, _, hcal, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨on_, v9⟩, _, hon, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨om, v10⟩, _, hom, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨t, v11⟩, _, ht, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨⟨twice, v12⟩, _, htw, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨⟨odd_case, v13⟩, _, hodd, l13, hcall⟩ := body_bind_legal l12 hcall
  have hps : ps.Nodup ∧ ∀ q ∈ ps, q.val < v.next.val := ⟨hg.1, hg.2.1⟩
  obtain ⟨hst1, hx1, hn1, hrOne⟩ := v_litP hst hW hps legal hone
  obtain ⟨hst2, hx2, hn2', hrTwo⟩ := v_litP hst1 (hst.vworld_mono hW hx1)
    ⟨hps.1, fun q hq => Nat.lt_of_lt_of_le (hps.2 q hq) hx1.nextLe⟩ l1 htwo
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrN2⟩ := v_app2P hst2 (cfootprint_of_vext hB.footDiv hx12) hB.keptDiv hB.div
    (hn.mono hx12) hrTwo l2 hn2
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrM2⟩ := v_app2P hst3 (cfootprint_of_vext hB.footDiv hx13) hB.keptDiv hB.div
    (hm.mono hx13) (hrTwo.mono hx3) l3 hm2
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrNext⟩ := v_pairP hst4 (hst.vworld_mono hW hx14) (hX.of_vext hx14)
    (hrN2.mono hx4) hrM2 l4 hnext
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrPc⟩ := v_cP hst5 ⟨hps.1, fun q hq => Nat.lt_of_lt_of_le (hps.2 q hq) hx15.nextLe⟩
    (cfootprint_of_vext hB.footProof hx15) hB.keptProof hB.proof l5 hpc
  have hx16 := hx15.trans hx6
  obtain ⟨hst7, hx7, hn7, hrLem⟩ := v_bits_proofP hst6 (hB.of_vext hx16) hrPc
    (hn.mono hx16) (hm.mono hx16) (hh.mono hx16) l6 hlem
  have hx17 := hx16.trans hx7
  obtain ⟨hst8, hx8, hn8, hrCall⟩ := v_app2sP hst7 (hr.mono hx17) (hrNext.mono (hx6.trans hx7)) hrLem l7 hcal
  have hx18 := hx17.trans hx8
  obtain ⟨hst9, hx9, hn9, hrOn⟩ := v_oddP hst8 (hst.vworld_mono hW hx18) (hX.of_vext hx18) (hB.of_vext hx18)
    (hn.mono hx18) l8 hon
  have hx19 := hx18.trans hx9
  obtain ⟨hst10, hx10, hn10, hrOm⟩ := v_oddP hst9 (hst.vworld_mono hW hx19) (hX.of_vext hx19) (hB.of_vext hx19)
    (hm.mono hx19) l9 hom
  have hx1_10 := hx19.trans hx10
  obtain ⟨hst11, hx11, hn11, hrT⟩ := v_app2sP hst10 (hg.mono hx1_10) (hrOn.mono hx10) hrOm l10 ht
  have hx1_11 := hx1_10.trans hx11
  obtain ⟨hst12, hx12', hn12, hrTw⟩ := v_app2P hst11 (cfootprint_of_vext hB.footAdd hx1_11) hB.keptAdd hB.add
    (hrCall.mono ((hx9.trans hx10).trans hx11)) (hrCall.mono ((hx9.trans hx10).trans hx11)) l11 htw
  have hx1_12 := hx1_11.trans hx12'
  obtain ⟨hst13, hx13', hn13, hrOdd⟩ := v_app2P hst12 (cfootprint_of_vext hB.footAdd hx1_12) hB.keptAdd hB.add
    hrTw (hrOne.mono ((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans
      ((hx9.trans hx10).trans hx11)).trans hx12')) l12 hodd
  have hx1_13 := hx1_12.trans hx13'
  obtain ⟨B, hBl, hst14, hx14', hn14, hrRes⟩ := v_if_trueP hst13 (hst.vworld_mono hW hx1_13)
    (hL.of_vext hx1_13) (hX.of_vext hx1_13) (hrT.mono (hx12'.trans hx13')) hrOdd (hrTw.mono hx13') l13 hcall
  exact ⟨B, hBl, hst14, hx1_13.trans hx14',
    by rw [hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2', hn1], hrRes⟩

start_proof v_bits_rightP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Lh : LogicHeads L.E} {Xh : FixHeads L.E} {Bh : BitsHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv n m r h i : U32} {gE nE mE rE hE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L b.l Lh) (hX : FixMatch v S_drop g K₀ L b.x Xh)
    (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE) (hn : VRead L v S_drop g K₀ ps Γ n nE)
    (hm : VRead L v S_drop g K₀ ps Γ m mE) (hr : VRead L v S_drop g K₀ ps Γ r rE)
    (hh : VRead L v S_drop g K₀ ps Γ h hE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_right v b gv (Array.make 4#usize ([n, m, r, h]))).eval
      (Twin.Body.Kernel.native.Verifier.bits_right v b gv (Array.make 4#usize ([n, m, r, h]))).entry q =
      .ok ((some i, w), rest)) :
    ∃ B, Bl = some B ∧ VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (Bh.right P B Lh Xh gE nE mE rE hE) := by
  rw [Twin.Body.Kernel.native.Verifier.bits_right.eq_body] at hcall
  obtain ⟨n', hn', hcall1⟩ := body_bind_lift_ok hcall
  obtain ⟨m', hm', hcall2⟩ := body_bind_lift_ok hcall1
  obtain ⟨r', hr', hcall3⟩ := body_bind_lift_ok hcall2
  obtain ⟨h', hh', hcall4⟩ := body_bind_lift_ok hcall3
  have hnEq : n' = n := (by simpa [Array.index_usize, Array.make] using hn' : n = n').symm
  have hmEq : m' = m := (by simpa [Array.index_usize, Array.make] using hm' : m = m').symm
  have hrEq : r' = r := (by simpa [Array.index_usize, Array.make] using hr' : r = r').symm
  have hhEq : h' = h := (by simpa [Array.index_usize, Array.make] using hh' : h = h').symm
  subst n'; subst m'; subst r'; subst h'
  obtain ⟨⟨z0, v1⟩, _, hzero, l1, hcall⟩ := body_bind_legal legal hcall4
  obtain ⟨⟨o0, v2⟩, _, htr, l2, hcall⟩ := body_bind_legal l1 hcall
  rcases o0 with _ | tr
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨o1, v3⟩, _, hfl, l3, hcall⟩ := body_bind_legal l2 hcall
  rcases o1 with _ | fl
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨m0, v4⟩, _, hm0, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨d, v5⟩, _, hd, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨t, v6⟩, _, ht, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨o2, v7⟩, _, hift, l7, hcall⟩ := body_bind_legal l6 hcall
  rcases o2 with _ | val2
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨o3, v8⟩, _, hst_, l8, hcall⟩ := body_bind_legal l7 hcall
  rcases o3 with _ | val3
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨res, v9⟩, _, hcd, _, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨hRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  cases Option.some.inj hRes
  have hps : ps.Nodup ∧ ∀ q ∈ ps, q.val < v.next.val := ⟨hg.1, hg.2.1⟩
  obtain ⟨hst1, hx1, hn1, hrZ⟩ := v_litP (Γ := Γ) hst hW hps legal hzero
  obtain ⟨B, hBl, hst2, hx2, hn2, hrTr⟩ := v_bool_litP (Γ := Γ) hst1 (hst.vworld_mono hW hx1)
    ⟨hps.1, fun q hq => Nat.lt_of_lt_of_le (hps.2 q hq) hx1.nextLe⟩ l1 htr
  subst hBl
  have hx12 := hx1.trans hx2
  revert hL hX hB hn hm hr hh l2 hfl l3 hm0 l4 hd l5 ht l6 hift l7 hst_ l8 hcd hps hn1 hrZ hst2 hx2 hn2 hrTr
    hx12

finish_proof v_bits_rightP_parts := by
  obtain ⟨B', hB', hst3, hx3, hn3, hrFl⟩ := v_bool_litP (Γ := Γ) hst2 (hst.vworld_mono hW hx12)
    ⟨hps.1, fun q hq => Nat.lt_of_lt_of_le (hps.2 q hq) hx12.nextLe⟩ l2 hfl
  cases Option.some.inj hB'
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrM0⟩ := v_eq_natP hst3 (hst.vworld_mono hW hx13) (hX.of_vext hx13)
    (hm.mono hx13) (hrZ.mono (hx2.trans hx3)) l3 hm0
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrD⟩ := v_app2P hst4 (cfootprint_of_vext hX.footDecEqNat hx14) hX.keptDecEqNat hX.decEqNat
    (hm.mono hx14) (hrZ.mono ((hx2.trans hx3).trans hx4)) l4 hd
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrT⟩ := v_app2sP hst5 (hg.mono hx15)
    (hrTr.mono ((hx3.trans hx4).trans hx5)) (hrFl.mono (hx4.trans hx5)) l5 ht
  have hx16 := hx15.trans hx6
  obtain ⟨B'', hB'', hst7, hx7, hn7, hrVal2⟩ := v_if_trueP hst6 (hst.vworld_mono hW hx16)
    (hL.of_vext hx16) (hX.of_vext hx16) hrT (hn.mono hx16) (hrZ.mono ((((hx2.trans hx3).trans hx4).trans hx5).trans hx6)) l6 hift
  cases Option.some.inj hB''
  have hx17 := hx16.trans hx7
  obtain ⟨B''', hB''', hst8, hx8, hn8, hrVal3⟩ := v_bits_stepP hst7 (hst.vworld_mono hW hx17)
    (hL.of_vext hx17) (hX.of_vext hx17) (hB.of_vext hx17)
    (hg.mono hx17) (hn.mono hx17) (hm.mono hx17) (hr.mono hx17) (hh.mono hx17) l7 hst_
  cases Option.some.inj hB'''
  have hx18 := hx17.trans hx8
  obtain ⟨hst9, hx9, hn9, hrCd⟩ := v_cditeP hst8 (hst.vworld_mono hW hx18) (hL.of_vext hx18)
    (hrM0.mono (((hx5.trans hx6).trans hx7).trans hx8))
    (hrD.mono ((hx6.trans hx7).trans hx8)) (hrVal2.mono hx8) hrVal3 l8 hcd
  exact ⟨B, rfl, hst9, hx18.trans hx9,
    by rw [hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hrCd⟩

theorem v_bits_rightP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Lh : LogicHeads L.E} {Xh : FixHeads L.E} {Bh : BitsHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv n m r h i : U32} {gE nE mE rE hE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L b.l Lh) (hX : FixMatch v S_drop g K₀ L b.x Xh)
    (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE) (hn : VRead L v S_drop g K₀ ps Γ n nE)
    (hm : VRead L v S_drop g K₀ ps Γ m mE) (hr : VRead L v S_drop g K₀ ps Γ r rE)
    (hh : VRead L v S_drop g K₀ ps Γ h hE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_right v b gv (Array.make 4#usize ([n, m, r, h]))).eval
      (Twin.Body.Kernel.native.Verifier.bits_right v b gv (Array.make 4#usize ([n, m, r, h]))).entry q =
      .ok ((some i, w), rest)) :
    ∃ B, Bl = some B ∧ VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (Bh.right P B Lh Xh gE nE mE rE hE) :=
  v_bits_rightP_parts hst hW hL hX hB hg hn hm hr hh legal hcall

/-- Twin `Verifier.bits_on_false`. Consumes 1 hole. -/
theorem v_bits_on_falseP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Lh : LogicHeads L.E} {Xh : FixHeads L.E} {Bh : BitsHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv n m r i : U32} {gE nE mE rE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L b.l Lh) (hX : FixMatch v S_drop g K₀ L b.x Xh)
    (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE) (hn : VRead L v S_drop g K₀ ps Γ n nE)
    (hm : VRead L v S_drop g K₀ ps Γ m mE) (hr : VRead L v S_drop g K₀ ps Γ r rE)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_on_false v b gv (Array.make 3#usize ([n, m, r]))).eval
      (Twin.Body.Kernel.native.Verifier.bits_on_false v b gv (Array.make 3#usize ([n, m, r]))).entry q =
      .ok ((some i, w), rest)) :
    ∃ B, Bl = some B ∧ VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧
      VRead L w S_drop g K₀ ps Γ i (Bh.onFalse P B Lh Xh gE nE mE rE) := by
  rw [Twin.Body.Kernel.native.Verifier.bits_on_false.eq_body] at hcall
  obtain ⟨n', hn', hcall1⟩ := body_bind_lift_ok hcall
  obtain ⟨m', hm', hcall2⟩ := body_bind_lift_ok hcall1
  obtain ⟨r', hr', hcall3⟩ := body_bind_lift_ok hcall2
  have hnEq : n' = n := (by simpa [Array.index_usize, Array.make] using hn' : n = n').symm
  have hmEq : m' = m := (by simpa [Array.index_usize, Array.make] using hm' : m = m').symm
  have hrEq : r' = r := (by simpa [Array.index_usize, Array.make] using hr' : r = r').symm
  subst n'; subst m'; subst r'
  obtain ⟨⟨z0, v1⟩, _, hzero, l1, hcall⟩ := body_bind_legal legal hcall3
  obtain ⟨⟨⟨ph, h⟩, v2⟩, _, hh, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨n0, v3⟩, _, hn0, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨dom, v4⟩, _, hdom, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨o0, v5⟩, _, hbr, l5, hcall⟩ := body_bind_legal l4 hcall
  cases o0 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some val =>
  obtain ⟨⟨res, v6⟩, _, hlam, _, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨hRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  cases Option.some.inj hRes
  obtain ⟨hst1, hx1, hn1, hrZ⟩ := v_litP hst hW ⟨hg.1, hg.2.1⟩ legal hzero
  have hps1 : ps.Nodup ∧ ∀ q ∈ ps, q.val < v1.next.val := ⟨hg.1, fun q hq => Nat.lt_of_lt_of_le (hg.2.1 q hq) hx1.nextLe⟩
  let D : Expr L.ζ 0 ps.length := Lh.not (Xh.eqNat P nE (P.L 0))
  let Γ1 : Metalean.Ctx L.ζ 0 0 (ps ++ [ph]).length := by simpa [List.length_append] using Γ.snoc D
  obtain ⟨hst2, hx2, -, hf1, hn2, hl1, hrH⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := ps) (Γ := Γ) (D := D)
      hst1 hps1 (by rw [hn1]; omega) l1 hh
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrN0⟩ := v_eq_natP hst2 (hst.vworld_mono hW hx12) (hX.of_vext hx12) (hn.mono hx12) (hrZ.mono hx2) l2 hn0
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrDom⟩ := v_notP hst3 (hL.of_vext hx13) hrN0 l3 hdom
  have hx14 := hx13.trans hx4
  have hl1_4 : ph.val < v4.next.val := Nat.lt_of_lt_of_le hl1 (hx3.trans hx4).nextLe
  have hrG1 := VRead.wk (D := D) (hg.mono hx14) hf1 hl1_4
  have hrN1 := VRead.wk (D := D) (hn.mono hx14) hf1 hl1_4
  have hrM1 := VRead.wk (D := D) (hm.mono hx14) hf1 hl1_4
  have hrR1 := VRead.wk (D := D) (hr.mono hx14) hf1 hl1_4
  have hrH1 : VRead L v4 S_drop g K₀ (ps ++ [ph]) Γ1 h (by simpa [List.length_append] using Expr.var (Fin.last ps.length)) :=
    hrH.mono (hx3.trans hx4)
  obtain ⟨B, hBl, hst5, hx5, hn5, hrBody⟩ := v_bits_rightP hst4 (hst.vworld_mono hW hx14)
    (hL.of_vext hx14) (hX.of_vext hx14) (hB.of_vext hx14) hrG1 hrN1 hrM1 hrR1 hrH1 l4 hbr
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrLam⟩ := v_lamP (Γ := Γ) (dE := D)
    (bE := Bh.right P B Lh Xh gE.wk nE.wk mE.wk rE.wk (.var (Fin.last ps.length)))
    hst5 hf1 (hrDom.mono hx5)
    (by
      let R0 : Expr L.ζ 0 (ps.length + 1) :=
        Bh.right P B Lh Xh gE.wk nE.wk mE.wk rE.wk (.var (Fin.last ps.length))
      have h1 : ∀ {a : Nat} (ha : ps.length + 1 = a) (e0 e1 e2 e3 e4 : Expr L.ζ 0 a),
          HEq e0 gE.wk → HEq e1 nE.wk → HEq e2 mE.wk → HEq e3 rE.wk → HEq e4 (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1)) →
          HEq (Bh.right P B Lh Xh e0 e1 e2 e3 e4) R0 := by
        intro a ha e0 e1 e2 e3 e4 h0 h1 h2 h3 h4
        subst ha; obtain rfl := eq_of_heq h0; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; obtain rfl := eq_of_heq h3; obtain rfl := eq_of_heq h4; rfl
      have hB : (by simpa [List.length_append] using R0 : Expr L.ζ 0 (ps ++ [ph]).length) =
        Bh.right P B Lh Xh
          (by simpa [List.length_append] using gE.wk)
          (by simpa [List.length_append] using nE.wk)
          (by simpa [List.length_append] using mE.wk)
          (by simpa [List.length_append] using rE.wk)
          (by simpa [List.length_append] using Expr.var (Fin.last ps.length)) :=
        eq_of_heq ((by simp [eq_mpr_eq_cast] : HEq _ R0).trans
          (h1 (by simp) _ _ _ _ _ (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast])).symm)
      rw [hB]; exact hrBody) l5 hlam
  exact ⟨B, hBl, hst6, hx15.trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1], hrLam⟩

start_proof v_bits_bodyP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Lh : LogicHeads L.E} {Xh : FixHeads L.E} {Bh : BitsHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv n m r i : U32} {gE nE mE rE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L b.l Lh) (hX : FixMatch v S_drop g K₀ L b.x Xh)
    (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE) (hn : VRead L v S_drop g K₀ ps Γ n nE)
    (hm : VRead L v S_drop g K₀ ps Γ m mE) (hr : VRead L v S_drop g K₀ ps Γ r rE)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_body v b gv (Array.make 3#usize ([n, m, r]))).eval
      (Twin.Body.Kernel.native.Verifier.bits_body v b gv (Array.make 3#usize ([n, m, r]))).entry q =
      .ok ((some i, w), rest)) :
    ∃ B, Bl = some B ∧ VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧
      VRead L w S_drop g K₀ ps Γ i (Bh.body P B Lh Xh gE nE mE rE) := by
  rw [Twin.Body.Kernel.native.Verifier.bits_body.eq_body] at hcall
  obtain ⟨n', hn', hcall1⟩ := body_bind_lift_ok hcall
  obtain ⟨m', hm', hcall2⟩ := body_bind_lift_ok hcall1
  obtain ⟨r', hr', hcall3⟩ := body_bind_lift_ok hcall2
  have hnEq : n' = n := (by simpa [Array.index_usize, Array.make] using hn' : n = n').symm
  have hmEq : m' = m := (by simpa [Array.index_usize, Array.make] using hm' : m = m').symm
  have hrEq : r' = r := (by simpa [Array.index_usize, Array.make] using hr' : r = r').symm
  subst n'; subst m'; subst r'
  obtain ⟨⟨z0, v1⟩, _, hzero, l1, hcall⟩ := body_bind_legal legal hcall3
  obtain ⟨⟨o0, v2⟩, _, htr, l2, hcall⟩ := body_bind_legal l1 hcall
  rcases o0 with _ | tr
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨o1, v3⟩, _, hfl, l3, hcall⟩ := body_bind_legal l2 hcall
  rcases o1 with _ | fl
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨n0, v4⟩, _, hn0, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨d, v5⟩, _, hd, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨t, v6⟩, _, ht, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨o2, v7⟩, _, hift, l7, hcall⟩ := body_bind_legal l6 hcall
  rcases o2 with _ | val2
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨t1, v8⟩, _, ht1, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨o3, v9⟩, _, hof, l9, hcall⟩ := body_bind_legal l8 hcall
  rcases o3 with _ | val3
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨res, v10⟩, _, hdt, _, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨hRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  cases Option.some.inj hRes
  have hps : ps.Nodup ∧ ∀ q ∈ ps, q.val < v.next.val := ⟨hg.1, hg.2.1⟩
  obtain ⟨hst1, hx1, hn1, hrZ⟩ := v_litP (Γ := Γ) hst hW hps legal hzero
  obtain ⟨B, hBl, hst2, hx2, hn2, hrTr⟩ := v_bool_litP (Γ := Γ) hst1 (hst.vworld_mono hW hx1)
    ⟨hps.1, fun q hq => Nat.lt_of_lt_of_le (hps.2 q hq) hx1.nextLe⟩ l1 htr
  subst hBl
  have hx12 := hx1.trans hx2
  obtain ⟨B', hB', hst3, hx3, hn3, hrFl⟩ := v_bool_litP (Γ := Γ) hst2 (hst.vworld_mono hW hx12)
    ⟨hps.1, fun q hq => Nat.lt_of_lt_of_le (hps.2 q hq) hx12.nextLe⟩ l2 hfl
  revert hnext hL hX hB hn hm hr l3 hn0 l4 hd l5 ht l6 hift l7 ht1 l8 hof l9 hdt hn1 hrZ hx2 hn2 hrTr hx12 hB'
    hst3 hx3 hn3 hrFl

finish_proof v_bits_bodyP_parts := by
  cases Option.some.inj hB'
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrN0⟩ := v_eq_natP hst3 (hst.vworld_mono hW hx13) (hX.of_vext hx13)
    (hn.mono hx13) (hrZ.mono (hx2.trans hx3)) l3 hn0
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrD⟩ := v_app2P hst4 (cfootprint_of_vext hX.footDecEqNat hx14) hX.keptDecEqNat hX.decEqNat
    (hn.mono hx14) (hrZ.mono ((hx2.trans hx3).trans hx4)) l4 hd
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrT⟩ := v_app2sP hst5 (hg.mono hx15)
    (hrFl.mono (hx4.trans hx5)) (hrTr.mono ((hx3.trans hx4).trans hx5)) l5 ht
  have hx16 := hx15.trans hx6
  obtain ⟨B'', hB'', hst7, hx7, hn7, hrVal2⟩ := v_if_trueP hst6 (hst.vworld_mono hW hx16)
    (hL.of_vext hx16) (hX.of_vext hx16) hrT (hm.mono hx16) (hrZ.mono ((((hx2.trans hx3).trans hx4).trans hx5).trans hx6)) l6 hift
  cases Option.some.inj hB''
  have hx17 := hx16.trans hx7
  obtain ⟨hst8, hx8, hn8, hrT1⟩ := v_konstP hst7 (hrN0.mono ((hx5.trans hx6).trans hx7)) hrVal2 l7 ht1
  have hx18 := hx17.trans hx8
  obtain ⟨B''', hB''', hst9, hx9, hn9, hrVal3⟩ := v_bits_on_falseP hst8 (hst.vworld_mono hW hx18)
    (hL.of_vext hx18) (hX.of_vext hx18) (hB.of_vext hx18)
    (hg.mono hx18) (hn.mono hx18) (hm.mono hx18) (hr.mono hx18)
    (by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l8 hof
  cases Option.some.inj hB'''
  have hx19 := hx18.trans hx9
  obtain ⟨hst10, hx10, hn10, hrDt⟩ := v_diteP hst9 (hst.vworld_mono hW hx19) (hL.of_vext hx19)
    (hrN0.mono ((((hx5.trans hx6).trans hx7).trans hx8).trans hx9))
    (hrD.mono (((hx6.trans hx7).trans hx8).trans hx9)) (hrT1.mono hx9) hrVal3 l9 hdt
  exact ⟨B, rfl, hst10, hx19.trans hx10,
    by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hrDt⟩

/-- Twin `Verifier.bits_body`. Consumes 1 hole. -/
theorem v_bits_bodyP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Lh : LogicHeads L.E} {Xh : FixHeads L.E} {Bh : BitsHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv n m r i : U32} {gE nE mE rE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L b.l Lh) (hX : FixMatch v S_drop g K₀ L b.x Xh)
    (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE) (hn : VRead L v S_drop g K₀ ps Γ n nE)
    (hm : VRead L v S_drop g K₀ ps Γ m mE) (hr : VRead L v S_drop g K₀ ps Γ r rE)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_body v b gv (Array.make 3#usize ([n, m, r]))).eval
      (Twin.Body.Kernel.native.Verifier.bits_body v b gv (Array.make 3#usize ([n, m, r]))).entry q =
      .ok ((some i, w), rest)) :
    ∃ B, Bl = some B ∧ VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧
      VRead L w S_drop g K₀ ps Γ i (Bh.body P B Lh Xh gE nE mE rE) :=
  v_bits_bodyP_parts hst hW hL hX hB hg hn hm hr hnext legal hcall

start_proof v_bits_lamP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Lh : LogicHeads L.E} {Fh : FuelHeads L.E} {Xh : FixHeads L.E}
    {Bh : BitsHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv i : U32} {gE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L b.l Lh) (hF : FuelMatch v S_drop g K₀ L b.f Fh)
    (hX : FixMatch v S_drop g K₀ L b.x Xh) (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_lam v b gv).eval
      (Twin.Body.Kernel.native.Verifier.bits_lam v b gv).entry q = .ok ((some i, w), rest)) :
    ∃ B, Bl = some B ∧ VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧
      VRead L w S_drop g K₀ ps Γ i (Bh.lam P B Lh Fh Xh gE) := by
  rw [Twin.Body.Kernel.native.Verifier.bits_lam.eq_body] at hcall
  obtain ⟨⟨⟨vars, args⟩, v1⟩, _, hsc, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨o0, v2⟩, _, hbody, l2, hcall⟩ := body_bind_legal l1 hcall
  rcases o0 with _ | val
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨res, v3⟩, _, habs, _, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨hRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  cases Option.some.inj hRes
  -- Unfold `step_context` on top of `ps`
  rw [Twin.Body.Kernel.native.Verifier.step_context.eq_body] at hsc
  obtain ⟨⟨nat, va⟩, _, hnat, la, hsc⟩ := body_bind_legal legal hsc
  obtain ⟨⟨⟨pm, m⟩, vb⟩, _, hh1, lb, hsc⟩ := body_bind_legal la hsc
  obtain ⟨⟨⟨pn, n⟩, vc⟩, _, hh2, lc, hsc⟩ := body_bind_legal lb hsc
  obtain ⟨⟨⟨pr, r⟩, vd⟩, _, hh3, ld, hsc⟩ := body_bind_legal lc hsc
  obtain ⟨⟨mn, ve⟩, _, hmn, le, hsc⟩ := body_bind_legal ld hsc
  obtain ⟨⟨rt, vf⟩, _, hrt, _, hsc⟩ := body_bind_legal le hsc
  obtain ⟨fin2, _⟩ := body_lift_ok hsc
  obtain ⟨hScRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin2)
  obtain ⟨hvarsEq, hargsEq⟩ := Prod.mk.inj hScRes
  subst hvarsEq; subst hargsEq
  have hps : ps.Nodup ∧ ∀ q ∈ ps, q.val < v.next.val := ⟨hg.1, hg.2.1⟩
  revert hnext hst hW hL hF hX hB l1 hbody l2 habs hnat la hh1 lb hh2 lc hh3 ld hmn le hrt hps

resume_proof v_bits_lamP_parts := by
  obtain ⟨hsta, hxa, hna, hrN⟩ := v_natP (ps := ps) (Γ := Γ) hst hW hps legal hnat
  have hpsa : ps.Nodup ∧ ∀ q ∈ ps, q.val < va.next.val := ⟨hps.1, fun q hq => Nat.lt_of_lt_of_le (hps.2 q hq) hxa.nextLe⟩
  let Γ1 : Metalean.Ctx L.ζ 0 0 (ps ++ [pm]).length := ctxSnoc Γ pm P.N
  obtain ⟨hstb, hxb, -, hf1, hnb, hl1, hrM⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := ps) (Γ := Γ) (D := P.N) hsta hpsa (by rw [hna]; omega) la hh1
  have hpsb : (ps ++ [pm]).Nodup ∧ ∀ q ∈ ps ++ [pm], q.val < vb.next.val :=
    ⟨List.nodup_append.mpr ⟨hps.1, List.nodup_singleton _, fun x hx y hy => by simp at hy; subst hy; intro heq; exact hf1 (heq ▸ hx)⟩,
     fun q hq => by simp at hq; rcases hq with hq | rfl; exact Nat.lt_of_lt_of_le (hpsa.2 q hq) hxb.nextLe; exact hl1⟩
  let Γ2 : Metalean.Ctx L.ζ 0 0 ((ps ++ [pm]) ++ [pn]).length := ctxSnoc Γ1 pn P.N
  obtain ⟨hstc, hxc, -, hf2, hnc, hl2, hrNvar⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := ps ++ [pm]) (Γ := Γ1) (D := P.N) hstb hpsb (by rw [hnb, hna]; omega) lb hh2
  have hpsc : ((ps ++ [pm]) ++ [pn]).Nodup ∧ ∀ q ∈ (ps ++ [pm]) ++ [pn], q.val < vc.next.val :=
    ⟨List.nodup_append.mpr ⟨hpsb.1, List.nodup_singleton _, fun x hx y hy => by simp at hy; subst hy; intro heq; exact hf2 (heq ▸ hx)⟩,
     fun q hq => by simp at hq; rcases hq with hq | rfl | rfl; exact Nat.lt_of_lt_of_le (hpsb.2 q (by simp [hq])) hxc.nextLe
                    exact Nat.lt_of_lt_of_le hl1 hxc.nextLe; exact hl2⟩
  let D2 : Expr L.ζ 0 ((ps ++ [pm]) ++ [pn]).length := by
    simpa [List.length_append] using
      (Xh.recTy P Fh (Xh.pair P (.var (Fin.last ps.length).castSucc) (.var (Fin.last (ps.length + 1)))))
  let Γ3 : Metalean.Ctx L.ζ 0 0 (((ps ++ [pm]) ++ [pn]) ++ [pr]).length := ctxSnoc Γ2 pr D2
  obtain ⟨hstd, hxd, -, hf3, hnd, hl3, hrR⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := (ps ++ [pm]) ++ [pn]) (Γ := Γ2) (D := D2)
      hstc hpsc (by rw [hnc, hnb, hna]; omega) lc hh3
  have hx1d := ((hxa.trans hxb).trans hxc).trans hxd
  have hl2_d : pn.val < vd.next.val := Nat.lt_of_lt_of_le hl2 hxd.nextLe
  have hrM2_d : VRead L vd S_drop g K₀ ((ps ++ [pm]) ++ [pn]) Γ2 m
      (by simpa [List.length_append] using Expr.var (Fin.last ps.length).castSucc) := by
    refine vread_wk_cast (D := P.N) (hrM.mono (hxc.trans hxd)) hf2 hl2_d ?_
    have hwk : HEq (exprSnoc pm (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))).wk
        (Expr.var (Fin.last ps.length).castSucc : Expr L.ζ 0 (ps.length + 1 + 1)) := by
      simpa using expr_wk_heq (by simp) (exprSnoc_heq (p := pm) (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1)))
    exact hwk.trans (by simp [eq_mpr_eq_cast] : HEq _ (Expr.var (Fin.last ps.length).castSucc : Expr L.ζ 0 (ps.length + 1 + 1))).symm
  have hrN2_d : VRead L vd S_drop g K₀ ((ps ++ [pm]) ++ [pn]) Γ2 n
      (by simpa [List.length_append] using Expr.var (Fin.last (ps.length + 1))) := by
    have h1 := hrNvar.mono hxd
    have hlast : ∀ {a : Nat} (_ : ps.length + 1 = a),
        HEq (Expr.var (Fin.last a) : Expr L.ζ 0 (a + 1))
          (Expr.var (Fin.last (ps.length + 1)) : Expr L.ζ 0 (ps.length + 1 + 1)) := by
      intro a ha; subst ha; rfl
    exact h1.cast_expr (eq_of_heq (((by simp [eq_mpr_eq_cast] : HEq _ (Expr.var (Fin.last (ps ++ [pm]).length) : Expr L.ζ 0 ((ps ++ [pm]).length + 1))).trans
      (hlast (by simp))).trans (by simp [eq_mpr_eq_cast] : HEq _ (Expr.var (Fin.last (ps.length + 1)) : Expr L.ζ 0 (ps.length + 1 + 1))).symm))
  revert Γ3 hna hrN hxb hf1 hnb hl1 hxc hf2 hnc hstd hxd hf3 hnd hl3 hrR hx1d hl2_d hrM2_d hrN2_d

resume_proof v_bits_lamP_parts := by
  obtain ⟨hste, hxe, hne, hrMN⟩ := v_pairP hstd (hst.vworld_mono hW hx1d) (hX.of_vext hx1d) hrM2_d hrN2_d ld hmn
  have hx1e := hx1d.trans hxe
  obtain ⟨hstf, hxf, hnf, hrRt⟩ := v_rec_tyP hste (hst.vworld_mono hW hx1e) (hX.of_vext hx1e) (hF.of_vext hx1e) hrMN
    (by rw [hne, hnd, hnc, hnb, hna]; omega) le hrt
  have hxdf := hxe.trans hxf
  have hx1f := hx1d.trans hxdf
  have hl1_f : pm.val < vf.next.val := Nat.lt_of_lt_of_le hl1 ((hxc.trans hxd).trans hxdf).nextLe
  have hl2_f : pn.val < vf.next.val := Nat.lt_of_lt_of_le hl2_d hxdf.nextLe
  have hl3_f : pr.val < vf.next.val := Nat.lt_of_lt_of_le hl3 hxdf.nextLe
  have hrG3 : VRead L vf S_drop g K₀ (((ps ++ [pm]) ++ [pn]) ++ [pr]) Γ3 gv
      (by simpa [List.length_append] using gE.wk.wk.wk) := by
    refine vread_wk_cast (D := D2) (VRead.wk (D := P.N) (VRead.wk (D := P.N) (hg.mono hx1f) hf1 hl1_f) hf2 hl2_f) hf3 hl3_f ?_
    exact (expr_wk_heq (by simp) (exprSnoc_heq _)).trans
      ((expr_wk_heq (by simp) (expr_wk_heq (by simp) (exprSnoc_heq _))).trans
        (by simp [eq_mpr_eq_cast] : HEq _ gE.wk.wk.wk).symm)
  have hrM3 : VRead L vf S_drop g K₀ (((ps ++ [pm]) ++ [pn]) ++ [pr]) Γ3 m
      (by simpa [List.length_append] using Expr.var (Fin.last ps.length).castSucc.castSucc) := by
    refine vread_wk_cast (D := D2) (hrM2_d.mono hxdf) hf3 hl3_f ?_
    have hwk : HEq (by simpa [List.length_append] using Expr.var (Fin.last ps.length).castSucc : Expr L.ζ 0 ((ps ++ [pm]) ++ [pn]).length).wk
        (Expr.var (Fin.last ps.length).castSucc.castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) := by
      simpa using expr_wk_heq (by simp) (by simp : HEq _ (Expr.var (Fin.last ps.length).castSucc : Expr L.ζ 0 (ps.length + 1 + 1)))
    exact hwk.trans (by simp [eq_mpr_eq_cast] : HEq _ (Expr.var (Fin.last ps.length).castSucc.castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1))).symm
  have hrN3 : VRead L vf S_drop g K₀ (((ps ++ [pm]) ++ [pn]) ++ [pr]) Γ3 n
      (by simpa [List.length_append] using Expr.var (Fin.last (ps.length + 1)).castSucc) := by
    refine vread_wk_cast (D := D2) (hrN2_d.mono hxdf) hf3 hl3_f ?_
    have hwk : HEq (by simpa [List.length_append] using Expr.var (Fin.last (ps.length + 1)) : Expr L.ζ 0 ((ps ++ [pm]) ++ [pn]).length).wk
        (Expr.var (Fin.last (ps.length + 1)).castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) := by
      simpa using expr_wk_heq (by simp) (by simp : HEq _ (Expr.var (Fin.last (ps.length + 1)) : Expr L.ζ 0 (ps.length + 1 + 1)))
    exact hwk.trans (by simp [eq_mpr_eq_cast] : HEq _ (Expr.var (Fin.last (ps.length + 1)).castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1))).symm
  have hrR3 : VRead L vf S_drop g K₀ (((ps ++ [pm]) ++ [pn]) ++ [pr]) Γ3 r
      (by simpa [List.length_append] using Expr.var (Fin.last (ps.length + 2))) := by
    have h1 := hrR.mono hxdf
    have hlast : ∀ {a : Nat} (_ : ps.length + 2 = a),
        HEq (Expr.var (Fin.last a) : Expr L.ζ 0 (a + 1))
          (Expr.var (Fin.last (ps.length + 2)) : Expr L.ζ 0 (ps.length + 2 + 1)) := by
      intro a ha; subst ha; rfl
    exact h1.cast_expr (eq_of_heq (((by simp [eq_mpr_eq_cast] : HEq _ (Expr.var (Fin.last ((ps ++ [pm]) ++ [pn]).length) : Expr L.ζ 0 (((ps ++ [pm]) ++ [pn]).length + 1))).trans
      (hlast (by simp))).trans (by simp [eq_mpr_eq_cast] : HEq _ (Expr.var (Fin.last (ps.length + 2)) : Expr L.ζ 0 (ps.length + 2 + 1))).symm))
  obtain ⟨B, hBl, hst2, hx2, hn2, hrBody⟩ := v_bits_bodyP hstf (hst.vworld_mono hW hx1f)
    (hL.of_vext hx1f) (hX.of_vext hx1f) (hB.of_vext hx1f) hrG3 hrM3 hrN3 hrR3
    (by rw [hnf, hne, hnd, hnc, hnb, hna]; omega) l1 hbody
  have hx12 := hx1f.trans hx2
  have hl1_2 : pm.val < v2.next.val := Nat.lt_of_lt_of_le hl1_f hx2.nextLe
  have hrN_2 := hrN.mono (((((hxb.trans hxc).trans hxd).trans hxdf).trans hx2))
  revert hne hnf hrRt hBl hst2 hx2 hn2 hrBody hx12 hl1_2 hrN_2

resume_proof v_bits_lamP_parts := by
  have hrN1_2 : VRead L v2 S_drop g K₀ (ps ++ [pm]) Γ1 nat P.N :=
    vread_wk_cast (D := P.N) hrN_2 hf1 hl1_2 (by
      have h1 : ∀ {m : Nat} (_ : ps.length + 1 = m), HEq (P.N : Expr L.ζ 0 (ps.length + 1)) (P.N : Expr L.ζ 0 m) := fun hm => by subst hm; rfl
      have hwk : (P.N : Expr L.ζ 0 ps.length).wk = (P.N : Expr L.ζ 0 (ps.length + 1)) := by rw [expr_wk_eq_subst]; simp
      rw [hwk]; exact h1 (by simp))
  have hNheq : ∀ {a b : Nat} (_ : a = b), HEq (P.N : Expr L.ζ 0 a) (P.N : Expr L.ζ 0 b) := fun h => by subst h; rfl
  have hΓ2Eq : Γ2 = (by simpa [List.length_append] using (Γ.snoc P.N).snoc P.N) :=
    eq_of_heq ((ctxSnoc_heq.trans (ctx_snoc_heq (by simp) ctxSnoc_heq (hNheq (by simp)))).trans
      (by simp [eq_mpr_eq_cast] : HEq _ ((Γ.snoc P.N).snoc P.N)).symm)
  let Γ3raw : Metalean.Ctx L.ζ 0 0 (ps.length + 1 + 1 + 1) :=
    ((Γ.snoc P.N).snoc P.N).snoc
      (Xh.recTy P Fh (Xh.pair P (.var (Fin.last ps.length).castSucc) (.var (Fin.last (ps.length + 1)))))
  have hΓ3Eq : Γ3 = (by simpa [List.length_append] using Γ3raw) :=
    eq_of_heq ((ctxSnoc_heq.trans (ctx_snoc_heq (by simp)
        (ctxSnoc_heq.trans (ctx_snoc_heq (by simp) ctxSnoc_heq (hNheq (by simp))))
        (by simp [D2, eq_mpr_eq_cast]))).trans
      (by simp [eq_mpr_eq_cast] : HEq _ Γ3raw).symm)
  have hrRt' : VRead L v2 S_drop g K₀ ((ps ++ [pm]) ++ [pn]) (by simpa [List.length_append] using (Γ.snoc P.N).snoc P.N) rt D2 := by
    rw [← hΓ2Eq]
    have hRtEq : Xh.recTy P Fh (Xh.pair P (by simpa [List.length_append] using Expr.var (Fin.last ps.length).castSucc)
        (by simpa [List.length_append] using Expr.var (Fin.last (ps.length + 1)))) = D2 := by
      have h1 : ∀ {a : Nat} (_ : ps.length + 1 + 1 = a) (e1 e2 : Expr L.ζ 0 a),
          HEq e1 (Expr.var (Fin.last ps.length).castSucc : Expr L.ζ 0 (ps.length + 1 + 1)) →
          HEq e2 (Expr.var (Fin.last (ps.length + 1)) : Expr L.ζ 0 (ps.length + 1 + 1)) →
          HEq (Xh.recTy P Fh (Xh.pair P e1 e2))
            (Xh.recTy P Fh (Xh.pair P (.var (Fin.last ps.length).castSucc) (.var (Fin.last (ps.length + 1))))) := by
        intro a ha e1 e2 h1 h2; subst ha; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; rfl
      refine eq_of_heq ((h1 (by simp) _ _ ?_ ?_).trans (by simp [D2, eq_mpr_eq_cast] : HEq D2 _).symm)
      · simp [eq_mpr_eq_cast]
      · simp [eq_mpr_eq_cast]
    exact (hrRt.mono hx2).cast_expr hRtEq
  revert hrN1_2 hΓ3Eq hrRt'

finish_proof v_bits_lamP_parts := by
  have hrBody' : VRead L v2 S_drop g K₀ (((ps ++ [pm]) ++ [pn]) ++ [pr]) (by simpa [List.length_append] using Γ3raw) val
      (Bh.body P B Lh Xh (by simpa [List.length_append] using gE.wk.wk.wk)
        (by simpa [List.length_append] using Expr.var (Fin.last ps.length).castSucc.castSucc)
        (by simpa [List.length_append] using Expr.var (Fin.last (ps.length + 1)).castSucc)
        (by simpa [List.length_append] using Expr.var (Fin.last (ps.length + 2)))) := by
    rw [← hΓ3Eq]; exact hrBody
  obtain ⟨hst3, hx3, hn3, hrLam⟩ :=
    v_step_abstractionP (ps := ps) (Γ := Γ) (Xh := Xh) (Fh := Fh)
      hst2 hf1 hf2 hf3 hrN_2 hrN1_2 hrRt' hrBody' l2 habs
  have hrLam' : VRead L v3 S_drop g K₀ ps Γ i (Bh.lam P B Lh Fh Xh gE) := by
    refine hrLam.cast_expr ?_
    congr 3
    have h1 : ∀ {a : Nat} (_ : ps.length + 1 + 1 + 1 = a) (e0 e1 e2 e3 : Expr L.ζ 0 a),
        HEq e0 gE.wk.wk.wk →
        HEq e1 (Expr.var (Fin.last ps.length).castSucc.castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) →
        HEq e2 (Expr.var (Fin.last (ps.length + 1)).castSucc : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) →
        HEq e3 (Expr.var (Fin.last (ps.length + 2)) : Expr L.ζ 0 (ps.length + 1 + 1 + 1)) →
        HEq (Bh.body P B Lh Xh e0 e1 e2 e3)
          (Bh.body P B Lh Xh gE.wk.wk.wk (.var (Fin.last ps.length).castSucc.castSucc)
            (.var (Fin.last (ps.length + 1)).castSucc) (.var (Fin.last (ps.length + 2)))) := by
      intro a ha e0 e1 e2 e3 h0 h1 h2 h3
      subst ha; obtain rfl := eq_of_heq h0; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; obtain rfl := eq_of_heq h3; rfl
    apply eq_of_heq
    rw [eq_mp_eq_cast]
    refine (cast_heq _ _).trans (h1 (by simp) _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals simp [eq_mpr_eq_cast]
  exact ⟨B, hBl, hst3, hx12.trans hx3, by rw [hn3, hn2, hnf, hne, hnd, hnc, hnb, hna], hrLam'⟩

/-- Twin `Verifier.bits_lam` (at arbitrary outer context `ps`, `Γ`). Consumes 9 holes. -/
theorem v_bits_lamP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Lh : LogicHeads L.E} {Fh : FuelHeads L.E} {Xh : FixHeads L.E}
    {Bh : BitsHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {gv i : U32} {gE : Expr L.ζ 0 ps.length}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L b.l Lh) (hF : FuelMatch v S_drop g K₀ L b.f Fh)
    (hX : FixMatch v S_drop g K₀ L b.x Xh) (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hg : VRead L v S_drop g K₀ ps Γ gv gE)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_lam v b gv).eval
      (Twin.Body.Kernel.native.Verifier.bits_lam v b gv).entry q = .ok ((some i, w), rest)) :
    ∃ B, Bl = some B ∧ VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧
      VRead L w S_drop g K₀ ps Γ i (Bh.lam P B Lh Fh Xh gE) :=
  v_bits_lamP_parts hst hW hL hF hX hB hg hnext legal hcall
/-! ### 3. `WellFounded.Nat.fix` schema verifiers (`fix_recursion`, `fix_measure`, `fix_logic`, `fix_step`, `fix_schemas`) -/

start_proof fix_rec_check1_2P {v v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : native.Verifier}
    {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {nat sig fun_ty g0 k0 s0 hs0 sk lhs rec0 rhs g1 k1 s3 hs1 rec1 ty : U32}
    {ctx ctx1 : Array (U32 × U32) 4#usize} {a a1 : Array U32 4#usize}
    {o : Option InputId}
    {q q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hnext : v.next.val + 57 < 2 ^ 32)
    (l0 : AllReplies (LegalReply pureClosures o) q)
    (l1 : AllReplies (LegalReply pureClosures o) q1)
    (l2 : AllReplies (LegalReply pureClosures o) q2)
    (l3 : AllReplies (LegalReply pureClosures o) q3)
    (l4 : AllReplies (LegalReply pureClosures o) q4)
    (l5 : AllReplies (LegalReply pureClosures o) q5)
    (l6 : AllReplies (LegalReply pureClosures o) q6)
    (l7 : AllReplies (LegalReply pureClosures o) q7)
    (l8 : AllReplies (LegalReply pureClosures o) q8)
    (l9 : AllReplies (LegalReply pureClosures o) q9)
    (l10 : AllReplies (LegalReply pureClosures o) q10)
    (l11 : AllReplies (LegalReply pureClosures o) q11)
    (l12 : AllReplies (LegalReply pureClosures o) q12)
    (hnat : (Twin.Body.Kernel.native.Verifier.impl.nat v).eval (Twin.Body.Kernel.native.Verifier.impl.nat v).entry q = .ok ((nat, v1), r0))
    (hsig : (Twin.Body.Kernel.native.Verifier.sig v1 x).eval (Twin.Body.Kernel.native.Verifier.sig v1 x).entry q1 = .ok ((sig, v2), r1))
    (hfty : (Twin.Body.Kernel.native.Verifier.fun_ty v2 x f).eval (Twin.Body.Kernel.native.Verifier.fun_ty v2 x f).entry q2 = .ok ((fun_ty, v3), r2))
    (hfc0 : (Twin.Body.Kernel.native.Verifier.fix_context v3 x f).eval (Twin.Body.Kernel.native.Verifier.fix_context v3 x f).entry q3 = .ok (((ctx, a), v4), r3))
    (hg0 : Array.index_usize a 0#usize = .ok g0) (hk0 : Array.index_usize a 1#usize = .ok k0)
    (hhs0_idx : Array.index_usize a 2#usize = .ok s0) (hhs0 : Array.index_usize a 3#usize = .ok hs0)
    (hsk : (Twin.Body.Kernel.native.Verifier.impl.succ v4 k0).eval (Twin.Body.Kernel.native.Verifier.impl.succ v4 k0).entry q4 = .ok ((sk, v5), r4))
    (hlhs : (Twin.Body.Kernel.native.Verifier.fix_go v5 x g0 sk s0 hs0).eval (Twin.Body.Kernel.native.Verifier.fix_go v5 x g0 sk s0 hs0).entry q5 = .ok ((lhs, v6), r5))
    (hrec0 : (Twin.Body.Kernel.native.Verifier.recursion v6 x f g0 k0 s0 hs0).eval (Twin.Body.Kernel.native.Verifier.recursion v6 x f g0 k0 s0 hs0).entry q6 = .ok ((rec0, v7), r6))
    (hrhs : (Twin.Body.Kernel.native.Verifier.app v7 g0 (Array.to_slice (Array.make 2#usize ([s0, rec0])))).eval
      (Twin.Body.Kernel.native.Verifier.app v7 g0 (Array.to_slice (Array.make 2#usize ([s0, rec0])))).entry q7 = .ok ((rhs, v8), r7))
    (hhold0 : (Twin.Body.Kernel.native.Verifier.holds v8 (Array.to_slice ctx) nat lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v8 (Array.to_slice ctx) nat lhs rhs).entry q8 = .ok ((some (), v9), r8))
    (hfc1 : (Twin.Body.Kernel.native.Verifier.fix_context v9 x f).eval (Twin.Body.Kernel.native.Verifier.fix_context v9 x f).entry q9 = .ok (((ctx1, a1), v10), r9))
    (hg1 : Array.index_usize a1 0#usize = .ok g1) (hk1 : Array.index_usize a1 1#usize = .ok k1)
    (hs3 : Array.index_usize a1 2#usize = .ok s3) (hhs1 : Array.index_usize a1 3#usize = .ok hs1)
    (hrec1 : (Twin.Body.Kernel.native.Verifier.recursion v10 x f g1 k1 s3 hs1).eval (Twin.Body.Kernel.native.Verifier.recursion v10 x f g1 k1 s3 hs1).entry q10 = .ok ((rec1, v11), r10))
    (hty : (Twin.Body.Kernel.native.Verifier.rec_ty v11 x f s3).eval (Twin.Body.Kernel.native.Verifier.rec_ty v11 x f s3).entry q11 = .ok ((ty, v12), r11))
    (htyp1 : (Twin.Body.Kernel.native.Verifier.typed v12 (Array.to_slice ctx1) ty rec1).eval
      (Twin.Body.Kernel.native.Verifier.typed v12 (Array.to_slice ctx1) ty rec1).entry q12 = .ok ((some (), v13), r12)) :
    ∃ G13, VState G13 Δ v13 ∧ VExt v v13 ∧ v13.next.val = v.next.val + 57 ∧
      VRead L v13 S_drop g K₀ List.nil .nil nat P.N ∧
      VRead L v13 S_drop g K₀ List.nil .nil sig (Xh.sig P) ∧
      VRead L v13 S_drop g K₀ List.nil .nil fun_ty (Xh.funTy P Fh) ∧
      ClosedCheck L.E (Xh.fixTele P Fh) P.N
        (Xh.fixGo P (Model.Native.v 0) (P.S (Model.Native.v 1)) (Model.Native.v 2) (Model.Native.v 3))
        (Model.Native.ap (Model.Native.v 0)
          ([Model.Native.v 2, Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)])) ∧
      ClosedCheck L.E (Xh.fixTele P Fh) (Xh.recTy P Fh (Model.Native.v 2))
        (Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) := by
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ l0 hnat
  obtain ⟨hst2, hx2, hn2, hrSig⟩ := v_sigP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) (hX.of_vext hx1) ⟨List.nodup_nil, by simp⟩ l1 hsig
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrFty⟩ := v_fun_tyP (ps := List.nil) (Γ := .nil) hst2 (hst.vworld_mono hW hx12) (hX.of_vext hx12) (hF.of_vext hx12)
    ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) l2 hfty
  have hx13 := hx12.trans hx3
  -- Check 1: goStep
  obtain ⟨pg, gv, pk, kv, ps_, sv, phs, hsv, nat', sig', fun_ty', hs_ty', hst4, hx4, hn4, hctxEq, haEq, htele4, -,
    hrG4, hrK4, hrS4, hrHs4, -, -, -⟩ :=
    v_fix_contextP hst3 (hst.vworld_mono hW hx13) (hX.of_vext hx13) (hF.of_vext hx13) (by rw [hn3, hn2, hn1]; omega) l3 hfc0
  subst hctxEq; subst haEq
  have hgEq : gv = g0 := by simpa [Array.index_usize, Array.make] using hg0
  have hkEq : kv = k0 := by simpa [Array.index_usize, Array.make] using hk0
  have hsEq : sv = s0 := by simpa [Array.index_usize, Array.make] using hhs0_idx
  have hhsEq : hsv = hs0 := by simpa [Array.index_usize, Array.make] using hhs0
  subst hgEq; subst hkEq; subst hsEq; subst hhsEq
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrSK⟩ := v_succP hst4 (hst.vworld_mono hW hx14) hrK4 l4 hsk
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrLhs⟩ := v_fix_goP hst5 (hst.vworld_mono hW hx15) (hX.of_vext hx15)
    (hrG4.mono hx5) hrSK (hrS4.mono hx5) (hrHs4.mono hx5) (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hlhs
  have hx16 := hx15.trans hx6
  obtain ⟨hst7, hx7, hn7, hrRec0⟩ := v_recursionP hst6 (hst.vworld_mono hW hx16) (hX.of_vext hx16) (hF.of_vext hx16)
    (hrG4.mono (hx5.trans hx6)) (hrK4.mono (hx5.trans hx6)) (hrS4.mono (hx5.trans hx6)) (hrHs4.mono (hx5.trans hx6))
    (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hrec0
  have hx47 := (hx5.trans hx6).trans hx7
  obtain ⟨hst8, hx8, hn8, hrRhs⟩ := v_app2sP hst7 (hrG4.mono hx47) (hrS4.mono hx47) hrRec0 l7 hrhs
  have hx48 := hx47.trans hx8
  have hx18 := hx14.trans hx48
  have hrN8 : VRead L v8 S_drop g K₀ ([pg, pk, ps_, phs]) (Xh.fixTele P Fh) nat P.N :=
    (hrN.mono (((hx2.trans hx3).trans hx4).trans hx48)).wkClosedEq (Xh.fixTele P Fh)
      hrG4.1 (fun q hq => Nat.lt_of_lt_of_le (hrG4.2.1 q hq) hx48.nextLe)
  revert l8 l9 l10 l11 l12 hhold0 hfc1 hg1 hk1 hs3 hhs1 hrec1 hty htyp1 hn1 hrN hx2 hn2 hrSig hx12 hx3 hn3
    hrFty hx4 hn4 htele4 hn5 hn6 hrLhs hx7 hn7 hst8 hx8 hn8 hrRhs hx48 hx18 hrN8

resume_proof fix_rec_check1_2P := by
  obtain ⟨G9, hst9, hx9, hn9, hGoStep⟩ := holds_listCheck (Γ := Xh.fixTele P Fh) (T := P.N)
    hst8 (hst.vworld_mono hW hx18) (by rfl) (by rfl) (htele4.mono hx48) (by exact hrN8)
    (by exact hrLhs.mono (hx7.trans hx8)) (by exact hrRhs) l8 hhold0 rfl
  have hx19 := hx18.trans hx9
  have hn9' : v9.next.val = v.next.val + 30 := by rw [hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2: recursionType
  obtain ⟨pg1, gv1, pk1, kv1, ps1, sv1, phs1, hsv1, nat1, sig1, fun_ty1, hs_ty1, hst10, hx10, hn10, hctx1Eq, ha1Eq, htele4_1, -,
    hrG1, hrK1, hrS1, hrHs1, -, -, -⟩ :=
    v_fix_contextP hst9 (hst.vworld_mono hW hx19) (hX.of_vext hx19) (hF.of_vext hx19) (by omega) l9 hfc1
  subst hctx1Eq; subst ha1Eq
  have hg1Eq : gv1 = g1 := by simpa [Array.index_usize, Array.make] using hg1
  have hk1Eq : kv1 = k1 := by simpa [Array.index_usize, Array.make] using hk1
  have hs3Eq : sv1 = s3 := by simpa [Array.index_usize, Array.make] using hs3
  have hhs1Eq : hsv1 = hs1 := by simpa [Array.index_usize, Array.make] using hhs1
  subst hg1Eq; subst hk1Eq; subst hs3Eq; subst hhs1Eq
  have hx1_10 := hx19.trans hx10
  obtain ⟨hst11, hx11, hn11, hrRec1⟩ := v_recursionP hst10 (hst.vworld_mono hW hx1_10) (hX.of_vext hx1_10) (hF.of_vext hx1_10)
    hrG1 hrK1 hrS1 hrHs1 (by rw [hn10, hn9']; omega) l10 hrec1
  have hx1_11 := hx1_10.trans hx11
  obtain ⟨hst12, hx12, hn12, hrTy⟩ := v_rec_tyP hst11 (hst.vworld_mono hW hx1_11) (hX.of_vext hx1_11) (hF.of_vext hx1_11)
    (hrS1.mono hx11) (by rw [hn11, hn10, hn9']; omega) l11 hty
  have hx1_12 := hx1_11.trans hx12
  revert hx9 hGoStep hn9' hx10 hn10 htele4_1 hx11 hn11 hrRec1 hst12 hx12 hn12 hrTy hx1_12

finish_proof fix_rec_check1_2P := by
  obtain ⟨G13, hst13, hx13', hn13, hRecTy⟩ := typed_listCheck (Γ := Xh.fixTele P Fh) (T := Xh.recTy P Fh (Model.Native.v (k := 4) 2))
    hst12 (hst.vworld_mono hW hx1_12) (by rfl) (by rfl) (htele4_1.mono (hx11.trans hx12))
    (by exact hrTy) (by exact hrRec1.mono hx12) l12 htyp1 rfl
  have hx1_13 := hx1_12.trans hx13'
  exact ⟨G13, hst13, hx1_13, by rw [hn13, hn12, hn11, hn10, hn9'],
    hrN.mono (((((((hx2.trans hx3).trans hx4).trans hx48).trans hx9).trans hx10).trans (hx11.trans hx12)).trans hx13'),
    hrSig.mono ((((((hx3.trans hx4).trans hx48).trans hx9).trans hx10).trans (hx11.trans hx12)).trans hx13'),
    hrFty.mono (((((hx4.trans hx48).trans hx9).trans hx10).trans (hx11.trans hx12)).trans hx13'),
    hGoStep, hRecTy⟩

start_proof fix_rec_check3P {v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : native.Verifier}
    {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {nat sig g2 k2 s5 hs2 py y phy hy my ms hy_ty rec2 lhs1 proof rhs1 : U32}
    {p p1 p2 p3 : U32 × U32}
    {ctx2 : Array (U32 × U32) 4#usize} {a2 : Array U32 4#usize}
    {o : Option InputId}
    {q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 : Cursor pureSignature}
    (hst13 : VState G Δ v13) (hW : VWorld v13 S_drop g K₀ L P Bl)
    (hF : FuelMatch v13 S_drop g K₀ L f Fh) (hX : FixMatch v13 S_drop g K₀ L x Xh)
    (hrN : VRead L v13 S_drop g K₀ List.nil .nil nat P.N)
    (hrSig : VRead L v13 S_drop g K₀ List.nil .nil sig (Xh.sig P))
    (hnext : v13.next.val + 32 < 2 ^ 32)
    (l13 : AllReplies (LegalReply pureClosures o) q13) (l14 : AllReplies (LegalReply pureClosures o) q14)
    (l15 : AllReplies (LegalReply pureClosures o) q15) (l16 : AllReplies (LegalReply pureClosures o) q16)
    (l17 : AllReplies (LegalReply pureClosures o) q17) (l18 : AllReplies (LegalReply pureClosures o) q18)
    (l19 : AllReplies (LegalReply pureClosures o) q19) (l20 : AllReplies (LegalReply pureClosures o) q20)
    (l21 : AllReplies (LegalReply pureClosures o) q21) (l22 : AllReplies (LegalReply pureClosures o) q22)
    (l23 : AllReplies (LegalReply pureClosures o) q23)
    (hfc2 : (Twin.Body.Kernel.native.Verifier.fix_context v13 x f).eval (Twin.Body.Kernel.native.Verifier.fix_context v13 x f).entry q13 = .ok (((ctx2, a2), v14), r13))
    (hg2 : Array.index_usize a2 0#usize = .ok g2) (hk2 : Array.index_usize a2 1#usize = .ok k2)
    (hs5 : Array.index_usize a2 2#usize = .ok s5) (hhs2 : Array.index_usize a2 3#usize = .ok hs2)
    (hhy0 : (Twin.Body.Kernel.native.Verifier.hole v14).eval (Twin.Body.Kernel.native.Verifier.hole v14).entry q14 = .ok (((py, y), v15), r14))
    (hhy1 : (Twin.Body.Kernel.native.Verifier.hole v15).eval (Twin.Body.Kernel.native.Verifier.hole v15).entry q15 = .ok (((phy, hy), v16), r15))
    (hmy : (Twin.Body.Kernel.native.Verifier.mu v16 x y).eval (Twin.Body.Kernel.native.Verifier.mu v16 x y).entry q16 = .ok ((my, v17), r16))
    (hms : (Twin.Body.Kernel.native.Verifier.mu v17 x s5).eval (Twin.Body.Kernel.native.Verifier.mu v17 x s5).entry q17 = .ok ((ms, v18), r17))
    (hhy_ty : (Twin.Body.Kernel.native.Verifier.lt v18 f my ms).eval (Twin.Body.Kernel.native.Verifier.lt v18 f my ms).entry q18 = .ok ((hy_ty, v19), r18))
    (hrec2 : (Twin.Body.Kernel.native.Verifier.recursion v19 x f g2 k2 s5 hs2).eval (Twin.Body.Kernel.native.Verifier.recursion v19 x f g2 k2 s5 hs2).entry q19 = .ok ((rec2, v20), r19))
    (hlhs1 : (Twin.Body.Kernel.native.Verifier.app v20 rec2 (Array.to_slice (Array.make 2#usize ([y, hy])))).eval
      (Twin.Body.Kernel.native.Verifier.app v20 rec2 (Array.to_slice (Array.make 2#usize ([y, hy])))).entry q20 = .ok ((lhs1, v21), r20))
    (hprf : (Twin.Body.Kernel.native.Verifier.descent v21 x (Array.make 5#usize ([k2, s5, hs2, y, hy]))).eval
      (Twin.Body.Kernel.native.Verifier.descent v21 x (Array.make 5#usize ([k2, s5, hs2, y, hy]))).entry q21 = .ok ((proof, v22), r21))
    (hrhs1 : (Twin.Body.Kernel.native.Verifier.fix_go v22 x g2 k2 y proof).eval
      (Twin.Body.Kernel.native.Verifier.fix_go v22 x g2 k2 y proof).entry q22 = .ok ((rhs1, v23), r22))
    (hp0 : Array.index_usize ctx2 0#usize = .ok p) (hp1 : Array.index_usize ctx2 1#usize = .ok p1)
    (hp2 : Array.index_usize ctx2 2#usize = .ok p2) (hp3 : Array.index_usize ctx2 3#usize = .ok p3)
    (hhold2 : (Twin.Body.Kernel.native.Verifier.holds v23
        (Array.to_slice (Array.make 6#usize ([p, p1, p2, p3, (py, sig), (phy, hy_ty)]))) nat lhs1 rhs1).eval
      (Twin.Body.Kernel.native.Verifier.holds v23
        (Array.to_slice (Array.make 6#usize ([p, p1, p2, p3, (py, sig), (phy, hy_ty)]))) nat lhs1 rhs1).entry q23 = .ok ((some (), v24), r23)) :
    ∃ G24, VState G24 Δ v24 ∧ VExt v13 v24 ∧ v24.next.val = v13.next.val + 32 ∧
      ClosedCheck L.E (((Xh.fixTele P Fh).snoc (Xh.sig P)).snoc
        (Fh.ltApp P (Xh.mu P (Model.Native.v 4)) (Xh.mu P (Model.Native.v 2)))) P.N
        (Model.Native.ap (Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
          ([Model.Native.v 4, Model.Native.v 5]))
        (Xh.fixGo P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 4)
          (Xh.descentApp P (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4) (Model.Native.v 5))) := by
  obtain ⟨pg, gv, pk, kv, ps_, sv, phs, hsv, nat', sig', fun_ty', hs_ty', hst14, hx14, hn14, hctxEq, haEq, htele4, -,
    hrG4, hrK4, hrS4, hrHs4, -, -, -⟩ :=
    v_fix_contextP hst13 hW hX hF (by omega) l13 hfc2
  subst hctxEq; subst haEq
  have hgEq : gv = g2 := by simpa [Array.index_usize, Array.make] using hg2
  have hkEq : kv = k2 := by simpa [Array.index_usize, Array.make] using hk2
  have hsEq : sv = s5 := by simpa [Array.index_usize, Array.make] using hs5
  have hhsEq : hsv = hs2 := by simpa [Array.index_usize, Array.make] using hhs2
  have hp0Eq : p = (pg, fun_ty') := (by simpa [Array.index_usize, Array.make] using hp0 : (pg, fun_ty') = p).symm
  have hp1Eq : p1 = (pk, nat') := (by simpa [Array.index_usize, Array.make] using hp1 : (pk, nat') = p1).symm
  have hp2Eq : p2 = (ps_, sig') := (by simpa [Array.index_usize, Array.make] using hp2 : (ps_, sig') = p2).symm
  have hp3Eq : p3 = (phs, hs_ty') := (by simpa [Array.index_usize, Array.make] using hp3 : (phs, hs_ty') = p3).symm
  subst gv; subst kv; subst sv; subst hsv; subst p; subst p1; subst p2; subst p3
  let Γ5 := (Xh.fixTele P Fh).snoc (Xh.sig P)
  let Γ6 := Γ5.snoc (Fh.ltApp P (Xh.mu P (Model.Native.v (k := 5) 4)) (Xh.mu P (Model.Native.v (k := 5) 2)))
  obtain ⟨hst15, hx15, -, hf5, hn15, hl5, hrY⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg, pk, ps_, phs]) (Γ := Xh.fixTele P Fh)
      (D := Xh.sig P) hst14 ⟨hrG4.1, hrG4.2.1⟩ (by rw [hn14]; omega) l14 hhy0
  have hnd5 : ([pg, pk, ps_, phs, py] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hrG4.1, List.nodup_singleton py, fun a ha b hb => by simp at hb; subst hb; intro heq; exact hf5 (heq ▸ ha)⟩
  have hlt5 : ∀ q ∈ ([pg, pk, ps_, phs, py] : List U32), q.val < v15.next.val := fun q hq => by
    have : q ∈ ([pg, pk, ps_, phs] : List U32) ∨ q = py := by
      simp at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
    rcases this with h | rfl
    · exact Nat.lt_of_lt_of_le (hrG4.2.1 q h) hx15.nextLe
    · exact hl5
  obtain ⟨hst16, hx16, -, hf6, hn16, hl6, hrHy⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg, pk, ps_, phs, py]) (Γ := Γ5)
      (D := Fh.ltApp P (Xh.mu P (Model.Native.v (k := 5) 4)) (Xh.mu P (Model.Native.v (k := 5) 2)))
      hst15 ⟨hnd5, hlt5⟩ (by rw [hn15, hn14]; omega) l15 hhy1
  have hx13_16 := (hx14.trans hx15).trans hx16
  have hl5_16 : py.val < v16.next.val := Nat.lt_of_lt_of_le hl5 hx16.nextLe
  have hrY5 : VRead L v16 S_drop g K₀ ([pg, pk, ps_, phs, py]) Γ5 y (Model.Native.v (k := 5) 4) := hrY.mono hx16
  have hrS5 : VRead L v16 S_drop g K₀ ([pg, pk, ps_, phs, py]) Γ5 s5 (Model.Native.v (k := 5) 2) :=
    VRead.wkVar (hrS4.mono (hx15.trans hx16)) hf5 hl5_16 Γ5
  obtain ⟨hst17, hx17, hn17, hrMy⟩ := v_muP hst16 (hst13.vworld_mono hW hx13_16) (hX.of_vext hx13_16) hrY5
    (by rw [hn16, hn15, hn14]; omega) l16 hmy
  have hx13_17 := hx13_16.trans hx17
  obtain ⟨hst18, hx18, hn18, hrMs⟩ := v_muP hst17 (hst13.vworld_mono hW hx13_17) (hX.of_vext hx13_17) (hrS5.mono hx17)
    (by rw [hn17, hn16, hn15, hn14]; omega) l17 hms
  have hx13_18 := hx13_17.trans hx18
  obtain ⟨hst19, hx19, hn19, hrHyTy⟩ := v_ltP hst18 (hst13.vworld_mono hW hx13_18) (hF.of_vext hx13_18) (hrMy.mono hx18) hrMs l18 hhy_ty
  revert hrN hrSig l19 l20 l21 l22 l23 hrec2 hlhs1 hprf hrhs1 hhold2 hs_ty' hn14 htele4 hx15 hf5 hn15 hx16 hf6
    hn16 hl6 hrHy hl5_16 hrY5 hrS5 hx17 hn17 hx18 hn18 hx13_18 hst19 hx19 hn19 hrHyTy Γ5 Γ6

resume_proof fix_rec_check3P := by
  have hx16_19 := (hx17.trans hx18).trans hx19
  have hx14_19 := (hx15.trans hx16).trans hx16_19
  have hx13_19 := hx13_18.trans hx19
  have hl5_19 : py.val < v19.next.val := Nat.lt_of_lt_of_le hl5_16 hx16_19.nextLe
  have hl6_19 : phy.val < v19.next.val := Nat.lt_of_lt_of_le hl6 hx16_19.nextLe
  have hrG6 : VRead L v19 S_drop g K₀ ([pg, pk, ps_, phs, py, phy]) Γ6 g2 (Model.Native.v (k := 6) 0) :=
    VRead.wkVar (VRead.wkVar (hrG4.mono hx14_19) hf5 hl5_19 Γ5) hf6 hl6_19 Γ6
  have hrK6 : VRead L v19 S_drop g K₀ ([pg, pk, ps_, phs, py, phy]) Γ6 k2 (Model.Native.v (k := 6) 1) :=
    VRead.wkVar (VRead.wkVar (hrK4.mono hx14_19) hf5 hl5_19 Γ5) hf6 hl6_19 Γ6
  have hrS6 : VRead L v19 S_drop g K₀ ([pg, pk, ps_, phs, py, phy]) Γ6 s5 (Model.Native.v (k := 6) 2) :=
    VRead.wkVar (hrS5.mono hx16_19) hf6 hl6_19 Γ6
  have hrHs6 : VRead L v19 S_drop g K₀ ([pg, pk, ps_, phs, py, phy]) Γ6 hs2 (Model.Native.v (k := 6) 3) :=
    VRead.wkVar (VRead.wkVar (hrHs4.mono hx14_19) hf5 hl5_19 Γ5) hf6 hl6_19 Γ6
  have hrY6 : VRead L v19 S_drop g K₀ ([pg, pk, ps_, phs, py, phy]) Γ6 y (Model.Native.v (k := 6) 4) :=
    VRead.wkVar (hrY5.mono hx16_19) hf6 hl6_19 Γ6
  have hrHy6 : VRead L v19 S_drop g K₀ ([pg, pk, ps_, phs, py, phy]) Γ6 hy (Model.Native.v (k := 6) 5) :=
    hrHy.mono hx16_19
  obtain ⟨hst20, hx20, hn20, hrRec2⟩ := v_recursionP hst19 (hst13.vworld_mono hW hx13_19) (hX.of_vext hx13_19) (hF.of_vext hx13_19)
    hrG6 hrK6 hrS6 hrHs6 (by rw [hn19, hn18, hn17, hn16, hn15, hn14]; omega) l19 hrec2
  obtain ⟨hst21, hx21, hn21, hrLhs1⟩ := v_app2sP hst20 hrRec2 (hrY6.mono hx20) (hrHy6.mono hx20) l20 hlhs1
  have hx19_21 := hx20.trans hx21
  have hx13_21 := hx13_19.trans hx19_21
  obtain ⟨hst22, hx22, hn22, hrPrf⟩ := v_descentP hst21 (hst13.vworld_mono hW hx13_21) (hX.of_vext hx13_21)
    (hrK6.mono hx19_21) (hrS6.mono hx19_21) (hrHs6.mono hx19_21) (hrY6.mono hx19_21) (hrHy6.mono hx19_21)
    (by rw [hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14]; omega) l21 hprf
  have hx19_22 := hx19_21.trans hx22
  have hx13_22 := hx13_21.trans hx22
  obtain ⟨hst23, hx23, hn23, hrRhs1⟩ := v_fix_goP hst22 (hst13.vworld_mono hW hx13_22) (hX.of_vext hx13_22)
    (hrG6.mono hx19_22) (hrK6.mono hx19_22) (hrY6.mono hx19_22) hrPrf
    (by rw [hn22, hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14]; omega) l22 hrhs1
  have hx19_23 := hx19_22.trans hx23
  have hx13_23 := hx13_22.trans hx23
  have hl5_23 : py.val < v23.next.val := Nat.lt_of_lt_of_le hl5_19 hx19_23.nextLe
  have hl6_23 : phy.val < v23.next.val := Nat.lt_of_lt_of_le hl6_19 hx19_23.nextLe
  have htele6 : VTeles L v23 S_drop g K₀
      ([(pg, fun_ty'), (pk, nat'), (ps_, sig'), (phs, hs_ty'), (py, sig), (phy, hy_ty)] : List (U32 × U32)) Γ6 :=
    VTeles.snoc (VTeles.snoc (htele4.mono (hx14_19.trans hx19_23))
      hf5 hl5_23 ((hrSig.mono hx13_23).wkClosedEq (Xh.fixTele P Fh) (e1 := Xh.sig P) hrG4.1
        (fun q hq => Nat.lt_of_lt_of_le (hrG4.2.1 q hq) (hx14_19.trans hx19_23).nextLe)))
      hf6 hl6_23 (hrHyTy.mono hx19_23)
  have hrN6 : VRead L v23 S_drop g K₀ ([pg, pk, ps_, phs, py, phy]) Γ6 nat P.N :=
    (hrN.mono hx13_23).wkClosedEq Γ6 hrG6.1
      (fun q hq => Nat.lt_of_lt_of_le (hrG6.2.1 q hq) hx19_23.nextLe)
  revert hn20 hn21 hrLhs1 hx22 hn22 hst23 hx23 hn23 hrRhs1 hx13_23 htele6 hrN6

finish_proof fix_rec_check3P := by
  obtain ⟨G24, hst24, hx24, hn24, hRecBeta⟩ := holds_listCheck (Γ := Γ6) (T := P.N)
    hst23 (hst13.vworld_mono hW hx13_23) (by rfl) (by rfl) (htele6) (by exact hrN6)
    (by exact hrLhs1.mono (hx22.trans hx23)) (by exact hrRhs1) l23 hhold2 rfl
  exact ⟨G24, hst24, hx13_23.trans hx24,
    by rw [hn24, hn23, hn22, hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14], hRecBeta⟩

start_proof fix_rec_check4_5P {v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 : native.Verifier}
    {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {nat sig fun_ty k3 s8 hs3 py1 y1 phy1 hy1 my1 ms1 hy_ty1 proof1 ty1 pg g3 pk k4 ps10 s10 ph h ms2 h_ty e : U32}
    {p4 p5 p6 : U32 × U32}
    {ctx3 : Array (U32 × U32) 4#usize} {a3 : Array U32 4#usize}
    {o : Option InputId}
    {q24 q25 q26 q27 q28 q29 q30 q31 q32 q33 q34 q35 q36 q37 q38 q39 q40
     r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34 r35 r36 r37 r38 r39 r40 : Cursor pureSignature}
    (hst24 : VState G Δ v24) (hW : VWorld v24 S_drop g K₀ L P Bl)
    (hF : FuelMatch v24 S_drop g K₀ L f Fh) (hX : FixMatch v24 S_drop g K₀ L x Xh)
    (hrN : VRead L v24 S_drop g K₀ List.nil .nil nat P.N)
    (hrSig : VRead L v24 S_drop g K₀ List.nil .nil sig (Xh.sig P))
    (hrFty : VRead L v24 S_drop g K₀ List.nil .nil fun_ty (Xh.funTy P Fh))
    (hnext : v24.next.val + 28 < 2 ^ 32)
    (l24 : AllReplies (LegalReply pureClosures o) q24) (l25 : AllReplies (LegalReply pureClosures o) q25)
    (l26 : AllReplies (LegalReply pureClosures o) q26) (l27 : AllReplies (LegalReply pureClosures o) q27)
    (l28 : AllReplies (LegalReply pureClosures o) q28) (l29 : AllReplies (LegalReply pureClosures o) q29)
    (l30 : AllReplies (LegalReply pureClosures o) q30) (l31 : AllReplies (LegalReply pureClosures o) q31)
    (l32 : AllReplies (LegalReply pureClosures o) q32) (l33 : AllReplies (LegalReply pureClosures o) q33)
    (l34 : AllReplies (LegalReply pureClosures o) q34) (l35 : AllReplies (LegalReply pureClosures o) q35)
    (l36 : AllReplies (LegalReply pureClosures o) q36) (l37 : AllReplies (LegalReply pureClosures o) q37)
    (l38 : AllReplies (LegalReply pureClosures o) q38) (l39 : AllReplies (LegalReply pureClosures o) q39)
    (l40 : AllReplies (LegalReply pureClosures o) q40)
    (hfc3 : (Twin.Body.Kernel.native.Verifier.fix_context v24 x f).eval (Twin.Body.Kernel.native.Verifier.fix_context v24 x f).entry q24 = .ok (((ctx3, a3), v25), r24))
    (hk3 : Array.index_usize a3 1#usize = .ok k3) (hs8 : Array.index_usize a3 2#usize = .ok s8) (hhs3 : Array.index_usize a3 3#usize = .ok hs3)
    (hh1 : (Twin.Body.Kernel.native.Verifier.hole v25).eval (Twin.Body.Kernel.native.Verifier.hole v25).entry q25 = .ok (((py1, y1), v26), r25))
    (hh2 : (Twin.Body.Kernel.native.Verifier.hole v26).eval (Twin.Body.Kernel.native.Verifier.hole v26).entry q26 = .ok (((phy1, hy1), v27), r26))
    (hmy1 : (Twin.Body.Kernel.native.Verifier.mu v27 x y1).eval (Twin.Body.Kernel.native.Verifier.mu v27 x y1).entry q27 = .ok ((my1, v28), r27))
    (hms1 : (Twin.Body.Kernel.native.Verifier.mu v28 x s8).eval (Twin.Body.Kernel.native.Verifier.mu v28 x s8).entry q28 = .ok ((ms1, v29), r28))
    (hhy1 : (Twin.Body.Kernel.native.Verifier.lt v29 f my1 ms1).eval (Twin.Body.Kernel.native.Verifier.lt v29 f my1 ms1).entry q29 = .ok ((hy_ty1, v30), r29))
    (hprf1 : (Twin.Body.Kernel.native.Verifier.descent v30 x (Array.make 5#usize ([k3, s8, hs3, y1, hy1]))).eval
      (Twin.Body.Kernel.native.Verifier.descent v30 x (Array.make 5#usize ([k3, s8, hs3, y1, hy1]))).entry q30 = .ok ((proof1, v31), r30))
    (hty1 : (Twin.Body.Kernel.native.Verifier.lt v31 f my1 k3).eval (Twin.Body.Kernel.native.Verifier.lt v31 f my1 k3).entry q31 = .ok ((ty1, v32), r31))
    (hp4 : Array.index_usize ctx3 1#usize = .ok p4) (hp5 : Array.index_usize ctx3 2#usize = .ok p5) (hp6 : Array.index_usize ctx3 3#usize = .ok p6)
    (htyp3 : (Twin.Body.Kernel.native.Verifier.typed v32
        (Array.to_slice (Array.make 5#usize ([p4, p5, p6, (py1, sig), (phy1, hy_ty1)]))) ty1 proof1).eval
      (Twin.Body.Kernel.native.Verifier.typed v32
        (Array.to_slice (Array.make 5#usize ([p4, p5, p6, (py1, sig), (phy1, hy_ty1)]))) ty1 proof1).entry q32 = .ok ((some (), v33), r32))
    (hh3 : (Twin.Body.Kernel.native.Verifier.hole v33).eval (Twin.Body.Kernel.native.Verifier.hole v33).entry q33 = .ok (((pg, g3), v34), r33))
    (hh4 : (Twin.Body.Kernel.native.Verifier.hole v34).eval (Twin.Body.Kernel.native.Verifier.hole v34).entry q34 = .ok (((pk, k4), v35), r34))
    (hh5 : (Twin.Body.Kernel.native.Verifier.hole v35).eval (Twin.Body.Kernel.native.Verifier.hole v35).entry q35 = .ok (((ps10, s10), v36), r35))
    (hh6 : (Twin.Body.Kernel.native.Verifier.hole v36).eval (Twin.Body.Kernel.native.Verifier.hole v36).entry q36 = .ok (((ph, h), v37), r36))
    (hms2 : (Twin.Body.Kernel.native.Verifier.mu v37 x s10).eval (Twin.Body.Kernel.native.Verifier.mu v37 x s10).entry q37 = .ok ((ms2, v38), r37))
    (hhty : (Twin.Body.Kernel.native.Verifier.lt v38 f ms2 k4).eval (Twin.Body.Kernel.native.Verifier.lt v38 f ms2 k4).entry q38 = .ok ((h_ty, v39), r38))
    (hgo : (Twin.Body.Kernel.native.Verifier.fix_go v39 x g3 k4 s10 h).eval (Twin.Body.Kernel.native.Verifier.fix_go v39 x g3 k4 s10 h).entry q39 = .ok ((e, v40), r39))
    (htyp4 : (Twin.Body.Kernel.native.Verifier.typed v40
        (Array.to_slice (Array.make 4#usize ([(pg, fun_ty), (pk, nat), (ps10, sig), (ph, h_ty)]))) nat e).eval
      (Twin.Body.Kernel.native.Verifier.typed v40
        (Array.to_slice (Array.make 4#usize ([(pg, fun_ty), (pk, nat), (ps10, sig), (ph, h_ty)]))) nat e).entry q40 = .ok ((some (), v41), r40)) :
    ∃ G41, VState G41 Δ v41 ∧ VExt v24 v41 ∧ v41.next.val = v24.next.val + 28 ∧
      ClosedCheck L.E (tele5 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))
        (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 3)) (Xh.mu P (Model.Native.v 1))))
        (Fh.ltApp P (Xh.mu P (Model.Native.v 3)) (Model.Native.v 0))
        (Xh.descentApp P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
        (Xh.descentApp P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) ∧
      ClosedCheck L.E (tele4 (Xh.funTy P Fh) P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 2)) (Model.Native.v 1))) P.N
        (Xh.fixGo P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Xh.fixGo P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) := by
  -- Check 4: recProofType (using 3-var view from `v_fix_contextP`)
  obtain ⟨pg0, gv0, pk0, kv0, ps0, sv0, phs0, hsv0, nat', sig', fun_ty', hs_ty', hst25, hx25, hn25, hctxEq, haEq, -, htele3,
    -, -, -, -, hrK3, hrS3, hrHs3⟩ :=
    v_fix_contextP hst24 hW hX hF (by omega) l24 hfc3
  subst hctxEq; subst haEq
  have hk3Eq : kv0 = k3 := by simpa [Array.index_usize, Array.make] using hk3
  have hs8Eq : sv0 = s8 := by simpa [Array.index_usize, Array.make] using hs8
  have hhs3Eq : hsv0 = hs3 := by simpa [Array.index_usize, Array.make] using hhs3
  have hp4Eq : p4 = (pk0, nat') := (by simpa [Array.index_usize, Array.make] using hp4 : (pk0, nat') = p4).symm
  have hp5Eq : p5 = (ps0, sig') := (by simpa [Array.index_usize, Array.make] using hp5 : (ps0, sig') = p5).symm
  have hp6Eq : p6 = (phs0, hs_ty') := (by simpa [Array.index_usize, Array.make] using hp6 : (phs0, hs_ty') = p6).symm
  subst kv0; subst sv0; subst hsv0; subst p4; subst p5; subst p6
  let Γ3 := tele3 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))
  let Γ4 := Γ3.snoc (Xh.sig P)
  let Γ5 := Γ4.snoc (Fh.ltApp P (Xh.mu P (Model.Native.v (k := 4) 3)) (Xh.mu P (Model.Native.v (k := 4) 1)))
  obtain ⟨hst26, hx26, -, hf4, hn26, hl4, hrY1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pk0, ps0, phs0]) (Γ := Γ3)
      (D := Xh.sig P) hst25 ⟨hrK3.1, hrK3.2.1⟩ (by rw [hn25]; omega) l25 hh1
  have hnd4 : ([pk0, ps0, phs0, py1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨hrK3.1, List.nodup_singleton py1, fun a ha b hb => by simp at hb; subst hb; intro heq; exact hf4 (heq ▸ ha)⟩
  have hlt4 : ∀ q ∈ ([pk0, ps0, phs0, py1] : List U32), q.val < v26.next.val := fun q hq => by
    have : q ∈ ([pk0, ps0, phs0] : List U32) ∨ q = py1 := by
      simp at hq ⊢; rcases hq with rfl | rfl | rfl | rfl <;> simp
    rcases this with h | rfl
    · exact Nat.lt_of_lt_of_le (hrK3.2.1 q h) hx26.nextLe
    · exact hl4
  obtain ⟨hst27, hx27, -, hf5, hn27, hl5, hrHy1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pk0, ps0, phs0, py1]) (Γ := Γ4)
      (D := Fh.ltApp P (Xh.mu P (Model.Native.v (k := 4) 3)) (Xh.mu P (Model.Native.v (k := 4) 1)))
      hst26 ⟨hnd4, hlt4⟩ (by rw [hn26, hn25]; omega) l26 hh2
  have hx24_27 := (hx25.trans hx26).trans hx27
  have hl4_27 : py1.val < v27.next.val := Nat.lt_of_lt_of_le hl4 hx27.nextLe
  have hrY4 : VRead L v27 S_drop g K₀ ([pk0, ps0, phs0, py1]) Γ4 y1 (Model.Native.v (k := 4) 3) := hrY1.mono hx27
  have hrS4 : VRead L v27 S_drop g K₀ ([pk0, ps0, phs0, py1]) Γ4 s8 (Model.Native.v (k := 4) 1) :=
    VRead.wkVar (hrS3.mono (hx26.trans hx27)) hf4 hl4_27 Γ4
  obtain ⟨hst28, hx28, hn28, hrMy1⟩ := v_muP hst27 (hst24.vworld_mono hW hx24_27) (hX.of_vext hx24_27) hrY4
    (by rw [hn27, hn26, hn25]; omega) l27 hmy1
  have hx24_28 := hx24_27.trans hx28
  revert hrN hrSig hrFty l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 hms1 hhy1 hprf1 hty1 htyp3 hh3
    hh4 hh5 hh6 hms2 hhty hgo htyp4 hs_ty' hn25 htele3 hx26 hf4 hn26 hx27 hf5 hn27 hl5 hrHy1 hl4_27 hrY4 hrS4
    hst28 hx28 hn28 hrMy1 hx24_28 Γ3 Γ4 Γ5

resume_proof fix_rec_check4_5P := by
  obtain ⟨hst29, hx29, hn29, hrMs1⟩ := v_muP hst28 (hst24.vworld_mono hW hx24_28) (hX.of_vext hx24_28) (hrS4.mono hx28)
    (by rw [hn28, hn27, hn26, hn25]; omega) l28 hms1
  have hx24_29 := hx24_28.trans hx29
  obtain ⟨hst30, hx30, hn30, hrHyTy1⟩ := v_ltP hst29 (hst24.vworld_mono hW hx24_29) (hF.of_vext hx24_29) (hrMy1.mono hx29) hrMs1 l29 hhy1
  have hx27_30 := (hx28.trans hx29).trans hx30
  have hx25_30 := (hx26.trans hx27).trans hx27_30
  have hx24_30 := hx24_29.trans hx30
  have hl4_30 : py1.val < v30.next.val := Nat.lt_of_lt_of_le hl4_27 hx27_30.nextLe
  have hl5_30 : phy1.val < v30.next.val := Nat.lt_of_lt_of_le hl5 hx27_30.nextLe
  have hrK5 : VRead L v30 S_drop g K₀ ([pk0, ps0, phs0, py1, phy1]) Γ5 k3 (Model.Native.v (k := 5) 0) :=
    VRead.wkVar (VRead.wkVar (hrK3.mono hx25_30) hf4 hl4_30 Γ4) hf5 hl5_30 Γ5
  have hrS5 : VRead L v30 S_drop g K₀ ([pk0, ps0, phs0, py1, phy1]) Γ5 s8 (Model.Native.v (k := 5) 1) :=
    VRead.wkVar (hrS4.mono hx27_30) hf5 hl5_30 Γ5
  have hrHs5 : VRead L v30 S_drop g K₀ ([pk0, ps0, phs0, py1, phy1]) Γ5 hs3 (Model.Native.v (k := 5) 2) :=
    VRead.wkVar (VRead.wkVar (hrHs3.mono hx25_30) hf4 hl4_30 Γ4) hf5 hl5_30 Γ5
  have hrY5 : VRead L v30 S_drop g K₀ ([pk0, ps0, phs0, py1, phy1]) Γ5 y1 (Model.Native.v (k := 5) 3) :=
    VRead.wkVar (hrY4.mono hx27_30) hf5 hl5_30 Γ5
  have hrHy5 : VRead L v30 S_drop g K₀ ([pk0, ps0, phs0, py1, phy1]) Γ5 hy1 (Model.Native.v (k := 5) 4) :=
    hrHy1.mono hx27_30
  obtain ⟨hst31, hx31, hn31, hrPrf1⟩ := v_descentP hst30 (hst24.vworld_mono hW hx24_30) (hX.of_vext hx24_30)
    hrK5 hrS5 hrHs5 hrY5 hrHy5 (by rw [hn30, hn29, hn28, hn27, hn26, hn25]; omega) l30 hprf1
  have hx24_31 := hx24_30.trans hx31
  have hl5_31 : phy1.val < v31.next.val := Nat.lt_of_lt_of_le hl5_30 hx31.nextLe
  have hrMy5 : VRead L v31 S_drop g K₀ ([pk0, ps0, phs0, py1, phy1]) Γ5 my1 (Xh.mu P (Model.Native.v (k := 5) 3)) :=
    VRead.wkExpr (D := Fh.ltApp P (Xh.mu P (Model.Native.v (k := 4) 3)) (Xh.mu P (Model.Native.v (k := 4) 1)))
      (hrMy1.mono ((hx29.trans hx30).trans hx31)) hf5 hl5_31 Γ5
      (heq := heq_of_eq (by rw [expr_wk_eq_subst]; simp [Model.Native.v]))
  obtain ⟨hst32, hx32, hn32, hrTy1⟩ := v_ltP hst31 (hst24.vworld_mono hW hx24_31) (hF.of_vext hx24_31)
    hrMy5 (hrK5.mono hx31) l31 hty1
  have hx30_32 := hx31.trans hx32
  have hx24_32 := hx24_31.trans hx32
  have hl4_32 : py1.val < v32.next.val := Nat.lt_of_lt_of_le hl4_30 hx30_32.nextLe
  have hl5_32 : phy1.val < v32.next.val := Nat.lt_of_lt_of_le hl5_30 hx30_32.nextLe
  have htele5 : VTeles L v32 S_drop g K₀
      ([(pk0, nat'), (ps0, sig'), (phs0, hs_ty'), (py1, sig), (phy1, hy_ty1)] : List (U32 × U32)) Γ5 :=
    VTeles.snoc (VTeles.snoc (htele3.mono (hx25_30.trans hx30_32))
      hf4 hl4_32 ((hrSig.mono hx24_32).wkClosedEq Γ3 (e1 := Xh.sig P) hrK3.1
        (fun q hq => Nat.lt_of_lt_of_le (hrK3.2.1 q hq) (hx25_30.trans hx30_32).nextLe)))
      hf5 hl5_32 (hrHyTy1.mono hx30_32)
  revert hn29 hn30 hn31 hrPrf1 hst32 hx32 hn32 hrTy1 hx24_32 htele5

resume_proof fix_rec_check4_5P := by
  obtain ⟨G33, hst33, hx33, hn33, hRecPrf⟩ := typed_listCheck (Γ := Γ5)
    (T := Fh.ltApp P (Xh.mu P (Model.Native.v (k := 5) 3)) (Model.Native.v (k := 5) 0))
    hst32 (hst24.vworld_mono hW hx24_32) (by rfl) (by rfl) (htele5) (by exact hrTy1) (by exact hrPrf1.mono hx32) l32 htyp3 rfl
  have hx24_33 := hx24_32.trans hx33
  have hn33' : v33.next.val = v24.next.val + 20 := by
    rw [hn33, hn32, hn31, hn30, hn29, hn28, hn27, hn26, hn25]
  -- Check 5: goCongr (4 holes + mu 2 + fix_go 2 = 8 holes)
  obtain ⟨hst34, hx34, -, -, hn34, hm1, hrG3⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Xh.funTy P Fh)
      hst33 ⟨List.nodup_nil, by simp⟩ (by omega) l33 hh3
  obtain ⟨hst35, hx35, -, mf2, hn35, hm2, hrK4⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg]) (Γ := tele1 (Xh.funTy P Fh)) (D := P.N)
      hst34 ⟨by simp, by simpa using hm1⟩ (by omega) l34 hh4
  have hm1_35 : pg.val < v35.next.val := Nat.lt_of_lt_of_le hm1 hx35.nextLe
  have mnd2 : ([pg, pk] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using mf2, List.nodup_singleton _⟩
  obtain ⟨hst36, hx36, -, mf3, hn36, hm3, hrS10⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg, pk]) (Γ := tele2 (Xh.funTy P Fh) P.N) (D := Xh.sig P)
      hst35 ⟨mnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by omega) l35 hh5
  have hm1_36 : pg.val < v36.next.val := Nat.lt_of_lt_of_le hm1_35 hx36.nextLe
  have hm2_36 : pk.val < v36.next.val := Nat.lt_of_lt_of_le hm2 hx36.nextLe
  have mnd3 : ([pg, pk, ps10] : List U32).Nodup :=
    List.nodup_append.mpr ⟨mnd2, List.nodup_singleton ps10, fun a ha b hb => by simp at hb; subst hb; intro heq; exact mf3 (heq ▸ ha)⟩
  let Γ4' := tele4 (Xh.funTy P Fh) P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 2)) (Model.Native.v 1))
  obtain ⟨hst37, hx37, -, mf4, hn37, hm4, hrH⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg, pk, ps10])
      (Γ := tele3 (Xh.funTy P Fh) P.N (Xh.sig P))
      (D := Fh.ltApp P (Xh.mu P (Model.Native.v (k := 3) 2)) (Model.Native.v (k := 3) 1))
      hst36 ⟨mnd3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩ (by omega) l36 hh6
  have hx33_37 := ((hx34.trans hx35).trans hx36).trans hx37
  have hx24_37 := hx24_33.trans hx33_37
  have hrS3_37 : VRead L v37 S_drop g K₀ ([pg, pk, ps10]) (tele3 (Xh.funTy P Fh) P.N (Xh.sig P)) s10 (Model.Native.v (k := 3) 2) :=
    hrS10.mono hx37
  obtain ⟨hst38, hx38, hn38, hrMs2⟩ := v_muP hst37 (hst24.vworld_mono hW hx24_37) (hX.of_vext hx24_37) hrS3_37
    (by rw [hn37, hn36, hn35, hn34, hn33']; omega) l37 hms2
  have hx24_38 := hx24_37.trans hx38
  revert hRecPrf hn33' hn34 hrG3 hx35 mf2 hn35 hrK4 hx36 mf3 hn36 hm3 hm1_36 hm2_36 hx37 mf4 hn37 hm4 hrH
    hrS3_37 hst38 hx38 hn38 hrMs2 hx24_38 mnd2 mnd3 Γ4'

resume_proof fix_rec_check4_5P := by
  have hm3_38 : ps10.val < v38.next.val := Nat.lt_of_lt_of_le hm3 (hx37.trans hx38).nextLe
  have hrK3_38 : VRead L v38 S_drop g K₀ ([pg, pk, ps10]) (tele3 (Xh.funTy P Fh) P.N (Xh.sig P)) k4 (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrK4.mono ((hx36.trans hx37).trans hx38)) mf3 hm3_38 (tele3 (Xh.funTy P Fh) P.N (Xh.sig P))
  obtain ⟨hst39, hx39, hn39, hrHTy⟩ := v_ltP hst38 (hst24.vworld_mono hW hx24_38) (hF.of_vext hx24_38) hrMs2 hrK3_38 l38 hhty
  have hx37_39 := hx38.trans hx39
  have hx24_39 := hx24_38.trans hx39
  have hm1_39 : pg.val < v39.next.val := Nat.lt_of_lt_of_le hm1_36 (hx37.trans hx37_39).nextLe
  have hm2_39 : pk.val < v39.next.val := Nat.lt_of_lt_of_le hm2_36 (hx37.trans hx37_39).nextLe
  have hm3_39 : ps10.val < v39.next.val := Nat.lt_of_lt_of_le hm3 (hx37.trans hx37_39).nextLe
  have hm4_39 : ph.val < v39.next.val := Nat.lt_of_lt_of_le hm4 hx37_39.nextLe
  have mnd4 : ([pg, pk, ps10, ph] : List U32).Nodup :=
    List.nodup_append.mpr ⟨mnd3, List.nodup_singleton ph, fun a ha b hb => by simp at hb; subst hb; intro heq; exact mf4 (heq ▸ ha)⟩
  have hrG4' : VRead L v39 S_drop g K₀ ([pg, pk, ps10, ph]) Γ4' g3 (Model.Native.v (k := 4) 0) :=
    VRead.wkVar (VRead.wkVar (VRead.wkVar (hrG3.mono (((hx35.trans hx36).trans hx37).trans hx37_39)) mf2 hm2_39
      (tele2 (Xh.funTy P Fh) P.N)) mf3 hm3_39 (tele3 (Xh.funTy P Fh) P.N (Xh.sig P))) mf4 hm4_39 Γ4'
  have hrK4' : VRead L v39 S_drop g K₀ ([pg, pk, ps10, ph]) Γ4' k4 (Model.Native.v (k := 4) 1) :=
    VRead.wkVar (hrK3_38.mono hx39) mf4 hm4_39 Γ4'
  have hrS4' : VRead L v39 S_drop g K₀ ([pg, pk, ps10, ph]) Γ4' s10 (Model.Native.v (k := 4) 2) :=
    VRead.wkVar (hrS3_37.mono hx37_39) mf4 hm4_39 Γ4'
  have hrH4' : VRead L v39 S_drop g K₀ ([pg, pk, ps10, ph]) Γ4' h (Model.Native.v (k := 4) 3) :=
    hrH.mono hx37_39
  obtain ⟨hst40, hx40, hn40, hrE⟩ := v_fix_goP hst39 (hst24.vworld_mono hW hx24_39) (hX.of_vext hx24_39)
    hrG4' hrK4' hrS4' hrH4' (by rw [hn39, hn38, hn37, hn36, hn35, hn34, hn33']; omega) l39 hgo
  have hx24_40 := hx24_39.trans hx40
  have hm1_40 : pg.val < v40.next.val := Nat.lt_of_lt_of_le hm1_39 hx40.nextLe
  have hm2_40 : pk.val < v40.next.val := Nat.lt_of_lt_of_le hm2_39 hx40.nextLe
  have hm3_40 : ps10.val < v40.next.val := Nat.lt_of_lt_of_le hm3_39 hx40.nextLe
  have hm4_40 : ph.val < v40.next.val := Nat.lt_of_lt_of_le hm4_39 hx40.nextLe
  have htele4' : VTeles L v40 S_drop g K₀ ([(pg, fun_ty), (pk, nat), (ps10, sig), (ph, h_ty)] : List (U32 × U32)) Γ4' :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hm1_40 (hrFty.mono hx24_40))
      (by simpa using mf2) hm2_40 ((hrN.mono hx24_40).wkClosedEq (tele1 (Xh.funTy P Fh)) (e1 := P.N) (List.nodup_singleton _) (by simpa using hm1_40)))
      (by simpa using mf3) hm3_40 ((hrSig.mono hx24_40).wkClosedEq (tele2 (Xh.funTy P Fh) P.N) (e1 := Xh.sig P) mnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)))
      (by simpa using mf4) hm4_40 (hrHTy.mono hx40)
  have hrN4' : VRead L v40 S_drop g K₀ ([pg, pk, ps10, ph]) Γ4' nat P.N :=
    (hrN.mono hx24_40).wkClosedEq Γ4' mnd4 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption)
  revert hn39 hst40 hn40 hrE hx24_40 htele4' hrN4'

finish_proof fix_rec_check4_5P := by
  obtain ⟨G41, hst41, hx41, hn41, hGoCongr⟩ := typed_listCheck (Γ := Γ4') (T := P.N)
    hst40 (hst24.vworld_mono hW hx24_40) (by rfl) (by rfl) (htele4') (by exact hrN4') (by exact hrE) l40 htyp4 rfl
  exact ⟨G41, hst41, hx24_40.trans hx41,
    by rw [hn41, hn40, hn39, hn38, hn37, hn36, hn35, hn34, hn33'], hRecPrf, hGoCongr⟩

start_proof verifier_fix_recursion_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hnext : v.next.val + 117 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_recursion_schemas v f x).eval
      (Twin.Body.Kernel.native.Verifier.fix_recursion_schemas v f x).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 117 ∧
      ClosedCheck L.E (Xh.fixTele P Fh) P.N
        (Xh.fixGo P (Model.Native.v 0) (P.S (Model.Native.v 1)) (Model.Native.v 2) (Model.Native.v 3))
        (Model.Native.ap (Model.Native.v 0)
          ([Model.Native.v 2, Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)])) ∧
      ClosedCheck L.E (Xh.fixTele P Fh) (Xh.recTy P Fh (Model.Native.v 2))
        (Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) ∧
      ClosedCheck L.E (((Xh.fixTele P Fh).snoc (Xh.sig P)).snoc
        (Fh.ltApp P (Xh.mu P (Model.Native.v 4)) (Xh.mu P (Model.Native.v 2)))) P.N
        (Model.Native.ap (Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
          ([Model.Native.v 4, Model.Native.v 5]))
        (Xh.fixGo P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 4)
          (Xh.descentApp P (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4) (Model.Native.v 5))) ∧
      ClosedCheck L.E (tele5 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))
        (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 3)) (Xh.mu P (Model.Native.v 1))))
        (Fh.ltApp P (Xh.mu P (Model.Native.v 3)) (Model.Native.v 0))
        (Xh.descentApp P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
        (Xh.descentApp P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) ∧
      ClosedCheck L.E (tele4 (Xh.funTy P Fh) P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 2)) (Model.Native.v 1))) P.N
        (Xh.fixGo P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Xh.fixGo P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) := by
  rw [Twin.Body.Kernel.native.Verifier.fix_recursion_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨fun_ty, v3⟩, _, hfty, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨ctx, a⟩, v4⟩, _, hfc0, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨g0, hg0, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨k0, hk0, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨hs0_, hhs0, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨sk, v5⟩, _, hsk, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨lhs, v6⟩, _, hlhs, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨rec0, v7⟩, _, hrec0, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨sl1, hsl1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl1; cases Result.ok_injective hsl1
  obtain ⟨⟨rhs, v8⟩, _, hrhs, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨sl2, hsl2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl2; cases Result.ok_injective hsl2
  obtain ⟨⟨o0, v9⟩, _, hhold0, l9, hcall⟩ := body_bind_legal l8 hcall
  rcases o0 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨⟨ctx1, a1⟩, v10⟩, _, hfc1, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨g1, hg1, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨k1, hk1, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨s3, hs3, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨hs1, hhs1, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨rec1, v11⟩, _, hrec1, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨⟨ty, v12⟩, _, hty, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨sl4, hsl4, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl4; cases Result.ok_injective hsl4
  obtain ⟨⟨o1, v13⟩, _, htyp1, l13, hcall⟩ := body_bind_legal l12 hcall
  rcases o1 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  revert hst hW hF hX hnat l1 hcall hsig l2 hfty l3 hfc0 l4 hg0 hk0 hs0 hhs0 hsk l5 hlhs l6 hrec0 l7 hrhs l8
    hhold0 l9 hfc1 l10 hg1 hk1 hs3 hhs1 hrec1 l11 hty l12 htyp1 l13 hnext

resume_proof verifier_fix_recursion_schemas_soundP_parts := by
  obtain ⟨G13, hst13, hx13, hn13, hrN13, hrSig13, hrFty13, hGoStep, hRecTy⟩ :=
    fix_rec_check1_2P hst hW hF hX (by omega) legal l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12
      hnat hsig hfty hfc0 hg0 hk0 hs0 hhs0 hsk hlhs hrec0 hrhs hhold0 hfc1 hg1 hk1 hs3 hhs1 hrec1 hty htyp1
  -- Check 3
  obtain ⟨⟨⟨ctx2, a2⟩, v14⟩, _, hfc2, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨g2, hg2, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨k2, hk2, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨s5, hs5, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨hs2, hhs2, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨⟨py, y⟩, v15⟩, _, hhy0, l15, hcall⟩ := body_bind_legal l14 hcall
  obtain ⟨⟨⟨phy, hy⟩, v16⟩, _, hhy1, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨my, v17⟩, _, hmy, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨⟨ms, v18⟩, _, hms, l18, hcall⟩ := body_bind_legal l17 hcall
  obtain ⟨⟨hy_ty, v19⟩, _, hhy_ty, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨⟨rec2, v20⟩, _, hrec2, l20, hcall⟩ := body_bind_legal l19 hcall
  obtain ⟨sl6, hsl6, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl6; cases Result.ok_injective hsl6
  obtain ⟨⟨lhs1, v21⟩, _, hlhs1, l21, hcall⟩ := body_bind_legal l20 hcall
  obtain ⟨⟨proof, v22⟩, _, hprf, l22, hcall⟩ := body_bind_legal l21 hcall
  obtain ⟨⟨rhs1, v23⟩, _, hrhs1, l23, hcall⟩ := body_bind_legal l22 hcall
  obtain ⟨p, hp0, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨p1, hp1, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨p2, hp2, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨p3, hp3, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨sl7, hsl7, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl7; cases Result.ok_injective hsl7
  obtain ⟨⟨o2, v24⟩, _, hhold2, l24, hcall⟩ := body_bind_legal l23 hcall
  rcases o2 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  revert hst13 hx13 hn13 hrN13 hrSig13 hrFty13 hGoStep hRecTy hfc2 l14 hcall hg2 hk2 hs5 hhs2 hhy0 l15 hhy1
    l16 hmy l17 hms l18 hhy_ty l19 hrec2 l20 hlhs1 l21 hprf l22 hrhs1 l23 hp0 hp1 hp2 hp3 hhold2 l24

resume_proof verifier_fix_recursion_schemas_soundP_parts := by
  dsimp only at hfc2 hg2 hk2 hhs2 hhy0 hhy1 hmy hms hhy_ty hrec2 hlhs1 hprf hrhs1 hhold2
  obtain ⟨G24, hst24, hx13_24, hn24, hRecBeta⟩ :=
    fix_rec_check3P hst13 (hst.vworld_mono hW hx13) (hF.of_vext hx13) (hX.of_vext hx13) hrN13 hrSig13 (by omega)
      l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23
      hfc2 hg2 hk2 hs5 hhs2 hhy0 hhy1 hmy hms hhy_ty hrec2 hlhs1 hprf hrhs1 hp0 hp1 hp2 hp3 hhold2
  have hx1_24 := hx13.trans hx13_24
  -- Checks 4 & 5
  obtain ⟨⟨⟨ctx3, a3⟩, v25⟩, _, hfc3, l25, hcall⟩ := body_bind_legal l24 hcall
  obtain ⟨k3, hk3, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨s8, hs8, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨hs3, hhs3, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨⟨py1, y1⟩, v26⟩, _, hh1, l26, hcall⟩ := body_bind_legal l25 hcall
  obtain ⟨⟨⟨phy1, hy1⟩, v27⟩, _, hh2, l27, hcall⟩ := body_bind_legal l26 hcall
  obtain ⟨⟨my1, v28⟩, _, hmy1, l28, hcall⟩ := body_bind_legal l27 hcall
  obtain ⟨⟨ms1, v29⟩, _, hms1, l29, hcall⟩ := body_bind_legal l28 hcall
  obtain ⟨⟨hy_ty1, v30⟩, _, hhy1', l30, hcall⟩ := body_bind_legal l29 hcall
  obtain ⟨⟨proof1, v31⟩, _, hprf1, l31, hcall⟩ := body_bind_legal l30 hcall
  obtain ⟨⟨ty1, v32⟩, _, hty1, l32, hcall⟩ := body_bind_legal l31 hcall
  obtain ⟨p4, hp4, hcall⟩ := body_bind_lift_ok hcall
  revert hst24 hx13_24 hn24 hRecBeta hx1_24 hfc3 l25 hcall hk3 hs8 hhs3 hh1 l26 hh2 l27 hmy1 l28 hms1 l29
    hhy1' l30 hprf1 l31 hty1 l32 hp4

resume_proof verifier_fix_recursion_schemas_soundP_parts := by
  obtain ⟨p5, hp5, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨p6, hp6, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨sl9, hsl9, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl9; cases Result.ok_injective hsl9
  obtain ⟨⟨o3, v33⟩, _, htyp3, l33, hcall⟩ := body_bind_legal l32 hcall
  rcases o3 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨⟨pg, g3⟩, v34⟩, _, hh3, l34, hcall⟩ := body_bind_legal l33 hcall
  obtain ⟨⟨⟨pk, k4⟩, v35⟩, _, hh4, l35, hcall⟩ := body_bind_legal l34 hcall
  obtain ⟨⟨⟨ps10, s10⟩, v36⟩, _, hh5, l36, hcall⟩ := body_bind_legal l35 hcall
  obtain ⟨⟨⟨ph, h⟩, v37⟩, _, hh6, l37, hcall⟩ := body_bind_legal l36 hcall
  obtain ⟨⟨ms2, v38⟩, _, hms2, l38, hcall⟩ := body_bind_legal l37 hcall
  obtain ⟨⟨h_ty, v39⟩, _, hhty, l39, hcall⟩ := body_bind_legal l38 hcall
  obtain ⟨⟨e, v40⟩, _, hgo, l40, hcall⟩ := body_bind_legal l39 hcall
  obtain ⟨sl11, hsl11, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl11; cases Result.ok_injective hsl11
  obtain ⟨⟨o4, v41⟩, _, htyp4, _, hcall⟩ := body_bind_legal l40 hcall
  rcases o4 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  revert hp5 hp6 htyp3 l33 hh3 l34 hh4 l35 hh5 l36 hh6 l37 hms2 l38 hhty l39 hgo l40 htyp4

finish_proof verifier_fix_recursion_schemas_soundP_parts := by
  dsimp only at hh3 hh4 hh5 hh6 hms2 hhty hgo htyp4
  obtain ⟨G41, hst41, hx24_41, hn41, hRecPrf, hGoCongr⟩ :=
    fix_rec_check4_5P hst24 (hst.vworld_mono hW hx1_24) (hF.of_vext hx1_24) (hX.of_vext hx1_24)
      (hrN13.mono hx13_24) (hrSig13.mono hx13_24) (hrFty13.mono hx13_24) (by omega)
      l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40
      hfc3 hk3 hs8 hhs3 hh1 hh2 hmy1 hms1 hhy1' hprf1 hty1 hp4 hp5 hp6 htyp3
      hh3 hh4 hh5 hh6 hms2 hhty hgo htyp4
  exact ⟨G41, hst41, hx1_24.trans hx24_41, by rw [hn41, hn24, hn13],
    hGoStep, hRecTy, hRecBeta, hRecPrf, hGoCongr⟩

/-- Twin `Verifier.fix_recursion_schemas` (`native.rs:1472-1521`, 5 schemas). Consumes 117 holes. -/
theorem verifier_fix_recursion_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hnext : v.next.val + 117 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_recursion_schemas v f x).eval
      (Twin.Body.Kernel.native.Verifier.fix_recursion_schemas v f x).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 117 ∧
      ClosedCheck L.E (Xh.fixTele P Fh) P.N
        (Xh.fixGo P (Model.Native.v 0) (P.S (Model.Native.v 1)) (Model.Native.v 2) (Model.Native.v 3))
        (Model.Native.ap (Model.Native.v 0)
          ([Model.Native.v 2, Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)])) ∧
      ClosedCheck L.E (Xh.fixTele P Fh) (Xh.recTy P Fh (Model.Native.v 2))
        (Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) ∧
      ClosedCheck L.E (((Xh.fixTele P Fh).snoc (Xh.sig P)).snoc
        (Fh.ltApp P (Xh.mu P (Model.Native.v 4)) (Xh.mu P (Model.Native.v 2)))) P.N
        (Model.Native.ap (Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
          ([Model.Native.v 4, Model.Native.v 5]))
        (Xh.fixGo P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 4)
          (Xh.descentApp P (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4) (Model.Native.v 5))) ∧
      ClosedCheck L.E (tele5 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))
        (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 3)) (Xh.mu P (Model.Native.v 1))))
        (Fh.ltApp P (Xh.mu P (Model.Native.v 3)) (Model.Native.v 0))
        (Xh.descentApp P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
        (Xh.descentApp P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) ∧
      ClosedCheck L.E (tele4 (Xh.funTy P Fh) P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 2)) (Model.Native.v 1))) P.N
        (Xh.fixGo P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Xh.fixGo P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) :=
  verifier_fix_recursion_schemas_soundP_parts hst hW hF hX hnext legal hcall

start_proof fix_meas_check1_3P {v v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 : native.Verifier}
    {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {nat prop sig pm m pn n e ps s1 pk k ms e1 pm1 m1 pn1 n1 pk1 k1 mn mmn lhs rhs : U32}
    {o : Option InputId}
    {q q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19
     r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hnext : v.next.val + 11 < 2 ^ 32)
    (l0 : AllReplies (LegalReply pureClosures o) q) (l1 : AllReplies (LegalReply pureClosures o) q1)
    (l2 : AllReplies (LegalReply pureClosures o) q2) (l3 : AllReplies (LegalReply pureClosures o) q3)
    (l4 : AllReplies (LegalReply pureClosures o) q4) (l5 : AllReplies (LegalReply pureClosures o) q5)
    (l6 : AllReplies (LegalReply pureClosures o) q6) (l7 : AllReplies (LegalReply pureClosures o) q7)
    (l8 : AllReplies (LegalReply pureClosures o) q8) (l9 : AllReplies (LegalReply pureClosures o) q9)
    (l10 : AllReplies (LegalReply pureClosures o) q10) (l11 : AllReplies (LegalReply pureClosures o) q11)
    (l12 : AllReplies (LegalReply pureClosures o) q12) (l13 : AllReplies (LegalReply pureClosures o) q13)
    (l14 : AllReplies (LegalReply pureClosures o) q14) (l15 : AllReplies (LegalReply pureClosures o) q15)
    (l16 : AllReplies (LegalReply pureClosures o) q16) (l17 : AllReplies (LegalReply pureClosures o) q17)
    (l18 : AllReplies (LegalReply pureClosures o) q18) (l19 : AllReplies (LegalReply pureClosures o) q19)
    (hnat : (Twin.Body.Kernel.native.Verifier.impl.nat v).eval (Twin.Body.Kernel.native.Verifier.impl.nat v).entry q = .ok ((nat, v1), r0))
    (hprop : (Twin.Body.Kernel.native.Verifier.prop v1).eval (Twin.Body.Kernel.native.Verifier.prop v1).entry q1 = .ok ((prop, v2), r1))
    (hsig : (Twin.Body.Kernel.native.Verifier.sig v2 x).eval (Twin.Body.Kernel.native.Verifier.sig v2 x).entry q2 = .ok ((sig, v3), r2))
    (hh1 : (Twin.Body.Kernel.native.Verifier.hole v3).eval (Twin.Body.Kernel.native.Verifier.hole v3).entry q3 = .ok (((pm, m), v4), r3))
    (hh2 : (Twin.Body.Kernel.native.Verifier.hole v4).eval (Twin.Body.Kernel.native.Verifier.hole v4).entry q4 = .ok (((pn, n), v5), r4))
    (hpair : (Twin.Body.Kernel.native.Verifier.pair v5 x m n).eval (Twin.Body.Kernel.native.Verifier.pair v5 x m n).entry q5 = .ok ((e, v6), r5))
    (hty0 : (Twin.Body.Kernel.native.Verifier.typed v6 (Array.to_slice (Array.make 2#usize ([(pm, nat), (pn, nat)]))) sig e).eval
      (Twin.Body.Kernel.native.Verifier.typed v6 (Array.to_slice (Array.make 2#usize ([(pm, nat), (pn, nat)]))) sig e).entry q6 = .ok ((some (), v7), r6))
    (hh3 : (Twin.Body.Kernel.native.Verifier.hole v7).eval (Twin.Body.Kernel.native.Verifier.hole v7).entry q7 = .ok (((ps, s1), v8), r7))
    (hh4 : (Twin.Body.Kernel.native.Verifier.hole v8).eval (Twin.Body.Kernel.native.Verifier.hole v8).entry q8 = .ok (((pk, k), v9), r8))
    (hms : (Twin.Body.Kernel.native.Verifier.mu v9 x s1).eval (Twin.Body.Kernel.native.Verifier.mu v9 x s1).entry q9 = .ok ((ms, v10), r9))
    (he1 : (Twin.Body.Kernel.native.Verifier.lt v10 f ms k).eval (Twin.Body.Kernel.native.Verifier.lt v10 f ms k).entry q10 = .ok ((e1, v11), r10))
    (hty1 : (Twin.Body.Kernel.native.Verifier.typed v11 (Array.to_slice (Array.make 2#usize ([(ps, sig), (pk, nat)]))) prop e1).eval
      (Twin.Body.Kernel.native.Verifier.typed v11 (Array.to_slice (Array.make 2#usize ([(ps, sig), (pk, nat)]))) prop e1).entry q11 = .ok ((some (), v12), r11))
    (hh5 : (Twin.Body.Kernel.native.Verifier.hole v12).eval (Twin.Body.Kernel.native.Verifier.hole v12).entry q12 = .ok (((pm1, m1), v13), r12))
    (hh6 : (Twin.Body.Kernel.native.Verifier.hole v13).eval (Twin.Body.Kernel.native.Verifier.hole v13).entry q13 = .ok (((pn1, n1), v14), r13))
    (hh7 : (Twin.Body.Kernel.native.Verifier.hole v14).eval (Twin.Body.Kernel.native.Verifier.hole v14).entry q14 = .ok (((pk1, k1), v15), r14))
    (hmn : (Twin.Body.Kernel.native.Verifier.pair v15 x m1 n1).eval (Twin.Body.Kernel.native.Verifier.pair v15 x m1 n1).entry q15 = .ok ((mn, v16), r15))
    (hmmn : (Twin.Body.Kernel.native.Verifier.mu v16 x mn).eval (Twin.Body.Kernel.native.Verifier.mu v16 x mn).entry q16 = .ok ((mmn, v17), r16))
    (hlhs : (Twin.Body.Kernel.native.Verifier.lt v17 f mmn k1).eval (Twin.Body.Kernel.native.Verifier.lt v17 f mmn k1).entry q17 = .ok ((lhs, v18), r17))
    (hrhs : (Twin.Body.Kernel.native.Verifier.lt v18 f m1 k1).eval (Twin.Body.Kernel.native.Verifier.lt v18 f m1 k1).entry q18 = .ok ((rhs, v19), r18))
    (hhold2 : (Twin.Body.Kernel.native.Verifier.holds v19 (Array.to_slice (Array.make 3#usize ([(pm1, nat), (pn1, nat), (pk1, nat)]))) prop lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v19 (Array.to_slice (Array.make 3#usize ([(pm1, nat), (pn1, nat), (pk1, nat)]))) prop lhs rhs).entry q19 = .ok ((some (), v20), r19)) :
    ∃ G20, VState G20 Δ v20 ∧ VExt v v20 ∧ v20.next.val = v.next.val + 11 ∧
      VRead L v20 S_drop g K₀ List.nil .nil nat P.N ∧
      ClosedCheck L.E (tele2 P.N P.N) (Xh.sig P) (Xh.pair P (Model.Native.v 0) (Model.Native.v 1)) (Xh.pair P (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 (Xh.sig P) P.N) Model.Native.prop
        (Fh.ltApp P (Xh.mu P (Model.Native.v 0)) (Model.Native.v 1))
        (Fh.ltApp P (Xh.mu P (Model.Native.v 0)) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 P.N P.N P.N) Model.Native.prop
        (Fh.ltApp P (Xh.mu P (Xh.pair P (Model.Native.v 0) (Model.Native.v 1))) (Model.Native.v 2))
        (Fh.ltApp P (Model.Native.v 0) (Model.Native.v 2)) := by
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ l0 hnat
  obtain ⟨hst2, hx2, hn2, hrP⟩ := v_propP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hprop
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hrSig⟩ := v_sigP (ps := List.nil) (Γ := .nil) hst2 (hst.vworld_mono hW hx12) (hX.of_vext hx12) ⟨List.nodup_nil, by simp⟩ l2 hsig
  have hx13 := hx12.trans hx3
  -- Check 1: pairCongr
  obtain ⟨hst4, hx4, -, -, hn4, ha1, hrM⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst3 ⟨List.nodup_nil, by simp⟩ (by rw [hn3, hn2, hn1]; omega) l3 hh1
  obtain ⟨hst5, hx5, -, af2, hn5, ha2, hrN1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm]) (Γ := tele1 P.N) (D := P.N) hst4 ⟨by simp, by simpa using ha1⟩ (by rw [hn4, hn3, hn2, hn1]; omega) l4 hh2
  have hx15 := (hx13.trans hx4).trans hx5
  have ha1_5 : pm.val < v5.next.val := Nat.lt_of_lt_of_le ha1 hx5.nextLe
  have and2 : ([pm, pn] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using af2, List.nodup_singleton _⟩
  have hrM2 : VRead L v5 S_drop g K₀ ([pm, pn]) (tele2 P.N P.N) m (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrM.mono hx5) af2 ha2 (tele2 P.N P.N)
  obtain ⟨hst6, hx6, hn6, hrE⟩ := v_pairP hst5 (hst.vworld_mono hW hx15) (hX.of_vext hx15) hrM2 hrN1 l5 hpair
  have hx16 := hx15.trans hx6
  have ha1_6 : pm.val < v6.next.val := Nat.lt_of_lt_of_le ha1_5 hx6.nextLe
  have ha2_6 : pn.val < v6.next.val := Nat.lt_of_lt_of_le ha2 hx6.nextLe
  have hrN6 := hrN.mono ((((hx2.trans hx3).trans hx4).trans hx5).trans hx6)
  have hrSig6 := hrSig.mono ((hx4.trans hx5).trans hx6)
  have htele1 : VTeles L v6 S_drop g K₀ ([(pm, nat), (pn, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) ha1_6 hrN6) (by simpa using af2) ha2_6
      (hrN6.wkClosedEq (tele1 P.N) (e1 := P.N) (List.nodup_singleton _) (by simpa using ha1_6))
  have hrSig6_2 : VRead L v6 S_drop g K₀ ([pm, pn]) (tele2 P.N P.N) sig (Xh.sig P) :=
    hrSig6.wkClosedEq (tele2 P.N P.N) and2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  revert hF l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 hty0 hh3 hh4 hms he1 hty1 hh5 hh6 hh7 hmn hmmn
    hlhs hrhs hhold2 hn1 hn2 hrP hx3 hn3 hx4 hn4 hx5 hn5 hst6 hx6 hn6 hrE hx16 hrN6 hrSig6 htele1 hrSig6_2

resume_proof fix_meas_check1_3P := by
  obtain ⟨G7, hst7, hx7, hn7, hPairCongr⟩ := typed_listCheck (Γ := tele2 P.N P.N) (T := Xh.sig P)
    hst6 (hst.vworld_mono hW hx16) (by rfl) (by rfl) (htele1) (by exact hrSig6_2) (by exact hrE) l6 hty0 rfl
  have hx17 := hx16.trans hx7
  have hn7' : v7.next.val = v.next.val + 2 := by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2: ltCongr
  obtain ⟨hst8, hx8, -, -, hn8, hb1, hrS1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Xh.sig P) hst7 ⟨List.nodup_nil, by simp⟩ (by omega) l7 hh3
  obtain ⟨hst9, hx9, -, bf2, hn9, hb2, hrK⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [ps]) (Γ := tele1 (Xh.sig P)) (D := P.N) hst8 ⟨by simp, by simpa using hb1⟩ (by omega) l8 hh4
  have hx19 := (hx17.trans hx8).trans hx9
  have hb1_9 : ps.val < v9.next.val := Nat.lt_of_lt_of_le hb1 hx9.nextLe
  have bnd2 : ([ps, pk] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using bf2, List.nodup_singleton _⟩
  have hrS2 : VRead L v9 S_drop g K₀ ([ps, pk]) (tele2 (Xh.sig P) P.N) s1 (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrS1.mono hx9) bf2 hb2 (tele2 (Xh.sig P) P.N)
  obtain ⟨hst10, hx10, hn10, hrMs⟩ := v_muP hst9 (hst.vworld_mono hW hx19) (hX.of_vext hx19) hrS2 (by rw [hn9, hn8, hn7']; omega) l9 hms
  have hx1_10 := hx19.trans hx10
  obtain ⟨hst11, hx11, hn11, hrE1⟩ := v_ltP hst10 (hst.vworld_mono hW hx1_10) (hF.of_vext hx1_10) hrMs (hrK.mono hx10) l10 he1
  have hx7_11 := ((hx8.trans hx9).trans hx10).trans hx11
  have hx1_11 := hx17.trans hx7_11
  have hb1_11 : ps.val < v11.next.val := Nat.lt_of_lt_of_le hb1_9 (hx10.trans hx11).nextLe
  have hb2_11 : pk.val < v11.next.val := Nat.lt_of_lt_of_le hb2 (hx10.trans hx11).nextLe
  have hrN11 := hrN6.mono (hx7.trans hx7_11)
  have hrSig11 := hrSig6.mono (hx7.trans hx7_11)
  have hrP11 := hrP.mono ((((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx7_11))
  have htele2 : VTeles L v11 S_drop g K₀ ([(ps, sig), (pk, nat)] : List (U32 × U32)) (tele2 (Xh.sig P) P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hb1_11 hrSig11) (by simpa using bf2) hb2_11
      (hrN11.wkClosedEq (tele1 (Xh.sig P)) (e1 := P.N) (List.nodup_singleton _) (by simpa using hb1_11))
  have hrP11_2 : VRead L v11 S_drop g K₀ ([ps, pk]) (tele2 (Xh.sig P) P.N) prop Model.Native.prop :=
    hrP11.wkClosedEq (tele2 (Xh.sig P) P.N) bnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  revert hPairCongr hn7' hn8 hn9 hn10 hst11 hn11 hrE1 hx1_11 hrN11 hrP11 htele2 hrP11_2

resume_proof fix_meas_check1_3P := by
  obtain ⟨G12, hst12, hx12', hn12, hLtCongr⟩ := typed_listCheck (Γ := tele2 (Xh.sig P) P.N) (T := Model.Native.prop)
    hst11 (hst.vworld_mono hW hx1_11) (by rfl) (by rfl) (htele2) (by exact hrP11_2) (by exact hrE1) l11 hty1 rfl
  have hx1_12 := hx1_11.trans hx12'
  have hn12' : v12.next.val = v.next.val + 6 := by rw [hn12, hn11, hn10, hn9, hn8, hn7']
  -- Check 3: ltMeasure
  obtain ⟨hst13, hx13', -, -, hn13, hc1, hrM1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst12 ⟨List.nodup_nil, by simp⟩ (by omega) l12 hh5
  obtain ⟨hst14, hx14, -, cf2, hn14, hc2, hrN1'⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm1]) (Γ := tele1 P.N) (D := P.N) hst13 ⟨by simp, by simpa using hc1⟩ (by omega) l13 hh6
  have hc1_14 : pm1.val < v14.next.val := Nat.lt_of_lt_of_le hc1 hx14.nextLe
  have cnd2 : ([pm1, pn1] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using cf2, List.nodup_singleton _⟩
  obtain ⟨hst15, hx15', -, cf3, hn15, hc3, hrK1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm1, pn1]) (Γ := tele2 P.N P.N) (D := P.N) hst14
      ⟨cnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by omega) l14 hh7
  have hx12_15 := (hx13'.trans hx14).trans hx15'
  have hx1_15 := hx1_12.trans hx12_15
  have hc1_15 : pm1.val < v15.next.val := Nat.lt_of_lt_of_le hc1_14 hx15'.nextLe
  have hc2_15 : pn1.val < v15.next.val := Nat.lt_of_lt_of_le hc2 hx15'.nextLe
  have cnd3 : ([pm1, pn1, pk1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨cnd2, List.nodup_singleton pk1, fun a ha b hb => by simp at hb; subst hb; intro heq; exact cf3 (heq ▸ ha)⟩
  have hrM3 : VRead L v15 S_drop g K₀ ([pm1, pn1, pk1]) (tele3 P.N P.N P.N) m1 (Model.Native.v (k := 3) 0) :=
    VRead.wkVar (VRead.wkVar (hrM1.mono (hx14.trans hx15')) cf2 hc2_15 (tele2 P.N P.N)) cf3 hc3 (tele3 P.N P.N P.N)
  have hrN3 : VRead L v15 S_drop g K₀ ([pm1, pn1, pk1]) (tele3 P.N P.N P.N) n1 (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrN1'.mono hx15') cf3 hc3 (tele3 P.N P.N P.N)
  revert hx12' hLtCongr hx1_12 hn12' hn13 cf2 hn14 hst15 cf3 hn15 hc3 hrK1 hx12_15 hx1_15 hc1_15 hc2_15 hrM3
    hrN3 cnd2 cnd3

resume_proof fix_meas_check1_3P := by
  obtain ⟨hst16, hx16', hn16, hrMN⟩ := v_pairP hst15 (hst.vworld_mono hW hx1_15) (hX.of_vext hx1_15) hrM3 hrN3 l15 hmn
  have hx1_16 := hx1_15.trans hx16'
  obtain ⟨hst17, hx17', hn17, hrMMN⟩ := v_muP hst16 (hst.vworld_mono hW hx1_16) (hX.of_vext hx1_16) hrMN
    (by rw [hn16, hn15, hn14, hn13, hn12']; omega) l16 hmmn
  have hx1_17 := hx1_16.trans hx17'
  obtain ⟨hst18, hx18, hn18, hrLhs⟩ := v_ltP hst17 (hst.vworld_mono hW hx1_17) (hF.of_vext hx1_17) hrMMN (hrK1.mono (hx16'.trans hx17')) l17 hlhs
  have hx15_18 := (hx16'.trans hx17').trans hx18
  have hx1_18 := hx1_15.trans hx15_18
  obtain ⟨hst19, hx19', hn19, hrRhs⟩ := v_ltP hst18 (hst.vworld_mono hW hx1_18) (hF.of_vext hx1_18)
    (hrM3.mono hx15_18) (hrK1.mono hx15_18) l18 hrhs
  have hx15_19 := hx15_18.trans hx19'
  have hx12_19 := hx12_15.trans hx15_19
  have hx1_19 := hx1_12.trans hx12_19
  have hc1_19 : pm1.val < v19.next.val := Nat.lt_of_lt_of_le hc1_15 hx15_19.nextLe
  have hc2_19 : pn1.val < v19.next.val := Nat.lt_of_lt_of_le hc2_15 hx15_19.nextLe
  have hc3_19 : pk1.val < v19.next.val := Nat.lt_of_lt_of_le hc3 hx15_19.nextLe
  have hrN19 := hrN11.mono (hx12'.trans hx12_19)
  have hrP19 := hrP11.mono (hx12'.trans hx12_19)
  have htele3 : VTeles L v19 S_drop g K₀ ([(pm1, nat), (pn1, nat), (pk1, nat)] : List (U32 × U32)) (tele3 P.N P.N P.N) :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hc1_19 hrN19)
      (by simpa using cf2) hc2_19 (hrN19.wkClosedEq (tele1 P.N) (e1 := P.N) (List.nodup_singleton _) (by simpa using hc1_19)))
      (by simpa using cf3) hc3_19 (hrN19.wkClosedEq (tele2 P.N P.N) (e1 := P.N) cnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption))
  have hrP19_3 : VRead L v19 S_drop g K₀ ([pm1, pn1, pk1]) (tele3 P.N P.N P.N) prop Model.Native.prop :=
    hrP19.wkClosedEq (tele3 P.N P.N P.N) cnd3 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption)
  revert hn16 hn17 hn18 hrLhs hst19 hx19' hn19 hrRhs hx1_19 hrN19 htele3 hrP19_3

finish_proof fix_meas_check1_3P := by
  obtain ⟨G20, hst20, hx20, hn20, hLtMeas⟩ := holds_listCheck (Γ := tele3 P.N P.N P.N) (T := Model.Native.prop)
    hst19 (hst.vworld_mono hW hx1_19) (by rfl) (by rfl) (htele3) (by exact hrP19_3)
    (by exact hrLhs.mono hx19') (by exact hrRhs) l19 hhold2 rfl
  exact ⟨G20, hst20, hx1_19.trans hx20, by rw [hn20, hn19, hn18, hn17, hn16, hn15, hn14, hn13, hn12'],
    hrN19.mono hx20, hPairCongr, hLtCongr, hLtMeas⟩

start_proof verifier_fix_measure_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {x : native.Fix} {Xh : FixHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L l Lh) (hF : FuelMatch v S_drop g K₀ L f Fh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hnext : v.next.val + 13 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_measure_schemas v l f x).eval
      (Twin.Body.Kernel.native.Verifier.fix_measure_schemas v l f x).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 13 ∧
      ClosedCheck L.E (tele2 P.N P.N) (Xh.sig P) (Xh.pair P (Model.Native.v 0) (Model.Native.v 1)) (Xh.pair P (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 (Xh.sig P) P.N) Model.Native.prop
        (Fh.ltApp P (Xh.mu P (Model.Native.v 0)) (Model.Native.v 1))
        (Fh.ltApp P (Xh.mu P (Model.Native.v 0)) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 P.N P.N P.N) Model.Native.prop
        (Fh.ltApp P (Xh.mu P (Xh.pair P (Model.Native.v 0) (Model.Native.v 1))) (Model.Native.v 2))
        (Fh.ltApp P (Model.Native.v 0) (Model.Native.v 2)) ∧
      ClosedCheck L.E (tele1 P.N) P.N (Xh.eagerApp (Model.Native.v 0))
        (Xh.ifTrue P B Lh (Model.Native.ap₂ (Model.Native.w Xh.beq) (Model.Native.v 0) (Model.Native.v 0))
          (Model.Native.v 0) (Model.Native.v 0)) ∧
      ClosedCheck L.E (tele1 P.N) P.N (Xh.eagerApp (Model.Native.v 0)) (Xh.eagerApp (Model.Native.v 0)) := by
  rw [Twin.Body.Kernel.native.Verifier.fix_measure_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨prop, v2⟩, _, hprop, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨sig, v3⟩, _, hsig, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pm, m⟩, v4⟩, _, hh1, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨⟨pn, n⟩, v5⟩, _, hh2, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨e, v6⟩, _, hpair, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨sl0, hsl0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl0; cases Result.ok_injective hsl0
  obtain ⟨⟨o0, v7⟩, _, hty0, l7, hcall⟩ := body_bind_legal l6 hcall
  rcases o0 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨⟨ps, s1⟩, v8⟩, _, hh3, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨⟨pk, k⟩, v9⟩, _, hh4, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨ms, v10⟩, _, hms, l10, hcall⟩ := body_bind_legal l9 hcall
  revert hst hW hL hF hX hnat l1 hcall hprop l2 hsig l3 hh1 l4 hh2 l5 hpair l6 hty0 l7 hh3 l8 hh4 l9 hms l10
    hnext

resume_proof verifier_fix_measure_schemas_soundP_parts := by
  obtain ⟨⟨e1, v11⟩, _, he1, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨sl2, hsl2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl2; cases Result.ok_injective hsl2
  obtain ⟨⟨o1, v12⟩, _, hty1, l12, hcall⟩ := body_bind_legal l11 hcall
  rcases o1 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨⟨pm1, m1⟩, v13⟩, _, hh5, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨⟨pn1, n1⟩, v14⟩, _, hh6, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨⟨⟨pk1, k1⟩, v15⟩, _, hh7, l15, hcall⟩ := body_bind_legal l14 hcall
  obtain ⟨⟨mn, v16⟩, _, hmn, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨mmn, v17⟩, _, hmmn, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨⟨lhs, v18⟩, _, hlhs, l18, hcall⟩ := body_bind_legal l17 hcall
  obtain ⟨⟨rhs, v19⟩, _, hrhs, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨sl3, hsl3, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl3; cases Result.ok_injective hsl3
  obtain ⟨⟨o2, v20⟩, _, hhold2, l20, hcall⟩ := body_bind_legal l19 hcall
  rcases o2 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  revert he1 l11 hcall hty1 l12 hh5 l13 hh6 l14 hh7 l15 hmn l16 hmmn l17 hlhs l18 hrhs l19 hhold2 l20

resume_proof verifier_fix_measure_schemas_soundP_parts := by
  obtain ⟨G20, hst20, hx20, hn20, hrN20, hPairCongr, hLtCongr, hLtMeas⟩ :=
    fix_meas_check1_3P hst hW hF hX (by omega)
      legal l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19
      hnat hprop hsig hh1 hh2 hpair hty0 hh3 hh4 hms he1 hty1 hh5 hh6 hh7 hmn hmmn hlhs hrhs hhold2
  -- Check 4: eagerUnfold (1 hole)
  revert hst20 hx20 hn20 hrN20 hPairCongr hLtCongr hLtMeas

resume_proof verifier_fix_measure_schemas_soundP_parts := by
  obtain ⟨⟨⟨pv, vv⟩, v21⟩, _, hh8, l21, hcall⟩ := body_bind_legal l20 hcall
  obtain ⟨⟨lhs1, v22⟩, _, hlhs1, l22, hcall⟩ := body_bind_legal l21 hcall
  obtain ⟨⟨vvEq, v23⟩, _, hvv, l23, hcall⟩ := body_bind_legal l22 hcall
  obtain ⟨⟨o3, v24⟩, _, hift, l24, hcall⟩ := body_bind_legal l23 hcall
  rcases o3 with _ | val
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨sl4, hsl4, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl4; cases Result.ok_injective hsl4
  obtain ⟨⟨o4, v25⟩, _, hhold4, l25, hcall⟩ := body_bind_legal l24 hcall
  rcases o4 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst21, hx21, -, -, hn21, hd1, hrV⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst20 ⟨List.nodup_nil, by simp⟩ (by omega) l20 hh8
  have hx1_21 := hx20.trans hx21
  obtain ⟨hst22, hx22, hn22, hrLhs1⟩ := v_eagerP hst21 (hX.of_vext hx1_21) hrV l21 hlhs1
  have hx1_22 := hx1_21.trans hx22
  obtain ⟨hst23, hx23, hn23, hrVv⟩ := v_app2P hst22 (cfootprint_of_vext hX.footBeq hx1_22) hX.keptBeq hX.beq
    (hrV.mono hx22) (hrV.mono hx22) l22 hvv
  have hx1_23 := hx1_22.trans hx23
  obtain ⟨B, hBl, hst24, hx24, hn24, hrVal⟩ := v_if_trueP hst23 (hst.vworld_mono hW hx1_23)
    (hL.of_vext hx1_23) (hX.of_vext hx1_23) hrVv (hrV.mono (hx22.trans hx23)) (hrV.mono (hx22.trans hx23)) l23 hift
  subst hBl
  have hx20_24 := ((hx21.trans hx22).trans hx23).trans hx24
  have hx1_24 := hx20.trans hx20_24
  have hd1_24 : pv.val < v24.next.val := Nat.lt_of_lt_of_le hd1 ((hx22.trans hx23).trans hx24).nextLe
  have hrN24 := hrN20.mono hx20_24
  have htele4 : VTeles L v24 S_drop g K₀ ([(pv, nat)] : List (U32 × U32)) (tele1 P.N) :=
    VTeles.snoc VTeles.nil (by simp) hd1_24 hrN24
  have hrN24_1 : VRead L v24 S_drop g K₀ ([pv]) (tele1 P.N) nat P.N :=
    hrN24.wkClosedEq (tele1 P.N) (List.nodup_singleton _) (by simpa using hd1_24)
  revert hcall l24 hhold4 l25 hn21 hn22 hrLhs1 hx23 hn23 hst24 hx24 hn24 hrVal hx1_24 hrN24 htele4 hrN24_1

finish_proof verifier_fix_measure_schemas_soundP_parts := by
  obtain ⟨G25, hst25, hx25, hn25, hEagerUnf⟩ := holds_listCheck (Γ := tele1 P.N) (T := P.N)
    hst24 (hst.vworld_mono hW hx1_24) (by rfl) (by rfl) (htele4) (by exact hrN24_1)
    (by exact hrLhs1.mono (hx23.trans hx24)) (by exact hrVal) l24 hhold4 rfl
  have hx1_25 := hx1_24.trans hx25
  -- Check 5: eagerCongr (1 hole)
  obtain ⟨⟨⟨pv1, vv1⟩, v26⟩, _, hh9, l26, hcall⟩ := body_bind_legal l25 hcall
  obtain ⟨⟨e2, v27⟩, _, he2, l27, hcall⟩ := body_bind_legal l26 hcall
  obtain ⟨sl5, hsl5, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl5; cases Result.ok_injective hsl5
  obtain ⟨⟨o5, v28⟩, _, hty5, _, hcall⟩ := body_bind_legal l27 hcall
  rcases o5 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  have hn25' : v25.next.val = v.next.val + 12 := by rw [hn25, hn24, hn23, hn22, hn21, hn20]
  obtain ⟨hst26, hx26, -, -, hn26, he1', hrV1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst25 ⟨List.nodup_nil, by simp⟩ (by omega) l25 hh9
  obtain ⟨hst27, hx27, hn27, hrE2⟩ := v_eagerP hst26 (hX.of_vext (hx1_25.trans hx26)) hrV1 l26 he2
  have hx1_27 := (hx1_25.trans hx26).trans hx27
  have he1_27 : pv1.val < v27.next.val := Nat.lt_of_lt_of_le he1' hx27.nextLe
  have hrN27 := hrN24.mono ((hx25.trans hx26).trans hx27)
  have htele5 : VTeles L v27 S_drop g K₀ ([(pv1, nat)] : List (U32 × U32)) (tele1 P.N) :=
    VTeles.snoc VTeles.nil (by simp) he1_27 hrN27
  have hrN27_1 : VRead L v27 S_drop g K₀ ([pv1]) (tele1 P.N) nat P.N :=
    hrN27.wkClosedEq (tele1 P.N) (List.nodup_singleton _) (by simpa using he1_27)
  obtain ⟨G28, hst28, hx28, hn28, hEagerCongr⟩ := typed_listCheck (Γ := tele1 P.N) (T := P.N)
    hst27 (hst.vworld_mono hW hx1_27) (by rfl) (by rfl) (htele5) (by exact hrN27_1) (by exact hrE2) l27 hty5 rfl
  exact ⟨G28, B, rfl, hst28, hx1_27.trans hx28, by rw [hn28, hn27, hn26, hn25'],
    hPairCongr, hLtCongr, hLtMeas, hEagerUnf, hEagerCongr⟩

/-- Twin `Verifier.fix_measure_schemas` (`native.rs:1524-1559`, 5 schemas). Consumes 13 holes. -/
theorem verifier_fix_measure_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {x : native.Fix} {Xh : FixHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L l Lh) (hF : FuelMatch v S_drop g K₀ L f Fh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hnext : v.next.val + 13 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_measure_schemas v l f x).eval
      (Twin.Body.Kernel.native.Verifier.fix_measure_schemas v l f x).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 13 ∧
      ClosedCheck L.E (tele2 P.N P.N) (Xh.sig P) (Xh.pair P (Model.Native.v 0) (Model.Native.v 1)) (Xh.pair P (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 (Xh.sig P) P.N) Model.Native.prop
        (Fh.ltApp P (Xh.mu P (Model.Native.v 0)) (Model.Native.v 1))
        (Fh.ltApp P (Xh.mu P (Model.Native.v 0)) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 P.N P.N P.N) Model.Native.prop
        (Fh.ltApp P (Xh.mu P (Xh.pair P (Model.Native.v 0) (Model.Native.v 1))) (Model.Native.v 2))
        (Fh.ltApp P (Model.Native.v 0) (Model.Native.v 2)) ∧
      ClosedCheck L.E (tele1 P.N) P.N (Xh.eagerApp (Model.Native.v 0))
        (Xh.ifTrue P B Lh (Model.Native.ap₂ (Model.Native.w Xh.beq) (Model.Native.v 0) (Model.Native.v 0))
          (Model.Native.v 0) (Model.Native.v 0)) ∧
      ClosedCheck L.E (tele1 P.N) P.N (Xh.eagerApp (Model.Native.v 0)) (Xh.eagerApp (Model.Native.v 0)) :=
  verifier_fix_measure_schemas_soundP_parts hst hW hL hF hX hnext legal hcall

start_proof fix_logic_check1_4P {v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : native.Verifier}
    {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {B : Bools L.E}
    {l : native.Logic} {Lh : LogicHeads L.E}
    {nat prop pp p pd d pa a pb bb dp e pp1 p1 pa1 a1 e1 ty pp2 p2 pa2 a2 ph h k lhs pp3 p3 e2 : U32}
    {o : Option InputId}
    {q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23
     r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 : Cursor pureSignature}
    (hst3 : VState G Δ v3) (hW : VWorld v3 S_drop g K₀ L P (some B)) (hL : LogicMatch v3 S_drop g K₀ L l Lh)
    (hrN : VRead L v3 S_drop g K₀ List.nil .nil nat P.N)
    (hrP : VRead L v3 S_drop g K₀ List.nil .nil prop Model.Native.prop)
    (hnext : v3.next.val + 10 < 2 ^ 32)
    (l3 : AllReplies (LegalReply pureClosures o) q3) (l4 : AllReplies (LegalReply pureClosures o) q4)
    (l5 : AllReplies (LegalReply pureClosures o) q5) (l6 : AllReplies (LegalReply pureClosures o) q6)
    (l7 : AllReplies (LegalReply pureClosures o) q7) (l8 : AllReplies (LegalReply pureClosures o) q8)
    (l9 : AllReplies (LegalReply pureClosures o) q9) (l10 : AllReplies (LegalReply pureClosures o) q10)
    (l11 : AllReplies (LegalReply pureClosures o) q11) (l12 : AllReplies (LegalReply pureClosures o) q12)
    (l13 : AllReplies (LegalReply pureClosures o) q13) (l14 : AllReplies (LegalReply pureClosures o) q14)
    (l15 : AllReplies (LegalReply pureClosures o) q15) (l16 : AllReplies (LegalReply pureClosures o) q16)
    (l17 : AllReplies (LegalReply pureClosures o) q17) (l18 : AllReplies (LegalReply pureClosures o) q18)
    (l19 : AllReplies (LegalReply pureClosures o) q19) (l20 : AllReplies (LegalReply pureClosures o) q20)
    (l21 : AllReplies (LegalReply pureClosures o) q21) (l22 : AllReplies (LegalReply pureClosures o) q22)
    (l23 : AllReplies (LegalReply pureClosures o) q23)
    (hh1 : (Twin.Body.Kernel.native.Verifier.hole v3).eval (Twin.Body.Kernel.native.Verifier.hole v3).entry q3 = .ok (((pp, p), v4), r3))
    (hh2 : (Twin.Body.Kernel.native.Verifier.hole v4).eval (Twin.Body.Kernel.native.Verifier.hole v4).entry q4 = .ok (((pd, d), v5), r4))
    (hh3 : (Twin.Body.Kernel.native.Verifier.hole v5).eval (Twin.Body.Kernel.native.Verifier.hole v5).entry q5 = .ok (((pa, a), v6), r5))
    (hh4 : (Twin.Body.Kernel.native.Verifier.hole v6).eval (Twin.Body.Kernel.native.Verifier.hole v6).entry q6 = .ok (((pb, bb), v7), r6))
    (hdp : (Twin.Body.Kernel.native.Verifier.decidable v7 l p).eval (Twin.Body.Kernel.native.Verifier.decidable v7 l p).entry q7 = .ok ((dp, v8), r7))
    (he : (Twin.Body.Kernel.native.Verifier.cdite v8 l p d a bb).eval (Twin.Body.Kernel.native.Verifier.cdite v8 l p d a bb).entry q8 = .ok ((e, v9), r8))
    (hty1 : (Twin.Body.Kernel.native.Verifier.typed v9 (Array.to_slice (Array.make 4#usize ([(pp, prop), (pd, dp), (pa, nat), (pb, nat)]))) nat e).eval
      (Twin.Body.Kernel.native.Verifier.typed v9 (Array.to_slice (Array.make 4#usize ([(pp, prop), (pd, dp), (pa, nat), (pb, nat)]))) nat e).entry q9 = .ok ((some (), v10), r9))
    (hh5 : (Twin.Body.Kernel.native.Verifier.hole v10).eval (Twin.Body.Kernel.native.Verifier.hole v10).entry q10 = .ok (((pp1, p1), v11), r10))
    (hh6 : (Twin.Body.Kernel.native.Verifier.hole v11).eval (Twin.Body.Kernel.native.Verifier.hole v11).entry q11 = .ok (((pa1, a1), v12), r11))
    (he1 : (Twin.Body.Kernel.native.Verifier.konst v12 p1 a1).eval (Twin.Body.Kernel.native.Verifier.konst v12 p1 a1).entry q12 = .ok ((e1, v13), r12))
    (hty : (Twin.Body.Kernel.native.Verifier.arrow v13 p1 nat).eval (Twin.Body.Kernel.native.Verifier.arrow v13 p1 nat).entry q13 = .ok ((ty, v14), r13))
    (hty2 : (Twin.Body.Kernel.native.Verifier.typed v14 (Array.to_slice (Array.make 2#usize ([(pp1, prop), (pa1, nat)]))) ty e1).eval
      (Twin.Body.Kernel.native.Verifier.typed v14 (Array.to_slice (Array.make 2#usize ([(pp1, prop), (pa1, nat)]))) ty e1).entry q14 = .ok ((some (), v15), r14))
    (hh7 : (Twin.Body.Kernel.native.Verifier.hole v15).eval (Twin.Body.Kernel.native.Verifier.hole v15).entry q15 = .ok (((pp2, p2), v16), r15))
    (hh8 : (Twin.Body.Kernel.native.Verifier.hole v16).eval (Twin.Body.Kernel.native.Verifier.hole v16).entry q16 = .ok (((pa2, a2), v17), r16))
    (hh9 : (Twin.Body.Kernel.native.Verifier.hole v17).eval (Twin.Body.Kernel.native.Verifier.hole v17).entry q17 = .ok (((ph, h), v18), r17))
    (hk : (Twin.Body.Kernel.native.Verifier.konst v18 p2 a2).eval (Twin.Body.Kernel.native.Verifier.konst v18 p2 a2).entry q18 = .ok ((k, v19), r18))
    (hlhs : (Twin.Body.Kernel.native.Verifier.app v19 k (Array.to_slice (Array.make 1#usize ([h])))).eval
      (Twin.Body.Kernel.native.Verifier.app v19 k (Array.to_slice (Array.make 1#usize ([h])))).entry q19 = .ok ((lhs, v20), r19))
    (hhold3 : (Twin.Body.Kernel.native.Verifier.holds v20 (Array.to_slice (Array.make 3#usize ([(pp2, prop), (pa2, nat), (ph, p2)]))) nat lhs a2).eval
      (Twin.Body.Kernel.native.Verifier.holds v20 (Array.to_slice (Array.make 3#usize ([(pp2, prop), (pa2, nat), (ph, p2)]))) nat lhs a2).entry q20 = .ok ((some (), v21), r20))
    (hh10 : (Twin.Body.Kernel.native.Verifier.hole v21).eval (Twin.Body.Kernel.native.Verifier.hole v21).entry q21 = .ok (((pp3, p3), v22), r21))
    (he2 : (Twin.Body.Kernel.native.Verifier.not v22 l p3).eval (Twin.Body.Kernel.native.Verifier.not v22 l p3).entry q22 = .ok ((e2, v23), r22))
    (hty4 : (Twin.Body.Kernel.native.Verifier.typed v23 (Array.to_slice (Array.make 1#usize ([(pp3, prop)]))) prop e2).eval
      (Twin.Body.Kernel.native.Verifier.typed v23 (Array.to_slice (Array.make 1#usize ([(pp3, prop)]))) prop e2).entry q23 = .ok ((some (), v24), r23)) :
    ∃ G24, VState G24 Δ v24 ∧ VExt v3 v24 ∧ v24.next.val = v3.next.val + 10 ∧
      ClosedCheck L.E (tele4 Model.Native.prop (Lh.dec (Model.Native.v 0)) P.N P.N) P.N
        (Lh.cditeNat P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Lh.cditeNat P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) ∧
      ClosedCheck L.E (tele2 Model.Native.prop P.N) (Model.Native.arrow (Model.Native.v 0) P.N)
        (Model.Native.konst (Model.Native.v 0) (Model.Native.v 1))
        (Model.Native.konst (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 Model.Native.prop P.N (Model.Native.v 0)) P.N
        (.app (Model.Native.konst (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2)) (Model.Native.v 1) ∧
      ClosedCheck L.E (tele1 Model.Native.prop) Model.Native.prop (Lh.not (Model.Native.v 0)) (Lh.not (Model.Native.v 0)) := by
  -- Check 1: cditeCongr (4 holes)
  obtain ⟨hst4, hx4, -, -, hn4, ha1, hrP0⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Model.Native.prop) hst3 ⟨List.nodup_nil, by simp⟩ (by omega) l3 hh1
  obtain ⟨hst5, hx5, -, af2, hn5, ha2, hrD0⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp]) (Γ := tele1 Model.Native.prop) (D := Lh.dec (Model.Native.v (k := 1) 0)) hst4 ⟨by simp, by simpa using ha1⟩ (by omega) l4 hh2
  have ha1_5 : pp.val < v5.next.val := Nat.lt_of_lt_of_le ha1 hx5.nextLe
  have and2 : ([pp, pd] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using af2, List.nodup_singleton _⟩
  obtain ⟨hst6, hx6, -, af3, hn6, ha3, hrA0⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp, pd]) (Γ := tele2 Model.Native.prop (Lh.dec (Model.Native.v 0))) (D := P.N) hst5
      ⟨and2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by omega) l5 hh3
  have ha1_6 : pp.val < v6.next.val := Nat.lt_of_lt_of_le ha1_5 hx6.nextLe
  have ha2_6 : pd.val < v6.next.val := Nat.lt_of_lt_of_le ha2 hx6.nextLe
  have and3 : ([pp, pd, pa] : List U32).Nodup :=
    List.nodup_append.mpr ⟨and2, List.nodup_singleton pa, fun x hx y hy => by simp at hy; subst hy; intro heq; exact af3 (heq ▸ hx)⟩
  let Γ4 := tele4 Model.Native.prop (Lh.dec (Model.Native.v 0)) P.N P.N
  obtain ⟨hst7, hx7, -, af4, hn7, ha4, hrB0⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp, pd, pa]) (Γ := tele3 Model.Native.prop (Lh.dec (Model.Native.v 0)) P.N) (D := P.N) hst6
      ⟨and3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩ (by omega) l6 hh4
  have hx37 := ((hx4.trans hx5).trans hx6).trans hx7
  have hrP1_7 : VRead L v7 S_drop g K₀ ([pp]) (tele1 Model.Native.prop) p (Model.Native.v (k := 1) 0) :=
    hrP0.mono ((hx5.trans hx6).trans hx7)
  obtain ⟨hst8, hx8, hn8, hrDp⟩ := v_decidableP hst7 (hL.of_vext hx37) hrP1_7 l7 hdp
  have hx38 := hx37.trans hx8
  have ha1_8 : pp.val < v8.next.val := Nat.lt_of_lt_of_le ha1_6 (hx7.trans hx8).nextLe
  have ha2_8 : pd.val < v8.next.val := Nat.lt_of_lt_of_le ha2_6 (hx7.trans hx8).nextLe
  have ha3_8 : pa.val < v8.next.val := Nat.lt_of_lt_of_le ha3 (hx7.trans hx8).nextLe
  revert hW hrN hrP l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 he hty1 hh5 hh6 he1 hty hty2
    hh7 hh8 hh9 hk hlhs hhold3 hh10 he2 hty4 hn4 af2 hn5 hrD0 hx6 af3 hn6 hrA0 hx7 af4 hn7 ha4 hrB0 hrP1_7
    hst8 hx8 hn8 hrDp hx38 ha1_8 ha2_8 ha3_8 and2 and3 Γ4

resume_proof fix_logic_check1_4P := by
  have ha4_8 : pb.val < v8.next.val := Nat.lt_of_lt_of_le ha4 hx8.nextLe
  have and4 : ([pp, pd, pa, pb] : List U32).Nodup :=
    List.nodup_append.mpr ⟨and3, List.nodup_singleton pb, fun x hx y hy => by simp at hy; subst hy; intro heq; exact af4 (heq ▸ hx)⟩
  have hrP4 : VRead L v8 S_drop g K₀ ([pp, pd, pa, pb]) Γ4 p (Model.Native.v (k := 4) 0) :=
    VRead.wkVar (VRead.wkVar (VRead.wkVar (hrP1_7.mono hx8) af2 ha2_8 (tele2 Model.Native.prop (Lh.dec (Model.Native.v 0))))
      af3 ha3_8 (tele3 Model.Native.prop (Lh.dec (Model.Native.v 0)) P.N)) af4 ha4_8 Γ4
  have hrD4 : VRead L v8 S_drop g K₀ ([pp, pd, pa, pb]) Γ4 d (Model.Native.v (k := 4) 1) :=
    VRead.wkVar (VRead.wkVar (hrD0.mono ((hx6.trans hx7).trans hx8)) af3 ha3_8 (tele3 Model.Native.prop (Lh.dec (Model.Native.v 0)) P.N)) af4 ha4_8 Γ4
  have hrA4 : VRead L v8 S_drop g K₀ ([pp, pd, pa, pb]) Γ4 a (Model.Native.v (k := 4) 2) :=
    VRead.wkVar (hrA0.mono (hx7.trans hx8)) af4 ha4_8 Γ4
  have hrB4 : VRead L v8 S_drop g K₀ ([pp, pd, pa, pb]) Γ4 bb (Model.Native.v (k := 4) 3) := hrB0.mono hx8
  obtain ⟨hst9, hx9, hn9, hrE⟩ := v_cditeP hst8 (hst3.vworld_mono hW hx38) (hL.of_vext hx38) hrP4 hrD4 hrA4 hrB4 l8 he
  have hx39 := hx38.trans hx9
  have ha1_9 : pp.val < v9.next.val := Nat.lt_of_lt_of_le ha1_8 hx9.nextLe
  have ha2_9 : pd.val < v9.next.val := Nat.lt_of_lt_of_le ha2_8 hx9.nextLe
  have ha3_9 : pa.val < v9.next.val := Nat.lt_of_lt_of_le ha3_8 hx9.nextLe
  have ha4_9 : pb.val < v9.next.val := Nat.lt_of_lt_of_le ha4_8 hx9.nextLe
  have hrN9 := hrN.mono hx39
  have hrP9 := hrP.mono hx39
  have htele1 : VTeles L v9 S_drop g K₀ ([(pp, prop), (pd, dp), (pa, nat), (pb, nat)] : List (U32 × U32)) Γ4 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil (by simp) ha1_9 hrP9)
      (by simpa using af2) ha2_9 (hrDp.mono hx9))
      (by simpa using af3) ha3_9 (hrN9.wkClosedEq (tele2 Model.Native.prop (Lh.dec (Model.Native.v 0))) (e1 := P.N) and2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)))
      (by simpa using af4) ha4_9 (hrN9.wkClosedEq (tele3 Model.Native.prop (Lh.dec (Model.Native.v 0)) P.N) (e1 := P.N) and3 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption))
  have hrN9_4 : VRead L v9 S_drop g K₀ ([pp, pd, pa, pb]) Γ4 nat P.N :=
    hrN9.wkClosedEq Γ4 and4 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption)
  revert hst9 hn9 hrE hx39 hrN9 hrP9 htele1 hrN9_4

resume_proof fix_logic_check1_4P := by
  obtain ⟨G10, hst10, hx10, hn10, hCdite⟩ := typed_listCheck (Γ := Γ4) (T := P.N)
    hst9 (hst3.vworld_mono hW hx39) (by rfl) (by rfl) (htele1) (by exact hrN9_4) (by exact hrE) l9 hty1 rfl
  have hx3_10 := hx39.trans hx10
  have hn10' : v10.next.val = v3.next.val + 4 := by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4]
  -- Check 2: constLamType (2 holes)
  obtain ⟨hst11, hx11, -, -, hn11, hb1, hrP1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Model.Native.prop) hst10 ⟨List.nodup_nil, by simp⟩ (by omega) l10 hh5
  obtain ⟨hst12, hx12, -, bf2, hn12, hb2, hrA1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp1]) (Γ := tele1 Model.Native.prop) (D := P.N) hst11 ⟨by simp, by simpa using hb1⟩ (by omega) l11 hh6
  have hb1_12 : pp1.val < v12.next.val := Nat.lt_of_lt_of_le hb1 hx12.nextLe
  have bnd2 : ([pp1, pa1] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using bf2, List.nodup_singleton _⟩
  have hrP2_12 : VRead L v12 S_drop g K₀ ([pp1, pa1]) (tele2 Model.Native.prop P.N) p1 (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrP1.mono hx12) bf2 hb2 (tele2 Model.Native.prop P.N)
  obtain ⟨hst13, hx13, hn13, hrE1⟩ := v_konstP hst12 hrP2_12 hrA1 l12 he1
  have hx10_13 := (hx11.trans hx12).trans hx13
  have hb1_13 : pp1.val < v13.next.val := Nat.lt_of_lt_of_le hb1_12 hx13.nextLe
  have hb2_13 : pa1.val < v13.next.val := Nat.lt_of_lt_of_le hb2 hx13.nextLe
  have hrN13 := hrN9.mono (hx10.trans hx10_13)
  obtain ⟨hst14, hx14, hn14, hrTy⟩ := v_arrowP hst13 (hrP2_12.mono hx13)
    (hrN13.wkClosedEq (tele2 Model.Native.prop P.N) (e1 := P.N) bnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)) l13 hty
  have hx10_14 := hx10_13.trans hx14
  have hx3_14 := hx3_10.trans hx10_14
  have hb1_14 : pp1.val < v14.next.val := Nat.lt_of_lt_of_le hb1_13 hx14.nextLe
  have hb2_14 : pa1.val < v14.next.val := Nat.lt_of_lt_of_le hb2_13 hx14.nextLe
  have htele2 : VTeles L v14 S_drop g K₀ ([(pp1, prop), (pa1, nat)] : List (U32 × U32)) (tele2 Model.Native.prop P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hb1_14 (hrP9.mono (hx10.trans hx10_14)))
      (by simpa using bf2) hb2_14 ((hrN13.mono hx14).wkClosedEq (tele1 Model.Native.prop) (e1 := P.N) (List.nodup_singleton _) (by simpa using hb1_14))
  revert hCdite hn10' hn11 hn12 hn13 hrE1 hst14 hx14 hn14 hrTy hx3_14 htele2

resume_proof fix_logic_check1_4P := by
  obtain ⟨G15, hst15, hx15, hn15, hConstLam⟩ := typed_listCheck (Γ := tele2 Model.Native.prop P.N)
    (T := Model.Native.arrow (Model.Native.v (k := 2) 0) P.N) hst14 (hst3.vworld_mono hW hx3_14)
    (by rfl) (by rfl) (htele2) (by exact hrTy) (by exact hrE1.mono hx14) l14 hty2 rfl
  have hx3_15 := hx3_14.trans hx15
  have hn15' : v15.next.val = v3.next.val + 6 := by rw [hn15, hn14, hn13, hn12, hn11, hn10']
  -- Check 3: constBeta (3 holes)
  obtain ⟨hst16, hx16, -, -, hn16, hc1, hrP2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Model.Native.prop) hst15 ⟨List.nodup_nil, by simp⟩ (by omega) l15 hh7
  obtain ⟨hst17, hx17, -, cf2, hn17, hc2, hrA2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp2]) (Γ := tele1 Model.Native.prop) (D := P.N) hst16 ⟨by simp, by simpa using hc1⟩ (by omega) l16 hh8
  have hc1_17 : pp2.val < v17.next.val := Nat.lt_of_lt_of_le hc1 hx17.nextLe
  have cnd2 : ([pp2, pa2] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using cf2, List.nodup_singleton _⟩
  let Γ3 := tele3 Model.Native.prop P.N (Model.Native.v 0)
  obtain ⟨hst18, hx18, -, cf3, hn18, hc3, hrH⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pp2, pa2]) (Γ := tele2 Model.Native.prop P.N)
      (D := Model.Native.v (k := 2) 0) hst17 ⟨cnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by omega) l17 hh9
  have hc1_18 : pp2.val < v18.next.val := Nat.lt_of_lt_of_le hc1_17 hx18.nextLe
  have hc2_18 : pa2.val < v18.next.val := Nat.lt_of_lt_of_le hc2 hx18.nextLe
  have cnd3 : ([pp2, pa2, ph] : List U32).Nodup :=
    List.nodup_append.mpr ⟨cnd2, List.nodup_singleton ph, fun x hx y hy => by simp at hy; subst hy; intro heq; exact cf3 (heq ▸ hx)⟩
  have hrP2_2 : VRead L v18 S_drop g K₀ ([pp2, pa2]) (tele2 Model.Native.prop P.N) p2 (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrP2.mono (hx17.trans hx18)) cf2 hc2_18 (tele2 Model.Native.prop P.N)
  have hrP3 : VRead L v18 S_drop g K₀ ([pp2, pa2, ph]) Γ3 p2 (Model.Native.v (k := 3) 0) := VRead.wkVar hrP2_2 cf3 hc3 Γ3
  have hrA3 : VRead L v18 S_drop g K₀ ([pp2, pa2, ph]) Γ3 a2 (Model.Native.v (k := 3) 1) := VRead.wkVar (hrA2.mono hx18) cf3 hc3 Γ3
  obtain ⟨hst19, hx19, hn19, hrK⟩ := v_konstP hst18 hrP3 hrA3 l18 hk
  obtain ⟨hst20, hx20, hn20, hrLhs⟩ := v_app1P hst19 hrK (hrH.mono hx19) l19 hlhs
  have hx15_20 := (((hx16.trans hx17).trans hx18).trans hx19).trans hx20
  have hx3_20 := hx3_15.trans hx15_20
  have hc1_20 : pp2.val < v20.next.val := Nat.lt_of_lt_of_le hc1_18 (hx19.trans hx20).nextLe
  have hc2_20 : pa2.val < v20.next.val := Nat.lt_of_lt_of_le hc2_18 (hx19.trans hx20).nextLe
  have hc3_20 : ph.val < v20.next.val := Nat.lt_of_lt_of_le hc3 (hx19.trans hx20).nextLe
  have hrN20 := hrN.mono hx3_20
  have htele3 : VTeles L v20 S_drop g K₀ ([(pp2, prop), (pa2, nat), (ph, p2)] : List (U32 × U32)) Γ3 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hc1_20 (hrP.mono hx3_20))
      (by simpa using cf2) hc2_20 (hrN20.wkClosedEq (tele1 Model.Native.prop) (e1 := P.N) (List.nodup_singleton _) (by simpa using hc1_20)))
      (by simpa using cf3) hc3_20 (hrP2_2.mono (hx19.trans hx20))
  have hrN20_3 : VRead L v20 S_drop g K₀ ([pp2, pa2, ph]) Γ3 nat P.N :=
    hrN20.wkClosedEq Γ3 cnd3 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption)
  revert hConstLam hn15' hn16 hn17 hn18 hrA3 hx19 hn19 hst20 hx20 hn20 hrLhs hx3_20 htele3 hrN20_3 Γ3

resume_proof fix_logic_check1_4P := by
  obtain ⟨G21, hst21, hx21, hn21, hConstBeta⟩ := holds_listCheck (Γ := Γ3) (T := P.N)
    hst20 (hst3.vworld_mono hW hx3_20) (by rfl) (by rfl) (htele3) (by exact hrN20_3)
    (by exact hrLhs) (by exact hrA3.mono (hx19.trans hx20)) l20 hhold3 rfl
  have hx3_21 := hx3_20.trans hx21
  have hn21' : v21.next.val = v3.next.val + 9 := by rw [hn21, hn20, hn19, hn18, hn17, hn16, hn15']
  -- Check 4: notType (1 hole)
  obtain ⟨hst22, hx22, -, -, hn22, hd1, hrP3'⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Model.Native.prop) hst21 ⟨List.nodup_nil, by simp⟩ (by omega) l21 hh10
  obtain ⟨hst23, hx23, hn23, hrE2⟩ := v_notP hst22 (hL.of_vext (hx3_21.trans hx22)) hrP3' l22 he2
  have hx3_23 := (hx3_21.trans hx22).trans hx23
  have hd1_23 : pp3.val < v23.next.val := Nat.lt_of_lt_of_le hd1 hx23.nextLe
  have hrP23 := hrP.mono hx3_23
  have htele4 : VTeles L v23 S_drop g K₀ ([(pp3, prop)] : List (U32 × U32)) (tele1 Model.Native.prop) :=
    VTeles.snoc VTeles.nil (by simp) hd1_23 hrP23
  have hrP23_1 : VRead L v23 S_drop g K₀ ([pp3]) (tele1 Model.Native.prop) prop Model.Native.prop :=
    hrP23.wkClosedEq (tele1 Model.Native.prop) (List.nodup_singleton _) (by simpa using hd1_23)
  revert hConstBeta hn21' hn22 hst23 hn23 hrE2 hx3_23 htele4 hrP23_1

finish_proof fix_logic_check1_4P := by
  obtain ⟨G24, hst24, hx24, hn24, hNotTy⟩ := typed_listCheck (Γ := tele1 Model.Native.prop) (T := Model.Native.prop)
    hst23 (hst3.vworld_mono hW hx3_23) (by rfl) (by rfl) (htele4) (by exact hrP23_1) (by exact hrE2) l23 hty4 rfl
  exact ⟨G24, hst24, hx3_23.trans hx24, by rw [hn24, hn23, hn22, hn21'], hCdite, hConstLam, hConstBeta, hNotTy⟩

start_proof fix_logic_check5_8P {v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 : native.Verifier}
    {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {B : Bools L.E}
    {l : native.Logic} {Lh : LogicHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {nat prop b pa3 a3 pb1 bb1 e3 pa4 a4 pb2 bb2 e4 pa5 a5 pb3 bb3 e5 p4 ty1 val1 : U32}
    {o : Option InputId}
    {q24 q25 q26 q27 q28 q29 q30 q31 q32 q33 q34 q35 q36 q37 q38 q39
     r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34 r35 r36 r37 r38 r39 : Cursor pureSignature}
    (hst24 : VState G Δ v24) (hW : VWorld v24 S_drop g K₀ L P (some B))
    (hL : LogicMatch v24 S_drop g K₀ L l Lh) (hX : FixMatch v24 S_drop g K₀ L x Xh)
    (hrN : VRead L v24 S_drop g K₀ List.nil .nil nat P.N)
    (hrP : VRead L v24 S_drop g K₀ List.nil .nil prop Model.Native.prop)
    (hrB : VRead L v24 S_drop g K₀ List.nil .nil b B.B)
    (hnext : v24.next.val + 6 < 2 ^ 32)
    (l24 : AllReplies (LegalReply pureClosures o) q24) (l25 : AllReplies (LegalReply pureClosures o) q25)
    (l26 : AllReplies (LegalReply pureClosures o) q26) (l27 : AllReplies (LegalReply pureClosures o) q27)
    (l28 : AllReplies (LegalReply pureClosures o) q28) (l29 : AllReplies (LegalReply pureClosures o) q29)
    (l30 : AllReplies (LegalReply pureClosures o) q30) (l31 : AllReplies (LegalReply pureClosures o) q31)
    (l32 : AllReplies (LegalReply pureClosures o) q32) (l33 : AllReplies (LegalReply pureClosures o) q33)
    (l34 : AllReplies (LegalReply pureClosures o) q34) (l35 : AllReplies (LegalReply pureClosures o) q35)
    (l36 : AllReplies (LegalReply pureClosures o) q36) (l37 : AllReplies (LegalReply pureClosures o) q37)
    (l38 : AllReplies (LegalReply pureClosures o) q38) (l39 : AllReplies (LegalReply pureClosures o) q39)
    (hh11 : (Twin.Body.Kernel.native.Verifier.hole v24).eval (Twin.Body.Kernel.native.Verifier.hole v24).entry q24 = .ok (((pa3, a3), v25), r24))
    (hh12 : (Twin.Body.Kernel.native.Verifier.hole v25).eval (Twin.Body.Kernel.native.Verifier.hole v25).entry q25 = .ok (((pb1, bb1), v26), r25))
    (he3 : (Twin.Body.Kernel.native.Verifier.eq_nat v26 x a3 bb1).eval (Twin.Body.Kernel.native.Verifier.eq_nat v26 x a3 bb1).entry q26 = .ok ((e3, v27), r26))
    (hty5 : (Twin.Body.Kernel.native.Verifier.typed v27 (Array.to_slice (Array.make 2#usize ([(pa3, nat), (pb1, nat)]))) prop e3).eval
      (Twin.Body.Kernel.native.Verifier.typed v27 (Array.to_slice (Array.make 2#usize ([(pa3, nat), (pb1, nat)]))) prop e3).entry q27 = .ok ((some (), v28), r27))
    (hh13 : (Twin.Body.Kernel.native.Verifier.hole v28).eval (Twin.Body.Kernel.native.Verifier.hole v28).entry q28 = .ok (((pa4, a4), v29), r28))
    (hh14 : (Twin.Body.Kernel.native.Verifier.hole v29).eval (Twin.Body.Kernel.native.Verifier.hole v29).entry q29 = .ok (((pb2, bb2), v30), r29))
    (he4 : (Twin.Body.Kernel.native.Verifier.eq v30 x.eq b a4 bb2).eval (Twin.Body.Kernel.native.Verifier.eq v30 x.eq b a4 bb2).entry q30 = .ok ((e4, v31), r30))
    (hty6 : (Twin.Body.Kernel.native.Verifier.typed v31 (Array.to_slice (Array.make 2#usize ([(pa4, b), (pb2, b)]))) prop e4).eval
      (Twin.Body.Kernel.native.Verifier.typed v31 (Array.to_slice (Array.make 2#usize ([(pa4, b), (pb2, b)]))) prop e4).entry q31 = .ok ((some (), v32), r31))
    (hh15 : (Twin.Body.Kernel.native.Verifier.hole v32).eval (Twin.Body.Kernel.native.Verifier.hole v32).entry q32 = .ok (((pa5, a5), v33), r32))
    (hh16 : (Twin.Body.Kernel.native.Verifier.hole v33).eval (Twin.Body.Kernel.native.Verifier.hole v33).entry q33 = .ok (((pb3, bb3), v34), r33))
    (he5 : (Twin.Body.Kernel.native.Verifier.app2 v34 x.dec_eq_bool a5 bb3).eval (Twin.Body.Kernel.native.Verifier.app2 v34 x.dec_eq_bool a5 bb3).entry q34 = .ok ((e5, v35), r34))
    (hp4 : (Twin.Body.Kernel.native.Verifier.eq v35 x.eq b a5 bb3).eval (Twin.Body.Kernel.native.Verifier.eq v35 x.eq b a5 bb3).entry q35 = .ok ((p4, v36), r35))
    (hty1' : (Twin.Body.Kernel.native.Verifier.decidable v36 l p4).eval (Twin.Body.Kernel.native.Verifier.decidable v36 l p4).entry q36 = .ok ((ty1, v37), r36))
    (hty7 : (Twin.Body.Kernel.native.Verifier.typed v37 (Array.to_slice (Array.make 2#usize ([(pa5, b), (pb3, b)]))) ty1 e5).eval
      (Twin.Body.Kernel.native.Verifier.typed v37 (Array.to_slice (Array.make 2#usize ([(pa5, b), (pb3, b)]))) ty1 e5).entry q37 = .ok ((some (), v38), r37))
    (hbl : (Twin.Body.Kernel.native.Verifier.bool_lit v38 true).eval (Twin.Body.Kernel.native.Verifier.bool_lit v38 true).entry q38 = .ok ((some val1, v39), r38))
    (hty8 : (Twin.Body.Kernel.native.Verifier.typed v39 (Array.to_slice (Std.Array.empty (U32 × U32))) b val1).eval
      (Twin.Body.Kernel.native.Verifier.typed v39 (Array.to_slice (Std.Array.empty (U32 × U32))) b val1).entry q39 = .ok ((some (), v40), r39)) :
    ∃ G40, VState G40 Δ v40 ∧ VExt v24 v40 ∧ v40.next.val = v24.next.val + 6 ∧
      ClosedCheck L.E (tele2 P.N P.N) Model.Native.prop (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1)) (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 B.B B.B) Model.Native.prop (Xh.eqApp B.B (Model.Native.v 0) (Model.Native.v 1)) (Xh.eqApp B.B (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 B.B B.B) (Lh.dec (Xh.eqApp B.B (Model.Native.v 0) (Model.Native.v 1)))
        (Model.Native.ap₂ (Model.Native.w Xh.decEqBool) (Model.Native.v 0) (Model.Native.v 1))
        (Model.Native.ap₂ (Model.Native.w Xh.decEqBool) (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E tele0 B.bool B.tt B.tt := by
  -- Check 5: eqNatType (2 holes)
  obtain ⟨hst25, hx25, -, -, hn25, ha1, hrA3⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N) hst24 ⟨List.nodup_nil, by simp⟩ (by omega) l24 hh11
  obtain ⟨hst26, hx26, -, af2, hn26, ha2, hrB1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pa3]) (Γ := tele1 P.N) (D := P.N) hst25 ⟨by simp, by simpa using ha1⟩ (by omega) l25 hh12
  have hx24_26 := hx25.trans hx26
  have ha1_26 : pa3.val < v26.next.val := Nat.lt_of_lt_of_le ha1 hx26.nextLe
  have and2 : ([pa3, pb1] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using af2, List.nodup_singleton _⟩
  have hrA3_2 : VRead L v26 S_drop g K₀ ([pa3, pb1]) (tele2 P.N P.N) a3 (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrA3.mono hx26) af2 ha2 (tele2 P.N P.N)
  obtain ⟨hst27, hx27, hn27, hrE3⟩ := v_eq_natP hst26 (hst24.vworld_mono hW hx24_26) (hX.of_vext hx24_26) hrA3_2 hrB1 l26 he3
  have hx24_27 := hx24_26.trans hx27
  have ha1_27 : pa3.val < v27.next.val := Nat.lt_of_lt_of_le ha1_26 hx27.nextLe
  have ha2_27 : pb1.val < v27.next.val := Nat.lt_of_lt_of_le ha2 hx27.nextLe
  have hrN27 := hrN.mono hx24_27
  have htele5 : VTeles L v27 S_drop g K₀ ([(pa3, nat), (pb1, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) ha1_27 hrN27) (by simpa using af2) ha2_27
      (hrN27.wkClosedEq (tele1 P.N) (e1 := P.N) (List.nodup_singleton _) (by simpa using ha1_27))
  have hrP27_2 : VRead L v27 S_drop g K₀ ([pa3, pb1]) (tele2 P.N P.N) prop Model.Native.prop :=
    (hrP.mono hx24_27).wkClosedEq (tele2 P.N P.N) and2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  revert hL hrB l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 hty5 hh13 hh14 he4 hty6 hh15 hh16 he5 hp4
    hty1' hty7 hbl hty8 hn25 hn26 hst27 hn27 hrE3 hx24_27 htele5 hrP27_2

resume_proof fix_logic_check5_8P := by
  obtain ⟨G28, hst28, hx28, hn28, hEqNat⟩ := typed_listCheck (Γ := tele2 P.N P.N) (T := Model.Native.prop)
    hst27 (hst24.vworld_mono hW hx24_27) (by rfl) (by rfl) (htele5) (by exact hrP27_2) (by exact hrE3) l27 hty5 rfl
  have hx24_28 := hx24_27.trans hx28
  have hn28' : v28.next.val = v24.next.val + 2 := by rw [hn28, hn27, hn26, hn25]
  -- Check 6: eqBoolType (2 holes)
  obtain ⟨hst29, hx29, -, -, hn29, hb1, hrA4⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := B.B) hst28 ⟨List.nodup_nil, by simp⟩ (by omega) l28 hh13
  obtain ⟨hst30, hx30, -, bf2, hn30, hb2, hrB2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pa4]) (Γ := tele1 B.B) (D := B.B) hst29 ⟨by simp, by simpa using hb1⟩ (by omega) l29 hh14
  have hx24_30 := (hx24_28.trans hx29).trans hx30
  have hb1_30 : pa4.val < v30.next.val := Nat.lt_of_lt_of_le hb1 hx30.nextLe
  have bnd2 : ([pa4, pb2] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using bf2, List.nodup_singleton _⟩
  have hrA4_2 : VRead L v30 S_drop g K₀ ([pa4, pb2]) (tele2 B.B B.B) a4 (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrA4.mono hx30) bf2 hb2 (tele2 B.B B.B)
  have hrB30 := hrB.mono hx24_30
  obtain ⟨hst31, hx31, hn31, hrE4⟩ := v_eqP hst30 (hst24.vworld_mono hW hx24_30)
    (cfootprint_of_vext hX.footEq hx24_30) hX.keptEq hX.eq
    (hrB30.wkClosedEq (tele2 B.B B.B) (e1 := B.B) bnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption))
    hrA4_2 hrB2 l30 he4
  have hx24_31 := hx24_30.trans hx31
  have hb1_31 : pa4.val < v31.next.val := Nat.lt_of_lt_of_le hb1_30 hx31.nextLe
  have hb2_31 : pb2.val < v31.next.val := Nat.lt_of_lt_of_le hb2 hx31.nextLe
  have hrB31 := hrB30.mono hx31
  have htele6 : VTeles L v31 S_drop g K₀ ([(pa4, b), (pb2, b)] : List (U32 × U32)) (tele2 B.B B.B) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hb1_31 hrB31) (by simpa using bf2) hb2_31
      (hrB31.wkClosedEq (tele1 B.B) (e1 := B.B) (List.nodup_singleton _) (by simpa using hb1_31))
  have hrP31_2 : VRead L v31 S_drop g K₀ ([pa4, pb2]) (tele2 B.B B.B) prop Model.Native.prop :=
    (hrP.mono hx24_31).wkClosedEq (tele2 B.B B.B) bnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  revert hEqNat hn28' hn29 hn30 hst31 hn31 hrE4 hx24_31 htele6 hrP31_2

resume_proof fix_logic_check5_8P := by
  obtain ⟨G32, hst32, hx32, hn32, hEqBool⟩ := typed_listCheck (Γ := tele2 B.B B.B) (T := Model.Native.prop)
    hst31 (hst24.vworld_mono hW hx24_31) (by rfl) (by rfl) (htele6) (by exact hrP31_2) (by exact hrE4) l31 hty6 rfl
  have hx24_32 := hx24_31.trans hx32
  have hn32' : v32.next.val = v24.next.val + 4 := by rw [hn32, hn31, hn30, hn29, hn28']
  -- Check 7: decEqBoolType (2 holes)
  obtain ⟨hst33, hx33, -, -, hn33, hc1, hrA5⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := B.B) hst32 ⟨List.nodup_nil, by simp⟩ (by omega) l32 hh15
  obtain ⟨hst34, hx34, -, cf2, hn34, hc2, hrB3⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pa5]) (Γ := tele1 B.B) (D := B.B) hst33 ⟨by simp, by simpa using hc1⟩ (by omega) l33 hh16
  have hx24_34 := (hx24_32.trans hx33).trans hx34
  have hc1_34 : pa5.val < v34.next.val := Nat.lt_of_lt_of_le hc1 hx34.nextLe
  have cnd2 : ([pa5, pb3] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using cf2, List.nodup_singleton _⟩
  have hrA5_2 : VRead L v34 S_drop g K₀ ([pa5, pb3]) (tele2 B.B B.B) a5 (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrA5.mono hx34) cf2 hc2 (tele2 B.B B.B)
  obtain ⟨hst35, hx35, hn35, hrE5⟩ := v_app2P hst34 (cfootprint_of_vext hX.footDecEqBool hx24_34) hX.keptDecEqBool hX.decEqBool hrA5_2 hrB3 l34 he5
  have hx24_35 := hx24_34.trans hx35
  have hc1_35 : pa5.val < v35.next.val := Nat.lt_of_lt_of_le hc1_34 hx35.nextLe
  have hc2_35 : pb3.val < v35.next.val := Nat.lt_of_lt_of_le hc2 hx35.nextLe
  obtain ⟨hst36, hx36, hn36, hrP4⟩ := v_eqP hst35 (hst24.vworld_mono hW hx24_35)
    (cfootprint_of_vext hX.footEq hx24_35) hX.keptEq hX.eq
    ((hrB.mono hx24_35).wkClosedEq (tele2 B.B B.B) (e1 := B.B) cnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption))
    (hrA5_2.mono hx35) (hrB3.mono hx35) l35 hp4
  have hx24_36 := hx24_35.trans hx36
  obtain ⟨hst37, hx37, hn37, hrTy1⟩ := v_decidableP hst36 (hL.of_vext hx24_36) hrP4 l36 hty1'
  have hx24_37 := hx24_36.trans hx37
  have hc1_37 : pa5.val < v37.next.val := Nat.lt_of_lt_of_le hc1_35 (hx36.trans hx37).nextLe
  have hc2_37 : pb3.val < v37.next.val := Nat.lt_of_lt_of_le hc2_35 (hx36.trans hx37).nextLe
  have hrB37 := hrB.mono hx24_37
  have htele7 : VTeles L v37 S_drop g K₀ ([(pa5, b), (pb3, b)] : List (U32 × U32)) (tele2 B.B B.B) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hc1_37 hrB37) (by simpa using cf2) hc2_37
      (hrB37.wkClosedEq (tele1 B.B) (e1 := B.B) (List.nodup_singleton _) (by simpa using hc1_37))
  revert hEqBool hn32' hn33 hn34 hn35 hrE5 hx36 hn36 hst37 hx37 hn37 hrTy1 hx24_37 htele7

resume_proof fix_logic_check5_8P := by
  obtain ⟨G38, hst38, hx38, hn38, hDecEqBool⟩ := typed_listCheck (Γ := tele2 B.B B.B)
    (T := Lh.dec (Xh.eqApp B.B (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1)))
    hst37 (hst24.vworld_mono hW hx24_37) (by rfl) (by rfl) (htele7) (by exact hrTy1) (by exact hrE5.mono (hx36.trans hx37)) l37 hty7 rfl
  have hx24_38 := hx24_37.trans hx38
  -- Check 8: trueType (0 holes)
  obtain ⟨B', hB', hst39, hx39, hn39, hrVal1⟩ :=
    v_bool_litP (ps := List.nil) (Γ := .nil) hst38 (hst24.vworld_mono hW hx24_38) ⟨List.nodup_nil, by simp⟩ l38 hbl
  cases Option.some.inj hB'
  have hx24_39 := hx24_38.trans hx39
  revert hn38 hDecEqBool hst39 hn39 hrVal1 hx24_39

finish_proof fix_logic_check5_8P := by
  obtain ⟨G40, hst40, hx40, hn40, hTrueTy⟩ := typed_listCheck (Γ := tele0) (T := B.B)
    hst39 (hst24.vworld_mono hW hx24_39) (by rfl) (by rfl) (VTeles.nil) (by exact hrB.mono hx24_39) (by exact hrVal1) l39 hty8 rfl
  exact ⟨G40, hst40, hx24_39.trans hx40,
    by rw [hn40, hn39, hn38, hn37, hn36, hn35, hn34, hn33, hn32'], hEqNat, hEqBool, hDecEqBool, hTrueTy⟩

start_proof verifier_fix_logic_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L l Lh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hnext : v.next.val + 16 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_logic_schemas v l x).eval
      (Twin.Body.Kernel.native.Verifier.fix_logic_schemas v l x).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 16 ∧
      ClosedCheck L.E (tele4 Model.Native.prop (Lh.dec (Model.Native.v 0)) P.N P.N) P.N
        (Lh.cditeNat P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Lh.cditeNat P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) ∧
      ClosedCheck L.E (tele2 Model.Native.prop P.N) (Model.Native.arrow (Model.Native.v 0) P.N)
        (Model.Native.konst (Model.Native.v 0) (Model.Native.v 1))
        (Model.Native.konst (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 Model.Native.prop P.N (Model.Native.v 0)) P.N
        (.app (Model.Native.konst (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2)) (Model.Native.v 1) ∧
      ClosedCheck L.E (tele1 Model.Native.prop) Model.Native.prop (Lh.not (Model.Native.v 0)) (Lh.not (Model.Native.v 0)) ∧
      ClosedCheck L.E (tele2 P.N P.N) Model.Native.prop (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1)) (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 B.B B.B) Model.Native.prop (Xh.eqApp B.B (Model.Native.v 0) (Model.Native.v 1)) (Xh.eqApp B.B (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 B.B B.B) (Lh.dec (Xh.eqApp B.B (Model.Native.v 0) (Model.Native.v 1)))
        (Model.Native.ap₂ (Model.Native.w Xh.decEqBool) (Model.Native.v 0) (Model.Native.v 1))
        (Model.Native.ap₂ (Model.Native.w Xh.decEqBool) (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E tele0 B.bool B.tt B.tt := by
  rw [Twin.Body.Kernel.native.Verifier.fix_logic_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨prop, v2⟩, _, hprop, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨o0, hbt, hcall⟩ := body_bind_lift_ok hcall
  rcases o0 with _ | bty
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨b, v3⟩, _, hb, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrP⟩ := v_propP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hprop
  obtain ⟨B, ff, tt, hBl, -, hBM⟩ := v_bool_type (hst.vworld_mono hW (hx1.trans hx2)) hbt
  subst hBl
  obtain ⟨hst3, hx3, hn3, hrB⟩ := v_cP (ps := List.nil) (Γ := .nil) hst2 ⟨List.nodup_nil, by simp⟩ hBM.footBool hBM.keptBool hBM.bool l2 hb
  have hx13 := (hx1.trans hx2).trans hx3
  -- Checks 1..4
  obtain ⟨⟨⟨pp, p⟩, v4⟩, _, hh1, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨⟨pd, d⟩, v5⟩, _, hh2, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨⟨pa, a⟩, v6⟩, _, hh3, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨⟨pb, bb⟩, v7⟩, _, hh4, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨dp, v8⟩, _, hdp, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨e, v9⟩, _, he, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨sl0, hsl0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl0; cases Result.ok_injective hsl0
  obtain ⟨⟨o1, v10⟩, _, hty1, l10, hcall⟩ := body_bind_legal l9 hcall
  rcases o1 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨⟨pp1, p1⟩, v11⟩, _, hh5, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨⟨⟨pa1, a1⟩, v12⟩, _, hh6, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨⟨e1, v13⟩, _, he1, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨ty, v14⟩, _, hty, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨sl1, hsl1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl1; cases Result.ok_injective hsl1
  obtain ⟨⟨o2, v15⟩, _, hty2, l15, hcall⟩ := body_bind_legal l14 hcall
  rcases o2 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  revert hL hX hcall l3 hn1 hrN hx2 hn2 hrP hst3 hx3 hn3 hrB hx13 hh1 l4 hh2 l5 hh3 l6 hh4 l7 hdp l8 he l9
    hty1 l10 hh5 l11 hh6 l12 he1 l13 hty l14 hty2 l15 hnext

resume_proof verifier_fix_logic_schemas_soundP_parts := by
  obtain ⟨⟨⟨pp2, p2⟩, v16⟩, _, hh7, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨⟨pa2, a2⟩, v17⟩, _, hh8, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨⟨⟨ph, h⟩, v18⟩, _, hh9, l18, hcall⟩ := body_bind_legal l17 hcall
  obtain ⟨⟨k, v19⟩, _, hk, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨sl2, hsl2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl2; cases Result.ok_injective hsl2
  obtain ⟨⟨lhs, v20⟩, _, hlhs, l20, hcall⟩ := body_bind_legal l19 hcall
  obtain ⟨sl3, hsl3, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl3; cases Result.ok_injective hsl3
  obtain ⟨⟨o3, v21⟩, _, hhold3, l21, hcall⟩ := body_bind_legal l20 hcall
  rcases o3 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨⟨pp3, p3⟩, v22⟩, _, hh10, l22, hcall⟩ := body_bind_legal l21 hcall
  obtain ⟨⟨e2, v23⟩, _, he2, l23, hcall⟩ := body_bind_legal l22 hcall
  obtain ⟨sl4, hsl4, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl4; cases Result.ok_injective hsl4
  obtain ⟨⟨o4, v24⟩, _, hty4, l24, hcall⟩ := body_bind_legal l23 hcall
  rcases o4 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  revert hh7 l16 hcall hh8 l17 hh9 l18 hk l19 hlhs l20 hhold3 l21 hh10 l22 he2 l23 hty4 l24

resume_proof verifier_fix_logic_schemas_soundP_parts := by
  dsimp only at hh1 hh2 hh3 hh4 hdp he hty1 hh5 hh6 he1 hty hty2 hh7 hh8 hh9 hk hlhs hhold3 hh10 he2 hty4
  obtain ⟨G24, hst24, hx3_24, hn24, hCdite, hConstLam, hConstBeta, hNotTy⟩ :=
    fix_logic_check1_4P hst3 (hst.vworld_mono hW hx13) (hL.of_vext hx13)
      (hrN.mono (hx2.trans hx3)) (hrP.mono hx3) (by rw [hn3, hn2, hn1]; omega)
      l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23
      hh1 hh2 hh3 hh4 hdp he hty1 hh5 hh6 he1 hty hty2 hh7 hh8 hh9 hk hlhs hhold3 hh10 he2 hty4
  have hx1_24 := hx13.trans hx3_24
  -- Checks 5..8
  revert hst24 hx3_24 hn24 hCdite hConstLam hConstBeta hNotTy hx1_24

resume_proof verifier_fix_logic_schemas_soundP_parts := by
  obtain ⟨⟨⟨pa3, a3⟩, v25⟩, _, hh11, l25, hcall⟩ := body_bind_legal l24 hcall
  obtain ⟨⟨⟨pb1, bb1⟩, v26⟩, _, hh12, l26, hcall⟩ := body_bind_legal l25 hcall
  obtain ⟨⟨e3, v27⟩, _, he3, l27, hcall⟩ := body_bind_legal l26 hcall
  obtain ⟨sl5, hsl5, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl5; cases Result.ok_injective hsl5
  obtain ⟨⟨o5, v28⟩, _, hty5, l28, hcall⟩ := body_bind_legal l27 hcall
  rcases o5 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨⟨pa4, a4⟩, v29⟩, _, hh13, l29, hcall⟩ := body_bind_legal l28 hcall
  obtain ⟨⟨⟨pb2, bb2⟩, v30⟩, _, hh14, l30, hcall⟩ := body_bind_legal l29 hcall
  obtain ⟨⟨e4, v31⟩, _, he4, l31, hcall⟩ := body_bind_legal l30 hcall
  obtain ⟨sl6, hsl6, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl6; cases Result.ok_injective hsl6
  obtain ⟨⟨o6, v32⟩, _, hty6, l32, hcall⟩ := body_bind_legal l31 hcall
  rcases o6 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  revert hh11 l25 hcall hh12 l26 he3 l27 hty5 l28 hh13 l29 hh14 l30 he4 l31 hty6 l32

resume_proof verifier_fix_logic_schemas_soundP_parts := by
  obtain ⟨⟨⟨pa5, a5⟩, v33⟩, _, hh15, l33, hcall⟩ := body_bind_legal l32 hcall
  obtain ⟨⟨⟨pb3, bb3⟩, v34⟩, _, hh16, l34, hcall⟩ := body_bind_legal l33 hcall
  obtain ⟨⟨e5, v35⟩, _, he5, l35, hcall⟩ := body_bind_legal l34 hcall
  obtain ⟨⟨p4, v36⟩, _, hp4, l36, hcall⟩ := body_bind_legal l35 hcall
  obtain ⟨⟨ty1, v37⟩, _, hty1', l37, hcall⟩ := body_bind_legal l36 hcall
  obtain ⟨sl7, hsl7, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl7; cases Result.ok_injective hsl7
  obtain ⟨⟨o7, v38⟩, _, hty7, l38, hcall⟩ := body_bind_legal l37 hcall
  rcases o7 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨o8, v39⟩, _, hbl, l39, hcall⟩ := body_bind_legal l38 hcall
  rcases o8 with _ | val1
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨sl8, hsl8, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hsl8; cases Result.ok_injective hsl8
  obtain ⟨⟨o9, v40⟩, _, hty8, _, hcall⟩ := body_bind_legal l39 hcall
  rcases o9 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  revert hh15 l33 hh16 l34 he5 l35 hp4 l36 hty1' l37 hty7 l38 hbl l39 hty8

finish_proof verifier_fix_logic_schemas_soundP_parts := by
  obtain ⟨G40, hst40, hx24_40, hn40, hEqNat, hEqBool, hDecEqBool, hTrueTy⟩ :=
    fix_logic_check5_8P hst24 (hst.vworld_mono hW hx1_24) (hL.of_vext hx1_24) (hX.of_vext hx1_24)
      (hrN.mono ((hx2.trans hx3).trans hx3_24)) (hrP.mono (hx3.trans hx3_24)) (hrB.mono hx3_24)
      (by rw [hn24, hn3, hn2, hn1]; omega)
      l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39
      hh11 hh12 he3 hty5 hh13 hh14 he4 hty6 hh15 hh16 he5 hp4 hty1' hty7 hbl hty8
  exact ⟨G40, B, rfl, hst40, hx1_24.trans hx24_40, by rw [hn40, hn24, hn3, hn2, hn1],
    hCdite, hConstLam, hConstBeta, hNotTy, hEqNat, hEqBool, hDecEqBool, hTrueTy⟩

/-- Twin `Verifier.fix_logic_schemas` (`native.rs:1562-1612`, 8 schemas). Consumes 16 holes. -/
theorem verifier_fix_logic_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L l Lh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hnext : v.next.val + 16 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_logic_schemas v l x).eval
      (Twin.Body.Kernel.native.Verifier.fix_logic_schemas v l x).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 16 ∧
      ClosedCheck L.E (tele4 Model.Native.prop (Lh.dec (Model.Native.v 0)) P.N P.N) P.N
        (Lh.cditeNat P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Lh.cditeNat P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) ∧
      ClosedCheck L.E (tele2 Model.Native.prop P.N) (Model.Native.arrow (Model.Native.v 0) P.N)
        (Model.Native.konst (Model.Native.v 0) (Model.Native.v 1))
        (Model.Native.konst (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 Model.Native.prop P.N (Model.Native.v 0)) P.N
        (.app (Model.Native.konst (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2)) (Model.Native.v 1) ∧
      ClosedCheck L.E (tele1 Model.Native.prop) Model.Native.prop (Lh.not (Model.Native.v 0)) (Lh.not (Model.Native.v 0)) ∧
      ClosedCheck L.E (tele2 P.N P.N) Model.Native.prop (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1)) (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 B.B B.B) Model.Native.prop (Xh.eqApp B.B (Model.Native.v 0) (Model.Native.v 1)) (Xh.eqApp B.B (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 B.B B.B) (Lh.dec (Xh.eqApp B.B (Model.Native.v 0) (Model.Native.v 1)))
        (Model.Native.ap₂ (Model.Native.w Xh.decEqBool) (Model.Native.v 0) (Model.Native.v 1))
        (Model.Native.ap₂ (Model.Native.w Xh.decEqBool) (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E tele0 B.bool B.tt B.tt :=
  verifier_fix_logic_schemas_soundP_parts hst hW hL hX hnext legal hcall

start_proof fix_step_check1_2P {v v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 : native.Verifier}
    {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {nat fun_ty pg gv pm m pn n pr r mn rt sl lhs rhs step_ty ph h pm1 m1 pn1 n1 pr1 r1 mn1 rt1 e : U32}
    {o : Option InputId}
    {q q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20
     r0 r1' r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hnext : v.next.val + 39 < 2 ^ 32)
    (l0 : AllReplies (LegalReply pureClosures o) q) (l1 : AllReplies (LegalReply pureClosures o) q1)
    (l2 : AllReplies (LegalReply pureClosures o) q2) (l3 : AllReplies (LegalReply pureClosures o) q3)
    (l4 : AllReplies (LegalReply pureClosures o) q4) (l5 : AllReplies (LegalReply pureClosures o) q5)
    (l6 : AllReplies (LegalReply pureClosures o) q6) (l7 : AllReplies (LegalReply pureClosures o) q7)
    (l8 : AllReplies (LegalReply pureClosures o) q8) (l9 : AllReplies (LegalReply pureClosures o) q9)
    (l10 : AllReplies (LegalReply pureClosures o) q10) (l11 : AllReplies (LegalReply pureClosures o) q11)
    (l12 : AllReplies (LegalReply pureClosures o) q12) (l13 : AllReplies (LegalReply pureClosures o) q13)
    (l14 : AllReplies (LegalReply pureClosures o) q14) (l15 : AllReplies (LegalReply pureClosures o) q15)
    (l16 : AllReplies (LegalReply pureClosures o) q16) (l17 : AllReplies (LegalReply pureClosures o) q17)
    (l18 : AllReplies (LegalReply pureClosures o) q18) (l19 : AllReplies (LegalReply pureClosures o) q19)
    (l20 : AllReplies (LegalReply pureClosures o) q20)
    (hnat : (Twin.Body.Kernel.native.Verifier.impl.nat v).eval (Twin.Body.Kernel.native.Verifier.impl.nat v).entry q = .ok ((nat, v1), r0))
    (hfty : (Twin.Body.Kernel.native.Verifier.fun_ty v1 x f).eval (Twin.Body.Kernel.native.Verifier.fun_ty v1 x f).entry q1 = .ok ((fun_ty, v2), r1'))
    (hh1 : (Twin.Body.Kernel.native.Verifier.hole v2).eval (Twin.Body.Kernel.native.Verifier.hole v2).entry q2 = .ok (((pg, gv), v3), r2))
    (hh2 : (Twin.Body.Kernel.native.Verifier.hole v3).eval (Twin.Body.Kernel.native.Verifier.hole v3).entry q3 = .ok (((pm, m), v4), r3))
    (hh3 : (Twin.Body.Kernel.native.Verifier.hole v4).eval (Twin.Body.Kernel.native.Verifier.hole v4).entry q4 = .ok (((pn, n), v5), r4))
    (hh4 : (Twin.Body.Kernel.native.Verifier.hole v5).eval (Twin.Body.Kernel.native.Verifier.hole v5).entry q5 = .ok (((pr, r), v6), r5))
    (hmn : (Twin.Body.Kernel.native.Verifier.pair v6 x m n).eval (Twin.Body.Kernel.native.Verifier.pair v6 x m n).entry q6 = .ok ((mn, v7), r6))
    (hrt : (Twin.Body.Kernel.native.Verifier.rec_ty v7 x f mn).eval (Twin.Body.Kernel.native.Verifier.rec_ty v7 x f mn).entry q7 = .ok ((rt, v8), r7))
    (hsl : (Twin.Body.Kernel.native.Verifier.step_lam v8 x f gv).eval (Twin.Body.Kernel.native.Verifier.step_lam v8 x f gv).entry q8 = .ok ((sl, v9), r8))
    (hlhs : (Twin.Body.Kernel.native.Verifier.app v9 sl (Array.to_slice (Array.make 3#usize ([m, n, r])))).eval
      (Twin.Body.Kernel.native.Verifier.app v9 sl (Array.to_slice (Array.make 3#usize ([m, n, r])))).entry q9 = .ok ((lhs, v10), r9))
    (hrhs : (Twin.Body.Kernel.native.Verifier.app v10 gv (Array.to_slice (Array.make 2#usize ([mn, r])))).eval
      (Twin.Body.Kernel.native.Verifier.app v10 gv (Array.to_slice (Array.make 2#usize ([mn, r])))).entry q10 = .ok ((rhs, v11), r10))
    (hhold0 : (Twin.Body.Kernel.native.Verifier.holds v11 (Array.to_slice (Array.make 4#usize ([(pg, fun_ty), (pm, nat), (pn, nat), (pr, rt)]))) nat lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v11 (Array.to_slice (Array.make 4#usize ([(pg, fun_ty), (pm, nat), (pn, nat), (pr, rt)]))) nat lhs rhs).entry q11 = .ok ((some (), v12), r11))
    (hsty : (Twin.Body.Kernel.native.Verifier.step_ty v12 x f).eval (Twin.Body.Kernel.native.Verifier.step_ty v12 x f).entry q12 = .ok ((step_ty, v13), r12))
    (hh5 : (Twin.Body.Kernel.native.Verifier.hole v13).eval (Twin.Body.Kernel.native.Verifier.hole v13).entry q13 = .ok (((ph, h), v14), r13))
    (hh6 : (Twin.Body.Kernel.native.Verifier.hole v14).eval (Twin.Body.Kernel.native.Verifier.hole v14).entry q14 = .ok (((pm1, m1), v15), r14))
    (hh7 : (Twin.Body.Kernel.native.Verifier.hole v15).eval (Twin.Body.Kernel.native.Verifier.hole v15).entry q15 = .ok (((pn1, n1), v16), r15))
    (hh8 : (Twin.Body.Kernel.native.Verifier.hole v16).eval (Twin.Body.Kernel.native.Verifier.hole v16).entry q16 = .ok (((pr1, r1), v17), r16))
    (hmn1 : (Twin.Body.Kernel.native.Verifier.pair v17 x m1 n1).eval (Twin.Body.Kernel.native.Verifier.pair v17 x m1 n1).entry q17 = .ok ((mn1, v18), r17))
    (hrt1 : (Twin.Body.Kernel.native.Verifier.rec_ty v18 x f mn1).eval (Twin.Body.Kernel.native.Verifier.rec_ty v18 x f mn1).entry q18 = .ok ((rt1, v19), r18))
    (he : (Twin.Body.Kernel.native.Verifier.app v19 h (Array.to_slice (Array.make 3#usize ([m1, n1, r1])))).eval
      (Twin.Body.Kernel.native.Verifier.app v19 h (Array.to_slice (Array.make 3#usize ([m1, n1, r1])))).entry q19 = .ok ((e, v20), r19))
    (htyp1 : (Twin.Body.Kernel.native.Verifier.typed v20 (Array.to_slice (Array.make 4#usize ([(ph, step_ty), (pm1, nat), (pn1, nat), (pr1, rt1)]))) nat e).eval
      (Twin.Body.Kernel.native.Verifier.typed v20 (Array.to_slice (Array.make 4#usize ([(ph, step_ty), (pm1, nat), (pn1, nat), (pr1, rt1)]))) nat e).entry q20 = .ok ((some (), v21), r20)) :
    ∃ G21, VState G21 Δ v21 ∧ VExt v v21 ∧ v21.next.val = v.next.val + 39 ∧
      VRead L v21 S_drop g K₀ List.nil .nil nat P.N ∧
      VRead L v21 S_drop g K₀ List.nil .nil fun_ty (Xh.funTy P Fh) ∧
      ClosedCheck L.E (tele4 (Xh.funTy P Fh) P.N P.N (Xh.recTy P Fh (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)))) P.N
        (Model.Native.ap (Xh.stepLam P Fh (Model.Native.v 0)) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Model.Native.ap (Model.Native.v 0) ([Xh.pair P (Model.Native.v 1) (Model.Native.v 2), Model.Native.v 3])) ∧
      ClosedCheck L.E (tele4 (Xh.stepTy P Fh) P.N P.N (Xh.recTy P Fh (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)))) P.N
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3])) := by
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ l0 hnat
  obtain ⟨hst2, hx2, hn2, hrFty⟩ := v_fun_tyP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) (hX.of_vext hx1) (hF.of_vext hx1)
    ⟨List.nodup_nil, by simp⟩ (by rw [hn1]; omega) l1 hfty
  have hx12 := hx1.trans hx2
  -- Check 1: stepBeta
  obtain ⟨hst3, hx3, -, -, hn3, ha1, hrG⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Xh.funTy P Fh) hst2 ⟨List.nodup_nil, by simp⟩ (by rw [hn2, hn1]; omega) l2 hh1
  obtain ⟨hst4, hx4, -, af2, hn4, ha2, hrM⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg]) (Γ := tele1 (Xh.funTy P Fh)) (D := P.N) hst3 ⟨by simp, by simpa using ha1⟩ (by rw [hn3, hn2, hn1]; omega) l3 hh2
  have ha1_4 : pg.val < v4.next.val := Nat.lt_of_lt_of_le ha1 hx4.nextLe
  have and2 : ([pg, pm] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using af2, List.nodup_singleton _⟩
  obtain ⟨hst5, hx5, -, af3, hn5, ha3, hrNvar⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg, pm]) (Γ := tele2 (Xh.funTy P Fh) P.N) (D := P.N) hst4
      ⟨and2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by rw [hn4, hn3, hn2, hn1]; omega) l4 hh3
  have ha1_5 : pg.val < v5.next.val := Nat.lt_of_lt_of_le ha1_4 hx5.nextLe
  have ha2_5 : pm.val < v5.next.val := Nat.lt_of_lt_of_le ha2 hx5.nextLe
  have and3 : ([pg, pm, pn] : List U32).Nodup :=
    List.nodup_append.mpr ⟨and2, List.nodup_singleton pn, fun x hx y hy => by simp at hy; subst hy; intro heq; exact af3 (heq ▸ hx)⟩
  let Γ1 := tele4 (Xh.funTy P Fh) P.N P.N (Xh.recTy P Fh (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)))
  obtain ⟨hst6, hx6, -, af4, hn6, ha4, hrR⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg, pm, pn]) (Γ := tele3 (Xh.funTy P Fh) P.N P.N)
      (D := Xh.recTy P Fh (Xh.pair P (Model.Native.v (k := 3) 1) (Model.Native.v (k := 3) 2))) hst5
      ⟨and3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩ (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hh4
  have hx16 := ((((hx12.trans hx3).trans hx4).trans hx5).trans hx6)
  have ha3_6 : pn.val < v6.next.val := Nat.lt_of_lt_of_le ha3 hx6.nextLe
  have hrM3 : VRead L v6 S_drop g K₀ ([pg, pm, pn]) (tele3 (Xh.funTy P Fh) P.N P.N) m (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrM.mono (hx5.trans hx6)) af3 ha3_6 (tele3 (Xh.funTy P Fh) P.N P.N)
  obtain ⟨hst7, hx7, hn7, hrMN3⟩ := v_pairP hst6 (hst.vworld_mono hW hx16) (hX.of_vext hx16) hrM3 (hrNvar.mono hx6) l6 hmn
  have hx17 := hx16.trans hx7
  obtain ⟨hst8, hx8, hn8, hrRt⟩ := v_rec_tyP hst7 (hst.vworld_mono hW hx17) (hX.of_vext hx17) (hF.of_vext hx17) hrMN3
    (by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l7 hrt
  have hx68 := hx7.trans hx8
  have hx18 := hx16.trans hx68
  have ha1_8 : pg.val < v8.next.val := Nat.lt_of_lt_of_le ha1_5 (hx6.trans hx68).nextLe
  revert l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 hsl hlhs hrhs hhold0 hsty hh5 hh6 hh7 hh8 hmn1 hrt1
    he htyp1 hn1 hrN hx2 hn2 hrFty hx3 hn3 hrG hx4 af2 hn4 hx5 af3 hn5 hrNvar ha2_5 hx6 af4 hn6 ha4 hrR ha3_6
    hrM3 hn7 hrMN3 hst8 hx8 hn8 hrRt hx68 hx18 ha1_8 and2 and3 Γ1

resume_proof fix_step_check1_2P := by
  have ha2_8 : pm.val < v8.next.val := Nat.lt_of_lt_of_le ha2_5 (hx6.trans hx68).nextLe
  have ha3_8 : pn.val < v8.next.val := Nat.lt_of_lt_of_le ha3_6 hx68.nextLe
  have ha4_8 : pr.val < v8.next.val := Nat.lt_of_lt_of_le ha4 hx68.nextLe
  have and4 : ([pg, pm, pn, pr] : List U32).Nodup :=
    List.nodup_append.mpr ⟨and3, List.nodup_singleton pr, fun x hx y hy => by simp at hy; subst hy; intro heq; exact af4 (heq ▸ hx)⟩
  have hrG4 : VRead L v8 S_drop g K₀ ([pg, pm, pn, pr]) Γ1 gv (Model.Native.v (k := 4) 0) :=
    VRead.wkVar (VRead.wkVar (VRead.wkVar (hrG.mono (((hx4.trans hx5).trans hx6).trans hx68)) af2 ha2_8 (tele2 (Xh.funTy P Fh) P.N))
      af3 ha3_8 (tele3 (Xh.funTy P Fh) P.N P.N)) af4 ha4_8 Γ1
  have hrM4 : VRead L v8 S_drop g K₀ ([pg, pm, pn, pr]) Γ1 m (Model.Native.v (k := 4) 1) := VRead.wkVar (hrM3.mono hx68) af4 ha4_8 Γ1
  have hrN4 : VRead L v8 S_drop g K₀ ([pg, pm, pn, pr]) Γ1 n (Model.Native.v (k := 4) 2) := VRead.wkVar (hrNvar.mono (hx6.trans hx68)) af4 ha4_8 Γ1
  have hrR4 : VRead L v8 S_drop g K₀ ([pg, pm, pn, pr]) Γ1 r (Model.Native.v (k := 4) 3) := hrR.mono hx68
  have hrMN4 : VRead L v8 S_drop g K₀ ([pg, pm, pn, pr]) Γ1 mn (Xh.pair P (Model.Native.v (k := 4) 1) (Model.Native.v (k := 4) 2)) :=
    VRead.wkExpr (D := Xh.recTy P Fh (Xh.pair P (Model.Native.v (k := 3) 1) (Model.Native.v (k := 3) 2)))
      (hrMN3.mono hx8) af4 ha4_8 Γ1
      (heq := heq_of_eq (by rw [expr_wk_eq_subst]; simp [Model.Native.v]))
  obtain ⟨hst9, hx9, hn9, hrSl⟩ := v_step_lamP hst8 (hst.vworld_mono hW hx18) (hX.of_vext hx18) (hF.of_vext hx18) hrG4
    (by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l8 hsl
  obtain ⟨hst10, hx10, hn10, hrLhs⟩ := v_app3sP hst9 hrSl (hrM4.mono hx9) (hrN4.mono hx9) (hrR4.mono hx9) l9 hlhs
  obtain ⟨hst11, hx11, hn11, hrRhs⟩ := v_app2sP hst10 (hrG4.mono (hx9.trans hx10)) (hrMN4.mono (hx9.trans hx10)) (hrR4.mono (hx9.trans hx10)) l10 hrhs
  have hx8_11 := (hx9.trans hx10).trans hx11
  have hx1_11 := hx18.trans hx8_11
  have ha1_11 : pg.val < v11.next.val := Nat.lt_of_lt_of_le ha1_8 hx8_11.nextLe
  have ha2_11 : pm.val < v11.next.val := Nat.lt_of_lt_of_le ha2_8 hx8_11.nextLe
  have ha3_11 : pn.val < v11.next.val := Nat.lt_of_lt_of_le ha3_8 hx8_11.nextLe
  have ha4_11 : pr.val < v11.next.val := Nat.lt_of_lt_of_le ha4_8 hx8_11.nextLe
  have hrN11 := hrN.mono ((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx68).trans hx8_11)
  have hrFty11 := hrFty.mono (((((hx3.trans hx4).trans hx5).trans hx6).trans hx68).trans hx8_11)
  have htele1 : VTeles L v11 S_drop g K₀ ([(pg, fun_ty), (pm, nat), (pn, nat), (pr, rt)] : List (U32 × U32)) Γ1 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil (by simp) ha1_11 hrFty11)
      (by simpa using af2) ha2_11 (hrN11.wkClosedEq (tele1 (Xh.funTy P Fh)) (e1 := P.N) (List.nodup_singleton _) (by simpa using ha1_11)))
      (by simpa using af3) ha3_11 (hrN11.wkClosedEq (tele2 (Xh.funTy P Fh) P.N) (e1 := P.N) and2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)))
      (by simpa using af4) ha4_11 (hrRt.mono hx8_11)
  have hrN11_4 : VRead L v11 S_drop g K₀ ([pg, pm, pn, pr]) Γ1 nat P.N :=
    hrN11.wkClosedEq Γ1 and4 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption)
  revert hn9 hn10 hrLhs hst11 hx11 hn11 hrRhs hx1_11 hrN11 hrFty11 htele1 hrN11_4

resume_proof fix_step_check1_2P := by
  obtain ⟨G12, hst12, hx12', hn12, hStepBeta⟩ := holds_listCheck (Γ := Γ1) (T := P.N)
    hst11 (hst.vworld_mono hW hx1_11) (by rfl) (by rfl) (htele1) (by exact hrN11_4)
    (by exact hrLhs.mono hx11) (by exact hrRhs) l11 hhold0 rfl
  have hx1_12 := hx1_11.trans hx12'
  have hn12' : v12.next.val = v.next.val + 23 := by
    rw [hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2: stepCongr
  obtain ⟨hst13, hx13, hn13, hrSty⟩ := v_step_tyP (ps := List.nil) (Γ := .nil) hst12 (hst.vworld_mono hW hx1_12)
    (hX.of_vext hx1_12) (hF.of_vext hx1_12) ⟨List.nodup_nil, by simp⟩ (by omega) l12 hsty
  obtain ⟨hst14, hx14, -, -, hn14, hb1, hrH⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Xh.stepTy P Fh) hst13 ⟨List.nodup_nil, by simp⟩ (by rw [hn13, hn12']; omega) l13 hh5
  obtain ⟨hst15, hx15, -, bf2, hn15, hb2, hrM1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [ph]) (Γ := tele1 (Xh.stepTy P Fh)) (D := P.N) hst14 ⟨by simp, by simpa using hb1⟩ (by rw [hn14, hn13, hn12']; omega) l14 hh6
  have hb1_15 : ph.val < v15.next.val := Nat.lt_of_lt_of_le hb1 hx15.nextLe
  have bnd2 : ([ph, pm1] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using bf2, List.nodup_singleton _⟩
  obtain ⟨hst16, hx16', -, bf3, hn16, hb3, hrN1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [ph, pm1]) (Γ := tele2 (Xh.stepTy P Fh) P.N) (D := P.N) hst15
      ⟨bnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by rw [hn15, hn14, hn13, hn12']; omega) l15 hh7
  have hb1_16 : ph.val < v16.next.val := Nat.lt_of_lt_of_le hb1_15 hx16'.nextLe
  have hb2_16 : pm1.val < v16.next.val := Nat.lt_of_lt_of_le hb2 hx16'.nextLe
  have bnd3 : ([ph, pm1, pn1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨bnd2, List.nodup_singleton pn1, fun x hx y hy => by simp at hy; subst hy; intro heq; exact bf3 (heq ▸ hx)⟩
  let Γ2 := tele4 (Xh.stepTy P Fh) P.N P.N (Xh.recTy P Fh (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)))
  obtain ⟨hst17, hx17', -, bf4, hn17, hb4, hrR1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [ph, pm1, pn1]) (Γ := tele3 (Xh.stepTy P Fh) P.N P.N)
      (D := Xh.recTy P Fh (Xh.pair P (Model.Native.v (k := 3) 1) (Model.Native.v (k := 3) 2))) hst16
      ⟨bnd3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩ (by rw [hn16, hn15, hn14, hn13, hn12']; omega) l16 hh8
  have hx12_17 := (((hx13.trans hx14).trans hx15).trans hx16').trans hx17'
  have hx1_17 := hx1_12.trans hx12_17
  have hb3_17 : pn1.val < v17.next.val := Nat.lt_of_lt_of_le hb3 hx17'.nextLe
  have hrM1_3 : VRead L v17 S_drop g K₀ ([ph, pm1, pn1]) (tele3 (Xh.stepTy P Fh) P.N P.N) m1 (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrM1.mono (hx16'.trans hx17')) bf3 hb3_17 (tele3 (Xh.stepTy P Fh) P.N P.N)
  revert hx12' hStepBeta hx1_12 hn12' hn13 hrSty hx14 hn14 hrH hx15 bf2 hn15 hx16' bf3 hn16 hrN1 hb1_16 hb2_16
    hst17 hx17' bf4 hn17 hb4 hrR1 hx12_17 hx1_17 hb3_17 hrM1_3 bnd2 bnd3 Γ2

resume_proof fix_step_check1_2P := by
  obtain ⟨hst18, hx18', hn18, hrMN1⟩ := v_pairP hst17 (hst.vworld_mono hW hx1_17) (hX.of_vext hx1_17) hrM1_3 (hrN1.mono hx17') l17 hmn1
  have hx1_18 := hx1_17.trans hx18'
  obtain ⟨hst19, hx19, hn19, hrRt1⟩ := v_rec_tyP hst18 (hst.vworld_mono hW hx1_18) (hX.of_vext hx1_18) (hF.of_vext hx1_18) hrMN1
    (by rw [hn18, hn17, hn16, hn15, hn14, hn13, hn12']; omega) l18 hrt1
  have hx17_19 := hx18'.trans hx19
  have hb1_19 : ph.val < v19.next.val := Nat.lt_of_lt_of_le hb1_16 (hx17'.trans hx17_19).nextLe
  have hb2_19 : pm1.val < v19.next.val := Nat.lt_of_lt_of_le hb2_16 (hx17'.trans hx17_19).nextLe
  have hb3_19 : pn1.val < v19.next.val := Nat.lt_of_lt_of_le hb3_17 hx17_19.nextLe
  have hb4_19 : pr1.val < v19.next.val := Nat.lt_of_lt_of_le hb4 hx17_19.nextLe
  have bnd4 : ([ph, pm1, pn1, pr1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨bnd3, List.nodup_singleton pr1, fun x hx y hy => by simp at hy; subst hy; intro heq; exact bf4 (heq ▸ hx)⟩
  have hrH4 : VRead L v19 S_drop g K₀ ([ph, pm1, pn1, pr1]) Γ2 h (Model.Native.v (k := 4) 0) :=
    VRead.wkVar (VRead.wkVar (VRead.wkVar (hrH.mono (((hx15.trans hx16').trans hx17').trans hx17_19)) bf2 hb2_19 (tele2 (Xh.stepTy P Fh) P.N))
      bf3 hb3_19 (tele3 (Xh.stepTy P Fh) P.N P.N)) bf4 hb4_19 Γ2
  have hrM1_4 : VRead L v19 S_drop g K₀ ([ph, pm1, pn1, pr1]) Γ2 m1 (Model.Native.v (k := 4) 1) := VRead.wkVar (hrM1_3.mono hx17_19) bf4 hb4_19 Γ2
  have hrN1_4 : VRead L v19 S_drop g K₀ ([ph, pm1, pn1, pr1]) Γ2 n1 (Model.Native.v (k := 4) 2) := VRead.wkVar (hrN1.mono (hx17'.trans hx17_19)) bf4 hb4_19 Γ2
  obtain ⟨hst20, hx20, hn20, hrE⟩ := v_app3sP hst19 hrH4 hrM1_4 hrN1_4 (hrR1.mono hx17_19) l19 he
  have hx12_20 := (hx12_17.trans hx17_19).trans hx20
  have hx1_20 := hx1_12.trans hx12_20
  have hb1_20 : ph.val < v20.next.val := Nat.lt_of_lt_of_le hb1_19 hx20.nextLe
  have hb2_20 : pm1.val < v20.next.val := Nat.lt_of_lt_of_le hb2_19 hx20.nextLe
  have hb3_20 : pn1.val < v20.next.val := Nat.lt_of_lt_of_le hb3_19 hx20.nextLe
  have hb4_20 : pr1.val < v20.next.val := Nat.lt_of_lt_of_le hb4_19 hx20.nextLe
  have hrN20 := hrN11.mono (hx12'.trans hx12_20)
  have htele2 : VTeles L v20 S_drop g K₀ ([(ph, step_ty), (pm1, nat), (pn1, nat), (pr1, rt1)] : List (U32 × U32)) Γ2 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hb1_20 (hrSty.mono (((((hx14.trans hx15).trans hx16').trans hx17').trans hx17_19).trans hx20)))
      (by simpa using bf2) hb2_20 (hrN20.wkClosedEq (tele1 (Xh.stepTy P Fh)) (e1 := P.N) (List.nodup_singleton _) (by simpa using hb1_20)))
      (by simpa using bf3) hb3_20 (hrN20.wkClosedEq (tele2 (Xh.stepTy P Fh) P.N) (e1 := P.N) bnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)))
      (by simpa using bf4) hb4_20 (hrRt1.mono hx20)
  have hrN20_4 : VRead L v20 S_drop g K₀ ([ph, pm1, pn1, pr1]) Γ2 nat P.N :=
    hrN20.wkClosedEq Γ2 bnd4 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption)
  revert hn18 hn19 hst20 hn20 hrE hx12_20 hx1_20 hrN20 htele2 hrN20_4

finish_proof fix_step_check1_2P := by
  obtain ⟨G21, hst21, hx21, hn21, hStepCongr⟩ := typed_listCheck (Γ := Γ2) (T := P.N)
    hst20 (hst.vworld_mono hW hx1_20) (by rfl) (by rfl) (htele2) (by exact hrN20_4) (by exact hrE) l20 htyp1 rfl
  exact ⟨G21, hst21, hx1_20.trans hx21, by rw [hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14, hn13, hn12'],
    hrN20.mono hx21, hrFty11.mono ((hx12'.trans hx12_20).trans hx21), hStepBeta, hStepCongr⟩

start_proof fix_step_check3_4P {v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 : native.Verifier}
    {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {nat fun_ty pg1 g1 pm2 m2 pn2 n2 pp p st gl lhs1 sm fuel mn2 rhs1 fuel_ty ph1 h1 pm3 m3 pn3 n3 pp1 p1 st1 e1 : U32}
    {o : Option InputId}
    {q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 q32 q33 q34 q35 q36 q37 q38 q39 q40
     r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34 r35 r36 r37 r38 r39 r40 : Cursor pureSignature}
    (hst21 : VState G Δ v21) (hW : VWorld v21 S_drop g K₀ L P Bl)
    (hF : FuelMatch v21 S_drop g K₀ L f Fh) (hX : FixMatch v21 S_drop g K₀ L x Xh)
    (hrN : VRead L v21 S_drop g K₀ List.nil .nil nat P.N)
    (hrFty : VRead L v21 S_drop g K₀ List.nil .nil fun_ty (Xh.funTy P Fh))
    (hnext : v21.next.val + 17 < 2 ^ 32)
    (l21 : AllReplies (LegalReply pureClosures o) q21) (l22 : AllReplies (LegalReply pureClosures o) q22)
    (l23 : AllReplies (LegalReply pureClosures o) q23) (l24 : AllReplies (LegalReply pureClosures o) q24)
    (l25 : AllReplies (LegalReply pureClosures o) q25) (l26 : AllReplies (LegalReply pureClosures o) q26)
    (l27 : AllReplies (LegalReply pureClosures o) q27) (l28 : AllReplies (LegalReply pureClosures o) q28)
    (l29 : AllReplies (LegalReply pureClosures o) q29) (l30 : AllReplies (LegalReply pureClosures o) q30)
    (l31 : AllReplies (LegalReply pureClosures o) q31) (l32 : AllReplies (LegalReply pureClosures o) q32)
    (l33 : AllReplies (LegalReply pureClosures o) q33) (l34 : AllReplies (LegalReply pureClosures o) q34)
    (l35 : AllReplies (LegalReply pureClosures o) q35) (l36 : AllReplies (LegalReply pureClosures o) q36)
    (l37 : AllReplies (LegalReply pureClosures o) q37) (l38 : AllReplies (LegalReply pureClosures o) q38)
    (l39 : AllReplies (LegalReply pureClosures o) q39) (l40 : AllReplies (LegalReply pureClosures o) q40)
    (hh9 : (Twin.Body.Kernel.native.Verifier.hole v21).eval (Twin.Body.Kernel.native.Verifier.hole v21).entry q21 = .ok (((pg1, g1), v22), r21))
    (hh10 : (Twin.Body.Kernel.native.Verifier.hole v22).eval (Twin.Body.Kernel.native.Verifier.hole v22).entry q22 = .ok (((pm2, m2), v23), r22))
    (hh11 : (Twin.Body.Kernel.native.Verifier.hole v23).eval (Twin.Body.Kernel.native.Verifier.hole v23).entry q23 = .ok (((pn2, n2), v24), r23))
    (hh12 : (Twin.Body.Kernel.native.Verifier.hole v24).eval (Twin.Body.Kernel.native.Verifier.hole v24).entry q24 = .ok (((pp, p), v25), r24))
    (hst_ : (Twin.Body.Kernel.native.Verifier.start v25 x f m2).eval (Twin.Body.Kernel.native.Verifier.start v25 x f m2).entry q25 = .ok ((st, v26), r25))
    (hgl : (Twin.Body.Kernel.native.Verifier.go_lam v26 x f g1).eval (Twin.Body.Kernel.native.Verifier.go_lam v26 x f g1).entry q26 = .ok ((gl, v27), r26))
    (hlhs1 : (Twin.Body.Kernel.native.Verifier.app v27 gl (Array.to_slice (Array.make 3#usize ([m2, n2, p])))).eval
      (Twin.Body.Kernel.native.Verifier.app v27 gl (Array.to_slice (Array.make 3#usize ([m2, n2, p])))).entry q27 = .ok ((lhs1, v28), r27))
    (hsm : (Twin.Body.Kernel.native.Verifier.impl.succ v28 m2).eval (Twin.Body.Kernel.native.Verifier.impl.succ v28 m2).entry q28 = .ok ((sm, v29), r28))
    (hfu : (Twin.Body.Kernel.native.Verifier.eager v29 x sm).eval (Twin.Body.Kernel.native.Verifier.eager v29 x sm).entry q29 = .ok ((fuel, v30), r29))
    (hmn2 : (Twin.Body.Kernel.native.Verifier.pair v30 x m2 n2).eval (Twin.Body.Kernel.native.Verifier.pair v30 x m2 n2).entry q30 = .ok ((mn2, v31), r30))
    (hrhs1 : (Twin.Body.Kernel.native.Verifier.fix_go v31 x g1 fuel mn2 p).eval (Twin.Body.Kernel.native.Verifier.fix_go v31 x g1 fuel mn2 p).entry q31 = .ok ((rhs1, v32), r31))
    (hhold2 : (Twin.Body.Kernel.native.Verifier.holds v32 (Array.to_slice (Array.make 4#usize ([(pg1, fun_ty), (pm2, nat), (pn2, nat), (pp, st)]))) nat lhs1 rhs1).eval
      (Twin.Body.Kernel.native.Verifier.holds v32 (Array.to_slice (Array.make 4#usize ([(pg1, fun_ty), (pm2, nat), (pn2, nat), (pp, st)]))) nat lhs1 rhs1).entry q32 = .ok ((some (), v33), r32))
    (hfuTy : (Twin.Body.Kernel.native.Verifier.fuel_ty v33 x f).eval (Twin.Body.Kernel.native.Verifier.fuel_ty v33 x f).entry q33 = .ok ((fuel_ty, v34), r33))
    (hh13 : (Twin.Body.Kernel.native.Verifier.hole v34).eval (Twin.Body.Kernel.native.Verifier.hole v34).entry q34 = .ok (((ph1, h1), v35), r34))
    (hh14 : (Twin.Body.Kernel.native.Verifier.hole v35).eval (Twin.Body.Kernel.native.Verifier.hole v35).entry q35 = .ok (((pm3, m3), v36), r35))
    (hh15 : (Twin.Body.Kernel.native.Verifier.hole v36).eval (Twin.Body.Kernel.native.Verifier.hole v36).entry q36 = .ok (((pn3, n3), v37), r36))
    (hh16 : (Twin.Body.Kernel.native.Verifier.hole v37).eval (Twin.Body.Kernel.native.Verifier.hole v37).entry q37 = .ok (((pp1, p1), v38), r37))
    (hst1_ : (Twin.Body.Kernel.native.Verifier.start v38 x f m3).eval (Twin.Body.Kernel.native.Verifier.start v38 x f m3).entry q38 = .ok ((st1, v39), r38))
    (he1 : (Twin.Body.Kernel.native.Verifier.app v39 h1 (Array.to_slice (Array.make 3#usize ([m3, n3, p1])))).eval
      (Twin.Body.Kernel.native.Verifier.app v39 h1 (Array.to_slice (Array.make 3#usize ([m3, n3, p1])))).entry q39 = .ok ((e1, v40), r39))
    (htyp3 : (Twin.Body.Kernel.native.Verifier.typed v40 (Array.to_slice (Array.make 4#usize ([(ph1, fuel_ty), (pm3, nat), (pn3, nat), (pp1, st1)]))) nat e1).eval
      (Twin.Body.Kernel.native.Verifier.typed v40 (Array.to_slice (Array.make 4#usize ([(ph1, fuel_ty), (pm3, nat), (pn3, nat), (pp1, st1)]))) nat e1).entry q40 = .ok ((some (), v41), r40)) :
    ∃ G41, VState G41 Δ v41 ∧ VExt v21 v41 ∧ v41.next.val = v21.next.val + 17 ∧
      ClosedCheck L.E (tele4 (Xh.funTy P Fh) P.N P.N (Xh.start P Fh (Model.Native.v 1))) P.N
        (Model.Native.ap (Xh.goLam P Fh (Model.Native.v 0)) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Xh.fixGo P (Model.Native.v 0) (Xh.eagerApp (P.S (Model.Native.v 1))) (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)) (Model.Native.v 3)) ∧
      ClosedCheck L.E (tele4 (Xh.fuelTy P Fh) P.N P.N (Xh.start P Fh (Model.Native.v 1))) P.N
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3])) := by
  -- Check 3: goLamBeta
  obtain ⟨hst22, hx22, -, -, hn22, ha1, hrG1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Xh.funTy P Fh) hst21 ⟨List.nodup_nil, by simp⟩ (by omega) l21 hh9
  obtain ⟨hst23, hx23, -, af2, hn23, ha2, hrM2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg1]) (Γ := tele1 (Xh.funTy P Fh)) (D := P.N) hst22 ⟨by simp, by simpa using ha1⟩ (by omega) l22 hh10
  have ha1_23 : pg1.val < v23.next.val := Nat.lt_of_lt_of_le ha1 hx23.nextLe
  have and2 : ([pg1, pm2] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using af2, List.nodup_singleton _⟩
  obtain ⟨hst24, hx24, -, af3, hn24, ha3, hrN2⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg1, pm2]) (Γ := tele2 (Xh.funTy P Fh) P.N) (D := P.N) hst23
      ⟨and2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by omega) l23 hh11
  have ha1_24 : pg1.val < v24.next.val := Nat.lt_of_lt_of_le ha1_23 hx24.nextLe
  have ha2_24 : pm2.val < v24.next.val := Nat.lt_of_lt_of_le ha2 hx24.nextLe
  have and3 : ([pg1, pm2, pn2] : List U32).Nodup :=
    List.nodup_append.mpr ⟨and2, List.nodup_singleton pn2, fun x hx y hy => by simp at hy; subst hy; intro heq; exact af3 (heq ▸ hx)⟩
  let Γ3 := tele4 (Xh.funTy P Fh) P.N P.N (Xh.start P Fh (Model.Native.v 1))
  obtain ⟨hst25, hx25, -, af4, hn25, ha4, hrP⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg1, pm2, pn2]) (Γ := tele3 (Xh.funTy P Fh) P.N P.N)
      (D := Xh.start P Fh (Model.Native.v (k := 3) 1)) hst24
      ⟨and3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩ (by omega) l24 hh12
  have hx21_25 := ((hx22.trans hx23).trans hx24).trans hx25
  have ha3_25 : pn2.val < v25.next.val := Nat.lt_of_lt_of_le ha3 hx25.nextLe
  have hrM2_3 : VRead L v25 S_drop g K₀ ([pg1, pm2, pn2]) (tele3 (Xh.funTy P Fh) P.N P.N) m2 (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrM2.mono (hx24.trans hx25)) af3 ha3_25 (tele3 (Xh.funTy P Fh) P.N P.N)
  obtain ⟨hst26, hx26, hn26, hrSt⟩ := v_startP hst25 (hst21.vworld_mono hW hx21_25) (hX.of_vext hx21_25) (hF.of_vext hx21_25) hrM2_3 l25 hst_
  have hx21_26 := hx21_25.trans hx26
  have ha1_26 : pg1.val < v26.next.val := Nat.lt_of_lt_of_le ha1_24 (hx25.trans hx26).nextLe
  have ha2_26 : pm2.val < v26.next.val := Nat.lt_of_lt_of_le ha2_24 (hx25.trans hx26).nextLe
  have ha3_26 : pn2.val < v26.next.val := Nat.lt_of_lt_of_le ha3_25 hx26.nextLe
  have ha4_26 : pp.val < v26.next.val := Nat.lt_of_lt_of_le ha4 hx26.nextLe
  have and4 : ([pg1, pm2, pn2, pp] : List U32).Nodup :=
    List.nodup_append.mpr ⟨and3, List.nodup_singleton pp, fun x hx y hy => by simp at hy; subst hy; intro heq; exact af4 (heq ▸ hx)⟩
  have hrG1_4 : VRead L v26 S_drop g K₀ ([pg1, pm2, pn2, pp]) Γ3 g1 (Model.Native.v (k := 4) 0) :=
    VRead.wkVar (VRead.wkVar (VRead.wkVar (hrG1.mono (((hx23.trans hx24).trans hx25).trans hx26)) af2 ha2_26 (tele2 (Xh.funTy P Fh) P.N))
      af3 ha3_26 (tele3 (Xh.funTy P Fh) P.N P.N)) af4 ha4_26 Γ3
  revert hrN hrFty l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 hgl hlhs1 hsm hfu hmn2 hrhs1
    hhold2 hfuTy hh13 hh14 hh15 hh16 hst1_ he1 htyp3 hn22 af2 hn23 af3 hn24 hrN2 hx25 af4 hn25 hrP hrM2_3
    hst26 hx26 hn26 hrSt hx21_26 ha1_26 ha2_26 ha3_26 ha4_26 hrG1_4 and2 Γ3 and4

resume_proof fix_step_check3_4P := by
  have hrM2_4 : VRead L v26 S_drop g K₀ ([pg1, pm2, pn2, pp]) Γ3 m2 (Model.Native.v (k := 4) 1) := VRead.wkVar (hrM2_3.mono hx26) af4 ha4_26 Γ3
  have hrN2_4 : VRead L v26 S_drop g K₀ ([pg1, pm2, pn2, pp]) Γ3 n2 (Model.Native.v (k := 4) 2) := VRead.wkVar (hrN2.mono (hx25.trans hx26)) af4 ha4_26 Γ3
  have hrP4 : VRead L v26 S_drop g K₀ ([pg1, pm2, pn2, pp]) Γ3 p (Model.Native.v (k := 4) 3) := hrP.mono hx26
  obtain ⟨hst27, hx27, hn27, hrGl⟩ := v_go_lamP hst26 (hst21.vworld_mono hW hx21_26) (hX.of_vext hx21_26) (hF.of_vext hx21_26) hrG1_4
    (by rw [hn26, hn25, hn24, hn23, hn22]; omega) l26 hgl
  obtain ⟨hst28, hx28, hn28, hrLhs1⟩ := v_app3sP hst27 hrGl (hrM2_4.mono hx27) (hrN2_4.mono hx27) (hrP4.mono hx27) l27 hlhs1
  have hx26_28 := hx27.trans hx28
  have hx21_28 := hx21_26.trans hx26_28
  obtain ⟨hst29, hx29, hn29, hrSm⟩ := v_succP hst28 (hst21.vworld_mono hW hx21_28) (hrM2_4.mono hx26_28) l28 hsm
  have hx21_29 := hx21_28.trans hx29
  obtain ⟨hst30, hx30, hn30, hrFu⟩ := v_eagerP hst29 (hX.of_vext hx21_29) hrSm l29 hfu
  have hx26_30 := (hx26_28.trans hx29).trans hx30
  have hx21_30 := hx21_26.trans hx26_30
  obtain ⟨hst31, hx31, hn31, hrMN2⟩ := v_pairP hst30 (hst21.vworld_mono hW hx21_30) (hX.of_vext hx21_30)
    (hrM2_4.mono hx26_30) (hrN2_4.mono hx26_30) l30 hmn2
  have hx26_31 := hx26_30.trans hx31
  have hx21_31 := hx21_26.trans hx26_31
  obtain ⟨hst32, hx32, hn32, hrRhs1⟩ := v_fix_goP hst31 (hst21.vworld_mono hW hx21_31) (hX.of_vext hx21_31)
    (hrG1_4.mono hx26_31) (hrFu.mono hx31) hrMN2 (hrP4.mono hx26_31)
    (by rw [hn31, hn30, hn29, hn28, hn27, hn26, hn25, hn24, hn23, hn22]; omega) l31 hrhs1
  have hx26_32 := hx26_31.trans hx32
  have hx21_32 := hx21_26.trans hx26_32
  have ha1_32 : pg1.val < v32.next.val := Nat.lt_of_lt_of_le ha1_26 hx26_32.nextLe
  have ha2_32 : pm2.val < v32.next.val := Nat.lt_of_lt_of_le ha2_26 hx26_32.nextLe
  have ha3_32 : pn2.val < v32.next.val := Nat.lt_of_lt_of_le ha3_26 hx26_32.nextLe
  have ha4_32 : pp.val < v32.next.val := Nat.lt_of_lt_of_le ha4_26 hx26_32.nextLe
  have hrN32 := hrN.mono hx21_32
  have htele3 : VTeles L v32 S_drop g K₀ ([(pg1, fun_ty), (pm2, nat), (pn2, nat), (pp, st)] : List (U32 × U32)) Γ3 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil (by simp) ha1_32 (hrFty.mono hx21_32))
      (by simpa using af2) ha2_32 (hrN32.wkClosedEq (tele1 (Xh.funTy P Fh)) (e1 := P.N) (List.nodup_singleton _) (by simpa using ha1_32)))
      (by simpa using af3) ha3_32 (hrN32.wkClosedEq (tele2 (Xh.funTy P Fh) P.N) (e1 := P.N) and2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)))
      (by simpa using af4) ha4_32 (hrSt.mono hx26_32)
  have hrN32_4 : VRead L v32 S_drop g K₀ ([pg1, pm2, pn2, pp]) Γ3 nat P.N :=
    hrN32.wkClosedEq Γ3 and4 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption)
  revert hn27 hn28 hrLhs1 hx29 hn29 hx30 hn30 hx31 hn31 hst32 hx32 hn32 hrRhs1 hx21_32 hrN32 htele3 hrN32_4

resume_proof fix_step_check3_4P := by
  obtain ⟨G33, hst33, hx33, hn33, hGoLamBeta⟩ := holds_listCheck (Γ := Γ3) (T := P.N)
    hst32 (hst21.vworld_mono hW hx21_32) (by rfl) (by rfl) (htele3) (by exact hrN32_4)
    (by exact hrLhs1.mono (((hx29.trans hx30).trans hx31).trans hx32)) (by exact hrRhs1) l32 hhold2 rfl
  have hx21_33 := hx21_32.trans hx33
  have hn33' : v33.next.val = v21.next.val + 11 := by
    rw [hn33, hn32, hn31, hn30, hn29, hn28, hn27, hn26, hn25, hn24, hn23, hn22]
  -- Check 4: fuelCongr
  obtain ⟨hst34, hx34, hn34, hrFuelTy⟩ := v_fuel_tyP (ps := List.nil) (Γ := .nil) hst33 (hst21.vworld_mono hW hx21_33)
    (hX.of_vext hx21_33) (hF.of_vext hx21_33) ⟨List.nodup_nil, by simp⟩ (by omega) l33 hfuTy
  obtain ⟨hst35, hx35, -, -, hn35, hb1, hrH1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := Xh.fuelTy P Fh) hst34 ⟨List.nodup_nil, by simp⟩ (by rw [hn34, hn33']; omega) l34 hh13
  obtain ⟨hst36, hx36, -, bf2, hn36, hb2, hrM3⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [ph1]) (Γ := tele1 (Xh.fuelTy P Fh)) (D := P.N) hst35 ⟨by simp, by simpa using hb1⟩ (by rw [hn35, hn34, hn33']; omega) l35 hh14
  have hb1_36 : ph1.val < v36.next.val := Nat.lt_of_lt_of_le hb1 hx36.nextLe
  have bnd2 : ([ph1, pm3] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using bf2, List.nodup_singleton _⟩
  obtain ⟨hst37, hx37, -, bf3, hn37, hb3, hrN3⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [ph1, pm3]) (Γ := tele2 (Xh.fuelTy P Fh) P.N) (D := P.N) hst36
      ⟨bnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption⟩ (by rw [hn36, hn35, hn34, hn33']; omega) l36 hh15
  have hb1_37 : ph1.val < v37.next.val := Nat.lt_of_lt_of_le hb1_36 hx37.nextLe
  have hb2_37 : pm3.val < v37.next.val := Nat.lt_of_lt_of_le hb2 hx37.nextLe
  have bnd3 : ([ph1, pm3, pn3] : List U32).Nodup :=
    List.nodup_append.mpr ⟨bnd2, List.nodup_singleton pn3, fun x hx y hy => by simp at hy; subst hy; intro heq; exact bf3 (heq ▸ hx)⟩
  let Γ4 := tele4 (Xh.fuelTy P Fh) P.N P.N (Xh.start P Fh (Model.Native.v 1))
  obtain ⟨hst38, hx38, -, bf4, hn38, hb4, hrP1⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [ph1, pm3, pn3]) (Γ := tele3 (Xh.fuelTy P Fh) P.N P.N)
      (D := Xh.start P Fh (Model.Native.v (k := 3) 1)) hst37
      ⟨bnd3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩ (by rw [hn37, hn36, hn35, hn34, hn33']; omega) l37 hh16
  have hx33_38 := (((hx34.trans hx35).trans hx36).trans hx37).trans hx38
  have hx21_38 := hx21_33.trans hx33_38
  have hb3_38 : pn3.val < v38.next.val := Nat.lt_of_lt_of_le hb3 hx38.nextLe
  revert hx33 hGoLamBeta hx21_33 hn33' hn34 hrFuelTy hx35 hn35 hrH1 hx36 bf2 hn36 hrM3 hx37 bf3 hn37 hrN3
    hb1_37 hb2_37 hst38 hx38 bf4 hn38 hb4 hrP1 hx33_38 hx21_38 hb3_38 bnd2 bnd3 Γ4

resume_proof fix_step_check3_4P := by
  have hrM3_3 : VRead L v38 S_drop g K₀ ([ph1, pm3, pn3]) (tele3 (Xh.fuelTy P Fh) P.N P.N) m3 (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrM3.mono (hx37.trans hx38)) bf3 hb3_38 (tele3 (Xh.fuelTy P Fh) P.N P.N)
  obtain ⟨hst39, hx39, hn39, hrSt1⟩ := v_startP hst38 (hst21.vworld_mono hW hx21_38) (hX.of_vext hx21_38) (hF.of_vext hx21_38) hrM3_3 l38 hst1_
  have hb1_39 : ph1.val < v39.next.val := Nat.lt_of_lt_of_le hb1_37 (hx38.trans hx39).nextLe
  have hb2_39 : pm3.val < v39.next.val := Nat.lt_of_lt_of_le hb2_37 (hx38.trans hx39).nextLe
  have hb3_39 : pn3.val < v39.next.val := Nat.lt_of_lt_of_le hb3_38 hx39.nextLe
  have hb4_39 : pp1.val < v39.next.val := Nat.lt_of_lt_of_le hb4 hx39.nextLe
  have bnd4 : ([ph1, pm3, pn3, pp1] : List U32).Nodup :=
    List.nodup_append.mpr ⟨bnd3, List.nodup_singleton pp1, fun x hx y hy => by simp at hy; subst hy; intro heq; exact bf4 (heq ▸ hx)⟩
  have hrH1_4 : VRead L v39 S_drop g K₀ ([ph1, pm3, pn3, pp1]) Γ4 h1 (Model.Native.v (k := 4) 0) :=
    VRead.wkVar (VRead.wkVar (VRead.wkVar (hrH1.mono (((hx36.trans hx37).trans hx38).trans hx39)) bf2 hb2_39 (tele2 (Xh.fuelTy P Fh) P.N))
      bf3 hb3_39 (tele3 (Xh.fuelTy P Fh) P.N P.N)) bf4 hb4_39 Γ4
  have hrM3_4 : VRead L v39 S_drop g K₀ ([ph1, pm3, pn3, pp1]) Γ4 m3 (Model.Native.v (k := 4) 1) := VRead.wkVar (hrM3_3.mono hx39) bf4 hb4_39 Γ4
  have hrN3_4 : VRead L v39 S_drop g K₀ ([ph1, pm3, pn3, pp1]) Γ4 n3 (Model.Native.v (k := 4) 2) := VRead.wkVar (hrN3.mono (hx38.trans hx39)) bf4 hb4_39 Γ4
  obtain ⟨hst40, hx40, hn40, hrE1⟩ := v_app3sP hst39 hrH1_4 hrM3_4 hrN3_4 (hrP1.mono hx39) l39 he1
  have hx33_40 := (hx33_38.trans hx39).trans hx40
  have hx21_40 := hx21_33.trans hx33_40
  have hb1_40 : ph1.val < v40.next.val := Nat.lt_of_lt_of_le hb1_39 hx40.nextLe
  have hb2_40 : pm3.val < v40.next.val := Nat.lt_of_lt_of_le hb2_39 hx40.nextLe
  have hb3_40 : pn3.val < v40.next.val := Nat.lt_of_lt_of_le hb3_39 hx40.nextLe
  have hb4_40 : pp1.val < v40.next.val := Nat.lt_of_lt_of_le hb4_39 hx40.nextLe
  have hrN40 := hrN32.mono (hx33.trans hx33_40)
  have htele4 : VTeles L v40 S_drop g K₀ ([(ph1, fuel_ty), (pm3, nat), (pn3, nat), (pp1, st1)] : List (U32 × U32)) Γ4 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil
      (by simp) hb1_40 (hrFuelTy.mono (((((hx35.trans hx36).trans hx37).trans hx38).trans hx39).trans hx40)))
      (by simpa using bf2) hb2_40 (hrN40.wkClosedEq (tele1 (Xh.fuelTy P Fh)) (e1 := P.N) (List.nodup_singleton _) (by simpa using hb1_40)))
      (by simpa using bf3) hb3_40 (hrN40.wkClosedEq (tele2 (Xh.fuelTy P Fh) P.N) (e1 := P.N) bnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)))
      (by simpa using bf4) hb4_40 (hrSt1.mono hx40)
  have hrN40_4 : VRead L v40 S_drop g K₀ ([ph1, pm3, pn3, pp1]) Γ4 nat P.N :=
    hrN40.wkClosedEq Γ4 bnd4 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption)
  revert hn39 hst40 hn40 hrE1 hx21_40 htele4 hrN40_4

finish_proof fix_step_check3_4P := by
  obtain ⟨G41, hst41, hx41, hn41, hFuelCongr⟩ := typed_listCheck (Γ := Γ4) (T := P.N)
    hst40 (hst21.vworld_mono hW hx21_40) (by rfl) (by rfl) (htele4) (by exact hrN40_4) (by exact hrE1) l40 htyp3 rfl
  exact ⟨G41, hst41, hx21_40.trans hx41,
    by rw [hn41, hn40, hn39, hn38, hn37, hn36, hn35, hn34, hn33'], hGoLamBeta, hFuelCongr⟩

start_proof verifier_fix_step_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hnext : v.next.val + 56 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_step_schemas v f x).eval
      (Twin.Body.Kernel.native.Verifier.fix_step_schemas v f x).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 56 ∧
      ClosedCheck L.E (tele4 (Xh.funTy P Fh) P.N P.N (Xh.recTy P Fh (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)))) P.N
        (Model.Native.ap (Xh.stepLam P Fh (Model.Native.v 0)) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Model.Native.ap (Model.Native.v 0) ([Xh.pair P (Model.Native.v 1) (Model.Native.v 2), Model.Native.v 3])) ∧
      ClosedCheck L.E (tele4 (Xh.stepTy P Fh) P.N P.N (Xh.recTy P Fh (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)))) P.N
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3])) ∧
      ClosedCheck L.E (tele4 (Xh.funTy P Fh) P.N P.N (Xh.start P Fh (Model.Native.v 1))) P.N
        (Model.Native.ap (Xh.goLam P Fh (Model.Native.v 0)) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Xh.fixGo P (Model.Native.v 0) (Xh.eagerApp (P.S (Model.Native.v 1))) (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)) (Model.Native.v 3)) ∧
      ClosedCheck L.E (tele4 (Xh.fuelTy P Fh) P.N P.N (Xh.start P Fh (Model.Native.v 1))) P.N
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3])) := by
  rw [Twin.Body.Kernel.native.Verifier.fix_step_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨fun_ty, v2⟩, _, hfty, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pg, gv⟩, v3⟩, _, hh1, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pm, m⟩, v4⟩, _, hh2, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨⟨pn, n⟩, v5⟩, _, hh3, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨⟨pr, r⟩, v6⟩, _, hh4, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨mn, v7⟩, _, hmn, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨rt, v8⟩, _, hrt, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨sl, v9⟩, _, hsl, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨lhs, v10⟩, _, hlhs, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨rhs, v11⟩, _, hrhs, l11, hcall⟩ := body_bind_legal l10 hcall
  revert hst hW hF hX hnat l1 hcall hfty l2 hh1 l3 hh2 l4 hh3 l5 hh4 l6 hmn l7 hrt l8 hsl l9 hlhs l10 hrhs l11
    hnext

resume_proof verifier_fix_step_schemas_soundP_parts := by
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o0, v12⟩, _, hhold0, l12, hcall⟩ := body_bind_legal l11 hcall
  rcases o0 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨step_ty, v13⟩, _, hsty, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨⟨ph, h⟩, v14⟩, _, hh5, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨⟨⟨pm1, m1⟩, v15⟩, _, hh6, l15, hcall⟩ := body_bind_legal l14 hcall
  obtain ⟨⟨⟨pn1, n1⟩, v16⟩, _, hh7, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨⟨pr1, r1⟩, v17⟩, _, hh8, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨⟨mn1, v18⟩, _, hmn1, l18, hcall⟩ := body_bind_legal l17 hcall
  obtain ⟨⟨rt1, v19⟩, _, hrt1, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨s3, hs3, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨e, v20⟩, _, he, l20, hcall⟩ := body_bind_legal l19 hcall
  obtain ⟨s4, hs4, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨o1, v21⟩, _, htyp1, l21, hcall⟩ := body_bind_legal l20 hcall
  rcases o1 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  revert hcall hhold0 l12 hsty l13 hh5 l14 hh6 l15 hh7 l16 hh8 l17 hmn1 l18 hrt1 l19 he l20 htyp1 l21

resume_proof verifier_fix_step_schemas_soundP_parts := by
  obtain ⟨G21, hst21, hx21, hn21, hrN21, hrFty21, hStepBeta, hStepCongr⟩ :=
    fix_step_check1_2P hst hW hF hX (by omega)
      legal l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20
      hnat hfty hh1 hh2 hh3 hh4 hmn hrt hsl hlhs hrhs hhold0 hsty hh5 hh6 hh7 hh8 hmn1 hrt1 he htyp1
  revert hst21 hx21 hn21 hrN21 hrFty21 hStepBeta hStepCongr

resume_proof verifier_fix_step_schemas_soundP_parts := by
  obtain ⟨⟨⟨pg1, g1⟩, v22⟩, _, hh9, l22, hcall⟩ := body_bind_legal l21 hcall
  obtain ⟨⟨⟨pm2, m2⟩, v23⟩, _, hh10, l23, hcall⟩ := body_bind_legal l22 hcall
  obtain ⟨⟨⟨pn2, n2⟩, v24⟩, _, hh11, l24, hcall⟩ := body_bind_legal l23 hcall
  obtain ⟨⟨⟨pp, p⟩, v25⟩, _, hh12, l25, hcall⟩ := body_bind_legal l24 hcall
  obtain ⟨⟨st, v26⟩, _, hst_, l26, hcall⟩ := body_bind_legal l25 hcall
  obtain ⟨⟨gl, v27⟩, _, hgl, l27, hcall⟩ := body_bind_legal l26 hcall
  obtain ⟨s5, hs5, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs5; cases Result.ok_injective hs5
  obtain ⟨⟨lhs1, v28⟩, _, hlhs1, l28, hcall⟩ := body_bind_legal l27 hcall
  obtain ⟨⟨sm, v29⟩, _, hsm, l29, hcall⟩ := body_bind_legal l28 hcall
  obtain ⟨⟨fuel, v30⟩, _, hfu, l30, hcall⟩ := body_bind_legal l29 hcall
  obtain ⟨⟨mn2, v31⟩, _, hmn2, l31, hcall⟩ := body_bind_legal l30 hcall
  obtain ⟨⟨rhs1, v32⟩, _, hrhs1, l32, hcall⟩ := body_bind_legal l31 hcall
  obtain ⟨s6, hs6, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs6; cases Result.ok_injective hs6
  obtain ⟨⟨o2, v33⟩, _, hhold2, l33, hcall⟩ := body_bind_legal l32 hcall
  rcases o2 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  revert hh9 l22 hcall hh10 l23 hh11 l24 hh12 l25 hst_ l26 hgl l27 hlhs1 l28 hsm l29 hfu l30 hmn2 l31 hrhs1
    l32 hhold2 l33

resume_proof verifier_fix_step_schemas_soundP_parts := by
  obtain ⟨⟨fuel_ty, v34⟩, _, hfuTy, l34, hcall⟩ := body_bind_legal l33 hcall
  obtain ⟨⟨⟨ph1, h1⟩, v35⟩, _, hh13, l35, hcall⟩ := body_bind_legal l34 hcall
  obtain ⟨⟨⟨pm3, m3⟩, v36⟩, _, hh14, l36, hcall⟩ := body_bind_legal l35 hcall
  obtain ⟨⟨⟨pn3, n3⟩, v37⟩, _, hh15, l37, hcall⟩ := body_bind_legal l36 hcall
  obtain ⟨⟨⟨pp1, p1⟩, v38⟩, _, hh16, l38, hcall⟩ := body_bind_legal l37 hcall
  obtain ⟨⟨st1, v39⟩, _, hst1_, l39, hcall⟩ := body_bind_legal l38 hcall
  obtain ⟨s7, hs7, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs7; cases Result.ok_injective hs7
  obtain ⟨⟨e1, v40⟩, _, he1, l40, hcall⟩ := body_bind_legal l39 hcall
  obtain ⟨s8, hs8, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs8; cases Result.ok_injective hs8
  obtain ⟨⟨o3, v41⟩, _, htyp3, _, hcall⟩ := body_bind_legal l40 hcall
  rcases o3 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  revert hfuTy l34 hh13 l35 hh14 l36 hh15 l37 hh16 l38 hst1_ l39 he1 l40 htyp3

finish_proof verifier_fix_step_schemas_soundP_parts := by
  obtain ⟨G41, hst41, hx21_41, hn41, hGoLamBeta, hFuelCongr⟩ :=
    fix_step_check3_4P hst21 (hst.vworld_mono hW hx21) (hF.of_vext hx21) (hX.of_vext hx21) hrN21 hrFty21 (by omega)
      l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40
      hh9 hh10 hh11 hh12 hst_ hgl hlhs1 hsm hfu hmn2 hrhs1 hhold2 hfuTy hh13 hh14 hh15 hh16 hst1_ he1 htyp3
  exact ⟨G41, hst41, hx21.trans hx21_41, by rw [hn41, hn21], hStepBeta, hStepCongr, hGoLamBeta, hFuelCongr⟩

/-- Twin `Verifier.fix_step_schemas` (`native.rs:1615-1662`, 4 schemas). Consumes 56 holes. -/
theorem verifier_fix_step_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hnext : v.next.val + 56 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_step_schemas v f x).eval
      (Twin.Body.Kernel.native.Verifier.fix_step_schemas v f x).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 56 ∧
      ClosedCheck L.E (tele4 (Xh.funTy P Fh) P.N P.N (Xh.recTy P Fh (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)))) P.N
        (Model.Native.ap (Xh.stepLam P Fh (Model.Native.v 0)) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Model.Native.ap (Model.Native.v 0) ([Xh.pair P (Model.Native.v 1) (Model.Native.v 2), Model.Native.v 3])) ∧
      ClosedCheck L.E (tele4 (Xh.stepTy P Fh) P.N P.N (Xh.recTy P Fh (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)))) P.N
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3])) ∧
      ClosedCheck L.E (tele4 (Xh.funTy P Fh) P.N P.N (Xh.start P Fh (Model.Native.v 1))) P.N
        (Model.Native.ap (Xh.goLam P Fh (Model.Native.v 0)) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Xh.fixGo P (Model.Native.v 0) (Xh.eagerApp (P.S (Model.Native.v 1))) (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)) (Model.Native.v 3)) ∧
      ClosedCheck L.E (tele4 (Xh.fuelTy P Fh) P.N P.N (Xh.start P Fh (Model.Native.v 1))) P.N
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3])) :=
  verifier_fix_step_schemas_soundP_parts hst hW hF hX hnext legal hcall

/-- Twin `Verifier.fix_schemas` (`native.rs:1665-1670`) yields `FixSchC P B Lh Fh Xh`. Consumes 202 holes. -/
theorem verifier_fix_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {x : native.Fix} {Xh : FixHeads L.E}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L l Lh) (hF : FuelMatch v S_drop g K₀ L f Fh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hnext : v.next.val + 202 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_schemas v l f x).eval
      (Twin.Body.Kernel.native.Verifier.fix_schemas v l f x).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 202 ∧ FixSchC P B Lh Fh Xh := by
  rw [Twin.Body.Kernel.native.Verifier.fix_schemas.eq_body] at hcall
  obtain ⟨⟨o1, v1⟩, _, hr1, l1, hcall⟩ := body_bind_legal legal hcall
  cases o1 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨o2, v2⟩, _, hr2, l2, hcall⟩ := body_bind_legal l1 hcall
  cases o2 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨o3, v3⟩, _, hr3, l3, hcall⟩ := body_bind_legal l2 hcall
  cases o3 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨G1, hst1, hx1, hn1, hgoStep, hrecTy, hrecBeta, hrecPrf, hgoCongr⟩ :=
    verifier_fix_recursion_schemas_soundP hst hW hF hX (by omega) legal hr1
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨G2, B, hB, hst2, hx2, hn2, hpairCongr, hltCongr, hltMeas, heagerUnf, heagerCongr⟩ :=
    verifier_fix_measure_schemas_soundP hst1 hW1 (hL.of_vext hx1) (hF.of_vext hx1) (hX.of_vext hx1) (by omega) l1 hr2
  have hW2 := hst1.vworld_mono hW1 hx2
  have hx12 := hx1.trans hx2
  obtain ⟨G3, B', hB', hst3, hx3, hn3, hcdite, hconstLam, hconstBeta, hnotTy, heqNat, heqBool, hdecEqBool, htrueTy⟩ :=
    verifier_fix_logic_schemas_soundP hst2 hW2 (hL.of_vext hx12) (hX.of_vext hx12) (by omega) l2 hr3
  rw [hB] at hB'; cases hB'
  have hW3 := hst2.vworld_mono hW2 hx3
  have hx13 := hx12.trans hx3
  obtain ⟨G4, hst4, hx4, hn4, hstepBeta, hstepCongr, hgoLamBeta, hfuelCongr⟩ :=
    verifier_fix_step_schemas_soundP hst3 hW3 (hF.of_vext hx13) (hX.of_vext hx13) (by omega) l3 hcall
  exact ⟨G4, B, hB, hst4, hx13.trans hx4, by rw [hn4, hn3, hn2, hn1],
    ⟨hgoStep, hrecTy, hrecBeta, hrecPrf, hgoCongr,
     hpairCongr, hltCongr, hltMeas, heagerUnf, heagerCongr,
     hcdite, hconstLam, hconstBeta, hnotTy, heqNat, heqBool, hdecEqBool, htrueTy,
     hstepBeta, hstepCongr, hgoLamBeta, hfuelCongr⟩⟩

/-! ### 4. `fix_common`, `unfolds_to_fix`, and packed-store operand readers -/

private theorem v_family_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.family v).eval
      (Twin.Body.Kernel.native.Verifier.family v).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  obtain ⟨hst', hx, hn, hr⟩ := v_familyP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hcall
  exact ⟨hst', hx, hn, hr.lt hst'⟩

private theorem v_sig_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.sig v x).eval
      (Twin.Body.Kernel.native.Verifier.sig v x).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) x.sigma 2 i := by
  rw [Twin.Body.Kernel.native.Verifier.sig.eq_body] at hcall
  obtain ⟨⟨sc, v1⟩, _, hsc, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨nat, v2⟩, _, hnat, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨fam, v3⟩, _, hfam, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨hst1, hx1, hn1, hscB, hscSig⟩ := v_c1_rawP hst legal hsc
  obtain ⟨hst2, hx2, hn2, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hnat
  obtain ⟨hst3, hx3, hn3, hfamB⟩ := v_family_rawP hst2 (hst.vworld_mono hW (hx1.trans hx2)) l2 hfam
  have hx23 := hx2.trans hx3
  obtain ⟨hst4, hx4, hn4, hiB, hscApp⟩ := v_app_rawP hst3 (termLen_mono_of_vext hst1 hst3 hx23 hscB) (fun z hz => by
    have h1 : z = nat ∨ z = fam := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl
    · exact termLen_mono_of_vext hst2 hst3 hx3 (hrN.lt hst2)
    · exact hfamB) l3 hcall
  exact ⟨hst4, ((hx1.trans hx2).trans hx3).trans hx4, by rw [hn4, hn3, hn2, hn1], hiB,
    hscApp _ 2 (.inl (schemaConstArity_mono (fun j z hz => hx23.cells j.val z hz) hscSig))⟩

private theorem v_pair_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {m n i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hm : m.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hn : n.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.pair v x m n).eval
      (Twin.Body.Kernel.native.Verifier.pair v x m n).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) x.mk 2 i ∧
      (∀ c k, SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k m →
        SchemaConstArity (fun z => termCell w.en.t.scope z.val) c k i) := by
  rw [Twin.Body.Kernel.native.Verifier.pair.eq_body] at hcall
  obtain ⟨⟨mkc, v1⟩, _, hmk, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨nat, v2⟩, _, hnat, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨fam, v3⟩, _, hfam, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨hst1, hx1, hn1, hmkB, hscMk⟩ := v_c1_rawP hst legal hmk
  obtain ⟨hst2, hx2, hn2, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hnat
  obtain ⟨hst3, hx3, hn3, hfamB⟩ := v_family_rawP hst2 (hst.vworld_mono hW (hx1.trans hx2)) l2 hfam
  have hx23 := hx2.trans hx3
  have hx13 := hx1.trans hx23
  obtain ⟨hst4, hx4, hn4, hiB, hscApp⟩ := v_app_rawP hst3 (termLen_mono_of_vext hst1 hst3 hx23 hmkB) (fun z hz => by
    have h1 : z = nat ∨ z = fam ∨ z = m ∨ z = n := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl | rfl
    · exact termLen_mono_of_vext hst2 hst3 hx3 (hrN.lt hst2)
    · exact hfamB
    · exact termLen_mono_of_vext hst hst3 hx13 hm
    · exact termLen_mono_of_vext hst hst3 hx13 hn) l3 hcall
  exact ⟨hst4, hx13.trans hx4, by rw [hn4, hn3, hn2, hn1], hiB,
    hscApp _ 2 (.inl (schemaConstArity_mono (fun j z hz => hx23.cells j.val z hz) hscMk)),
    fun c k hc => hscApp c k (.inr ⟨m, by simp [Array.to_slice, Array.make],
      schemaConstArity_mono (fun j z hz => hx13.cells j.val z hz) hc⟩)⟩

start_proof v_measure_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.measure v x).eval
      (Twin.Body.Kernel.native.Verifier.measure v x).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) x.cases 3 i := by
  rw [Twin.Body.Kernel.native.Verifier.measure.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨cases, v3⟩, _, hcases, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨fam, v4⟩, _, hfam, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨motive, v5⟩, _, hmot, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨⟨psH, s⟩, v6⟩, _, hh1, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨⟨pmH, m⟩, v7⟩, _, hh2, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨second, v8⟩, _, hsec, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨first, v9⟩, _, hfir, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨body, v10⟩, _, hbody, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hsigB, -⟩ := v_sig_rawP hst1 (hst.vworld_mono hW hx1) l1 hsig
  obtain ⟨hst3, hx3, hn3, hcasB, hscCas⟩ := v_c1_rawP hst2 l2 hcases
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨hst4, hx4, hn4, hfamB⟩ := v_family_rawP hst3 (hst.vworld_mono hW hx13) l3 hfam
  obtain ⟨hst5, hx5, hn5, hmotB, -⟩ := v_konst_rawP hst4 (termLen_mono_of_vext hst2 hst4 (hx3.trans hx4) hsigB)
    (termLen_mono_of_vext hst1 hst4 ((hx2.trans hx3).trans hx4) (hrN.lt hst1)) l4 hmot
  obtain ⟨hst6, hx6, hn6, hsB⟩ := v_hole_rawP hst5 (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hh1
  revert hcall l6 hh2 l7 hsec l8 hfir l9 hbody l10 hst1 hn1 hrN hst2 hx2 hn2 hsigB hst3 hx3 hn3 hcasB hscCas
    hx13 hst4 hx4 hn4 hfamB hst5 hx5 hn5 hmotB hst6 hx6 hn6 hsB

finish_proof v_measure_rawP := by
  obtain ⟨hst7, hx7, hn7, hmB⟩ := v_hole_rawP hst6 (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hh2
  have hx17 := ((hx13.trans (hx4.trans hx5)).trans hx6).trans hx7
  have hN7 := termLen_mono_of_vext hst1 hst7 ((((hx2.trans hx3).trans (hx4.trans hx5)).trans hx6).trans hx7) (hrN.lt hst1)
  obtain ⟨hst8, hx8, hn8, hsecB, -⟩ := v_konst_rawP hst7 hN7 hmB l7 hsec
  obtain ⟨hst9, hx9, hn9, hfirB, -⟩ := v_lam_rawP hst8 (termLen_mono_of_vext hst7 hst8 hx8 hN7) hsecB l8 hfir
  have hx39 := ((hx4.trans hx5).trans (hx6.trans hx7)).trans (hx8.trans hx9)
  obtain ⟨hst10, hx10, hn10, hbodyB, hscBody⟩ := v_app_rawP hst9 (termLen_mono_of_vext hst3 hst9 hx39 hcasB)
    (fun z hz => by
      have h1 : z = nat ∨ z = fam ∨ z = motive ∨ z = s ∨ z = first := by simpa [Array.to_slice, Array.make] using hz
      rcases h1 with rfl | rfl | rfl | rfl | rfl
      · exact termLen_mono_of_vext hst7 hst9 (hx8.trans hx9) hN7
      · exact termLen_mono_of_vext hst4 hst9 ((hx5.trans (hx6.trans hx7)).trans (hx8.trans hx9)) hfamB
      · exact termLen_mono_of_vext hst5 hst9 ((hx6.trans hx7).trans (hx8.trans hx9)) hmotB
      · exact termLen_mono_of_vext hst6 hst9 (hx7.trans (hx8.trans hx9)) hsB
      · exact hfirB) l9 hbody
  have hsig10 := termLen_mono_of_vext hst2 hst10 ((hx3.trans hx39).trans hx10) hsigB
  obtain ⟨hst11, hx11, hn11, hiB, hscLam⟩ := v_lam_rawP hst10 hsig10 hbodyB l10 hcall
  exact ⟨hst11, ((hx17.trans (hx8.trans hx9)).trans hx10).trans hx11,
    by rw [hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hiB,
    hscLam _ 3 (hscBody _ 3 (.inl (schemaConstArity_mono (fun j z hz => hx39.cells j.val z hz) hscCas)))⟩

private theorem v_mu_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {s i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hs : s.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.mu v x s).eval
      (Twin.Body.Kernel.native.Verifier.mu v x s).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) x.cases 3 i := by
  rw [Twin.Body.Kernel.native.Verifier.mu.eq_body] at hcall
  obtain ⟨⟨m, v1⟩, _, hm, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨hst1, hx1, hn1, hmB, hscCas⟩ := v_measure_rawP hst hW hnext legal hm
  obtain ⟨hst2, hx2, hn2, hiB, hscApp⟩ := v_app_rawP hst1 hmB (fun z hz => by
    have h1 : z = s := by simpa [Array.to_slice, Array.make] using hz
    subst h1; exact termLen_mono_of_vext hst hst1 hx1 hs) l1 hcall
  exact ⟨hst2, hx1.trans hx2, by rw [hn2, hn1], hiB, hscApp _ 3 (.inl hscCas)⟩

private theorem v_rec_ty_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {f : native.Fuel} {s i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hs : s.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 5 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.rec_ty v x f s).eval
      (Twin.Body.Kernel.native.Verifier.rec_ty v x f s).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 5 ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.rec_ty.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨py, y⟩, v3⟩, _, hh, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨my, v4⟩, _, hmy, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨ms, v5⟩, _, hms, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨lt, v6⟩, _, hlt, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨body, v7⟩, _, harr, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hsigB, -⟩ := v_sig_rawP hst1 (hst.vworld_mono hW hx1) l1 hsig
  obtain ⟨hst3, hx3, hn3, hyB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) l2 hh
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨hst4, hx4, hn4, hmyB, -⟩ := v_mu_rawP hst3 (hst.vworld_mono hW hx13) hyB (by rw [hn3, hn2, hn1]; omega) l3 hmy
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hmsB, -⟩ := v_mu_rawP hst4 (hst.vworld_mono hW hx14)
    (termLen_mono_of_vext hst hst4 hx14 hs) (by rw [hn4, hn3, hn2, hn1]; omega) l4 hms
  obtain ⟨hst6, hx6, hn6, hltB, -, -⟩ := v_lt_rawP hst5 (termLen_mono_of_vext hst4 hst5 hx5 hmyB) hmsB l5 hlt
  have hx16 := (hx14.trans hx5).trans hx6
  obtain ⟨hst7, hx7, hn7, hbodyB, -⟩ := v_arrow_rawP hst6 hltB
    (termLen_mono_of_vext hst1 hst6 ((((hx2.trans hx3).trans hx4).trans hx5).trans hx6) (hrN.lt hst1)) l6 harr
  obtain ⟨hst8, hx8, hn8, hiB, -⟩ := v_pi_rawP hst7
    (termLen_mono_of_vext hst2 hst7 ((((hx3.trans hx4).trans hx5).trans hx6).trans hx7) hsigB) hbodyB l7 hcall
  exact ⟨hst8, (hx16.trans hx7).trans hx8, by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hiB⟩

private theorem v_fun_ty_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {f : native.Fuel} {i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hnext : v.next.val + 6 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fun_ty v x f).eval
      (Twin.Body.Kernel.native.Verifier.fun_ty v x f).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 6 ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.fun_ty.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨psH, s⟩, v3⟩, _, hh, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨rt, v4⟩, _, hrt, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨body, v5⟩, _, harr, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hsigB, -⟩ := v_sig_rawP hst1 (hst.vworld_mono hW hx1) l1 hsig
  obtain ⟨hst3, hx3, hn3, hsB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) l2 hh
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨hst4, hx4, hn4, hrtB⟩ := v_rec_ty_rawP hst3 (hst.vworld_mono hW hx13) hsB (by rw [hn3, hn2, hn1]; omega) l3 hrt
  obtain ⟨hst5, hx5, hn5, hbodyB, -⟩ := v_arrow_rawP hst4 hrtB
    (termLen_mono_of_vext hst1 hst4 ((hx2.trans hx3).trans hx4) (hrN.lt hst1)) l4 harr
  obtain ⟨hst6, hx6, hn6, hiB, -⟩ := v_pi_rawP hst5
    (termLen_mono_of_vext hst2 hst5 ((hx3.trans hx4).trans hx5) hsigB) hbodyB l5 hcall
  exact ⟨hst6, ((hx13.trans hx4).trans hx5).trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1], hiB⟩

private theorem v_fix_go_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {gv fuel s h i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hg : gv.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hfu : fuel.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hs : s.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hh : h.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_go v x gv fuel s h).eval
      (Twin.Body.Kernel.native.Verifier.fix_go v x gv fuel s h).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) x.go 2 i := by
  rw [Twin.Body.Kernel.native.Verifier.fix_go.eq_body] at hcall
  obtain ⟨⟨goc, v1⟩, _, hgo, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨nat, v3⟩, _, hnat, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨motive, v4⟩, _, hmot, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨meas, v5⟩, _, hmeas, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨hst1, hx1, hn1, hgoB, hscGo⟩ := v_c1_rawP hst legal hgo
  obtain ⟨hst2, hx2, hn2, hsigB, -⟩ := v_sig_rawP hst1 (hst.vworld_mono hW hx1) l1 hsig
  obtain ⟨hst3, hx3, hn3, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst2 (hst.vworld_mono hW (hx1.trans hx2)) ⟨List.nodup_nil, by simp⟩ l2 hnat
  obtain ⟨hst4, hx4, hn4, hmotB, -⟩ := v_konst_rawP hst3 (termLen_mono_of_vext hst2 hst3 hx3 hsigB) (hrN.lt hst3) l3 hmot
  have hx14 := ((hx1.trans hx2).trans hx3).trans hx4
  obtain ⟨hst5, hx5, hn5, hmeasB, -⟩ := v_measure_rawP hst4 (hst.vworld_mono hW hx14) (by rw [hn4, hn3, hn2, hn1]; omega) l4 hmeas
  have hx25 := ((hx2.trans hx3).trans hx4).trans hx5
  have hx15 := hx1.trans hx25
  obtain ⟨hst6, hx6, hn6, hiB, hscApp⟩ := v_app_rawP hst5 (termLen_mono_of_vext hst1 hst5 hx25 hgoB) (fun z hz => by
    have h1 : z = sig ∨ z = motive ∨ z = meas ∨ z = gv ∨ z = fuel ∨ z = s ∨ z = h := by
      simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact termLen_mono_of_vext hst2 hst5 ((hx3.trans hx4).trans hx5) hsigB
    · exact termLen_mono_of_vext hst4 hst5 hx5 hmotB
    · exact hmeasB
    · exact termLen_mono_of_vext hst hst5 hx15 hg
    · exact termLen_mono_of_vext hst hst5 hx15 hfu
    · exact termLen_mono_of_vext hst hst5 hx15 hs
    · exact termLen_mono_of_vext hst hst5 hx15 hh) l5 hcall
  exact ⟨hst6, hx15.trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1], hiB,
    hscApp _ 2 (.inl (schemaConstArity_mono (fun j z hz => hx25.cells j.val z hz) hscGo))⟩

private theorem v_descent_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {a0 a1 a2 a3 a4 i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (ha0 : a0.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ha1 : a1.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ha2 : a2.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ha3 : a3.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ha4 : a4.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.descent v x (Array.make 5#usize ([a0, a1, a2, a3, a4]))).eval
      (Twin.Body.Kernel.native.Verifier.descent v x (Array.make 5#usize ([a0, a1, a2, a3, a4]))).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) x.descent 1 i := by
  rw [Twin.Body.Kernel.native.Verifier.descent.eq_body] at hcall
  obtain ⟨⟨dc, v1⟩, _, hdc, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨meas, v3⟩, _, hmeas, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨x0, hx0, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨x1, hx1', hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨x2, hx2', hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨x3, hx3', hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨x4, hx4', hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  have hx0Eq : x0 = a0 := (by simpa [Array.index_usize, Array.make] using hx0 : a0 = x0).symm
  have hx1Eq : x1 = a1 := (by simpa [Array.index_usize, Array.make] using hx1' : a1 = x1).symm
  have hx2Eq : x2 = a2 := (by simpa [Array.index_usize, Array.make] using hx2' : a2 = x2).symm
  have hx3Eq : x3 = a3 := (by simpa [Array.index_usize, Array.make] using hx3' : a3 = x3).symm
  have hx4Eq : x4 = a4 := (by simpa [Array.index_usize, Array.make] using hx4' : a4 = x4).symm
  subst x0; subst x1; subst x2; subst x3; subst x4
  obtain ⟨hst1, hx1, hn1, hdcB, hscDesc⟩ := v_c1_rawP hst legal hdc
  obtain ⟨hst2, hx2, hn2, hsigB, -⟩ := v_sig_rawP hst1 (hst.vworld_mono hW hx1) l1 hsig
  obtain ⟨hst3, hx3, hn3, hmeasB, -⟩ := v_measure_rawP hst2 (hst.vworld_mono hW (hx1.trans hx2)) (by rw [hn2, hn1]; omega) l2 hmeas
  have hx23 := hx2.trans hx3
  have hx13 := hx1.trans hx23
  obtain ⟨hst4, hx4, hn4, hiB, hscApp⟩ := v_app_rawP hst3 (termLen_mono_of_vext hst1 hst3 hx23 hdcB) (fun z hz => by
    have h1 : z = sig ∨ z = meas ∨ z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4 := by
      simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact termLen_mono_of_vext hst2 hst3 hx3 hsigB
    · exact hmeasB
    · exact termLen_mono_of_vext hst hst3 hx13 ha0
    · exact termLen_mono_of_vext hst hst3 hx13 ha1
    · exact termLen_mono_of_vext hst hst3 hx13 ha2
    · exact termLen_mono_of_vext hst hst3 hx13 ha3
    · exact termLen_mono_of_vext hst hst3 hx13 ha4) l3 hcall
  exact ⟨hst4, hx13.trans hx4, by rw [hn4, hn3, hn2, hn1], hiB,
    hscApp _ 1 (.inl (schemaConstArity_mono (fun j z hz => hx23.cells j.val z hz) hscDesc))⟩

start_proof v_recursion_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {f : native.Fuel} {gv k s hs0 i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hg : gv.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hk : k.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hs : s.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hhs : hs0.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 10 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.recursion v x f gv k s hs0).eval
      (Twin.Body.Kernel.native.Verifier.recursion v x f gv k s hs0).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 10 ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) x.descent 1 i := by
  rw [Twin.Body.Kernel.native.Verifier.recursion.eq_body] at hcall
  obtain ⟨⟨sig, v1⟩, _, hsig, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨py, y⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨phy, hy⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨my, v4⟩, _, hmy, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨ms, v5⟩, _, hms, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨hy_ty, v6⟩, _, hlt, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨desc, v7⟩, _, hdesc, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨body, v8⟩, _, hgo, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨inner, v9⟩, _, hlam1, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨hst1, hx1, hn1, hsigB, -⟩ := v_sig_rawP hst hW legal hsig
  obtain ⟨hst2, hx2, hn2, hyB⟩ := v_hole_rawP hst1 (by rw [hn1]; omega) l1 hh1
  obtain ⟨hst3, hx3, hn3, hhyB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) l2 hh2
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨hst4, hx4, hn4, hmyB, -⟩ := v_mu_rawP hst3 (hst.vworld_mono hW hx13)
    (termLen_mono_of_vext hst2 hst3 hx3 hyB) (by rw [hn3, hn2, hn1]; omega) l3 hmy
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hmsB, -⟩ := v_mu_rawP hst4 (hst.vworld_mono hW hx14)
    (termLen_mono_of_vext hst hst4 hx14 hs) (by rw [hn4, hn3, hn2, hn1]; omega) l4 hms
  obtain ⟨hst6, hx6, hn6, hhyTyB, -, -⟩ := v_lt_rawP hst5 (termLen_mono_of_vext hst4 hst5 hx5 hmyB) hmsB l5 hlt
  have hx16 := (hx14.trans hx5).trans hx6
  have hy6 := termLen_mono_of_vext hst2 hst6 (((hx3.trans hx4).trans hx5).trans hx6) hyB
  obtain ⟨hst7, hx7, hn7, hdescB, hscDesc⟩ := v_descent_rawP hst6 (hst.vworld_mono hW hx16)
    (termLen_mono_of_vext hst hst6 hx16 hk) (termLen_mono_of_vext hst hst6 hx16 hs)
    (termLen_mono_of_vext hst hst6 hx16 hhs) hy6
    (termLen_mono_of_vext hst3 hst6 ((hx4.trans hx5).trans hx6) hhyB)
    (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hdesc
  have hx17 := hx16.trans hx7
  revert hg hcall l7 hgo l8 hlam1 l9 hst1 hn1 hsigB hx2 hn2 hx3 hn3 hx4 hn4 hx5 hn5 hst6 hx6 hn6 hhyTyB hy6
    hst7 hx7 hn7 hdescB hscDesc hx17

resume_proof v_recursion_rawP := by
  obtain ⟨hst8, hx8, hn8, hbodyB, hscDesc8⟩ : VState G Δ v8 ∧ VExt v7 v8 ∧ v8.next.val = v7.next.val + 2 ∧
      body.val < Leap.Refinement.Terms.termLen v8.en.t.scope ∧
      SchemaConstArity (fun z => termCell v8.en.t.scope z.val) x.descent 1 body := by
    rw [Twin.Body.Kernel.native.Verifier.fix_go.eq_body] at hgo
    obtain ⟨⟨goc', va⟩, _, hgoc', la, hgo⟩ := body_bind_legal l7 hgo
    obtain ⟨⟨sig', vb⟩, _, hsig', lb, hgo⟩ := body_bind_legal la hgo
    obtain ⟨⟨nat', vc⟩, _, hnat', lc, hgo⟩ := body_bind_legal lb hgo
    obtain ⟨⟨mot', vd⟩, _, hmot', ld, hgo⟩ := body_bind_legal lc hgo
    obtain ⟨⟨meas', ve⟩, _, hmeas', le, hgo⟩ := body_bind_legal ld hgo
    obtain ⟨s0, hs0, hgo⟩ := body_bind_lift_ok hgo; simp only [lift] at hs0; cases Result.ok_injective hs0
    obtain ⟨hsta, hxa, hna, hgoc'B, -⟩ := v_c1_rawP hst7 l7 hgoc'
    obtain ⟨hstb, hxb, hnb, hsig'B, -⟩ := v_sig_rawP hsta (hst.vworld_mono hW (hx17.trans hxa)) la hsig'
    obtain ⟨hstc, hxc, hnc, hrNc⟩ := v_natP (ps := List.nil) (Γ := .nil) hstb (hst.vworld_mono hW (hx17.trans (hxa.trans hxb))) ⟨List.nodup_nil, by simp⟩ lb hnat'
    obtain ⟨hstd, hxd, hnd, hmot'B, -⟩ := v_konst_rawP hstc (termLen_mono_of_vext hstb hstc hxc hsig'B) (hrNc.lt hstc) lc hmot'
    have hx7d := ((hxa.trans hxb).trans hxc).trans hxd
    obtain ⟨hste, hxe, hne, hmeas'B, -⟩ := v_measure_rawP hstd (hst.vworld_mono hW (hx17.trans hx7d))
      (by rw [hnd, hnc, hnb, hna, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) ld hmeas'
    have hxbe := ((hxb.trans hxc).trans hxd).trans hxe
    have hx7e := hxa.trans hxbe
    have hx1e := hx17.trans hx7e
    obtain ⟨hstf, hxf, hnf, hbodyB, hscApp⟩ := v_app_rawP hste (termLen_mono_of_vext hsta hste hxbe hgoc'B) (fun z hz => by
      have h1 : z = sig' ∨ z = mot' ∨ z = meas' ∨ z = gv ∨ z = k ∨ z = y ∨ z = desc := by
        simpa [Array.to_slice, Array.make] using hz
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact termLen_mono_of_vext hstb hste ((hxc.trans hxd).trans hxe) hsig'B
      · exact termLen_mono_of_vext hstd hste hxe hmot'B
      · exact hmeas'B
      · exact termLen_mono_of_vext hst hste hx1e hg
      · exact termLen_mono_of_vext hst hste hx1e hk
      · exact termLen_mono_of_vext hst6 hste (hx7.trans hx7e) hy6
      · exact termLen_mono_of_vext hst7 hste hx7e hdescB) le hgo
    exact ⟨hstf, hx7e.trans hxf, by rw [hnf, hne, hnd, hnc, hnb, hna], hbodyB,
      hscApp _ 1 (.inr ⟨desc, by simp [Array.to_slice, Array.make],
        schemaConstArity_mono (fun j z hz => hx7e.cells j.val z hz) hscDesc⟩)⟩
  revert hst8 hx8 hn8 hbodyB hscDesc8

finish_proof v_recursion_rawP := by
  obtain ⟨hst9, hx9, hn9, hinnerB, hscLam1⟩ := v_lam_rawP hst8
    (termLen_mono_of_vext hst6 hst8 (hx7.trans hx8) hhyTyB) hbodyB l8 hlam1
  obtain ⟨hst10, hx10, hn10, hiB, hscLam2⟩ := v_lam_rawP hst9
    (termLen_mono_of_vext hst1 hst9 ((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans (hx7.trans hx8)).trans hx9) hsigB)
    hinnerB l9 hcall
  exact ⟨hst10, ((hx17.trans hx8).trans hx9).trans hx10,
    by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hiB,
    hscLam2 _ 1 (hscLam1 _ 1 hscDesc8)⟩

private theorem v_fix_context_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {f : native.Fuel}
    {ctx : Array (U32 × U32) 4#usize} {args : Array U32 4#usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hnext : v.next.val + 12 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_context v x f).eval
      (Twin.Body.Kernel.native.Verifier.fix_context v x f).entry q = .ok (((ctx, args), w), rest)) :
    ∃ (pg gv pk k ps s phs hs nat sig fun_ty hs_ty : U32),
      VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 12 ∧
      ctx = Array.make 4#usize ([(pg, fun_ty), (pk, nat), (ps, sig), (phs, hs_ty)]) ∧
      args = Array.make 4#usize ([gv, k, s, hs]) ∧
      (∀ pr ∈ ctx.val, pr.2.val < Leap.Refinement.Terms.termLen w.en.t.scope) ∧
      (∀ a ∈ args.val, a.val < Leap.Refinement.Terms.termLen w.en.t.scope) ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) x.sigma 2 sig ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) x.cases 3 hs_ty := by
  rw [Twin.Body.Kernel.native.Verifier.fix_context.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig, v2⟩, _, hsig, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨fun_ty, v3⟩, _, hfty, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pg, gv⟩, v4⟩, _, hh1, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨⟨pk, k⟩, v5⟩, _, hh2, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨⟨ps, s⟩, v6⟩, _, hh3, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨⟨phs, hs⟩, v7⟩, _, hh4, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨ms, v8⟩, _, hms, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨sk, v9⟩, _, hsk, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨hs_ty, v10⟩, _, hlt, _, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨hRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hctxEq, hargsEq⟩ := Prod.mk.inj hRes
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hsigB, hscSig⟩ := v_sig_rawP hst1 (hst.vworld_mono hW hx1) l1 hsig
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hftyB⟩ := v_fun_ty_rawP hst2 (hst.vworld_mono hW hx12) (by rw [hn2, hn1]; omega) l2 hfty
  obtain ⟨hst4, hx4, hn4, hgvB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) l3 hh1
  obtain ⟨hst5, hx5, hn5, hkB⟩ := v_hole_rawP hst4 (by rw [hn4, hn3, hn2, hn1]; omega) l4 hh2
  obtain ⟨hst6, hx6, hn6, hsB⟩ := v_hole_rawP hst5 (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hh3
  obtain ⟨hst7, hx7, hn7, hhsB⟩ := v_hole_rawP hst6 (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hh4
  have hx17 := (((((hx12.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7)
  obtain ⟨hst8, hx8, hn8, hmsB, hscCas⟩ := v_mu_rawP hst7 (hst.vworld_mono hW hx17)
    (termLen_mono_of_vext hst6 hst7 hx7 hsB) (by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l7 hms
  obtain ⟨hst9, hx9, hn9, hskB⟩ := v_succ_rawP hst8
    (termLen_mono_of_vext hst5 hst8 ((hx6.trans hx7).trans hx8) hkB) l8 hsk
  obtain ⟨hst10, hx10, hn10, hhsTyB, -, hscLt⟩ := v_lt_rawP hst9 (termLen_mono_of_vext hst8 hst9 hx9 hmsB) hskB l9 hlt
  have hx7_10 := (hx8.trans hx9).trans hx10
  have hx2_10 := ((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx7_10
  refine ⟨pg, gv, pk, k, ps, s, phs, hs, nat, sig, fun_ty, hs_ty, hst10, hx17.trans hx7_10,
    by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hctxEq.symm, hargsEq.symm, ?_, ?_,
    schemaConstArity_mono (fun j z hz => hx2_10.cells j.val z hz) hscSig,
    hscLt _ 3 (schemaConstArity_mono (fun j z hz => hx9.cells j.val z hz) hscCas)⟩
  · intro pr hpr
    rw [← hctxEq] at hpr
    have h1 : pr = (pg, fun_ty) ∨ pr = (pk, nat) ∨ pr = (ps, sig) ∨ pr = (phs, hs_ty) := by
      simpa [Array.make] using hpr
    rcases h1 with rfl | rfl | rfl | rfl
    · exact termLen_mono_of_vext hst3 hst10 ((((hx4.trans hx5).trans hx6).trans hx7).trans hx7_10) hftyB
    · exact termLen_mono_of_vext hst1 hst10 (hx2.trans hx2_10) (hrN.lt hst1)
    · exact termLen_mono_of_vext hst2 hst10 hx2_10 hsigB
    · exact hhsTyB
  · intro a ha
    rw [← hargsEq] at ha
    have h1 : a = gv ∨ a = k ∨ a = s ∨ a = hs := by simpa [Array.make] using ha
    rcases h1 with rfl | rfl | rfl | rfl
    · exact termLen_mono_of_vext hst4 hst10 (((hx5.trans hx6).trans hx7).trans hx7_10) hgvB
    · exact termLen_mono_of_vext hst5 hst10 ((hx6.trans hx7).trans hx7_10) hkB
    · exact termLen_mono_of_vext hst6 hst10 (hx7.trans hx7_10) hsB
    · exact termLen_mono_of_vext hst7 hst10 hx7_10 hhsB

private theorem v_eager_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {x : native.Fix} {e i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (he : e.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.eager v x e).eval
      (Twin.Body.Kernel.native.Verifier.eager v x e).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) x.eager 0 i := by
  rw [Twin.Body.Kernel.native.Verifier.eager.eq_body] at hcall
  obtain ⟨⟨ec, v1⟩, _, hec, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨hst1, hx1, hn1, hecB, hscE⟩ := v_c_rawP hst legal hec
  obtain ⟨hst2, hx2, hn2, hiB, hscApp⟩ := v_app_rawP hst1 hecB (fun z hz => by
    have h1 : z = e := by simpa [Array.to_slice, Array.make] using hz
    subst h1; exact termLen_mono_of_vext hst hst1 hx1 he) l1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hiB, hscApp _ 0 (.inl hscE)⟩

private theorem v_start_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {x : native.Fix} {f : native.Fuel} {m i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hm : m.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.start v x f m).eval
      (Twin.Body.Kernel.native.Verifier.start v x f m).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.start.eq_body] at hcall
  obtain ⟨⟨sm, v1⟩, _, hsm, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨e, v2⟩, _, he, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨hst1, hx1, hn1, hsmB⟩ := v_succ_rawP hst hm legal hsm
  obtain ⟨hst2, hx2, hn2, heB, -⟩ := v_eager_rawP hst1 hsmB l1 he
  obtain ⟨hst3, hx3, hn3, hiB, -, -⟩ := v_lt_rawP hst2
    (termLen_mono_of_vext hst hst2 (hx1.trans hx2) hm) heB l2 hcall
  exact ⟨hst3, (hx1.trans hx2).trans hx3, by rw [hn3, hn2, hn1], hiB⟩

private theorem v_eq_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {eqC ty a b i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hty : ty.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ha : a.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hb : b.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.eq v eqC ty a b).eval
      (Twin.Body.Kernel.native.Verifier.eq v eqC ty a b).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) eqC 1 i ∧
      (∀ c k, SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k a →
        SchemaConstArity (fun z => termCell w.en.t.scope z.val) c k i) := by
  rw [Twin.Body.Kernel.native.Verifier.eq.eq_body] at hcall
  obtain ⟨⟨ce, v1⟩, _, hce, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨hst1, hx1, hn1, hceB, hscC⟩ := v_c1_rawP hst legal hce
  obtain ⟨hst2, hx2, hn2, hiB, hscApp⟩ := v_app_rawP hst1 hceB (fun z hz => by
    have h1 : z = ty ∨ z = a ∨ z = b := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl
    · exact termLen_mono_of_vext hst hst1 hx1 hty
    · exact termLen_mono_of_vext hst hst1 hx1 ha
    · exact termLen_mono_of_vext hst hst1 hx1 hb) l1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hiB, hscApp _ 1 (.inl hscC), fun c k hc =>
    hscApp c k (.inr ⟨a, by simp [Array.to_slice, Array.make],
      schemaConstArity_mono (fun j z hz => hx1.cells j.val z hz) hc⟩)⟩

private theorem v_eq_nat_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {x : native.Fix} {a b i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (ha : a.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hb : b.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.eq_nat v x a b).eval
      (Twin.Body.Kernel.native.Verifier.eq_nat v x a b).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.eq_nat.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  rw [Twin.Body.Kernel.native.Verifier.impl.nat.eq_body] at hnat
  obtain ⟨hst1, hx1, hn1, hnatB, -⟩ := v_c_rawP hst legal hnat
  obtain ⟨hst2, hx2, hn2, hiB, -, -⟩ := v_eq_rawP hst1 hnatB
    (termLen_mono_of_vext hst hst1 hx1 ha) (termLen_mono_of_vext hst hst1 hx1 hb) l1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hiB⟩

private theorem v_not_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {l : native.Logic} {p i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hp : p.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.not v l p).eval
      (Twin.Body.Kernel.native.Verifier.not v l p).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.not.eq_body] at hcall
  obtain ⟨⟨cf, v1⟩, _, hcf, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨hst1, hx1, hn1, hcfB, -⟩ := v_c_rawP hst legal hcf
  obtain ⟨hst2, hx2, hn2, hiB, -⟩ := v_arrow_rawP hst1 (termLen_mono_of_vext hst hst1 hx1 hp) hcfB l1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hiB⟩

private theorem v_decidable_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {l : native.Logic} {p i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hp : p.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.decidable v l p).eval
      (Twin.Body.Kernel.native.Verifier.decidable v l p).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.decidable.eq_body] at hcall
  obtain ⟨⟨cd, v1⟩, _, hcd, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨hst1, hx1, hn1, hcdB, -⟩ := v_c_rawP hst legal hcd
  obtain ⟨hst2, hx2, hn2, hiB, -⟩ := v_app_rawP hst1 hcdB (fun z hz => by
    have h1 : z = p := by simpa [Array.to_slice, Array.make] using hz
    subst h1; exact termLen_mono_of_vext hst hst1 hx1 hp) l1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hiB⟩

private theorem v_dite_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {l : native.Logic} {p d t e i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hp : p.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hd : d.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ht : t.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (he : e.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.dite v l p d t e).eval
      (Twin.Body.Kernel.native.Verifier.dite v l p d t e).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      (∀ c k, (SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k p ∨
               SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k d ∨
               SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k t ∨
               SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k e) →
        SchemaConstArity (fun z => termCell w.en.t.scope z.val) c k i) := by
  rw [Twin.Body.Kernel.native.Verifier.dite.eq_body] at hcall
  obtain ⟨⟨cd, v1⟩, _, hcd, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨nt, v2⟩, _, hnt, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨hst1, hx1, hn1, hcdB, -⟩ := v_c1_rawP hst legal hcd
  rw [Twin.Body.Kernel.native.Verifier.impl.nat.eq_body] at hnt
  obtain ⟨hst2, hx2, hn2, hntB, -⟩ := v_c_rawP hst1 l1 hnt
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hiB, hscApp⟩ := v_app_rawP hst2 (termLen_mono_of_vext hst1 hst2 hx2 hcdB) (fun z hz => by
    have h1 : z = nt ∨ z = p ∨ z = d ∨ z = t ∨ z = e := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl | rfl | rfl
    · exact hntB
    · exact termLen_mono_of_vext hst hst2 hx12 hp
    · exact termLen_mono_of_vext hst hst2 hx12 hd
    · exact termLen_mono_of_vext hst hst2 hx12 ht
    · exact termLen_mono_of_vext hst hst2 hx12 he) l2 hcall
  refine ⟨hst3, hx12.trans hx3, by rw [hn3, hn2, hn1], hiB, fun c k hc => ?_⟩
  rcases hc with hc | hc | hc | hc
  · exact hscApp c k (.inr ⟨p, by simp [Array.to_slice, Array.make], schemaConstArity_mono (fun j z hz => hx12.cells j.val z hz) hc⟩)
  · exact hscApp c k (.inr ⟨d, by simp [Array.to_slice, Array.make], schemaConstArity_mono (fun j z hz => hx12.cells j.val z hz) hc⟩)
  · exact hscApp c k (.inr ⟨t, by simp [Array.to_slice, Array.make], schemaConstArity_mono (fun j z hz => hx12.cells j.val z hz) hc⟩)
  · exact hscApp c k (.inr ⟨e, by simp [Array.to_slice, Array.make], schemaConstArity_mono (fun j z hz => hx12.cells j.val z hz) hc⟩)

private theorem v_cdite_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {l : native.Logic} {p d x y i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hp : p.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hd : d.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hxB : x.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hyB : y.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.cdite v l p d x y).eval
      (Twin.Body.Kernel.native.Verifier.cdite v l p d x y).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      (∀ c k, (SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k p ∨
               SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k d ∨
               SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k x ∨
               SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k y) →
        SchemaConstArity (fun z => termCell w.en.t.scope z.val) c k i) := by
  rw [Twin.Body.Kernel.native.Verifier.cdite.eq_body] at hcall
  obtain ⟨⟨t, v1⟩, _, ht, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨np, v2⟩, _, hnp, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨e, v3⟩, _, he, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨hst1, hx1, hn1, htB, hscT⟩ := v_konst_rawP hst hp hxB legal ht
  obtain ⟨hst2, hx2, hn2, hnpB⟩ := v_not_rawP hst1 (termLen_mono_of_vext hst hst1 hx1 hp) l1 hnp
  obtain ⟨hst3, hx3, hn3, heB, hscE⟩ := v_konst_rawP hst2 hnpB
    (termLen_mono_of_vext hst hst2 (hx1.trans hx2) hyB) l2 he
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨hst4, hx4, hn4, hiB, hscDite⟩ := v_dite_rawP hst3
    (termLen_mono_of_vext hst hst3 hx13 hp) (termLen_mono_of_vext hst hst3 hx13 hd)
    (termLen_mono_of_vext hst1 hst3 (hx2.trans hx3) htB) heB l3 hcall
  refine ⟨hst4, hx13.trans hx4, by rw [hn4, hn3, hn2, hn1], hiB, fun c k hc => ?_⟩
  rcases hc with hc | hc | hc | hc
  · exact hscDite c k (.inl (schemaConstArity_mono (fun j z hz => hx13.cells j.val z hz) hc))
  · exact hscDite c k (.inr (.inl (schemaConstArity_mono (fun j z hz => hx13.cells j.val z hz) hc)))
  · exact hscDite c k (.inr (.inr (.inl (schemaConstArity_mono (fun j z hz => (hx2.trans hx3).cells j.val z hz) (hscT c k hc)))))
  · exact hscDite c k (.inr (.inr (.inr (hscE c k (schemaConstArity_mono (fun j z hz => (hx1.trans hx2).cells j.val z hz) hc)))))

private theorem v_bool_lit_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {b : Bool} {i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bool_lit v b).eval
      (Twin.Body.Kernel.native.Verifier.bool_lit v b).entry q = .ok ((some i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.bool_lit.eq_body] at hcall
  cases hb : v.boolean with
  | none =>
    rw [hb] at hcall; dsimp only at hcall
    obtain ⟨fin, _⟩ := body_lift_ok hcall
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  | some triple =>
    rcases triple with ⟨bt, no, yes⟩
    rw [hb] at hcall; dsimp only at hcall
    by_cases hbt : b = true
    · replace hcall := (body_dite_pos hbt).symm.trans hcall
      obtain ⟨⟨j, v1⟩, _, hj, _, hcall⟩ := body_bind_legal legal hcall
      obtain ⟨fin, _⟩ := body_lift_ok hcall
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      cases Option.some.inj h1
      obtain ⟨hst1, hx1, hn1, hjB, -⟩ := v_c_rawP hst legal hj
      exact ⟨hst1, hx1, hn1, hjB⟩
    · replace hcall := (body_dite_neg hbt).symm.trans hcall
      obtain ⟨⟨j, v1⟩, _, hj, _, hcall⟩ := body_bind_legal legal hcall
      obtain ⟨fin, _⟩ := body_lift_ok hcall
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      cases Option.some.inj h1
      obtain ⟨hst1, hx1, hn1, hjB, -⟩ := v_c_rawP hst legal hj
      exact ⟨hst1, hx1, hn1, hjB⟩

private theorem v_if_true_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {l : native.Logic} {x : native.Fix} {t a b i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (ht : t.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (ha : a.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hb : b.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.if_true v l x t a b).eval
      (Twin.Body.Kernel.native.Verifier.if_true v l x t a b).entry q = .ok ((some i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) x.eq 1 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) x.dec_eq_bool 0 i ∧
      (∀ c k, (SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k t ∨
               SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k a ∨
               SchemaConstArity (fun z => termCell v.en.t.scope z.val) c k b) →
        SchemaConstArity (fun z => termCell w.en.t.scope z.val) c k i) := by
  rw [Twin.Body.Kernel.native.Verifier.if_true.eq_body] at hcall
  obtain ⟨ob, _, hcall⟩ := body_bind_lift_ok hcall
  cases ob with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some bty =>
  obtain ⟨⟨bt, v1⟩, _, hbt, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨o1, v2⟩, _, hbl, l2, hcall⟩ := body_bind_legal l1 hcall
  cases o1 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some tr =>
  obtain ⟨⟨p, v3⟩, _, heq, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨d, v4⟩, _, hd, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨j, v5⟩, _, hcd, _, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  cases Option.some.inj h1
  obtain ⟨hst1, hx1, hn1, hbtB, -⟩ := v_c_rawP hst legal hbt
  obtain ⟨hst2, hx2, hn2, htrB⟩ := v_bool_lit_rawP hst1 l1 hbl
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hpB, hscEq, hpropT⟩ := v_eq_rawP hst2
    (termLen_mono_of_vext hst1 hst2 hx2 hbtB) (termLen_mono_of_vext hst hst2 hx12 ht) htrB l2 heq
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hdB, hscDeb, -⟩ := v_app2_rawP hst3
    (termLen_mono_of_vext hst hst3 hx13 ht) (termLen_mono_of_vext hst2 hst3 hx3 htrB) l3 hd
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hjB, hscCd⟩ := v_cdite_rawP hst4
    (termLen_mono_of_vext hst3 hst4 hx4 hpB) hdB
    (termLen_mono_of_vext hst hst4 hx14 ha) (termLen_mono_of_vext hst hst4 hx14 hb) l4 hcd
  refine ⟨hst5, hx14.trans hx5, by rw [hn5, hn4, hn3, hn2, hn1], hjB,
    hscCd _ 1 (.inl (schemaConstArity_mono (fun j z hz => hx4.cells j.val z hz) hscEq)),
    hscCd _ 0 (.inr (.inl hscDeb)), fun c k hc => ?_⟩
  rcases hc with hc | hc | hc
  · exact hscCd c k (.inl (schemaConstArity_mono (fun j z hz => hx4.cells j.val z hz)
      (hpropT c k (schemaConstArity_mono (fun j z hz => hx12.cells j.val z hz) hc))))
  · exact hscCd c k (.inr (.inr (.inl (schemaConstArity_mono (fun j z hz => hx14.cells j.val z hz) hc))))
  · exact hscCd c k (.inr (.inr (.inr (schemaConstArity_mono (fun j z hz => hx14.cells j.val z hz) hc))))

private theorem v_step_ty_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {f : native.Fuel} {i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hnext : v.next.val + 7 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.step_ty v x f).eval
      (Twin.Body.Kernel.native.Verifier.step_ty v x f).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 7 ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.step_ty.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pm, m⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pn, n⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨mn, v4⟩, _, hmn, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨rt, v5⟩, _, hrt, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨body, v6⟩, _, harr, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨body1, v7⟩, _, hpi1, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hmB⟩ := v_hole_rawP hst1 (by rw [hn1]; omega) l1 hh1
  obtain ⟨hst3, hx3, hn3, hnB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) l2 hh2
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨hst4, hx4, hn4, hmnB, -⟩ := v_pair_rawP hst3 (hst.vworld_mono hW hx13)
    (termLen_mono_of_vext hst2 hst3 hx3 hmB) hnB l3 hmn
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrtB⟩ := v_rec_ty_rawP hst4 (hst.vworld_mono hW hx14) hmnB
    (by rw [hn4, hn3, hn2, hn1]; omega) l4 hrt
  have hN5 := termLen_mono_of_vext hst1 hst5 ((((hx2.trans hx3).trans hx4).trans hx5)) (hrN.lt hst1)
  obtain ⟨hst6, hx6, hn6, hbodyB, -⟩ := v_arrow_rawP hst5 hrtB hN5 l5 harr
  obtain ⟨hst7, hx7, hn7, hbody1B, -⟩ := v_pi_rawP hst6 (termLen_mono_of_vext hst5 hst6 hx6 hN5) hbodyB l6 hpi1
  obtain ⟨hst8, hx8, hn8, hiB, -⟩ := v_pi_rawP hst7 (termLen_mono_of_vext hst5 hst7 (hx6.trans hx7) hN5) hbody1B l7 hcall
  exact ⟨hst8, (((hx14.trans hx5).trans hx6).trans hx7).trans hx8,
    by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hiB⟩

private theorem v_step_lam_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {f : native.Fuel} {gv i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hg : gv.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 8 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.step_lam v x f gv).eval
      (Twin.Body.Kernel.native.Verifier.step_lam v x f gv).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 8 ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.step_lam.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pm, m⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pn, n⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pr, r⟩, v4⟩, _, hh3, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨mn, v5⟩, _, hmn, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨rt, v6⟩, _, hrt, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨body, v7⟩, _, happ, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨body1, v8⟩, _, hlam1, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨body2, v9⟩, _, hlam2, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hmB⟩ := v_hole_rawP hst1 (by rw [hn1]; omega) l1 hh1
  obtain ⟨hst3, hx3, hn3, hnB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) l2 hh2
  obtain ⟨hst4, hx4, hn4, hrB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) l3 hh3
  have hx14 := ((hx1.trans hx2).trans hx3).trans hx4
  obtain ⟨hst5, hx5, hn5, hmnB, -⟩ := v_pair_rawP hst4 (hst.vworld_mono hW hx14)
    (termLen_mono_of_vext hst2 hst4 (hx3.trans hx4) hmB) (termLen_mono_of_vext hst3 hst4 hx4 hnB) l4 hmn
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrtB⟩ := v_rec_ty_rawP hst5 (hst.vworld_mono hW hx15) hmnB
    (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hrt
  have hx16 := hx15.trans hx6
  obtain ⟨hst7, hx7, hn7, hbodyB, -⟩ := v_app_rawP hst6 (termLen_mono_of_vext hst hst6 hx16 hg) (fun z hz => by
    have h1 : z = mn ∨ z = r := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl
    · exact termLen_mono_of_vext hst5 hst6 hx6 hmnB
    · exact termLen_mono_of_vext hst4 hst6 (hx5.trans hx6) hrB) l6 happ
  obtain ⟨hst8, hx8, hn8, hbody1B, -⟩ := v_lam_rawP hst7 (termLen_mono_of_vext hst6 hst7 hx7 hrtB) hbodyB l7 hlam1
  have hN8 := termLen_mono_of_vext hst1 hst8 ((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8) (hrN.lt hst1)
  obtain ⟨hst9, hx9, hn9, hbody2B, -⟩ := v_lam_rawP hst8 hN8 hbody1B l8 hlam2
  obtain ⟨hst10, hx10, hn10, hiB, -⟩ := v_lam_rawP hst9 (termLen_mono_of_vext hst8 hst9 hx9 hN8) hbody2B l9 hcall
  exact ⟨hst10, (((hx16.trans hx7).trans hx8).trans hx9).trans hx10,
    by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hiB⟩

private theorem v_fuel_ty_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {f : native.Fuel} {i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fuel_ty v x f).eval
      (Twin.Body.Kernel.native.Verifier.fuel_ty v x f).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.fuel_ty.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pm, m⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pn, n⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨st, v4⟩, _, hst0, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨body, v5⟩, _, harr, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨body1, v6⟩, _, hpi1, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hmB⟩ := v_hole_rawP hst1 (by rw [hn1]; omega) l1 hh1
  obtain ⟨hst3, hx3, hn3, _⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) l2 hh2
  obtain ⟨hst4, hx4, hn4, hstB⟩ := v_start_rawP hst3 (termLen_mono_of_vext hst2 hst3 hx3 hmB) l3 hst0
  have hN4 := termLen_mono_of_vext hst1 hst4 ((hx2.trans hx3).trans hx4) (hrN.lt hst1)
  obtain ⟨hst5, hx5, hn5, hbodyB, -⟩ := v_arrow_rawP hst4 hstB hN4 l4 harr
  obtain ⟨hst6, hx6, hn6, hbody1B, -⟩ := v_pi_rawP hst5 (termLen_mono_of_vext hst4 hst5 hx5 hN4) hbodyB l5 hpi1
  obtain ⟨hst7, hx7, hn7, hiB, -⟩ := v_pi_rawP hst6 (termLen_mono_of_vext hst4 hst6 (hx5.trans hx6) hN4) hbody1B l6 hcall
  exact ⟨hst7, (((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7,
    by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1], hiB⟩

private theorem v_go_lam_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {f : native.Fuel} {gv i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hg : gv.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 5 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.go_lam v x f gv).eval
      (Twin.Body.Kernel.native.Verifier.go_lam v x f gv).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 5 ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.go_lam.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pm, m⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pn, n⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pp, p⟩, v4⟩, _, hh3, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨st, v5⟩, _, hst0, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨sm, v6⟩, _, hsm, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨fuel, v7⟩, _, hfu, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨mn, v8⟩, _, hmn, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨body, v9⟩, _, hgo, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨body1, v10⟩, _, hlam1, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨⟨body2, v11⟩, _, hlam2, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hmB⟩ := v_hole_rawP hst1 (by rw [hn1]; omega) l1 hh1
  obtain ⟨hst3, hx3, hn3, hnB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) l2 hh2
  obtain ⟨hst4, hx4, hn4, hpB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) l3 hh3
  obtain ⟨hst5, hx5, hn5, hstB⟩ := v_start_rawP hst4 (termLen_mono_of_vext hst2 hst4 (hx3.trans hx4) hmB) l4 hst0
  obtain ⟨hst6, hx6, hn6, hsmB⟩ := v_succ_rawP hst5 (termLen_mono_of_vext hst2 hst5 ((hx3.trans hx4).trans hx5) hmB) l5 hsm
  obtain ⟨hst7, hx7, hn7, hfuB, -⟩ := v_eager_rawP hst6 hsmB l6 hfu
  have hx17 := (((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7
  obtain ⟨hst8, hx8, hn8, hmnB, -⟩ := v_pair_rawP hst7 (hst.vworld_mono hW hx17)
    (termLen_mono_of_vext hst2 hst7 ((((hx3.trans hx4).trans hx5).trans hx6).trans hx7) hmB)
    (termLen_mono_of_vext hst3 hst7 (((hx4.trans hx5).trans hx6).trans hx7) hnB) l7 hmn
  have hx18 := hx17.trans hx8
  obtain ⟨hst9, hx9, hn9, hbodyB, -⟩ := v_fix_go_rawP hst8 (hst.vworld_mono hW hx18)
    (termLen_mono_of_vext hst hst8 hx18 hg) (termLen_mono_of_vext hst7 hst8 hx8 hfuB) hmnB
    (termLen_mono_of_vext hst4 hst8 (((hx5.trans hx6).trans hx7).trans hx8) hpB)
    (by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l8 hgo
  obtain ⟨hst10, hx10, hn10, hbody1B, -⟩ := v_lam_rawP hst9
    (termLen_mono_of_vext hst5 hst9 (((hx6.trans hx7).trans hx8).trans hx9) hstB) hbodyB l9 hlam1
  have hN10 := termLen_mono_of_vext hst1 hst10 ((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10) (hrN.lt hst1)
  obtain ⟨hst11, hx11, hn11, hbody2B, -⟩ := v_lam_rawP hst10 hN10 hbody1B l10 hlam2
  obtain ⟨hst12, hx12, hn12, hiB, -⟩ := v_lam_rawP hst11 (termLen_mono_of_vext hst10 hst11 hx11 hN10) hbody2B l11 hcall
  exact ⟨hst12, (((hx18.trans hx9).trans hx10).trans hx11).trans hx12,
    by rw [hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hiB⟩

private theorem v_op_lam_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {f : native.Fuel} {op i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.op_lam v x f op).eval
      (Twin.Body.Kernel.native.Verifier.op_lam v x f op).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧
      i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.op_lam.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pm, m⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pn, n⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨st, v4⟩, _, hst0, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨body, v5⟩, _, happ, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨body1, v6⟩, _, hkn, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨body2, v7⟩, _, hlam1, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hmB⟩ := v_hole_rawP hst1 (by rw [hn1]; omega) l1 hh1
  obtain ⟨hst3, hx3, hn3, hnB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) l2 hh2
  obtain ⟨hst4, hx4, hn4, hstB⟩ := v_start_rawP hst3 (termLen_mono_of_vext hst2 hst3 hx3 hmB) l3 hst0
  obtain ⟨hst5, hx5, hn5, hbodyB, -, -⟩ := v_app2_rawP hst4
    (termLen_mono_of_vext hst2 hst4 (hx3.trans hx4) hmB) (termLen_mono_of_vext hst3 hst4 hx4 hnB) l4 happ
  obtain ⟨hst6, hx6, hn6, hbody1B, -⟩ := v_konst_rawP hst5 (termLen_mono_of_vext hst4 hst5 hx5 hstB) hbodyB l5 hkn
  have hN6 := termLen_mono_of_vext hst1 hst6 ((((hx2.trans hx3).trans hx4).trans hx5).trans hx6) (hrN.lt hst1)
  obtain ⟨hst7, hx7, hn7, hbody2B, -⟩ := v_lam_rawP hst6 hN6 hbody1B l6 hlam1
  obtain ⟨hst8, hx8, hn8, hiB, -⟩ := v_lam_rawP hst7 (termLen_mono_of_vext hst6 hst7 hx7 hN6) hbody2B l7 hcall
  exact ⟨hst8, ((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8,
    by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hiB⟩

/- Raw pass through `fix_recursion_schemas`: advances `VState`/`VExt`/`next` (117 holes) and extracts
`DenotesHead` for `x.sigma`@2, `x.cases`@3, `x.go`@2, `x.descent`@1 from Check 1. -/
start_proof fix_recursion_raw_headsP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {x : native.Fix} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfSig : CFootprint (maskedNatFree v S_drop) g K₀ x.sigma) (hkSig : S_drop x.sigma = false)
    (hfCas : CFootprint (maskedNatFree v S_drop) g K₀ x.cases) (hkCas : S_drop x.cases = false)
    (hfGo : CFootprint (maskedNatFree v S_drop) g K₀ x.go) (hkGo : S_drop x.go = false)
    (hfDesc : CFootprint (maskedNatFree v S_drop) g K₀ x.descent) (hkDesc : S_drop x.descent = false)
    (hnext : v.next.val + 117 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_recursion_schemas v f x).eval
      (Twin.Body.Kernel.native.Verifier.fix_recursion_schemas v f x).entry q = .ok ((some (), w), rest)) :
    ∃ G' sigH casH goH descH,
      VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 117 ∧
      DenotesHead L x.sigma 2 sigH ∧ DenotesHead L x.cases 3 casH ∧
      DenotesHead L x.go 2 goH ∧ DenotesHead L x.descent 1 descH := by
  rw [Twin.Body.Kernel.native.Verifier.fix_recursion_schemas.eq_body] at hcall
  -- Preamble + Check 1 (30 holes)
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨sig0, v2⟩, _, hsig0, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨fty0, v3⟩, _, hfty0, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨ctx, a⟩, v4⟩, _, hfc, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨gv, hgvI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨k, hkI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨s, hsI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨hs, hhsI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨sk, v5⟩, _, hsk, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨lhs, v6⟩, _, hgo1, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨rec1, v7⟩, _, hrec1, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨rhs, v8⟩, _, hrhs1, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o1, v9⟩, _, hh1, l9, hcall2⟩ := body_bind_legal l8 hcall
  rcases o1 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall2; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hsig0B, -⟩ := v_sig_rawP hst1 (hst.vworld_mono hW hx1) l1 hsig0
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hfty0B⟩ := v_fun_ty_rawP hst2 (hst.vworld_mono hW hx12) (by rw [hn2, hn1]; omega) l2 hfty0
  have hx13 := hx12.trans hx3
  obtain ⟨pg, gv', pk, k', ps, s', phs, hs', nat', sig', fty', hsTy', hst4, hx4, hn4, hctxEq, haEq, hctxB, haB, hscSig, hscCas⟩ :=
    v_fix_context_rawP hst3 (hst.vworld_mono hW hx13) (by rw [hn3, hn2, hn1]; omega) l3 hfc
  subst hctxEq; subst haEq
  have hgvB : gv.val < Leap.Refinement.Terms.termLen v4.en.t.scope := haB gv (by
    have h1 : gv' = gv := by simpa [Array.index_usize, Array.make] using hgvI
    subst h1; simp [Array.make])
  have hkB : k.val < Leap.Refinement.Terms.termLen v4.en.t.scope := haB k (by
    have h1 : k' = k := by simpa [Array.index_usize, Array.make] using hkI
    subst h1; simp [Array.make])
  have hsB : s.val < Leap.Refinement.Terms.termLen v4.en.t.scope := haB s (by
    have h1 : s' = s := by simpa [Array.index_usize, Array.make] using hsI
    subst h1; simp [Array.make])
  revert hfSig hkSig hfCas hkCas hfGo hkGo hfDesc hkDesc l4 hs hhsI hsk l5 hgo1 l6 hrec1 l7 hrhs1 l8 hh1 l9
    hcall2 hst1 hn1 hrN hst2 hx2 hn2 hsig0B hx12 hst3 hx3 hn3 hfty0B hx13 hs' hsTy' hst4 hx4 hn4 hctxB haB
    hscSig hscCas hgvB hkB hsB

resume_proof fix_recursion_raw_headsP := by
  have hhsB : hs.val < Leap.Refinement.Terms.termLen v4.en.t.scope := haB hs (by
    have h1 : hs' = hs := by simpa [Array.index_usize, Array.make] using hhsI
    subst h1; simp [Array.make])
  obtain ⟨hst5, hx5, hn5, hskB⟩ := v_succ_rawP hst4 hkB l4 hsk
  have hx15 := (hx13.trans hx4).trans hx5
  have hW5 := hst.vworld_mono hW hx15
  obtain ⟨hst6, hx6, hn6, hlhsB, hscGo⟩ := v_fix_go_rawP hst5 hW5
    (termLen_mono_of_vext hst4 hst5 hx5 hgvB) hskB (termLen_mono_of_vext hst4 hst5 hx5 hsB)
    (termLen_mono_of_vext hst4 hst5 hx5 hhsB) (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hgo1
  have hx16 := hx15.trans hx6
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨hst7, hx7, hn7, hrec1B, hscDesc⟩ := v_recursion_rawP hst6 hW6
    (termLen_mono_of_vext hst4 hst6 (hx5.trans hx6) hgvB) (termLen_mono_of_vext hst4 hst6 (hx5.trans hx6) hkB)
    (termLen_mono_of_vext hst4 hst6 (hx5.trans hx6) hsB) (termLen_mono_of_vext hst4 hst6 (hx5.trans hx6) hhsB)
    (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hrec1
  have hx47 := (hx5.trans hx6).trans hx7
  obtain ⟨hst8, hx8, hn8, hrhsB, hscRhs⟩ := v_app_rawP hst7 (termLen_mono_of_vext hst4 hst7 hx47 hgvB) (fun z hz => by
    have h1 : z = s ∨ z = rec1 := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl
    · exact termLen_mono_of_vext hst4 hst7 hx47 hsB
    · exact hrec1B) l7 hrhs1
  have hx18 := (hx16.trans hx7).trans hx8
  have hx48 := hx47.trans hx8
  have hN8 := termLen_mono_of_vext hst1 hst8 ((((hx2.trans hx3).trans hx4).trans hx48)) (hrN.lt hst1)
  have hlhs8 := termLen_mono_of_vext hst6 hst8 (hx7.trans hx8) hlhsB
  have hctx8 : ∀ p0 ∈ (Array.make 4#usize ([(pg, fty'), (pk, nat'), (ps, sig'), (phs, hsTy')])).to_slice.val,
      p0.2.val < Leap.Refinement.Terms.termLen v8.en.t.scope := fun p0 hp0 =>
    termLen_mono_of_vext hst4 hst8 hx48 (hctxB p0 (by simpa [Array.to_slice] using hp0))
  have hW8 := hst.vworld_mono hW hx18
  obtain ⟨sigH, hsigH⟩ := holds_const_arityP hst8 hW8 (cfootprint_of_vext hfSig hx18) hkSig hN8 hlhs8 hrhsB hctx8
    (.inr (.inr (.inr ⟨(ps, sig'), by simp [Array.to_slice, Array.make],
      schemaConstArity_mono (fun j z hz => hx48.cells j.val z hz) hscSig⟩))) l8 hh1
  obtain ⟨casH, hcasH⟩ := holds_const_arityP hst8 hW8 (cfootprint_of_vext hfCas hx18) hkCas hN8 hlhs8 hrhsB hctx8
    (.inr (.inr (.inr ⟨(phs, hsTy'), by simp [Array.to_slice, Array.make],
      schemaConstArity_mono (fun j z hz => hx48.cells j.val z hz) hscCas⟩))) l8 hh1
  revert hn5 hn6 hscGo hx7 hn7 hscDesc hst8 hx8 hn8 hrhsB hscRhs hx18 hx48 hN8 hlhs8 hctx8 hW8 sigH hsigH casH
    hcasH

resume_proof fix_recursion_raw_headsP := by
  obtain ⟨goH, hgoH⟩ := holds_const_arityP hst8 hW8 (cfootprint_of_vext hfGo hx18) hkGo hN8 hlhs8 hrhsB hctx8
    (.inr (.inl (schemaConstArity_mono (fun j z hz => (hx7.trans hx8).cells j.val z hz) hscGo))) l8 hh1
  obtain ⟨descH, hdescH⟩ := holds_const_arityP hst8 hW8 (cfootprint_of_vext hfDesc hx18) hkDesc hN8 hlhs8 hrhsB hctx8
    (.inr (.inr (.inl (hscRhs _ 1 (.inr ⟨rec1, by simp [Array.to_slice, Array.make], hscDesc⟩))))) l8 hh1
  obtain ⟨G9, hst9, hx9, hn9⟩ := v_holds_rawP hst8 hN8 hlhs8 hrhsB hctx8 l8 hh1
  have hx19 := hx18.trans hx9
  have hn9' : v9.next.val = v.next.val + 30 := by rw [hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2 (27 holes -> 57)
  obtain ⟨⟨⟨ctx1, a1⟩, v10⟩, _, hfc1, l10, hcall2⟩ := body_bind_legal l9 hcall2
  obtain ⟨gv1, hgv1I, hcall2⟩ := body_bind_lift_ok hcall2
  obtain ⟨k1, hk1I, hcall2⟩ := body_bind_lift_ok hcall2
  obtain ⟨s1', hs1I, hcall2⟩ := body_bind_lift_ok hcall2
  obtain ⟨hs1', hhs1I, hcall2⟩ := body_bind_lift_ok hcall2
  obtain ⟨⟨rec2, v11⟩, _, hrec2, l11, hcall2⟩ := body_bind_legal l10 hcall2
  obtain ⟨⟨rt1, v12⟩, _, hrt1, l12, hcall2⟩ := body_bind_legal l11 hcall2
  obtain ⟨s2, hs2, hcall2⟩ := body_bind_lift_ok hcall2; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o2, v13⟩, _, hty2, l13, hcall3⟩ := body_bind_legal l12 hcall2
  rcases o2 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall3; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨_, gv1', _, k1', _, s1'', _, hs1'', _, _, _, _, hst10, hx10, hn10, _, ha1Eq, hctx1B, ha1B, -, -⟩ :=
    v_fix_context_rawP hst9 (hst.vworld_mono hW hx19) (by omega) l9 hfc1
  subst ha1Eq
  have hgv1B : gv1.val < Leap.Refinement.Terms.termLen v10.en.t.scope := ha1B gv1 (by
    have h1 : gv1' = gv1 := (by simpa [Array.index_usize, Array.make] using hgv1I)
    rw [← h1]; simp [Array.make])
  have hk1B : k1.val < Leap.Refinement.Terms.termLen v10.en.t.scope := ha1B k1 (by
    have h1 : k1' = k1 := (by simpa [Array.index_usize, Array.make] using hk1I)
    rw [← h1]; simp [Array.make])
  have hs1B : s1'.val < Leap.Refinement.Terms.termLen v10.en.t.scope := ha1B s1' (by
    have h1 : s1'' = s1' := (by simpa [Array.index_usize, Array.make] using hs1I)
    rw [← h1]; simp [Array.make])
  have hhs1B : hs1'.val < Leap.Refinement.Terms.termLen v10.en.t.scope := ha1B hs1' (by
    have h1 : hs1'' = hs1' := (by simpa [Array.index_usize, Array.make] using hhs1I)
    rw [← h1]; simp [Array.make])
  have hx1_10 := hx19.trans hx10
  obtain ⟨hst11, hx11, hn11, hrec2B, -⟩ := v_recursion_rawP hst10 (hst.vworld_mono hW hx1_10)
    hgv1B hk1B hs1B hhs1B (by rw [hn10]; omega) l10 hrec2
  revert goH hgoH descH hdescH hx9 hn9' l11 hrt1 l12 hty2 l13 hcall3 hst10 hx10 hn10 hctx1B hs1B hx1_10 hst11
    hx11 hn11 hrec2B

resume_proof fix_recursion_raw_headsP := by
  have hx1_11 := hx1_10.trans hx11
  obtain ⟨hst12, hx12, hn12, hrt1B⟩ := v_rec_ty_rawP hst11 (hst.vworld_mono hW hx1_11)
    (termLen_mono_of_vext hst10 hst11 hx11 hs1B) (by rw [hn11, hn10]; omega) l11 hrt1
  obtain ⟨G13, hst13, hx13', hn13⟩ := v_typed_rawP hst12 hrt1B (termLen_mono_of_vext hst11 hst12 hx12 hrec2B)
    (fun pr hpr => termLen_mono_of_vext hst10 hst12 (hx11.trans hx12) (hctx1B pr (by simpa [Array.to_slice] using hpr))) l12 hty2
  have hx1_13 := (hx1_11.trans hx12).trans hx13'
  have hn13' : v13.next.val = v.next.val + 57 := by rw [hn13, hn12, hn11, hn10, hn9']
  -- Check 3 (32 holes -> 89)
  obtain ⟨⟨⟨ctx2, a2⟩, v14⟩, _, hfc2, l14, hcall3⟩ := body_bind_legal l13 hcall3
  obtain ⟨gv2, hgv2I, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨k2, hk2I, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨s2', hs2I, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨hs2', hhs2I, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨⟨⟨py, y⟩, v15⟩, _, hh_y, l15, hcall3⟩ := body_bind_legal l14 hcall3
  obtain ⟨⟨⟨phy, hy⟩, v16⟩, _, hh_hy, l16, hcall3⟩ := body_bind_legal l15 hcall3
  obtain ⟨⟨my, v17⟩, _, hmy, l17, hcall3⟩ := body_bind_legal l16 hcall3
  obtain ⟨⟨ms, v18⟩, _, hms, l18, hcall3⟩ := body_bind_legal l17 hcall3
  obtain ⟨⟨hy_ty, v19⟩, _, hlt2, l19, hcall3⟩ := body_bind_legal l18 hcall3
  obtain ⟨⟨rec3, v20⟩, _, hrec3, l20, hcall3⟩ := body_bind_legal l19 hcall3
  obtain ⟨s3, hs3, hcall3⟩ := body_bind_lift_ok hcall3; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨lhs2, v21⟩, _, hlhs2, l21, hcall3⟩ := body_bind_legal l20 hcall3
  obtain ⟨⟨desc2, v22⟩, _, hdesc2, l22, hcall3⟩ := body_bind_legal l21 hcall3
  obtain ⟨⟨rhs2, v23⟩, _, hrhs2, l23, hcall3⟩ := body_bind_legal l22 hcall3
  obtain ⟨p0, hp0, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨p1, hp1, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨p2, hp2, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨p3, hp3, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨s4, hs4, hcall3⟩ := body_bind_lift_ok hcall3; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨o3, v24⟩, _, hh3, l24, hcall4⟩ := body_bind_legal l23 hcall3
  rcases o3 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall4; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨_, gv2', _, k2', _, s2'', _, hs2'', _, _, _, _, hst14, hx14, hn14, _, ha2Eq, hctx2B, ha2B, -, -⟩ :=
    v_fix_context_rawP hst13 (hst.vworld_mono hW hx1_13) (by omega) l13 hfc2
  subst ha2Eq
  have hgv2B : gv2.val < Leap.Refinement.Terms.termLen v14.en.t.scope := ha2B gv2 (by
    have h1 : gv2' = gv2 := (by simpa [Array.index_usize, Array.make] using hgv2I)
    rw [← h1]; simp [Array.make])
  revert hx12 hx13' hx1_13 hn13' l14 hk2I hs2I hs2' hhs2I hh_y l15 hy hh_hy l16 hmy l17 hms l18 hy_ty hlt2 l19
    hrec3 l20 hlhs2 l21 hdesc2 l22 hrhs2 l23 hp0 hp1 hp2 hp3 hh3 l24 hcall4 hs2'' hst14 hx14 hn14 hctx2B ha2B
    hgv2B

resume_proof fix_recursion_raw_headsP := by
  have hk2B : k2.val < Leap.Refinement.Terms.termLen v14.en.t.scope := ha2B k2 (by
    have h1 : k2' = k2 := (by simpa [Array.index_usize, Array.make] using hk2I)
    rw [← h1]; simp [Array.make])
  have hs2B : s2'.val < Leap.Refinement.Terms.termLen v14.en.t.scope := ha2B s2' (by
    have h1 : s2'' = s2' := (by simpa [Array.index_usize, Array.make] using hs2I)
    rw [← h1]; simp [Array.make])
  have hhs2B : hs2'.val < Leap.Refinement.Terms.termLen v14.en.t.scope := ha2B hs2' (by
    have h1 : hs2'' = hs2' := (by simpa [Array.index_usize, Array.make] using hhs2I)
    rw [← h1]; simp [Array.make])
  have hx1_14 := hx1_13.trans hx14
  obtain ⟨hst15, hx15', hn15, hy2B⟩ := v_hole_rawP hst14 (by rw [hn14]; omega) l14 hh_y
  obtain ⟨hst16, hx16', hn16, hhy2B⟩ := v_hole_rawP hst15 (by rw [hn15, hn14]; omega) l15 hh_hy
  have hx14_16 := hx15'.trans hx16'
  have hx1_16 := hx1_14.trans hx14_16
  obtain ⟨hst17, hx17, hn17, hmy2B, -⟩ := v_mu_rawP hst16 (hst.vworld_mono hW hx1_16)
    (termLen_mono_of_vext hst15 hst16 hx16' hy2B) (by rw [hn16, hn15, hn14]; omega) l16 hmy
  have hx1_17 := hx1_16.trans hx17
  obtain ⟨hst18, hx18', hn18, hms2B, -⟩ := v_mu_rawP hst17 (hst.vworld_mono hW hx1_17)
    (termLen_mono_of_vext hst14 hst17 (hx14_16.trans hx17) hs2B) (by rw [hn17, hn16, hn15, hn14]; omega) l17 hms
  obtain ⟨hst19, hx19', hn19, hhyTy2B, -, -⟩ := v_lt_rawP hst18 (termLen_mono_of_vext hst17 hst18 hx18' hmy2B) hms2B l18 hlt2
  have hx14_19 := ((hx14_16.trans hx17).trans hx18').trans hx19'
  have hx1_19 := hx1_14.trans hx14_19
  revert hk2B hs2B hhs2B hx1_14 hst15 hn15 hy2B hst16 hx16' hn16 hhy2B hx17 hn17 hx18' hn18 hst19 hx19' hn19
    hhyTy2B hx14_19 hx1_19

resume_proof fix_recursion_raw_headsP := by
  obtain ⟨hst20, hx20, hn20, hrec3B, -⟩ := v_recursion_rawP hst19 (hst.vworld_mono hW hx1_19)
    (termLen_mono_of_vext hst14 hst19 hx14_19 hgv2B) (termLen_mono_of_vext hst14 hst19 hx14_19 hk2B)
    (termLen_mono_of_vext hst14 hst19 hx14_19 hs2B) (termLen_mono_of_vext hst14 hst19 hx14_19 hhs2B)
    (by rw [hn19, hn18, hn17, hn16, hn15, hn14]; omega) l19 hrec3
  have hx15_20 := ((((hx16'.trans hx17).trans hx18').trans hx19').trans hx20)
  obtain ⟨hst21, hx21, hn21, hlhs2B, -⟩ := v_app_rawP hst20 hrec3B (fun z hz => by
    have h1 : z = y ∨ z = hy := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl
    · exact termLen_mono_of_vext hst15 hst20 hx15_20 hy2B
    · exact termLen_mono_of_vext hst16 hst20 (((hx17.trans hx18').trans hx19').trans hx20) hhy2B) l20 hlhs2
  have hx14_21 := (hx14_19.trans hx20).trans hx21
  have hx1_21 := hx1_14.trans hx14_21
  obtain ⟨hst22, hx22, hn22, hdesc2B, -⟩ := v_descent_rawP hst21 (hst.vworld_mono hW hx1_21)
    (termLen_mono_of_vext hst14 hst21 hx14_21 hk2B) (termLen_mono_of_vext hst14 hst21 hx14_21 hs2B)
    (termLen_mono_of_vext hst14 hst21 hx14_21 hhs2B) (termLen_mono_of_vext hst15 hst21 (hx15_20.trans hx21) hy2B)
    (termLen_mono_of_vext hst16 hst21 ((((hx17.trans hx18').trans hx19').trans hx20).trans hx21) hhy2B)
    (by rw [hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14]; omega) l21 hdesc2
  revert hx20 hn20 hx15_20 hst21 hx21 hn21 hlhs2B hx14_21 hst22 hx22 hn22 hdesc2B

resume_proof fix_recursion_raw_headsP := by
  have hx14_22 := hx14_21.trans hx22
  have hx1_22 := hx1_14.trans hx14_22
  obtain ⟨hst23, hx23, hn23, hrhs2B, -⟩ := v_fix_go_rawP hst22 (hst.vworld_mono hW hx1_22)
    (termLen_mono_of_vext hst14 hst22 hx14_22 hgv2B) (termLen_mono_of_vext hst14 hst22 hx14_22 hk2B)
    (termLen_mono_of_vext hst15 hst22 ((hx15_20.trans hx21).trans hx22) hy2B) hdesc2B
    (by rw [hn22, hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14]; omega) l22 hrhs2
  have hx14_23 := hx14_22.trans hx23
  have hx1_23 := hx1_14.trans hx14_23
  have hx2_23 : VExt v2 v23 :=
    (((hx3.trans hx4).trans (hx48.trans hx9)).trans (((hx10.trans hx11).trans hx12).trans hx13')).trans (hx14.trans hx14_23)
  obtain ⟨G24, hst24, hx24, hn24⟩ := v_holds_rawP hst23
    (termLen_mono_of_vext' hst1 hst23 (hx2.trans hx2_23) (hrN.lt hst1))
    (termLen_mono_of_vext hst21 hst23 (hx22.trans hx23) hlhs2B) hrhs2B
    (fun pr hpr => by
      have h1 : pr = p0 ∨ pr = p1 ∨ pr = p2 ∨ pr = p3 ∨ pr = (py, sig0) ∨ pr = (phy, hy_ty) := by
        simpa [Array.to_slice, Array.make] using hpr
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact termLen_mono_of_vext hst14 hst23 hx14_23 (hctx2B _ (Layered.Check.array_index_mem hp0))
      · exact termLen_mono_of_vext hst14 hst23 hx14_23 (hctx2B _ (Layered.Check.array_index_mem hp1))
      · exact termLen_mono_of_vext hst14 hst23 hx14_23 (hctx2B _ (Layered.Check.array_index_mem hp2))
      · exact termLen_mono_of_vext hst14 hst23 hx14_23 (hctx2B _ (Layered.Check.array_index_mem hp3))
      · exact termLen_mono_of_vext' hst2 hst23 hx2_23 hsig0B
      · exact termLen_mono_of_vext hst19 hst23 (((hx20.trans hx21).trans hx22).trans hx23) hhyTy2B) l23 hh3
  have hx1_24 := hx1_23.trans hx24
  have hn24' : v24.next.val = v.next.val + 89 := by
    rw [hn24, hn23, hn22, hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14, hn13']
  -- Check 4 (20 holes -> 109)
  revert hx14_23 hx2_23 hst24 hx24 hx1_24 hn24'

resume_proof fix_recursion_raw_headsP := by
  obtain ⟨⟨⟨ctx3, a3⟩, v25⟩, _, hfc3, l25, hcall4⟩ := body_bind_legal l24 hcall4
  obtain ⟨k3, hk3I, hcall4⟩ := body_bind_lift_ok hcall4
  obtain ⟨s3', hs3I, hcall4⟩ := body_bind_lift_ok hcall4
  obtain ⟨hs3', hhs3I, hcall4⟩ := body_bind_lift_ok hcall4
  obtain ⟨⟨⟨py1, y1⟩, v26⟩, _, hh_y1, l26, hcall4⟩ := body_bind_legal l25 hcall4
  obtain ⟨⟨⟨phy1, hy1⟩, v27⟩, _, hh_hy1, l27, hcall4⟩ := body_bind_legal l26 hcall4
  obtain ⟨⟨my1, v28⟩, _, hmy1, l28, hcall4⟩ := body_bind_legal l27 hcall4
  obtain ⟨⟨ms1, v29⟩, _, hms1, l29, hcall4⟩ := body_bind_legal l28 hcall4
  revert hfc3 l25 hcall4 hk3I hs3I hs3' hhs3I hh_y1 l26 hh_hy1 l27 hmy1 l28 hms1 l29

resume_proof fix_recursion_raw_headsP := by
  obtain ⟨⟨hy_ty1, v30⟩, _, hlt3, l30, hcall4⟩ := body_bind_legal l29 hcall4
  obtain ⟨⟨prf1, v31⟩, _, hprf1, l31, hcall4⟩ := body_bind_legal l30 hcall4
  obtain ⟨⟨ty1, v32⟩, _, hty1, l32, hcall4⟩ := body_bind_legal l31 hcall4
  obtain ⟨q1, hq1, hcall4⟩ := body_bind_lift_ok hcall4
  obtain ⟨q2, hq2, hcall4⟩ := body_bind_lift_ok hcall4
  obtain ⟨q3, hq3, hcall4⟩ := body_bind_lift_ok hcall4
  obtain ⟨s5, hs5, hcall4⟩ := body_bind_lift_ok hcall4; simp only [lift] at hs5; cases Result.ok_injective hs5
  obtain ⟨⟨o4, v33⟩, _, hh4, l33, hcall5⟩ := body_bind_legal l32 hcall4
  rcases o4 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall5; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨_, _, _, k3', _, s3'', _, hs3'', _, _, _, _, hst25, hx25, hn25, _, ha3Eq, hctx3B, ha3B, -, -⟩ :=
    v_fix_context_rawP hst24 (hst.vworld_mono hW hx1_24) (by omega) l24 hfc3
  subst ha3Eq
  have hk3B : k3.val < Leap.Refinement.Terms.termLen v25.en.t.scope := ha3B k3 (by
    have h1 : k3' = k3 := (by simpa [Array.index_usize, Array.make] using hk3I)
    rw [← h1]; simp [Array.make])
  have hs3B : s3'.val < Leap.Refinement.Terms.termLen v25.en.t.scope := ha3B s3' (by
    have h1 : s3'' = s3' := (by simpa [Array.index_usize, Array.make] using hs3I)
    rw [← h1]; simp [Array.make])
  have hhs3B : hs3'.val < Leap.Refinement.Terms.termLen v25.en.t.scope := ha3B hs3' (by
    have h1 : hs3'' = hs3' := (by simpa [Array.index_usize, Array.make] using hhs3I)
    rw [← h1]; simp [Array.make])
  have hx1_25 := hx1_24.trans hx25
  revert hy_ty1 hlt3 l30 hprf1 l31 hty1 l32 hq1 hq2 hq3 hh4 l33 hcall5 hst25 hx25 hn25 hctx3B hk3B hs3B hhs3B
    hx1_25

resume_proof fix_recursion_raw_headsP := by
  obtain ⟨hst26, hx26, hn26, hy3B⟩ := v_hole_rawP hst25 (by rw [hn25]; omega) l25 hh_y1
  obtain ⟨hst27, hx27, hn27, hhy3B⟩ := v_hole_rawP hst26 (by rw [hn26, hn25]; omega) l26 hh_hy1
  have hx25_27 := hx26.trans hx27
  have hx1_27 := hx1_25.trans hx25_27
  obtain ⟨hst28, hx28, hn28, hmy3B, -⟩ := v_mu_rawP hst27 (hst.vworld_mono hW hx1_27)
    (termLen_mono_of_vext hst26 hst27 hx27 hy3B) (by rw [hn27, hn26, hn25]; omega) l27 hmy1
  have hx1_28 := hx1_27.trans hx28
  obtain ⟨hst29, hx29, hn29, hms3B, -⟩ := v_mu_rawP hst28 (hst.vworld_mono hW hx1_28)
    (termLen_mono_of_vext hst25 hst28 (hx25_27.trans hx28) hs3B) (by rw [hn28, hn27, hn26, hn25]; omega) l28 hms1
  obtain ⟨hst30, hx30, hn30, hhyTy3B, -, -⟩ := v_lt_rawP hst29 (termLen_mono_of_vext hst28 hst29 hx29 hmy3B) hms3B l29 hlt3
  have hx25_30 := ((hx25_27.trans hx28).trans hx29).trans hx30
  have hx1_30 := hx1_25.trans hx25_30
  obtain ⟨hst31, hx31, hn31, hprf1B, -⟩ := v_descent_rawP hst30 (hst.vworld_mono hW hx1_30)
    (termLen_mono_of_vext hst25 hst30 hx25_30 hk3B) (termLen_mono_of_vext hst25 hst30 hx25_30 hs3B)
    (termLen_mono_of_vext hst25 hst30 hx25_30 hhs3B) (termLen_mono_of_vext hst26 hst30 (((hx27.trans hx28).trans hx29).trans hx30) hy3B)
    (termLen_mono_of_vext hst27 hst30 ((hx28.trans hx29).trans hx30) hhy3B)
    (by rw [hn30, hn29, hn28, hn27, hn26, hn25]; omega) l30 hprf1
  revert hn26 hn27 hst28 hn28 hmy3B hx29 hn29 hst30 hx30 hn30 hhyTy3B hx25_30 hst31 hx31 hn31 hprf1B

resume_proof fix_recursion_raw_headsP := by
  obtain ⟨hst32, hx32, hn32, hty1B, -, -⟩ := v_lt_rawP hst31
    (termLen_mono_of_vext hst28 hst31 ((hx29.trans hx30).trans hx31) hmy3B)
    (termLen_mono_of_vext hst25 hst31 (hx25_30.trans hx31) hk3B) l31 hty1
  have hx25_32 := (hx25_30.trans hx31).trans hx32
  have hx1_32 := hx1_25.trans hx25_32
  have hx2_32 : VExt v2 v32 := (hx2_23.trans hx24).trans (hx25.trans hx25_32)
  obtain ⟨G33, hst33, hx33, hn33⟩ := v_typed_rawP hst32 hty1B (termLen_mono_of_vext hst31 hst32 hx32 hprf1B)
    (fun pr hpr => by
      have h1 : pr = q1 ∨ pr = q2 ∨ pr = q3 ∨ pr = (py1, sig0) ∨ pr = (phy1, hy_ty1) := by
        simpa [Array.to_slice, Array.make] using hpr
      rcases h1 with rfl | rfl | rfl | rfl | rfl
      · exact termLen_mono_of_vext hst25 hst32 hx25_32 (hctx3B _ (Layered.Check.array_index_mem hq1))
      · exact termLen_mono_of_vext hst25 hst32 hx25_32 (hctx3B _ (Layered.Check.array_index_mem hq2))
      · exact termLen_mono_of_vext hst25 hst32 hx25_32 (hctx3B _ (Layered.Check.array_index_mem hq3))
      · exact termLen_mono_of_vext' hst2 hst32 hx2_32 hsig0B
      · exact termLen_mono_of_vext hst30 hst32 (hx31.trans hx32) hhyTy3B) l32 hh4
  have hx1_33 := hx1_32.trans hx33
  have hn33' : v33.next.val = v.next.val + 109 := by
    rw [hn33, hn32, hn31, hn30, hn29, hn28, hn27, hn26, hn25, hn24']
  -- Check 5 (8 holes -> 117)
  revert hx25_32 hst33 hx33 hx1_33 hn33'

resume_proof fix_recursion_raw_headsP := by
  obtain ⟨⟨⟨pg4, gv4⟩, v34⟩, _, hh_g4, l34, hcall5⟩ := body_bind_legal l33 hcall5
  obtain ⟨⟨⟨pk4, k4⟩, v35⟩, _, hh_k4, l35, hcall5⟩ := body_bind_legal l34 hcall5
  obtain ⟨⟨⟨ps4, s4'⟩, v36⟩, _, hh_s4, l36, hcall5⟩ := body_bind_legal l35 hcall5
  obtain ⟨⟨⟨ph4, h4⟩, v37⟩, _, hh_h4, l37, hcall5⟩ := body_bind_legal l36 hcall5
  obtain ⟨⟨ms4, v38⟩, _, hms4, l38, hcall5⟩ := body_bind_legal l37 hcall5
  obtain ⟨⟨h_ty4, v39⟩, _, hlt4, l39, hcall5⟩ := body_bind_legal l38 hcall5
  obtain ⟨⟨e4, v40⟩, _, hgo4, l40, hcall5⟩ := body_bind_legal l39 hcall5
  obtain ⟨s6, hs6, hcall5⟩ := body_bind_lift_ok hcall5; simp only [lift] at hs6; cases Result.ok_injective hs6
  obtain ⟨⟨o5, v41⟩, _, hh5, _, hcall5⟩ := body_bind_legal l40 hcall5
  rcases o5 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall5; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall5; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  revert hh_g4 l34 hh_k4 l35 hh_s4 l36 hh_h4 l37 hms4 l38 h_ty4 hlt4 l39 hgo4 l40 hh5

resume_proof fix_recursion_raw_headsP := by
  obtain ⟨hst34, hx34, hn34, hgv4B⟩ := v_hole_rawP hst33 (by omega) l33 hh_g4
  obtain ⟨hst35, hx35, hn35, hk4B⟩ := v_hole_rawP hst34 (by rw [hn34]; omega) l34 hh_k4
  obtain ⟨hst36, hx36, hn36, hs4B⟩ := v_hole_rawP hst35 (by rw [hn35, hn34]; omega) l35 hh_s4
  obtain ⟨hst37, hx37, hn37, hh4B⟩ := v_hole_rawP hst36 (by rw [hn36, hn35, hn34]; omega) l36 hh_h4
  revert hst34 hx34 hn34 hgv4B hst35 hx35 hn35 hk4B hst36 hx36 hn36 hs4B hst37 hx37 hn37 hh4B

finish_proof fix_recursion_raw_headsP := by
  have hx33_37 := ((hx34.trans hx35).trans hx36).trans hx37
  have hx1_37 := hx1_33.trans hx33_37
  obtain ⟨hst38, hx38, hn38, hms4B, -⟩ := v_mu_rawP hst37 (hst.vworld_mono hW hx1_37)
    (termLen_mono_of_vext hst36 hst37 hx37 hs4B) (by rw [hn37, hn36, hn35, hn34]; omega) l37 hms4
  obtain ⟨hst39, hx39, hn39, hty4B, -, -⟩ := v_lt_rawP hst38 hms4B
    (termLen_mono_of_vext hst35 hst38 ((hx36.trans hx37).trans hx38) hk4B) l38 hlt4
  have hx1_39 := (hx1_37.trans hx38).trans hx39
  obtain ⟨hst40, hx40, hn40, he4B, -⟩ := v_fix_go_rawP hst39 (hst.vworld_mono hW hx1_39)
    (termLen_mono_of_vext hst34 hst39 ((((hx35.trans hx36).trans hx37).trans hx38).trans hx39) hgv4B)
    (termLen_mono_of_vext hst35 hst39 (((hx36.trans hx37).trans hx38).trans hx39) hk4B)
    (termLen_mono_of_vext hst36 hst39 ((hx37.trans hx38).trans hx39) hs4B)
    (termLen_mono_of_vext hst37 hst39 (hx38.trans hx39) hh4B)
    (by rw [hn39, hn38, hn37, hn36, hn35, hn34]; omega) l39 hgo4
  have hx33_40 := ((hx33_37.trans hx38).trans hx39).trans hx40
  have hx3_40 : VExt v3 v40 :=
    ((((hx4.trans (hx48.trans hx9)).trans (((hx10.trans hx11).trans hx12).trans hx13')).trans
      ((hx14.trans hx14_23).trans hx24)).trans ((hx25.trans hx25_32).trans hx33)).trans hx33_40
  have hN40 := termLen_mono_of_vext' hst1 hst40 ((hx2.trans hx3).trans hx3_40) (hrN.lt hst1)
  obtain ⟨G41, hst41, hx41, hn41⟩ := v_typed_rawP hst40 hN40 he4B (fun pr hpr => by
    have h1 : pr = (pg4, fty0) ∨ pr = (pk4, nat) ∨ pr = (ps4, sig0) ∨ pr = (ph4, h_ty4) := by
      simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl | rfl | rfl
    · exact termLen_mono_of_vext' hst3 hst40 hx3_40 hfty0B
    · exact hN40
    · exact termLen_mono_of_vext' hst2 hst40 (hx3.trans hx3_40) hsig0B
    · exact termLen_mono_of_vext hst39 hst40 hx40 hty4B) l40 hh5
  exact ⟨G41, sigH, casH, goH, descH, hst41, (hx1_39.trans hx40).trans hx41,
    by rw [hn41, hn40, hn39, hn38, hn37, hn36, hn35, hn34, hn33'],
    hsigH, hcasH, hgoH, hdescH⟩

/- Raw pass through `fix_measure_schemas`: advances `VState`/`VExt`/`next` (13 holes) and extracts
`DenotesHead` for `x.mk`@2 (Check 1) and `x.eager`@0, `x.beq`@0, `x.eq`@1, `x.dec_eq_bool`@0 (Check 4). -/
start_proof fix_measure_raw_headsP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {f : native.Fuel} {x : native.Fix}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfMk : CFootprint (maskedNatFree v S_drop) g K₀ x.mk) (hkMk : S_drop x.mk = false)
    (hfEag : CFootprint (maskedNatFree v S_drop) g K₀ x.eager) (hkEag : S_drop x.eager = false)
    (hfBeq : CFootprint (maskedNatFree v S_drop) g K₀ x.beq) (hkBeq : S_drop x.beq = false)
    (hfEq : CFootprint (maskedNatFree v S_drop) g K₀ x.eq) (hkEq : S_drop x.eq = false)
    (hfDeb : CFootprint (maskedNatFree v S_drop) g K₀ x.dec_eq_bool) (hkDeb : S_drop x.dec_eq_bool = false)
    (hnext : v.next.val + 13 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_measure_schemas v l f x).eval
      (Twin.Body.Kernel.native.Verifier.fix_measure_schemas v l f x).entry q = .ok ((some (), w), rest)) :
    ∃ G' mkH eagH beqH eqH debH,
      VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 13 ∧
      DenotesHead L x.mk 2 mkH ∧ DenotesHead L x.eager 0 eagH ∧
      DenotesHead L x.beq 0 beqH ∧ DenotesHead L x.eq 1 eqH ∧
      DenotesHead L x.dec_eq_bool 0 debH := by
  rw [Twin.Body.Kernel.native.Verifier.fix_measure_schemas.eq_body] at hcall
  -- Check 1 (2 holes): pair x m n : sig
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨prop, v2⟩, _, hprop, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨sig, v3⟩, _, hsig, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pm, m⟩, v4⟩, _, hh1, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨⟨pn, n⟩, v5⟩, _, hh2, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨e, v6⟩, _, hpair1, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o1, v7⟩, _, hty1, l7, hcall⟩ := body_bind_legal l6 hcall
  rcases o1 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrP⟩ := v_propP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hprop
  obtain ⟨hst3, hx3, hn3, hsigB, -⟩ := v_sig_rawP hst2 (hst.vworld_mono hW (hx1.trans hx2)) l2 hsig
  obtain ⟨hst4, hx4, hn4, hmB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) l3 hh1
  obtain ⟨hst5, hx5, hn5, hnB⟩ := v_hole_rawP hst4 (by rw [hn4, hn3, hn2, hn1]; omega) l4 hh2
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨hst6, hx6, hn6, heB, hscMk, -⟩ := v_pair_rawP hst5 (hst.vworld_mono hW hx15)
    (termLen_mono_of_vext hst4 hst5 hx5 hmB) hnB l5 hpair1
  have hx16 := hx15.trans hx6
  have hN6 := termLen_mono_of_vext hst1 hst6 ((((hx2.trans hx3).trans hx4).trans hx5).trans hx6) (hrN.lt hst1)
  have hsig6 := termLen_mono_of_vext hst3 hst6 ((hx4.trans hx5).trans hx6) hsigB
  have hctx6 : ∀ p0 ∈ (Array.make 2#usize ([(pm, nat), (pn, nat)])).to_slice.val,
      p0.2.val < Leap.Refinement.Terms.termLen v6.en.t.scope := fun p0 hp0 => by
    have h1 : p0 = (pm, nat) ∨ p0 = (pn, nat) := by simpa [Array.to_slice, Array.make] using hp0
    rcases h1 with rfl | rfl <;> exact hN6
  obtain ⟨mkH, hmkH⟩ := typed_const_arityP hst6 (hst.vworld_mono hW hx16) (cfootprint_of_vext hfMk hx16) hkMk
    hsig6 heB hctx6 (.inr (.inl hscMk)) l6 hty1
  obtain ⟨G7, hst7, hx7, hn7⟩ := v_typed_rawP hst6 hsig6 heB hctx6 l6 hty1
  have hx17 := hx16.trans hx7
  have hn7' : v7.next.val = v.next.val + 2 := by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2 (4 holes -> 6)
  obtain ⟨⟨⟨ps, s1⟩, v8⟩, _, hh3, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨⟨pk, k⟩, v9⟩, _, hh4, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨ms, v10⟩, _, hmu1, l10, hcall⟩ := body_bind_legal l9 hcall
  revert hfEag hkEag hfBeq hkBeq hfEq hkEq hfDeb hkDeb hcall l7 hst1 hrN hst2 hx2 hrP hst3 hx3 hsigB hx4 hx5
    hx6 mkH hmkH hst7 hx7 hx17 hn7' hh3 l8 hh4 l9 hmu1 l10

resume_proof fix_measure_raw_headsP := by
  obtain ⟨⟨e1, v11⟩, _, hlt1, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o2, v12⟩, _, hty2, l12, hcall⟩ := body_bind_legal l11 hcall
  rcases o2 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst8, hx8, hn8, hs1B⟩ := v_hole_rawP hst7 (by omega) l7 hh3
  obtain ⟨hst9, hx9, hn9, hkB⟩ := v_hole_rawP hst8 (by rw [hn8]; omega) l8 hh4
  have hx19 := (hx17.trans hx8).trans hx9
  obtain ⟨hst10, hx10, hn10, hmsB, -⟩ := v_mu_rawP hst9 (hst.vworld_mono hW hx19)
    (termLen_mono_of_vext hst8 hst9 hx9 hs1B) (by rw [hn9, hn8]; omega) l9 hmu1
  obtain ⟨hst11, hx11, hn11, he1B, -, -⟩ := v_lt_rawP hst10 hmsB (termLen_mono_of_vext hst9 hst10 hx10 hkB) l10 hlt1
  have hx7_11 := ((hx8.trans hx9).trans hx10).trans hx11
  have hx3_11 : VExt v3 v11 := (((hx4.trans hx5).trans hx6).trans hx7).trans hx7_11
  have hN11 := termLen_mono_of_vext' hst1 hst11 ((hx2.trans hx3).trans hx3_11) (hrN.lt hst1)
  have hP11 := termLen_mono_of_vext' hst2 hst11 (hx3.trans hx3_11) (hrP.lt hst2)
  obtain ⟨G12, hst12, hx12, hn12⟩ := v_typed_rawP hst11 hP11 he1B (fun pr hpr => by
    have h1 : pr = (ps, sig) ∨ pr = (pk, nat) := by simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl
    · exact termLen_mono_of_vext' hst3 hst11 hx3_11 hsigB
    · exact hN11) l11 hty2
  have hx1_12 := (hx19.trans (hx10.trans hx11)).trans hx12
  have hn12' : v12.next.val = v.next.val + 6 := by rw [hn12, hn11, hn10, hn9, hn8, hn7']
  -- Check 3 (5 holes -> 11)
  obtain ⟨⟨⟨pm1, m1⟩, v13⟩, _, hh5, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨⟨pn1, n1⟩, v14⟩, _, hh6, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨⟨⟨pk1, k1⟩, v15⟩, _, hh7, l15, hcall⟩ := body_bind_legal l14 hcall
  obtain ⟨⟨mn, v16⟩, _, hpair2, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨mmn, v17⟩, _, hmu2, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨⟨lhs, v18⟩, _, hlt2, l18, hcall⟩ := body_bind_legal l17 hcall
  obtain ⟨⟨rhs, v19⟩, _, hlt3, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨s3, hs3, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨o3, v20⟩, _, hh3', l20, hcall⟩ := body_bind_legal l19 hcall
  rcases o3 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst13, hx13, hn13, hm1B⟩ := v_hole_rawP hst12 (by omega) l12 hh5
  obtain ⟨hst14, hx14, hn14, hn1B⟩ := v_hole_rawP hst13 (by rw [hn13]; omega) l13 hh6
  obtain ⟨hst15, hx15', hn15, hk1B⟩ := v_hole_rawP hst14 (by rw [hn14, hn13]; omega) l14 hh7
  revert hcall hx3_11 hx12 hx1_12 hn12' l15 hpair2 l16 hmu2 l17 hlt2 l18 hlt3 l19 hh3' l20 hst13 hx13 hn13
    hm1B hst14 hx14 hn14 hn1B hst15 hx15' hn15 hk1B

resume_proof fix_measure_raw_headsP := by
  have hx12_15 := (hx13.trans hx14).trans hx15'
  have hx1_15 := hx1_12.trans hx12_15
  obtain ⟨hst16, hx16', hn16, hmnB, -⟩ := v_pair_rawP hst15 (hst.vworld_mono hW hx1_15)
    (termLen_mono_of_vext hst13 hst15 (hx14.trans hx15') hm1B) (termLen_mono_of_vext hst14 hst15 hx15' hn1B) l15 hpair2
  have hx1_16 := hx1_15.trans hx16'
  obtain ⟨hst17, hx17', hn17, hmmnB, -⟩ := v_mu_rawP hst16 (hst.vworld_mono hW hx1_16) hmnB
    (by rw [hn16, hn15, hn14, hn13]; omega) l16 hmu2
  obtain ⟨hst18, hx18, hn18, hlhsB, -, -⟩ := v_lt_rawP hst17 hmmnB
    (termLen_mono_of_vext hst15 hst17 (hx16'.trans hx17') hk1B) l17 hlt2
  obtain ⟨hst19, hx19', hn19, hrhsB, -, -⟩ := v_lt_rawP hst18
    (termLen_mono_of_vext hst13 hst18 ((((hx14.trans hx15').trans hx16').trans hx17').trans hx18) hm1B)
    (termLen_mono_of_vext hst15 hst18 ((hx16'.trans hx17').trans hx18) hk1B) l18 hlt3
  have hx12_19 := (((hx12_15.trans hx16').trans hx17').trans hx18).trans hx19'
  have hx2_19 : VExt v2 v19 := ((hx3.trans hx3_11).trans hx12).trans hx12_19
  have hN19 := termLen_mono_of_vext' hst1 hst19 (hx2.trans hx2_19) (hrN.lt hst1)
  have hP19 := termLen_mono_of_vext' hst2 hst19 hx2_19 (hrP.lt hst2)
  obtain ⟨G20, hst20, hx20, hn20⟩ := v_holds_rawP hst19 hP19 (termLen_mono_of_vext hst18 hst19 hx19' hlhsB) hrhsB
    (fun pr hpr => by
      have h1 : pr = (pm1, nat) ∨ pr = (pn1, nat) ∨ pr = (pk1, nat) := by simpa [Array.to_slice, Array.make] using hpr
      rcases h1 with rfl | rfl | rfl <;> exact hN19) l19 hh3'
  have hx1_20 := (hx1_12.trans hx12_19).trans hx20
  have hn20' : v20.next.val = v.next.val + 11 := by
    rw [hn20, hn19, hn18, hn17, hn16, hn15, hn14, hn13, hn12']
  -- Check 4 (1 hole -> 12): extracts eager@0, beq@0, eq@1, dec_eq_bool@0
  obtain ⟨⟨⟨pv, vv0⟩, v21⟩, _, hh8, l21, hcall⟩ := body_bind_legal l20 hcall
  obtain ⟨⟨lhs1, v22⟩, _, heag1, l22, hcall⟩ := body_bind_legal l21 hcall
  obtain ⟨⟨vv, v23⟩, _, hbeq, l23, hcall⟩ := body_bind_legal l22 hcall
  obtain ⟨⟨o4, v24⟩, _, hift, l24, hcall⟩ := body_bind_legal l23 hcall
  rcases o4 with _ | rhs1
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨s4, hs4, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨o5, v25⟩, _, hh4', l25, hcall⟩ := body_bind_legal l24 hcall
  rcases o5 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst21, hx21, hn21, hvv0B⟩ := v_hole_rawP hst20 (by omega) l20 hh8
  obtain ⟨hst22, hx22, hn22, hlhs1B, hscEag⟩ := v_eager_rawP hst21 hvv0B l21 heag1
  obtain ⟨hst23, hx23, hn23, hvvB, hscBeq, -⟩ := v_app2_rawP hst22
    (termLen_mono_of_vext hst21 hst22 hx22 hvv0B) (termLen_mono_of_vext hst21 hst22 hx22 hvv0B) l22 hbeq
  revert hx2_19 hx20 hx1_20 hn20' hcall l23 hift l24 hh4' l25 hst21 hx21 hn21 hvv0B hst22 hx22 hn22 hlhs1B
    hscEag hst23 hx23 hn23 hvvB hscBeq

finish_proof fix_measure_raw_headsP := by
  obtain ⟨hst24, hx24, hn24, hrhs1B, hscEq, hscDeb, hpropBeq⟩ := v_if_true_rawP hst23 hvvB
    (termLen_mono_of_vext hst21 hst23 (hx22.trans hx23) hvv0B)
    (termLen_mono_of_vext hst21 hst23 (hx22.trans hx23) hvv0B) l23 hift
  have hx20_24 := ((hx21.trans hx22).trans hx23).trans hx24
  have hx1_24 := hx1_20.trans hx20_24
  have hN24 := termLen_mono_of_vext' hst1 hst24 (((hx2.trans hx2_19).trans hx20).trans hx20_24) (hrN.lt hst1)
  have hlhs1_24 := termLen_mono_of_vext hst22 hst24 (hx23.trans hx24) hlhs1B
  have hctx24 : ∀ p0 ∈ (Array.make 1#usize ([(pv, nat)])).to_slice.val,
      p0.2.val < Leap.Refinement.Terms.termLen v24.en.t.scope := fun p0 hp0 => by
    have h1 : p0 = (pv, nat) := by simpa [Array.to_slice, Array.make] using hp0
    subst h1; exact hN24
  have hW24 := hst.vworld_mono hW hx1_24
  obtain ⟨eagH, heagH⟩ := holds_const_arityP hst24 hW24 (cfootprint_of_vext hfEag hx1_24) hkEag hN24 hlhs1_24 hrhs1B hctx24
    (.inr (.inl (schemaConstArity_mono (fun j z hz => (hx23.trans hx24).cells j.val z hz) hscEag))) l24 hh4'
  obtain ⟨beqH, hbeqH⟩ := holds_const_arityP hst24 hW24 (cfootprint_of_vext hfBeq hx1_24) hkBeq hN24 hlhs1_24 hrhs1B hctx24
    (.inr (.inr (.inl (hpropBeq _ 0 (.inl hscBeq))))) l24 hh4'
  obtain ⟨eqH, heqH⟩ := holds_const_arityP hst24 hW24 (cfootprint_of_vext hfEq hx1_24) hkEq hN24 hlhs1_24 hrhs1B hctx24
    (.inr (.inr (.inl hscEq))) l24 hh4'
  obtain ⟨debH, hdebH⟩ := holds_const_arityP hst24 hW24 (cfootprint_of_vext hfDeb hx1_24) hkDeb hN24 hlhs1_24 hrhs1B hctx24
    (.inr (.inr (.inl hscDeb))) l24 hh4'
  obtain ⟨G25, hst25, hx25, hn25⟩ := v_holds_rawP hst24 hN24 hlhs1_24 hrhs1B hctx24 l24 hh4'
  have hx1_25 := hx1_24.trans hx25
  have hn25' : v25.next.val = v.next.val + 12 := by rw [hn25, hn24, hn23, hn22, hn21, hn20']
  -- Check 5 (1 hole -> 13)
  obtain ⟨⟨⟨pv1, v1'⟩, v26⟩, _, hh9, l26, hcall⟩ := body_bind_legal l25 hcall
  obtain ⟨⟨e2, v27⟩, _, heag2, l27, hcall⟩ := body_bind_legal l26 hcall
  obtain ⟨s5, hs5, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs5; cases Result.ok_injective hs5
  obtain ⟨⟨o6, v28⟩, _, hty5, _, hcall⟩ := body_bind_legal l27 hcall
  rcases o6 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hst26, hx26, hn26, hv1'B⟩ := v_hole_rawP hst25 (by omega) l25 hh9
  obtain ⟨hst27, hx27, hn27, he2B, -⟩ := v_eager_rawP hst26 hv1'B l26 heag2
  have hN27 := termLen_mono_of_vext' hst1 hst27 (((((hx2.trans hx2_19).trans hx20).trans (hx20_24.trans hx25)).trans hx26).trans hx27) (hrN.lt hst1)
  obtain ⟨G28, hst28, hx28, hn28⟩ := v_typed_rawP hst27 hN27 he2B (fun pr hpr => by
    have h1 : pr = (pv1, nat) := by simpa [Array.to_slice, Array.make] using hpr
    subst h1; exact hN27) l27 hty5
  exact ⟨G28, mkH, eagH, beqH, eqH, debH, hst28, ((hx1_25.trans hx26).trans hx27).trans hx28,
    by rw [hn28, hn27, hn26, hn25'], hmkH, heagH, hbeqH, heqH, hdebH⟩

/- Raw pass through `fix_logic_schemas`: advances `VState`/`VExt`/`next` (16 holes). -/
start_proof fix_logic_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {x : native.Fix} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hnext : v.next.val + 16 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_logic_schemas v l x).eval
      (Twin.Body.Kernel.native.Verifier.fix_logic_schemas v l x).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 16 := by
  rw [Twin.Body.Kernel.native.Verifier.fix_logic_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨prop, v2⟩, _, hprop, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨ob, _, hcall⟩ := body_bind_lift_ok hcall
  rcases ob with _ | bty
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨b, v3⟩, _, hb, l3, hcall⟩ := body_bind_legal l2 hcall
  -- Check 1 (4 holes)
  obtain ⟨⟨⟨pp, p⟩, v4⟩, _, hh1, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨⟨pd, d⟩, v5⟩, _, hh2, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨⟨pa, a⟩, v6⟩, _, hh3, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨⟨pb, bb⟩, v7⟩, _, hh4, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨dp, v8⟩, _, hdp, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨e, v9⟩, _, hcd, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o1, v10⟩, _, hty1, l10, hcall⟩ := body_bind_legal l9 hcall
  rcases o1 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrP⟩ := v_propP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hprop
  obtain ⟨hst3, hx3, hn3, hbB, -⟩ := v_c_rawP hst2 l2 hb
  obtain ⟨hst4, hx4, hn4, hpB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) l3 hh1
  obtain ⟨hst5, hx5, hn5, hdB⟩ := v_hole_rawP hst4 (by rw [hn4, hn3, hn2, hn1]; omega) l4 hh2
  obtain ⟨hst6, hx6, hn6, haB⟩ := v_hole_rawP hst5 (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hh3
  obtain ⟨hst7, hx7, hn7, hbbB⟩ := v_hole_rawP hst6 (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hh4
  have hx47 := (hx5.trans hx6).trans hx7
  obtain ⟨hst8, hx8, hn8, hdpB⟩ := v_decidable_rawP hst7 (termLen_mono_of_vext hst4 hst7 hx47 hpB) l7 hdp
  obtain ⟨hst9, hx9, hn9, heB, -⟩ := v_cdite_rawP hst8
    (termLen_mono_of_vext hst4 hst8 (hx47.trans hx8) hpB)
    (termLen_mono_of_vext hst5 hst8 ((hx6.trans hx7).trans hx8) hdB)
    (termLen_mono_of_vext hst6 hst8 (hx7.trans hx8) haB)
    (termLen_mono_of_vext hst7 hst8 hx8 hbbB) l8 hcd
  have hx39 := ((((hx4.trans hx5).trans hx6).trans hx7).trans hx8).trans hx9
  have hN9 := termLen_mono_of_vext hst1 hst9 ((hx2.trans hx3).trans hx39) (hrN.lt hst1)
  have hP9 := termLen_mono_of_vext hst2 hst9 (hx3.trans hx39) (hrP.lt hst2)
  obtain ⟨G10, hst10, hx10, hn10⟩ := v_typed_rawP hst9 hN9 heB (fun pr hpr => by
    have h1 : pr = (pp, prop) ∨ pr = (pd, dp) ∨ pr = (pa, nat) ∨ pr = (pb, nat) := by simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl | rfl | rfl
    · exact hP9
    · exact termLen_mono_of_vext hst8 hst9 hx9 hdpB
    · exact hN9
    · exact hN9) l9 hty1
  revert hcall l10 hst1 hx1 hn1 hrN hst2 hx2 hn2 hrP hst3 hx3 hn3 hbB hn4 hn5 hn6 hn7 hn8 hn9 hx39 hst10 hx10
    hn10

resume_proof fix_logic_rawP := by
  have hx3_10 := hx39.trans hx10
  have hn10' : v10.next.val = v.next.val + 4 := by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2 (2 holes -> 6)
  obtain ⟨⟨⟨pp1, p1⟩, v11⟩, _, hh5, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨⟨⟨pa1, a1⟩, v12⟩, _, hh6, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨⟨e1, v13⟩, _, hk1, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨ty, v14⟩, _, harr, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o2, v15⟩, _, hty2, l15, hcall⟩ := body_bind_legal l14 hcall
  rcases o2 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  dsimp only at hh5 hh6 hk1 harr hty2
  obtain ⟨hst11, hx11, hn11, hp1B⟩ := v_hole_rawP hst10 (by omega) l10 hh5
  obtain ⟨hst12, hx12, hn12, ha1B⟩ := v_hole_rawP hst11 (by rw [hn11]; omega) l11 hh6
  obtain ⟨hst13, hx13, hn13, he1B, -⟩ := v_konst_rawP hst12 (termLen_mono_of_vext hst11 hst12 hx12 hp1B) ha1B l12 hk1
  have hx3_13 := hx3_10.trans ((hx11.trans hx12).trans hx13)
  have hN13 := termLen_mono_of_vext' hst1 hst13 ((hx2.trans hx3).trans hx3_13) (hrN.lt hst1)
  obtain ⟨hst14, hx14, hn14, htyB, -⟩ := v_arrow_rawP hst13
    (termLen_mono_of_vext hst11 hst13 (hx12.trans hx13) hp1B) hN13 l13 harr
  have hx3_14 := hx3_13.trans hx14
  have hN14 := termLen_mono_of_vext hst13 hst14 hx14 hN13
  have hP14 := termLen_mono_of_vext' hst2 hst14 (hx3.trans hx3_14) (hrP.lt hst2)
  obtain ⟨G15, hst15, hx15, hn15⟩ := v_typed_rawP hst14 htyB (termLen_mono_of_vext hst13 hst14 hx14 he1B)
    (fun pr hpr => by
      have h1 : pr = (pp1, prop) ∨ pr = (pa1, nat) := by simpa [Array.to_slice, Array.make] using hpr
      rcases h1 with rfl | rfl; exact hP14; exact hN14) l14 hty2
  have hx3_15 := hx3_14.trans hx15
  have hn15' : v15.next.val = v.next.val + 6 := by rw [hn15, hn14, hn13, hn12, hn11, hn10']
  -- Check 3 (3 holes -> 9)
  obtain ⟨⟨⟨pp2, p2⟩, v16⟩, _, hh7, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨⟨pa2, a2⟩, v17⟩, _, hh8, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨⟨⟨ph, h⟩, v18⟩, _, hh9, l18, hcall⟩ := body_bind_legal l17 hcall
  obtain ⟨⟨k, v19⟩, _, hk2, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨lhs, v20⟩, _, happ, l20, hcall⟩ := body_bind_legal l19 hcall
  obtain ⟨s3, hs3, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨o3, v21⟩, _, hh3', l21, hcall⟩ := body_bind_legal l20 hcall
  revert hcall l15 hst15 hx3_15 hn15' hh7 l16 hh8 l17 h hh9 l18 hk2 l19 happ l20 hh3' l21

resume_proof fix_logic_rawP := by
  rcases o3 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst16, hx16, hn16, hp2B⟩ := v_hole_rawP hst15 (by omega) l15 hh7
  obtain ⟨hst17, hx17, hn17, ha2B⟩ := v_hole_rawP hst16 (by rw [hn16]; omega) l16 hh8
  obtain ⟨hst18, hx18, hn18, hhB⟩ := v_hole_rawP hst17 (by rw [hn17, hn16]; omega) l17 hh9
  obtain ⟨hst19, hx19, hn19, hkB, -⟩ := v_konst_rawP hst18
    (termLen_mono_of_vext hst16 hst18 (hx17.trans hx18) hp2B) (termLen_mono_of_vext hst17 hst18 hx18 ha2B) l18 hk2
  obtain ⟨hst20, hx20, hn20, hlhsB, -⟩ := v_app_rawP hst19 hkB (fun z hz => by
    have h1 : z = h := by simpa [Array.to_slice, Array.make] using hz
    subst h1; exact termLen_mono_of_vext hst18 hst19 hx19 hhB) l19 happ
  have hx3_20 := hx3_15.trans ((((hx16.trans hx17).trans hx18).trans hx19).trans hx20)
  have hN20 := termLen_mono_of_vext' hst1 hst20 ((hx2.trans hx3).trans hx3_20) (hrN.lt hst1)
  have hP20 := termLen_mono_of_vext' hst2 hst20 (hx3.trans hx3_20) (hrP.lt hst2)
  obtain ⟨G21, hst21, hx21, hn21⟩ := v_holds_rawP hst20 hN20 hlhsB
    (termLen_mono_of_vext hst17 hst20 ((hx18.trans hx19).trans hx20) ha2B) (fun pr hpr => by
      have h1 : pr = (pp2, prop) ∨ pr = (pa2, nat) ∨ pr = (ph, p2) := by simpa [Array.to_slice, Array.make] using hpr
      rcases h1 with rfl | rfl | rfl
      · exact hP20
      · exact hN20
      · exact termLen_mono_of_vext hst16 hst20 (((hx17.trans hx18).trans hx19).trans hx20) hp2B) l20 hh3'
  have hx3_21 := hx3_20.trans hx21
  have hn21' : v21.next.val = v.next.val + 9 := by rw [hn21, hn20, hn19, hn18, hn17, hn16, hn15']
  -- Check 4 (1 hole -> 10)
  obtain ⟨⟨⟨pp3, p3⟩, v22⟩, _, hh10, l22, hcall⟩ := body_bind_legal l21 hcall
  obtain ⟨⟨e2, v23⟩, _, hnot, l23, hcall⟩ := body_bind_legal l22 hcall
  obtain ⟨s4, hs4, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨o4, v24⟩, _, hty4, l24, hcall⟩ := body_bind_legal l23 hcall
  rcases o4 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst22, hx22, hn22, hp3B⟩ := v_hole_rawP hst21 (by omega) l21 hh10
  obtain ⟨hst23, hx23, hn23, he2B⟩ := v_not_rawP hst22 hp3B l22 hnot
  have hx3_23 := hx3_21.trans (hx22.trans hx23)
  have hP23 := termLen_mono_of_vext' hst2 hst23 (hx3.trans hx3_23) (hrP.lt hst2)
  obtain ⟨G24, hst24, hx24, hn24⟩ := v_typed_rawP hst23 hP23 he2B (fun pr hpr => by
    have h1 : pr = (pp3, prop) := by simpa [Array.to_slice, Array.make] using hpr
    subst h1; exact hP23) l23 hty4
  have hx3_24 := hx3_23.trans hx24
  revert hn21' hcall l24 hn22 hn23 hst24 hn24 hx3_24

resume_proof fix_logic_rawP := by
  have hn24' : v24.next.val = v.next.val + 10 := by rw [hn24, hn23, hn22, hn21']
  -- Check 5 (2 holes -> 12)
  obtain ⟨⟨⟨pa3, a3⟩, v25⟩, _, hh11, l25, hcall⟩ := body_bind_legal l24 hcall
  obtain ⟨⟨⟨pb1, bb1⟩, v26⟩, _, hh12, l26, hcall⟩ := body_bind_legal l25 hcall
  obtain ⟨⟨e3, v27⟩, _, heqn, l27, hcall⟩ := body_bind_legal l26 hcall
  obtain ⟨s5, hs5, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs5; cases Result.ok_injective hs5
  obtain ⟨⟨o5, v28⟩, _, hty5, l28, hcall⟩ := body_bind_legal l27 hcall
  rcases o5 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst25, hx25, hn25, ha3B⟩ := v_hole_rawP hst24 (by omega) l24 hh11
  obtain ⟨hst26, hx26, hn26, hbb1B⟩ := v_hole_rawP hst25 (by rw [hn25]; omega) l25 hh12
  obtain ⟨hst27, hx27, hn27, he3B⟩ := v_eq_nat_rawP hst26 (termLen_mono_of_vext hst25 hst26 hx26 ha3B) hbb1B l26 heqn
  have hx3_27 := hx3_24.trans ((hx25.trans hx26).trans hx27)
  have hN27 := termLen_mono_of_vext' hst1 hst27 ((hx2.trans hx3).trans hx3_27) (hrN.lt hst1)
  have hP27 := termLen_mono_of_vext' hst2 hst27 (hx3.trans hx3_27) (hrP.lt hst2)
  obtain ⟨G28, hst28, hx28, hn28⟩ := v_typed_rawP hst27 hP27 he3B (fun pr hpr => by
    have h1 : pr = (pa3, nat) ∨ pr = (pb1, nat) := by simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl <;> exact hN27) l27 hty5
  have hx3_28 := hx3_27.trans hx28
  have hn28' : v28.next.val = v.next.val + 12 := by rw [hn28, hn27, hn26, hn25, hn24']
  -- Check 6 (2 holes -> 14)
  obtain ⟨⟨⟨pa4, a4⟩, v29⟩, _, hh13, l29, hcall⟩ := body_bind_legal l28 hcall
  obtain ⟨⟨⟨pb2, bb2⟩, v30⟩, _, hh14, l30, hcall⟩ := body_bind_legal l29 hcall
  obtain ⟨⟨e4, v31⟩, _, heqb, l31, hcall⟩ := body_bind_legal l30 hcall
  obtain ⟨s6, hs6, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs6; cases Result.ok_injective hs6
  obtain ⟨⟨o6, v32⟩, _, hty6, l32, hcall⟩ := body_bind_legal l31 hcall
  rcases o6 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst29, hx29, hn29, ha4B⟩ := v_hole_rawP hst28 (by omega) l28 hh13
  obtain ⟨hst30, hx30, hn30, hbb2B⟩ := v_hole_rawP hst29 (by rw [hn29]; omega) l29 hh14
  have hb30 := termLen_mono_of_vext' hst3 hst30 (hx3_28.trans (hx29.trans hx30)) hbB
  obtain ⟨hst31, hx31, hn31, he4B, -, -⟩ := v_eq_rawP hst30 hb30 (termLen_mono_of_vext hst29 hst30 hx30 ha4B) hbb2B l30 heqb
  have hx3_31 := hx3_28.trans ((hx29.trans hx30).trans hx31)
  have hP31 := termLen_mono_of_vext' hst2 hst31 (hx3.trans hx3_31) (hrP.lt hst2)
  have hb31 := termLen_mono_of_vext hst30 hst31 hx31 hb30
  obtain ⟨G32, hst32, hx32, hn32⟩ := v_typed_rawP hst31 hP31 he4B (fun pr hpr => by
    have h1 : pr = (pa4, b) ∨ pr = (pb2, b) := by simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl <;> exact hb31) l31 hty6
  revert hcall hn28' l32 hn29 hn30 hn31 hx3_31 hst32 hx32 hn32

resume_proof fix_logic_rawP := by
  have hx3_32 := hx3_31.trans hx32
  have hn32' : v32.next.val = v.next.val + 14 := by rw [hn32, hn31, hn30, hn29, hn28']
  -- Check 7 (2 holes -> 16)
  obtain ⟨⟨⟨pa5, a5⟩, v33⟩, _, hh15, l33, hcall⟩ := body_bind_legal l32 hcall
  obtain ⟨⟨⟨pb3, bb3⟩, v34⟩, _, hh16, l34, hcall⟩ := body_bind_legal l33 hcall
  obtain ⟨⟨e5, v35⟩, _, hdeb, l35, hcall⟩ := body_bind_legal l34 hcall
  obtain ⟨⟨p4, v36⟩, _, heqb2, l36, hcall⟩ := body_bind_legal l35 hcall
  obtain ⟨⟨ty1, v37⟩, _, hdp2, l37, hcall⟩ := body_bind_legal l36 hcall
  obtain ⟨s7, hs7, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs7; cases Result.ok_injective hs7
  obtain ⟨⟨o7, v38⟩, _, hty7, l38, hcall⟩ := body_bind_legal l37 hcall
  rcases o7 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst33, hx33, hn33, ha5B⟩ := v_hole_rawP hst32 (by omega) l32 hh15
  obtain ⟨hst34, hx34, hn34, hbb3B⟩ := v_hole_rawP hst33 (by rw [hn33]; omega) l33 hh16
  obtain ⟨hst35, hx35, hn35, he5B, -, -⟩ := v_app2_rawP hst34 (termLen_mono_of_vext hst33 hst34 hx34 ha5B) hbb3B l34 hdeb
  have hx3_35 := hx3_32.trans ((hx33.trans hx34).trans hx35)
  obtain ⟨hst36, hx36, hn36, hp4B, -, -⟩ := v_eq_rawP hst35
    (termLen_mono_of_vext' hst3 hst35 hx3_35 hbB)
    (termLen_mono_of_vext hst33 hst35 (hx34.trans hx35) ha5B)
    (termLen_mono_of_vext hst34 hst35 hx35 hbb3B) l35 heqb2
  obtain ⟨hst37, hx37, hn37, hty1B⟩ := v_decidable_rawP hst36 hp4B l36 hdp2
  have hx3_37 := (hx3_35.trans hx36).trans hx37
  have hb37 := termLen_mono_of_vext' hst3 hst37 hx3_37 hbB
  obtain ⟨G38, hst38, hx38, hn38⟩ := v_typed_rawP hst37 hty1B (termLen_mono_of_vext hst35 hst37 (hx36.trans hx37) he5B)
    (fun pr hpr => by
      have h1 : pr = (pa5, b) ∨ pr = (pb3, b) := by simpa [Array.to_slice, Array.make] using hpr
      rcases h1 with rfl | rfl <;> exact hb37) l37 hty7
  have hx3_38 := hx3_37.trans hx38
  -- Check 8 (0 holes -> 16)
  revert hn32' hcall l38 hn33 hn34 hn35 hn36 hn37 hst38 hn38 hx3_38

finish_proof fix_logic_rawP := by
  obtain ⟨⟨o8, v39⟩, _, hbl, l39, hcall⟩ := body_bind_legal l38 hcall
  rcases o8 with _ | tr
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨s8, hs8, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs8; cases Result.ok_injective hs8
  obtain ⟨⟨o9, v40⟩, _, hty8, _, hcall⟩ := body_bind_legal l39 hcall
  rcases o9 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hst39, hx39, hn39, htrB⟩ := v_bool_lit_rawP hst38 l38 hbl
  obtain ⟨G40, hst40, hx40, hn40⟩ := v_typed_rawP hst39
    (termLen_mono_of_vext' hst3 hst39 (hx3_38.trans hx39) hbB) htrB
    (fun pr hpr => by simp [Array.to_slice, Std.Array.empty] at hpr) l39 hty8
  exact ⟨G40, hst40, (((hx1.trans hx2).trans hx3).trans ((hx3_38.trans hx39).trans hx40)),
    by rw [hn40, hn39, hn38, hn37, hn36, hn35, hn34, hn33, hn32']⟩

/- Raw pass through `fix_step_schemas`: advances `VState`/`VExt`/`next` (56 holes). -/
start_proof fix_step_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {x : native.Fix} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hnext : v.next.val + 56 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_step_schemas v f x).eval
      (Twin.Body.Kernel.native.Verifier.fix_step_schemas v f x).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 56 := by
  rw [Twin.Body.Kernel.native.Verifier.fix_step_schemas.eq_body] at hcall
  -- Check 1 (23 holes)
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨fun_ty, v2⟩, _, hfty, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pg, gv⟩, v3⟩, _, hh1, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pm, m⟩, v4⟩, _, hh2, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨⟨pn, n⟩, v5⟩, _, hh3, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨⟨pr, r⟩, v6⟩, _, hh4, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨mn, v7⟩, _, hmn, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨⟨rt, v8⟩, _, hrt, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨sl, v9⟩, _, hsl, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨lhs, v10⟩, _, hlhs, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨rhs, v11⟩, _, hrhs, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o1, v12⟩, _, hh1', l12, hcall⟩ := body_bind_legal l11 hcall
  rcases o1 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hftyB⟩ := v_fun_ty_rawP hst1 (hst.vworld_mono hW hx1) (by rw [hn1]; omega) l1 hfty
  obtain ⟨hst3, hx3, hn3, hgvB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) l2 hh1
  obtain ⟨hst4, hx4, hn4, hmB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) l3 hh2
  obtain ⟨hst5, hx5, hn5, hnB⟩ := v_hole_rawP hst4 (by rw [hn4, hn3, hn2, hn1]; omega) l4 hh3
  obtain ⟨hst6, hx6, hn6, hrB⟩ := v_hole_rawP hst5 (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hh4
  have hx16 := ((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6
  obtain ⟨hst7, hx7, hn7, hmnB, -⟩ := v_pair_rawP hst6 (hst.vworld_mono hW hx16)
    (termLen_mono_of_vext hst4 hst6 (hx5.trans hx6) hmB) (termLen_mono_of_vext hst5 hst6 hx6 hnB) l6 hmn
  have hx17 := hx16.trans hx7
  obtain ⟨hst8, hx8, hn8, hrtB⟩ := v_rec_ty_rawP hst7 (hst.vworld_mono hW hx17) hmnB
    (by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l7 hrt
  have hx18 := hx17.trans hx8
  obtain ⟨hst9, hx9, hn9, hslB⟩ := v_step_lam_rawP hst8 (hst.vworld_mono hW hx18)
    (termLen_mono_of_vext hst3 hst8 ((((hx4.trans hx5).trans hx6).trans hx7).trans hx8) hgvB)
    (by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l8 hsl
  obtain ⟨hst10, hx10, hn10, hlhsB, -⟩ := v_app_rawP hst9 hslB (fun z hz => by
    have h1 : z = m ∨ z = n ∨ z = r := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl
    · exact termLen_mono_of_vext hst4 hst9 ((((hx5.trans hx6).trans hx7).trans hx8).trans hx9) hmB
    · exact termLen_mono_of_vext hst5 hst9 (((hx6.trans hx7).trans hx8).trans hx9) hnB
    · exact termLen_mono_of_vext hst6 hst9 ((hx7.trans hx8).trans hx9) hrB) l9 hlhs
  revert hcall l10 hrhs l11 hh1' l12 hst1 hx1 hn1 hrN hst2 hx2 hn2 hftyB hst3 hx3 hn3 hgvB hx4 hn4 hx5 hn5
    hst6 hx6 hn6 hrB hst7 hx7 hn7 hmnB hst8 hx8 hn8 hrtB hx9 hn9 hst10 hx10 hn10 hlhsB

resume_proof fix_step_rawP := by
  obtain ⟨hst11, hx11, hn11, hrhsB, -⟩ := v_app_rawP hst10
    (termLen_mono_of_vext hst3 hst10 ((((((hx4.trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10) hgvB)
    (fun z hz => by
      have h1 : z = mn ∨ z = r := by simpa [Array.to_slice, Array.make] using hz
      rcases h1 with rfl | rfl
      · exact termLen_mono_of_vext hst7 hst10 ((hx8.trans hx9).trans hx10) hmnB
      · exact termLen_mono_of_vext hst6 hst10 (((hx7.trans hx8).trans hx9).trans hx10) hrB) l10 hrhs
  have hx2_11 := (((((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11
  have hN11 := termLen_mono_of_vext hst1 hst11 (hx2.trans hx2_11) (hrN.lt hst1)
  obtain ⟨G12, hst12, hx12, hn12⟩ := v_holds_rawP hst11 hN11 (termLen_mono_of_vext hst10 hst11 hx11 hlhsB) hrhsB
    (fun p0 hp0 => by
      have h1 : p0 = (pg, fun_ty) ∨ p0 = (pm, nat) ∨ p0 = (pn, nat) ∨ p0 = (pr, rt) := by
        simpa [Array.to_slice, Array.make] using hp0
      rcases h1 with rfl | rfl | rfl | rfl
      · exact termLen_mono_of_vext hst2 hst11 hx2_11 hftyB
      · exact hN11
      · exact hN11
      · exact termLen_mono_of_vext hst8 hst11 ((hx9.trans hx10).trans hx11) hrtB) l11 hh1'
  have hx2_12 := hx2_11.trans hx12
  have hx1_12 := (hx1.trans hx2).trans hx2_12
  have hn12' : v12.next.val = v.next.val + 23 := by
    rw [hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2 (16 holes -> 39)
  obtain ⟨⟨sty, v13⟩, _, hsty, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨⟨ph, h⟩, v14⟩, _, hh5, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨⟨⟨pm1, m1⟩, v15⟩, _, hh6, l15, hcall⟩ := body_bind_legal l14 hcall
  obtain ⟨⟨⟨pn1, n1⟩, v16⟩, _, hh7, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨⟨pr1, r1⟩, v17⟩, _, hh8, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨⟨mn1, v18⟩, _, hmn1, l18, hcall⟩ := body_bind_legal l17 hcall
  obtain ⟨⟨rt1, v19⟩, _, hrt1, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨s3, hs3, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨e, v20⟩, _, happ2, l20, hcall⟩ := body_bind_legal l19 hcall
  obtain ⟨s4, hs4, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨o2, v21⟩, _, hty2, l21, hcall⟩ := body_bind_legal l20 hcall
  rcases o2 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  revert hst12 hx2_12 hx1_12 hn12' hsty l13 hcall hh5 l14 hh6 l15 hh7 l16 hh8 l17 hmn1 l18 hrt1 l19 happ2 l20
    hty2 l21

resume_proof fix_step_rawP := by
  obtain ⟨hst13, hx13, hn13, hstyB⟩ := v_step_ty_rawP hst12 (hst.vworld_mono hW hx1_12) (by omega) l12 hsty
  obtain ⟨hst14, hx14, hn14, hhB⟩ := v_hole_rawP hst13 (by rw [hn13]; omega) l13 hh5
  obtain ⟨hst15, hx15, hn15, hm1B⟩ := v_hole_rawP hst14 (by rw [hn14, hn13]; omega) l14 hh6
  obtain ⟨hst16, hx16', hn16, hn1B⟩ := v_hole_rawP hst15 (by rw [hn15, hn14, hn13]; omega) l15 hh7
  obtain ⟨hst17, hx17', hn17, hr1B⟩ := v_hole_rawP hst16 (by rw [hn16, hn15, hn14, hn13]; omega) l16 hh8
  have hx12_17 := (((hx13.trans hx14).trans hx15).trans hx16').trans hx17'
  have hx1_17 := hx1_12.trans hx12_17
  obtain ⟨hst18, hx18', hn18, hmn1B, -⟩ := v_pair_rawP hst17 (hst.vworld_mono hW hx1_17)
    (termLen_mono_of_vext hst15 hst17 (hx16'.trans hx17') hm1B) (termLen_mono_of_vext hst16 hst17 hx17' hn1B) l17 hmn1
  have hx1_18 := hx1_17.trans hx18'
  obtain ⟨hst19, hx19, hn19, hrt1B⟩ := v_rec_ty_rawP hst18 (hst.vworld_mono hW hx1_18) hmn1B
    (by rw [hn18, hn17, hn16, hn15, hn14, hn13]; omega) l18 hrt1
  obtain ⟨hst20, hx20, hn20, heB, -⟩ := v_app_rawP hst19
    (termLen_mono_of_vext hst14 hst19 ((((hx15.trans hx16').trans hx17').trans hx18').trans hx19) hhB) (fun z hz => by
      have h1 : z = m1 ∨ z = n1 ∨ z = r1 := by simpa [Array.to_slice, Array.make] using hz
      rcases h1 with rfl | rfl | rfl
      · exact termLen_mono_of_vext hst15 hst19 (((hx16'.trans hx17').trans hx18').trans hx19) hm1B
      · exact termLen_mono_of_vext hst16 hst19 ((hx17'.trans hx18').trans hx19) hn1B
      · exact termLen_mono_of_vext hst17 hst19 (hx18'.trans hx19) hr1B) l19 happ2
  have hx12_20 := ((hx12_17.trans hx18').trans hx19).trans hx20
  have hx2_20 := hx2_12.trans hx12_20
  have hN20 := termLen_mono_of_vext' hst1 hst20 (hx2.trans hx2_20) (hrN.lt hst1)
  obtain ⟨G21, hst21, hx21, hn21⟩ := v_typed_rawP hst20 hN20 heB (fun pr hpr => by
    have h1 : pr = (ph, sty) ∨ pr = (pm1, nat) ∨ pr = (pn1, nat) ∨ pr = (pr1, rt1) := by
      simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl | rfl | rfl
    · exact termLen_mono_of_vext hst13 hst20 ((((((hx14.trans hx15).trans hx16').trans hx17').trans hx18').trans hx19).trans hx20) hstyB
    · exact hN20
    · exact hN20
    · exact termLen_mono_of_vext hst19 hst20 hx20 hrt1B) l20 hty2
  have hx2_21 := hx2_20.trans hx21
  have hx1_21 := (hx1.trans hx2).trans hx2_21
  have hn21' : v21.next.val = v.next.val + 39 := by
    rw [hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14, hn13, hn12']
  -- Check 3 (11 holes -> 50)
  revert hst21 hx2_21 hx1_21 hn21'

resume_proof fix_step_rawP := by
  obtain ⟨⟨⟨pg1, gv1⟩, v22⟩, _, hh9, l22, hcall⟩ := body_bind_legal l21 hcall
  obtain ⟨⟨⟨pm2, m2⟩, v23⟩, _, hh10, l23, hcall⟩ := body_bind_legal l22 hcall
  obtain ⟨⟨⟨pn2, n2⟩, v24⟩, _, hh11, l24, hcall⟩ := body_bind_legal l23 hcall
  obtain ⟨⟨⟨pp, p⟩, v25⟩, _, hh12, l25, hcall⟩ := body_bind_legal l24 hcall
  obtain ⟨⟨st, v26⟩, _, hst0, l26, hcall⟩ := body_bind_legal l25 hcall
  obtain ⟨⟨gl, v27⟩, _, hgl, l27, hcall⟩ := body_bind_legal l26 hcall
  obtain ⟨s5, hs5, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs5; cases Result.ok_injective hs5
  obtain ⟨⟨lhs1, v28⟩, _, hlhs1, l28, hcall⟩ := body_bind_legal l27 hcall
  obtain ⟨⟨sm, v29⟩, _, hsm, l29, hcall⟩ := body_bind_legal l28 hcall
  obtain ⟨⟨fuel, v30⟩, _, hfu, l30, hcall⟩ := body_bind_legal l29 hcall
  obtain ⟨⟨mn2, v31⟩, _, hmn2, l31, hcall⟩ := body_bind_legal l30 hcall
  obtain ⟨⟨rhs1, v32⟩, _, hrhs1, l32, hcall⟩ := body_bind_legal l31 hcall
  obtain ⟨s6, hs6, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs6; cases Result.ok_injective hs6
  obtain ⟨⟨o3, v33⟩, _, hh3', l33, hcall⟩ := body_bind_legal l32 hcall
  rcases o3 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst22, hx22, hn22, hgv1B⟩ := v_hole_rawP hst21 (by omega) l21 hh9
  obtain ⟨hst23, hx23, hn23, hm2B⟩ := v_hole_rawP hst22 (by rw [hn22]; omega) l22 hh10
  obtain ⟨hst24, hx24, hn24, hn2B⟩ := v_hole_rawP hst23 (by rw [hn23, hn22]; omega) l23 hh11
  obtain ⟨hst25, hx25, hn25, hpB⟩ := v_hole_rawP hst24 (by rw [hn24, hn23, hn22]; omega) l24 hh12
  obtain ⟨hst26, hx26, hn26, hstB⟩ := v_start_rawP hst25 (termLen_mono_of_vext hst23 hst25 (hx24.trans hx25) hm2B) l25 hst0
  have hx21_26 := (((hx22.trans hx23).trans hx24).trans hx25).trans hx26
  have hx1_26 := hx1_21.trans hx21_26
  obtain ⟨hst27, hx27, hn27, hglB⟩ := v_go_lam_rawP hst26 (hst.vworld_mono hW hx1_26)
    (termLen_mono_of_vext hst22 hst26 (((hx23.trans hx24).trans hx25).trans hx26) hgv1B)
    (by rw [hn26, hn25, hn24, hn23, hn22]; omega) l26 hgl
  obtain ⟨hst28, hx28, hn28, hlhs1B, -⟩ := v_app_rawP hst27 hglB (fun z hz => by
    have h1 : z = m2 ∨ z = n2 ∨ z = p := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl
    · exact termLen_mono_of_vext hst23 hst27 (((hx24.trans hx25).trans hx26).trans hx27) hm2B
    · exact termLen_mono_of_vext hst24 hst27 ((hx25.trans hx26).trans hx27) hn2B
    · exact termLen_mono_of_vext hst25 hst27 (hx26.trans hx27) hpB) l27 hlhs1
  obtain ⟨hst29, hx29, hn29, hsmB⟩ := v_succ_rawP hst28
    (termLen_mono_of_vext hst23 hst28 ((((hx24.trans hx25).trans hx26).trans hx27).trans hx28) hm2B) l28 hsm
  obtain ⟨hst30, hx30, hn30, hfuB, -⟩ := v_eager_rawP hst29 hsmB l29 hfu
  have hx26_30 := ((hx27.trans hx28).trans hx29).trans hx30
  revert hcall l30 hmn2 l31 hrhs1 l32 hh3' l33 hst22 hn22 hgv1B hst23 hx23 hn23 hm2B hst24 hx24 hn24 hn2B
    hst25 hx25 hn25 hpB hst26 hx26 hn26 hstB hx21_26 hx1_26 hn27 hst28 hn28 hlhs1B hx29 hn29 hst30 hx30 hn30
    hfuB hx26_30

resume_proof fix_step_rawP := by
  have hx1_30 := hx1_26.trans hx26_30
  obtain ⟨hst31, hx31, hn31, hmn2B, -⟩ := v_pair_rawP hst30 (hst.vworld_mono hW hx1_30)
    (termLen_mono_of_vext hst23 hst30 ((hx24.trans hx25).trans (hx26.trans hx26_30)) hm2B)
    (termLen_mono_of_vext hst24 hst30 (hx25.trans (hx26.trans hx26_30)) hn2B) l30 hmn2
  have hx1_31 := hx1_30.trans hx31
  obtain ⟨hst32, hx32, hn32, hrhs1B, -⟩ := v_fix_go_rawP hst31 (hst.vworld_mono hW hx1_31)
    (termLen_mono_of_vext hst22 hst31 (((((hx23.trans hx24).trans hx25).trans hx26).trans hx26_30).trans hx31) hgv1B)
    (termLen_mono_of_vext hst30 hst31 hx31 hfuB) hmn2B
    (termLen_mono_of_vext hst25 hst31 ((hx26.trans hx26_30).trans hx31) hpB)
    (by rw [hn31, hn30, hn29, hn28, hn27, hn26, hn25, hn24, hn23, hn22]; omega) l31 hrhs1
  have hx21_32 := ((hx21_26.trans hx26_30).trans hx31).trans hx32
  have hx2_32 := hx2_21.trans hx21_32
  have hN32 := termLen_mono_of_vext' hst1 hst32 (hx2.trans hx2_32) (hrN.lt hst1)
  obtain ⟨G33, hst33, hx33, hn33⟩ := v_holds_rawP hst32 hN32
    (termLen_mono_of_vext hst28 hst32 (((hx29.trans hx30).trans hx31).trans hx32) hlhs1B) hrhs1B
    (fun pr hpr => by
      have h1 : pr = (pg1, fun_ty) ∨ pr = (pm2, nat) ∨ pr = (pn2, nat) ∨ pr = (pp, st) := by
        simpa [Array.to_slice, Array.make] using hpr
      rcases h1 with rfl | rfl | rfl | rfl
      · exact termLen_mono_of_vext' hst2 hst32 hx2_32 hftyB
      · exact hN32
      · exact hN32
      · exact termLen_mono_of_vext hst26 hst32 ((hx26_30.trans hx31).trans hx32) hstB) l32 hh3'
  have hx2_33 := hx2_32.trans hx33
  have hx1_33 := (hx1.trans hx2).trans hx2_33
  have hn33' : v33.next.val = v.next.val + 50 := by
    rw [hn33, hn32, hn31, hn30, hn29, hn28, hn27, hn26, hn25, hn24, hn23, hn22, hn21']
  -- Check 4 (6 holes -> 56)
  obtain ⟨⟨futy, v34⟩, _, hfuty, l34, hcall⟩ := body_bind_legal l33 hcall
  obtain ⟨⟨⟨ph1, h1'⟩, v35⟩, _, hh13, l35, hcall⟩ := body_bind_legal l34 hcall
  obtain ⟨⟨⟨pm3, m3⟩, v36⟩, _, hh14, l36, hcall⟩ := body_bind_legal l35 hcall
  obtain ⟨⟨⟨pn3, n3⟩, v37⟩, _, hh15, l37, hcall⟩ := body_bind_legal l36 hcall
  obtain ⟨⟨⟨pp1, p1'⟩, v38⟩, _, hh16, l38, hcall⟩ := body_bind_legal l37 hcall
  obtain ⟨⟨st1, v39⟩, _, hst1', l39, hcall⟩ := body_bind_legal l38 hcall
  obtain ⟨s7, hs7, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs7; cases Result.ok_injective hs7
  revert hst33 hx2_33 hx1_33 hn33' hfuty l34 hcall hh13 l35 hh14 l36 hh15 l37 hh16 l38 hst1' l39

finish_proof fix_step_rawP := by
  obtain ⟨⟨e1, v40⟩, _, happ4, l40, hcall⟩ := body_bind_legal l39 hcall
  obtain ⟨s8, hs8, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs8; cases Result.ok_injective hs8
  obtain ⟨⟨o4, v41⟩, _, hty4, _, hcall⟩ := body_bind_legal l40 hcall
  rcases o4 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  dsimp only at hfuty hh13 hh14 hh15 hh16 hst1' happ4 hty4
  obtain ⟨hst34, hx34, hn34, hfutyB⟩ := v_fuel_ty_rawP hst33 (hst.vworld_mono hW hx1_33) (by omega) l33 hfuty
  obtain ⟨hst35, hx35, hn35, hh1B⟩ := v_hole_rawP hst34 (by rw [hn34]; omega) l34 hh13
  obtain ⟨hst36, hx36, hn36, hm3B⟩ := v_hole_rawP hst35 (by rw [hn35, hn34]; omega) l35 hh14
  obtain ⟨hst37, hx37, hn37, hn3B⟩ := v_hole_rawP hst36 (by rw [hn36, hn35, hn34]; omega) l36 hh15
  obtain ⟨hst38, hx38, hn38, hp1B⟩ := v_hole_rawP hst37 (by rw [hn37, hn36, hn35, hn34]; omega) l37 hh16
  obtain ⟨hst39, hx39, hn39, hst1B⟩ := v_start_rawP hst38 (termLen_mono_of_vext hst36 hst38 (hx37.trans hx38) hm3B) l38 hst1'
  obtain ⟨hst40, hx40, hn40, he1B, -⟩ := v_app_rawP hst39
    (termLen_mono_of_vext hst35 hst39 (((hx36.trans hx37).trans hx38).trans hx39) hh1B) (fun z hz => by
      have h1 : z = m3 ∨ z = n3 ∨ z = p1' := by simpa [Array.to_slice, Array.make] using hz
      rcases h1 with rfl | rfl | rfl
      · exact termLen_mono_of_vext hst36 hst39 ((hx37.trans hx38).trans hx39) hm3B
      · exact termLen_mono_of_vext hst37 hst39 (hx38.trans hx39) hn3B
      · exact termLen_mono_of_vext hst38 hst39 hx39 hp1B) l39 happ4
  have hx33_40 := (((((hx34.trans hx35).trans hx36).trans hx37).trans hx38).trans hx39).trans hx40
  have hN40 := termLen_mono_of_vext' hst1 hst40 ((hx2.trans hx2_33).trans hx33_40) (hrN.lt hst1)
  obtain ⟨G41, hst41, hx41, hn41⟩ := v_typed_rawP hst40 hN40 he1B (fun pr hpr => by
    have h1 : pr = (ph1, futy) ∨ pr = (pm3, nat) ∨ pr = (pn3, nat) ∨ pr = (pp1, st1) := by
      simpa [Array.to_slice, Array.make] using hpr
    rcases h1 with rfl | rfl | rfl | rfl
    · exact termLen_mono_of_vext hst34 hst40 (((((hx35.trans hx36).trans hx37).trans hx38).trans hx39).trans hx40) hfutyB
    · exact hN40
    · exact hN40
    · exact termLen_mono_of_vext hst39 hst40 hx40 hst1B) l40 hty4
  exact ⟨G41, hst41, (hx1_33.trans hx33_40).trans hx41,
    by rw [hn41, hn40, hn39, hn38, hn37, hn36, hn35, hn34, hn33']⟩

/-- Twin `Verifier.fix_common` (`native.rs:1695-1707`, 238 holes): extracts `(l, f, x)` from `c`
and establishes `LogicMatch`, `FuelMatch`, `FixMatch`, `FuelSchC`, `FixSchC`, `DecSchC`,
`DiteSchC`, and `DecBoolSchC`. -/
theorem verifier_fix_common_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {c : native.Closure} {l : native.Logic} {f : native.Fuel} {x : native.Fix}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hnext : v.next.val + 238 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.fix_common v c).eval
      (Twin.Body.Kernel.native.Verifier.fix_common v c).entry q = .ok ((some (l, f, x), w), rest)) :
    ∃ G' B, ∃ (Lh : LogicHeads L.E) (Fh : FuelHeads L.E) (Xh : FixHeads L.E),
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 238 ∧
      LogicMatch w S_drop g K₀ L l Lh ∧ FuelMatch w S_drop g K₀ L f Fh ∧ FixMatch w S_drop g K₀ L x Xh ∧
      native.Closure.get c (toStr "Nat.beq") = Result.ok (some x.beq) ∧
      FuelSchC P Fh ∧ FixSchC P B Lh Fh Xh ∧
      DecSchC P Lh (fun a b => Xh.eqNat P a b) Xh.decEqNat Xh.beq ∧
      DiteSchC P B Lh ∧ DecBoolSchC B Lh Xh.eq Xh.decEqBool := by
  rw [Twin.Body.Kernel.native.Verifier.fix_common.eq_body] at hcall
  obtain ⟨ol, hlog, hcall⟩ := body_bind_lift_ok hcall
  cases ol with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some l' =>
  obtain ⟨of, hfu, hcall⟩ := body_bind_lift_ok hcall
  cases of with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some f' =>
  obtain ⟨ox, hfx, hcall⟩ := body_bind_lift_ok hcall
  cases ox with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some x' =>
  obtain ⟨⟨o3, v1⟩, _, hfs, l1, hcall⟩ := body_bind_legal legal hcall
  cases o3 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨o4, v2⟩, _, hxs, l2, hcall⟩ := body_bind_legal l1 hcall
  cases o4 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨o5, v3⟩, _, hdec, l3, hcall⟩ := body_bind_legal l2 hcall
  cases o5 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨o6, v4⟩, _, hdite, l4, hcall⟩ := body_bind_legal l3 hcall
  cases o6 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨o7, v5⟩, _, hdb, _, hcall⟩ := body_bind_legal l4 hcall
  cases o7 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨hRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hlEq, hfxEq⟩ := Prod.mk.inj (Option.some.inj hRes)
  obtain ⟨hfEq, hxEq⟩ := Prod.mk.inj hfxEq
  subst hlEq; subst hfEq; subst hxEq
  -- Closure lookups
  obtain ⟨⟨hfDite, hkDite⟩, ⟨hfDec, hkDec⟩, ⟨hfInt, hkInt⟩, ⟨hfFalse, hkFalse⟩, ⟨hfRefl, hkRefl⟩, ⟨hfRd, hkRd⟩⟩ :=
    v_logic_closure hclos hlog
  obtain ⟨⟨hfLe, hkLe⟩, ⟨hfDecLe, hkDecLe⟩, ⟨hfSub, hkSub⟩, ⟨hfLtS, hkLtS⟩, ⟨hfLem, hkLem⟩, _⟩ :=
    v_fuel_closure hclos hfu
  obtain ⟨⟨hfSig, hkSig⟩, ⟨hfMk, hkMk⟩, ⟨hfCas, hkCas⟩, ⟨hfGo, hkGo⟩, ⟨hfEag, hkEag⟩,
    ⟨hfDesc, hkDesc⟩, ⟨hfEq, hkEq⟩, ⟨hfDen, hkDen⟩, ⟨hfDeb, hkDeb⟩, ⟨hfBeq, hkBeq⟩, hbeqGet⟩ :=
    v_fix_closure hclos hfx
  -- Pass 1: extract all LogicHeads, FuelHeads, FixHeads
  obtain ⟨Gr1, leH, ltSuccH, lemH, subH, hstR1, hxR1, hnR1, hleH, hltSuccH, hlemH, hsubH⟩ :=
    fuel_schemas_headsP hst hW hfLe hkLe hfLtS hkLtS hfLem hkLem hfSub hkSub (by omega) legal hfs
  have hxs' := hxs
  rw [Twin.Body.Kernel.native.Verifier.fix_schemas.eq_body] at hxs'
  obtain ⟨⟨or1, vr1⟩, _, hrr1, lr1, hxs'⟩ := body_bind_legal l1 hxs'
  cases or1 with | none => obtain ⟨fin, _⟩ := body_lift_ok hxs'; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨or2, vr2⟩, _, hrr2, lr2, hxs'⟩ := body_bind_legal lr1 hxs'
  cases or2 with | none => obtain ⟨fin, _⟩ := body_lift_ok hxs'; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨⟨or3, vr3⟩, _, hrr3, lr3, hxs'⟩ := body_bind_legal lr2 hxs'
  cases or3 with | none => obtain ⟨fin, _⟩ := body_lift_ok hxs'; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  have hW_r1 := hst.vworld_mono hW hxR1
  obtain ⟨Grr1, sigH, casH, goH, descH, hstRR1, hxRR1, hnRR1, hsigH, hcasH, hgoH, hdescH⟩ :=
    fix_recursion_raw_headsP hstR1 hW_r1
      (cfootprint_of_vext hfSig hxR1) hkSig (cfootprint_of_vext hfCas hxR1) hkCas
      (cfootprint_of_vext hfGo hxR1) hkGo (cfootprint_of_vext hfDesc hxR1) hkDesc
      (by omega) l1 hrr1
  have hxR_r1 := hxR1.trans hxRR1
  obtain ⟨Grr2, mkH, eagH, beqH, eqH, debH, hstRR2, hxRR2, hnRR2, hmkH, heagH, hbeqH, heqH, hdebH⟩ :=
    fix_measure_raw_headsP hstRR1 (hst.vworld_mono hW hxR_r1)
      (cfootprint_of_vext hfMk hxR_r1) hkMk (cfootprint_of_vext hfEag hxR_r1) hkEag
      (cfootprint_of_vext hfBeq hxR_r1) hkBeq (cfootprint_of_vext hfEq hxR_r1) hkEq
      (cfootprint_of_vext hfDeb hxR_r1) hkDeb (by omega) lr1 hrr2
  have hxR_r2 := hxR_r1.trans hxRR2
  obtain ⟨Grr3, hstRR3, hxRR3, hnRR3⟩ := fix_logic_rawP hstRR2 (hst.vworld_mono hW hxR_r2) (by omega) lr2 hrr3
  have hxR_r3 := hxR_r2.trans hxRR3
  obtain ⟨Grr4, hstRR4, hxRR4, hnRR4⟩ := fix_step_rawP hstRR3 (hst.vworld_mono hW hxR_r3) (by omega) lr3 hxs'
  have hxR2 := hxR_r3.trans hxRR4
  have hnR2 : v2.next.val = v.next.val + 211 := by omega
  obtain ⟨Gr3, denH, beqH', decH, introH, rdH, reflH, hstR3, hxR3, hnR3, hdenH, _, hdecH, hintroH, hrdH, hreflH⟩ :=
    decides_headsP hstRR4 (hst.vworld_mono hW hxR2)
      (cfootprint_of_vext hfDen hxR2) hkDen (cfootprint_of_vext hfBeq hxR2) hkBeq
      (cfootprint_of_vext hfDec hxR2) hkDec (cfootprint_of_vext hfInt hxR2) hkInt
      (cfootprint_of_vext hfRd hxR2) hkRd (cfootprint_of_vext hfRefl hxR2) hkRefl
      (by omega) l2 hdec
  have hxR_3 := hxR2.trans hxR3
  obtain ⟨diteH, falseH, hditeH, hfalseH⟩ :=
    dite_schemas_headsP hstR3 (hst.vworld_mono hW hxR_3)
      (cfootprint_of_vext hfDite hxR_3) hkDite (cfootprint_of_vext hfFalse hxR_3) hkFalse
      (by omega) l3 hdite
  -- Assemble matches at `v`
  let Lh : LogicHeads L.E := ⟨diteH, decH, introH, falseH, reflH, rdH⟩
  let Fh : FuelHeads L.E := ⟨leH, P.nat, subH, ltSuccH, lemH⟩
  let Xh : FixHeads L.E := ⟨sigH, mkH, casH, goH, eagH, descH, eqH, denH, debH, beqH⟩
  have hLM : LogicMatch v S_drop g K₀ L l' Lh :=
    ⟨hfDite, hkDite, hfDec, hkDec, hfInt, hkInt, hfFalse, hkFalse, hfRefl, hkRefl, hfRd, hkRd,
     hditeH, hdecH, hintroH, hfalseH, hreflH, hrdH⟩
  have hFM : FuelMatch v S_drop g K₀ L f' Fh :=
    ⟨hfLe, hkLe, hfSub, hkSub, hfLtS, hkLtS, hfLem, hkLem, hleH, hsubH, hltSuccH, hlemH⟩
  have hXM : FixMatch v S_drop g K₀ L x' Xh :=
    .build hfSig hkSig hfMk hkMk hfCas hkCas hfGo hkGo hfEag hkEag
      hfDesc hkDesc hfEq hkEq hfDen hkDen hfDeb hkDeb hfBeq hkBeq
      hsigH hmkH hcasH hgoH heagH hdescH heqH hdenH hdebH hbeqH
  -- Pass 2: run the 5 sound verifiers
  obtain ⟨G1, hst1, hx1, hn1, hFuelSch⟩ :=
    verifier_fuel_schemas_soundP hst hW hFM (by omega) legal hfs
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨G2, B, hB, hst2, hx2, hn2, hFixSch⟩ :=
    verifier_fix_schemas_soundP hst1 hW1 (hLM.of_vext hx1) (hFM.of_vext hx1) (hXM.of_vext hx1) (by omega) l1 hxs
  have hx12 := hx1.trans hx2
  have hW2 := hst.vworld_mono hW hx12
  obtain ⟨G3, hst3, hx3, hn3, hDecSch⟩ :=
    verifier_decides_soundP (rel := native.Relation.Eq x') hst2 hW2 (hLM.of_vext hx12)
      (relE := fun {k} a b => Xh.eqNat P a b)
      (hrel := fun {G₀ v' w' ps Γ a b i aE bE q' r'} hx' hst' ha hb leg hrel => by
        rw [Twin.Body.Kernel.native.Verifier.relation.eq_body] at hrel
        dsimp only at hrel
        exact v_eq_natP hst' (hst.vworld_mono hW (hx12.trans hx')) (hXM.of_vext (hx12.trans hx')) ha hb leg hrel)
      (cfootprint_of_vext hfDen hx12) hkDen (cfootprint_of_vext hfBeq hx12) hkBeq
      hdenH hbeqH (by omega) l2 hdec
  have hx13 := hx12.trans hx3
  have hW3 := hst.vworld_mono hW hx13
  obtain ⟨G4, B', hB', hst4, hx4, hn4, hDiteSch⟩ :=
    verifier_dite_schemas_soundP hst3 hW3 (hLM.of_vext hx13) (by omega) l3 hdite
  rw [hB] at hB'; cases hB'
  have hx14 := hx13.trans hx4
  have hW4 := hst.vworld_mono hW hx14
  obtain ⟨G5, B'', hB'', hst5, hx5, hn5, hDecBoolSch⟩ :=
    verifier_decides_bool_soundP hst4 hW4 (hLM.of_vext hx14)
      (cfootprint_of_vext hfEq hx14) hkEq (cfootprint_of_vext hfDeb hx14) hkDeb
      heqH hdebH l4 hdb
  rw [hB] at hB''; cases hB''
  have hxAll := hx14.trans hx5
  exact ⟨G5, B, Lh, Fh, Xh, hB, hst5, hxAll, by rw [hn5, hn4, hn3, hn2, hn1],
    hLM.of_vext hxAll, hFM.of_vext hxAll, hXM.of_vext hxAll, hbeqGet,
    hFuelSch, hFixSch, hDecSch, hDiteSch, hDecBoolSch⟩

private theorem not_hasFree_of_clean {W : Layered.Nbe.World} {e : U32}
    (hc : ∀ i, Layered.Check.CTermFrees W.node e i → False) : ¬ HasFree W e := by
  intro hf
  have : ∀ x, HasFree W x → ∃ i, Layered.Check.CTermFrees W.node x i := by
    intro x h
    induction h with
    | free h1 => exact ⟨_, .free h1⟩
    | proj h1 _ ih => obtain ⟨i, hi⟩ := ih; exact ⟨i, .projRecv h1 hi⟩
    | appL h1 _ ih => obtain ⟨i, hi⟩ := ih; exact ⟨i, .appL h1 hi⟩
    | appR h1 _ ih => obtain ⟨i, hi⟩ := ih; exact ⟨i, .appR h1 hi⟩
    | lamD h1 _ ih => obtain ⟨i, hi⟩ := ih; exact ⟨i, .lamDom h1 hi⟩
    | lamB h1 _ ih => obtain ⟨i, hi⟩ := ih; exact ⟨i, .lamBody h1 hi⟩
    | piD h1 _ ih => obtain ⟨i, hi⟩ := ih; exact ⟨i, .piDom h1 hi⟩
    | piB h1 _ ih => obtain ⟨i, hi⟩ := ih; exact ⟨i, .piBody h1 hi⟩
    | letT h1 _ ih => obtain ⟨i, hi⟩ := ih; exact ⟨i, .letTy h1 hi⟩
    | letV h1 _ ih => obtain ⟨i, hi⟩ := ih; exact ⟨i, .letVal h1 hi⟩
    | letB h1 _ ih => obtain ⟨i, hi⟩ := ih; exact ⟨i, .letBody h1 hi⟩
  obtain ⟨i, hi⟩ := this e hf
  exact hc i hi

private theorem avoids_cell_back {v₁ v₂ : native.Verifier} (hx : VExt v₁ v₂) {e : U32} {j : Nat}
    {nd : expr_ast.Node}
    (hav : Avoids (natFreeWorld v₁.en.t v₁.en.env v₁.en.known) e j)
    (hc : termCell v₂.en.t.scope e.val = some nd) : termCell v₁.en.t.scope e.val = some nd := by
  cases hav with
  | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0
  | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
    have h1 := hx.cells e.val _ h0
    rw [h1] at hc; cases hc; exact h0

private theorem hasFree_back_of_vext {v₁ v₂ : native.Verifier} {e : U32}
    (hx : VExt v₁ v₂) (hav : ∃ j, Avoids (natFreeWorld v₁.en.t v₁.en.env v₁.en.known) e j)
    (hf : HasFree (natFreeWorld v₂.en.t v₂.en.env v₂.en.known) e) :
    HasFree (natFreeWorld v₁.en.t v₁.en.env v₁.en.known) e := by
  obtain ⟨j, hav⟩ := hav
  induction hf generalizing j with
  | @free e0 _ hc1 =>
    exact .free (avoids_cell_back hx hav hc1)
  | @proj e0 _ _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | proj h0 hr => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .proj h0 (ih _ hr)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @appL e0 _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | app h0 hf0 _ => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .appL h0 (ih _ hf0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @appR e0 _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | app h0 _ ha0 => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .appR h0 (ih _ ha0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @lamD e0 _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | lam h0 hd0 _ => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .lamD h0 (ih _ hd0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @lamB e0 _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | lam h0 _ hb0 => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .lamB h0 (ih _ hb0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @piD e0 _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | pi h0 hd0 _ => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .piD h0 (ih _ hd0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @piB e0 _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | pi h0 _ hb0 => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .piB h0 (ih _ hb0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @letT e0 _ _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | letE h0 ht0 _ _ => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .letT h0 (ih _ ht0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @letV e0 _ _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | letE h0 _ hv0 _ => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .letV h0 (ih _ hv0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @letB e0 _ _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | letE h0 _ _ hb0 => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .letB h0 (ih _ hb0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb

private theorem cTermNames_back_of_vext {v₁ v₂ : native.Verifier} {e c : U32}
    (hx : VExt v₁ v₂) (hav : ∃ j, Avoids (natFreeWorld v₁.en.t v₁.en.env v₁.en.known) e j)
    (hcn : CTermNames (fun x => termCell v₂.en.t.scope x.val) e c) :
    CTermNames (fun x => termCell v₁.en.t.scope x.val) e c := by
  obtain ⟨j, hav⟩ := hav
  induction hcn generalizing j with
  | const hc1 => exact .const (avoids_cell_back hx hav hc1)
  | projOwner hc1 => exact .projOwner (avoids_cell_back hx hav hc1)
  | projRecv hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | proj h0 hr => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .projRecv h0 (ih _ hr)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ =>
      change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
  | appL hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | app h0 hf _ => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .appL h0 (ih _ hf)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
  | appR hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | app h0 _ ha => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .appR h0 (ih _ ha)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
  | lamDom hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | lam h0 hd _ => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .lamDom h0 (ih _ hd)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
  | lamBody hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | lam h0 _ hb0 => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .lamBody h0 (ih _ hb0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
  | piDom hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | pi h0 hd _ => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .piDom h0 (ih _ hd)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
  | piBody hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | pi h0 _ hb0 => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .piBody h0 (ih _ hb0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
  | letTy hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | letE h0 ht _ _ => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .letTy h0 (ih _ ht)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
  | letVal hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | letE h0 _ hv _ => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .letVal h0 (ih _ hv)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
  | letBody hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | letE h0 _ _ hb0 => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .letBody h0 (ih _ hb0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb

private theorem cTermFrees_back_of_vext {v₁ v₂ : native.Verifier} {e : U32} {k : Nat}
    (hx : VExt v₁ v₂) (hav : ∃ j, Avoids (natFreeWorld v₁.en.t v₁.en.env v₁.en.known) e j)
    (hcf : Layered.Check.CTermFrees (fun x => termCell v₂.en.t.scope x.val) e k) :
    Layered.Check.CTermFrees (fun x => termCell v₁.en.t.scope x.val) e k := by
  have aux : ∀ e0 k0, Layered.Check.CTermFrees (fun x => termCell v₂.en.t.scope x.val) e0 k0 →
      ∀ j, Avoids (natFreeWorld v₁.en.t v₁.en.env v₁.en.known) e0 j →
      Layered.Check.CTermFrees (fun x => termCell v₁.en.t.scope x.val) e0 k0 := by
    intro e0 k0 h
    induction h with
    | free hc1 => intro j hav; exact .free (avoids_cell_back hx hav hc1)
    | projRecv hc1 _ ih =>
      intro j hav
      have hb := avoids_cell_back hx hav hc1
      cases hav with
      | proj h0 hr => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .projRecv h0 (ih _ hr)
      | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ =>
        change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
    | appL hc1 _ ih =>
      intro j hav
      have hb := avoids_cell_back hx hav hc1
      cases hav with
      | app h0 hf _ => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .appL h0 (ih _ hf)
      | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
        change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
    | appR hc1 _ ih =>
      intro j hav
      have hb := avoids_cell_back hx hav hc1
      cases hav with
      | app h0 _ ha => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .appR h0 (ih _ ha)
      | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
        change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
    | lamDom hc1 _ ih =>
      intro j hav
      have hb := avoids_cell_back hx hav hc1
      cases hav with
      | lam h0 hd _ => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .lamDom h0 (ih _ hd)
      | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
        change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
    | lamBody hc1 _ ih =>
      intro j hav
      have hb := avoids_cell_back hx hav hc1
      cases hav with
      | lam h0 _ hb0 => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .lamBody h0 (ih _ hb0)
      | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
        change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
    | piDom hc1 _ ih =>
      intro j hav
      have hb := avoids_cell_back hx hav hc1
      cases hav with
      | pi h0 hd _ => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .piDom h0 (ih _ hd)
      | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
        change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
    | piBody hc1 _ ih =>
      intro j hav
      have hb := avoids_cell_back hx hav hc1
      cases hav with
      | pi h0 _ hb0 => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .piBody h0 (ih _ hb0)
      | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
        change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
    | letTy hc1 _ ih =>
      intro j hav
      have hb := avoids_cell_back hx hav hc1
      cases hav with
      | letE h0 ht _ _ => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .letTy h0 (ih _ ht)
      | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | proj h0 _ =>
        change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
    | letVal hc1 _ ih =>
      intro j hav
      have hb := avoids_cell_back hx hav hc1
      cases hav with
      | letE h0 _ hv _ => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .letVal h0 (ih _ hv)
      | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | proj h0 _ =>
        change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
    | letBody hc1 _ ih =>
      intro j hav
      have hb := avoids_cell_back hx hav hc1
      cases hav with
      | letE h0 _ _ hb0 => change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb; exact .letBody h0 (ih _ hb0)
      | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | proj h0 _ =>
        change termCell v₁.en.t.scope _ = _ at h0; rw [h0] at hb; cases hb
  obtain ⟨j, hav⟩ := hav
  exact aux e k hcf j hav

private theorem cTermHasStr_back_of_vext {v₁ v₂ : native.Verifier} {e : U32}
    (hx : VExt v₁ v₂) (hav : ∃ j, Avoids (natFreeWorld v₁.en.t v₁.en.env v₁.en.known) e j)
    (hcs : Layered.Check.CTermHasStr (fun x => termCell v₂.en.t.scope x.val) e) :
    Layered.Check.CTermHasStr (fun x => termCell v₁.en.t.scope x.val) e := by
  obtain ⟨j, hav⟩ := hav
  induction hcs generalizing j with
  | @str e0 _ hc1 => exact .str (avoids_cell_back hx hav hc1)
  | @projRecv e0 _ _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | proj h0 hr => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .projRecv h0 (ih _ hr)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @appL e0 _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | app h0 hf _ => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .appL h0 (ih _ hf)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @appR e0 _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | app h0 _ ha => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .appR h0 (ih _ ha)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | lam h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @lamDom e0 _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | lam h0 hd _ => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .lamDom h0 (ih _ hd)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @lamBody e0 _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | lam h0 _ hb0 => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .lamBody h0 (ih _ hb0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | pi h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @piDom e0 _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | pi h0 hd _ => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .piDom h0 (ih _ hd)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @piBody e0 _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | pi h0 _ hb0 => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .piBody h0 (ih _ hb0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | letE h0 _ _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @letTy e0 _ _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | letE h0 ht _ _ => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .letTy h0 (ih _ ht)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @letVal e0 _ _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | letE h0 _ hv _ => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .letVal h0 (ih _ hv)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb
  | @letBody e0 _ _ _ hc1 _ ih =>
    have hb := avoids_cell_back hx hav hc1
    cases hav with
    | letE h0 _ _ hb0 => change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb; exact .letBody h0 (ih _ hb0)
    | bound h0 _ | free h0 | sort h0 | const h0 | nat h0 | str h0 | app h0 _ _ | lam h0 _ _ | pi h0 _ _ | proj h0 _ =>
      change termCell v₁.en.t.scope e0.val = _ at h0; rw [h0] at hb; cases hb

/-- Empty-context `Verifier.typed` on an untrusted closed, free-variable-free, in-footprint,
clean-string handle `gv` yields a closed `VRead` and `ClosedCheck` directly from the masked
`SchemaCert`. -/
private theorem typed_closed_readP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ty gv : U32} {tyE : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hty : VRead L v S_drop g K₀ List.nil .nil ty tyE)
    (hgAv : ∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) gv i)
    (hgNF : ¬ HasFree (natFreeWorld v.en.t v.en.env v.en.known) gv)
    (hgFoot : ∀ c, CTermNames (fun x => termCell v.en.t.scope x.val) gv c →
      CFootprint (maskedNatFree v S_drop) g K₀ c ∧ S_drop c = false)
    (hgStr : Layered.Check.CTermHasStr (fun x => termCell v.en.t.scope x.val) gv →
      Layered.Check.StringKnownClean (maskedNatFree v S_drop) S_drop)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.typed v
        (Array.to_slice (Std.Array.empty (U32 × U32))) ty gv).eval
      (Twin.Body.Kernel.native.Verifier.typed v
        (Array.to_slice (Std.Array.empty (U32 × U32))) ty gv).entry q = .ok ((some (), w), rest)) :
    ∃ (G' : Ghost) (gE : Expr L.ζ 0 0),
      VState G' Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ List.nil .nil gv gE ∧ ClosedCheck L.E tele0 tyE gE gE := by
  rw [Twin.Body.Kernel.native.Verifier.typed.eq_body] at hcall
  obtain ⟨built, pi, l, r, wrapSrc, hwEq, certOfInv⟩ :=
    holds_certificateP hst.storeOK hst.levelsWF legal hcall
  have hEmptyLen : (Slice.len (Array.to_slice (Std.Array.empty (U32 × U32)))).val = 0 := by
    simp [Slice.len, Array.to_slice, Std.Array.empty]
  have hWrap0 : built = v ∧ pi = ty ∧ l = gv ∧ r = gv := by
    rw [native.Verifier.holds_loop.eq_def] at wrapSrc
    simp only [show ¬ (Slice.len (Array.to_slice (Std.Array.empty (U32 × U32))) > 0#usize) by
      intro h; have : (Slice.len (Array.to_slice (Std.Array.empty (U32 × U32)))).val > 0 := h; omega,
      ↓reduceIte] at wrapSrc
    obtain ⟨h1, h234⟩ := Prod.mk.inj (Result.ok_injective wrapSrc)
    obtain ⟨h2, h34⟩ := Prod.mk.inj h234
    obtain ⟨h3, h4⟩ := Prod.mk.inj h34
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  obtain ⟨hBuilt, hPi, hL, hR⟩ := hWrap0
  subst built; subst pi; subst l; subst r
  obtain ⟨G', post, certPhys⟩ := certOfInv _ G Δ hst.inv
  obtain ⟨rows, stB⟩ := hst.vs
  have hWeq : natFreeWorld v.en.t v.en.env v.en.known =
      Layered.Check.natFree (Layered.Check.engineWorld v.en) :=
    natFreeWorld_eq_natFree_engineWorld stB.envOK.table
  have hWout : Layered.Check.engineWorld w.en = Layered.Check.engineWorld v.en := by
    rw [Layered.Check.engineWorld_eq_staticWorld post.sameT post.sameEnv post.sameSynContext post.sameKnown,
      Layered.Check.engineWorld_eq_staticWorld rfl rfl rfl rfl]
  have stW : Layered.Check.VerifierState rows G' Δ w.en := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [hWout, ← hWeq]; exact post.inv
    · rw [post.sameT]; exact stB.store
    · rw [post.sameT]; exact stB.levels
    · rw [post.sameT]; exact stB.inst
    · rw [post.sameT, post.sameEnv, post.sameSynContext]; exact stB.envOK
    · rw [post.sameEnv, post.sameSynContext, post.sameKnown]; exact stB.known
    · rw [post.sameDeclMeta, post.sameEnv]; exact stB.declMeta
    · rw [post.samePacked]; exact stB.noNodes.1
    · rw [post.sameExtra]; exact stB.noNodes.2
    · rw [post.sameLocalsVec]; exact stB.noLocals
  have hstW : VState G' Δ w := by
    refine ⟨⟨rows, stW⟩, ?_, hst.closed, ?_, ?_⟩
    · rw [post.sameT, post.sameEnv, post.sameKnown]; exact hst.declsIn
    · rw [post.sameT]; exact hst.levelZero
    · rw [post.sameT, show w.one = v.one by rw [hwEq]]; exact hst.levelOne
  have hxVW : VExt v w :=
    ⟨fun i nd hi => by rw [post.sameT]; exact hi,
     by rw [post.sameT], post.sameEnv, post.sameSynContext, post.sameKnown,
     by rw [hwEq], by rw [hwEq], by rw [hwEq], by rw [hwEq], by rw [hwEq], by rw [hwEq]⟩
  have hFreesOfNF : ∀ e i, Layered.Check.CTermFrees (maskedNatFree v S_drop).node e i →
      HasFree (natFreeWorld v.en.t v.en.env v.en.known) e := by
    intro e i hf
    change Layered.Check.CTermFrees (natFreeWorld v.en.t v.en.env v.en.known).node e i at hf
    induction hf with
    | free hc => exact .free hc
    | projRecv hc _ ih => exact .proj hc ih
    | appL hc _ ih => exact .appL hc ih
    | appR hc _ ih => exact .appR hc ih
    | lamDom hc _ ih => exact .lamD hc ih
    | lamBody hc _ ih => exact .lamB hc ih
    | piDom hc _ ih => exact .piD hc ih
    | piBody hc _ ih => exact .piB hc ih
    | letTy hc _ ih => exact .letT hc ih
    | letVal hc _ ih => exact .letV hc ih
    | letBody hc _ ih => exact .letB hc ih
  have hgClean : Layered.Check.CleanTerm (maskedNatFree v S_drop) S_drop (fun _ => False) gv :=
    ⟨fun c hc => (hgFoot c hc).2, fun i hf => hgNF (hFreesOfNF gv i hf), hgStr⟩
  obtain ⟨knW, hExtW, hSubW, hCleanW, hAgW⟩ := hW.world
  have hcertMasked := schemaCert_mono_known hExtW
    (schemaCert_strengthen (worldSubClosed_of_knownExtends hExtW hSubW)
      (knownClean_of_knownExtends hExtW hCleanW) stW.empty_table certPhys
      hty.cleanTerm_nil hgClean hgClean)
  have hAgreesK := worldAgreesC_weaken_keys hAgW (K₁ := fun c =>
      CTermNames (maskedNatFreeAt v S_drop knW).node ty c ∨
      CTermNames (maskedNatFreeAt v S_drop knW).node gv c) fun c hc => by
    rcases hc with h1 | h2
    · exact cfootprint_of_known_eq.mpr (hty.2.2.2.1 c h1).1
    · exact cfootprint_of_known_eq.mpr (hgFoot c h2).1
  have hpsL : (withTerms L v.en.t).ps = Δ.params := by
    change L.ps = Δ.params; rw [hW.psEmpty, hst.closed.1]
  have hpsEq : L.ps = [] := hW.psEmpty
  have hRead : ∃ gE : Expr L.ζ 0 0,
      ExprDenotes L.E .all L.B (termCell v.en.t.scope) L.srcLevels List.nil List.nodup_nil .nil (fun _ => none) gv gE ∧
      ExprProjTeleOK L.E L.B (termCell v.en.t.scope) gv gE ∧
      (∃ u, L.E[.nil] ⊢ tyE : .sort u) ∧ (L.E[.nil] ⊢ gE : tyE) := by
    rcases L with ⟨ζ, E, hE, pre, B, nodes, srcLevels, ps, hnodup, unsafe_, partial_⟩
    dsimp only at hpsEq hAgreesK hty hpsL ⊢
    subst hpsEq
    obtain ⟨typeCheck, left, -⟩ := hcertMasked
    let d : env.Decl := ⟨0#u32, alloc.vec.Vec.new U32, ty, .Axiom, false, false, none⟩
    obtain ⟨τ, u, checked⟩ := typeCheck
    have cert : Layered.Check.DeclCertificate (maskedNatFreeAt v S_drop knW) G'.locals Δ d (some gv) false :=
      ⟨τ, u, checked, (fun h => by cases h), fun _ h => Option.some.inj h ▸ left⟩
    have frame : ScopeFrame G'.locals Δ {Δ with locals := G'.locals Δ.context} :=
      ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
    have atD : WorldAgreesC (maskedNatFreeAt v S_drop knW) g
        (Layered.Check.DeclInputNames (maskedNatFreeAt v S_drop knW) d (some gv))
        (withTerms ⟨ζ, E, hE, pre, B, nodes, srcLevels, [], hnodup, unsafe_, partial_⟩ v.en.t) :=
      hAgreesK.of_sub fun c h => by
        rcases h with hp | ⟨w0, hw0, hv0⟩
        · exact .inl hp
        · cases hw0; exact .inr hv0
    obtain ⟨lv, p, _, _, _, _, uniqueTy, vals⟩ :=
      Layered.Check.declCertificate_metalean_sound hAgreesK.knownMatch cert frame stW.empty_table
        hst.closed.2.1 (withTerms ⟨ζ, E, hE, pre, B, nodes, srcLevels, [], hnodup, unsafe_, partial_⟩ v.en.t)
        atD hpsL hW.safe
    obtain ⟨gE, hden, hproj, htyped, _⟩ := vals gv rfl
    have hsort : E[.nil] ⊢ p ≡ tyE : .sort lv := uniqueTy tyE hty.2.2.2.2.2.1
    exact ⟨gE, hden, hproj, ⟨lv, hsort.right⟩, Defeq.defeqDF hsort htyped⟩
  obtain ⟨gE, hden, hproj, hTySort, hTyped⟩ := hRead
  have hClosedProj : VClosedProj L (termCell v.en.t.scope) gv gE :=
    .closedTyped (E₀ := gE) (T := tyE)
      ((Expr.rename_id gE).symm.trans (congrArg (Expr.rename · gE) (funext fun x : Fin 0 => x.elim0)))
      hden hproj hTyped
  have hrG : VRead L v S_drop g K₀ List.nil .nil gv gE :=
    ⟨List.nodup_nil, by simp, hgAv, hgFoot, hgStr, hden, hproj, hClosedProj⟩
  exact ⟨G', gE, hstW, hxVW, by rw [hwEq], hrG.mono hxVW, ⟨hTySort, hTyped⟩⟩

start_proof verifier_unfolds_to_fix_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {op gv body : U32} {hOp bodyE : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hheadOp : DenotesHead L op 0 hOp)
    (hgAv : ∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) gv i)
    (hgNF : ¬ HasFree (natFreeWorld v.en.t v.en.env v.en.known) gv)
    (hgFoot : ∀ c, CTermNames (fun x => termCell v.en.t.scope x.val) gv c →
      CFootprint (maskedNatFree v S_drop) g K₀ c ∧ S_drop c = false)
    (hgStr : Layered.Check.CTermHasStr (fun x => termCell v.en.t.scope x.val) gv →
      Layered.Check.StringKnownClean (maskedNatFree v S_drop) S_drop)
    (hbody : VRead L v S_drop g K₀ List.nil .nil body bodyE)
    (hnext : v.next.val + 35 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.unfolds_to_fix v x f op gv body).eval
      (Twin.Body.Kernel.native.Verifier.unfolds_to_fix v x f op gv body).entry q = .ok ((some (), w), rest)) :
    ∃ (G' : Ghost) (gE : Expr L.ζ 0 0),
      VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 35 ∧ UnfoldSchC P Fh Xh hOp gE bodyE := by
  rw [Twin.Body.Kernel.native.Verifier.unfolds_to_fix.eq_body] at hcall
  -- Check 1 (6 holes): typed [] fun_ty gv
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨fty, v2⟩, _, hfty, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o1, v3⟩, _, hty1, l3, hcall⟩ := body_bind_legal l2 hcall
  rcases o1 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrFty⟩ := v_fun_tyP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1)
    (hX.of_vext hx1) (hF.of_vext hx1) ⟨List.nodup_nil, by simp⟩ (by rw [hn1]; omega) l1 hfty
  have hx12 := hx1.trans hx2
  have hgAv2 : ∀ i, Avoids (natFreeWorld v2.en.t v2.en.env v2.en.known) gv i :=
    fun i => avoids_vext hx12 (hgAv i)
  have hgNF2 : ¬ HasFree (natFreeWorld v2.en.t v2.en.env v2.en.known) gv :=
    fun hf => hgNF (hasFree_back_of_vext hx12 ⟨0, hgAv 0⟩ hf)
  have hgFoot2 : ∀ c, CTermNames (fun x => termCell v2.en.t.scope x.val) gv c →
      CFootprint (maskedNatFree v2 S_drop) g K₀ c ∧ S_drop c = false := fun c hc =>
    let hc0 := cTermNames_back_of_vext hx12 ⟨0, hgAv 0⟩ hc
    ⟨cfootprint_of_vext (hgFoot c hc0).1 hx12, (hgFoot c hc0).2⟩
  have hgStr2 : Layered.Check.CTermHasStr (fun x => termCell v2.en.t.scope x.val) gv →
      Layered.Check.StringKnownClean (maskedNatFree v2 S_drop) S_drop := fun hstr => by
    simpa [Layered.Check.StringKnownClean, maskedNatFree, natFreeWorld, hx12.knownEq] using
      hgStr (cTermHasStr_back_of_vext hx12 ⟨0, hgAv 0⟩ hstr)
  obtain ⟨G3, gE, hst3, hx3, hn3, hrG, hFunType⟩ :=
    typed_closed_readP hst2 (hst.vworld_mono hW hx12) hrFty hgAv2 hgNF2 hgFoot2 hgStr2 l2 hty1
  have hx13 := hx12.trans hx3
  have hn3' : v3.next.val = v.next.val + 6 := by rw [hn3, hn2, hn1]
  -- Check 2 (9 holes -> 15): holds [] fuel_ty (op_lam op) (go_lam g)
  obtain ⟨⟨futy, v4⟩, _, hfuty, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨lhs1, v5⟩, _, hopl1, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨rhs1, v6⟩, _, hgol1, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o2, v7⟩, _, hh2, l7, hcall⟩ := body_bind_legal l6 hcall
  rcases o2 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst4, hx4, hn4, hrFuty⟩ := v_fuel_tyP (ps := List.nil) (Γ := .nil) hst3 (hst.vworld_mono hW hx13)
    (hX.of_vext hx13) (hF.of_vext hx13) ⟨List.nodup_nil, by simp⟩ (by omega) l3 hfuty
  revert hfootOp hkeptOp hheadOp hbody hcall hrN hx2 hx3 hrG hFunType hx13 hn3' l4 hopl1 l5 hgol1 l6 hh2 l7
    hst4 hx4 hn4 hrFuty

resume_proof verifier_unfolds_to_fix_soundP_parts := by
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hrOpl1⟩ := v_op_lamP (ps := List.nil) (Γ := .nil) hst4 (hst.vworld_mono hW hx14)
    (hX.of_vext hx14) (hF.of_vext hx14) (cfootprint_of_vext hfootOp hx14) hkeptOp hheadOp
    ⟨List.nodup_nil, by simp⟩ (by rw [hn4]; omega) l4 hopl1
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrGol1⟩ := v_go_lamP hst5 (hst.vworld_mono hW hx15)
    (hX.of_vext hx15) (hF.of_vext hx15) (hrG.mono (hx4.trans hx5)) (by rw [hn5, hn4]; omega) l5 hgol1
  have hx16 := hx15.trans hx6
  revert hx5 hn5 hrOpl1 hst6 hx6 hn6 hrGol1 hx16

resume_proof verifier_unfolds_to_fix_soundP_parts := by
  obtain ⟨G7, hst7, hx7, hn7, hUnfold⟩ := holds_listCheck hst6 (hst.vworld_mono hW hx16)
    (Γ := tele0) (by rfl) (by rfl) (VTeles.nil) (by exact hrFuty.mono (hx5.trans hx6)) (by exact hrOpl1.mono hx6) (by exact hrGol1) l6 hh2 rfl
  have hx17 := hx16.trans hx7
  have hn7' : v7.next.val = v.next.val + 15 := by rw [hn7, hn6, hn5, hn4, hn3']
  -- Check 3 (5 holes -> 20): holds [m:N, n:N, p:start m] N (op_lam op m n p) (op m n)
  obtain ⟨⟨⟨pm, m⟩, v8⟩, _, hh_m, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨⟨pn, n⟩, v9⟩, _, hh_n, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨⟨pp, p⟩, v10⟩, _, hh_p, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨⟨st, v11⟩, _, hst0, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨⟨ol, v12⟩, _, hopl2, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨lhs2, v13⟩, _, happ2, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨rhs2, v14⟩, _, happ3, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨s3, hs3, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨o3, v15⟩, _, hh3, l15, hcall⟩ := body_bind_legal l14 hcall
  rcases o3 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst8, hx8, -, hf1, hn8, hl1, hrM⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N)
      hst7 ⟨List.nodup_nil, by simp⟩ (by omega) l7 hh_m
  obtain ⟨hst9, hx9, -, hf2, hn9, hl2, hrN'⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm]) (Γ := tele1 P.N) (D := P.N)
      hst8 ⟨by simp, by simpa using hl1⟩ (by rw [hn8]; omega) l8 hh_n
  have hx7_9 := hx8.trans hx9
  have hrM2 : VRead L v9 S_drop g K₀ ([pm, pn]) (tele2 P.N P.N) m (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrM.mono hx9) hf2 hl2 (tele2 P.N P.N)
  obtain ⟨hst10, hx10, -, hf3, hn10, hl3, hrP'⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm, pn]) (Γ := tele2 P.N P.N)
      (D := Xh.start P Fh (Model.Native.v (k := 2) 0))
      hst9 ⟨List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩, fun q hq => by
        simp at hq; rcases hq with rfl | rfl; exact Nat.lt_of_lt_of_le hl1 hx9.nextLe; exact hl2⟩
      (by rw [hn9, hn8]; omega) l9 hh_p
  revert hx7 hUnfold hx17 hn7' hcall l10 hst0 l11 hopl2 l12 happ2 l13 happ3 l14 hh3 l15 hx8 hn8 hl1 hx9 hf2
    hn9 hl2 hrN' hx7_9 hrM2 hst10 hx10 hf3 hn10 hl3 hrP'

resume_proof verifier_unfolds_to_fix_soundP_parts := by
  have hx1_10 := hx17.trans (hx7_9.trans hx10)
  have hrM2_10 := hrM2.mono hx10
  obtain ⟨hst11, hx11, hn11, hrSt⟩ := v_startP hst10 (hst.vworld_mono hW hx1_10)
    (hX.of_vext hx1_10) (hF.of_vext hx1_10) hrM2_10 l10 hst0
  have hx1_11 := hx1_10.trans hx11
  let Γ3 := tele3 P.N P.N (Xh.start P Fh (Model.Native.v (k := 2) 0))
  have hl1_11 : pm.val < v11.next.val := Nat.lt_of_lt_of_le hl1 ((hx9.trans hx10).trans hx11).nextLe
  have hl2_11 : pn.val < v11.next.val := Nat.lt_of_lt_of_le hl2 (hx10.trans hx11).nextLe
  have hl3_11 : pp.val < v11.next.val := Nat.lt_of_lt_of_le hl3 hx11.nextLe
  have hnd3 : ([pm, pn, pp] : List U32).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
    · intro h; simp at h; rcases h with rfl | rfl
      · exact hf2 (by simp)
      · exact hf3 (by simp)
    · intro h; simp at h; exact hf3 (by simp [h])
  obtain ⟨hst12, hx12', hn12, hrOl⟩ := v_op_lamP (ps := [pm, pn, pp]) (Γ := Γ3) hst11 (hst.vworld_mono hW hx1_11)
    (hX.of_vext hx1_11) (hF.of_vext hx1_11) (cfootprint_of_vext hfootOp hx1_11) hkeptOp hheadOp
    ⟨hnd3, fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption⟩
    (by rw [hn11, hn10, hn9, hn8]; omega) l11 hopl2
  have hx1_12 := hx1_11.trans hx12'
  have hrM3 : VRead L v12 S_drop g K₀ ([pm, pn, pp]) Γ3 m (Model.Native.v (k := 3) 0) :=
    VRead.wkVar (hrM2.mono (hx10.trans (hx11.trans hx12'))) hf3 (Nat.lt_of_lt_of_le hl3 (hx11.trans hx12').nextLe) Γ3
  have hrN3 : VRead L v12 S_drop g K₀ ([pm, pn, pp]) Γ3 n (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrN'.mono (hx10.trans (hx11.trans hx12'))) hf3 (Nat.lt_of_lt_of_le hl3 (hx11.trans hx12').nextLe) Γ3
  have hrP3 : VRead L v12 S_drop g K₀ ([pm, pn, pp]) Γ3 p (Model.Native.v (k := 3) 2) :=
    hrP'.mono (hx11.trans hx12')
  obtain ⟨hst13, hx13', hn13, hrLhs2⟩ := v_app3sP hst12 hrOl hrM3 hrN3 hrP3 l12 happ2
  have hx1_13 := hx1_12.trans hx13'
  obtain ⟨hst14, hx14', hn14, hrRhs2⟩ := v_app2P hst13 (cfootprint_of_vext hfootOp hx1_13) hkeptOp hheadOp
    (hrM3.mono hx13') (hrN3.mono hx13') l13 happ3
  have hx1_14 := hx1_13.trans hx14'
  have hx1_14' : VExt v1 v14 :=
    ((hx2.trans hx3).trans ((((hx4.trans hx5).trans hx6).trans hx7))).trans
      ((((((hx8.trans hx9).trans hx10).trans hx11).trans hx12').trans hx13').trans hx14')
  have hl1_14 : pm.val < v14.next.val := Nat.lt_of_lt_of_le hl1_11 ((hx12'.trans hx13').trans hx14').nextLe
  revert hx11 hn11 hrSt hl2_11 hl3_11 hnd3 hx12' hn12 hx13' hn13 hrLhs2 hst14 hx14' hn14 hrRhs2 hx1_14 hx1_14'
    hl1_14 Γ3

resume_proof verifier_unfolds_to_fix_soundP_parts := by
  have hl2_14 : pn.val < v14.next.val := Nat.lt_of_lt_of_le hl2_11 ((hx12'.trans hx13').trans hx14').nextLe
  have hl3_14 : pp.val < v14.next.val := Nat.lt_of_lt_of_le hl3_11 ((hx12'.trans hx13').trans hx14').nextLe
  have hrN14_0 := hrN.mono hx1_14'
  have hrN14_1 : VRead L v14 S_drop g K₀ ([pm]) (tele1 P.N) nat P.N :=
    hrN14_0.wkClosedEq (tele1 P.N) (List.nodup_singleton _) (by simpa using hl1_14)
  have hrN14_3 : VRead L v14 S_drop g K₀ ([pm, pn, pp]) Γ3 nat P.N :=
    hrN14_0.wkClosedEq Γ3 hnd3 (fun q hq => by simp at hq; rcases hq with rfl | rfl | rfl <;> assumption)
  have htele3 : VTeles L v14 S_drop g K₀ ([(pm, nat), (pn, nat), (pp, st)] : List (U32 × U32)) Γ3 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hl1_14 hrN14_0)
      (by simpa using hf2) hl2_14 hrN14_1)
      (by simpa using hf3) hl3_14 (hrSt.mono ((hx12'.trans hx13').trans hx14'))
  revert hrN14_3 htele3

finish_proof verifier_unfolds_to_fix_soundP_parts := by
  obtain ⟨G15, hst15, hx15', hn15, hOpLamBeta⟩ := holds_listCheck hst14 (hst.vworld_mono hW hx1_14)
    (Γ := Γ3) (by rfl) (by rfl) (htele3) (by exact hrN14_3) (by exact hrLhs2.mono hx14') (by exact hrRhs2) l14 hh3 rfl
  have hx1_15 := hx1_14.trans hx15'
  have hn15' : v15.next.val = v.next.val + 20 := by
    rw [hn15, hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7']
  -- Check 4 (15 holes -> 35): holds [] step_ty (step_lam g) body
  obtain ⟨⟨sty, v16⟩, _, hsty, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨sl, v17⟩, _, hsl, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨s4, hs4, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨hst16, hx16', hn16, hrSty⟩ := v_step_tyP (ps := List.nil) (Γ := .nil) hst15 (hst.vworld_mono hW hx1_15)
    (hX.of_vext hx1_15) (hF.of_vext hx1_15) ⟨List.nodup_nil, by simp⟩ (by omega) l15 hsty
  have hx1_16 := hx1_15.trans hx16'
  have hx3_16 : VExt v3 v16 :=
    (((((hx4.trans hx5).trans hx6).trans hx7).trans
      (((((((hx8.trans hx9).trans hx10).trans hx11).trans hx12').trans hx13').trans hx14').trans hx15'))).trans hx16'
  obtain ⟨hst17, hx17', hn17, hrSl⟩ := v_step_lamP hst16 (hst.vworld_mono hW hx1_16)
    (hX.of_vext hx1_16) (hF.of_vext hx1_16) (hrG.mono hx3_16) (by rw [hn16]; omega) l16 hsl
  have hx1_17 := hx1_16.trans hx17'
  obtain ⟨G18, hst18, hx18', hn18, hStep⟩ := holds_listCheck hst17 (hst.vworld_mono hW hx1_17)
    (Γ := tele0) (by rfl) (by rfl) (VTeles.nil) (by exact hrSty.mono hx17') (by exact hrSl) (by exact hbody.mono hx1_17) l17 hcall rfl
  exact ⟨G18, gE, hst18, hx1_17.trans hx18', by rw [hn18, hn17, hn16, hn15'],
    ⟨hFunType, hUnfold, hOpLamBeta, hStep⟩⟩

/-- Twin `Verifier.unfolds_to_fix` (`native.rs:1673-1692`, 35 holes): derives
`∃ gE, UnfoldSchC P Fh Xh hOp gE bodyE` from an untrusted closed/free-free/in-footprint/clean-string
hint handle `gv`. -/
theorem verifier_unfolds_to_fix_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {op gv body : U32} {hOp bodyE : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hF : FuelMatch v S_drop g K₀ L f Fh) (hX : FixMatch v S_drop g K₀ L x Xh)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hheadOp : DenotesHead L op 0 hOp)
    (hgAv : ∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) gv i)
    (hgNF : ¬ HasFree (natFreeWorld v.en.t v.en.env v.en.known) gv)
    (hgFoot : ∀ c, CTermNames (fun x => termCell v.en.t.scope x.val) gv c →
      CFootprint (maskedNatFree v S_drop) g K₀ c ∧ S_drop c = false)
    (hgStr : Layered.Check.CTermHasStr (fun x => termCell v.en.t.scope x.val) gv →
      Layered.Check.StringKnownClean (maskedNatFree v S_drop) S_drop)
    (hbody : VRead L v S_drop g K₀ List.nil .nil body bodyE)
    (hnext : v.next.val + 35 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.unfolds_to_fix v x f op gv body).eval
      (Twin.Body.Kernel.native.Verifier.unfolds_to_fix v x f op gv body).entry q = .ok ((some (), w), rest)) :
    ∃ (G' : Ghost) (gE : Expr L.ζ 0 0),
      VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 35 ∧ UnfoldSchC P Fh Xh hOp gE bodyE :=
  verifier_unfolds_to_fix_soundP_parts hst hW hF hX hfootOp hkeptOp hheadOp hgAv hgNF hgFoot hgStr hbody hnext legal hcall

/-! ### 5. Packed-store operand readers (`fix_functional`, `bitwise_function`) -/

private theorem spine_loop_prefix {sc : scope_backend.Storage} :
    ∀ (head : U32) (args : small_args.Arguments) (res : U32 × small_args.Arguments),
      verified_structural.spine_loop head sc args = .ok res →
      Layered.Terms.ArgsOK args →
      Layered.Terms.ArgsOK res.2 ∧ ∃ tail, Layered.Terms.argsVal res.2 = Layered.Terms.argsVal args ++ tail := by
  partial_induct verified_structural.spine_loop
  intro loop ih head args res h hok
  beta_reduce at h
  obtain ⟨nv, _, h⟩ := bind_eq_ok h
  cases nv with
  | App f a =>
    dsimp only at h
    obtain ⟨args1, hpush, h⟩ := bind_eq_ok h
    obtain ⟨hok1, hv1⟩ := Layered.Terms.args_push hok hpush
    obtain ⟨hok2, tail, htail⟩ := ih _ _ _ h hok1
    exact ⟨hok2, a :: tail, by rw [htail, hv1, List.append_assoc]; rfl⟩
  | _ =>
    cases Result.ok_injective h
    exact ⟨hok, [], by simp⟩

/-- When `Terms.spine t body` returns a 4-argument slice whose 4th element is `f`, `body` is
top-level `App left f` for some `left`. -/
private theorem spine_fourth_is_app_right {t : term.Terms} {body head f : U32}
    {args : small_args.Arguments} {sl : Slice U32}
    (hwf : Leap.Refinement.Terms.TermStoreWF t.scope)
    (hspine : term.Terms.spine t body = .ok (head, args))
    (hsliced : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = .ok sl)
    (hfour : sl.val.length = 4) (hlast : sl.val[3]? = some f) :
    ∃ left, termCell t.scope body.val = some (.App left f) := by
  unfold term.Terms.spine verified_structural.spine at hspine
  obtain ⟨a0, ha0, hspine⟩ := bind_eq_ok hspine
  obtain ⟨hok0, hv0⟩ := Layered.Terms.args_new ha0
  obtain ⟨⟨h1, a1⟩, hloop, hspine⟩ := bind_eq_ok hspine
  obtain ⟨a2, hrev, hspine⟩ := bind_eq_ok hspine
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hspine)
  rw [verified_structural.spine_loop.eq_def] at hloop
  obtain ⟨nv, hnv, hloop⟩ := bind_eq_ok hloop
  cases nv with
  | App left arg =>
    dsimp only at hloop
    obtain ⟨a0', hpush, hloop⟩ := bind_eq_ok hloop
    obtain ⟨hok0', hv0'⟩ := Layered.Terms.args_push hok0 hpush
    obtain ⟨hok1, tail, htail⟩ := spine_loop_prefix _ _ _ hloop hok0'
    obtain ⟨hok2, hv2⟩ := Layered.Terms.args_reverse hok1 hrev
    have hderef := Layered.Terms.args_deref hok2 hsliced
    have hslEq : sl.val = tail.reverse ++ [arg] := by
      rw [hderef, hv2, htail, hv0', hv0, List.nil_append, List.cons_append, List.nil_append,
        List.reverse_cons]
    have hlenT : tail.reverse.length = 3 := by
      have := congrArg List.length hslEq
      simp only [List.length_append, List.length_singleton, hfour] at this; omega
    have hidx : sl.val[3]? = some arg := by
      rw [hslEq, List.getElem?_append_right (by omega)]
      simp [hlenT]
    rw [hidx] at hlast
    cases Option.some.inj hlast
    exact ⟨left, Layered.Terms.view_node_spec hwf.packed hwf.extra hnv⟩
  | _ =>
    cases Result.ok_injective hloop
    obtain ⟨hok2, hv2⟩ := Layered.Terms.args_reverse hok0 hrev
    have hderef := Layered.Terms.args_deref hok2 hsliced
    rw [hv2, hv0] at hderef
    rw [hderef] at hfour
    cases hfour

private theorem exprDenotes_avoids {L : LogicalWorld} {W : Layered.Nbe.World}
    (hnodes : ∀ u : U32, W.node u = L.nodes u.val)
    {ps : List U32} {hnd : ps.Nodup} {k m : Nat} {Δ : Leap.EndStatement.LocalContext L.ζ ps.length k m} {fvar : U32 → Option (Fin k)}
    {e : U32} {r : Expr L.ζ ps.length k}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hnd Δ fvar e r) :
    ∀ i, k ≤ i → Avoids W e i := by
  induction hden with
  | bound hlt hc => intro i hi; exact .bound (by rw [hnodes]; exact hc) (by omega)
  | free hc _ => intro i _; exact .free (by rw [hnodes]; exact hc)
  | sort hc _ => intro i _; exact .sort (by rw [hnodes]; exact hc)
  | const hc _ _ _ _ => intro i _; exact .const (by rw [hnodes]; exact hc)
  | natLit hc _ => intro i _; exact .nat (by rw [hnodes]; exact hc)
  | strLit hc _ => intro i _; exact .str (by rw [hnodes]; exact hc)
  | app hc _ _ ihf iha => intro i hi; exact .app (by rw [hnodes]; exact hc) (ihf i hi) (iha i hi)
  | lam hc _ _ ihd ihb => intro i hi; exact .lam (by rw [hnodes]; exact hc) (ihd i hi) (ihb (i + 1) (by omega))
  | pi hc _ _ ihd ihb => intro i hi; exact .pi (by rw [hnodes]; exact hc) (ihd i hi) (ihb (i + 1) (by omega))
  | letE hc _ _ _ iht ihv ihb => intro i hi; exact .letE (by rw [hnodes]; exact hc) (iht i hi) (ihv i hi) (ihb (i + 1) (by omega))
  | proj hc _ _ _ _ _ _ _ _ _ _ ihr => intro i hi; exact .proj (by rw [hnodes]; exact hc) (ihr i hi)

/-- Twin packed-store reading of `native.fix_functional` when `over_function = false` (`gcd`). -/
theorem fix_functional_closed_readP {v : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {unary gv : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ unary) (hkept : S_drop unary = false)
    (hsafe : ∀ d, (maskedNatFree v S_drop).decl unary = some d → d.Safe)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.fix_functional v.en.t v.en.env unary false).eval
      (Twin.Body.Kernel.native.fix_functional v.en.t v.en.env unary false).entry q =
      .ok (some (none, gv), rest)) :
    (∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) gv i) ∧
    ¬ HasFree (natFreeWorld v.en.t v.en.env v.en.known) gv ∧
    (∀ c, CTermNames (fun x => termCell v.en.t.scope x.val) gv c →
      CFootprint (maskedNatFree v S_drop) g K₀ c ∧ S_drop c = false) ∧
    (Layered.Check.CTermHasStr (fun x => termCell v.en.t.scope x.val) gv →
      Layered.Check.StringKnownClean (maskedNatFree v S_drop) S_drop) := by
  obtain ⟨rows, st⟩ := hst.vs
  have hsrc := Layered.Check.native_fix_functional_srcP st.store.terms.store st.envOK legal hcall
  obtain ⟨d, val, hints, body, head, args, sl, hrow, hkind, harm, hspine, hsliced, hfour, hlast⟩ :=
    Layered.Check.fix_functional_row st.store.terms.store st.envOK.table hsrc
  rcases harm with ⟨-, -, hbv⟩ | ⟨habs, _⟩; swap; cases habs
  subst body
  obtain ⟨left, happ⟩ := spine_fourth_is_app_right st.store.terms.store hspine hsliced hfour hlast
  have hdeclPhys : (natFreeWorld v.en.t v.en.env v.en.known).decl unary = some (Layered.Check.declInfo d) := by
    rw [natFreeWorld_eq_natFree_engineWorld st.envOK.table]
    change (Layered.Check.engineWorld v.en).decl unary = _
    rw [Layered.Check.engineWorld_decl_rows st.envOK.table, hrow]; rfl
  have hdeclMask : (maskedNatFree v S_drop).decl unary = some (Layered.Check.declInfo d) := by
    simpa [maskedNatFree, Layered.Check.maskWorld, hkept] using hdeclPhys
  have hdSafe : (Layered.Check.declInfo d).Safe := hsafe _ hdeclMask
  obtain ⟨_, _, _, _, hAgW⟩ := hW.world
  have hvalClean := hW.subClosed₀.decl_def_clean unary _ val hints hdeclMask hdSafe (by simp [Layered.Check.declInfo, hkind])
  obtain ⟨occ, hres⟩ := hAgW.resolvesSafeFoot unary _ (cfootprint_of_known_eq.mpr hfoot) hdeclMask hdSafe
  obtain ⟨rc, hnd, ty₀, u, _, _, _, _, _, hdef, _, _, _, _⟩ := hAgW.declSound unary _ occ hdeclMask hres
  obtain ⟨v₀, hvDen, _, _, _⟩ := hdef val hints (by simp [Layered.Check.declInfo, hkind]) hdSafe
  have havVal : ∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) val i := fun i =>
    exprDenotes_avoids (L := withTerms L v.en.t) (W := natFreeWorld v.en.t v.en.env v.en.known)
      (fun _ => rfl) hvDen i (Nat.zero_le i)
  refine ⟨fun i => ?_, ?_, fun c hc => ?_, fun hs => ?_⟩
  · cases havVal i with
    | app hc _ ha => change termCell v.en.t.scope _ = _ at hc; rw [happ] at hc; cases hc; exact ha
    | bound hc _ | free hc | sort hc | const hc | nat hc | str hc | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ =>
      change termCell v.en.t.scope _ = _ at hc; rw [happ] at hc; cases hc
  · exact not_hasFree_of_clean (W := natFreeWorld v.en.t v.en.env v.en.known)
      fun i hf => hvalClean.2.1 i (.appR happ hf)
  · have hcVal : CTermNames (maskedNatFree v S_drop).node val c := .appR happ hc
    exact ⟨.step hfoot (.defVal hdeclMask hdSafe (show (Layered.Check.declInfo d).kind = .Definition val hints from hkind) hcVal),
      hvalClean.1 c hcVal⟩
  · exact hvalClean.2.2 (.appR happ hs)

private theorem fix_functional_wrapped_aux {v w : native.Verifier}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {unary dom functional wrapped : U32}
    (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ unary)
    (hsafe : ∀ d, (maskedNatFree v S_drop).decl unary = some d → d.Safe)
    (d : env.Decl) (val : U32) (hints : env.Hints) (body left : U32)
    (hdeclMask : (maskedNatFree v S_drop).decl unary = some (Layered.Check.declInfo d))
    (hkind : d.kind = .Definition val hints)
    (hlamCell : termCell v.en.t.scope val.val = some (.Lam dom body))
    (happ : termCell v.en.t.scope body.val = some (.App left functional))
    (hxW : VExt v w)
    (hcellW : termCell w.en.t.scope wrapped.val = some (.Lam dom functional)) :
    (∀ i, Avoids (natFreeWorld w.en.t w.en.env w.en.known) wrapped i) ∧
    ¬ HasFree (natFreeWorld w.en.t w.en.env w.en.known) wrapped ∧
    (∀ c, CTermNames (fun x => termCell w.en.t.scope x.val) wrapped c →
      CFootprint (maskedNatFree w S_drop) g K₀ c ∧ S_drop c = false) ∧
    (Layered.Check.CTermHasStr (fun x => termCell w.en.t.scope x.val) wrapped →
      Layered.Check.StringKnownClean (maskedNatFree w S_drop) S_drop) := by
  have hdSafe : (Layered.Check.declInfo d).Safe := hsafe _ hdeclMask
  obtain ⟨_, _, _, _, hAgW⟩ := hW.world
  have hvalClean := hW.subClosed₀.decl_def_clean unary _ val hints hdeclMask hdSafe (show (Layered.Check.declInfo d).kind = .Definition val hints from hkind)
  obtain ⟨occ, hres⟩ := hAgW.resolvesSafeFoot unary _ (cfootprint_of_known_eq.mpr hfoot) hdeclMask hdSafe
  obtain ⟨rc, hnd, ty₀, u, _, _, _, _, _, hdef, _, _, _, _⟩ := hAgW.declSound unary _ occ hdeclMask hres
  obtain ⟨v₀, hvDen, _, _, _⟩ := hdef val hints (show (Layered.Check.declInfo d).kind = .Definition val hints from hkind) hdSafe
  have havVal : ∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) val i := fun i =>
    exprDenotes_avoids (L := withTerms L v.en.t) (W := natFreeWorld v.en.t v.en.env v.en.known)
      (fun _ => rfl) hvDen i (Nat.zero_le i)
  have havDom : ∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) dom i := fun i => by
    cases havVal i with
    | lam hc hd _ => change termCell v.en.t.scope _ = _ at hc; rw [hlamCell] at hc; cases hc; exact hd
    | bound hc _ | free hc | sort hc | const hc | nat hc | str hc | app hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ =>
      change termCell v.en.t.scope _ = _ at hc; rw [hlamCell] at hc; cases hc
  have havBody : ∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) body (i + 1) := fun i => by
    cases havVal i with
    | lam hc _ hb => change termCell v.en.t.scope _ = _ at hc; rw [hlamCell] at hc; cases hc; exact hb
    | bound hc _ | free hc | sort hc | const hc | nat hc | str hc | app hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ =>
      change termCell v.en.t.scope _ = _ at hc; rw [hlamCell] at hc; cases hc
  have havFunc : ∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) functional (i + 1) := fun i => by
    cases havBody i with
    | app hc _ ha => change termCell v.en.t.scope _ = _ at hc; rw [happ] at hc; cases hc; exact ha
    | bound hc _ | free hc | sort hc | const hc | nat hc | str hc | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ =>
      change termCell v.en.t.scope _ = _ at hc; rw [happ] at hc; cases hc
  refine ⟨fun i => ?_, ?_, fun c hc => ?_, fun hs => ?_⟩
  · exact .lam hcellW (avoids_vext hxW (havDom i)) (avoids_vext hxW (havFunc i))
  · refine not_hasFree_of_clean fun k hcf => ?_
    cases hcf with
    | lamDom hc1 hcd =>
      change termCell w.en.t.scope _ = _ at hc1; rw [hcellW] at hc1; cases hc1
      exact hvalClean.2.1 k (.lamDom hlamCell (cTermFrees_back_of_vext hxW ⟨0, havDom 0⟩ hcd))
    | lamBody hc1 hcb =>
      change termCell w.en.t.scope _ = _ at hc1; rw [hcellW] at hc1; cases hc1
      exact hvalClean.2.1 k (.lamBody hlamCell (.appR happ (cTermFrees_back_of_vext hxW ⟨1, havFunc 0⟩ hcb)))
    | free hc1 | projRecv hc1 _ | appL hc1 _ | appR hc1 _ | piDom hc1 _ | piBody hc1 _ | letTy hc1 _ | letVal hc1 _ | letBody hc1 _ =>
      change termCell w.en.t.scope _ = _ at hc1; rw [hcellW] at hc1; cases hc1
  · have hcVal : CTermNames (maskedNatFree v S_drop).node val c := by
      cases hc with
      | lamDom hc1 hcd =>
        change termCell w.en.t.scope _ = _ at hc1; rw [hcellW] at hc1; cases hc1
        exact .lamDom hlamCell (cTermNames_back_of_vext hxW ⟨0, havDom 0⟩ hcd)
      | lamBody hc1 hcb =>
        change termCell w.en.t.scope _ = _ at hc1; rw [hcellW] at hc1; cases hc1
        exact .lamBody hlamCell (.appR happ (cTermNames_back_of_vext hxW ⟨1, havFunc 0⟩ hcb))
      | const hc1 | projOwner hc1 | projRecv hc1 _ | appL hc1 _ | appR hc1 _ | piDom hc1 _ | piBody hc1 _ | letTy hc1 _ | letVal hc1 _ | letBody hc1 _ =>
        change termCell w.en.t.scope _ = _ at hc1; rw [hcellW] at hc1; cases hc1
    exact ⟨cfootprint_of_vext (.step hfoot (.defVal hdeclMask hdSafe (show (Layered.Check.declInfo d).kind = .Definition val hints from hkind) hcVal)) hxW,
      hvalClean.1 c hcVal⟩
  · have hsVal : Layered.Check.CTermHasStr (maskedNatFree v S_drop).node val := by
      cases hs with
      | lamDom hc1 hsd =>
        change termCell w.en.t.scope _ = _ at hc1; rw [hcellW] at hc1; cases hc1
        exact .lamDom hlamCell (cTermHasStr_back_of_vext hxW ⟨0, havDom 0⟩ hsd)
      | lamBody hc1 hsb =>
        change termCell w.en.t.scope _ = _ at hc1; rw [hcellW] at hc1; cases hc1
        exact .lamBody hlamCell (.appR happ (cTermHasStr_back_of_vext hxW ⟨1, havFunc 0⟩ hsb))
      | str hc1 | projRecv hc1 _ | appL hc1 _ | appR hc1 _ | piDom hc1 _ | piBody hc1 _ | letTy hc1 _ | letVal hc1 _ | letBody hc1 _ =>
        change termCell w.en.t.scope _ = _ at hc1; rw [hcellW] at hc1; cases hc1
    simpa [Layered.Check.StringKnownClean, maskedNatFree, natFreeWorld, hxW.knownEq] using hvalClean.2.2 hsVal

/-- Twin packed-store reading of `native.fix_functional` when `over_function = true` (`bitwise`)
followed by Twin `Terms.node v.en.t (.Lam dom functional)`. -/
theorem fix_functional_wrapped_readP {v : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {unary dom functional wrapped : U32} {t' : term.Terms}
    {o : Option InputId} {q1 q2 rest1 rest2 : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ unary) (hkept : S_drop unary = false)
    (hsafe : ∀ d, (maskedNatFree v S_drop).decl unary = some d → d.Safe)
    (legal1 : AllReplies (LegalReply pureClosures o) q1)
    (hcall : (Twin.Body.Kernel.native.fix_functional v.en.t v.en.env unary true).eval
      (Twin.Body.Kernel.native.fix_functional v.en.t v.en.env unary true).entry q1 =
      .ok (some (some dom, functional), rest1))
    (legal2 : AllReplies (LegalReply pureClosures o) q2)
    (hlam : (Twin.Body.Kernel.term.Terms.node v.en.t (.Lam dom functional)).eval
      (Twin.Body.Kernel.term.Terms.node v.en.t (.Lam dom functional)).entry q2 =
      .ok ((wrapped, t'), rest2)) :
    let w := { v with en := { v.en with t := t' } }
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
    (∀ i, Avoids (natFreeWorld w.en.t w.en.env w.en.known) wrapped i) ∧
    ¬ HasFree (natFreeWorld w.en.t w.en.env w.en.known) wrapped ∧
    (∀ c, CTermNames (fun x => termCell w.en.t.scope x.val) wrapped c →
      CFootprint (maskedNatFree w S_drop) g K₀ c ∧ S_drop c = false) ∧
    (Layered.Check.CTermHasStr (fun x => termCell w.en.t.scope x.val) wrapped →
      Layered.Check.StringKnownClean (maskedNatFree w S_drop) S_drop) := by
  obtain ⟨rows, st⟩ := hst.vs
  have hsrc := Layered.Check.native_fix_functional_srcP st.store.terms.store st.envOK legal1 hcall
  obtain ⟨d, val, hints, body, head, args, sl, hrow, hkind, harm, hspine, hsliced, hfour, hlast⟩ :=
    Layered.Check.fix_functional_row st.store.terms.store st.envOK.table hsrc
  rcases harm with ⟨habs, _⟩ | ⟨-, dom', hdomEq, hlamCell⟩
  · cases habs
  cases Option.some.inj hdomEq
  obtain ⟨left, happ⟩ := spine_fourth_is_app_right st.store.terms.store hspine hsliced hfour hlast
  have hnodeSrc : term.Terms.node v.en.t (.Lam dom functional) = .ok (wrapped, t') :=
    Leap.Host.Transfer.term.Terms.node_src st.store.terms.store st.levels.mem
      legal2 hlam
  obtain ⟨raw, hraw, _⟩ := st.envOK.valueClosed unary d val hints hrow hkind
  obtain ⟨rawDom, rawBody, hrawDom, hrawBody⟩ :
      ∃ rawDom rawBody, Leap.Refinement.Terms.RawTermDenotes (termCell v.en.t.scope) dom rawDom ∧
        Leap.Refinement.Terms.RawTermDenotes (termCell v.en.t.scope) body rawBody := by
    cases hraw with
    | lam hc hd hb => rw [hlamCell] at hc; cases hc; exact ⟨_, _, hd, hb⟩
    | bound hc | free hc | sort hc | const hc | natLit hc | strLit hc | app hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ =>
      rw [hlamCell] at hc; cases hc
  obtain ⟨rawFunc, hrawFunc⟩ : ∃ rawFunc, Leap.Refinement.Terms.RawTermDenotes (termCell v.en.t.scope) functional rawFunc := by
    cases hrawBody with
    | app hc _ ha => rw [happ] at hc; cases hc; exact ⟨_, ha⟩
    | bound hc | free hc | sort hc | const hc | natLit hc | strLit hc | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ =>
      rw [happ] at hc; cases hc
  have hbt := Layered.Check.built_node hst.privBase hnodeSrc ⟨rawDom, rawFunc, rfl, hrawDom, hrawFunc⟩
  let w : native.Verifier := { v with en := { v.en with t := t' } }
  have hstW : VState G Δ w := hst.of_privExt (w := w) rfl hbt.growth hbt.u
  have hxW : VExt v w := ⟨hbt.growth.nodesExt.cells, hbt.u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_refl _⟩
  have hcellW : termCell w.en.t.scope wrapped.val = some (.Lam dom functional) := by
    obtain ⟨-, -, -, ⟨old, hcell, hs⟩, -⟩ := Layered.Terms.terms_node_spec st.store.terms.store hnodeSrc
    cases old <;> first | exact False.elim hs | (rcases hs with ⟨rfl, rfl⟩; exact hcell)
  have hdeclPhys : (natFreeWorld v.en.t v.en.env v.en.known).decl unary = some (Layered.Check.declInfo d) := by
    rw [natFreeWorld_eq_natFree_engineWorld st.envOK.table]
    change (Layered.Check.engineWorld v.en).decl unary = _
    rw [Layered.Check.engineWorld_decl_rows st.envOK.table, hrow]; rfl
  have hdeclMask : (maskedNatFree v S_drop).decl unary = some (Layered.Check.declInfo d) := by
    simpa [maskedNatFree, Layered.Check.maskWorld, hkept] using hdeclPhys
  obtain ⟨hav, hnf, hft, hst'⟩ := fix_functional_wrapped_aux hW hfoot hsafe d val hints body left
    hdeclMask hkind hlamCell happ hxW hcellW
  exact ⟨hstW, hxW, rfl, hav, hnf, hft, hst'⟩

/-- Twin packed-store reading of `native.bitwise_function` (`bitwise`): extracts the closed
`Bool → Bool → Bool` operand `fnE : Expr L.ζ 0 0` with full `VRead` from `op`'s definition body. -/
theorem bitwise_function_closed_readP {v : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op bitwise fn : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkept : S_drop op = false)
    (hsafe : ∀ d, (maskedNatFree v S_drop).decl op = some d → d.Safe)
    (hparams : ∀ d, (maskedNatFree v S_drop).decl op = some d → d.params = [])
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.bitwise_function v.en.t v.en.env op bitwise).eval
      (Twin.Body.Kernel.native.bitwise_function v.en.t v.en.env op bitwise).entry q =
      .ok (some fn, rest)) :
    ∃ fnE : Expr L.ζ 0 0, VRead L v S_drop g K₀ List.nil .nil fn fnE := by
  obtain ⟨rows, st⟩ := hst.vs
  have hsrc := Leap.Host.Transfer.native.bitwise_function_src st.store.terms.store.packed
    st.store.terms.store.extra st.envOK.declsFlat legal hcall
  obtain ⟨d, val, hints, head, empty, hrow, hkind, happ, _⟩ :=
    Layered.Check.bitwise_function_row st.store.terms.store st.envOK.table hsrc
  have hdeclPhys : (natFreeWorld v.en.t v.en.env v.en.known).decl op = some (Layered.Check.declInfo d) := by
    rw [natFreeWorld_eq_natFree_engineWorld st.envOK.table]
    change (Layered.Check.engineWorld v.en).decl op = _
    rw [Layered.Check.engineWorld_decl_rows st.envOK.table, hrow]; rfl
  have hdeclMask : (maskedNatFree v S_drop).decl op = some (Layered.Check.declInfo d) := by
    simpa [maskedNatFree, Layered.Check.maskWorld, hkept] using hdeclPhys
  have hdSafe : (Layered.Check.declInfo d).Safe := hsafe _ hdeclMask
  have hdParams : (Layered.Check.declInfo d).params = [] := hparams _ hdeclMask
  obtain ⟨_, _, _, _, hAgW⟩ := hW.world
  have hvalClean := hW.subClosed₀.decl_def_clean op _ val hints hdeclMask hdSafe (by simp [Layered.Check.declInfo, hkind])
  obtain ⟨occ, hres⟩ := hAgW.resolvesSafeFoot op _ (cfootprint_of_known_eq.mpr hfoot) hdeclMask hdSafe
  obtain ⟨rc, hnd, ty₀, u, _, _, _, _, _, hdef, _, _, _, _⟩ := hAgW.declSound op _ occ hdeclMask hres
  obtain ⟨v₀, hvDen, hvProj, hvTyped, _⟩ := hdef val hints (by simp [Layered.Check.declInfo, hkind]) hdSafe
  have havVal : ∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) val i := fun i =>
    exprDenotes_avoids (L := withTerms L v.en.t) (W := natFreeWorld v.en.t v.en.env v.en.known)
      (fun _ => rfl) hvDen i (Nat.zero_le i)
  have hden0 : ∃ v0 : Expr L.ζ 0 0,
      ExprDenotes L.E .all L.B (termCell v.en.t.scope) L.srcLevels List.nil List.nodup_nil .nil (fun _ => none) val v0 ∧
      ExprProjTeleOK L.E L.B (termCell v.en.t.scope) val v0 ∧
      ∃ T0, L.E[.nil] ⊢ v0 : T0 := by
    have hcast : ∀ (ps0 : List U32) (hnd0 : ps0.Nodup) (ty0 v0 : Expr L.ζ ps0.length 0),
        ps0 = [] →
        ExprDenotes L.E .all L.B (termCell v.en.t.scope) L.srcLevels ps0 hnd0 .nil (fun _ => none) val v0 →
        ExprProjTeleOK L.E L.B (termCell v.en.t.scope) val v0 →
        (L.E[.nil] ⊢ v0 : ty0) →
        ∃ v1 : Expr L.ζ 0 0,
          ExprDenotes L.E .all L.B (termCell v.en.t.scope) L.srcLevels List.nil List.nodup_nil .nil (fun _ => none) val v1 ∧
          ExprProjTeleOK L.E L.B (termCell v.en.t.scope) val v1 ∧
          ∃ T0, L.E[.nil] ⊢ v1 : T0 := by
      rintro _ _ ty0 v0 rfl h1 h2 h3
      exact ⟨v0, h1, h2, ty0, h3⟩
    exact hcast _ hnd ty₀ v₀ hdParams hvDen hvProj hvTyped
  obtain ⟨v0, hv0Den, hv0Proj, T0, hv0Typed⟩ := hden0
  cases hv0Den with
  | app hc hf ha =>
    rw [happ] at hc; cases hc
    rename_i headE fnE
    have hfnProj : ExprProjTeleOK L.E L.B (termCell v.en.t.scope) fn fnE := by
      cases hv0Proj with
      | app hc' _ hp => rw [happ] at hc'; cases hc'; exact hp
      | const hc' | natLit hc' | strLit hc' => rw [happ] at hc'; cases hc'
    obtain ⟨A, B, _, hfnTyped, _⟩ := Defeq.app_inv hv0Typed
    have hClosedProj : VClosedProj L (termCell v.en.t.scope) fn fnE :=
      .closedTyped (E₀ := fnE) (T := A)
        ((Expr.rename_id fnE).symm.trans (congrArg (Expr.rename · fnE) (funext fun x : Fin 0 => x.elim0)))
        ha hfnProj hfnTyped
    refine ⟨fnE, List.nodup_nil, by simp, fun i => ?_, fun c hc => ?_, fun hs => ?_, ha, hfnProj, hClosedProj⟩
    · cases havVal i with
      | app hc1 _ ha1 => change termCell v.en.t.scope _ = _ at hc1; rw [happ] at hc1; cases hc1; exact ha1
      | bound hc1 _ | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1 | lam hc1 _ _ | pi hc1 _ _ | letE hc1 _ _ _ | proj hc1 _ =>
        change termCell v.en.t.scope _ = _ at hc1; rw [happ] at hc1; cases hc1
    · have hcVal : CTermNames (maskedNatFree v S_drop).node val c := .appR happ hc
      exact ⟨.step hfoot (.defVal hdeclMask hdSafe (show (Layered.Check.declInfo d).kind = .Definition val hints from hkind) hcVal),
        hvalClean.1 c hcVal⟩
    · exact hvalClean.2.2 (.appR happ hs)
  | bound _ hc | free hc _ | sort hc _ | const hc _ _ _ _ | natLit hc _ | strLit hc _ | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ _ _ _ _ _ =>
    rw [happ] at hc; cases hc


/-! ### 6. `euclid_schemas`, `gcd`, `bits_schemas`, `bits_function_schemas`, and `bitwise` -/

private theorem v_step_context_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {f : native.Fuel}
    {ctx : Array (U32 × U32) 3#usize} {args : Array U32 3#usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hnext : v.next.val + 8 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.step_context v x f).eval
      (Twin.Body.Kernel.native.Verifier.step_context v x f).entry q = .ok (((ctx, args), w), rest)) :
    ∃ (pm m pn n pr r nat rt : U32),
      VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 8 ∧
      ctx = Array.make 3#usize ([(pm, nat), (pn, nat), (pr, rt)]) ∧
      args = Array.make 3#usize ([m, n, r]) ∧
      (∀ pr ∈ ctx.val, pr.2.val < Leap.Refinement.Terms.termLen w.en.t.scope) ∧
      (∀ a ∈ args.val, a.val < Leap.Refinement.Terms.termLen w.en.t.scope) := by
  rw [Twin.Body.Kernel.native.Verifier.step_context.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨pm, m⟩, v2⟩, _, hh1, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨pn, n⟩, v3⟩, _, hh2, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨⟨pr, r⟩, v4⟩, _, hh3, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨mn, v5⟩, _, hmn, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨rt, v6⟩, _, hrt, _, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨hRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hctxEq, hargsEq⟩ := Prod.mk.inj hRes
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hmB⟩ := v_hole_rawP hst1 (by rw [hn1]; omega) l1 hh1
  obtain ⟨hst3, hx3, hn3, hnB⟩ := v_hole_rawP hst2 (by rw [hn2, hn1]; omega) l2 hh2
  obtain ⟨hst4, hx4, hn4, hrB⟩ := v_hole_rawP hst3 (by rw [hn3, hn2, hn1]; omega) l3 hh3
  have hx14 := ((hx1.trans hx2).trans hx3).trans hx4
  obtain ⟨hst5, hx5, hn5, hmnB, -⟩ := v_pair_rawP hst4 (hst.vworld_mono hW hx14)
    (termLen_mono_of_vext hst2 hst4 (hx3.trans hx4) hmB) (termLen_mono_of_vext hst3 hst4 hx4 hnB) l4 hmn
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrtB⟩ := v_rec_ty_rawP hst5 (hst.vworld_mono hW hx15) hmnB
    (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hrt
  refine ⟨pm, m, pn, n, pr, r, nat, rt, hst6, hx15.trans hx6,
    by rw [hn6, hn5, hn4, hn3, hn2, hn1], hctxEq.symm, hargsEq.symm, ?_, ?_⟩
  · intro pr0 hpr0
    rw [← hctxEq] at hpr0
    have h1 : pr0 = (pm, nat) ∨ pr0 = (pn, nat) ∨ pr0 = (pr, rt) := by simpa [Array.make] using hpr0
    rcases h1 with rfl | rfl | rfl
    · exact termLen_mono_of_vext hst1 hst6 ((((hx2.trans hx3).trans hx4).trans hx5).trans hx6) (hrN.lt hst1)
    · exact termLen_mono_of_vext hst1 hst6 ((((hx2.trans hx3).trans hx4).trans hx5).trans hx6) (hrN.lt hst1)
    · exact hrtB
  · intro a ha
    rw [← hargsEq] at ha
    have h1 : a = m ∨ a = n ∨ a = r := by simpa [Array.make] using ha
    rcases h1 with rfl | rfl | rfl
    · exact termLen_mono_of_vext hst2 hst6 (((hx3.trans hx4).trans hx5).trans hx6) hmB
    · exact termLen_mono_of_vext hst3 hst6 ((hx4.trans hx5).trans hx6) hnB
    · exact termLen_mono_of_vext hst4 hst6 (hx5.trans hx6) hrB

private theorem v_step_abstraction_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {vars : Array (U32 × U32) 3#usize} {body i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hvars : ∀ pr ∈ vars.val, pr.2.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hbody : body.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.step_abstraction v vars body).eval
      (Twin.Body.Kernel.native.Verifier.step_abstraction v vars body).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.step_abstraction.eq_body] at hcall
  obtain ⟨⟨pm, _⟩, _, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨_, nat⟩, h0, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨pn, _⟩, _, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨pr, _⟩, _, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨_, rt⟩, h2, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨e, v1⟩, _, hlam1, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨e1, v2⟩, _, hlam2, l2, hcall⟩ := body_bind_legal l1 hcall
  have hnatB := hvars _ (Layered.Check.array_index_mem h0)
  have hrtB := hvars _ (Layered.Check.array_index_mem h2)
  obtain ⟨hst1, hx1, hn1, heB, -⟩ := v_lam_rawP hst hrtB hbody legal hlam1
  obtain ⟨hst2, hx2, hn2, he1B, -⟩ := v_lam_rawP hst1 (termLen_mono_of_vext hst hst1 hx1 hnatB) heB l1 hlam2
  obtain ⟨hst3, hx3, hn3, hiB, -⟩ := v_lam_rawP hst2 (termLen_mono_of_vext hst hst2 (hx1.trans hx2) hnatB) he1B l2 hcall
  exact ⟨hst3, (hx1.trans hx2).trans hx3, by rw [hn3, hn2, hn1], hiB⟩

private theorem v_unfolds_to_fix_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {x : native.Fix} {f : native.Fuel} {op gv body : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hg : gv.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hbody : body.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 35 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.unfolds_to_fix v x f op gv body).eval
      (Twin.Body.Kernel.native.Verifier.unfolds_to_fix v x f op gv body).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 35 := by
  rw [Twin.Body.Kernel.native.Verifier.unfolds_to_fix.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨fty, v2⟩, _, hfty, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨o1, v3⟩, _, hty1, l3, hcall⟩ := body_bind_legal l2 hcall
  cases o1 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hftyB⟩ := v_fun_ty_rawP hst1 (hst.vworld_mono hW hx1) (by rw [hn1]; omega) l1 hfty
  have hx12 := hx1.trans hx2
  obtain ⟨G3, hst3, hx3, hn3⟩ := v_typed_rawP hst2 hftyB (termLen_mono_of_vext hst hst2 hx12 hg)
    (fun pr hpr => by simp [Array.to_slice, Std.Array.empty] at hpr) l2 hty1
  have hx13 := hx12.trans hx3
  have hn3' : v3.next.val = v.next.val + 6 := by rw [hn3, hn2, hn1]
  -- Check 2 (9 holes -> 15)
  obtain ⟨⟨futy, v4⟩, _, hfuty, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨lhs1, v5⟩, _, hopl1, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨rhs1, v6⟩, _, hgol1, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o2, v7⟩, _, hh2, l7, hcall⟩ := body_bind_legal l6 hcall
  cases o2 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨hst4, hx4, hn4, hfutyB⟩ := v_fuel_ty_rawP hst3 (hst.vworld_mono hW hx13) (by omega) l3 hfuty
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hlhs1B⟩ := v_op_lam_rawP hst4 (hst.vworld_mono hW hx14) (by rw [hn4]; omega) l4 hopl1
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, hrhs1B⟩ := v_go_lam_rawP hst5 (hst.vworld_mono hW hx15)
    (termLen_mono_of_vext' hst hst5 hx15 hg) (by rw [hn5, hn4]; omega) l5 hgol1
  obtain ⟨G7, hst7, hx7, hn7⟩ := v_holds_rawP hst6
    (termLen_mono_of_vext hst4 hst6 (hx5.trans hx6) hfutyB)
    (termLen_mono_of_vext hst5 hst6 hx6 hlhs1B) hrhs1B
    (fun pr hpr => by simp [Array.to_slice, Std.Array.empty] at hpr) l6 hh2
  have hx17 := (hx15.trans hx6).trans hx7
  have hn7' : v7.next.val = v.next.val + 15 := by rw [hn7, hn6, hn5, hn4, hn3']
  -- Check 3 (5 holes -> 20)
  obtain ⟨⟨⟨pm, m⟩, v8⟩, _, hh_m, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨⟨pn, n⟩, v9⟩, _, hh_n, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨⟨pp, p⟩, v10⟩, _, hh_p, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨⟨st, v11⟩, _, hst0, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨⟨ol, v12⟩, _, hopl2, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨lhs2, v13⟩, _, happ2, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨⟨rhs2, v14⟩, _, happ3, l14, hcall⟩ := body_bind_legal l13 hcall
  obtain ⟨s3, hs3, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨o3, v15⟩, _, hh3, l15, hcall⟩ := body_bind_legal l14 hcall
  cases o3 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨hst8, hx8, hn8, hmB⟩ := v_hole_rawP hst7 (by omega) l7 hh_m
  obtain ⟨hst9, hx9, hn9, hnB⟩ := v_hole_rawP hst8 (by rw [hn8]; omega) l8 hh_n
  obtain ⟨hst10, hx10, hn10, hpB⟩ := v_hole_rawP hst9 (by rw [hn9, hn8]; omega) l9 hh_p
  obtain ⟨hst11, hx11, hn11, hstB⟩ := v_start_rawP hst10 (termLen_mono_of_vext hst8 hst10 (hx9.trans hx10) hmB) l10 hst0
  have hx7_11 := ((hx8.trans hx9).trans hx10).trans hx11
  have hx1_11 := hx17.trans hx7_11
  obtain ⟨hst12, hx12, hn12, holB⟩ := v_op_lam_rawP hst11 (hst.vworld_mono hW hx1_11)
    (by rw [hn11, hn10, hn9, hn8]; omega) l11 hopl2
  obtain ⟨hst13, hx13', hn13, hlhs2B, -⟩ := v_app_rawP hst12 holB (fun z hz => by
    have h1 : z = m ∨ z = n ∨ z = p := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl
    · exact termLen_mono_of_vext hst8 hst12 (((hx9.trans hx10).trans hx11).trans hx12) hmB
    · exact termLen_mono_of_vext hst9 hst12 ((hx10.trans hx11).trans hx12) hnB
    · exact termLen_mono_of_vext hst10 hst12 (hx11.trans hx12) hpB) l12 happ2
  obtain ⟨hst14, hx14', hn14, hrhs2B, -, -⟩ := v_app2_rawP hst13
    (termLen_mono_of_vext hst8 hst13 ((((hx9.trans hx10).trans hx11).trans hx12).trans hx13') hmB)
    (termLen_mono_of_vext hst9 hst13 (((hx10.trans hx11).trans hx12).trans hx13') hnB) l13 happ3
  have hx7_14 := ((hx7_11.trans hx12).trans hx13').trans hx14'
  have hx1_14 : VExt v1 v14 :=
    (((hx2.trans hx3).trans (((hx4.trans hx5).trans hx6).trans hx7))).trans hx7_14
  have hN14 := termLen_mono_of_vext' hst1 hst14 hx1_14 (hrN.lt hst1)
  obtain ⟨G15, hst15, hx15', hn15⟩ := v_holds_rawP hst14 hN14 (termLen_mono_of_vext hst13 hst14 hx14' hlhs2B) hrhs2B
    (fun pr hpr => by
      have h1 : pr = (pm, nat) ∨ pr = (pn, nat) ∨ pr = (pp, st) := by simpa [Array.to_slice, Array.make] using hpr
      rcases h1 with rfl | rfl | rfl
      · exact hN14
      · exact hN14
      · exact termLen_mono_of_vext hst11 hst14 ((hx12.trans hx13').trans hx14') hstB) l14 hh3
  have hx1_15 := (hx17.trans hx7_14).trans hx15'
  have hn15' : v15.next.val = v.next.val + 20 := by
    rw [hn15, hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7']
  -- Check 4 (15 holes -> 35)
  obtain ⟨⟨sty, v16⟩, _, hsty, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨sl, v17⟩, _, hsl, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨s4, hs4, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨hst16, hx16', hn16, hstyB⟩ := v_step_ty_rawP hst15 (hst.vworld_mono hW hx1_15) (by omega) l15 hsty
  have hx1_16 := hx1_15.trans hx16'
  obtain ⟨hst17, hx17', hn17, hslB⟩ := v_step_lam_rawP hst16 (hst.vworld_mono hW hx1_16)
    (termLen_mono_of_vext' hst hst16 hx1_16 hg) (by rw [hn16]; omega) l16 hsl
  have hx1_17 := hx1_16.trans hx17'
  obtain ⟨G18, hst18, hx18', hn18⟩ := v_holds_rawP hst17
    (termLen_mono_of_vext hst16 hst17 hx17' hstyB) hslB
    (termLen_mono_of_vext' hst hst17 hx1_17 hbody)
    (fun pr hpr => by simp [Array.to_slice, Std.Array.empty] at hpr) l17 hcall
  exact ⟨G18, hst18, hx1_17.trans hx18', by rw [hn18, hn17, hn16, hn15']⟩

/-! #### 6a. `euclid_schemas` and `gcd` -/

private theorem v_euclid_call_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {e : native.Euclid} {m n r h i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hm : m.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hn : n.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hr : r.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hh : h.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.euclid_call v e m n r h).eval
      (Twin.Body.Kernel.native.Verifier.euclid_call v e m n r h).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) e.modulo 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) e.proof 0 i := by
  rw [Twin.Body.Kernel.native.Verifier.euclid_call.eq_body] at hcall
  obtain ⟨⟨nm, v1⟩, _, hnm, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨next, v2⟩, _, hnext0, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨pc, v3⟩, _, hpc, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨lem, v4⟩, _, hlem, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨hst1, hx1, hn1, hnmB, hscMod, -⟩ := v_app2_rawP hst hn hm legal hnm
  obtain ⟨hst2, hx2, hn2, hnextB, -, hpropPair⟩ := v_pair_rawP hst1 (hst.vworld_mono hW hx1)
    hnmB (termLen_mono_of_vext hst hst1 hx1 hm) l1 hnext0
  have hscMod2 := hpropPair _ 0 hscMod
  obtain ⟨hst3, hx3, hn3, hpcB, hscPrf⟩ := v_c_rawP hst2 l2 hpc
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨hst4, hx4, hn4, hlemB, hscLem⟩ := v_app_rawP hst3 hpcB (fun z hz => by
    have h1 : z = m ∨ z = n ∨ z = h := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl
    · exact termLen_mono_of_vext hst hst3 hx13 hm
    · exact termLen_mono_of_vext hst hst3 hx13 hn
    · exact termLen_mono_of_vext hst hst3 hx13 hh) l3 hlem
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hiB, hscApp⟩ := v_app_rawP hst4 (termLen_mono_of_vext hst hst4 hx14 hr) (fun z hz => by
    have h1 : z = next ∨ z = lem := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl
    · exact termLen_mono_of_vext hst2 hst4 (hx3.trans hx4) hnextB
    · exact hlemB) l4 hcall
  exact ⟨hst5, hx14.trans hx5, by rw [hn5, hn4, hn3, hn2, hn1], hiB,
    hscApp _ 0 (.inr ⟨next, by simp [Array.to_slice, Array.make],
      schemaConstArity_mono (fun j z hz => (hx3.trans hx4).cells j.val z hz) hscMod2⟩),
    hscApp _ 0 (.inr ⟨lem, by simp [Array.to_slice, Array.make], hscLem _ 0 (.inl hscPrf)⟩)⟩

private theorem v_euclid_on_false_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {e : native.Euclid} {m n r i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hm : m.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hn : n.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hr : r.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.euclid_on_false v e m n r).eval
      (Twin.Body.Kernel.native.Verifier.euclid_on_false v e m n r).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) e.modulo 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) e.proof 0 i := by
  rw [Twin.Body.Kernel.native.Verifier.euclid_on_false.eq_body] at hcall
  obtain ⟨⟨zero, v1⟩, _, hzero, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨ph, h⟩, v2⟩, _, hh, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨m0, v3⟩, _, hm0, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨dom, v4⟩, _, hdom, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨body, v5⟩, _, hbody, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨hst1, hx1, hn1, hrZ⟩ := v_litP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hzero
  obtain ⟨hst2, hx2, hn2, hhB⟩ := v_hole_rawP hst1 (by rw [hn1]; omega) l1 hh
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hm0B⟩ := v_eq_nat_rawP hst2 (termLen_mono_of_vext hst hst2 hx12 hm)
    (termLen_mono_of_vext hst1 hst2 hx2 (hrZ.lt hst1)) l2 hm0
  obtain ⟨hst4, hx4, hn4, hdomB⟩ := v_not_rawP hst3 hm0B l3 hdom
  have hx14 := (hx12.trans hx3).trans hx4
  obtain ⟨hst5, hx5, hn5, hbodyB, hscMod, hscPrf⟩ := v_euclid_call_rawP hst4 (hst.vworld_mono hW hx14)
    (termLen_mono_of_vext hst hst4 hx14 hm) (termLen_mono_of_vext hst hst4 hx14 hn)
    (termLen_mono_of_vext hst hst4 hx14 hr) (termLen_mono_of_vext hst2 hst4 (hx3.trans hx4) hhB) l4 hbody
  obtain ⟨hst6, hx6, hn6, hiB, hscLam⟩ := v_lam_rawP hst5 (termLen_mono_of_vext hst4 hst5 hx5 hdomB) hbodyB l5 hcall
  exact ⟨hst6, (hx14.trans hx5).trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1], hiB,
    hscLam _ 0 hscMod, hscLam _ 0 hscPrf⟩

private theorem v_euclid_body_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {e : native.Euclid} {m n r i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hm : m.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hn : n.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hr : r.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.euclid_body v e m n r).eval
      (Twin.Body.Kernel.native.Verifier.euclid_body v e m n r).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) e.modulo 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) e.proof 0 i := by
  rw [Twin.Body.Kernel.native.Verifier.euclid_body.eq_body] at hcall
  obtain ⟨⟨zero, v1⟩, _, hzero, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨m0, v2⟩, _, hm0, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨d, v3⟩, _, hd, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨t, v4⟩, _, ht, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨f, v5⟩, _, hf, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨hst1, hx1, hn1, hrZ⟩ := v_litP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hzero
  obtain ⟨hst2, hx2, hn2, hm0B⟩ := v_eq_nat_rawP hst1 (termLen_mono_of_vext hst hst1 hx1 hm) (hrZ.lt hst1) l1 hm0
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hdB, -, -⟩ := v_app2_rawP hst2 (termLen_mono_of_vext hst hst2 hx12 hm)
    (termLen_mono_of_vext hst1 hst2 hx2 (hrZ.lt hst1)) l2 hd
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, htB, -⟩ := v_konst_rawP hst3 (termLen_mono_of_vext hst2 hst3 hx3 hm0B)
    (termLen_mono_of_vext hst hst3 hx13 hn) l3 ht
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hfB, hscMod, hscPrf⟩ := v_euclid_on_false_rawP hst4 (hst.vworld_mono hW hx14)
    (termLen_mono_of_vext hst hst4 hx14 hm) (termLen_mono_of_vext hst hst4 hx14 hn)
    (termLen_mono_of_vext hst hst4 hx14 hr) (by rw [hn4, hn3, hn2, hn1]; omega) l4 hf
  obtain ⟨hst6, hx6, hn6, hiB, hscDite⟩ := v_dite_rawP hst5
    (termLen_mono_of_vext hst2 hst5 ((hx3.trans hx4).trans hx5) hm0B)
    (termLen_mono_of_vext hst3 hst5 (hx4.trans hx5) hdB)
    (termLen_mono_of_vext hst4 hst5 hx5 htB) hfB l5 hcall
  exact ⟨hst6, (hx14.trans hx5).trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1], hiB,
    hscDite _ 0 (.inr (.inr (.inr hscMod))), hscDite _ 0 (.inr (.inr (.inr hscPrf)))⟩

private theorem v_euclid_lam_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {e : native.Euclid} {i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.euclid_lam v e).eval
      (Twin.Body.Kernel.native.Verifier.euclid_lam v e).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.euclid_lam.eq_body] at hcall
  obtain ⟨⟨⟨vars, a⟩, v1⟩, _, hsc, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨m, hmI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨n, hnI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨r, hrI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨body, v2⟩, _, hbody, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨pm, m', pn, n', pr, r', nat, rt, hst1, hx1, hn1, _, haEq, hvarsB, haB⟩ :=
    v_step_context_rawP hst hW (by omega) legal hsc
  subst haEq
  have hmB : m.val < Leap.Refinement.Terms.termLen v1.en.t.scope := haB m (by
    have h1 : m' = m := by simpa [Array.index_usize, Array.make] using hmI
    rw [← h1]; simp [Array.make])
  have hnB : n.val < Leap.Refinement.Terms.termLen v1.en.t.scope := haB n (by
    have h1 : n' = n := by simpa [Array.index_usize, Array.make] using hnI
    rw [← h1]; simp [Array.make])
  have hrB : r.val < Leap.Refinement.Terms.termLen v1.en.t.scope := haB r (by
    have h1 : r' = r := by simpa [Array.index_usize, Array.make] using hrI
    rw [← h1]; simp [Array.make])
  obtain ⟨hst2, hx2, hn2, hbodyB, -, -⟩ := v_euclid_body_rawP hst1 (hst.vworld_mono hW hx1) hmB hnB hrB
    (by rw [hn1]; omega) l1 hbody
  obtain ⟨hst3, hx3, hn3, hiB⟩ := v_step_abstraction_rawP hst2
    (fun pr0 hpr0 => termLen_mono_of_vext hst1 hst2 hx2 (hvarsB pr0 hpr0)) hbodyB l2 hcall
  exact ⟨hst3, (hx1.trans hx2).trans hx3, by rw [hn3, hn2, hn1], hiB⟩

/-- Extract `DenotesHead` for `e.modulo`@0 and `e.proof`@0 from Check 1 of `euclid_schemas`. -/
private theorem euclid_schemas_headsP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {e : native.Euclid} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfMod : CFootprint (maskedNatFree v S_drop) g K₀ e.modulo) (hkMod : S_drop e.modulo = false)
    (hfPrf : CFootprint (maskedNatFree v S_drop) g K₀ e.proof) (hkPrf : S_drop e.proof = false)
    (hnext : v.next.val + 18 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.euclid_schemas v e).eval
      (Twin.Body.Kernel.native.Verifier.euclid_schemas v e).entry q = .ok ((some (), w), rest)) :
    ∃ modH prfH, DenotesHead L e.modulo 0 modH ∧ DenotesHead L e.proof 0 prfH := by
  rw [Twin.Body.Kernel.native.Verifier.euclid_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨zero, v2⟩, _, hzero, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨ctx, a⟩, v3⟩, _, hsc, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨m, hmI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨n, hnI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨r, hrI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨body, v4⟩, _, hlam, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨lhs, v5⟩, _, hlhs, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨rhs, v6⟩, _, hrhs, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o1, v7⟩, _, hh1, _, hcall⟩ := body_bind_legal l6 hcall
  cases o1 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, _⟩ := v_litP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hzero
  have hx12 := hx1.trans hx2
  obtain ⟨pm, m', pn, n', pr, r', nat', rt', hst3, hx3, hn3, _, haEq, hctxB, haB⟩ :=
    v_step_context_rawP hst2 (hst.vworld_mono hW hx12) (by rw [hn2, hn1]; omega) l2 hsc
  subst haEq
  have hmB : m.val < Leap.Refinement.Terms.termLen v3.en.t.scope := haB m (by
    have h1 : m' = m := by simpa [Array.index_usize, Array.make] using hmI
    rw [← h1]; simp [Array.make])
  have hnB : n.val < Leap.Refinement.Terms.termLen v3.en.t.scope := haB n (by
    have h1 : n' = n := by simpa [Array.index_usize, Array.make] using hnI
    rw [← h1]; simp [Array.make])
  have hrB : r.val < Leap.Refinement.Terms.termLen v3.en.t.scope := haB r (by
    have h1 : r' = r := by simpa [Array.index_usize, Array.make] using hrI
    rw [← h1]; simp [Array.make])
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hbodyB⟩ := v_euclid_lam_rawP hst3 (hst.vworld_mono hW hx13)
    (by rw [hn3, hn2, hn1]; omega) l3 hlam
  obtain ⟨hst5, hx5, hn5, hlhsB, -⟩ := v_app_rawP hst4 hbodyB (fun z hz => by
    have h1 : z = m ∨ z = n ∨ z = r := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl
    · exact termLen_mono_of_vext hst3 hst4 hx4 hmB
    · exact termLen_mono_of_vext hst3 hst4 hx4 hnB
    · exact termLen_mono_of_vext hst3 hst4 hx4 hrB) l4 hlhs
  have hx35 := hx4.trans hx5
  have hx15 := hx13.trans hx35
  obtain ⟨hst6, hx6, hn6, hrhsB, hscMod, hscPrf⟩ := v_euclid_body_rawP hst5 (hst.vworld_mono hW hx15)
    (termLen_mono_of_vext hst3 hst5 hx35 hmB) (termLen_mono_of_vext hst3 hst5 hx35 hnB)
    (termLen_mono_of_vext hst3 hst5 hx35 hrB) (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hrhs
  have hx16 := hx15.trans hx6
  have hN6 := termLen_mono_of_vext hst1 hst6 ((((hx2.trans hx3).trans hx35).trans hx6)) (hrN.lt hst1)
  have hlhs6 := termLen_mono_of_vext hst5 hst6 hx6 hlhsB
  have hctx6 : ∀ pr0 ∈ ctx.to_slice.val, pr0.2.val < Leap.Refinement.Terms.termLen v6.en.t.scope := fun pr0 hpr0 =>
    termLen_mono_of_vext hst3 hst6 (hx35.trans hx6) (hctxB pr0 (by simpa [Array.to_slice] using hpr0))
  have hW6 := hst.vworld_mono hW hx16
  obtain ⟨modH, hmodH⟩ := holds_const_arityP hst6 hW6 (cfootprint_of_vext hfMod hx16) hkMod
    hN6 hlhs6 hrhsB hctx6 (.inr (.inr (.inl hscMod))) l6 hh1
  obtain ⟨prfH, hprfH⟩ := holds_const_arityP hst6 hW6 (cfootprint_of_vext hfPrf hx16) hkPrf
    hN6 hlhs6 hrhsB hctx6 (.inr (.inr (.inl hscPrf))) l6 hh1
  exact ⟨modH, prfH, hmodH, hprfH⟩

start_proof verifier_euclid_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {e : native.Euclid} {Lh : LogicHeads L.E} {Fh : FuelHeads L.E} {Xh : FixHeads L.E}
    {hMod hPrf : Expr L.ζ 0 0} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L e.l Lh) (hF : FuelMatch v S_drop g K₀ L e.f Fh)
    (hX : FixMatch v S_drop g K₀ L e.x Xh)
    (hfootMod : CFootprint (maskedNatFree v S_drop) g K₀ e.modulo) (hkeptMod : S_drop e.modulo = false)
    (hfootPrf : CFootprint (maskedNatFree v S_drop) g K₀ e.proof) (hkeptPrf : S_drop e.proof = false)
    (hModH : DenotesHead L e.modulo 0 hMod) (hPrfH : DenotesHead L e.proof 0 hPrf)
    (hnext : v.next.val + 44 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.euclid_schemas v e).eval
      (Twin.Body.Kernel.native.Verifier.euclid_schemas v e).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 44 ∧
      EuclidSchC P Lh Fh Xh hMod hPrf := by
  rw [Twin.Body.Kernel.native.Verifier.euclid_schemas.eq_body] at hcall
  -- Preamble + Check 1 (18 holes)
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨zero, v2⟩, _, hzero, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨ctx, a⟩, v3⟩, _, hsc, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨m, hmI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨n, hnI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨r, hrI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨body, v4⟩, _, hlam, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨lhs, v5⟩, _, hlhs, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨rhs, v6⟩, _, hrhs, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o1, v7⟩, _, hh1, l7, hcall2⟩ := body_bind_legal l6 hcall
  rcases o1 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall2; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrZ⟩ := v_litP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hzero
  have hx12 := hx1.trans hx2
  obtain ⟨pm, m', pn, n', pr, r', nat', rt', hst3, hx3, hn3, hctxEq, haEq, htele3, hrM3, hrN3, hrR3⟩ :=
    v_step_contextP hst2 (hst.vworld_mono hW hx12) (hX.of_vext hx12) (hF.of_vext hx12) (by rw [hn2, hn1]; omega) l2 hsc
  subst hctxEq; subst haEq
  have hmEq : m = m' := (by simpa [Array.index_usize, Array.make] using hmI : m' = m).symm
  have hnEq : n = n' := (by simpa [Array.index_usize, Array.make] using hnI : n' = n).symm
  have hrEq : r = r' := (by simpa [Array.index_usize, Array.make] using hrI : r' = r).symm
  subst hmEq; subst hnEq; subst hrEq
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hrLam4_0⟩ := v_euclid_lamP hst3
    (hst.vworld_mono hW hx13) (hL.of_vext hx13) (hF.of_vext hx13) (hX.of_vext hx13)
    (cfootprint_of_vext hfootMod hx13) hkeptMod hModH (cfootprint_of_vext hfootPrf hx13) hkeptPrf hPrfH
    (by rw [hn3, hn2, hn1]; omega) l3 hlam
  have hrLam4 : VRead L v4 S_drop g K₀ ([pm, pn, pr]) (Xh.stepCtx P Fh) body
      (EuclidHeads.lam P Lh Fh Xh hMod hPrf) :=
    hrLam4_0.wkClosedEq (Xh.stepCtx P Fh) hrM3.1 (fun q hq => Nat.lt_of_lt_of_le (hrM3.2.1 q hq) hx4.nextLe)
      (e1 := EuclidHeads.lam P Lh Fh Xh hMod hPrf)
  obtain ⟨hst5, hx5, hn5, hrLhs5⟩ := v_app3sP hst4 hrLam4 (hrM3.mono hx4) (hrN3.mono hx4) (hrR3.mono hx4) l4 hlhs
  revert l5 hrhs l6 hh1 l7 hcall2 hn1 hrN hx2 hn2 hrZ hx12 hx3 hn3 htele3 hrM3 hrN3 hrR3 hx13 hx4 hn4 hst5 hx5
    hn5 hrLhs5

resume_proof verifier_euclid_schemas_soundP_parts := by
  have hx35 := hx4.trans hx5
  have hx15 := hx13.trans hx35
  obtain ⟨hst6, hx6, hn6, hrRhs6⟩ := v_euclid_bodyP hst5 (hst.vworld_mono hW hx15)
    (hL.of_vext hx15) (hX.of_vext hx15)
    (cfootprint_of_vext hfootMod hx15) hkeptMod hModH (cfootprint_of_vext hfootPrf hx15) hkeptPrf hPrfH
    (hrM3.mono hx35) (hrN3.mono hx35) (hrR3.mono hx35)
    (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hrhs
  have hx36 := hx35.trans hx6
  have hx16 := hx13.trans hx36
  have hrN6 : VRead L v6 S_drop g K₀ ([pm, pn, pr]) (Xh.stepCtx P Fh) nat P.N :=
    (hrN.mono ((hx2.trans hx3).trans hx36)).wkClosedEq (Xh.stepCtx P Fh) hrM3.1
      (fun q hq => Nat.lt_of_lt_of_le (hrM3.2.1 q hq) hx36.nextLe)
  revert hx15 hst6 hx6 hn6 hrRhs6 hx36 hx16 hrN6

resume_proof verifier_euclid_schemas_soundP_parts := by
  obtain ⟨G7, hst7, hx7, hn7, hBodyBeta⟩ := holds_listCheck hst6 (hst.vworld_mono hW hx16)
    (Γ := Xh.stepCtx P Fh) (by rfl) (by rfl) (htele3.mono hx36) (by exact hrN6) (by exact hrLhs5.mono hx6) (by exact hrRhs6) l6 hh1 rfl
  have hx17 := hx16.trans hx7
  have hn7' : v7.next.val = v.next.val + 18 := by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2 (9 holes -> 27): typed ctx1 (arrow (not (eq_nat m1 0)) nat) on_false
  obtain ⟨⟨⟨ctx1, a1⟩, v8⟩, _, hsc1, l8, hcall2⟩ := body_bind_legal l7 hcall2
  obtain ⟨m1, hm1I, hcall2⟩ := body_bind_lift_ok hcall2
  obtain ⟨n1, hn1I, hcall2⟩ := body_bind_lift_ok hcall2
  obtain ⟨r1, hr1I, hcall2⟩ := body_bind_lift_ok hcall2
  obtain ⟨⟨of1, v9⟩, _, hof1, l9, hcall2⟩ := body_bind_legal l8 hcall2
  obtain ⟨⟨m0, v10⟩, _, hm0, l10, hcall2⟩ := body_bind_legal l9 hcall2
  obtain ⟨⟨nm0, v11⟩, _, hnm0, l11, hcall2⟩ := body_bind_legal l10 hcall2
  obtain ⟨⟨ty, v12⟩, _, hty, l12, hcall2⟩ := body_bind_legal l11 hcall2
  obtain ⟨s2, hs2, hcall2⟩ := body_bind_lift_ok hcall2; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o2, v13⟩, _, hty2, l13, hcall3⟩ := body_bind_legal l12 hcall2
  rcases o2 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall3; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨pm1, m1', pn1, n1', pr1, r1', nat1, rt1, hst8, hx8, hn8, hctx1Eq, ha1Eq, htele8, hrM8, hrN8, hrR8⟩ :=
    v_step_contextP hst7 (hst.vworld_mono hW hx17) (hX.of_vext hx17) (hF.of_vext hx17) (by omega) l7 hsc1
  subst hctx1Eq; subst ha1Eq
  have hm1Eq : m1 = m1' := (by simpa [Array.index_usize, Array.make] using hm1I : m1' = m1).symm
  have hn1Eq : n1 = n1' := (by simpa [Array.index_usize, Array.make] using hn1I : n1' = n1).symm
  have hr1Eq : r1 = r1' := (by simpa [Array.index_usize, Array.make] using hr1I : r1' = r1).symm
  subst hm1Eq; subst hn1Eq; subst hr1Eq
  revert hx7 hBodyBeta hx17 hn7' l8 hof1 l9 hm0 l10 hnm0 l11 hty l12 hty2 l13 hcall3 hst8 hx8 hn8 htele8 hrM8
    hrN8 hrR8

resume_proof verifier_euclid_schemas_soundP_parts := by
  have hx18 := hx17.trans hx8
  obtain ⟨hst9, hx9, hn9, hrOf9⟩ := v_euclid_on_falseP hst8 (hst.vworld_mono hW hx18)
    (hL.of_vext hx18) (hX.of_vext hx18)
    (cfootprint_of_vext hfootMod hx18) hkeptMod hModH (cfootprint_of_vext hfootPrf hx18) hkeptPrf hPrfH
    hrM8 hrN8 hrR8 (by rw [hn8]; omega) l8 hof1
  have hx19 := hx18.trans hx9
  have hx2_9 : VExt v2 v9 := ((hx3.trans hx36).trans hx7).trans (hx8.trans hx9)
  have hrZ9 : VRead L v9 S_drop g K₀ ([pm1, pn1, pr1]) (Xh.stepCtx P Fh) zero (P.L 0) :=
    (hrZ.mono hx2_9).wkClosedEq (Xh.stepCtx P Fh) hrM8.1 (fun q hq => Nat.lt_of_lt_of_le (hrM8.2.1 q hq) hx9.nextLe)
  obtain ⟨hst10, hx10, hn10, hrM0⟩ := v_eq_natP hst9 (hst.vworld_mono hW hx19) (hX.of_vext hx19)
    (hrM8.mono hx9) hrZ9 l9 hm0
  have hx1_10 := hx19.trans hx10
  obtain ⟨hst11, hx11, hn11, hrNm0⟩ := v_notP hst10 (hL.of_vext hx1_10) hrM0 l10 hnm0
  have hx8_11 := (hx9.trans hx10).trans hx11
  have hrN11 : VRead L v11 S_drop g K₀ ([pm1, pn1, pr1]) (Xh.stepCtx P Fh) nat P.N :=
    (hrN.mono ((hx2.trans hx2_9).trans (hx10.trans hx11))).wkClosedEq (Xh.stepCtx P Fh) hrM8.1
      (fun q hq => Nat.lt_of_lt_of_le (hrM8.2.1 q hq) hx8_11.nextLe)
  obtain ⟨hst12, hx12, hn12, hrTy12⟩ := v_arrowP hst11 hrNm0 hrN11 l11 hty
  have hx8_12 := hx8_11.trans hx12
  have hx1_12 := hx18.trans hx8_12
  revert hn9 hrOf9 hx2_9 hx10 hn10 hx11 hn11 hst12 hx12 hn12 hrTy12 hx8_12 hx1_12

resume_proof verifier_euclid_schemas_soundP_parts := by
  obtain ⟨G13, hst13, hx13, hn13, hOnFalseType⟩ := typed_listCheck hst12 (hst.vworld_mono hW hx1_12)
    (Γ := Xh.stepCtx P Fh) (by rfl) (by rfl) (htele8.mono hx8_12) (by exact hrTy12) (by exact hrOf9.mono ((hx10.trans hx11).trans hx12)) l12 hty2 rfl
  have hx1_13 := hx1_12.trans hx13
  have hn13' : v13.next.val = v.next.val + 27 := by rw [hn13, hn12, hn11, hn10, hn9, hn8, hn7']
  -- Check 3 (10 holes -> 37): holds (stepCtx.snoc (not (m = 0))) nat (app on_false [h]) (euclid_call m n r h)
  obtain ⟨⟨⟨ctx2, a2⟩, v14⟩, _, hsc2, l14, hcall3⟩ := body_bind_legal l13 hcall3
  obtain ⟨m2, hm2I, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨n2, hn2I, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨r2, hr2I, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨⟨⟨ph, h⟩, v15⟩, _, hh_h, l15, hcall3⟩ := body_bind_legal l14 hcall3
  obtain ⟨⟨of2, v16⟩, _, hof2, l16, hcall3⟩ := body_bind_legal l15 hcall3
  obtain ⟨s3, hs3, hcall3⟩ := body_bind_lift_ok hcall3; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨lhs1, v17⟩, _, hlhs1, l17, hcall3⟩ := body_bind_legal l16 hcall3
  obtain ⟨⟨rhs1, v18⟩, _, hrhs1, l18, hcall3⟩ := body_bind_legal l17 hcall3
  obtain ⟨⟨m01, v19⟩, _, hm01, l19, hcall3⟩ := body_bind_legal l18 hcall3
  revert hst13 hx13 hOnFalseType hx1_13 hn13' hsc2 l14 hcall3 hm2I hn2I hr2I h hh_h l15 hof2 l16 hlhs1 l17
    hrhs1 l18 hm01 l19

resume_proof verifier_euclid_schemas_soundP_parts := by
  obtain ⟨⟨nm01, v20⟩, _, hnm01, l20, hcall3⟩ := body_bind_legal l19 hcall3
  obtain ⟨p0, hp0, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨p1, hp1, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨p2, hp2, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨s4, hs4, hcall3⟩ := body_bind_lift_ok hcall3; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨o3, v21⟩, _, hh3, l21, hcall4⟩ := body_bind_legal l20 hcall3
  rcases o3 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall4; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨pm2, m2', pn2, n2', pr2, r2', nat2, rt2, hst14, hx14, hn14, hctx2Eq, ha2Eq, htele14, hrM14, hrN14, hrR14⟩ :=
    v_step_contextP hst13 (hst.vworld_mono hW hx1_13) (hX.of_vext hx1_13) (hF.of_vext hx1_13) (by omega) l13 hsc2
  subst hctx2Eq; subst ha2Eq
  have hm2Eq : m2 = m2' := (by simpa [Array.index_usize, Array.make] using hm2I : m2' = m2).symm
  have hn2Eq : n2 = n2' := (by simpa [Array.index_usize, Array.make] using hn2I : n2' = n2).symm
  have hr2Eq : r2 = r2' := (by simpa [Array.index_usize, Array.make] using hr2I : r2' = r2).symm
  have hp0Eq : p0 = (pm2, nat2) := (by simpa [Array.index_usize, Array.make] using hp0 : (pm2, nat2) = p0).symm
  have hp1Eq : p1 = (pn2, nat2) := (by simpa [Array.index_usize, Array.make] using hp1 : (pn2, nat2) = p1).symm
  have hp2Eq : p2 = (pr2, rt2) := (by simpa [Array.index_usize, Array.make] using hp2 : (pr2, rt2) = p2).symm
  subst hm2Eq; subst hn2Eq; subst hr2Eq; subst hp0Eq; subst hp1Eq; subst hp2Eq
  let D3 := Lh.not (Xh.eqNat P (Model.Native.v (k := 3) 0) (P.L 0))
  obtain ⟨hst15, hx15, -, hfH, hn15, hlH, hrH15⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm2, pn2, pr2]) (Γ := Xh.stepCtx P Fh) (D := D3)
      hst14 ⟨hrM14.1, hrM14.2.1⟩ (by rw [hn14]; omega) l14 hh_h
  have hx1_15 := (hx1_13.trans hx14).trans hx15
  let Γ4 := (Xh.stepCtx P Fh).snoc D3
  have hrM15 : VRead L v15 S_drop g K₀ ([pm2, pn2, pr2, ph]) Γ4 m2 (Model.Native.v (k := 4) 0) :=
    VRead.wkVar (hrM14.mono hx15) hfH hlH Γ4
  have hrN15 : VRead L v15 S_drop g K₀ ([pm2, pn2, pr2, ph]) Γ4 n2 (Model.Native.v (k := 4) 1) :=
    VRead.wkVar (hrN14.mono hx15) hfH hlH Γ4
  have hrR15 : VRead L v15 S_drop g K₀ ([pm2, pn2, pr2, ph]) Γ4 r2 (Model.Native.v (k := 4) 2) :=
    VRead.wkVar (hrR14.mono hx15) hfH hlH Γ4
  have hrH15' : VRead L v15 S_drop g K₀ ([pm2, pn2, pr2, ph]) Γ4 h (Model.Native.v (k := 4) 3) := hrH15
  obtain ⟨hst16, hx16, hn16, hrOf16⟩ := v_euclid_on_falseP hst15 (hst.vworld_mono hW hx1_15)
    (hL.of_vext hx1_15) (hX.of_vext hx1_15)
    (cfootprint_of_vext hfootMod hx1_15) hkeptMod hModH (cfootprint_of_vext hfootPrf hx1_15) hkeptPrf hPrfH
    hrM15 hrN15 hrR15 (by rw [hn15, hn14]; omega) l15 hof2
  obtain ⟨hst17, hx17', hn17, hrLhs17⟩ := v_app1P hst16 hrOf16 (hrH15'.mono hx16) l16 hlhs1
  revert hnm01 l20 hh3 l21 hcall4 hx14 hn14 htele14 hrM14 hx15 hfH hn15 hlH hx1_15 hrM15 hrN15 hrR15 hrH15'
    hx16 hn16 hst17 hx17' hn17 hrLhs17 Γ4

resume_proof verifier_euclid_schemas_soundP_parts := by
  have hx15_17 := hx16.trans hx17'
  have hx1_17 := hx1_15.trans hx15_17
  obtain ⟨hst18, hx18', hn18, hrRhs18⟩ := v_euclid_callP hst17 (hst.vworld_mono hW hx1_17)
    (hX.of_vext hx1_17) (cfootprint_of_vext hfootMod hx1_17) hkeptMod hModH
    (cfootprint_of_vext hfootPrf hx1_17) hkeptPrf hPrfH
    (hrM15.mono hx15_17) (hrN15.mono hx15_17) (hrR15.mono hx15_17) (hrH15'.mono hx15_17) l17 hrhs1
  have hx14_18 := (hx15.trans hx15_17).trans hx18'
  have hx1_18 := hx1_17.trans hx18'
  have hx2_18 : VExt v2 v18 := ((((hx2_9.trans (hx10.trans hx11)).trans hx12).trans hx13).trans hx14).trans hx14_18
  have hrZ18_3 : VRead L v18 S_drop g K₀ ([pm2, pn2, pr2]) (Xh.stepCtx P Fh) zero (P.L 0) :=
    (hrZ.mono hx2_18).wkClosedEq (Xh.stepCtx P Fh) hrM14.1 (fun q hq => Nat.lt_of_lt_of_le (hrM14.2.1 q hq) hx14_18.nextLe)
  obtain ⟨hst19, hx19', hn19, hrM01⟩ := v_eq_natP hst18 (hst.vworld_mono hW hx1_18) (hX.of_vext hx1_18)
    (hrM14.mono hx14_18) hrZ18_3 l18 hm01
  have hx1_19 := hx1_18.trans hx19'
  obtain ⟨hst20, hx20, hn20, hrNm01⟩ := v_notP hst19 (hL.of_vext hx1_19) hrM01 l19 hnm01
  have hx14_20 := (hx14_18.trans hx19').trans hx20
  have hx1_20 := hx1_19.trans hx20
  have hlH20 : ph.val < v20.next.val := Nat.lt_of_lt_of_le hlH (((hx15_17.trans hx18').trans hx19').trans hx20).nextLe
  have htele20 : VTeles L v20 S_drop g K₀ ([(pm2, nat2), (pn2, nat2), (pr2, rt2), (ph, nm01)] : List (U32 × U32)) Γ4 :=
    VTeles.snoc (htele14.mono hx14_20) (by simpa using hfH) hlH20 hrNm01
  have hrN20 : VRead L v20 S_drop g K₀ ([pm2, pn2, pr2, ph]) Γ4 nat P.N :=
    (hrN.mono ((hx2.trans hx2_18).trans (hx19'.trans hx20))).wkClosedEq Γ4 hrH15'.1
      (fun q hq => Nat.lt_of_lt_of_le (hrH15'.2.1 q hq) (((hx15_17.trans hx18').trans hx19').trans hx20).nextLe)
  revert hx18' hn18 hrRhs18 hx2_18 hx19' hn19 hst20 hx20 hn20 hx1_20 htele20 hrN20

resume_proof verifier_euclid_schemas_soundP_parts := by
  obtain ⟨G21, hst21, hx21, hn21, hOnFalseBeta⟩ := holds_listCheck hst20 (hst.vworld_mono hW hx1_20)
    (Γ := Γ4) (by rfl) (by rfl) (htele20) (by exact hrN20) (by exact hrLhs17.mono ((hx18'.trans hx19').trans hx20)) (by exact hrRhs18.mono (hx19'.trans hx20)) l20 hh3 rfl
  have hx1_21 := hx1_20.trans hx21
  have hn21' : v21.next.val = v.next.val + 37 := by
    rw [hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14, hn13']
  -- Check 4 (7 holes -> 44): recLemmaType
  obtain ⟨⟨⟨pm3, m3⟩, v22⟩, _, hh_m3, l22, hcall4⟩ := body_bind_legal l21 hcall4
  obtain ⟨⟨⟨pn3, n3⟩, v23⟩, _, hh_n3, l23, hcall4⟩ := body_bind_legal l22 hcall4
  obtain ⟨⟨⟨ph1, h1⟩, v24⟩, _, hh_h1, l24, hcall4⟩ := body_bind_legal l23 hcall4
  obtain ⟨⟨m02, v25⟩, _, hm02, l25, hcall4⟩ := body_bind_legal l24 hcall4
  obtain ⟨⟨nm02, v26⟩, _, hnm02, l26, hcall4⟩ := body_bind_legal l25 hcall4
  obtain ⟨⟨pc, v27⟩, _, hpc, l27, hcall4⟩ := body_bind_legal l26 hcall4
  revert hst21 hx21 hOnFalseBeta hx1_21 hn21' hh_m3 l22 hcall4 hh_n3 l23 h1 hh_h1 l24 hm02 l25 hnm02 l26 hpc
    l27

resume_proof verifier_euclid_schemas_soundP_parts := by
  obtain ⟨s5, hs5, hcall4⟩ := body_bind_lift_ok hcall4; simp only [lift] at hs5; cases Result.ok_injective hs5
  obtain ⟨⟨lem, v28⟩, _, hlem, l28, hcall4⟩ := body_bind_legal l27 hcall4
  obtain ⟨⟨nm, v29⟩, _, hnm, l29, hcall4⟩ := body_bind_legal l28 hcall4
  obtain ⟨⟨next, v30⟩, _, hnext0, l30, hcall4⟩ := body_bind_legal l29 hcall4
  obtain ⟨⟨mn, v31⟩, _, hmn, l31, hcall4⟩ := body_bind_legal l30 hcall4
  obtain ⟨⟨a3, v32⟩, _, ha3, l32, hcall4⟩ := body_bind_legal l31 hcall4
  obtain ⟨⟨b3, v33⟩, _, hb3, l33, hcall4⟩ := body_bind_legal l32 hcall4
  obtain ⟨⟨ty1, v34⟩, _, hlt1, l34, hcall4⟩ := body_bind_legal l33 hcall4
  obtain ⟨s6, hs6, hcall4⟩ := body_bind_lift_ok hcall4; simp only [lift] at hs6; cases Result.ok_injective hs6
  obtain ⟨⟨o4, v35⟩, _, hty4, _, hcall4⟩ := body_bind_legal l34 hcall4
  rcases o4 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall4; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall4; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hst22, hx22, -, hf1', hn22, hl1', hrM22⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N)
      hst21 ⟨List.nodup_nil, by simp⟩ (by omega) l21 hh_m3
  obtain ⟨hst23, hx23, -, hf2', hn23, hl2', hrN23⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm3]) (Γ := tele1 P.N) (D := P.N)
      hst22 ⟨by simp, by simpa using hl1'⟩ (by rw [hn22]; omega) l22 hh_n3
  let Γ2 := tele2 P.N P.N
  let D4 := Lh.not (Xh.eqNat P (Model.Native.v (k := 2) 0) (P.L 0))
  let Γ3 := tele3 P.N P.N D4
  have hnd2' : ([pm3, pn3] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2', List.nodup_singleton _⟩
  obtain ⟨hst24, hx24, -, hf3', hn24, hl3', hrH24⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pm3, pn3]) (Γ := Γ2) (D := D4)
      hst23 ⟨hnd2', fun q hq => by simp at hq; rcases hq with rfl | rfl; exact Nat.lt_of_lt_of_le hl1' hx23.nextLe; exact hl2'⟩
      (by rw [hn23, hn22]; omega) l23 hh_h1
  have hx21_24 := (hx22.trans hx23).trans hx24
  have hx1_24 := hx1_21.trans hx21_24
  have hx2_24 : VExt v2 v24 := (((hx2_18.trans (hx19'.trans hx20)).trans hx21)).trans hx21_24
  have hrM2_24 : VRead L v24 S_drop g K₀ ([pm3, pn3]) Γ2 m3 (Model.Native.v (k := 2) 0) :=
    (VRead.wkVar (hrM22.mono hx23) hf2' hl2' Γ2).mono hx24
  have hrZ2_24 : VRead L v24 S_drop g K₀ ([pm3, pn3]) Γ2 zero (P.L 0) :=
    (hrZ.mono hx2_24).wkClosedEq Γ2 hnd2' (fun q hq => by
      simp at hq; rcases hq with rfl | rfl
      · exact Nat.lt_of_lt_of_le hl1' (hx23.trans hx24).nextLe
      · exact Nat.lt_of_lt_of_le hl2' hx24.nextLe)
  revert hlem l28 hnm l29 hnext0 l30 hmn l31 ha3 l32 hb3 l33 hlt1 l34 hty4 hn22 hl1' hx23 hf2' hn23 hl2' hrN23
    hst24 hx24 hf3' hn24 hl3' hrH24 hx1_24 hx2_24 hrM2_24 hrZ2_24 Γ3

resume_proof verifier_euclid_schemas_soundP_parts := by
  obtain ⟨hst25, hx25, hn25, hrM02⟩ := v_eq_natP hst24 (hst.vworld_mono hW hx1_24) (hX.of_vext hx1_24) hrM2_24 hrZ2_24 l24 hm02
  have hx1_25 := hx1_24.trans hx25
  obtain ⟨hst26, hx26, hn26, hrNm02⟩ := v_notP hst25 (hL.of_vext hx1_25) hrM02 l25 hnm02
  have hx24_26 := hx25.trans hx26
  have hx1_26 := hx1_25.trans hx26
  have hrM3_26 : VRead L v26 S_drop g K₀ ([pm3, pn3, ph1]) Γ3 m3 (Model.Native.v (k := 3) 0) :=
    VRead.wkVar (hrM2_24.mono hx24_26) hf3' (Nat.lt_of_lt_of_le hl3' hx24_26.nextLe) Γ3
  have hrN3_26 : VRead L v26 S_drop g K₀ ([pm3, pn3, ph1]) Γ3 n3 (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrN23.mono (hx24.trans hx24_26)) hf3' (Nat.lt_of_lt_of_le hl3' hx24_26.nextLe) Γ3
  have hrH3_26 : VRead L v26 S_drop g K₀ ([pm3, pn3, ph1]) Γ3 h1 (Model.Native.v (k := 3) 2) := hrH24.mono hx24_26
  obtain ⟨hst27, hx27, hn27, hrPc⟩ := v_cP (ps := [pm3, pn3, ph1]) (Γ := Γ3) hst26
    ⟨hrH3_26.1, hrH3_26.2.1⟩ (cfootprint_of_vext hfootPrf hx1_26) hkeptPrf hPrfH l26 hpc
  obtain ⟨hst28, hx28, hn28, hrLem⟩ := v_app3sP hst27 hrPc (hrM3_26.mono hx27) (hrN3_26.mono hx27) (hrH3_26.mono hx27) l27 hlem
  have hx26_28 := hx27.trans hx28
  have hx1_28 := hx1_26.trans hx26_28
  obtain ⟨hst29, hx29, hn29, hrNm⟩ := v_app2P hst28 (cfootprint_of_vext hfootMod hx1_28) hkeptMod hModH
    (hrN3_26.mono hx26_28) (hrM3_26.mono hx26_28) l28 hnm
  have hx26_29 := hx26_28.trans hx29
  have hx1_29 := hx1_28.trans hx29
  obtain ⟨hst30, hx30, hn30, hrNext⟩ := v_pairP hst29 (hst.vworld_mono hW hx1_29) (hX.of_vext hx1_29)
    hrNm (hrM3_26.mono hx26_29) l29 hnext0
  have hx26_30 := hx26_29.trans hx30
  have hx1_30 := hx1_29.trans hx30
  obtain ⟨hst31, hx31, hn31, hrMn⟩ := v_pairP hst30 (hst.vworld_mono hW hx1_30) (hX.of_vext hx1_30)
    (hrM3_26.mono hx26_30) (hrN3_26.mono hx26_30) l30 hmn
  have hx1_31 := hx1_30.trans hx31
  obtain ⟨hst32, hx32, hn32, hrA3⟩ := v_muP hst31 (hst.vworld_mono hW hx1_31) (hX.of_vext hx1_31)
    (hrNext.mono hx31) (by rw [hn31, hn30, hn29, hn28, hn27, hn26, hn25, hn24, hn23, hn22]; omega) l31 ha3
  have hx1_32 := hx1_31.trans hx32
  obtain ⟨hst33, hx33, hn33, hrB3⟩ := v_muP hst32 (hst.vworld_mono hW hx1_32) (hX.of_vext hx1_32)
    (hrMn.mono hx32) (by rw [hn32, hn31, hn30, hn29, hn28, hn27, hn26, hn25, hn24, hn23, hn22]; omega) l32 hb3
  have hx1_33 := hx1_32.trans hx33
  obtain ⟨hst34, hx34, hn34, hrTy1⟩ := v_ltP hst33 (hst.vworld_mono hW hx1_33) (hF.of_vext hx1_33) (hrA3.mono hx33) hrB3 l33 hlt1
  have hx26_34 := (((hx26_30.trans hx31).trans hx32).trans hx33).trans hx34
  have hx1_34 := hx1_33.trans hx34
  revert hn25 hn26 hrNm02 hx24_26 hn27 hn28 hrLem hx29 hn29 hx30 hn30 hx31 hn31 hx32 hn32 hx33 hn33 hst34 hx34
    hn34 hrTy1 hx26_34 hx1_34

finish_proof verifier_euclid_schemas_soundP_parts := by
  have hl1_34 : pm3.val < v34.next.val := Nat.lt_of_lt_of_le hl1' (((hx23.trans hx24).trans hx24_26).trans hx26_34).nextLe
  have hl2_34 : pn3.val < v34.next.val := Nat.lt_of_lt_of_le hl2' ((hx24.trans hx24_26).trans hx26_34).nextLe
  have hl3_34 : ph1.val < v34.next.val := Nat.lt_of_lt_of_le hl3' (hx24_26.trans hx26_34).nextLe
  have hrN34_0 := hrN.mono ((hx2.trans hx2_24).trans (hx24_26.trans hx26_34))
  have hrN34_1 : VRead L v34 S_drop g K₀ ([pm3]) (tele1 P.N) nat P.N :=
    hrN34_0.wkClosedEq (tele1 P.N) (List.nodup_singleton _) (by simpa using hl1_34)
  have htele34 : VTeles L v34 S_drop g K₀ ([(pm3, nat), (pn3, nat), (ph1, nm02)] : List (U32 × U32)) Γ3 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hl1_34 hrN34_0)
      (by simpa using hf2') hl2_34 hrN34_1) (by simpa using hf3') hl3_34 (hrNm02.mono hx26_34)
  obtain ⟨G35, hst35, hx35', hn35, hRecLem⟩ := typed_listCheck hst34 (hst.vworld_mono hW hx1_34)
    (Γ := Γ3) (by rfl) (by rfl) (htele34) (by exact hrTy1) (by exact hrLem.mono (((((hx29.trans hx30).trans hx31).trans hx32).trans hx33).trans hx34)) l34 hty4 rfl
  exact ⟨G35, hst35, hx1_34.trans hx35',
    by rw [hn35, hn34, hn33, hn32, hn31, hn30, hn29, hn28, hn27, hn26, hn25, hn24, hn23, hn22, hn21'],
    ⟨hBodyBeta, hOnFalseType, hOnFalseBeta, hRecLem⟩⟩

/-- Twin `Verifier.euclid_schemas` (`native.rs:1760-1802`, 44 holes) yields `EuclidSchC`. -/
theorem verifier_euclid_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {e : native.Euclid} {Lh : LogicHeads L.E} {Fh : FuelHeads L.E} {Xh : FixHeads L.E}
    {hMod hPrf : Expr L.ζ 0 0} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L e.l Lh) (hF : FuelMatch v S_drop g K₀ L e.f Fh)
    (hX : FixMatch v S_drop g K₀ L e.x Xh)
    (hfootMod : CFootprint (maskedNatFree v S_drop) g K₀ e.modulo) (hkeptMod : S_drop e.modulo = false)
    (hfootPrf : CFootprint (maskedNatFree v S_drop) g K₀ e.proof) (hkeptPrf : S_drop e.proof = false)
    (hModH : DenotesHead L e.modulo 0 hMod) (hPrfH : DenotesHead L e.proof 0 hPrf)
    (hnext : v.next.val + 44 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.euclid_schemas v e).eval
      (Twin.Body.Kernel.native.Verifier.euclid_schemas v e).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 44 ∧
      EuclidSchC P Lh Fh Xh hMod hPrf :=
  verifier_euclid_schemas_soundP_parts hst hW hL hF hX hfootMod hkeptMod hfootPrf hkeptPrf hModH hPrfH hnext legal hcall

start_proof verifier_gcd_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {c : native.Closure} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hheadOp : DenotesHead L op 0 hOp)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hSafeClos : ∀ text d row, native.Closure.get c text = .ok (some d) →
      (maskedNatFree v S_drop).decl d = some row → row.Safe)
    (hnext : v.next.val + 326 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.gcd v op v.en.env c).eval
      (Twin.Body.Kernel.native.Verifier.gcd v op v.en.env c).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, ∃ (Lh : LogicHeads L.E) (Fh : FuelHeads L.E) (Xh : FixHeads L.E),
      ∃ modId beqId hMod hPrf hG,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 326 ∧
      native.Closure.get c (toStr "Nat.mod") = Result.ok (some modId) ∧ DenotesHead L modId 0 hMod ∧
      native.Closure.get c (toStr "Nat.beq") = Result.ok (some beqId) ∧ DenotesHead L beqId 0 Xh.beq ∧
      FuelSchC P Fh ∧ FixSchC P B Lh Fh Xh ∧
      DecSchC P Lh (fun a b => Xh.eqNat P a b) Xh.decEqNat Xh.beq ∧
      DiteSchC P B Lh ∧ DecBoolSchC B Lh Xh.eq Xh.decEqBool ∧
      UnfoldSchC P Fh Xh hOp hG (EuclidHeads.lam P Lh Fh Xh hMod hPrf) ∧
      EuclidSchC P Lh Fh Xh hMod hPrf := by
  rw [Twin.Body.Kernel.native.Verifier.gcd.eq_body] at hcall
  obtain ⟨⟨o0, v1⟩, q1, hfc, l1, hcall⟩ := body_bind_legal legal hcall
  rcases o0 with _ | triple
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rcases triple with ⟨l, f, x⟩
  obtain ⟨o1, hgUn, hcall⟩ := body_bind_lift_ok hcall
  rcases o1 with _ | unary
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨o2, hgMod, hcall⟩ := body_bind_lift_ok hcall
  rcases o2 with _ | modId
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨o3, hgPrf, hcall⟩ := body_bind_lift_ok hcall
  rcases o3 with _ | prfId
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨o4, q2, hff, l2, hcall⟩ := body_bind_legal l1 hcall
  rcases o4 with _ | pair
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rcases pair with ⟨dom, gv⟩
  obtain ⟨⟨body, v2⟩, _, helam, l3, hcall3⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨o5, v3⟩, _, hunf, l4, hcall4⟩ := body_bind_legal l3 hcall3
  rcases o5 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall4; cases (Prod.mk.inj (Result.ok_injective fin)).1
  -- Run `fix_common`
  obtain ⟨G1, B, Lh, Fh, Xh, hB, hst1, hx1, hn1, hLM1, hFM1, hXM1, hbeqGet,
    hFuelSch, hFixSch, hDecSch, hDiteSch, hDecBoolSch⟩ :=
    verifier_fix_common_soundP hst hW hclos (by omega) legal hfc
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hfUn, hkUn⟩ := hclos _ _ hgUn
  obtain ⟨hfMod, hkMod⟩ := hclos _ _ hgMod
  obtain ⟨hfPrf, hkPrf⟩ := hclos _ _ hgPrf
  have hff' : (Twin.Body.Kernel.native.fix_functional v1.en.t v1.en.env unary false).eval
      (Twin.Body.Kernel.native.fix_functional v1.en.t v1.en.env unary false).entry q1 = .ok (some (dom, gv), q2) := by
    rw [hx1.envEq]; exact hff
  -- Note: `fix_functional ... false` always returns `dom = none`!
  have hdomNone : dom = none := by
    obtain ⟨rows1, st1⟩ := hst1.vs
    have hsrc := Layered.Check.native_fix_functional_srcP st1.store.terms.store st1.envOK l1 hff'
    obtain ⟨_, _, _, _, _, _, _, _, _, harm, _, _, _, _⟩ :=
      Layered.Check.fix_functional_row st1.store.terms.store st1.envOK.table hsrc
    rcases harm with ⟨-, h, -⟩ | ⟨h, _⟩
    · exact h
    · cases h
  revert hn1 hFuelSch hFixSch hDecSch hDiteSch hDecBoolSch hfootOp hkeptOp hheadOp hSafeClos l1 hgUn hgMod l2
    helam l3 hunf l4 hcall4 hB hst1 hx1 hLM1 hFM1 hXM1 hbeqGet hW1 hfUn hkUn hfMod hkMod hfPrf hkPrf hff'
    hdomNone

resume_proof verifier_gcd_soundP_parts := by
  rw [hdomNone] at hff'
  obtain ⟨hgAv, hgNF, hgFoot, hgStr⟩ :=
    fix_functional_closed_readP hst1 hW1 (cfootprint_of_vext hfUn hx1) hkUn
      (fun row hrow => hSafeClos _ _ row hgUn (by
        simpa [maskedNatFree, Layered.Check.maskWorld, natFreeWorld, hx1.envEq] using hrow)) l1 hff'
  have hgvB : gv.val < Leap.Refinement.Terms.termLen v1.en.t.scope := by
    have h0 := hgAv 0
    cases h0 with
    | bound hc _ | free hc | sort hc | const hc | nat hc | str hc
    | app hc _ _ | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ =>
      exact Leap.Refinement.Terms.termCell_some_lt hst1.storeOK.terms.store.packed hc
  -- Pass 1: extract `modH` and `prfH` from Check 1 of `euclid_schemas`
  obtain ⟨hstR2, hxR2, hnR2, hbodyRB⟩ := v_euclid_lam_rawP hst1 hW1 (by omega) l2 helam
  have hx1R2 := hx1.trans hxR2
  obtain ⟨GR3, hstR3, hxR3, hnR3⟩ := v_unfolds_to_fix_rawP hstR2 (hst.vworld_mono hW hx1R2)
    (termLen_mono_of_vext hst1 hstR2 hxR2 hgvB) hbodyRB (by omega) l3 hunf
  have hx1R3 := hx1R2.trans hxR3
  obtain ⟨hMod, hPrf, hModH, hPrfH⟩ := euclid_schemas_headsP hstR3 (hst.vworld_mono hW hx1R3)
    (cfootprint_of_vext hfMod hx1R3) hkMod (cfootprint_of_vext hfPrf hx1R3) hkPrf
    (by omega) l4 hcall4
  -- Pass 2: run `v_euclid_lamP`, `verifier_unfolds_to_fix_soundP`, `verifier_euclid_schemas_soundP`
  obtain ⟨hst2, hx2, hn2, hrBody2⟩ := v_euclid_lamP hst1 hW1
    hLM1 hFM1 hXM1 (cfootprint_of_vext hfMod hx1) hkMod hModH (cfootprint_of_vext hfPrf hx1) hkPrf hPrfH
    (by omega) l2 helam
  have hx12 := hx1.trans hx2
  have hW2 := hst.vworld_mono hW hx12
  have hgAv2 : ∀ i, Avoids (natFreeWorld v2.en.t v2.en.env v2.en.known) gv i :=
    fun i => avoids_vext hx2 (hgAv i)
  have hgNF2 : ¬ HasFree (natFreeWorld v2.en.t v2.en.env v2.en.known) gv :=
    fun hf => hgNF (hasFree_back_of_vext hx2 ⟨0, hgAv 0⟩ hf)
  have hgFoot2 : ∀ c, CTermNames (fun x => termCell v2.en.t.scope x.val) gv c →
      CFootprint (maskedNatFree v2 S_drop) g K₀ c ∧ S_drop c = false := fun c hc =>
    let hc0 := cTermNames_back_of_vext hx2 ⟨0, hgAv 0⟩ hc
    ⟨cfootprint_of_vext (hgFoot c hc0).1 hx2, (hgFoot c hc0).2⟩
  have hgStr2 : Layered.Check.CTermHasStr (fun x => termCell v2.en.t.scope x.val) gv →
      Layered.Check.StringKnownClean (maskedNatFree v2 S_drop) S_drop := fun hstr => by
    simpa [Layered.Check.StringKnownClean, maskedNatFree, natFreeWorld, hx2.knownEq] using
      hgStr (cTermHasStr_back_of_vext hx2 ⟨0, hgAv 0⟩ hstr)
  revert hn2 hMod hPrf hModH hPrfH hst2 hx2 hrBody2 hx12 hW2 hgAv2 hgNF2 hgFoot2 hgStr2

finish_proof verifier_gcd_soundP_parts := by
  obtain ⟨G3, hG, hst3, hx3, hn3, hUnfoldSch⟩ :=
    verifier_unfolds_to_fix_soundP hst2 hW2 (hFM1.of_vext hx2) (hXM1.of_vext hx2)
      (cfootprint_of_vext hfootOp hx12) hkeptOp hheadOp hgAv2 hgNF2 hgFoot2 hgStr2 hrBody2
      (by omega) l3 hunf
  have hx13 := hx12.trans hx3
  have hW3 := hst.vworld_mono hW hx13
  obtain ⟨G4, hst4, hx4, hn4, hEuclidSch⟩ :=
    verifier_euclid_schemas_soundP hst3 hW3 (hLM1.of_vext (hx2.trans hx3))
      (hFM1.of_vext (hx2.trans hx3)) (hXM1.of_vext (hx2.trans hx3))
      (cfootprint_of_vext hfMod hx13) hkMod (cfootprint_of_vext hfPrf hx13) hkPrf
      hModH hPrfH (by omega) l4 hcall4
  exact ⟨G4, B, Lh, Fh, Xh, modId, x.beq, hMod, hPrf, hG,
    hB, hst4, hx13.trans hx4, by rw [hn4, hn3, hn2, hn1],
    hgMod, hModH, hbeqGet, hXM1.beq,
    hFuelSch, hFixSch, hDecSch, hDiteSch, hDecBoolSch, hUnfoldSch, hEuclidSch⟩

/-- Twin `Verifier.gcd` (`native.rs:1805-1813`, 326 holes) produces all `VerifiedClosed.gcd` schema premises. -/
theorem verifier_gcd_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {c : native.Closure} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hheadOp : DenotesHead L op 0 hOp)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hSafeClos : ∀ text d row, native.Closure.get c text = .ok (some d) →
      (maskedNatFree v S_drop).decl d = some row → row.Safe)
    (hnext : v.next.val + 326 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.gcd v op v.en.env c).eval
      (Twin.Body.Kernel.native.Verifier.gcd v op v.en.env c).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, ∃ (Lh : LogicHeads L.E) (Fh : FuelHeads L.E) (Xh : FixHeads L.E),
      ∃ modId beqId hMod hPrf hG,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 326 ∧
      native.Closure.get c (toStr "Nat.mod") = Result.ok (some modId) ∧ DenotesHead L modId 0 hMod ∧
      native.Closure.get c (toStr "Nat.beq") = Result.ok (some beqId) ∧ DenotesHead L beqId 0 Xh.beq ∧
      FuelSchC P Fh ∧ FixSchC P B Lh Fh Xh ∧
      DecSchC P Lh (fun a b => Xh.eqNat P a b) Xh.decEqNat Xh.beq ∧
      DiteSchC P B Lh ∧ DecBoolSchC B Lh Xh.eq Xh.decEqBool ∧
      UnfoldSchC P Fh Xh hOp hG (EuclidHeads.lam P Lh Fh Xh hMod hPrf) ∧
      EuclidSchC P Lh Fh Xh hMod hPrf :=
  verifier_gcd_soundP_parts hst hW hfootOp hkeptOp hheadOp hclos hSafeClos hnext legal hcall

/-! #### 6b. `bits_schemas`, `bits_function_schemas`, and `bitwise` -/

/-- Truth table function read from a 4-element `Bool` array (`[f ff ff, f ff tt, f tt ff, f tt tt]`). -/
def tableFn (values : Array Bool 4#usize) (u v : Bool) : Bool :=
  match u, v with
  | false, false => values.val[0]'(by rw [values.property]; decide)
  | false, true  => values.val[1]'(by rw [values.property]; decide)
  | true,  false => values.val[2]'(by rw [values.property]; decide)
  | true,  true  => values.val[3]'(by rw [values.property]; decide)

private theorem v_bool_arrow2_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bool_arrow2 v).eval
      (Twin.Body.Kernel.native.Verifier.bool_arrow2 v).entry q = .ok ((some i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.bool_arrow2.eq_body] at hcall
  obtain ⟨ob, _, hcall⟩ := body_bind_lift_ok hcall
  cases ob with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some bty =>
  obtain ⟨⟨b, v1⟩, _, hb, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨bb, v2⟩, _, hbb, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨j, v3⟩, _, hj, _, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  cases Option.some.inj h1
  obtain ⟨hst1, hx1, hn1, hbB, -⟩ := v_c_rawP hst legal hb
  obtain ⟨hst2, hx2, hn2, hbbB, -⟩ := v_arrow_rawP hst1 hbB hbB l1 hbb
  obtain ⟨hst3, hx3, hn3, hjB, -⟩ := v_arrow_rawP hst2 (termLen_mono_of_vext hst1 hst2 hx2 hbB) hbbB l2 hj
  exact ⟨hst3, (hx1.trans hx2).trans hx3, by rw [hn3, hn2, hn1], hjB⟩

private theorem v_bits_context_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {ctx : Array (U32 × U32) 4#usize} {gv : U32} {args : Array U32 3#usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_context v b).eval
      (Twin.Body.Kernel.native.Verifier.bits_context v b).entry q = .ok ((some (ctx, gv, args), w), rest)) :
    ∃ (n m r : U32),
      VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧
      args = Array.make 3#usize ([n, m, r]) ∧
      gv.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      (∀ pr ∈ ctx.val, pr.2.val < Leap.Refinement.Terms.termLen w.en.t.scope) ∧
      (∀ a ∈ args.val, a.val < Leap.Refinement.Terms.termLen w.en.t.scope) := by
  rw [Twin.Body.Kernel.native.Verifier.bits_context.eq_body] at hcall
  obtain ⟨⟨o0, v1⟩, _, hba2, l1, hcall⟩ := body_bind_legal legal hcall
  cases o0 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some ba2 =>
  obtain ⟨⟨⟨pg, gv'⟩, v2⟩, _, hh0, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨⟨vars, args'⟩, v3⟩, _, hsc, _, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  dsimp only at fin
  obtain ⟨p0, hp0, fin⟩ := bind_eq_ok fin
  obtain ⟨p1, hp1, fin⟩ := bind_eq_ok fin
  obtain ⟨p2, hp2, fin⟩ := bind_eq_ok fin
  obtain ⟨hRes, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hctxEq, hrest⟩ := Prod.mk.inj (Option.some.inj hRes)
  obtain ⟨hgvEq, hargsEq⟩ := Prod.mk.inj hrest
  subst hgvEq
  obtain ⟨hst1, hx1, hn1, hba2B⟩ := v_bool_arrow2_rawP hst legal hba2
  obtain ⟨hst2, hx2, hn2, hgvB⟩ := v_hole_rawP hst1 (by rw [hn1]; omega) l1 hh0
  have hx12 := hx1.trans hx2
  obtain ⟨pm, n', pn, m', pr, r', nat, rt, hst3, hx3, hn3, _, haEq, hvarsB, haB⟩ :=
    v_step_context_rawP hst2 (hst.vworld_mono hW hx12) (by rw [hn2, hn1]; omega) l2 hsc
  subst haEq
  refine ⟨n', m', r', hst3, hx12.trans hx3, by rw [hn3, hn2, hn1], hargsEq.symm,
    termLen_mono_of_vext hst2 hst3 hx3 hgvB, ?_, ?_⟩
  · intro pr0 hpr0
    rw [← hctxEq] at hpr0
    have h1 : pr0 = (pg, ba2) ∨ pr0 = p0 ∨ pr0 = p1 ∨ pr0 = p2 := by simpa [Array.make] using hpr0
    rcases h1 with rfl | rfl | rfl | rfl
    · exact termLen_mono_of_vext hst1 hst3 (hx2.trans hx3) hba2B
    · exact hvarsB _ (Layered.Check.array_index_mem hp0)
    · exact hvarsB _ (Layered.Check.array_index_mem hp1)
    · exact hvarsB _ (Layered.Check.array_index_mem hp2)
  · intro a ha; rw [← hargsEq] at ha; exact haB a ha

private theorem v_odd_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {e i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (he : e.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.odd v b e).eval
      (Twin.Body.Kernel.native.Verifier.odd v b e).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.modulo 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.decide 0 i := by
  rw [Twin.Body.Kernel.native.Verifier.odd.eq_body] at hcall
  obtain ⟨⟨one, v1⟩, _, hone, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨two, v2⟩, _, htwo, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨em, v3⟩, _, hem, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨p, v4⟩, _, hp, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨d, v5⟩, _, hd, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨hst1, hx1, hn1, hr1⟩ := v_litP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hone
  obtain ⟨hst2, hx2, hn2, hr2⟩ := v_litP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 htwo
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hemB, hscMod, -⟩ := v_app2_rawP hst2 (termLen_mono_of_vext hst hst2 hx12 he) (hr2.lt hst2) l2 hem
  have h1_3 := termLen_mono_of_vext hst1 hst3 (hx2.trans hx3) (hr1.lt hst1)
  obtain ⟨hst4, hx4, hn4, hpB⟩ := v_eq_nat_rawP hst3 hemB h1_3 l3 hp
  obtain ⟨hst5, hx5, hn5, hdB, -, hpropD⟩ := v_app2_rawP hst4 (termLen_mono_of_vext hst3 hst4 hx4 hemB)
    (termLen_mono_of_vext hst3 hst4 hx4 h1_3) l4 hd
  have hscMod5 := hpropD _ 0 (.inl (schemaConstArity_mono (fun j z hz => hx4.cells j.val z hz) hscMod))
  obtain ⟨hst6, hx6, hn6, hiB, hscDec, hpropI⟩ := v_app2_rawP hst5 (termLen_mono_of_vext hst4 hst5 hx5 hpB) hdB l5 hcall
  exact ⟨hst6, (((hx12.trans hx3).trans hx4).trans hx5).trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1],
    hiB, hpropI _ 0 (.inr hscMod5), hscDec⟩

private theorem v_bits_step_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {gv n m r h i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hg : gv.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hn : n.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hm : m.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hr : r.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hh : h.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_step v b gv (Array.make 4#usize ([n, m, r, h]))).eval
      (Twin.Body.Kernel.native.Verifier.bits_step v b gv (Array.make 4#usize ([n, m, r, h]))).entry q = .ok ((some i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.modulo 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.div 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.add 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.decide 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.proof 0 i := by
  rw [Twin.Body.Kernel.native.Verifier.bits_step.eq_body] at hcall
  obtain ⟨n', hnI, hcall1⟩ := body_bind_lift_ok hcall
  obtain ⟨m', hmI, hcall2⟩ := body_bind_lift_ok hcall1
  obtain ⟨r', hrI, hcall3⟩ := body_bind_lift_ok hcall2
  obtain ⟨h', hhI, hcall4⟩ := body_bind_lift_ok hcall3
  have hnEq : n' = n := (by simpa [Array.index_usize, Array.make] using hnI : n = n').symm
  have hmEq : m' = m := (by simpa [Array.index_usize, Array.make] using hmI : m = m').symm
  have hrEq : r' = r := (by simpa [Array.index_usize, Array.make] using hrI : r = r').symm
  have hhEq : h' = h := (by simpa [Array.index_usize, Array.make] using hhI : h = h').symm
  subst n'; subst m'; subst r'; subst h'
  obtain ⟨⟨one, v1⟩, _, hone, l1, hcall⟩ := body_bind_legal legal hcall4
  obtain ⟨⟨two, v2⟩, _, htwo, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨n2, v3⟩, _, hn2_, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨m2, v4⟩, _, hm2_, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨next, v5⟩, _, hnext0, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨pc, v6⟩, _, hpc, l6, hcall⟩ := body_bind_legal l5 hcall
  replace hcall := bitwiseProofBranch b.proof_takes_m n m h hcall
  obtain ⟨⟨lem, v7⟩, _, hlem, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨call_, v8⟩, _, hcall_, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨on, v9⟩, _, hon, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨om, v10⟩, _, hom, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨t, v11⟩, _, ht, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨⟨twice, v12⟩, _, htw, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨⟨oddC, v13⟩, _, hodd, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨hst1, hx1, hn1, hr1⟩ := v_litP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hone
  obtain ⟨hst2, hx2, hn2, hr2⟩ := v_litP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 htwo
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hn2B, hscDiv, -⟩ := v_app2_rawP hst2 (termLen_mono_of_vext hst hst2 hx12 hn) (hr2.lt hst2) l2 hn2_
  have hx13 := hx12.trans hx3
  obtain ⟨hst4, hx4, hn4, hm2B, -, -⟩ := v_app2_rawP hst3 (termLen_mono_of_vext hst hst3 hx13 hm)
    (termLen_mono_of_vext hst2 hst3 hx3 (hr2.lt hst2)) l3 hm2_
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hnextB, -, hpropPair⟩ := v_pair_rawP hst4 (hst.vworld_mono hW hx14)
    (termLen_mono_of_vext hst3 hst4 hx4 hn2B) hm2B l4 hnext0
  have hscDiv5 := hpropPair _ 0 (schemaConstArity_mono (fun j z hz => hx4.cells j.val z hz) hscDiv)
  obtain ⟨hst6, hx6, hn6, hpcB, hscPrf⟩ := v_c_rawP hst5 l5 hpc
  have hx16 := (hx14.trans hx5).trans hx6
  obtain ⟨hst7, hx7, hn7, hlemB, hscLem⟩ := v_app_rawP hst6 hpcB (fun z hz => by
    have h1 : z = n ∨ z = m ∨ z = h := by
      unfold bitwiseProofArgs at hz
      split at hz
      · simpa [Array.to_slice, Array.make] using hz
      · exact (show z = n ∨ z = h by simpa [Array.to_slice, Array.make] using hz).imp_right Or.inr
    rcases h1 with rfl | rfl | rfl
    · exact termLen_mono_of_vext hst hst6 hx16 hn
    · exact termLen_mono_of_vext hst hst6 hx16 hm
    · exact termLen_mono_of_vext hst hst6 hx16 hh) l6 hlem
  have hx17 := hx16.trans hx7
  obtain ⟨hst8, hx8, hn8, hcallB, hscCall⟩ := v_app_rawP hst7 (termLen_mono_of_vext hst hst7 hx17 hr) (fun z hz => by
    have h1 : z = next ∨ z = lem := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl
    · exact termLen_mono_of_vext hst5 hst7 (hx6.trans hx7) hnextB
    · exact hlemB) l7 hcall_
  have hscDiv8 := hscCall _ 0 (.inr ⟨next, by simp [Array.to_slice, Array.make],
    schemaConstArity_mono (fun j z hz => (hx6.trans hx7).cells j.val z hz) hscDiv5⟩)
  have hscPrf8 := hscCall _ 0 (.inr ⟨lem, by simp [Array.to_slice, Array.make], hscLem _ 0 (.inl hscPrf)⟩)
  have hx18 := hx17.trans hx8
  obtain ⟨hst9, hx9, hn9, honB, hscMod, hscDec⟩ := v_odd_rawP hst8 (hst.vworld_mono hW hx18)
    (termLen_mono_of_vext hst hst8 hx18 hn) l8 hon
  have hx19 := hx18.trans hx9
  obtain ⟨hst10, hx10, hn10, homB, -, -⟩ := v_odd_rawP hst9 (hst.vworld_mono hW hx19)
    (termLen_mono_of_vext hst hst9 hx19 hm) l9 hom
  have hx1_10 := hx19.trans hx10
  obtain ⟨hst11, hx11, hn11, htB, hscT⟩ := v_app_rawP hst10 (termLen_mono_of_vext hst hst10 hx1_10 hg) (fun z hz => by
    have h1 : z = on ∨ z = om := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl
    · exact termLen_mono_of_vext hst9 hst10 hx10 honB
    · exact homB) l10 ht
  have hscMod11 := hscT _ 0 (.inr ⟨on, by simp [Array.to_slice, Array.make],
    schemaConstArity_mono (fun j z hz => hx10.cells j.val z hz) hscMod⟩)
  have hscDec11 := hscT _ 0 (.inr ⟨on, by simp [Array.to_slice, Array.make],
    schemaConstArity_mono (fun j z hz => hx10.cells j.val z hz) hscDec⟩)
  have hx8_11 := (hx9.trans hx10).trans hx11
  have hcall11 := termLen_mono_of_vext hst8 hst11 hx8_11 hcallB
  obtain ⟨hst12, hx12', hn12, htwB, hscAdd, hpropTw⟩ := v_app2_rawP hst11 hcall11 hcall11 l11 htw
  have hscDiv12 := hpropTw _ 0 (.inl (schemaConstArity_mono (fun j z hz => hx8_11.cells j.val z hz) hscDiv8))
  have hscPrf12 := hpropTw _ 0 (.inl (schemaConstArity_mono (fun j z hz => hx8_11.cells j.val z hz) hscPrf8))
  have hx1_12 := (hx1_10.trans hx11).trans hx12'
  have hx1_12_from1 : VExt v1 v12 :=
    (((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx8_11).trans hx12'
  obtain ⟨hst13, hx13', hn13, hoddB, -, -⟩ := v_app2_rawP hst12 htwB (termLen_mono_of_vext hst1 hst12 hx1_12_from1 (hr1.lt hst1)) l12 hodd
  have hx12_13 := hx12'.trans hx13'
  obtain ⟨hst14, hx14', hn14, hiB, -, -, hpropIf⟩ := v_if_true_rawP hst13
    (termLen_mono_of_vext hst11 hst13 hx12_13 htB) hoddB (termLen_mono_of_vext hst12 hst13 hx13' htwB) l13 hcall
  refine ⟨hst14, (hx1_12.trans hx13').trans hx14',
    by rw [hn14, hn13, hn12, hn11, hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hiB,
    hpropIf _ 0 (.inl (schemaConstArity_mono (fun j z hz => hx12_13.cells j.val z hz) hscMod11)),
    hpropIf _ 0 (.inr (.inr (schemaConstArity_mono (fun j z hz => hx13'.cells j.val z hz) hscDiv12))),
    hpropIf _ 0 (.inr (.inr (schemaConstArity_mono (fun j z hz => hx13'.cells j.val z hz) hscAdd))),
    hpropIf _ 0 (.inl (schemaConstArity_mono (fun j z hz => hx12_13.cells j.val z hz) hscDec11)),
    hpropIf _ 0 (.inr (.inr (schemaConstArity_mono (fun j z hz => hx13'.cells j.val z hz) hscPrf12)))⟩

private theorem bits_arr_idx {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize a i = Result.ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h <;> simp_all

private theorem boolArgumentBounds {x y : U32} {n : Nat} (hx : x.val < n) (hy : y.val < n) :
    ∀ z ∈ [x, y], z.val < n := by
  simp [hx, hy]

private theorem v_bits_right_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {gv n m r h i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hg : gv.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hn : n.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hm : m.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hr : r.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hh : h.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_right v b gv (Array.make 4#usize ([n, m, r, h]))).eval
      (Twin.Body.Kernel.native.Verifier.bits_right v b gv (Array.make 4#usize ([n, m, r, h]))).entry q = .ok ((some i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.modulo 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.div 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.add 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.decide 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.proof 0 i := by
  rw [Twin.Body.Kernel.native.Verifier.bits_right.eq_body] at hcall
  obtain ⟨n', hnI, hcall1⟩ := body_bind_lift_ok hcall
  obtain ⟨m', hmI, hcall2⟩ := body_bind_lift_ok hcall1
  obtain ⟨r', hrI, hcall3⟩ := body_bind_lift_ok hcall2
  obtain ⟨h', hhI, hcall4⟩ := body_bind_lift_ok hcall3
  have hnEq : n' = n := (Option.some.inj (show some n = some n' from bits_arr_idx hnI)).symm
  have hmEq : m' = m := (Option.some.inj (show some m = some m' from bits_arr_idx hmI)).symm
  have hrEq : r' = r := (Option.some.inj (show some r = some r' from bits_arr_idx hrI)).symm
  have hhEq : h' = h := (Option.some.inj (show some h = some h' from bits_arr_idx hhI)).symm
  subst n'; subst m'; subst r'; subst h'
  obtain ⟨⟨z0, v1⟩, _, hzero, l1, hcall⟩ := body_bind_legal legal hcall4
  obtain ⟨⟨o0, v2⟩, _, hb1, l2, hcall⟩ := body_bind_legal l1 hcall
  cases o0 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some tr =>
  obtain ⟨⟨o1, v3⟩, _, hb2, l3, hcall⟩ := body_bind_legal l2 hcall
  cases o1 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some fl =>
  obtain ⟨⟨m0, v4⟩, _, hm0, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨d, v5⟩, _, hd, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨t, v6⟩, _, ht, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨o2, v7⟩, _, hift, l7, hcall⟩ := body_bind_legal l6 hcall
  cases o2 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some val2 =>
  obtain ⟨⟨o3, v8⟩, _, hst_, l8, hcall⟩ := body_bind_legal l7 hcall
  cases o3 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some val3 =>
  obtain ⟨⟨j, v9⟩, _, hcd, _, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective fin); cases Option.some.inj h1
  dsimp only at hzero hb1 hb2 hm0 hd ht hift hst_ hcd
  obtain ⟨hst1, hx1, hn1, hrZ⟩ := v_litP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hzero
  obtain ⟨hst2, hx2, hn2, htrB⟩ := v_bool_lit_rawP hst1 l1 hb1
  obtain ⟨hst3, hx3, hn3, hflB⟩ := v_bool_lit_rawP hst2 l2 hb2
  have hx13 := (hx1.trans hx2).trans hx3
  have hZ3 := termLen_mono_of_vext hst1 hst3 (hx2.trans hx3) (hrZ.lt hst1)
  obtain ⟨hst4, hx4, hn4, hm0B⟩ := v_eq_nat_rawP hst3 (termLen_mono_of_vext hst hst3 hx13 hm) hZ3 l3 hm0
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hdB, -, -⟩ := v_app2_rawP hst4 (termLen_mono_of_vext hst hst4 hx14 hm)
    (termLen_mono_of_vext hst3 hst4 hx4 hZ3) l4 hd
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, htB, -⟩ := v_app_rawP hst5 (termLen_mono_of_vext hst hst5 hx15 hg) (by
    exact boolArgumentBounds (termLen_mono_of_vext hst2 hst5 ((hx3.trans hx4).trans hx5) htrB)
      (termLen_mono_of_vext hst3 hst5 (hx4.trans hx5) hflB)) l5 ht
  have hx16 := hx15.trans hx6
  obtain ⟨hst7, hx7, hn7, hv2B, -, -, -⟩ := v_if_true_rawP hst6 htB
    (termLen_mono_of_vext hst hst6 hx16 hn) (termLen_mono_of_vext hst3 hst6 ((hx4.trans hx5).trans hx6) hZ3) l6 hift
  have hx17 := hx16.trans hx7
  obtain ⟨hst8, hx8, hn8, hv3B, hscMod, hscDiv, hscAdd, hscDec, hscPrf⟩ := v_bits_step_rawP hst7 (hst.vworld_mono hW hx17)
    (termLen_mono_of_vext hst hst7 hx17 hg) (termLen_mono_of_vext hst hst7 hx17 hn)
    (termLen_mono_of_vext hst hst7 hx17 hm) (termLen_mono_of_vext hst hst7 hx17 hr)
    (termLen_mono_of_vext hst hst7 hx17 hh) l7 hst_
  obtain ⟨hst9, hx9, hn9, hjB, hscCd⟩ := v_cdite_rawP hst8
    (termLen_mono_of_vext hst4 hst8 (((hx5.trans hx6).trans hx7).trans hx8) hm0B)
    (termLen_mono_of_vext hst5 hst8 ((hx6.trans hx7).trans hx8) hdB)
    (termLen_mono_of_vext hst7 hst8 hx8 hv2B) hv3B l8 hcd
  exact ⟨hst9, (hx17.trans hx8).trans hx9,
    hn9.trans (hn8.trans (hn7.trans (hn6.trans (hn5.trans (hn4.trans (hn3.trans (hn2.trans hn1))))))), hjB,
    hscCd _ 0 (.inr (.inr (.inr hscMod))), hscCd _ 0 (.inr (.inr (.inr hscDiv))),
    hscCd _ 0 (.inr (.inr (.inr hscAdd))), hscCd _ 0 (.inr (.inr (.inr hscDec))),
    hscCd _ 0 (.inr (.inr (.inr hscPrf)))⟩

private theorem v_bits_on_false_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {gv n m r i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hg : gv.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hn : n.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hm : m.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hr : r.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_on_false v b gv (Array.make 3#usize ([n, m, r]))).eval
      (Twin.Body.Kernel.native.Verifier.bits_on_false v b gv (Array.make 3#usize ([n, m, r]))).entry q = .ok ((some i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.modulo 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.div 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.add 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.decide 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.proof 0 i := by
  rw [Twin.Body.Kernel.native.Verifier.bits_on_false.eq_body] at hcall
  obtain ⟨n', hnI, hcall1⟩ := body_bind_lift_ok hcall
  obtain ⟨m', hmI, hcall2⟩ := body_bind_lift_ok hcall1
  obtain ⟨r', hrI, hcall3⟩ := body_bind_lift_ok hcall2
  have hnEq : n' = n := (by simpa [Array.index_usize, Array.make] using hnI : n = n').symm
  have hmEq : m' = m := (by simpa [Array.index_usize, Array.make] using hmI : m = m').symm
  have hrEq : r' = r := (by simpa [Array.index_usize, Array.make] using hrI : r = r').symm
  subst n'; subst m'; subst r'
  obtain ⟨⟨z0, v1⟩, _, hzero, l1, hcall⟩ := body_bind_legal legal hcall3
  obtain ⟨⟨⟨ph, h⟩, v2⟩, _, hh, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨n0, v3⟩, _, hn0, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨dom, v4⟩, _, hdom, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨o0, v5⟩, _, hbr, l5, hcall⟩ := body_bind_legal l4 hcall
  cases o0 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some val =>
  obtain ⟨⟨j, v6⟩, _, hlam, _, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective fin); cases Option.some.inj h1
  obtain ⟨hst1, hx1, hn1, hrZ⟩ := v_litP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hzero
  obtain ⟨hst2, hx2, hn2, hhB⟩ := v_hole_rawP hst1 (by rw [hn1]; omega) l1 hh
  have hx12 := hx1.trans hx2
  obtain ⟨hst3, hx3, hn3, hn0B⟩ := v_eq_nat_rawP hst2 (termLen_mono_of_vext hst hst2 hx12 hn)
    (termLen_mono_of_vext hst1 hst2 hx2 (hrZ.lt hst1)) l2 hn0
  obtain ⟨hst4, hx4, hn4, hdomB⟩ := v_not_rawP hst3 hn0B l3 hdom
  have hx14 := (hx12.trans hx3).trans hx4
  obtain ⟨hst5, hx5, hn5, hvalB, hscMod, hscDiv, hscAdd, hscDec, hscPrf⟩ := v_bits_right_rawP hst4 (hst.vworld_mono hW hx14)
    (termLen_mono_of_vext hst hst4 hx14 hg) (termLen_mono_of_vext hst hst4 hx14 hn)
    (termLen_mono_of_vext hst hst4 hx14 hm) (termLen_mono_of_vext hst hst4 hx14 hr)
    (termLen_mono_of_vext hst2 hst4 (hx3.trans hx4) hhB) l4 hbr
  obtain ⟨hst6, hx6, hn6, hjB, hscLam⟩ := v_lam_rawP hst5 (termLen_mono_of_vext hst4 hst5 hx5 hdomB) hvalB l5 hlam
  exact ⟨hst6, (hx14.trans hx5).trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1], hjB,
    hscLam _ 0 hscMod, hscLam _ 0 hscDiv, hscLam _ 0 hscAdd, hscLam _ 0 hscDec, hscLam _ 0 hscPrf⟩

private theorem v_bits_body_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {gv n m r i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hg : gv.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hn : n.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hm : m.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hr : r.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_body v b gv (Array.make 3#usize ([n, m, r]))).eval
      (Twin.Body.Kernel.native.Verifier.bits_body v b gv (Array.make 3#usize ([n, m, r]))).entry q = .ok ((some i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.modulo 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.div 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.add 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.decide 0 i ∧
      SchemaConstArity (fun z => termCell w.en.t.scope z.val) b.proof 0 i := by
  rw [Twin.Body.Kernel.native.Verifier.bits_body.eq_body] at hcall
  obtain ⟨n', hnI, hcall1⟩ := body_bind_lift_ok hcall
  obtain ⟨m', hmI, hcall2⟩ := body_bind_lift_ok hcall1
  obtain ⟨r', hrI, hcall3⟩ := body_bind_lift_ok hcall2
  have hnEq : n' = n := (by simpa [Array.index_usize, Array.make] using hnI : n = n').symm
  have hmEq : m' = m := (by simpa [Array.index_usize, Array.make] using hmI : m = m').symm
  have hrEq : r' = r := (by simpa [Array.index_usize, Array.make] using hrI : r = r').symm
  subst n'; subst m'; subst r'
  obtain ⟨⟨z0, v1⟩, _, hzero, l1, hcall⟩ := body_bind_legal legal hcall3
  obtain ⟨⟨o0, v2⟩, _, hb1, l2, hcall⟩ := body_bind_legal l1 hcall
  cases o0 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some tr =>
  obtain ⟨⟨o1, v3⟩, _, hb2, l3, hcall⟩ := body_bind_legal l2 hcall
  cases o1 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some fl =>
  obtain ⟨⟨n0, v4⟩, _, hn0, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨d, v5⟩, _, hd, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨t, v6⟩, _, ht, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨o2, v7⟩, _, hift, l7, hcall⟩ := body_bind_legal l6 hcall
  cases o2 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some val2 =>
  obtain ⟨⟨t1, v8⟩, _, hkn, l8, hcall⟩ := body_bind_legal l7 hcall
  obtain ⟨⟨o3, v9⟩, _, hof, l9, hcall⟩ := body_bind_legal l8 hcall
  cases o3 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some val3 =>
  obtain ⟨⟨j, v10⟩, _, hdite, _, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective fin); cases Option.some.inj h1
  dsimp only at hzero hb1 hb2 hn0 hd ht hift hkn hof hdite
  obtain ⟨hst1, hx1, hn1, hrZ⟩ := v_litP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hzero
  obtain ⟨hst2, hx2, hn2, htrB⟩ := v_bool_lit_rawP hst1 l1 hb1
  obtain ⟨hst3, hx3, hn3, hflB⟩ := v_bool_lit_rawP hst2 l2 hb2
  have hx13 := (hx1.trans hx2).trans hx3
  have hZ3 := termLen_mono_of_vext hst1 hst3 (hx2.trans hx3) (hrZ.lt hst1)
  obtain ⟨hst4, hx4, hn4, hn0B⟩ := v_eq_nat_rawP hst3 (termLen_mono_of_vext hst hst3 hx13 hn) hZ3 l3 hn0
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hdB, -, -⟩ := v_app2_rawP hst4 (termLen_mono_of_vext hst hst4 hx14 hn)
    (termLen_mono_of_vext hst3 hst4 hx4 hZ3) l4 hd
  have hx15 := hx14.trans hx5
  obtain ⟨hst6, hx6, hn6, htB, -⟩ := v_app_rawP hst5 (termLen_mono_of_vext hst hst5 hx15 hg) (fun z hz => by
    have h1 : z = fl ∨ z = tr := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl
    · exact termLen_mono_of_vext hst3 hst5 (hx4.trans hx5) hflB
    · exact termLen_mono_of_vext hst2 hst5 ((hx3.trans hx4).trans hx5) htrB) l5 ht
  have hx16 := hx15.trans hx6
  obtain ⟨hst7, hx7, hn7, hv2B, -, -, -⟩ := v_if_true_rawP hst6 htB
    (termLen_mono_of_vext hst hst6 hx16 hm) (termLen_mono_of_vext hst3 hst6 ((hx4.trans hx5).trans hx6) hZ3) l6 hift
  obtain ⟨hst8, hx8, hn8, ht1B, -⟩ := v_konst_rawP hst7 (termLen_mono_of_vext hst4 hst7 ((hx5.trans hx6).trans hx7) hn0B) hv2B l7 hkn
  have hx18 := (hx16.trans hx7).trans hx8
  obtain ⟨hst9, hx9, hn9, hv3B, hscMod, hscDiv, hscAdd, hscDec, hscPrf⟩ := v_bits_on_false_rawP hst8 (hst.vworld_mono hW hx18)
    (termLen_mono_of_vext hst hst8 hx18 hg) (termLen_mono_of_vext hst hst8 hx18 hn)
    (termLen_mono_of_vext hst hst8 hx18 hm) (termLen_mono_of_vext hst hst8 hx18 hr)
    (by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]; omega) l8 hof
  obtain ⟨hst10, hx10, hn10, hjB, hscDite⟩ := v_dite_rawP hst9
    (termLen_mono_of_vext hst4 hst9 ((((hx5.trans hx6).trans hx7).trans hx8).trans hx9) hn0B)
    (termLen_mono_of_vext hst5 hst9 (((hx6.trans hx7).trans hx8).trans hx9) hdB)
    (termLen_mono_of_vext hst8 hst9 hx9 ht1B) hv3B l9 hdite
  exact ⟨hst10, (hx18.trans hx9).trans hx10,
    by rw [hn10, hn9, hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1], hjB,
    hscDite _ 0 (.inr (.inr (.inr hscMod))), hscDite _ 0 (.inr (.inr (.inr hscDiv))),
    hscDite _ 0 (.inr (.inr (.inr hscAdd))), hscDite _ 0 (.inr (.inr (.inr hscDec))),
    hscDite _ 0 (.inr (.inr (.inr hscPrf)))⟩

private theorem v_bits_lam_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {gv i : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hg : gv.val < Leap.Refinement.Terms.termLen v.en.t.scope)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_lam v b gv).eval
      (Twin.Body.Kernel.native.Verifier.bits_lam v b gv).entry q = .ok ((some i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧ i.val < Leap.Refinement.Terms.termLen w.en.t.scope := by
  rw [Twin.Body.Kernel.native.Verifier.bits_lam.eq_body] at hcall
  obtain ⟨⟨⟨vars, args⟩, v1⟩, _, hsc, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨o0, v2⟩, _, hbody, l2, hcall⟩ := body_bind_legal l1 hcall
  cases o0 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some val =>
  obtain ⟨⟨j, v3⟩, _, habs, _, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨fin, _⟩ := body_lift_ok hcall
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective fin); cases Option.some.inj h1
  obtain ⟨pm, m', pn, n', pr, r', nat, rt, hst1, hx1, hn1, _, haEq, hvarsB, haB⟩ :=
    v_step_context_rawP hst hW (by omega) legal hsc
  subst haEq
  have hmB : m'.val < Leap.Refinement.Terms.termLen v1.en.t.scope := haB m' (by simp [Array.make])
  have hnB : n'.val < Leap.Refinement.Terms.termLen v1.en.t.scope := haB n' (by simp [Array.make])
  have hrB : r'.val < Leap.Refinement.Terms.termLen v1.en.t.scope := haB r' (by simp [Array.make])
  obtain ⟨hst2, hx2, hn2, hvalB, -, -, -, -, -⟩ := v_bits_body_rawP hst1 (hst.vworld_mono hW hx1)
    (termLen_mono_of_vext hst hst1 hx1 hg) hmB hnB hrB (by rw [hn1]; omega) l1 hbody
  obtain ⟨hst3, hx3, hn3, hjB⟩ := v_step_abstraction_rawP hst2
    (fun pr0 hpr0 => termLen_mono_of_vext hst1 hst2 hx2 (hvarsB pr0 hpr0)) hvalB l2 habs
  exact ⟨hst3, (hx1.trans hx2).trans hx3, by rw [hn3, hn2, hn1], hjB⟩

/-- Extract `DenotesHead` for all five `BitsHeads` (`modulo`, `div`, `add`, `decide`, `proof`,
all arity 0) from Check 1 of `bits_schemas`. -/
private theorem bits_schemas_headsP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfMod : CFootprint (maskedNatFree v S_drop) g K₀ b.modulo) (hkMod : S_drop b.modulo = false)
    (hfDiv : CFootprint (maskedNatFree v S_drop) g K₀ b.div) (hkDiv : S_drop b.div = false)
    (hfAdd : CFootprint (maskedNatFree v S_drop) g K₀ b.add) (hkAdd : S_drop b.add = false)
    (hfDec : CFootprint (maskedNatFree v S_drop) g K₀ b.decide) (hkDec : S_drop b.decide = false)
    (hfPrf : CFootprint (maskedNatFree v S_drop) g K₀ b.proof) (hkPrf : S_drop b.proof = false)
    (hnext : v.next.val + 19 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_schemas v b).eval
      (Twin.Body.Kernel.native.Verifier.bits_schemas v b).entry q = .ok ((some (), w), rest)) :
    ∃ modH divH addH decH prfH,
      DenotesHead L b.modulo 0 modH ∧ DenotesHead L b.div 0 divH ∧ DenotesHead L b.add 0 addH ∧
      DenotesHead L b.decide 0 decH ∧ DenotesHead L b.proof 0 prfH := by
  rw [Twin.Body.Kernel.native.Verifier.bits_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨zero, v2⟩, _, hzero, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨two, v3⟩, _, htwo, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨o0, v4⟩, _, hbc, l4, hcall⟩ := body_bind_legal l3 hcall
  cases o0 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some triple =>
  rcases triple with ⟨ctx, gv, a⟩
  obtain ⟨n, hnI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨m, hmI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨r, hrI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨o1, v5⟩, _, hlam, l5, hcall⟩ := body_bind_legal l4 hcall
  cases o1 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some lam =>
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨lhs, v6⟩, _, hlhs, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨o2, v7⟩, _, hrhs, l7, hcall⟩ := body_bind_legal l6 hcall
  cases o2 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some rhs =>
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o3, v8⟩, _, hh1, _, hcall⟩ := body_bind_legal l7 hcall
  cases o3 with | none => obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1 | some _ =>
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, _⟩ := v_litP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hzero
  obtain ⟨hst3, hx3, hn3, _⟩ := v_litP (ps := List.nil) (Γ := .nil) hst2 (hst.vworld_mono hW (hx1.trans hx2)) ⟨List.nodup_nil, by simp⟩ l2 htwo
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨n', m', r', hst4, hx4, hn4, haEq, hgvB, hctxB, haB⟩ :=
    v_bits_context_rawP hst3 (hst.vworld_mono hW hx13) (by rw [hn3, hn2, hn1]; omega) l3 hbc
  subst haEq
  have hnEq : n = n' := (by simpa [Array.index_usize, Array.make] using hnI : n' = n).symm
  have hmEq : m = m' := (by simpa [Array.index_usize, Array.make] using hmI : m' = m).symm
  have hrEq : r = r' := (by simpa [Array.index_usize, Array.make] using hrI : r' = r).symm
  subst hnEq; subst hmEq; subst hrEq
  have hnB : n.val < Leap.Refinement.Terms.termLen v4.en.t.scope := haB n (by simp [Array.make])
  have hmB : m.val < Leap.Refinement.Terms.termLen v4.en.t.scope := haB m (by simp [Array.make])
  have hrB : r.val < Leap.Refinement.Terms.termLen v4.en.t.scope := haB r (by simp [Array.make])
  have hx14 := hx13.trans hx4
  obtain ⟨hst5, hx5, hn5, hlamB⟩ := v_bits_lam_rawP hst4 (hst.vworld_mono hW hx14) hgvB
    (by rw [hn4, hn3, hn2, hn1]; omega) l4 hlam
  obtain ⟨hst6, hx6, hn6, hlhsB, -⟩ := v_app_rawP hst5 hlamB (fun z hz => by
    have h1 : z = n ∨ z = m ∨ z = r := by simpa [Array.to_slice, Array.make] using hz
    rcases h1 with rfl | rfl | rfl
    · exact termLen_mono_of_vext hst4 hst5 hx5 hnB
    · exact termLen_mono_of_vext hst4 hst5 hx5 hmB
    · exact termLen_mono_of_vext hst4 hst5 hx5 hrB) l5 hlhs
  have hx46 := hx5.trans hx6
  have hx16 := hx14.trans hx46
  obtain ⟨hst7, hx7, hn7, hrhsB, hscMod, hscDiv, hscAdd, hscDec, hscPrf⟩ := v_bits_body_rawP hst6 (hst.vworld_mono hW hx16)
    (termLen_mono_of_vext hst4 hst6 hx46 hgvB) (termLen_mono_of_vext hst4 hst6 hx46 hnB)
    (termLen_mono_of_vext hst4 hst6 hx46 hmB) (termLen_mono_of_vext hst4 hst6 hx46 hrB)
    (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hrhs
  have hx17 := hx16.trans hx7
  have hN7 := termLen_mono_of_vext hst1 hst7 (((((hx2.trans hx3).trans hx4).trans hx46).trans hx7)) (hrN.lt hst1)
  have hlhs7 := termLen_mono_of_vext hst6 hst7 hx7 hlhsB
  have hctx7 : ∀ pr0 ∈ ctx.to_slice.val, pr0.2.val < Leap.Refinement.Terms.termLen v7.en.t.scope := fun pr0 hpr0 =>
    termLen_mono_of_vext hst4 hst7 (hx46.trans hx7) (hctxB pr0 (by simpa [Array.to_slice] using hpr0))
  have hW7 := hst.vworld_mono hW hx17
  obtain ⟨modH, hmodH⟩ := holds_const_arityP hst7 hW7 (cfootprint_of_vext hfMod hx17) hkMod
    hN7 hlhs7 hrhsB hctx7 (.inr (.inr (.inl hscMod))) l7 hh1
  obtain ⟨divH, hdivH⟩ := holds_const_arityP hst7 hW7 (cfootprint_of_vext hfDiv hx17) hkDiv
    hN7 hlhs7 hrhsB hctx7 (.inr (.inr (.inl hscDiv))) l7 hh1
  obtain ⟨addH, haddH⟩ := holds_const_arityP hst7 hW7 (cfootprint_of_vext hfAdd hx17) hkAdd
    hN7 hlhs7 hrhsB hctx7 (.inr (.inr (.inl hscAdd))) l7 hh1
  obtain ⟨decH, hdecH⟩ := holds_const_arityP hst7 hW7 (cfootprint_of_vext hfDec hx17) hkDec
    hN7 hlhs7 hrhsB hctx7 (.inr (.inr (.inl hscDec))) l7 hh1
  obtain ⟨prfH, hprfH⟩ := holds_const_arityP hst7 hW7 (cfootprint_of_vext hfPrf hx17) hkPrf
    hN7 hlhs7 hrhsB hctx7 (.inr (.inr (.inl hscPrf))) l7 hh1
  exact ⟨modH, divH, addH, decH, prfH, hmodH, hdivH, haddH, hdecH, hprfH⟩

/- Check 4 of `Verifier.bits_schemas` (`recLemmaType`, 7 holes), split out to keep heartbeat budget small. -/
start_proof verifier_bits_schemas_recP {v22 w : native.Verifier} {G22 : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Lh : LogicHeads L.E} {Fh : FuelHeads L.E} {Xh : FixHeads L.E} {Bh : BitsHeads L.E}
    {nat zero two : U32}
    {pn3 n3 pm3 m3 ph1 h1 n02 nn02 pc lem n21 m21 next nm lo hi ty1 : U32}
    {s6 : Slice (U32 × U32)}
    {v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 : native.Verifier}
    {o : Option InputId}
    {q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 q32 q33 q34 q35 q36 q37 : Cursor pureSignature}
    (hst22 : VState G22 Δ v22) (hW22 : VWorld v22 S_drop g K₀ L P Bl)
    (hL : LogicMatch v22 S_drop g K₀ L b.l Lh) (hF : FuelMatch v22 S_drop g K₀ L b.f Fh)
    (hX : FixMatch v22 S_drop g K₀ L b.x Xh) (hB : BitsMatch v22 S_drop g K₀ L b Bh)
    (hrN : VRead L v22 S_drop g K₀ List.nil .nil nat P.N)
    (hrZ : VRead L v22 S_drop g K₀ List.nil .nil zero (P.L 0))
    (hr2 : VRead L v22 S_drop g K₀ List.nil .nil two (P.L 2))
    (hnext : v22.next.val + 7 < 2 ^ 32)
    (l22 : AllReplies (LegalReply pureClosures o) q22)
    (hh_n3 : (Twin.Body.Kernel.native.Verifier.hole v22).eval (Twin.Body.Kernel.native.Verifier.hole v22).entry q22 = .ok (((pn3, n3), v23), q23))
    (l23 : AllReplies (LegalReply pureClosures o) q23)
    (hh_m3 : (Twin.Body.Kernel.native.Verifier.hole v23).eval (Twin.Body.Kernel.native.Verifier.hole v23).entry q23 = .ok (((pm3, m3), v24), q24))
    (l24 : AllReplies (LegalReply pureClosures o) q24)
    (hh_h1 : (Twin.Body.Kernel.native.Verifier.hole v24).eval (Twin.Body.Kernel.native.Verifier.hole v24).entry q24 = .ok (((ph1, h1), v25), q25))
    (l25 : AllReplies (LegalReply pureClosures o) q25)
    (hn02 : (Twin.Body.Kernel.native.Verifier.eq_nat v25 b.x n3 zero).eval (Twin.Body.Kernel.native.Verifier.eq_nat v25 b.x n3 zero).entry q25 = .ok ((n02, v26), q26))
    (l26 : AllReplies (LegalReply pureClosures o) q26)
    (hnn02 : (Twin.Body.Kernel.native.Verifier.not v26 b.l n02).eval (Twin.Body.Kernel.native.Verifier.not v26 b.l n02).entry q26 = .ok ((nn02, v27), q27))
    (l27 : AllReplies (LegalReply pureClosures o) q27)
    (hpc : (Twin.Body.Kernel.native.Verifier.c v27 b.proof).eval (Twin.Body.Kernel.native.Verifier.c v27 b.proof).entry q27 = .ok ((pc, v28), q28))
    (l28 : AllReplies (LegalReply pureClosures o) q28)
    (hlem : (Twin.Body.Kernel.native.Verifier.app v28 pc (bitwiseProofArgs b.proof_takes_m n3 m3 h1)).eval
      (Twin.Body.Kernel.native.Verifier.app v28 pc (bitwiseProofArgs b.proof_takes_m n3 m3 h1)).entry q28 = .ok ((lem, v29), q29))
    (l29 : AllReplies (LegalReply pureClosures o) q29)
    (hn21_ : (Twin.Body.Kernel.native.Verifier.app2 v29 b.div n3 two).eval (Twin.Body.Kernel.native.Verifier.app2 v29 b.div n3 two).entry q29 = .ok ((n21, v30), q30))
    (l30 : AllReplies (LegalReply pureClosures o) q30)
    (hm21_ : (Twin.Body.Kernel.native.Verifier.app2 v30 b.div m3 two).eval (Twin.Body.Kernel.native.Verifier.app2 v30 b.div m3 two).entry q30 = .ok ((m21, v31), q31))
    (l31 : AllReplies (LegalReply pureClosures o) q31)
    (hnext0 : (Twin.Body.Kernel.native.Verifier.pair v31 b.x n21 m21).eval (Twin.Body.Kernel.native.Verifier.pair v31 b.x n21 m21).entry q31 = .ok ((next, v32), q32))
    (l32 : AllReplies (LegalReply pureClosures o) q32)
    (hnm : (Twin.Body.Kernel.native.Verifier.pair v32 b.x n3 m3).eval (Twin.Body.Kernel.native.Verifier.pair v32 b.x n3 m3).entry q32 = .ok ((nm, v33), q33))
    (l33 : AllReplies (LegalReply pureClosures o) q33)
    (hlo : (Twin.Body.Kernel.native.Verifier.mu v33 b.x next).eval (Twin.Body.Kernel.native.Verifier.mu v33 b.x next).entry q33 = .ok ((lo, v34), q34))
    (l34 : AllReplies (LegalReply pureClosures o) q34)
    (hhi : (Twin.Body.Kernel.native.Verifier.mu v34 b.x nm).eval (Twin.Body.Kernel.native.Verifier.mu v34 b.x nm).entry q34 = .ok ((hi, v35), q35))
    (l35 : AllReplies (LegalReply pureClosures o) q35)
    (hlt1 : (Twin.Body.Kernel.native.Verifier.lt v35 b.f lo hi).eval (Twin.Body.Kernel.native.Verifier.lt v35 b.f lo hi).entry q35 = .ok ((ty1, v36), q36))
    (hs6 : s6.val = [(pn3, nat), (pm3, nat), (ph1, nn02)])
    (l36 : AllReplies (LegalReply pureClosures o) q36)
    (hty4 : (Twin.Body.Kernel.native.Verifier.typed v36 s6 ty1 lem).eval
      (Twin.Body.Kernel.native.Verifier.typed v36 s6 ty1 lem).entry q36 = .ok ((some (), w), q37)) :
    ∃ G37, VState G37 Δ w ∧ VExt v22 w ∧ w.next.val = v22.next.val + 7 ∧
      ClosedCheck L.E (tele3 P.N P.N (Lh.not (Xh.eqNat P (Model.Native.v 0) (P.L 0))))
        (Fh.ltApp P
          (Xh.mu P (Xh.pair P (ap₂ (Model.Native.w Bh.div) (Model.Native.v 0) (P.L 2))
            (ap₂ (Model.Native.w Bh.div) (Model.Native.v 1) (P.L 2))))
          (Xh.mu P (Xh.pair P (Model.Native.v 0) (Model.Native.v 1))))
        (Bh.proofApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2))
        (Bh.proofApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2)) := by
  have hs6Eq : s6 = Array.to_slice (Array.make 3#usize ([(pn3, nat), (pm3, nat), (ph1, nn02)])) := Slice.ext _ _ hs6
  subst hs6Eq
  obtain ⟨hst23, hx23, -, hf1', hn23, hl1', hrN23⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N)
      hst22 ⟨List.nodup_nil, by simp⟩ (by omega) l22 hh_n3
  obtain ⟨hst24, hx24, -, hf2', hn24, hl2', hrM24⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pn3]) (Γ := tele1 P.N) (D := P.N)
      hst23 ⟨by simp, by simpa using hl1'⟩ (by rw [hn23]; omega) l23 hh_m3
  let Γ2 := tele2 P.N P.N
  let D3' := Lh.not (Xh.eqNat P (Model.Native.v (k := 2) 0) (P.L 0))
  let Γ3 := tele3 P.N P.N D3'
  have hnd2' : ([pn3, pm3] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2', List.nodup_singleton _⟩
  obtain ⟨hst25, hx25, -, hf3', hn25, hl3', hrH25⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pn3, pm3]) (Γ := Γ2) (D := D3')
      hst24 ⟨hnd2', fun q hq => by simp at hq; rcases hq with rfl | rfl; exact Nat.lt_of_lt_of_le hl1' hx24.nextLe; exact hl2'⟩
      (by rw [hn24, hn23]; omega) l24 hh_h1
  have hx22_25 := (hx23.trans hx24).trans hx25
  have hrN2_25 : VRead L v25 S_drop g K₀ ([pn3, pm3]) Γ2 n3 (Model.Native.v (k := 2) 0) :=
    (VRead.wkVar (hrN23.mono hx24) hf2' hl2' Γ2).mono hx25
  have hlt2_25 : ∀ q ∈ ([pn3, pm3] : List U32), q.val < v25.next.val := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Nat.lt_of_lt_of_le hl1' (hx24.trans hx25).nextLe
    · cases List.mem_singleton.mp hq
      exact Nat.lt_of_lt_of_le hl2' hx25.nextLe
  have hrZ2_25 : VRead L v25 S_drop g K₀ ([pn3, pm3]) Γ2 zero (P.L 0) :=
    (hrZ.mono hx22_25).wkClosedEq (ps := [pn3, pm3]) (n := 2) Γ2 (e1 := P.L 0) hnd2' hlt2_25 rfl (model_w_w (P.lit 0))
  obtain ⟨hst26, hx26, hn26, hrN02⟩ := v_eq_natP hst25 (hst22.vworld_mono hW22 hx22_25) (hX.of_vext hx22_25) hrN2_25 hrZ2_25 l25 hn02
  have hx22_26 := hx22_25.trans hx26
  obtain ⟨hst27, hx27, hn27, hrNn02⟩ := v_notP hst26 (hL.of_vext hx22_26) hrN02 l26 hnn02
  have hx25_27 := hx26.trans hx27
  have hx22_27 := hx22_26.trans hx27
  have hrN3_27 : VRead L v27 S_drop g K₀ ([pn3, pm3, ph1]) Γ3 n3 (Model.Native.v (k := 3) 0) :=
    VRead.wkVar (hrN2_25.mono hx25_27) hf3' (Nat.lt_of_lt_of_le hl3' hx25_27.nextLe) Γ3
  revert hF hB hrN hr2 l27 hpc l28 hlem l29 hn21_ l30 hm21_ l31 hnext0 l32 hnm l33 hlo l34 hhi l35 hlt1 l36
    hty4 hn23 hl1' hx24 hf2' hn24 hl2' hrM24 hx25 hf3' hn25 hl3' hrH25 hn26 hst27 hn27 hrNn02 hx25_27 hx22_27
    hrN3_27 Γ3

resume_proof verifier_bits_schemas_recP := by
  have hrM3_27 : VRead L v27 S_drop g K₀ ([pn3, pm3, ph1]) Γ3 m3 (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrM24.mono (hx25.trans hx25_27)) hf3' (Nat.lt_of_lt_of_le hl3' hx25_27.nextLe) Γ3
  have hrH3_27 : VRead L v27 S_drop g K₀ ([pn3, pm3, ph1]) Γ3 h1 (Model.Native.v (k := 3) 2) := hrH25.mono hx25_27
  obtain ⟨hst28, hx28, hn28, hrPc⟩ := v_cP (ps := [pn3, pm3, ph1]) (Γ := Γ3) hst27
    ⟨hrH3_27.1, hrH3_27.2.1⟩ (cfootprint_of_vext hB.footProof hx22_27) hB.keptProof hB.proof l27 hpc
  obtain ⟨hst29, hx29, hn29, hrLem⟩ := v_bits_proofP hst28 (hB.of_vext (hx22_27.trans hx28)) hrPc
    (hrN3_27.mono hx28) (hrM3_27.mono hx28) (hrH3_27.mono hx28) l28 hlem
  have hx27_29 := hx28.trans hx29
  have hx22_29 := hx22_27.trans hx27_29
  have hr2_29 : VRead L v29 S_drop g K₀ ([pn3, pm3, ph1]) Γ3 two (P.L 2) :=
    (hr2.mono hx22_29).wkClosedEq Γ3 hrH3_27.1 (fun q hq => Nat.lt_of_lt_of_le (hrH3_27.2.1 q hq) hx27_29.nextLe)
  obtain ⟨hst30, hx30, hn30, hrN21⟩ := v_app2P hst29 (cfootprint_of_vext hB.footDiv hx22_29) hB.keptDiv hB.div
    (hrN3_27.mono hx27_29) hr2_29 l29 hn21_
  have hx27_30 := hx27_29.trans hx30
  have hx22_30 := hx22_29.trans hx30
  obtain ⟨hst31, hx31, hn31, hrM21⟩ := v_app2P hst30 (cfootprint_of_vext hB.footDiv hx22_30) hB.keptDiv hB.div
    (hrM3_27.mono hx27_30) (hr2_29.mono hx30) l30 hm21_
  have hx27_31 := hx27_30.trans hx31
  have hx22_31 := hx22_30.trans hx31
  obtain ⟨hst32, hx32, hn32, hrNext⟩ := v_pairP hst31 (hst22.vworld_mono hW22 hx22_31) (hX.of_vext hx22_31)
    (hrN21.mono hx31) hrM21 l31 hnext0
  have hx27_32 := hx27_31.trans hx32
  have hx22_32 := hx22_31.trans hx32
  obtain ⟨hst33, hx33, hn33, hrNm⟩ := v_pairP hst32 (hst22.vworld_mono hW22 hx22_32) (hX.of_vext hx22_32)
    (hrN3_27.mono hx27_32) (hrM3_27.mono hx27_32) l32 hnm
  have hx22_33 := hx22_32.trans hx33
  obtain ⟨hst34, hx34, hn34, hrLo⟩ := v_muP hst33 (hst22.vworld_mono hW22 hx22_33) (hX.of_vext hx22_33)
    (hrNext.mono hx33) (by rw [hn33, hn32, hn31, hn30, hn29, hn28, hn27, hn26, hn25, hn24, hn23]; omega) l33 hlo
  have hx22_34 := hx22_33.trans hx34
  obtain ⟨hst35, hx35, hn35, hrHi⟩ := v_muP hst34 (hst22.vworld_mono hW22 hx22_34) (hX.of_vext hx22_34)
    (hrNm.mono hx34) (by rw [hn34, hn33, hn32, hn31, hn30, hn29, hn28, hn27, hn26, hn25, hn24, hn23]; omega) l34 hhi
  have hx22_35 := hx22_34.trans hx35
  obtain ⟨hst36, hx36, hn36, hrTy1⟩ := v_ltP hst35 (hst22.vworld_mono hW22 hx22_35) (hF.of_vext hx22_35) (hrLo.mono hx35) hrHi l35 hlt1
  have hx27_36 := (((hx27_32.trans hx33).trans hx34).trans hx35).trans hx36
  have hx22_36 := hx22_35.trans hx36
  have hl1_36 : pn3.val < v36.next.val := Nat.lt_of_lt_of_le hl1' (((hx24.trans hx25).trans hx25_27).trans hx27_36).nextLe
  revert hn28 hn29 hrLem hx30 hn30 hx31 hn31 hx32 hn32 hx33 hn33 hx34 hn34 hx35 hn35 hst36 hx36 hn36 hrTy1
    hx27_36 hx22_36 hl1_36

finish_proof verifier_bits_schemas_recP := by
  have hl2_36 : pm3.val < v36.next.val := Nat.lt_of_lt_of_le hl2' ((hx25.trans hx25_27).trans hx27_36).nextLe
  have hl3_36 : ph1.val < v36.next.val := Nat.lt_of_lt_of_le hl3' (hx25_27.trans hx27_36).nextLe
  have hrN36_0 := hrN.mono hx22_36
  have hrN36_1 : VRead L v36 S_drop g K₀ ([pn3]) (tele1 P.N) nat P.N :=
    hrN36_0.wkClosedEq (tele1 P.N) (List.nodup_singleton _) (by simpa using hl1_36)
  have htele36 : VTeles L v36 S_drop g K₀ ([(pn3, nat), (pm3, nat), (ph1, nn02)] : List (U32 × U32)) Γ3 :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hl1_36 hrN36_0)
      (by simpa using hf2') hl2_36 hrN36_1) (by simpa using hf3') hl3_36 (hrNn02.mono hx27_36)
  obtain ⟨G37, hst37, hx37, hn37, hRecLem⟩ := typed_listCheck hst36 (hst22.vworld_mono hW22 hx22_36)
    (Γ := Γ3) (by rfl) (by rfl) (htele36) (by exact hrTy1) (by exact hrLem.mono ((((((hx30.trans hx31).trans hx32).trans hx33).trans hx34).trans hx35).trans hx36)) l36 hty4 rfl
  exact ⟨G37, hst37, hx22_36.trans hx37,
    by rw [hn37, hn36, hn35, hn34, hn33, hn32, hn31, hn30, hn29, hn28, hn27, hn26, hn25, hn24, hn23],
    hRecLem⟩

/- Check 3 of `Verifier.bits_schemas` (`onFalseBeta`, 11 holes), split out to keep heartbeat budget small. -/
start_proof verifier_bits_schemas_onFalseBetaP {v14 v22 : native.Verifier} {G14 : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {B : Bools L.E}
    {b : native.Bits} {Lh : LogicHeads L.E} {Fh : FuelHeads L.E} {Xh : FixHeads L.E} {Bh : BitsHeads L.E}
    {nat zero : U32}
    {ctx2 : Array (U32 × U32) 4#usize} {g2 : U32} {a2 : Array U32 3#usize}
    {n2 m2 r2 ph h of2 lhs1 rhs1 n01 nn01 : U32}
    {aof : Array U32 3#usize} {ar : Array U32 4#usize}
    {p0 p1 p2 p3 : U32 × U32} {s3 : Slice U32} {s4 : Slice (U32 × U32)}
    {v15 v16 v17 v18 v19 v20 v21 : native.Verifier}
    {o : Option InputId}
    {q14 q15 q16 q17 q18 q19 q20 q21 q22 : Cursor pureSignature}
    (hst14 : VState G14 Δ v14) (hW14 : VWorld v14 S_drop g K₀ L P (some B))
    (hL : LogicMatch v14 S_drop g K₀ L b.l Lh) (hF : FuelMatch v14 S_drop g K₀ L b.f Fh)
    (hX : FixMatch v14 S_drop g K₀ L b.x Xh) (hB : BitsMatch v14 S_drop g K₀ L b Bh)
    (hrN : VRead L v14 S_drop g K₀ List.nil .nil nat P.N)
    (hrZ : VRead L v14 S_drop g K₀ List.nil .nil zero (P.L 0))
    (hnext : v14.next.val + 11 < 2 ^ 32)
    (l14 : AllReplies (LegalReply pureClosures o) q14)
    (hbc2 : (Twin.Body.Kernel.native.Verifier.bits_context v14 b).eval
      (Twin.Body.Kernel.native.Verifier.bits_context v14 b).entry q14 = .ok ((some (ctx2, g2, a2), v15), q15))
    (hn2I : Array.index_usize a2 0#usize = .ok n2)
    (hm2I : Array.index_usize a2 1#usize = .ok m2)
    (hr2I : Array.index_usize a2 2#usize = .ok r2)
    (l15 : AllReplies (LegalReply pureClosures o) q15)
    (hh_h : (Twin.Body.Kernel.native.Verifier.hole v15).eval (Twin.Body.Kernel.native.Verifier.hole v15).entry q15 = .ok (((ph, h), v16), q16))
    (haof : aof.val = [n2, m2, r2])
    (l16 : AllReplies (LegalReply pureClosures o) q16)
    (hof2 : (Twin.Body.Kernel.native.Verifier.bits_on_false v16 b g2 aof).eval
      (Twin.Body.Kernel.native.Verifier.bits_on_false v16 b g2 aof).entry q16 = .ok ((some of2, v17), q17))
    (hs3 : s3.val = [h])
    (l17 : AllReplies (LegalReply pureClosures o) q17)
    (hlhs1 : (Twin.Body.Kernel.native.Verifier.app v17 of2 s3).eval
      (Twin.Body.Kernel.native.Verifier.app v17 of2 s3).entry q17 = .ok ((lhs1, v18), q18))
    (har : ar.val = [n2, m2, r2, h])
    (l18 : AllReplies (LegalReply pureClosures o) q18)
    (hrhs1 : (Twin.Body.Kernel.native.Verifier.bits_right v18 b g2 ar).eval
      (Twin.Body.Kernel.native.Verifier.bits_right v18 b g2 ar).entry q18 = .ok ((some rhs1, v19), q19))
    (l19 : AllReplies (LegalReply pureClosures o) q19)
    (hn01 : (Twin.Body.Kernel.native.Verifier.eq_nat v19 b.x n2 zero).eval
      (Twin.Body.Kernel.native.Verifier.eq_nat v19 b.x n2 zero).entry q19 = .ok ((n01, v20), q20))
    (l20 : AllReplies (LegalReply pureClosures o) q20)
    (hnn01 : (Twin.Body.Kernel.native.Verifier.not v20 b.l n01).eval
      (Twin.Body.Kernel.native.Verifier.not v20 b.l n01).entry q20 = .ok ((nn01, v21), q21))
    (hp0 : Array.index_usize ctx2 0#usize = .ok p0)
    (hp1 : Array.index_usize ctx2 1#usize = .ok p1)
    (hp2 : Array.index_usize ctx2 2#usize = .ok p2)
    (hp3 : Array.index_usize ctx2 3#usize = .ok p3)
    (hs4 : s4.val = [p0, p1, p2, p3, (ph, nn01)])
    (l21 : AllReplies (LegalReply pureClosures o) q21)
    (hh3 : (Twin.Body.Kernel.native.Verifier.holds v21 s4 nat lhs1 rhs1).eval
      (Twin.Body.Kernel.native.Verifier.holds v21 s4 nat lhs1 rhs1).entry q21 = .ok ((some (), v22), q22)) :
    ∃ G22, VState G22 Δ v22 ∧ VExt v14 v22 ∧ v22.next.val = v14.next.val + 11 ∧
      ClosedCheck L.E ((BitsHeads.bitsCtx P B Fh Xh).snoc (Lh.not (Xh.eqNat P (Model.Native.v 1) (P.L 0)))) P.N
        (.app (Bh.onFalse P B Lh Xh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) (Model.Native.v 4))
        (Bh.right P B Lh Xh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) := by
  have haofEq : aof = Array.make 3#usize ([n2, m2, r2]) := Aeneas.Std.Array.ext _ _ haof
  have harEq : ar = Array.make 4#usize ([n2, m2, r2, h]) := Aeneas.Std.Array.ext _ _ har
  have hs3Eq : s3 = Array.to_slice (Array.make 1#usize ([h])) := Slice.ext _ _ hs3
  have hs4Eq : s4 = Array.to_slice (Array.make 5#usize ([p0, p1, p2, p3, (ph, nn01)])) := Slice.ext _ _ hs4
  subst haofEq harEq hs3Eq hs4Eq
  obtain ⟨_, pg2, pm2, n2', pn2, m2', pr2, r2', ba2_2, nat2, rt2, hB5, hst15, hx15, hn15, hctx2Eq, ha2Eq, htele15, hrG15, hrN15, hrM15, hrR15⟩ :=
    v_bits_contextP hst14 hW14 hX hF (by omega) l14 hbc2
  cases Option.some.inj hB5; subst hctx2Eq; subst ha2Eq
  have hn2Eq : n2 = n2' := (by simpa [Array.index_usize, Array.make] using hn2I : n2' = n2).symm
  have hm2Eq : m2 = m2' := (by simpa [Array.index_usize, Array.make] using hm2I : m2' = m2).symm
  have hr2Eq : r2 = r2' := (by simpa [Array.index_usize, Array.make] using hr2I : r2' = r2).symm
  have hp0Eq : p0 = (pg2, ba2_2) := (by simpa [Array.index_usize, Array.make] using hp0 : (pg2, ba2_2) = p0).symm
  have hp1Eq : p1 = (pm2, nat2) := (by simpa [Array.index_usize, Array.make] using hp1 : (pm2, nat2) = p1).symm
  have hp2Eq : p2 = (pn2, nat2) := (by simpa [Array.index_usize, Array.make] using hp2 : (pn2, nat2) = p2).symm
  have hp3Eq : p3 = (pr2, rt2) := (by simpa [Array.index_usize, Array.make] using hp3 : (pr2, rt2) = p3).symm
  subst hn2Eq; subst hm2Eq; subst hr2Eq; subst hp0Eq; subst hp1Eq; subst hp2Eq; subst hp3Eq
  let D4 := Lh.not (Xh.eqNat P (Model.Native.v (k := 4) 1) (P.L 0))
  let Γ5 := (BitsHeads.bitsCtx P B Fh Xh).snoc D4
  obtain ⟨hst16, hx16', -, hfH, hn16, hlH, hrH16⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg2, pm2, pn2, pr2])
      (Γ := BitsHeads.bitsCtx P B Fh Xh) (D := D4) hst15 ⟨hrG15.1, hrG15.2.1⟩ (by rw [hn15]; omega) l15 hh_h
  have hx14_16 := hx15.trans hx16'
  have hrG16 : VRead L v16 S_drop g K₀ ([pg2, pm2, pn2, pr2, ph]) Γ5 g2 (Model.Native.v (k := 5) 0) :=
    VRead.wkVar (hrG15.mono hx16') hfH hlH Γ5
  have hrN16 : VRead L v16 S_drop g K₀ ([pg2, pm2, pn2, pr2, ph]) Γ5 n2 (Model.Native.v (k := 5) 1) :=
    VRead.wkVar (hrN15.mono hx16') hfH hlH Γ5
  have hrM16 : VRead L v16 S_drop g K₀ ([pg2, pm2, pn2, pr2, ph]) Γ5 m2 (Model.Native.v (k := 5) 2) :=
    VRead.wkVar (hrM15.mono hx16') hfH hlH Γ5
  have hrR16 : VRead L v16 S_drop g K₀ ([pg2, pm2, pn2, pr2, ph]) Γ5 r2 (Model.Native.v (k := 5) 3) :=
    VRead.wkVar (hrR15.mono hx16') hfH hlH Γ5
  have hrH16' : VRead L v16 S_drop g K₀ ([pg2, pm2, pn2, pr2, ph]) Γ5 h (Model.Native.v (k := 5) 4) := hrH16
  obtain ⟨_, hB6, hst17, hx17', hn17, hrOf17⟩ := v_bits_on_falseP hst16 (hst14.vworld_mono hW14 hx14_16)
    (hL.of_vext hx14_16) (hX.of_vext hx14_16) (hB.of_vext hx14_16) hrG16 hrN16 hrM16 hrR16
    (by rw [hn16, hn15]; omega) l16 hof2
  cases Option.some.inj hB6
  revert hrN hrZ l17 hlhs1 l18 hrhs1 l19 hn01 l20 hnn01 l21 hh3 hn15 htele15 hrG15 hrN15 hx16' hfH hn16 hlH
    hx14_16 hrG16 hrN16 hrM16 hrR16 hrH16' hst17 hx17' hn17 hrOf17 Γ5

finish_proof verifier_bits_schemas_onFalseBetaP := by
  obtain ⟨hst18, hx18', hn18, hrLhs18⟩ := v_app1P hst17 hrOf17 (hrH16'.mono hx17') l17 hlhs1
  have hx16_18 := hx17'.trans hx18'
  have hx14_18 := hx14_16.trans hx16_18
  obtain ⟨_, hB7, hst19, hx19', hn19, hrRhs19⟩ := v_bits_rightP hst18 (hst14.vworld_mono hW14 hx14_18)
    (hL.of_vext hx14_18) (hX.of_vext hx14_18) (hB.of_vext hx14_18)
    (hrG16.mono hx16_18) (hrN16.mono hx16_18) (hrM16.mono hx16_18) (hrR16.mono hx16_18) (hrH16'.mono hx16_18) l18 hrhs1
  cases Option.some.inj hB7
  have hx15_19 := (hx16'.trans hx16_18).trans hx19'
  have hx14_19 := hx14_18.trans hx19'
  have hrZ19_4 : VRead L v19 S_drop g K₀ ([pg2, pm2, pn2, pr2]) (BitsHeads.bitsCtx P B Fh Xh) zero (P.L 0) :=
    (hrZ.mono hx14_19).wkClosedEq (BitsHeads.bitsCtx P B Fh Xh) hrG15.1
      (fun q hq => Nat.lt_of_lt_of_le (hrG15.2.1 q hq) hx15_19.nextLe)
  obtain ⟨hst20, hx20, hn20, hrN01⟩ := v_eq_natP hst19 (hst14.vworld_mono hW14 hx14_19) (hX.of_vext hx14_19)
    (hrN15.mono hx15_19) hrZ19_4 l19 hn01
  have hx14_20 := hx14_19.trans hx20
  obtain ⟨hst21, hx21, hn21, hrNn01⟩ := v_notP hst20 (hL.of_vext hx14_20) hrN01 l20 hnn01
  have hx15_21 := (hx15_19.trans hx20).trans hx21
  have hx14_21 := hx14_20.trans hx21
  have hlH21 : ph.val < v21.next.val := Nat.lt_of_lt_of_le hlH (((hx16_18.trans hx19').trans hx20).trans hx21).nextLe
  have htele21 : VTeles L v21 S_drop g K₀ ([(pg2, ba2_2), (pm2, nat2), (pn2, nat2), (pr2, rt2), (ph, nn01)] : List (U32 × U32)) Γ5 :=
    VTeles.snoc (htele15.mono hx15_21) (by simpa using hfH) hlH21 hrNn01
  have hrNat21 : VRead L v21 S_drop g K₀ ([pg2, pm2, pn2, pr2, ph]) Γ5 nat P.N :=
    (hrN.mono hx14_21).wkClosedEq Γ5 hrH16'.1
      (fun q hq => Nat.lt_of_lt_of_le (hrH16'.2.1 q hq) (((hx16_18.trans hx19').trans hx20).trans hx21).nextLe)
  obtain ⟨G22, hst22, hx22, hn22, hOnFalseBeta⟩ := holds_listCheck hst21 (hst14.vworld_mono hW14 hx14_21)
    (Γ := Γ5) (by rfl) (by rfl) (htele21) (by exact hrNat21) (by exact hrLhs18.mono ((hx19'.trans hx20).trans hx21)) (by exact hrRhs19.mono (hx20.trans hx21)) l21 hh3 rfl
  exact ⟨G22, hst22, hx14_21.trans hx22,
    by rw [hn22, hn21, hn20, hn19, hn18, hn17, hn16, hn15], hOnFalseBeta⟩

start_proof verifier_bits_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Lh : LogicHeads L.E} {Fh : FuelHeads L.E} {Xh : FixHeads L.E}
    {Bh : BitsHeads L.E} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L b.l Lh) (hF : FuelMatch v S_drop g K₀ L b.f Fh)
    (hX : FixMatch v S_drop g K₀ L b.x Xh) (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hnext : v.next.val + 47 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_schemas v b).eval
      (Twin.Body.Kernel.native.Verifier.bits_schemas v b).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 47 ∧
      ClosedCheck L.E (BitsHeads.bitsCtx P B Fh Xh) P.N
        (ap (Bh.lam P B Lh Fh Xh (Model.Native.v 0)) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Bh.body P B Lh Xh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) ∧
      ClosedCheck L.E (BitsHeads.bitsCtx P B Fh Xh) (arrow (Lh.not (Xh.eqNat P (Model.Native.v 1) (P.L 0))) P.N)
        (Bh.onFalse P B Lh Xh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Bh.onFalse P B Lh Xh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) ∧
      ClosedCheck L.E ((BitsHeads.bitsCtx P B Fh Xh).snoc (Lh.not (Xh.eqNat P (Model.Native.v 1) (P.L 0)))) P.N
        (.app (Bh.onFalse P B Lh Xh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) (Model.Native.v 4))
        (Bh.right P B Lh Xh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) ∧
      ClosedCheck L.E (tele3 P.N P.N (Lh.not (Xh.eqNat P (Model.Native.v 0) (P.L 0))))
        (Fh.ltApp P
          (Xh.mu P (Xh.pair P (ap₂ (Model.Native.w Bh.div) (Model.Native.v 0) (P.L 2))
                              (ap₂ (Model.Native.w Bh.div) (Model.Native.v 1) (P.L 2))))
          (Xh.mu P (Xh.pair P (Model.Native.v 0) (Model.Native.v 1))))
        (Bh.proofApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2))
        (Bh.proofApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2)) := by
  rw [Twin.Body.Kernel.native.Verifier.bits_schemas.eq_body] at hcall
  -- Preamble + Check 1 (19 holes)
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨zero, v2⟩, _, hzero, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨two, v3⟩, _, htwo, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨⟨o0, v4⟩, _, hbc, l4, hcall⟩ := body_bind_legal l3 hcall
  rcases o0 with _ | triple
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rcases triple with ⟨ctx, gv, a⟩
  obtain ⟨n, hnI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨m, hmI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨r, hrI, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨⟨o1, v5⟩, _, hlam, l5, hcall⟩ := body_bind_legal l4 hcall
  rcases o1 with _ | lam
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨lhs, v6⟩, _, hlhs, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨⟨o2, v7⟩, _, hrhs, l7, hcall⟩ := body_bind_legal l6 hcall
  rcases o2 with _ | rhs
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o3, v8⟩, _, hh1, l8, hcall2⟩ := body_bind_legal l7 hcall
  rcases o3 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall2; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  obtain ⟨hst2, hx2, hn2, hrZ⟩ := v_litP (ps := List.nil) (Γ := .nil) hst1 (hst.vworld_mono hW hx1) ⟨List.nodup_nil, by simp⟩ l1 hzero
  obtain ⟨hst3, hx3, hn3, hr2⟩ := v_litP (ps := List.nil) (Γ := .nil) hst2 (hst.vworld_mono hW (hx1.trans hx2)) ⟨List.nodup_nil, by simp⟩ l2 htwo
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨B, pg, pm, n', pn, m', pr, r', ba2, nat', rt', hBl, hst4, hx4, hn4, hctxEq, haEq, htele4, hrG4, hrN4, hrM4, hrR4⟩ :=
    v_bits_contextP hst3 (hst.vworld_mono hW hx13) (hX.of_vext hx13) (hF.of_vext hx13) (by rw [hn3, hn2, hn1]; omega) l3 hbc
  subst hBl; subst hctxEq; subst haEq
  have hnEq : n = n' := (by simpa [Array.index_usize, Array.make] using hnI : n' = n).symm
  have hmEq : m = m' := (by simpa [Array.index_usize, Array.make] using hmI : m' = m).symm
  have hrEq : r = r' := (by simpa [Array.index_usize, Array.make] using hrI : r' = r).symm
  subst hnEq; subst hmEq; subst hrEq
  have hx14 := hx13.trans hx4
  obtain ⟨_, hB1, hst5, hx5, hn5, hrLam5⟩ := v_bits_lamP hst4 (hst.vworld_mono hW hx14)
    (hL.of_vext hx14) (hF.of_vext hx14) (hX.of_vext hx14) (hB.of_vext hx14) hrG4
    (by rw [hn4, hn3, hn2, hn1]; omega) l4 hlam
  revert l5 hlhs l6 hrhs l7 hh1 l8 hcall2 hn1 hrN hx2 hn2 hrZ hx3 hn3 hr2 hx4 hn4 htele4 hrG4 hrN4 hrM4 hrR4
    hx14 hB1 hst5 hx5 hn5 hrLam5

resume_proof verifier_bits_schemas_soundP_parts := by
  cases Option.some.inj hB1
  obtain ⟨hst6, hx6, hn6, hrLhs6⟩ := v_app3sP hst5 hrLam5 (hrN4.mono hx5) (hrM4.mono hx5) (hrR4.mono hx5) l5 hlhs
  have hx46 := hx5.trans hx6
  have hx16 := hx14.trans hx46
  obtain ⟨_, hB2, hst7, hx7, hn7, hrRhs7⟩ := v_bits_bodyP hst6 (hst.vworld_mono hW hx16)
    (hL.of_vext hx16) (hX.of_vext hx16) (hB.of_vext hx16)
    (hrG4.mono hx46) (hrN4.mono hx46) (hrM4.mono hx46) (hrR4.mono hx46)
    (by rw [hn6, hn5, hn4, hn3, hn2, hn1]; omega) l6 hrhs
  cases Option.some.inj hB2
  have hx47 := hx46.trans hx7
  have hx17 := hx14.trans hx47
  have hrNat7 : VRead L v7 S_drop g K₀ ([pg, pm, pn, pr]) (BitsHeads.bitsCtx P B Fh Xh) nat P.N :=
    (hrN.mono (((hx2.trans hx3).trans hx4).trans hx47)).wkClosedEq (BitsHeads.bitsCtx P B Fh Xh) hrG4.1
      (fun q hq => Nat.lt_of_lt_of_le (hrG4.2.1 q hq) hx47.nextLe)
  revert hn6 hrLhs6 hst7 hx7 hn7 hrRhs7 hx47 hx17 hrNat7

resume_proof verifier_bits_schemas_soundP_parts := by
  obtain ⟨G8, hst8, hx8, hn8, hBodyBeta⟩ := holds_listCheck hst7 (hst.vworld_mono hW hx17)
    (Γ := BitsHeads.bitsCtx P B Fh Xh)
    (by rfl) (by rfl) (htele4.mono hx47) (by exact hrNat7) (by exact hrLhs6.mono hx7) (by exact hrRhs7) l7 hh1 rfl
  have hx18 := hx17.trans hx8
  have hn8' : v8.next.val = v.next.val + 19 := by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2 (10 holes -> 29): onFalseType
  obtain ⟨⟨o4, v9⟩, _, hbc1, l9, hcall2⟩ := body_bind_legal l8 hcall2
  rcases o4 with _ | triple1
  · obtain ⟨fin, _⟩ := body_lift_ok hcall2; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rcases triple1 with ⟨ctx1, g1, a1⟩
  obtain ⟨n1, hn1I, hcall2⟩ := body_bind_lift_ok hcall2
  obtain ⟨m1, hm1I, hcall2⟩ := body_bind_lift_ok hcall2
  obtain ⟨r1, hr1I, hcall2⟩ := body_bind_lift_ok hcall2
  obtain ⟨⟨o5, v10⟩, _, hof1, l10, hcall2⟩ := body_bind_legal l9 hcall2
  rcases o5 with _ | of1
  · obtain ⟨fin, _⟩ := body_lift_ok hcall2; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨n0, v11⟩, _, hn0, l11, hcall2⟩ := body_bind_legal l10 hcall2
  obtain ⟨⟨nn0, v12⟩, _, hnn0, l12, hcall2⟩ := body_bind_legal l11 hcall2
  obtain ⟨⟨ty, v13⟩, _, hty, l13, hcall2⟩ := body_bind_legal l12 hcall2
  obtain ⟨s2, hs2, hcall2⟩ := body_bind_lift_ok hcall2; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o6, v14⟩, _, hty2, l14, hcall3⟩ := body_bind_legal l13 hcall2
  rcases o6 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall3; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨_, pg1, pm1, n1', pn1, m1', pr1, r1', ba2_1, nat1, rt1, hB3, hst9, hx9, hn9, hctx1Eq, ha1Eq, htele9, hrG9, hrN9, hrM9, hrR9⟩ :=
    v_bits_contextP hst8 (hst.vworld_mono hW hx18) (hX.of_vext hx18) (hF.of_vext hx18) (by omega) l8 hbc1
  revert hx8 hBodyBeta hx18 hn8' l9 hn1I hm1I hr1I hof1 l10 hn0 l11 hnn0 l12 hty l13 hty2 l14 hcall3 hB3 hst9
    hx9 hn9 hctx1Eq ha1Eq htele9 hrG9 hrN9 hrM9 hrR9

resume_proof verifier_bits_schemas_soundP_parts := by
  cases Option.some.inj hB3; subst hctx1Eq; subst ha1Eq
  have hn1Eq : n1 = n1' := (by simpa [Array.index_usize, Array.make] using hn1I : n1' = n1).symm
  have hm1Eq : m1 = m1' := (by simpa [Array.index_usize, Array.make] using hm1I : m1' = m1).symm
  have hr1Eq : r1 = r1' := (by simpa [Array.index_usize, Array.make] using hr1I : r1' = r1).symm
  subst hn1Eq; subst hm1Eq; subst hr1Eq
  have hx19 := hx18.trans hx9
  obtain ⟨_, hB4, hst10, hx10, hn10, hrOf10⟩ := v_bits_on_falseP hst9 (hst.vworld_mono hW hx19)
    (hL.of_vext hx19) (hX.of_vext hx19) (hB.of_vext hx19) hrG9 hrN9 hrM9 hrR9 (by rw [hn9]; omega) l9 hof1
  cases Option.some.inj hB4
  have hx1_10 := hx19.trans hx10
  have hx2_10 : VExt v2 v10 := ((((hx3.trans hx4).trans hx47).trans hx8).trans hx9).trans hx10
  have hrZ10 : VRead L v10 S_drop g K₀ ([pg1, pm1, pn1, pr1]) (BitsHeads.bitsCtx P B Fh Xh) zero (P.L 0) :=
    (hrZ.mono hx2_10).wkClosedEq (BitsHeads.bitsCtx P B Fh Xh) hrG9.1
      (fun q hq => Nat.lt_of_lt_of_le (hrG9.2.1 q hq) hx10.nextLe)
  obtain ⟨hst11, hx11, hn11, hrN0⟩ := v_eq_natP hst10 (hst.vworld_mono hW hx1_10) (hX.of_vext hx1_10)
    (hrN9.mono hx10) hrZ10 l10 hn0
  have hx1_11 := hx1_10.trans hx11
  obtain ⟨hst12, hx12, hn12, hrNn0⟩ := v_notP hst11 (hL.of_vext hx1_11) hrN0 l11 hnn0
  have hx9_12 := (hx10.trans hx11).trans hx12
  have hrNat12 : VRead L v12 S_drop g K₀ ([pg1, pm1, pn1, pr1]) (BitsHeads.bitsCtx P B Fh Xh) nat P.N :=
    (hrN.mono ((hx2.trans hx2_10).trans (hx11.trans hx12))).wkClosedEq (BitsHeads.bitsCtx P B Fh Xh) hrG9.1
      (fun q hq => Nat.lt_of_lt_of_le (hrG9.2.1 q hq) hx9_12.nextLe)
  obtain ⟨hst13, hx13', hn13, hrTy13⟩ := v_arrowP hst12 hrNn0 hrNat12 l12 hty
  have hx9_13 := hx9_12.trans hx13'
  have hx1_13 := hx19.trans hx9_13
  revert hn10 hrOf10 hx2_10 hx11 hn11 hx12 hn12 hst13 hx13' hn13 hrTy13 hx9_13 hx1_13

resume_proof verifier_bits_schemas_soundP_parts := by
  obtain ⟨G14, hst14, hx14', hn14, hOnFalseType⟩ := typed_listCheck hst13 (hst.vworld_mono hW hx1_13)
    (Γ := BitsHeads.bitsCtx P B Fh Xh)
    (by rfl) (by rfl) (htele9.mono hx9_13) (by exact hrTy13) (by exact hrOf10.mono ((hx11.trans hx12).trans hx13')) l13 hty2 rfl
  have hx1_14 := hx1_13.trans hx14'
  have hn14' : v14.next.val = v.next.val + 29 := by rw [hn14, hn13, hn12, hn11, hn10, hn9, hn8']
  -- Check 3 (11 holes -> 40): onFalseBeta
  obtain ⟨⟨o7, v15⟩, _, hbc2, l15, hcall3⟩ := body_bind_legal l14 hcall3
  rcases o7 with _ | triple2
  · obtain ⟨fin, _⟩ := body_lift_ok hcall3; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rcases triple2 with ⟨ctx2, g2, a2⟩
  obtain ⟨n2, hn2I, hcall3⟩ := body_bind_lift_ok hcall3
  revert hst14 hx14' hOnFalseType hx1_14 hn14' hbc2 l15 hcall3 hn2I

resume_proof verifier_bits_schemas_soundP_parts := by
  obtain ⟨m2, hm2I, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨r2, hr2I, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨⟨⟨ph, h⟩, v16⟩, _, hh_h, l16, hcall3⟩ := body_bind_legal l15 hcall3
  obtain ⟨⟨o8, v17⟩, _, hof2, l17, hcall3⟩ := body_bind_legal l16 hcall3
  rcases o8 with _ | of2
  · obtain ⟨fin, _⟩ := body_lift_ok hcall3; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨s3, hs3, hcall3⟩ := body_bind_lift_ok hcall3; simp only [lift] at hs3
  obtain ⟨⟨lhs1, v18⟩, _, hlhs1, l18, hcall3⟩ := body_bind_legal l17 hcall3
  obtain ⟨⟨o9, v19⟩, _, hrhs1, l19, hcall3⟩ := body_bind_legal l18 hcall3
  rcases o9 with _ | rhs1
  · obtain ⟨fin, _⟩ := body_lift_ok hcall3; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨n01, v20⟩, _, hn01, l20, hcall3⟩ := body_bind_legal l19 hcall3
  obtain ⟨⟨nn01, v21⟩, _, hnn01, l21, hcall3⟩ := body_bind_legal l20 hcall3
  obtain ⟨p0, hp0, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨p1, hp1, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨p2, hp2, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨p3, hp3, hcall3⟩ := body_bind_lift_ok hcall3
  obtain ⟨s4, hs4, hcall3⟩ := body_bind_lift_ok hcall3; simp only [lift] at hs4
  obtain ⟨⟨o10, v22⟩, _, hh3, l22, hcall4⟩ := body_bind_legal l21 hcall3
  rcases o10 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall4; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hx2_14 : VExt v2 v14 := (hx2_10.trans ((hx11.trans hx12).trans hx13')).trans hx14'
  obtain ⟨G22, hst22, hx14_22, hn14_22, hOnFalseBeta⟩ := verifier_bits_schemas_onFalseBetaP
    hst14 (hst.vworld_mono hW hx1_14) (hL.of_vext hx1_14) (hF.of_vext hx1_14) (hX.of_vext hx1_14) (hB.of_vext hx1_14)
    (hrN.mono (hx2.trans hx2_14)) (hrZ.mono hx2_14) (by omega)
    l14 hbc2 hn2I hm2I hr2I l15 hh_h rfl l16 hof2
    (by rw [← Result.ok_injective hs3]; rfl) l17 hlhs1 rfl l18 hrhs1 l19 hn01 l20 hnn01
    hp0 hp1 hp2 hp3 (by rw [← Result.ok_injective hs4]; rfl) l21 hh3
  have hx1_22 := hx1_14.trans hx14_22
  have hn22' : v22.next.val = v.next.val + 40 := by rw [hn14_22, hn14']
  -- Check 4 (7 holes -> 47): recLemmaType
  obtain ⟨⟨⟨pn3, n3⟩, v23⟩, _, hh_n3, l23, hcall4⟩ := body_bind_legal l22 hcall4
  obtain ⟨⟨⟨pm3, m3⟩, v24⟩, _, hh_m3, l24, hcall4⟩ := body_bind_legal l23 hcall4
  obtain ⟨⟨⟨ph1, h1⟩, v25⟩, _, hh_h1, l25, hcall4⟩ := body_bind_legal l24 hcall4
  obtain ⟨⟨n02, v26⟩, _, hn02, l26, hcall4⟩ := body_bind_legal l25 hcall4
  obtain ⟨⟨nn02, v27⟩, _, hnn02, l27, hcall4⟩ := body_bind_legal l26 hcall4
  obtain ⟨⟨pc, v28⟩, _, hpc, l28, hcall4⟩ := body_bind_legal l27 hcall4
  obtain ⟨⟨v29, lem⟩, _, hchoice, l29, hcall4⟩ := body_bind_legal l28 hcall4
  revert l22 hcall4 hx2_14 hst22 hx14_22 hOnFalseBeta hx1_22 hn22' hh_n3 l23 hh_m3 l24 hh_h1 l25 hn02 l26
    hnn02 l27 hpc l28 hchoice l29

resume_proof verifier_bits_schemas_soundP_parts := by
  have picked := bitwiseProofBranch b.proof_takes_m n3 m3 h1 hchoice
  obtain ⟨⟨lem', v29'⟩, q', hlem, hswap⟩ := body_bind_ok picked
  obtain ⟨heq, hrest⟩ := body_lift_ok hswap
  obtain ⟨hv, hl⟩ := Prod.mk.inj (Result.ok_injective heq)
  subst v29' lem' q'
  obtain ⟨⟨n21, v30⟩, _, hn21_, l30, hcall4⟩ := body_bind_legal l29 hcall4
  obtain ⟨⟨m21, v31⟩, _, hm21_, l31, hcall4⟩ := body_bind_legal l30 hcall4
  obtain ⟨⟨next, v32⟩, _, hnext0, l32, hcall4⟩ := body_bind_legal l31 hcall4
  obtain ⟨⟨nm, v33⟩, _, hnm, l33, hcall4⟩ := body_bind_legal l32 hcall4
  obtain ⟨⟨lo, v34⟩, _, hlo, l34, hcall4⟩ := body_bind_legal l33 hcall4
  obtain ⟨⟨hi, v35⟩, _, hhi, l35, hcall4⟩ := body_bind_legal l34 hcall4
  obtain ⟨⟨ty1, v36⟩, _, hlt1, l36, hcall4⟩ := body_bind_legal l35 hcall4
  obtain ⟨s6, hs6, hcall4⟩ := body_bind_lift_ok hcall4; simp only [lift] at hs6
  obtain ⟨⟨o11, v37⟩, _, hty4, _, hcall4⟩ := body_bind_legal l36 hcall4
  rcases o11 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall4; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨fin, _⟩ := body_lift_ok hcall4; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  have hx2_22 : VExt v2 v22 := hx2_14.trans hx14_22
  have hx3_22 : VExt v3 v22 := (((hx4.trans hx47).trans hx8).trans ((hx9.trans hx9_13).trans hx14')).trans hx14_22
  revert hlem l29 hn21_ l30 hm21_ l31 hnext0 l32 hnm l33 hlo l34 hhi l35 hlt1 l36 hs6 hty4 hx2_22 hx3_22

finish_proof verifier_bits_schemas_soundP_parts := by
  dsimp only at hh_n3 hh_m3 hh_h1 hn02 hnn02 hpc hlem hn21_ hm21_ hnext0 hnm hlo hhi hlt1 hty4
  obtain ⟨G37, hst37, hx22_37, hn22_37, hRecLem⟩ := verifier_bits_schemas_recP
    hst22 (hst.vworld_mono hW hx1_22) (hL.of_vext hx1_22) (hF.of_vext hx1_22) (hX.of_vext hx1_22) (hB.of_vext hx1_22)
    (hrN.mono (hx2.trans hx2_22)) (hrZ.mono hx2_22) (hr2.mono hx3_22) (by omega)
    l22 hh_n3 l23 hh_m3 l24 hh_h1 l25 hn02 l26 hnn02 l27 hpc
    l28 hlem l29 hn21_ l30 hm21_
    l31 hnext0 l32 hnm l33 hlo l34 hhi l35 hlt1
    (by rw [← Result.ok_injective hs6]; rfl) l36 hty4
  exact ⟨G37, B, rfl, hst37, hx1_22.trans hx22_37, by rw [hn22_37, hn22'],
    hBodyBeta, hOnFalseType, hOnFalseBeta, hRecLem⟩

/-- Twin `Verifier.bits_schemas` (`native.rs:1890-1933`, 47 holes): yields the 4 recursion-step
schemas of `BitsSchC`. -/
theorem verifier_bits_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Lh : LogicHeads L.E} {Fh : FuelHeads L.E} {Xh : FixHeads L.E}
    {Bh : BitsHeads L.E} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hL : LogicMatch v S_drop g K₀ L b.l Lh) (hF : FuelMatch v S_drop g K₀ L b.f Fh)
    (hX : FixMatch v S_drop g K₀ L b.x Xh) (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hnext : v.next.val + 47 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_schemas v b).eval
      (Twin.Body.Kernel.native.Verifier.bits_schemas v b).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 47 ∧
      ClosedCheck L.E (BitsHeads.bitsCtx P B Fh Xh) P.N
        (ap (Bh.lam P B Lh Fh Xh (Model.Native.v 0)) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Bh.body P B Lh Xh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) ∧
      ClosedCheck L.E (BitsHeads.bitsCtx P B Fh Xh) (arrow (Lh.not (Xh.eqNat P (Model.Native.v 1) (P.L 0))) P.N)
        (Bh.onFalse P B Lh Xh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Bh.onFalse P B Lh Xh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) ∧
      ClosedCheck L.E ((BitsHeads.bitsCtx P B Fh Xh).snoc (Lh.not (Xh.eqNat P (Model.Native.v 1) (P.L 0)))) P.N
        (.app (Bh.onFalse P B Lh Xh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) (Model.Native.v 4))
        (Bh.right P B Lh Xh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) ∧
      ClosedCheck L.E (tele3 P.N P.N (Lh.not (Xh.eqNat P (Model.Native.v 0) (P.L 0))))
        (Fh.ltApp P
          (Xh.mu P (Xh.pair P (ap₂ (Model.Native.w Bh.div) (Model.Native.v 0) (P.L 2))
                              (ap₂ (Model.Native.w Bh.div) (Model.Native.v 1) (P.L 2))))
          (Xh.mu P (Xh.pair P (Model.Native.v 0) (Model.Native.v 1))))
        (Bh.proofApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2))
        (Bh.proofApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2)) :=
  verifier_bits_schemas_soundP_parts hst hW hL hF hX hB hnext legal hcall

private theorem four_le_usize_max : 4 ≤ Usize.max := by scalar_tac

start_proof verifier_bits_function_schemas_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Xh : FixHeads L.E} {Bh : BitsHeads L.E}
    {fn : U32} {fnE : Expr L.ζ 0 0} {values : Array Bool 4#usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L b.x Xh) (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hfn : VRead L v S_drop g K₀ List.nil .nil fn fnE)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_function_schemas v b fn values).eval
      (Twin.Body.Kernel.native.Verifier.bits_function_schemas v b fn values).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧
      ClosedCheck L.E (tele3 (BitsHeads.boolArrow2 B) B.B B.B) B.B
        (ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2]))
        (ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2])) ∧
      ClosedCheck L.E (tele2 P.N P.N) B.B
        (ap₂ (Model.Native.w Bh.decide) (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1))
          (ap₂ (Model.Native.w Xh.decEqNat) (Model.Native.v 0) (Model.Native.v 1)))
        (ap₂ (Model.Native.w Bh.decide) (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1))
          (ap₂ (Model.Native.w Xh.decEqNat) (Model.Native.v 0) (Model.Native.v 1))) ∧
      ClosedCheck L.E (tele2 P.N P.N) B.B
        (ap₂ (Model.Native.w Bh.decide) (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1))
          (ap₂ (Model.Native.w Xh.decEqNat) (Model.Native.v 0) (Model.Native.v 1)))
        (ap₂ (Model.Native.w Xh.beq) (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 P.N P.N) P.N
        (ap₂ (Model.Native.w Bh.add) (Model.Native.v 0) (Model.Native.v 1))
        (ap₂ (Model.Native.w Bh.add) (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E tele0 (BitsHeads.boolArrow2 B) fnE fnE ∧
      (∀ u0 v0 : Bool, ClosedCheck L.E tele0 B.bool
        (ap fnE ([B.lit u0, B.lit v0])) (B.lit (tableFn values u0 v0))) := by
  rw [Twin.Body.Kernel.native.Verifier.bits_function_schemas.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, l1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨ob, hbt, hcall⟩ := body_bind_lift_ok hcall
  rcases ob with _ | bty
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨boolean, v2⟩, _, hb, l2, hcall⟩ := body_bind_legal l1 hcall
  obtain ⟨⟨o1, v3⟩, _, hba2, l3, hcall⟩ := body_bind_legal l2 hcall
  rcases o1 with _ | ba2
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  -- Check 1 (3 holes): fApp
  obtain ⟨⟨⟨pg, gv⟩, v4⟩, _, hh1, l4, hcall⟩ := body_bind_legal l3 hcall
  obtain ⟨⟨⟨pu, u⟩, v5⟩, _, hh2, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨⟨pv, vv⟩, v6⟩, _, hh3, l6, hcall⟩ := body_bind_legal l5 hcall
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨e, v7⟩, _, happ1, l7, hcall⟩ := body_bind_legal l6 hcall
  obtain ⟨s1, hs1, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs1; cases Result.ok_injective hs1
  obtain ⟨⟨o2, v8⟩, _, hty1, l8, hcall⟩ := body_bind_legal l7 hcall
  rcases o2 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨B, ff, tt, hBl, -, hBM⟩ := v_bool_type hW1 hbt
  subst hBl
  obtain ⟨hst2, hx2, hn2, hrBool⟩ := v_cP (ps := List.nil) (Γ := .nil) hst1 ⟨List.nodup_nil, by simp⟩ hBM.footBool hBM.keptBool hBM.bool l1 hb
  have hx12 := hx1.trans hx2
  obtain ⟨_, hB1, hst3, hx3, hn3, hrBa2⟩ := v_bool_arrow2P (ps := List.nil) (Γ := .nil) hst2 (hst.vworld_mono hW hx12) ⟨List.nodup_nil, by simp⟩ l2 hba2
  cases Option.some.inj hB1
  have hx13 := hx12.trans hx3
  let Γf := tele3 (BitsHeads.boolArrow2 B) B.B B.B
  obtain ⟨hst4, hx4, -, hf1, hn4, hl1, hrG4⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := BitsHeads.boolArrow2 B)
      hst3 ⟨List.nodup_nil, by simp⟩ (by rw [hn3, hn2, hn1]; omega) l3 hh1
  obtain ⟨hst5, hx5, -, hf2, hn5, hl2, hrU5⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg]) (Γ := tele1 (BitsHeads.boolArrow2 B)) (D := B.B)
      hst4 ⟨by simp, by simpa using hl1⟩ (by rw [hn4, hn3, hn2, hn1]; omega) l4 hh2
  have hnd2 : ([pg, pu] : List U32).Nodup := List.nodup_cons.mpr ⟨by simpa [eq_comm] using hf2, List.nodup_singleton _⟩
  obtain ⟨hst6, hx6, -, hf3, hn6, hl3, hrV6⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pg, pu]) (Γ := tele2 (BitsHeads.boolArrow2 B) B.B) (D := B.B)
      hst5 ⟨hnd2, fun q hq => by simp at hq; rcases hq with rfl | rfl; exact Nat.lt_of_lt_of_le hl1 hx5.nextLe; exact hl2⟩
      (by rw [hn5, hn4, hn3, hn2, hn1]; omega) l5 hh3
  revert hX hB hfn hcall hh3 l6 happ1 l7 hty1 l8 hn1 hrN hx2 hn2 hrBool hx3 hn3 hrBa2 hx13 hx4 hn4 hl1 hrG4
    hx5 hf2 hn5 hl2 hrU5 hnd2 hst6 hx6 hf3 hn6 hl3 hrV6 Γf

resume_proof verifier_bits_function_schemas_soundP_parts := by
  have hrG6 : VRead L v6 S_drop g K₀ ([pg, pu, pv]) Γf gv (Model.Native.v (k := 3) 0) :=
    VRead.wkVar ((VRead.wkVar (hrG4.mono hx5) hf2 hl2 (tele2 (BitsHeads.boolArrow2 B) B.B)).mono hx6) hf3 hl3 Γf
  have hrU6 : VRead L v6 S_drop g K₀ ([pg, pu, pv]) Γf u (Model.Native.v (k := 3) 1) :=
    VRead.wkVar (hrU5.mono hx6) hf3 hl3 Γf
  have hrV6' : VRead L v6 S_drop g K₀ ([pg, pu, pv]) Γf vv (Model.Native.v (k := 3) 2) := hrV6
  obtain ⟨hst7, hx7, hn7, hrE7⟩ := v_app2sP hst6 hrG6 hrU6 hrV6' l6 happ1
  have hx37 := ((hx4.trans hx5).trans hx6).trans hx7
  have hx17 := hx13.trans hx37
  have hl1_7 : pg.val < v7.next.val := Nat.lt_of_lt_of_le hl1 ((hx5.trans hx6).trans hx7).nextLe
  have hl2_7 : pu.val < v7.next.val := Nat.lt_of_lt_of_le hl2 (hx6.trans hx7).nextLe
  have hl3_7 : pv.val < v7.next.val := Nat.lt_of_lt_of_le hl3 hx7.nextLe
  have hrBool7_0 := hrBool.mono (hx3.trans hx37)
  have hrBool7_1 : VRead L v7 S_drop g K₀ ([pg]) (tele1 (BitsHeads.boolArrow2 B)) boolean B.B :=
    hrBool7_0.wkClosedEq (tele1 (BitsHeads.boolArrow2 B)) (List.nodup_singleton _) (by simpa using hl1_7)
  have hrBool7_2 : VRead L v7 S_drop g K₀ ([pg, pu]) (tele2 (BitsHeads.boolArrow2 B) B.B) boolean B.B :=
    hrBool7_0.wkClosedEq (tele2 (BitsHeads.boolArrow2 B) B.B) hnd2 (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
  have hrBool7_3 : VRead L v7 S_drop g K₀ ([pg, pu, pv]) Γf boolean B.B :=
    hrBool7_0.wkClosedEq Γf hrV6'.1 (fun q hq => Nat.lt_of_lt_of_le (hrV6'.2.1 q hq) hx7.nextLe)
  have htele7 : VTeles L v7 S_drop g K₀ ([(pg, ba2), (pu, boolean), (pv, boolean)] : List (U32 × U32)) Γf :=
    VTeles.snoc (VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hl1_7 (hrBa2.mono hx37))
      (by simpa using hf2) hl2_7 hrBool7_1) (by simpa using hf3) hl3_7 hrBool7_2
  revert hst7 hn7 hrE7 hx37 hx17 hrBool7_3 htele7

resume_proof verifier_bits_function_schemas_soundP_parts := by
  obtain ⟨G8, hst8, hx8, hn8, hFApp⟩ := typed_listCheck hst7 (hst.vworld_mono hW hx17)
    (Γ := Γf) (by rfl) (by rfl) (htele7) (by exact hrBool7_3) (by exact hrE7) l7 hty1 rfl
  have hx18 := hx17.trans hx8
  have hn8' : v8.next.val = v.next.val + 3 := by rw [hn8, hn7, hn6, hn5, hn4, hn3, hn2, hn1]
  -- Check 2 (2 holes -> 5): decideCongr
  obtain ⟨⟨⟨pa, a⟩, v9⟩, _, hh4, l9, hcall⟩ := body_bind_legal l8 hcall
  obtain ⟨⟨⟨pc, cc⟩, v10⟩, _, hh5, l10, hcall⟩ := body_bind_legal l9 hcall
  obtain ⟨⟨p, v11⟩, _, hp, l11, hcall⟩ := body_bind_legal l10 hcall
  obtain ⟨⟨d, v12⟩, _, hd, l12, hcall⟩ := body_bind_legal l11 hcall
  obtain ⟨⟨e1, v13⟩, _, he1, l13, hcall⟩ := body_bind_legal l12 hcall
  obtain ⟨s2, hs2, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs2; cases Result.ok_injective hs2
  obtain ⟨⟨o3, v14⟩, _, hty2, l14, hcall⟩ := body_bind_legal l13 hcall
  rcases o3 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst9, hx9, -, -, hn9, hl4, hrA9⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N)
      hst8 ⟨List.nodup_nil, by simp⟩ (by omega) l8 hh4
  revert hx8 hFApp hx18 hn8' l9 hcall hh5 l10 hp l11 hd l12 he1 l13 hty2 l14 hst9 hx9 hn9 hl4 hrA9

resume_proof verifier_bits_function_schemas_soundP_parts := by
  obtain ⟨hst10, hx10, -, hf5, hn10, hl5, hrC10⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [pa]) (Γ := tele1 P.N) (D := P.N)
      hst9 ⟨by simp, by simpa using hl4⟩ (by rw [hn9]; omega) l9 hh5
  have hx1_10 := (hx18.trans hx9).trans hx10
  have hrA10 : VRead L v10 S_drop g K₀ ([pa, pc]) (tele2 P.N P.N) a (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrA9.mono hx10) hf5 hl5 (tele2 P.N P.N)
  obtain ⟨hst11, hx11, hn11, hrP11⟩ := v_eq_natP hst10 (hst.vworld_mono hW hx1_10) (hX.of_vext hx1_10) hrA10 hrC10 l10 hp
  have hx1_11 := hx1_10.trans hx11
  obtain ⟨hst12, hx12', hn12, hrD12⟩ := v_app2P hst11 (cfootprint_of_vext hX.footDecEqNat hx1_11) hX.keptDecEqNat hX.decEqNat
    (hrA10.mono hx11) (hrC10.mono hx11) l11 hd
  have hx1_12 := hx1_11.trans hx12'
  obtain ⟨hst13, hx13', hn13, hrE13⟩ := v_app2P hst12 (cfootprint_of_vext hB.footDecide hx1_12) hB.keptDecide hB.decide
    (hrP11.mono hx12') hrD12 l12 he1
  have hx8_13 := (((hx9.trans hx10).trans hx11).trans hx12').trans hx13'
  have hx1_13 := hx18.trans hx8_13
  have hl4_13 : pa.val < v13.next.val := Nat.lt_of_lt_of_le hl4 (((hx10.trans hx11).trans hx12').trans hx13').nextLe
  have hl5_13 : pc.val < v13.next.val := Nat.lt_of_lt_of_le hl5 ((hx11.trans hx12').trans hx13').nextLe
  have hx2_13 : VExt v2 v13 := ((hx3.trans hx37).trans hx8).trans hx8_13
  have hrN13_0 := hrN.mono (hx2.trans hx2_13)
  have hrN13_1 : VRead L v13 S_drop g K₀ ([pa]) (tele1 P.N) nat P.N :=
    hrN13_0.wkClosedEq (tele1 P.N) (List.nodup_singleton _) (by simpa using hl4_13)
  have htele13 : VTeles L v13 S_drop g K₀ ([(pa, nat), (pc, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hl4_13 hrN13_0) (by simpa using hf5) hl5_13 hrN13_1
  have hrBool13 : VRead L v13 S_drop g K₀ ([pa, pc]) (tele2 P.N P.N) boolean B.B :=
    (hrBool.mono hx2_13).wkClosedEq (tele2 P.N P.N) hrC10.1
      (fun q hq => Nat.lt_of_lt_of_le (hrC10.2.1 q hq) ((hx11.trans hx12').trans hx13').nextLe)
  revert hn10 hn11 hn12 hst13 hn13 hrE13 hx8_13 hx1_13 hx2_13 htele13 hrBool13

resume_proof verifier_bits_function_schemas_soundP_parts := by
  obtain ⟨G14, hst14, hx14', hn14, hDecCongr⟩ := typed_listCheck hst13 (hst.vworld_mono hW hx1_13)
    (Γ := tele2 P.N P.N) (by rfl) (by rfl) (htele13) (by exact hrBool13) (by exact hrE13) l13 hty2 rfl
  have hx1_14 := hx1_13.trans hx14'
  have hn14' : v14.next.val = v.next.val + 5 := by rw [hn14, hn13, hn12, hn11, hn10, hn9, hn8']
  -- Check 3 (2 holes -> 7): decideUnfold
  obtain ⟨⟨⟨py, y⟩, v15⟩, _, hh6, l15, hcall⟩ := body_bind_legal l14 hcall
  obtain ⟨⟨⟨pz, z⟩, v16⟩, _, hh7, l16, hcall⟩ := body_bind_legal l15 hcall
  obtain ⟨⟨p1, v17⟩, _, hp1, l17, hcall⟩ := body_bind_legal l16 hcall
  obtain ⟨⟨d1, v18⟩, _, hd1, l18, hcall⟩ := body_bind_legal l17 hcall
  revert hst14 hx14' hDecCongr hx1_14 hn14' hh6 l15 hcall hh7 l16 hp1 l17 hd1 l18

resume_proof verifier_bits_function_schemas_soundP_parts := by
  obtain ⟨⟨lhs, v19⟩, _, hlhs, l19, hcall⟩ := body_bind_legal l18 hcall
  obtain ⟨⟨rhs, v20⟩, _, hrhs, l20, hcall⟩ := body_bind_legal l19 hcall
  obtain ⟨s3, hs3, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs3; cases Result.ok_injective hs3
  obtain ⟨⟨o4, v21⟩, _, hh3, l21, hcall⟩ := body_bind_legal l20 hcall
  rcases o4 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨hst15, hx15, -, -, hn15, hl6, hrY15⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := List.nil) (Γ := .nil) (D := P.N)
      hst14 ⟨List.nodup_nil, by simp⟩ (by omega) l14 hh6
  obtain ⟨hst16, hx16', -, hf7, hn16, hl7, hrZ16⟩ :=
    v_holeP (L := L) (S_drop := S_drop) (g := g) (K₀ := K₀) (ps := [py]) (Γ := tele1 P.N) (D := P.N)
      hst15 ⟨by simp, by simpa using hl6⟩ (by rw [hn15]; omega) l15 hh7
  have hx1_16 := (hx1_14.trans hx15).trans hx16'
  have hrY16 : VRead L v16 S_drop g K₀ ([py, pz]) (tele2 P.N P.N) y (Model.Native.v (k := 2) 0) :=
    VRead.wkVar (hrY15.mono hx16') hf7 hl7 (tele2 P.N P.N)
  obtain ⟨hst17, hx17', hn17, hrP17⟩ := v_eq_natP hst16 (hst.vworld_mono hW hx1_16) (hX.of_vext hx1_16) hrY16 hrZ16 l16 hp1
  have hx1_17 := hx1_16.trans hx17'
  obtain ⟨hst18, hx18', hn18, hrD18⟩ := v_app2P hst17 (cfootprint_of_vext hX.footDecEqNat hx1_17) hX.keptDecEqNat hX.decEqNat
    (hrY16.mono hx17') (hrZ16.mono hx17') l17 hd1
  have hx1_18 := hx1_17.trans hx18'
  obtain ⟨hst19, hx19', hn19, hrLhs19⟩ := v_app2P hst18 (cfootprint_of_vext hB.footDecide hx1_18) hB.keptDecide hB.decide
    (hrP17.mono hx18') hrD18 l18 hlhs
  have hx1_19 := hx1_18.trans hx19'
  have hx16_19 := (hx17'.trans hx18').trans hx19'
  obtain ⟨hst20, hx20, hn20, hrRhs20⟩ := v_app2P hst19 (cfootprint_of_vext hX.footBeq hx1_19) hX.keptBeq hX.beq
    (hrY16.mono hx16_19) (hrZ16.mono hx16_19) l19 hrhs
  have hx14_20 := (hx15.trans (hx16'.trans hx16_19)).trans hx20
  have hx1_20 := hx1_19.trans hx20
  have hl6_20 : py.val < v20.next.val := Nat.lt_of_lt_of_le hl6 ((hx16'.trans hx16_19).trans hx20).nextLe
  have hl7_20 : pz.val < v20.next.val := Nat.lt_of_lt_of_le hl7 (hx16_19.trans hx20).nextLe
  have hx2_20 : VExt v2 v20 := (hx2_13.trans hx14').trans hx14_20
  have hrN20_0 := hrN.mono (hx2.trans hx2_20)
  have hrN20_1 : VRead L v20 S_drop g K₀ ([py]) (tele1 P.N) nat P.N :=
    hrN20_0.wkClosedEq (tele1 P.N) (List.nodup_singleton _) (by simpa using hl6_20)
  have htele20 : VTeles L v20 S_drop g K₀ ([(py, nat), (pz, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hl6_20 hrN20_0) (by simpa using hf7) hl7_20 hrN20_1
  revert hcall l20 hh3 l21 hn15 hn16 hrZ16 hn17 hn18 hn19 hrLhs19 hx16_19 hst20 hx20 hn20 hrRhs20 hx14_20
    hx1_20 hx2_20 htele20

resume_proof verifier_bits_function_schemas_soundP_parts := by
  have hrBool20 : VRead L v20 S_drop g K₀ ([py, pz]) (tele2 P.N P.N) boolean B.B :=
    (hrBool.mono hx2_20).wkClosedEq (tele2 P.N P.N) hrZ16.1
      (fun q hq => Nat.lt_of_lt_of_le (hrZ16.2.1 q hq) (hx16_19.trans hx20).nextLe)
  obtain ⟨G21, hst21, hx21, hn21, hDecUnf⟩ := holds_listCheck hst20 (hst.vworld_mono hW hx1_20)
    (Γ := tele2 P.N P.N) (by rfl) (by rfl) (htele20) (by exact hrBool20) (by exact hrLhs19.mono hx20) (by exact hrRhs20) l20 hh3 rfl
  have hx1_21 := hx1_20.trans hx21
  have hn21' : v21.next.val = v.next.val + 7 := by
    rw [hn21, hn20, hn19, hn18, hn17, hn16, hn15, hn14']
  -- Check 4 (2 holes -> 9): addCongr via `congruence_closedCheckP`
  obtain ⟨⟨o5, v22⟩, _, hcong, l22, hcall⟩ := body_bind_legal l21 hcall
  rcases o5 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  revert hst21 hx21 hDecUnf hx1_21 hn21' hcong l22 hcall

resume_proof verifier_bits_function_schemas_soundP_parts := by
  obtain ⟨G22, hst22, hx22, hn22, hAddCongr⟩ := congruence_closedCheckP hst21 (hst.vworld_mono hW hx1_21)
    (cfootprint_of_vext hB.footAdd hx1_21) hB.keptAdd hB.add
    (hrN.mono (hx2.trans (hx2_20.trans hx21))) (by omega) l21 hcong
  have hx1_22 := hx1_21.trans hx22
  have hn22' : v22.next.val = v.next.val + 9 := by rw [hn22, hn21']
  -- Check 5 (0 holes -> 9): fType
  obtain ⟨s4, hs4, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs4; cases Result.ok_injective hs4
  obtain ⟨⟨o6, v23⟩, _, hty3, l23, hcall⟩ := body_bind_legal l22 hcall
  rcases o6 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  have hx3_22 : VExt v3 v22 := (((hx37.trans hx8).trans (hx8_13.trans hx14')).trans (hx14_20.trans hx21)).trans hx22
  revert hst22 hx22 hAddCongr hx1_22 hn22' hcall hty3 l23 hx3_22

resume_proof verifier_bits_function_schemas_soundP_parts := by
  obtain ⟨G23, hst23, hx23, hn23, hFType⟩ := typed_listCheck hst22 (hst.vworld_mono hW hx1_22)
    (Γ := tele0) (by rfl) (by rfl) (VTeles.nil) (by exact hrBa2.mono hx3_22) (by exact hfn.mono hx1_22) l22 hty3 rfl
  have hx1_23 := hx1_22.trans hx23
  have hn23' : v23.next.val = v.next.val + 9 := by rw [hn23, hn22']
  -- Check 6: `bits_function_schemas_loop` (0 holes, 4 iterations)
  obtain ⟨s5, _, hloop, _, hcall⟩ := body_bind_legal l23 hcall
  suffices hLoopAll : (∀ wFail, s5 ≠ Sum.inl (some (), wFail)) ∧
      (∀ v24, s5 = Sum.inr v24 →
        ∃ G24, VState G24 Δ v24 ∧ VExt v23 v24 ∧ v24.next = v23.next ∧
          ∀ k : Nat, (hk : k < 4) →
            ClosedCheck L.E tele0 B.bool
              (ap fnE ([B.lit (decide (k ≥ 2)), B.lit (decide (k % 2 = 1))]))
              (B.lit (values.val[k]'(by rw [values.property]; exact hk)))) by
    cases s5 with
    | inl p2 =>
      obtain ⟨fin, _⟩ := body_lift_ok hcall
      cases Result.ok_injective fin
      exact False.elim (hLoopAll.1 w rfl)
    | inr v24 =>
      obtain ⟨fin, _⟩ := body_lift_ok hcall
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      obtain ⟨G24, hst24, hx24, hn24, hEvalK⟩ := hLoopAll.2 v24 rfl
      refine ⟨G24, B, rfl, hst24, hx1_23.trans hx24, by rw [hn24, hn23'],
        hFApp, hDecCongr, hDecUnf, hAddCongr, hFType, fun u0 v0 => ?_⟩
      cases u0 <;> cases v0
      · simpa [tableFn] using hEvalK 0 (by decide)
      · simpa [tableFn] using hEvalK 1 (by decide)
      · simpa [tableFn] using hEvalK 2 (by decide)
      · simpa [tableFn] using hEvalK 3 (by decide)
  revert hloop hx1_23 hst23

resume_proof verifier_bits_function_schemas_soundP_parts := by
  rw [Twin.Body.Kernel.native.Verifier.bits_function_schemas_loop.eq_body] at hloop
  have hSpec := Occurrence.Body.mutual_spec
    (spec := fun (_ : Unit) p0 qc r0 _ =>
      ∀ (G0 : Ghost),
        VState G0 Δ p0.1 → VWorld p0.1 S_drop g K₀ L P (some B) →
        VRead L p0.1 S_drop g K₀ List.nil .nil p0.2.2.1 fnE →
        VRead L p0.1 S_drop g K₀ List.nil .nil p0.2.2.2.2.2.2.2.1 B.bool →
        p0.2.2.2.1 = values →
        p0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val ≤ 4 →
        AllReplies (LegalReply pureClosures o) qc →
        (∀ wFail, r0 ≠ Sum.inl (some (), wFail)) ∧
        (∀ w0, r0 = Sum.inr w0 →
          ∃ G', VState G' Δ w0 ∧ VExt p0.1 w0 ∧ w0.next = p0.1.next ∧
            ∀ k : Nat, (hk : k < 4) →
              p0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val ≤ k →
              ClosedCheck L.E tele0 B.bool
                (ap fnE ([B.lit (decide (k ≥ 2)), B.lit (decide (k % 2 = 1))]))
                (B.lit (values.val[k]'(by rw [values.property]; exact hk)))))
    _ ?_ () _ _ s5 _ hloop G23 hst23 (hst.vworld_mono hW hx1_23)
    (hfn.mono hx1_23) (hrBool.mono ((hx2_20.trans hx21).trans (hx22.trans hx23))) rfl
    (show (0#usize).val ≤ 4 by decide) l23
  · refine ⟨hSpec.1, fun v24 hv24 => ?_⟩
    obtain ⟨G24, hst24, hx24, hn24, hEval⟩ := hSpec.2 v24 hv24
    exact ⟨G24, hst24, hx24, hn24, fun k hk => hEval k hk (Nat.zero_le k)⟩
  intro _ p0 calls ih qc r0 rest0 hrun G0 hst0 hW0 hfn0 hbool0 hvals hiLe leg0
  dsimp only at hrun
  let i0 := p0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases hlt : i0 < 4#usize
  swap
  · rw [dite_eq_right hlt] at hrun
    obtain ⟨hfin, _⟩ := Occurrence.MBody.evalWith_lift_ok hrun
    refine ⟨fun wFail hEq => (by rw [hEq] at hfin; cases Result.ok_injective hfin), fun w0 hr0 => ?_⟩
    rw [hr0] at hfin
    cases Sum.inr.inj (Result.ok_injective hfin)
    have hiEq4 : i0.val = 4 := by
      have hge : 4 ≤ i0.val := Nat.le_of_not_lt hlt
      have hle : i0.val ≤ 4 := hiLe
      omega
    exact ⟨G0, hst0, VExt.refl _, rfl, fun k hk hle => by
      have hle' : i0.val ≤ k := hle
      omega⟩
  rw [dite_eq_left hlt] at hrun
  obtain ⟨⟨ob0, sa1⟩, _, hb0, la1, hrun1⟩ := mbody_bind_legal leg0 hrun
  obtain ⟨s66, mid, hbind, hrun2⟩ := Occurrence.MBody.evalWith_bind_ok hrun1
  rcases ob0 with _ | val2
  · obtain ⟨hfin, _⟩ := Occurrence.MBody.evalWith_lift_ok hbind
    cases Result.ok_injective hfin
    dsimp only at hrun2
    obtain ⟨hfin2, _⟩ := Occurrence.MBody.evalWith_lift_ok hrun2
    exact ⟨fun wFail hEq => (by rw [hEq] at hfin2; cases (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hfin2))).1),
           fun w0 hr0 => (by rw [hr0] at hfin2; cases Result.ok_injective hfin2)⟩
  obtain ⟨i1, hi1, hbind⟩ := mbody_bind_lift_ok hbind
  obtain ⟨⟨ob1, sa2⟩, _, hb1, la2, hbind⟩ := mbody_bind_legal la1 hbind
  rcases ob1 with _ | val3
  · obtain ⟨hfin, _⟩ := Occurrence.MBody.evalWith_lift_ok hbind
    cases Result.ok_injective hfin
    dsimp only at hrun2
    obtain ⟨hfin2, _⟩ := Occurrence.MBody.evalWith_lift_ok hrun2
    exact ⟨fun wFail hEq => (by rw [hEq] at hfin2; cases (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hfin2))).1),
           fun w0 hr0 => (by rw [hr0] at hfin2; cases Result.ok_injective hfin2)⟩
  revert ih hb0 hb1 hi1 hbind hrun2 la2

resume_proof verifier_bits_function_schemas_soundP_parts := by
  obtain ⟨b1, hb1I, hbind⟩ := mbody_bind_lift_ok hbind
  obtain ⟨⟨ob2, sa3⟩, _, hb2, la3, hbind⟩ := mbody_bind_legal la2 hbind
  rcases ob2 with _ | val4
  · obtain ⟨hfin, _⟩ := Occurrence.MBody.evalWith_lift_ok hbind
    cases Result.ok_injective hfin
    dsimp only at hrun2
    obtain ⟨hfin2, _⟩ := Occurrence.MBody.evalWith_lift_ok hrun2
    exact ⟨fun wFail hEq => (by rw [hEq] at hfin2; cases (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hfin2))).1),
           fun w0 hr0 => (by rw [hr0] at hfin2; cases Result.ok_injective hfin2)⟩
  obtain ⟨s67, hs67, hbind⟩ := mbody_bind_lift_ok hbind; simp only [lift] at hs67; cases Result.ok_injective hs67
  obtain ⟨⟨lhs1, sa4⟩, _, hlhs1, la4, hbind⟩ := mbody_bind_legal la3 hbind
  obtain ⟨s68, hs68, hbind⟩ := mbody_bind_lift_ok hbind; simp only [lift] at hs68; cases Result.ok_injective hs68
  obtain ⟨⟨ob3, sa5⟩, _, hhold, la5, hbind⟩ := mbody_bind_legal la4 hbind
  rcases ob3 with _ | _
  · obtain ⟨hfin, _⟩ := Occurrence.MBody.evalWith_lift_ok hbind
    cases Result.ok_injective hfin
    dsimp only at hrun2
    obtain ⟨hfin2, _⟩ := Occurrence.MBody.evalWith_lift_ok hrun2
    exact ⟨fun wFail hEq => (by rw [hEq] at hfin2; cases (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hfin2))).1),
           fun w0 hr0 => (by rw [hr0] at hfin2; cases Result.ok_injective hfin2)⟩
  obtain ⟨hfin, rfl⟩ := Occurrence.MBody.evalWith_lift_ok hbind
  obtain ⟨i2, hi2, hfin⟩ := bind_eq_ok (show (Aeneas.Std.bind (lift (i0.wrapping_add 1#usize)) _) = Result.ok s66 from hfin)
  cases Result.ok_injective hfin
  have hCallNext := Occurrence.MBody.evalWith_call_ok hrun2
  revert hb1I hCallNext hi2 hhold hb2 hlhs1 la5

finish_proof verifier_bits_function_schemas_soundP_parts := by
  obtain ⟨_, hBa, hsta1, hxa1, hna1, hrV2⟩ :=
    v_bool_litP (ps := List.nil) (Γ := .nil) hst0 hW0 ⟨List.nodup_nil, by simp⟩ leg0 hb0
  cases Option.some.inj hBa
  obtain ⟨_, hBb, hsta2, hxa2, hna2, hrV3⟩ :=
    v_bool_litP (ps := List.nil) (Γ := .nil) hsta1 (hst0.vworld_mono hW0 hxa1) ⟨List.nodup_nil, by simp⟩ la1 hb1
  cases Option.some.inj hBb
  have hxa12 := hxa1.trans hxa2
  obtain ⟨_, hBc, hsta3, hxa3, hna3, hrV4⟩ :=
    v_bool_litP (ps := List.nil) (Γ := .nil) hsta2 (hst0.vworld_mono hW0 hxa12) ⟨List.nodup_nil, by simp⟩ la2 hb2
  cases Option.some.inj hBc
  have hxa13 := hxa12.trans hxa3
  obtain ⟨hsta4, hxa4, hna4, hrLhs1⟩ :=
    v_app2sP hsta3 (hfn0.mono hxa13) (hrV2.mono (hxa2.trans hxa3)) (hrV3.mono hxa3) la3 hlhs1
  have hxa14 := hxa13.trans hxa4
  obtain ⟨Ga5, hsta5, hxa5, hna5, hCheckI⟩ := holds_closedCheckP hsta4 (hst0.vworld_mono hW0 hxa14)
    (Γ := tele0) (by exact VTeles.nil) (by exact hbool0.mono hxa14) (by exact hrLhs1) (by exact hrV4.mono hxa4) la4 hhold
  have hxa15 := hxa14.trans hxa5
  have hiLt4 : i0.val < 4 := hlt
  have hi2Val : i2.val = i0.val + 1 := by
    simp only [lift] at hi2
    rw [← Result.ok_injective hi2]
    exact Leap.Refinement.Models.usize_wrapping_succ_val i0 hiLt4 four_le_usize_max
  have hi1Val : i1.val = i0.val % 2 := by
    have hrem := Usize.rem_spec i0 (y := 2#usize) (by decide)
    rw [hi1, WP.spec_ok] at hrem
    exact hrem
  have hb1Eq : b1 = values.val[i0.val]'(by rw [values.property]; exact hiLt4) := by
    have hget := bits_arr_idx ((congrArg (fun a => Array.index_usize a i0) hvals.symm).trans hb1I)
    rw [List.getElem?_eq_getElem (by rw [values.property]; exact hiLt4)] at hget
    exact (Option.some.inj hget).symm
  have hIh := ih () _ mid r0 rest0 hCallNext
    Ga5 hsta5 (hst0.vworld_mono hW0 hxa15) (hfn0.mono hxa15) (hbool0.mono hxa15) hvals
    (by change i2.val ≤ 4; omega) la5
  refine ⟨hIh.1, fun w0 hr0 => ?_⟩
  obtain ⟨G', hst', hx', hn', hRest⟩ := hIh.2 w0 hr0
  refine ⟨G', hst', hxa15.trans hx', by rw [hn', hna5, hna4, hna3, hna2, hna1], fun k hk hle => ?_⟩
  by_cases hkeq : k = i0.val
  · subst hkeq
    have hd1 : decide (i0 ≥ 2#usize) = decide (i0.val ≥ 2) :=
      decide_eq_decide.mpr ⟨fun h => h, fun h => h⟩
    have hd2 : decide (i1 = 1#usize) = decide (i0.val % 2 = 1) :=
      decide_eq_decide.mpr ⟨fun h => by rw [← hi1Val, h]; rfl,
        fun h => UScalar.eq_of_val_eq (by rw [hi1Val]; exact h)⟩
    rw [hd1, hd2, hb1Eq] at hCheckI
    exact hCheckI
  · exact hRest k hk (by have hle' : i0.val ≤ k := hle; change i2.val ≤ k; omega)

/-- Twin `Verifier.bits_function_schemas` (`native.rs:1938-1977`, 9 holes): yields the 5 function
schemas plus all 4 truth-table equations `fEval`. -/
theorem verifier_bits_function_schemas_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Xh : FixHeads L.E} {Bh : BitsHeads L.E}
    {fn : U32} {fnE : Expr L.ζ 0 0} {values : Array Bool 4#usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hX : FixMatch v S_drop g K₀ L b.x Xh) (hB : BitsMatch v S_drop g K₀ L b Bh)
    (hfn : VRead L v S_drop g K₀ List.nil .nil fn fnE)
    (hnext : v.next.val + 9 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bits_function_schemas v b fn values).eval
      (Twin.Body.Kernel.native.Verifier.bits_function_schemas v b fn values).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 9 ∧
      ClosedCheck L.E (tele3 (BitsHeads.boolArrow2 B) B.B B.B) B.B
        (ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2]))
        (ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2])) ∧
      ClosedCheck L.E (tele2 P.N P.N) B.B
        (ap₂ (Model.Native.w Bh.decide) (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1))
          (ap₂ (Model.Native.w Xh.decEqNat) (Model.Native.v 0) (Model.Native.v 1)))
        (ap₂ (Model.Native.w Bh.decide) (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1))
          (ap₂ (Model.Native.w Xh.decEqNat) (Model.Native.v 0) (Model.Native.v 1))) ∧
      ClosedCheck L.E (tele2 P.N P.N) B.B
        (ap₂ (Model.Native.w Bh.decide) (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1))
          (ap₂ (Model.Native.w Xh.decEqNat) (Model.Native.v 0) (Model.Native.v 1)))
        (ap₂ (Model.Native.w Xh.beq) (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 P.N P.N) P.N
        (ap₂ (Model.Native.w Bh.add) (Model.Native.v 0) (Model.Native.v 1))
        (ap₂ (Model.Native.w Bh.add) (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E tele0 (BitsHeads.boolArrow2 B) fnE fnE ∧
      (∀ u0 v0 : Bool, ClosedCheck L.E tele0 B.bool
        (ap fnE ([B.lit u0, B.lit v0])) (B.lit (tableFn values u0 v0))) :=
  verifier_bits_function_schemas_soundP_parts hst hW hX hB hfn hnext legal hcall

start_proof verifier_bitwise_soundP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {c : native.Closure} {values : Array Bool 4#usize} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hsafeOp : ∀ d, (maskedNatFree v S_drop).decl op = some d → d.Safe)
    (hparamsOp : ∀ d, (maskedNatFree v S_drop).decl op = some d → d.params = [])
    (hheadOp : DenotesHead L op 0 hOp)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hSafeClos : ∀ text d row, native.Closure.get c text = .ok (some d) →
      (maskedNatFree v S_drop).decl d = some row → row.Safe)
    (hnext : v.next.val + 338 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bitwise v op v.en.env c values).eval
      (Twin.Body.Kernel.native.Verifier.bitwise v op v.en.env c values).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, ∃ (Lh : LogicHeads L.E) (Fh : FuelHeads L.E) (Xh : FixHeads L.E) (Bh : BitsHeads L.E),
      ∃ beqId modId divId addId fnE hG,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 338 ∧
      native.Closure.get c (toStr "Nat.beq") = Result.ok (some beqId) ∧ DenotesHead L beqId 0 Xh.beq ∧
      native.Closure.get c (toStr "Nat.mod") = Result.ok (some modId) ∧ DenotesHead L modId 0 Bh.mod ∧
      native.Closure.get c (toStr "Nat.div") = Result.ok (some divId) ∧ DenotesHead L divId 0 Bh.div ∧
      native.Closure.get c (toStr "Nat.add") = Result.ok (some addId) ∧ DenotesHead L addId 0 Bh.add ∧
      FuelSchC P Fh ∧ FixSchC P B Lh Fh Xh ∧
      DecSchC P Lh (fun a b => Xh.eqNat P a b) Xh.decEqNat Xh.beq ∧
      DiteSchC P B Lh ∧ DecBoolSchC B Lh Xh.eq Xh.decEqBool ∧
      UnfoldSchC P Fh Xh hOp hG (Bh.lam P B Lh Fh Xh fnE) ∧
      BitsSchC P B Lh Fh Xh Bh fnE (tableFn values) := by
  rw [Twin.Body.Kernel.native.Verifier.bitwise.eq_body] at hcall
  obtain ⟨⟨o0, v1⟩, q1, hfc, l1, hcall⟩ := body_bind_legal legal hcall
  rcases o0 with _ | triple
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rcases triple with ⟨l, f, x⟩
  obtain ⟨o1, hgBw, hcall⟩ := body_bind_lift_ok hcall
  rcases o1 with _ | bwId
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨o2, hgUn, hcall⟩ := body_bind_lift_ok hcall
  rcases o2 with _ | unary
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨o3, hrec, hcall⟩ := body_bind_lift_ok hcall
  obtain ⟨s, pick, hcall⟩ := body_bind_lift_ok hcall
  rcases bitwiseProofGet v1 c pick hrec with rfl | ⟨prfId, takesM, hgPrf, rfl⟩
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨o4, hgMod, hcall⟩ := body_bind_lift_ok hcall
  rcases o4 with _ | modId
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨o5, hgDiv, hcall⟩ := body_bind_lift_ok hcall
  rcases o5 with _ | divId
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨o6, hgAdd, hcall⟩ := body_bind_lift_ok hcall
  rcases o6 with _ | addId
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨o7, hgDec, hcall⟩ := body_bind_lift_ok hcall
  rcases o7 with _ | decId
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨o8, q2, hff, l2, hcall⟩ := body_bind_legal l1 hcall
  rcases o8 with _ | pair
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  rcases pair with ⟨domOpt, functional⟩
  rcases domOpt with _ | dom
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨func1, t'⟩, q3, hlam, l3, hcall⟩ := body_bind_legal l2 hcall
  obtain ⟨o9, q4, hbfn, l4, hcall⟩ := body_bind_legal l3 hcall
  rcases o9 with _ | fn
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨s0, hs0, hcall⟩ := body_bind_lift_ok hcall; simp only [lift] at hs0; cases Result.ok_injective hs0
  obtain ⟨⟨gv, v2⟩, _, happG, l5, hcall⟩ := body_bind_legal l4 hcall
  obtain ⟨⟨o10, v3⟩, _, hblam, l6, hcall⟩ := body_bind_legal l5 hcall
  rcases o10 with _ | body
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨o11, v4⟩, _, hunf, l7, hcall⟩ := body_bind_legal l6 hcall
  rcases o11 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  obtain ⟨⟨o12, v5⟩, _, hbsch, l8, hcall⟩ := body_bind_legal l7 hcall
  rcases o12 with _ | _
  · obtain ⟨fin, _⟩ := body_lift_ok hcall; cases (Prod.mk.inj (Result.ok_injective fin)).1
  -- Run `fix_common`
  obtain ⟨G1, B, Lh, Fh, Xh, hB, hst1, hx1, hn1, hLM1, hFM1, hXM1, hbeqGet,
    hFuelSch, hFixSch, hDecSch, hDiteSch, hDecBoolSch⟩ :=
    verifier_fix_common_soundP hst hW hclos
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 238 ≤ 338) _) hnext) legal hfc
  subst hB
  revert hFuelSch hFixSch hDecSch hDiteSch hDecBoolSch hfootOp hkeptOp hsafeOp hparamsOp hheadOp hSafeClos l1
    hcall hgUn hgMod hgDiv hgAdd hgDec hgPrf hff l2 hlam l3 hbfn l4 happG l5 hblam l6 hunf l7 hbsch l8 hst1
    hx1 hn1 hLM1 hFM1 hXM1 hbeqGet

resume_proof verifier_bitwise_soundP_parts := by
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hfUn, hkUn⟩ := hclos _ _ hgUn
  obtain ⟨hfMod, hkMod⟩ := hclos _ _ hgMod
  obtain ⟨hfDiv, hkDiv⟩ := hclos _ _ hgDiv
  obtain ⟨hfAdd, hkAdd⟩ := hclos _ _ hgAdd
  obtain ⟨hfDec, hkDec⟩ := hclos _ _ hgDec
  obtain ⟨hfPrf, hkPrf⟩ := hclos _ _ hgPrf
  -- Read `func1 = Lam dom functional`
  let v1' : native.Verifier := { v1 with en := { v1.en with t := t' } }
  have hff' : (Twin.Body.Kernel.native.fix_functional v1.en.t v1.en.env unary true).eval
      (Twin.Body.Kernel.native.fix_functional v1.en.t v1.en.env unary true).entry q1 = .ok (some (some dom, functional), q2) := by
    rw [hx1.envEq]; exact hff
  obtain ⟨hst1', hx1', hn1', hfunc1Av, hfunc1NF, hfunc1Foot, hfunc1Str⟩ :=
    fix_functional_wrapped_readP hst1 hW1 (cfootprint_of_vext hfUn hx1) hkUn
      (fun row hrow => hSafeClos _ _ row hgUn (by
        simpa [maskedNatFree, Layered.Check.maskWorld, natFreeWorld, hx1.envEq] using hrow))
      l1 hff' l2 hlam
  have hx1_1' := hx1.trans hx1'
  have hW1' := hst.vworld_mono hW hx1_1'
  -- Read `fn` via `bitwise_function_closed_readP`
  have hbfn' : (Twin.Body.Kernel.native.bitwise_function v1'.en.t v1'.en.env op bwId).eval
      (Twin.Body.Kernel.native.bitwise_function v1'.en.t v1'.en.env op bwId).entry q3 = .ok (some fn, q4) := by
    change (Twin.Body.Kernel.native.bitwise_function t' v1.en.env op bwId).eval
      (Twin.Body.Kernel.native.bitwise_function t' v1.en.env op bwId).entry q3 = .ok (some fn, q4)
    rw [hx1.envEq]; exact hbfn
  obtain ⟨fnE, hfn1'⟩ := bitwise_function_closed_readP hst1' hW1'
    (cfootprint_of_vext hfootOp hx1_1') hkeptOp
    (fun row hrow => hsafeOp row (by
      simpa [v1', maskedNatFree, Layered.Check.maskWorld, natFreeWorld, hx1.envEq] using hrow))
    (fun row hrow => hparamsOp row (by
      simpa [v1', maskedNatFree, Layered.Check.maskWorld, natFreeWorld, hx1.envEq] using hrow))
    l3 hbfn'
  -- Apply `func1` to `[fn]` via `Verifier.app`: gives `gv = App func1 fn`
  have hfunc1B : func1.val < Leap.Refinement.Terms.termLen v1'.en.t.scope := by
    have h0 := hfunc1Av 0
    cases h0 with
    | bound hc _ | free hc | sort hc | const hc | nat hc | str hc
    | app hc _ _ | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ =>
      exact Leap.Refinement.Terms.termCell_some_lt hst1'.storeOK.terms.store.packed hc
  revert fnE hfMod hkMod hfDiv hkDiv hfAdd hkAdd hfDec hkDec hfPrf hkPrf hst1' hx1' hn1' hfunc1Av hfunc1NF
    hfunc1Foot hfunc1Str hx1_1' hfn1' hfunc1B

resume_proof verifier_bitwise_soundP_parts := by
  obtain ⟨hst2, hx2, hn2, hgvB, -⟩ := v_app_rawP hst1' hfunc1B (fun z hz => by
    have h1 : z = fn := by simpa [Array.to_slice, Array.make] using hz
    subst h1; exact hfn1'.lt hst1') l4 happG
  have hgvCell : termCell v2.en.t.scope gv.val = some (.App func1 fn) := by
    have hsrc := verifier_app_srcP hst1'.storeOK hst1'.levelsWF l4 happG
    unfold native.Verifier.app at hsrc
    obtain ⟨⟨g0, t2⟩, happs, hsrc⟩ := bind_eq_ok hsrc
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective hsrc)
    subst h1
    have hcellEq : v2.en.t = t2 := by rw [← h2]
    rw [hcellEq]
    unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at happs
    obtain ⟨iter, hiter, hloop⟩ := bind_eq_ok happs
    cases Result.ok_injective hiter
    rw [term.Terms.apps_loop.eq_def] at hloop
    obtain ⟨⟨opt1, iter1⟩, hnext1, hloop⟩ := bind_eq_ok hloop
    unfold core.slice.iter.IteratorSliceIter.next at hnext1
    split at hnext1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext1)
      obtain ⟨⟨g1, t1⟩, happ1, hloop⟩ := bind_eq_ok hloop
      change term.Terms.apps_loop _ t1 g1 = Result.ok (g0, t2) at hloop
      rw [term.Terms.apps_loop.eq_def] at hloop
      obtain ⟨⟨opt2, iter2⟩, hnext2, hloop⟩ := bind_eq_ok hloop
      unfold core.slice.iter.IteratorSliceIter.next at hnext2
      split at hnext2
      · rename_i hlt2
        simp [Slice.len] at hlt2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext2)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hloop)
        unfold term.Terms.app at happ1
        obtain ⟨-, -, -, ⟨old, hcell, hs⟩, -⟩ := Layered.Terms.terms_node_spec hst1'.storeOK.terms.store happ1
        cases old <;> first | exact False.elim hs | (rcases hs with ⟨rfl, rfl⟩; exact hcell)
    · rename_i hge1
      simp [Slice.len] at hge1
  have hx1_2 := hx1_1'.trans hx2
  revert hst2 hx2 hn2 hgvB hgvCell hx1_2

resume_proof verifier_bitwise_soundP_parts := by
  have hW2 := hst.vworld_mono hW hx1_2
  have hfn2 := hfn1'.mono hx2
  -- Closed/free-free/in-footprint/clean-string facts for `gv = App func1 fn` at `v2`
  have hgvAv : ∀ i, Avoids (natFreeWorld v2.en.t v2.en.env v2.en.known) gv i := fun i =>
    .app hgvCell (avoids_vext hx2 (hfunc1Av i)) (hfn2.2.2.1 i)
  have hgvNF : ¬ HasFree (natFreeWorld v2.en.t v2.en.env v2.en.known) gv := by
    intro hf
    cases hf with
    | appL hc hfl =>
      change termCell v2.en.t.scope _ = _ at hc; rw [hgvCell] at hc; cases hc
      exact hfunc1NF (hasFree_back_of_vext hx2 ⟨0, hfunc1Av 0⟩ hfl)
    | appR hc hfr =>
      change termCell v2.en.t.scope _ = _ at hc; rw [hgvCell] at hc; cases hc
      exact not_hasFree_of_clean (W := natFreeWorld v2.en.t v2.en.env v2.en.known) hfn2.cleanTerm_nil.2.1 hfr
    | free hc | proj hc _ | lamD hc _ | lamB hc _ | piD hc _ | piB hc _ | letT hc _ | letV hc _ | letB hc _ =>
      change termCell v2.en.t.scope _ = _ at hc; rw [hgvCell] at hc; cases hc
  have hgvFoot : ∀ c0, CTermNames (fun x => termCell v2.en.t.scope x.val) gv c0 →
      CFootprint (maskedNatFree v2 S_drop) g K₀ c0 ∧ S_drop c0 = false := by
    intro c0 hc
    cases hc with
    | appL hc1 hcl =>
      change termCell v2.en.t.scope _ = _ at hc1; rw [hgvCell] at hc1; cases hc1
      have hcl0 := cTermNames_back_of_vext hx2 ⟨0, hfunc1Av 0⟩ hcl
      exact ⟨cfootprint_of_vext (hfunc1Foot c0 hcl0).1 hx2, (hfunc1Foot c0 hcl0).2⟩
    | appR hc1 hcr =>
      change termCell v2.en.t.scope _ = _ at hc1; rw [hgvCell] at hc1; cases hc1
      exact hfn2.2.2.2.1 c0 hcr
    | const hc1 | projOwner hc1 | projRecv hc1 _ | lamDom hc1 _ | lamBody hc1 _ | piDom hc1 _ | piBody hc1 _ | letTy hc1 _ | letVal hc1 _ | letBody hc1 _ =>
      change termCell v2.en.t.scope _ = _ at hc1; rw [hgvCell] at hc1; cases hc1
  have hgvStr : Layered.Check.CTermHasStr (fun x => termCell v2.en.t.scope x.val) gv →
      Layered.Check.StringKnownClean (maskedNatFree v2 S_drop) S_drop := by
    intro hstr
    cases hstr with
    | appL hc1 hsl =>
      change termCell v2.en.t.scope _ = _ at hc1; rw [hgvCell] at hc1; cases hc1
      simpa [Layered.Check.StringKnownClean, maskedNatFree, natFreeWorld, hx2.knownEq] using
        hfunc1Str (cTermHasStr_back_of_vext hx2 ⟨0, hfunc1Av 0⟩ hsl)
    | appR hc1 hsr =>
      change termCell v2.en.t.scope _ = _ at hc1; rw [hgvCell] at hc1; cases hc1
      exact hfn2.2.2.2.2.1 hsr
    | str hc1 | projRecv hc1 _ | lamDom hc1 _ | lamBody hc1 _ | piDom hc1 _ | piBody hc1 _ | letTy hc1 _ | letVal hc1 _ | letBody hc1 _ =>
      change termCell v2.en.t.scope _ = _ at hc1; rw [hgvCell] at hc1; cases hc1
  -- Pass 1: extract all 5 `BitsHeads` from Check 1 of `bits_schemas`
  revert hW2 hfn2 hgvAv hgvNF hgvFoot hgvStr

resume_proof verifier_bitwise_soundP_parts := by
  dsimp only at hblam hunf hbsch hcall
  -- Both passes start after the 238 holes of fix_common.
  have room : ∀ k : Nat, k ≤ 100 → v2.next.val + k < 2 ^ 32 := by
    intro k hk
    rw [hn2, hn1', hn1]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) hnext
  obtain ⟨hstR3, hxR3, hnR3, hbodyRB⟩ := v_bits_lam_rawP hst2 hW2 (hfn2.lt hst2) (room 9 (by decide)) l5 hblam
  have hx1R3 := hx1_2.trans hxR3
  obtain ⟨GR4, hstR4, hxR4, hnR4⟩ := v_unfolds_to_fix_rawP hstR3 (hst.vworld_mono hW hx1R3)
    (termLen_mono_of_vext hst2 hstR3 hxR3 hgvB) hbodyRB (by rw [hnR3]; exact room (9 + 35) (by decide)) l6 hunf
  have hx1R4 := hx1R3.trans hxR4
  obtain ⟨modH, divH, addH, decH, prfH, hmodH, hdivH, haddH, hdecH, hprfH⟩ :=
    bits_schemas_headsP hstR4 (hst.vworld_mono hW hx1R4)
      (cfootprint_of_vext hfMod hx1R4) hkMod (cfootprint_of_vext hfDiv hx1R4) hkDiv
      (cfootprint_of_vext hfAdd hx1R4) hkAdd (cfootprint_of_vext hfDec hx1R4) hkDec
      (cfootprint_of_vext hfPrf hx1R4) hkPrf (by rw [hnR4, hnR3]; exact room (9 + 35 + 19) (by decide)) l7 hbsch
  let Bh : BitsHeads L.E := ⟨modH, divH, addH, decH, prfH, takesM⟩
  have hBM2 : BitsMatch v2 S_drop g K₀ L
      { l, f, x, modulo := modId, div := divId, add := addId, decide := decId, proof := prfId,
        proof_takes_m := takesM } Bh :=
    ⟨cfootprint_of_vext hfMod hx1_2, hkMod, cfootprint_of_vext hfDiv hx1_2, hkDiv,
     cfootprint_of_vext hfAdd hx1_2, hkAdd, cfootprint_of_vext hfDec hx1_2, hkDec,
     cfootprint_of_vext hfPrf hx1_2, hkPrf, hmodH, hdivH, haddH, hdecH, hprfH, rfl⟩
  -- Pass 2: run `v_bits_lamP`, `verifier_unfolds_to_fix_soundP`, `verifier_bits_schemas_soundP`, `verifier_bits_function_schemas_soundP`
  have hx1_2_from1 := hx1'.trans hx2
  obtain ⟨_, hB2, hst3, hx3, hn3, hrBody3⟩ := v_bits_lamP hst2 hW2
    (hLM1.of_vext hx1_2_from1) (hFM1.of_vext hx1_2_from1) (hXM1.of_vext hx1_2_from1) hBM2
    hfn2 (room 9 (by decide)) l5 hblam
  cases Option.some.inj hB2
  have hx1_3 := hx1_2.trans hx3
  have hW3 := hst.vworld_mono hW hx1_3
  revert hmodH hdivH haddH hBM2 hx1_2_from1 hst3 hx3 hn3 hrBody3 hx1_3 hW3 Bh

resume_proof verifier_bitwise_soundP_parts := by
  have hgvAv3 : ∀ i, Avoids (natFreeWorld v3.en.t v3.en.env v3.en.known) gv i :=
    fun i => avoids_vext hx3 (hgvAv i)
  have hgvNF3 : ¬ HasFree (natFreeWorld v3.en.t v3.en.env v3.en.known) gv :=
    fun hf => hgvNF (hasFree_back_of_vext hx3 ⟨0, hgvAv 0⟩ hf)
  have hgvFoot3 : ∀ c0, CTermNames (fun x => termCell v3.en.t.scope x.val) gv c0 →
      CFootprint (maskedNatFree v3 S_drop) g K₀ c0 ∧ S_drop c0 = false := fun c0 hc =>
    let hc0 := cTermNames_back_of_vext hx3 ⟨0, hgvAv 0⟩ hc
    ⟨cfootprint_of_vext (hgvFoot c0 hc0).1 hx3, (hgvFoot c0 hc0).2⟩
  have hgvStr3 : Layered.Check.CTermHasStr (fun x => termCell v3.en.t.scope x.val) gv →
      Layered.Check.StringKnownClean (maskedNatFree v3 S_drop) S_drop := fun hstr => by
    simpa [Layered.Check.StringKnownClean, maskedNatFree, natFreeWorld, hx3.knownEq] using
      hgvStr (cTermHasStr_back_of_vext hx3 ⟨0, hgvAv 0⟩ hstr)
  revert hgvAv3 hgvNF3 hgvFoot3 hgvStr3

resume_proof verifier_bitwise_soundP_parts := by
  have hx1_3_from1 := hx1_2_from1.trans hx3
  obtain ⟨G4, hG, hst4, hx4, hn4, hUnfoldSch⟩ :=
    verifier_unfolds_to_fix_soundP hst3 hW3 (hFM1.of_vext hx1_3_from1) (hXM1.of_vext hx1_3_from1)
      (cfootprint_of_vext hfootOp hx1_3) hkeptOp hheadOp hgvAv3 hgvNF3 hgvFoot3 hgvStr3 hrBody3
      (by rw [hn3]; exact room (9 + 35) (by decide)) l6 hunf
  have hx1_4 := hx1_3.trans hx4
  have hx1_4_from1 := hx1_3_from1.trans hx4
  have hW4 := hst.vworld_mono hW hx1_4
  revert hG hst4 hx4 hn4 hUnfoldSch hx1_4 hx1_4_from1 hW4

resume_proof verifier_bitwise_soundP_parts := by
  obtain ⟨G5, _, hB3, hst5, hx5, hn5, hBodyBeta, hOnFalseType, hOnFalseBeta, hRecLem⟩ :=
    verifier_bits_schemas_soundP hst4 hW4
      (hLM1.of_vext hx1_4_from1) (hFM1.of_vext hx1_4_from1) (hXM1.of_vext hx1_4_from1)
      (hBM2.of_vext (hx3.trans hx4)) (by rw [hn4, hn3]; exact room (9 + 35 + 47) (by decide)) l7 hbsch
  cases Option.some.inj hB3
  have hx1_5 := hx1_4.trans hx5
  have hx1_5_from1 := hx1_4_from1.trans hx5
  have hx2_5 := (hx3.trans hx4).trans hx5
  have hW5 := hst.vworld_mono hW hx1_5
  revert hst5 hn5 hBodyBeta hOnFalseType hOnFalseBeta hRecLem hx1_5 hx1_5_from1 hx2_5 hW5

finish_proof verifier_bitwise_soundP_parts := by
  obtain ⟨G6, _, hB4, hst6, hx6, hn6, hFApp, hDecCongr, hDecUnf, hAddCongr, hFType, hFEval⟩ :=
    verifier_bits_function_schemas_soundP hst5 hW5
      (hXM1.of_vext hx1_5_from1) (hBM2.of_vext hx2_5) (hfn2.mono hx2_5)
      (by rw [hn5, hn4, hn3]; exact room 100 (by decide)) l8 hcall
  cases Option.some.inj hB4
  exact ⟨G6, B, Lh, Fh, Xh, Bh, x.beq, modId, divId, addId, fnE, hG,
    rfl, hst6, hx1_5.trans hx6, by rw [hn6, hn5, hn4, hn3, hn2, hn1', hn1],
    hbeqGet, hXM1.beq, hgMod, hmodH, hgDiv, hdivH, hgAdd, haddH,
    hFuelSch, hFixSch, hDecSch, hDiteSch, hDecBoolSch, hUnfoldSch,
    ⟨hBodyBeta, hOnFalseType, hOnFalseBeta, hRecLem,
     hFApp, hDecCongr, hDecUnf, hAddCongr, hFType, hFEval⟩⟩

/-- Twin `Verifier.bitwise` (`native.rs:1981-2003`, 338 holes) produces all `VerifiedClosed.bits`
schema premises. -/
theorem verifier_bitwise_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {c : native.Closure} {values : Array Bool 4#usize} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfootOp : CFootprint (maskedNatFree v S_drop) g K₀ op) (hkeptOp : S_drop op = false)
    (hsafeOp : ∀ d, (maskedNatFree v S_drop).decl op = some d → d.Safe)
    (hparamsOp : ∀ d, (maskedNatFree v S_drop).decl op = some d → d.params = [])
    (hheadOp : DenotesHead L op 0 hOp)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hSafeClos : ∀ text d row, native.Closure.get c text = .ok (some d) →
      (maskedNatFree v S_drop).decl d = some row → row.Safe)
    (hnext : v.next.val + 338 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bitwise v op v.en.env c values).eval
      (Twin.Body.Kernel.native.Verifier.bitwise v op v.en.env c values).entry q = .ok ((some (), w), rest)) :
    ∃ G' B, ∃ (Lh : LogicHeads L.E) (Fh : FuelHeads L.E) (Xh : FixHeads L.E) (Bh : BitsHeads L.E),
      ∃ beqId modId divId addId fnE hG,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 338 ∧
      native.Closure.get c (toStr "Nat.beq") = Result.ok (some beqId) ∧ DenotesHead L beqId 0 Xh.beq ∧
      native.Closure.get c (toStr "Nat.mod") = Result.ok (some modId) ∧ DenotesHead L modId 0 Bh.mod ∧
      native.Closure.get c (toStr "Nat.div") = Result.ok (some divId) ∧ DenotesHead L divId 0 Bh.div ∧
      native.Closure.get c (toStr "Nat.add") = Result.ok (some addId) ∧ DenotesHead L addId 0 Bh.add ∧
      FuelSchC P Fh ∧ FixSchC P B Lh Fh Xh ∧
      DecSchC P Lh (fun a b => Xh.eqNat P a b) Xh.decEqNat Xh.beq ∧
      DiteSchC P B Lh ∧ DecBoolSchC B Lh Xh.eq Xh.decEqBool ∧
      UnfoldSchC P Fh Xh hOp hG (Bh.lam P B Lh Fh Xh fnE) ∧
      BitsSchC P B Lh Fh Xh Bh fnE (tableFn values) :=
  verifier_bitwise_soundP_parts hst hW hfootOp hkeptOp hsafeOp hparamsOp hheadOp hclos hSafeClos hnext legal hcall

end Layered.Stateful.Native
