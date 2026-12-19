import Layered.Nbe.Physical.Contracts
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L014_0
import Layered.Nbe.Physical.CoreBodiesA1
import Layered.Nbe.LookupPeelBE

/-!
# Batch A1 Evaluation Core (`scoped_eval`, `eval`, `eval_compound`, `eval_let`)

Proves the 6 core evaluation step theorems on `Proof.Core`:
- `scoped_eval_closure_step` (`scoped_eval.closure`, over the expression's packed cell)
- `scoped_eval_step` (`scoped_eval`, using `Inv.trialEvals` and `Inv.envsRead.2`)
- `eval_step` (`eval`, dispatching on the packed kind: `Bound` via `view_lookup_spec` +
  `Inv.envOrigin`, compounds via `eval_memo`, leaves via `eval_leaf`)
- `eval_compound_step` (`eval_compound`, dispatching `App`, `Lam`, `Pi`, `Let`, `Proj`)
- `eval_let_loop_step` and `eval_let_step` (`eval_let` chain via `Inv.of_extend`, the last body
  through `eval_under_args`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem vec_index_mut_usize_spec'' {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {x : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    back = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).2.symm

private theorem mem_vec_set {α : Type} {v : alloc.vec.Vec α} {i : Usize} {y x : α}
    (h : x ∈ (v.set i y).val) : x ∈ v.val ∨ x = y := by
  have hmem : x ∈ v.val.set i.val y := by simpa [alloc.vec.Vec.set] using h
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
  by_cases hki : k = i.val
  · subst hki
    rw [List.getElem_set_self hk] at hget
    exact .inr hget.symm
  · have hlt : k < v.val.length := by simpa [List.length_set] using hk
    rw [List.getElem_set_ne (Ne.symm hki)] at hget
    exact .inl (hget ▸ List.getElem_mem hlt)

theorem evalOrigin_refines_of_hasFree {W : World} {Δ : Ctx} {H : Handles}
    {env1 : nbe.EnvId} {e1 e2 : U32}
    (hallow : (H.env env1).Allows Δ)
    (himp : HasFree W e1 → HasFree W e2) :
    (evalOrigin W Δ H env1 e1).Refines (evalOrigin W Δ H env1 e2) := by
  unfold evalOrigin
  by_cases h1 : HasFree W e1
  · simp only [h1, himp h1, ↓reduceIte]; exact LocalOrigin.Refines.refl _
  · by_cases h2 : HasFree W e2
    · simp only [h1, h2, ↓reduceIte]
      intro Δ' hΔ'
      cases ho : H.env env1 with
      | independent => trivial
      | dependent c => rw [ho] at hallow; exact hΔ'.trans hallow
    · simp only [h1, h2, ↓reduceIte]; exact LocalOrigin.Refines.refl _

theorem evalOrigin_env_refines {W : World} {Δ : Ctx} {H : Handles}
    {env1 : nbe.EnvId} {e : U32} (hallow : (H.env env1).Allows Δ) :
    (H.env env1).Refines (evalOrigin W Δ H env1 e) := by
  unfold evalOrigin
  split
  · intro Δ' hΔ'
    cases ho : H.env env1 with
    | independent => trivial
    | dependent c => rw [ho] at hallow; exact hΔ'.trans hallow
  · exact LocalOrigin.Refines.refl _

private theorem not_hasFree_bound {W : World} {e i : U32}
    (hnd : W.node e = some (.Bound i)) : ¬ HasFree W e := by
  intro hf
  cases hf <;> simp [hnd] at *

private theorem array_index_getElem? {α : Type} {n : Usize} {a : Std.Array α n} {i : Usize} {x : α}
    (h : Std.Array.index_usize a i = ok x) : a.val[i.val]? = some x := by
  unfold Std.Array.index_usize at h
  split at h
  · exact (vis_not_ok h).elim
  · rename_i y hy
    cases Result.ok_injective h
    simpa using hy

private theorem packedKind_let_true {k : scope_backend.PackedKind}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k scope_backend.PackedKind.Let =
      ok true) : k = .Let := by
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  have := Result.ok_injective h
  cases k <;> first | rfl | exact absurd this (by decide)

/-- The two payload handles of a `Let`/`Proj` cell, read from the view's extra arena. -/
private theorem extra_pair {vw : nbe.View} {b : U32} {x y x' y' : U32} {a : Std.Array U32 2#usize}
    (hext : ∀ arr, nbe.View.impl.extra vw b = ok arr → arr.val[0]? = some x ∧ arr.val[1]? = some y)
    (ha : nbe.View.impl.extra vw b = ok a) (h0 : Std.Array.index_usize a 0#usize = ok x')
    (h1 : Std.Array.index_usize a 1#usize = ok y') : x' = x ∧ y' = y := by
  obtain ⟨hx, hy⟩ := hext a ha
  have hx' := array_index_getElem? h0
  have hy' := array_index_getElem? h1
  simp only [show (0#usize : Usize).val = 0 from rfl, show (1#usize : Usize).val = 1 from rfl] at hx' hy'
  rw [hx] at hx'
  rw [hy] at hy'
  exact ⟨(Option.some.inj hx').symm, (Option.some.inj hy').symm⟩

theorem scoped_eval_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalClosurePackedSpec W
      (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.eq_body]
  intro G Δ en en' c e σ r hinv hrep hbel hallow hpat h
  core_opaque dsimp only [Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.body] at h
  exact hc.eval_compound hinv hrep hbel hallow hpat h

theorem scoped_eval_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TrialEvalSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval (Proof.Core.body fs)) := by
  rw [Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.eq_body]
  intro G Δ en en' env1 e p σ r hinv hrep hbel hnf hallow hpat trial h
  core_opaque dsimp only [Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.body] at h
  obtain ⟨key, _, h⟩ := bind_eq_ok h
  let i2 := U64.wrapping_shr (core.num.U64.wrapping_mul key 11400714819323198485#u64)
    (U32.wrapping_sub 64#u32 nbe.reduction.WINDOW_BITS)
  simp only [lift, bind_ok] at h
  obtain ⟨entry, hentry, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hmem : entry ∈ en.trial_evals.val := List.mem_of_getElem? (vec_index_usize_eq hentry)
  have hneNone : env1 ≠ nbe.NONE := by
    intro hnone
    obtain ⟨nd, hnd, _, _⟩ := hrep.node
    rw [hnone] at hnd
    simp [Rd.envAt, hinv.envsRead.2] at hnd
  cases s with
  | inr p1 =>
    have hpEq : p1 = (r, en') := Result.ok_injective h
    subst hpEq
    have hhit : b = true ∧ entry.expr = e ∧ r = .Ok entry.value ∧ en' = en := by
      cases b with
      | false => cases Result.ok_injective hs
      | true =>
        simp only [↓reduceIte] at hs
        split at hs
        · rename_i hexpr
          have := Sum.inr.inj (Result.ok_injective hs)
          exact ⟨rfl, hexpr, (congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩
        · cases Result.ok_injective hs
    obtain ⟨hbT, hexprEq, rfl, rfl⟩ := hhit
    have henvEq : entry.env = env1 := by
      unfold nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at hb
      simpa [hbT] using (Result.ok_injective hb).symm
    obtain ⟨σ0, a0, hrep0, hval0, hsc0, hu0, hev0⟩ :=
      hinv.trialEvals entry hmem (henvEq.symm ▸ hneNone)
    rw [henvEq] at hrep0 hu0 hev0
    rw [hexprEq] at hev0
    have hσEq : σ0 = σ := Reads.functional hrep0 hrep
    subst hσEq
    refine ⟨G, EnginePost.refl hinv, a0, hval0, hsc0,
      by rw [evalOrigin_no_free hnf]; exact hu0,
      by rw [evalOrigin_no_free hnf]; exact hev0⟩
  | inl _ =>
    obtain ⟨⟨r1, self1⟩, hguard, h⟩ := bind_eq_ok h
    have hres1 : EvalResult W G Δ en self1 env1 e σ r1 := by
      rcases guarded_spec hinv hguard with ⟨rfl, hp, hfG⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
      · exact ⟨G, hp, (by receipt)⟩
      · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        have hpat1 : PackedAt { en with depth := d1 } e p := by
          obtain ⟨vw, hvw, hp⟩ := hpat
          exact ⟨vw, by rw [← hvw]; rfl, hp⟩
        obtain ⟨G2, hpB, hres⟩ := hc.scoped_eval_c (c := (env1, p)) hinv1 hrep hbel hallow hpat1 hcall
        have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
          hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
        refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
        cases r1 with
        | Err _ => receipt
        | Ok v => exact hres
    obtain ⟨G1, hp1, hok1⟩ := hres1
    cases r1 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨⟨_, back⟩, hidx, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hback := vec_index_mut_usize_spec'' hidx
      subst hback
      obtain ⟨a, hvalR, hsc, hu, hev⟩ := hok1
      have henvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
      rw [evalOrigin_no_free hnf] at hu hev
      have htrial' : TrialEvalsOK W G1
          { self1 with trial_evals := (self1.trial_evals.set (UScalar.cast .Usize i2)
              { env := env1, expr := e, value := val }) } := by
        intro ent hmem' hne'
        rcases mem_vec_set hmem' with hold | rfl
        · exact hp1.inv.trialEvals ent hold hne'
        · exact ⟨σ, a, hrep.mono hp1.ext, hvalR, hsc, henvOrig1.symm ▸ hu, henvOrig1.symm ▸ hev⟩
      have hp2 : EnginePost W G Δ en
          { self1 with trial_evals := (self1.trial_evals.set (UScalar.cast .Usize i2)
              { env := env1, expr := e, value := val }) } G1 :=
        hp1.controlAfter rfl htrial' hp1.effect.trial (fun _ _ _ first => False.elim (trial first))
      refine ⟨G1, hp2, a, hvalR, hsc,
        by rw [evalOrigin_no_free hnf]; exact hu,
        by rw [evalOrigin_no_free hnf]; exact hev⟩

theorem eval_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalFnSpec W (Proof.Core.eval (Proof.Core.body fs)) := by
  rw [Proof.Core.eval.eq_body]
  intro G Δ en en' env1 e σ r hinv hrep hbel hallow h
  core_opaque dsimp only [Proof.Core.eval.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hpat : PackedAt en e p := ⟨vw, hvw, hp⟩
  obtain ⟨nd, hndW, hB, -⟩ := hinv.world.packed vw e p hvw hp
  simp only [scope_backend.PackedNode.impl.kind, bind_ok] at h
  cases hk : p.kind <;> simp only [hk] at h
  case Bound =>
    simp only [scope_backend.PackedNode.unary, bind_ok] at h
    have hndW' : W.node e = some (.Bound p.a) := by rw [← hB hk]; exact hndW
    unfold nbe.Engine.lookup at h
    obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    cases r0 with
    | Ok v =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨G, EnginePost.refl hinv, ?_⟩
      obtain ⟨hcell, a, hcellA, hreadA⟩ := view_lookup_spec hvw2 hinv.cache.envChain hrep hr0
      have hnf : ¬ HasFree W e := not_hasFree_bound hndW'
      refine ⟨a, hreadA, fun k hσB => CEnv.Below.cell hσB hcellA, ?_, ?_⟩
      · rw [evalOrigin_no_free hnf]
        exact hinv.envOrigin env1 σ p.a.val v hrep hcell
      · exact fun _ _ _ => .bound hndW' hcellA
    | Err err =>
      obtain ⟨⟨f, self1⟩, hfl, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.of_fail_lookup hinv hfl, FailureIn.of_plain (fail_lookup_plain hfl)⟩
  case App | Lam | Pi | Let | Proj =>
    exact hc.eval_memo hinv hrep hbel hallow hpat h
  case Free | «Sort» | Const | Nat | Str =>
    exact hc.eval_leaf hinv hrep hbel hallow hpat h

theorem eval_compound_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalCompoundSpec W (Proof.Core.eval_compound (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_compound.eq_body]
  intro G Δ en en' env1 e p σ r hinv hrep hbel hallow hpat h
  core_opaque dsimp only [Proof.Core.eval_compound.body] at h
  obtain ⟨vw, hvw, hpv⟩ := hpat
  obtain ⟨nd, hndW, -, -, -, -, hA, hL, hP, hLet, hProj, -, -⟩ := hinv.world.packed vw e p hvw hpv
  simp only [scope_backend.PackedNode.impl.kind, bind_ok] at h
  cases hk : p.kind <;> simp only [hk] at h
  case App =>
    simp only [scope_backend.PackedNode.binary, bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    exact hc.eval_app hinv hrep hbel hallow (by rw [← hA hk]; exact hndW) h
  case Lam =>
    simp only [scope_backend.PackedNode.binary, bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    have hndW' : W.node e = some (.Lam p.a p.b) := by rw [← hL hk]; exact hndW
    obtain ⟨⟨v1, self1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G1, hp1, hr1, hGv1⟩ := Inv.of_push_lam hinv hrep hallow hndW' hpush
    have hevOrig1 : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
      unfold evalOrigin; rw [hp1.ghost.envOrigin hrep]
    exact ⟨G1, hp1, .lam p.a σ p.b, hr1, fun _ hσB => .lam hσB,
      by rw [hGv1, hevOrig1]; exact LocalOrigin.Refines.refl _,
      fun _ _ _ => .lam hndW' ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl σ)⟩
  case Pi =>
    simp only [scope_backend.PackedNode.binary, bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    have hndW' : W.node e = some (.Pi p.a p.b) := by rw [← hP hk]; exact hndW
    obtain ⟨⟨v1, self1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G1, hp1, hr1, hGv1⟩ := Inv.of_push_pi hinv hrep hallow hndW' hpush
    have hevOrig1 : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
      unfold evalOrigin; rw [hp1.ghost.envOrigin hrep]
    exact ⟨G1, hp1, .pi p.a σ p.b, hr1, fun _ hσB => .pi hσB,
      by rw [hGv1, hevOrig1]; exact LocalOrigin.Refines.refl _,
      fun _ _ _ => .pi hndW' ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl σ)⟩
  case Let =>
    obtain ⟨v0, b0, hndEq, hext⟩ := hLet hk
    obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
    rw [hvw] at hvw1
    cases Result.ok_injective hvw1
    simp only [scope_backend.PackedNode.extra_index, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨value, hv, h⟩ := bind_eq_ok h
    obtain ⟨body, hb, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := extra_pair hext ha hv hb
    exact hc.eval_let hinv hrep hbel hallow (by rw [← hndEq]; exact hndW) h
  case Proj =>
    obtain ⟨tn, idx, hndEq, hext⟩ := hProj hk
    have hndW' : W.node e = some (.Proj tn idx p.a) := by rw [← hndEq]; exact hndW
    simp only [scope_backend.PackedNode.unary, scope_backend.PackedNode.extra_index, bind_ok] at h
    obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
    rw [hvw] at hvw1
    cases Result.ok_injective hvw1
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := extra_pair hext ha hn1 hi1
    obtain ⟨⟨r1, self1⟩, hev, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv hrep hbel hallow hev
    cases r1 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨vs, hvalR, hscS, huS, hevS⟩ := hevOut
      have hevOrigS1 : evalOrigin W Δ G1.handles env1 p.a = evalOrigin W Δ G.handles env1 p.a := by
        unfold evalOrigin; rw [hp1.ghost.envOrigin hrep]
      rw [hevOrigS1] at huS hevS
      have hrefS : (evalOrigin W Δ G.handles env1 p.a).Refines (evalOrigin W Δ G.handles env1 e) :=
        evalOrigin_refines_of_hasFree hallow (HasFree.proj hndW')
      have huVal : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val val) :=
        huS.trans hrefS
      have hvalAllow : (G1.handles.val val).Allows Δ :=
        huVal Δ (evalOrigin_allows_of_env hallow)
      obtain ⟨G2, hp2, hprojOut⟩ := hc.project hp1.inv hvalR (hp1.sameD.symm ▸ hscS _ hbel) hvalAllow h
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok out =>
        obtain ⟨vr, hvr, hscP, huP, hprojEv⟩ := hprojOut
        have hevOrigE2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e := by
          unfold evalOrigin; rw [hp12.ghost.envOrigin hrep]
        rw [hevOrigE2]
        refine ⟨vr, hvr, fun k hσB => hscP k (hscS k hσB), huP.trans huVal, ?_⟩
        intro Δ' hcur hΔ'
        have hevS2 := Evidence.mono_locals hp2.ghost.locals hevS
        exact .proj hndW' (hevS2 Δ' hcur (hrefS Δ' hΔ')) (hprojEv Δ' hcur (huVal Δ' hΔ'))
  case Bound | Free | «Sort» | Const | Nat | Str =>
    exact absurd h (by simp)

/-! ### Twin replay of `eval_compound_step` over the pure member -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- The twin's pure member of `nbe.Engine.eval_compound`. -/
noncomputable abbrev evalCompoundMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_compound.member

/-- `eval_compound_step` over the twin's pure member. -/
theorem eval_compound_stepP {W : World} {c : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEvalApp : ∀ q, AllReplies (LegalReply c own) q →
      EvalAppSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_app.index) q (x1, x2, x3, x4)))
    (hEvalLet : ∀ q, AllReplies (LegalReply c own) q →
      EvalLetSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_let.index) q (x1, x2, x3, x4)))
    (hEval : ∀ q, AllReplies (LegalReply c own) q →
      EvalFnSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (x1, x2, x3)))
    (hProject : ∀ q, AllReplies (LegalReply c own) q →
      ProjectSpec W (fun x1 x2 x3 x4 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.project.index) q (x1, x2, x3, x4)))
    (hExtra : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {vw : nbe.View} {idx : U32} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en → en.view = ok vw →
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra vw idx).eval
          (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra vw idx).entry q = ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.View.impl.extra vw idx = ok out) :
    ∀ q, AllReplies (LegalReply c own) q →
      EvalCompoundSpec W (fun en env1 p =>
        atCursor (fun x => (evalCompoundMember x).evalWith cc (evalCompoundMember x).entry) q (en, env1, p)) := by
  intro q hleg G Δ en en' env1 e p σ r hinv hrep hbel hallow hpat h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalCompoundMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_compound.member.eq_body] at h
  obtain ⟨vw, hvw, hpv⟩ := hpat
  obtain ⟨nd, hndW, -, -, -, -, hA, hL, hP, hLet, hProj, -, -⟩ := hinv.world.packed vw e p hvw hpv
  obtain ⟨k, hk, h⟩ := bind_lift_ok h
  have hkEq : ∀ {c0 : scope_backend.PackedKind}, k = c0 → p.kind = c0 := by
    intro c0 hc0
    subst hc0
    unfold scope_backend.PackedNode.impl.kind at hk
    exact Result.ok_injective hk
  cases k with
  | App =>
    dsimp only at h
    have hk' : p.kind = .App := hkEq rfl
    obtain ⟨⟨f0, a0⟩, hbin, h⟩ := bind_lift_ok h
    have hbin' : (p.a, p.b) = (f0, a0) := by
      unfold scope_backend.PackedNode.binary at hbin
      exact Result.ok_injective hbin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbin'
    exact (hEvalApp q hleg) hinv hrep hbel hallow (by rw [← hA hk']; exact hndW)
      (atCursor_of (MBody.evalWith_call_ok h))
  | Lam =>
    dsimp only at h
    have hk' : p.kind = .Lam := hkEq rfl
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    have hndW' : W.node e = some (.Lam p.a p.b) := by rw [← hL hk']; exact hndW
    obtain ⟨⟨d0, b0⟩, hbin, h⟩ := bind_eq_ok h
    have hbin' : (p.a, p.b) = (d0, b0) := by
      unfold scope_backend.PackedNode.binary at hbin
      exact Result.ok_injective hbin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbin'
    obtain ⟨⟨v1, self1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G1, hp1, hr1, hGv1⟩ := Inv.of_push_lam hinv hrep hallow hndW' hpush
    have hevOrig1 : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
      unfold evalOrigin; rw [hp1.ghost.envOrigin hrep]
    exact ⟨G1, hp1, .lam p.a σ p.b, hr1, fun _ hσB => .lam hσB,
      by rw [hGv1, hevOrig1]; exact LocalOrigin.Refines.refl _,
      fun _ _ _ => .lam hndW' ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl σ)⟩
  | Pi =>
    dsimp only at h
    have hk' : p.kind = .Pi := hkEq rfl
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    have hndW' : W.node e = some (.Pi p.a p.b) := by rw [← hP hk']; exact hndW
    obtain ⟨⟨d0, b0⟩, hbin, h⟩ := bind_eq_ok h
    have hbin' : (p.a, p.b) = (d0, b0) := by
      unfold scope_backend.PackedNode.binary at hbin
      exact Result.ok_injective hbin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbin'
    obtain ⟨⟨v1, self1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G1, hp1, hr1, hGv1⟩ := Inv.of_push_pi hinv hrep hallow hndW' hpush
    have hevOrig1 : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
      unfold evalOrigin; rw [hp1.ghost.envOrigin hrep]
    exact ⟨G1, hp1, .pi p.a σ p.b, hr1, fun _ hσB => .pi hσB,
      by rw [hGv1, hevOrig1]; exact LocalOrigin.Refines.refl _,
      fun _ _ _ => .pi hndW' ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl σ)⟩
  | Let =>
    dsimp only at h
    have hk' : p.kind = .Let := hkEq rfl
    obtain ⟨v0, b0, hndEq, hext⟩ := hLet hk'
    obtain ⟨vw1, hvw1, h⟩ := bind_lift_ok h
    rw [hvw] at hvw1
    cases Result.ok_injective hvw1
    obtain ⟨aidx, haidx, h⟩ := bind_lift_ok h
    have haidxv : aidx = p.b := by
      unfold scope_backend.PackedNode.extra_index at haidx
      exact (Result.ok_injective haidx).symm
    subst haidxv
    obtain ⟨s1, q2, hextT, h⟩ := bind_body_ok h
    have hextr : nbe.View.impl.extra vw p.b = ok s1 := hExtra hinv hvw hextT hleg
    have hleg2 : AllReplies (LegalReply c own) q2 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hextT; exact allReplies_suffix hleg
    obtain ⟨value, hv, h⟩ := bind_lift_ok h
    obtain ⟨body, hb, h⟩ := bind_lift_ok h
    obtain ⟨hval, hbod⟩ := extra_pair hext hextr hv hb
    subst hval; subst hbod
    exact (hEvalLet q2 hleg2) hinv hrep hbel hallow (by rw [← hndEq]; exact hndW)
      (atCursor_of (MBody.evalWith_call_ok h))
  | Proj =>
    dsimp only at h
    have hk' : p.kind = .Proj := hkEq rfl
    obtain ⟨tn, idx, hndEq, hext⟩ := hProj hk'
    have hndW' : W.node e = some (.Proj tn idx p.a) := by rw [← hndEq]; exact hndW
    obtain ⟨un, hun, h⟩ := bind_lift_ok h
    have hunv : un = p.a := by
      unfold scope_backend.PackedNode.unary at hun
      exact (Result.ok_injective hun).symm
    subst hunv
    obtain ⟨vw1, hvw1, h⟩ := bind_lift_ok h
    rw [hvw] at hvw1
    cases Result.ok_injective hvw1
    obtain ⟨aidx, haidx, h⟩ := bind_lift_ok h
    have haidxv : aidx = p.b := by
      unfold scope_backend.PackedNode.extra_index at haidx
      exact (Result.ok_injective haidx).symm
    subst haidxv
    obtain ⟨s1, q2, hextT, h⟩ := bind_body_ok h
    have hextr : nbe.View.impl.extra vw p.b = ok s1 := hExtra hinv hvw hextT hleg
    have hleg2 : AllReplies (LegalReply c own) q2 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hextT; exact allReplies_suffix hleg
    obtain ⟨n1, hn1, h⟩ := bind_lift_ok h
    obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
    obtain ⟨hn1v, hi1v⟩ := extra_pair hext hextr hn1 hi1
    subst hn1v; subst hi1v
    obtain ⟨⟨r1, self1⟩, q3, hevT, h⟩ := bind_call_ok h
    have hleg3 : AllReplies (LegalReply c own) q3 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevT; exact allReplies_suffix hleg2
    obtain ⟨G1, hp1, hevOut⟩ := (hEval q2 hleg2) hinv hrep hbel hallow (atCursor_of hevT)
    dsimp only at h
    cases r1 with
    | Err e0 =>
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨vs, hvalR, hscS, huS, hevS⟩ := hevOut
      have hevOrigS1 : evalOrigin W Δ G1.handles env1 p.a = evalOrigin W Δ G.handles env1 p.a := by
        unfold evalOrigin; rw [hp1.ghost.envOrigin hrep]
      rw [hevOrigS1] at huS hevS
      have hrefS : (evalOrigin W Δ G.handles env1 p.a).Refines (evalOrigin W Δ G.handles env1 e) :=
        evalOrigin_refines_of_hasFree hallow (HasFree.proj hndW')
      have huVal : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val val) :=
        huS.trans hrefS
      have hvalAllow : (G1.handles.val val).Allows Δ :=
        huVal Δ (evalOrigin_allows_of_env hallow)
      obtain ⟨G2, hp2, hprojOut⟩ := (hProject q3 hleg3) hp1.inv hvalR (hp1.sameD.symm ▸ hscS _ hbel)
        hvalAllow (atCursor_of (MBody.evalWith_call_ok h))
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok out =>
        obtain ⟨vr, hvr, hscP, huP, hprojEv⟩ := hprojOut
        have hevOrigE2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e := by
          unfold evalOrigin; rw [hp12.ghost.envOrigin hrep]
        rw [hevOrigE2]
        refine ⟨vr, hvr, fun k hσB => hscP k (hscS k hσB), huP.trans huVal, ?_⟩
        intro Δ' hcur hΔ'
        have hevS2 := Evidence.mono_locals hp2.ghost.locals hevS
        exact .proj hndW' (hevS2 Δ' hcur (hrefS Δ' hΔ')) (hprojEv Δ' hcur (huVal Δ' hΔ'))
  | Bound | Free | «Sort» | Const | Nat | Str =>
    obtain ⟨ha, -⟩ := MBody.evalWith_lift_ok h
    exact absurd ha (by simp)

theorem eval_let_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalLetLoopSpec W (Proof.Core.eval_let_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_let_loop.eq_body]
  intro G Δ en en' env1 e t val body σ r hinv hrep hbel hallow hndW h
  core_opaque dsimp only [Proof.Core.eval_let_loop.body] at h
  obtain ⟨⟨r1, self1⟩, hev1, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hev1Out⟩ := hc.eval hinv hrep hbel hallow hev1
  cases r1 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok v =>
    obtain ⟨aVal, hvR, hscV, huV, hevV⟩ := hev1Out
    have henvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
    have hevOrigV1 : evalOrigin W Δ G1.handles env1 val = evalOrigin W Δ G.handles env1 val := by
      unfold evalOrigin; rw [henvOrig1]
    rw [hevOrigV1] at huV hevV
    have hrefV : (evalOrigin W Δ G.handles env1 val).Refines (evalOrigin W Δ G.handles env1 e) :=
      evalOrigin_refines_of_hasFree hallow (HasFree.letV hndW)
    have huVal : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val v) :=
      huV.trans hrefV
    have hvalAllow : (G1.handles.val v).Allows Δ := huVal Δ (evalOrigin_allows_of_env hallow)
    have hbelV : aVal.Below self1.d.val := hp1.sameD.symm ▸ hscV _ hbel
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨pb, hpb, h⟩ := bind_eq_ok h
    obtain ⟨ndB, hndBW, -, -, -, -, -, -, -, hLetB, -, -, -⟩ := hp1.inv.world.packed vw body pb hvw hpb
    simp only [scope_backend.PackedNode.impl.kind, bind_ok] at h
    obtain ⟨bk, hbk, h⟩ := bind_eq_ok h
    split at h
    · rename_i hbt
      subst hbt
      have hkd : pb.kind = .Let := packedKind_let_true hbk
      obtain ⟨nv0, nb0, hndEq, hext⟩ := hLetB hkd
      obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
      rw [hvw] at hvw1
      cases Result.ok_injective hvw1
      simp only [scope_backend.PackedNode.extra_index, bind_ok] at h
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
      obtain ⟨nb, hnb, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := extra_pair hext ha hnv hnb
      have hndBW' : W.node body = some (.Let pb.a nv nb) := by rw [← hndEq]; exact hndBW
      obtain ⟨⟨env2, self2⟩, hextd, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, hrep2, huEnv2⟩ :=
        Inv.of_extend hp1.inv (hrep.mono hp1.ext) hvR (henvOrig1.symm ▸ hallow) hvalAllow hextd
      have hp12 := hp1.trans hp2
      have hjoinRef : ((G1.handles.env env1).join (G1.handles.val v)).Refines
          (evalOrigin W Δ G.handles env1 e) := by
        intro Δ' hΔ'
        have he1' : (G1.handles.env env1).Allows Δ' := by
          rw [henvOrig1]; exact evalOrigin_env_refines hallow Δ' hΔ'
        exact (LocalOrigin.join_allows_refines he1' (huVal Δ' hΔ')).1
      have huEnv2E : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env2) :=
        huEnv2.trans hjoinRef
      have henv2Allow : (G2.handles.env env2).Allows Δ :=
        huEnv2E Δ (evalOrigin_allows_of_env hallow)
      have hrefB : (evalOrigin W Δ G2.handles env2 body).Refines
          (evalOrigin W Δ G.handles env1 e) := by
        unfold evalOrigin
        by_cases hfb : HasFree W body
        · simp only [hfb, HasFree.letB hndW hfb, ↓reduceIte]
          exact LocalOrigin.Refines.refl _
        · simp only [hfb, ↓reduceIte]
          exact huEnv2E
      have hbel2 : (σ.push aVal).Below self2.d.val :=
        hp12.sameD.symm ▸ CEnv.Below.push hbel (hscV _ hbel)
      obtain ⟨G3, hp3, hbodyOut⟩ := hc.eval_let_loop hp2.inv hrep2 hbel2 henv2Allow hndBW' h
      have hp13 := hp12.trans hp3
      refine ⟨G3, hp13, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok out =>
        obtain ⟨vr, hvr, hscB, huB, hevB⟩ := hbodyOut
        have hevOrigB3 : evalOrigin W Δ G3.handles env2 body = evalOrigin W Δ G2.handles env2 body := by
          unfold evalOrigin; rw [hp3.ghost.envOrigin hrep2]
        have hevOrigE3 : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e := by
          unfold evalOrigin; rw [hp13.ghost.envOrigin hrep]
        rw [hevOrigB3] at huB hevB
        rw [hevOrigE3]
        refine ⟨vr, hvr, fun k hσB => hscB k (CEnv.Below.push hσB (hscV k hσB)),
          huB.trans hrefB, ?_⟩
        intro Δ' hcur hΔ'
        have hevV3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevV
        exact .letE hndW (hevV3 Δ' hcur (hrefV Δ' hΔ')) (hevB Δ' hcur (hrefB Δ' hΔ'))
    · obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
      have hslVal : sl.val = [v] := by
        rw [← Result.ok_injective hsl]; simp [Array.to_slice, Array.make]
      have hbelS : σ.Below self1.d.val := hp1.sameD.symm ▸ hbel
      obtain ⟨G2, hp2, hbodyOut⟩ := hc.eval_under_args (o := evalOrigin W Δ G.handles env1 e)
        (as_ := [aVal]) hp1.inv (hrep.mono hp1.ext) hbelS
        (by rw [hslVal]; exact .cons hvR .nil)
        (by intro x hx; simp at hx; subst hx; exact hbelV)
        (evalOrigin_allows_of_env hallow)
        (by rw [henvOrig1]; exact evalOrigin_env_refines hallow)
        (by intro u hu; rw [hslVal] at hu; simp at hu; subst hu; exact huVal)
        (fun hf => ⟨Δ.context, evalOrigin_has_free (HasFree.letB hndW hf)⟩) h
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok out =>
        obtain ⟨vr, hvr, hscB, huB, hevB⟩ := hbodyOut
        have hevOrigE2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e := by
          unfold evalOrigin; rw [hp12.ghost.envOrigin hrep]
        rw [hevOrigE2]
        refine ⟨vr, hvr, fun k hσB => hscB k (CEnv.Below.push hσB (hscV k hσB)), huB, ?_⟩
        intro Δ' hcur hΔ'
        have hevV2 := Evidence.mono_locals hp2.ghost.locals hevV
        exact .letE hndW (hevV2 Δ' hcur (hrefV Δ' hΔ')) (hevB Δ' hcur hΔ')

/-! ### Twin replay of `eval_let_loop_step` over the pure member -/

/-- The twin's pure member of `nbe.Engine.eval_let_loop`. -/
noncomputable abbrev evalLetLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_let_loop.member

/-- `eval_let_loop_step` over the twin's pure member. -/
theorem eval_let_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (x1, x2, x3)))
    (hLetLoop : ∀ q, AllReplies (LegalReply cl own) q →
      EvalLetLoopSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_let_loop.index) q (x1, x2, x3, x4)))
    (hUnder : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index) q (x1, x2, x3, x4)))
    (hPacked : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {vw : nbe.View} {e : U32} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en → en.view = ok vw →
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).eval
          (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.View.impl.packed vw e = ok out)
    (hExtra : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {vw : nbe.View} {idx : U32} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en → en.view = ok vw →
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra vw idx).eval
          (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra vw idx).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.View.impl.extra vw idx = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalLetLoopSpec W (fun val en env1 body =>
        atCursor (fun x => (evalLetLoopMember x).evalWith cc (evalLetLoopMember x).entry) q (val, en, env1, body)) := by
  intro q hleg G Δ en en' env1 e t val body σ r hinv hrep hbel hallow hndW h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalLetLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_let_loop.member.eq_body] at h
  obtain ⟨⟨r1, self1⟩, q2, hev1T, h⟩ := bind_call_ok h
  have hq2 : AllReplies (LegalReply cl own) q2 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hev1T; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hev1Out⟩ := (hEval q hleg) hinv hrep hbel hallow (atCursor_of hev1T)
  dsimp only at h
  cases r1 with
  | Err e0 =>
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok v =>
    obtain ⟨aVal, hvR, hscV, huV, hevV⟩ := hev1Out
    have henvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
    have hevOrigV1 : evalOrigin W Δ G1.handles env1 val = evalOrigin W Δ G.handles env1 val := by
      unfold evalOrigin; rw [henvOrig1]
    rw [hevOrigV1] at huV hevV
    have hrefV : (evalOrigin W Δ G.handles env1 val).Refines (evalOrigin W Δ G.handles env1 e) :=
      evalOrigin_refines_of_hasFree hallow (HasFree.letV hndW)
    have huVal : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val v) :=
      huV.trans hrefV
    have hvalAllow : (G1.handles.val v).Allows Δ := huVal Δ (evalOrigin_allows_of_env hallow)
    have hbelV : aVal.Below self1.d.val := hp1.sameD.symm ▸ hscV _ hbel
    dsimp only at h
    obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
    obtain ⟨pb, q3, hpbT, h⟩ := bind_body_ok h
    have hpb : nbe.View.impl.packed vw body = ok pb := hPacked hp1.inv hvw hpbT hq2
    have hq3 : AllReplies (LegalReply cl own) q3 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hpbT; exact allReplies_suffix hq2
    obtain ⟨ndB, hndBW, -, -, -, -, -, -, -, hLetB, -, -, -⟩ := hp1.inv.world.packed vw body pb hvw hpb
    obtain ⟨knd, hknd, h⟩ := bind_lift_ok h
    have hkndv : knd = pb.kind := by
      unfold scope_backend.PackedNode.impl.kind at hknd
      exact (Result.ok_injective hknd).symm
    subst hkndv
    obtain ⟨bk, hbk, h⟩ := bind_lift_ok h
    by_cases hbt : bk = true
    · subst hbt
      replace h := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h
      have hkd : pb.kind = .Let := packedKind_let_true hbk
      obtain ⟨nv0, nb0, hndEq, hext⟩ := hLetB hkd
      obtain ⟨vw1, hvw1, h⟩ := bind_lift_ok h
      rw [hvw] at hvw1
      cases Result.ok_injective hvw1
      obtain ⟨ai, hai, h⟩ := bind_lift_ok h
      have haiv : ai = pb.b := by
        unfold scope_backend.PackedNode.extra_index at hai
        exact (Result.ok_injective hai).symm
      subst haiv
      obtain ⟨aArr, q4, hextT, h⟩ := bind_body_ok h
      have hextr : nbe.View.impl.extra vw pb.b = ok aArr := hExtra hp1.inv hvw hextT hq3
      have hq4 : AllReplies (LegalReply cl own) q4 := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hextT; exact allReplies_suffix hq3
      obtain ⟨nv, hnv, h⟩ := bind_lift_ok h
      obtain ⟨nb, hnb, h⟩ := bind_lift_ok h
      have hndBW' : W.node body = some (.Let pb.a nv0 nb0) := by rw [← hndEq]; exact hndBW
      obtain ⟨valEq, bodyEq⟩ := extra_pair hext hextr hnv hnb
      subst valEq; subst bodyEq
      obtain ⟨⟨env2, self2⟩, hextdT, h⟩ := bind_lift_ok h
      obtain ⟨G2, hp2, hrep2, huEnv2⟩ :=
        Inv.of_extend hp1.inv (hrep.mono hp1.ext) hvR (henvOrig1.symm ▸ hallow) hvalAllow hextdT
      have hp12 := hp1.trans hp2
      have hjoinRef : ((G1.handles.env env1).join (G1.handles.val v)).Refines
          (evalOrigin W Δ G.handles env1 e) := by
        intro Δ' hΔ'
        have he1' : (G1.handles.env env1).Allows Δ' := by
          rw [henvOrig1]; exact evalOrigin_env_refines hallow Δ' hΔ'
        exact (LocalOrigin.join_allows_refines he1' (huVal Δ' hΔ')).1
      have huEnv2E : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env2) :=
        huEnv2.trans hjoinRef
      have henv2Allow : (G2.handles.env env2).Allows Δ :=
        huEnv2E Δ (evalOrigin_allows_of_env hallow)
      have hrefB : (evalOrigin W Δ G2.handles env2 body).Refines
          (evalOrigin W Δ G.handles env1 e) := by
        unfold evalOrigin
        by_cases hfb : HasFree W body
        · simp only [hfb, HasFree.letB hndW hfb, ↓reduceIte]
          exact LocalOrigin.Refines.refl _
        · simp only [hfb, ↓reduceIte]
          exact huEnv2E
      have hbel2 : (σ.push aVal).Below self2.d.val :=
        hp12.sameD.symm ▸ CEnv.Below.push hbel (hscV _ hbel)
      obtain ⟨G3, hp3, hbodyOut⟩ := (hLetLoop q4 hq4) hp2.inv hrep2 hbel2 henv2Allow hndBW'
        (atCursor_of (MBody.evalWith_call_ok h))
      have hp13 := hp12.trans hp3
      dsimp only at h
      refine ⟨G3, hp13, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok out =>
        obtain ⟨vr, hvr, hscB, huB, hevB⟩ := hbodyOut
        have hevOrigB3 : evalOrigin W Δ G3.handles env2 body = evalOrigin W Δ G2.handles env2 body := by
          unfold evalOrigin; rw [hp3.ghost.envOrigin hrep2]
        have hevOrigE3 : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e := by
          unfold evalOrigin; rw [hp13.ghost.envOrigin hrep]
        rw [hevOrigB3] at huB hevB
        rw [hevOrigE3]
        refine ⟨vr, hvr, fun k hσB => hscB k (CEnv.Below.push hσB (hscV k hσB)),
          huB.trans hrefB, ?_⟩
        intro Δ' hcur hΔ'
        have hevV3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevV
        exact .letE hndW (hevV3 Δ' hcur (hrefV Δ' hΔ')) (hevB Δ' hcur (hrefB Δ' hΔ'))
    · replace h := (evalWith_dite_neg (p := (bk = true)) hbt).symm.trans h
      obtain ⟨sl, hsl, h⟩ := bind_lift_ok h
      have hslVal : sl.val = [v] := by
        rw [← Result.ok_injective hsl]; simp [Array.to_slice, Array.make]
      have hbelS : σ.Below self1.d.val := hp1.sameD.symm ▸ hbel
      obtain ⟨G2, hp2, hbodyOut⟩ := (hUnder q3 hq3) hp1.inv (hrep.mono hp1.ext) hbelS
        (by rw [hslVal]; exact .cons hvR .nil)
        (by intro x hx; simp at hx; subst hx; exact hbelV)
        (evalOrigin_allows_of_env hallow)
        (by rw [henvOrig1]; exact evalOrigin_env_refines hallow)
        (by intro u hu; rw [hslVal] at hu; simp at hu; subst hu; exact huVal)
        (fun hf => ⟨Δ.context, evalOrigin_has_free (HasFree.letB hndW hf)⟩)
        (atCursor_of (MBody.evalWith_call_ok h))
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok out =>
        obtain ⟨vr, hvr, hscB, huB, hevB⟩ := hbodyOut
        have hevOrigE2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e := by
          unfold evalOrigin; rw [hp12.ghost.envOrigin hrep]
        rw [hevOrigE2]
        refine ⟨vr, hvr, fun k hσB => hscB k (CEnv.Below.push hσB (hscV k hσB)), huB, ?_⟩
        intro Δ' hcur hΔ'
        have hevV2 := Evidence.mono_locals hp2.ghost.locals hevV
        exact .letE hndW (hevV2 Δ' hcur (hrefV Δ' hΔ')) (hevB Δ' hcur hΔ')

theorem eval_let_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalLetSpec W (Proof.Core.eval_let (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_let.eq_body]
  intro G Δ en en' env1 e t val body σ r hinv hrep hbel hallow hndW h
  core_opaque dsimp only [Proof.Core.eval_let.body] at h
  exact hc.eval_let_loop hinv hrep hbel hallow hndW h


/-! ### Twin replays of `scoped_eval_closure_step`, `scoped_eval_step`, `eval_step`, and `eval_let_step` -/

private noncomputable abbrev scopedEvalClosureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member

/-- `scoped_eval_closure_step` over the twin's pure member. -/
theorem scoped_eval_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEvalCompound : ∀ q, AllReplies (LegalReply cl own) q →
      EvalCompoundSpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_compound.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalClosurePackedSpec W (fun c en =>
        atCursor (fun x => (scopedEvalClosureMember x).evalWith cc (scopedEvalClosureMember x).entry) q (c, en)) := by
  intro q hleg G Δ en en' c e σ r hinv hrep hbel hallow hpat h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [scopedEvalClosureMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member.eq_body] at h
  exact hEvalCompound q hleg hinv hrep hbel hallow hpat (atCursor_of (MBody.evalWith_call_ok h))

private noncomputable abbrev scopedEvalMember :=
  Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_eval.member

/-- `scoped_eval_step` over the twin's pure member. -/
theorem scoped_eval_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hScopedC : ∀ q, AllReplies (LegalReply cl own) q →
      EvalClosurePackedSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      TrialEvalSpec W (fun en env1 e p =>
        atCursor (fun x => (scopedEvalMember x).evalWith cc (scopedEvalMember x).entry) q (en, env1, e, p)) := by
  intro q hleg G Δ en en' env1 e p σ r hinv hrep hbel hnf hallow hpat trial h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [scopedEvalMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_eval.member.eq_body] at h
  obtain ⟨key, _, h⟩ := bind_lift_ok h
  obtain ⟨i, hi, h⟩ := bind_lift_ok h
  obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
  obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
  obtain ⟨i3, hi3, h⟩ := bind_lift_ok h
  obtain ⟨entry, hentry, h⟩ := bind_lift_ok h
  obtain ⟨b, hb, h⟩ := bind_lift_ok h
  obtain ⟨s, hs, h⟩ := bind_lift_ok h
  have hmem : entry ∈ en.trial_evals.val := List.mem_of_getElem? (vec_index_usize_eq hentry)
  have hneNone : env1 ≠ nbe.NONE := by
    intro hnone
    obtain ⟨nd, hnd, _, _⟩ := hrep.node
    rw [hnone] at hnd
    simp [Rd.envAt, hinv.envsRead.2] at hnd
  cases s with
  | inr p1 =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    have hpEq : p1 = (r, en') := Result.ok_injective h
    subst hpEq
    have hhit : b = true ∧ entry.expr = e ∧ r = .Ok entry.value ∧ en' = en := by
      cases b with
      | false => cases Result.ok_injective hs
      | true =>
        simp only [↓reduceIte] at hs
        split at hs
        · rename_i hexpr
          have := Sum.inr.inj (Result.ok_injective hs)
          exact ⟨rfl, hexpr, (congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩
        · cases Result.ok_injective hs
    obtain ⟨hbT, hexprEq, rfl, rfl⟩ := hhit
    have henvEq : entry.env = env1 := by
      unfold nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at hb
      simpa [hbT] using (Result.ok_injective hb).symm
    obtain ⟨σ0, a0, hrep0, hval0, hsc0, hu0, hev0⟩ :=
      hinv.trialEvals entry hmem (henvEq.symm ▸ hneNone)
    rw [henvEq] at hrep0 hu0 hev0
    rw [hexprEq] at hev0
    have hσEq : σ0 = σ := Reads.functional hrep0 hrep
    subst hσEq
    refine ⟨G, EnginePost.refl hinv, a0, hval0, hsc0,
      by rw [evalOrigin_no_free hnf]; exact hu0,
      by rw [evalOrigin_no_free hnf]; exact hev0⟩
  | inl _ =>
    dsimp only at h
    obtain ⟨⟨r1, self1⟩, q1, hguard, h⟩ := MBody.evalWith_bind_ok h
    have hres1 : EvalResult W G Δ en self1 env1 e σ r1 := by
      obtain ⟨added, _, hguard⟩ := bind_lift_ok hguard
      by_cases limit : added > en.depth_limit
      · replace hguard := (evalWith_dite_pos limit).symm.trans hguard
        obtain ⟨out, -⟩ := MBody.evalWith_lift_ok hguard
        obtain ⟨depth, _, out⟩ := bind_eq_ok out
        obtain ⟨⟨failure, _⟩, failed, out⟩ := bind_eq_ok out
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
        have hp0 : EnginePost W G Δ en { en with depth := depth } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        exact ⟨G, hp0.trans (EnginePost.of_fail_depth_limit hp0.inv failed),
          FailureIn.of_plain (fail_depth_limit_plain failed)⟩
      · replace hguard := (evalWith_dite_neg limit).symm.trans hguard
        obtain ⟨⟨res1, en2⟩, _, callRun, hguard⟩ := bind_call_ok hguard
        have hpA : EnginePost W G Δ en { en with depth := added } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        have hpat1 : PackedAt { en with depth := added } e p := by
          obtain ⟨vw, hvw, hp⟩ := hpat
          exact ⟨vw, by rw [← hvw]; rfl, hp⟩
        obtain ⟨G2, hpB, hres⟩ := hScopedC q hleg (c := (env1, p)) hpA.inv hrep hbel hallow hpat1
          (atCursor_of callRun)
        obtain ⟨out, -⟩ := MBody.evalWith_lift_ok hguard
        obtain ⟨depth, _, out⟩ := bind_eq_ok out
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
        have hpC : EnginePost W G2 Δ en2 { en2 with depth := depth } G2 :=
          hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
        refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
        cases res1 with
        | Err _ => receipt
        | Ok v => exact hres
    obtain ⟨G1, hp1, hok1⟩ := hres1
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    cases r1 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨⟨_, back⟩, hidx, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hback := vec_index_mut_usize_spec'' hidx
      subst hback
      obtain ⟨a, hvalR, hsc, hu, hev⟩ := hok1
      have henvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
      rw [evalOrigin_no_free hnf] at hu hev
      have htrial' : TrialEvalsOK W G1
          { self1 with trial_evals := (self1.trial_evals.set i3
              { env := env1, expr := e, value := val }) } := by
        intro ent hmem' hne'
        rcases mem_vec_set hmem' with hold | rfl
        · exact hp1.inv.trialEvals ent hold hne'
        · exact ⟨σ, a, hrep.mono hp1.ext, hvalR, hsc, henvOrig1.symm ▸ hu, henvOrig1.symm ▸ hev⟩
      have hp2 : EnginePost W G Δ en
          { self1 with trial_evals := (self1.trial_evals.set i3
              { env := env1, expr := e, value := val }) } G1 :=
        hp1.controlAfter rfl htrial' hp1.effect.trial (fun _ _ _ first => False.elim (trial first))
      refine ⟨G1, hp2, a, hvalR, hsc,
        by rw [evalOrigin_no_free hnf]; exact hu,
        by rw [evalOrigin_no_free hnf]; exact hev⟩

private noncomputable abbrev evalMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.member

/-- `eval_step` over the twin's pure member. -/
theorem eval_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEvalMemo : ∀ q, AllReplies (LegalReply cl own) q →
      EvalPackedSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo.index) q (x1, x2, x3, x4)))
    (hEvalLeaf : ∀ q, AllReplies (LegalReply cl own) q →
      EvalPackedSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_leaf.index) q (x1, x2, x3, x4)))
    (hPacked : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {vw : nbe.View} {e : U32}
        {fp : scope_backend.PackedNode} {q q' : Cursor pureSignature},
      Inv W G Δ en → en.view = ok vw →
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).eval
          (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed vw e).entry q = ok (fp, q') →
      AllReplies (LegalReply cl own) q → nbe.View.impl.packed vw e = ok fp) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 e =>
        atCursor (fun x => (evalMember x).evalWith cc (evalMember x).entry) q (en, env1, e)) := by
  intro q hleg G Δ en en' env1 e σ r hinv hrep hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.member.eq_body] at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨p, q1, hpT, h⟩ := bind_body_ok h
  have hp := hPacked hinv hvw hpT hleg
  have hleg1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hpT; exact allReplies_suffix hleg
  have hpat : PackedAt en e p := ⟨vw, hvw, hp⟩
  obtain ⟨nd, hndW, hB, -⟩ := hinv.world.packed vw e p hvw hp
  obtain ⟨k, hk, h⟩ := bind_lift_ok h
  have hkEq : k = p.kind := (Result.ok_injective hk).symm
  subst hkEq
  cases hk' : p.kind <;> rw [hk'] at h <;> dsimp only at h
  case Bound =>
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    simp only [scope_backend.PackedNode.unary, bind_ok] at h
    have hndW' : W.node e = some (.Bound p.a) := by rw [← hB hk']; exact hndW
    unfold nbe.Engine.lookup at h
    obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    cases r0 with
    | Ok v =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨G, EnginePost.refl hinv, ?_⟩
      obtain ⟨hcell, a, hcellA, hreadA⟩ := view_lookup_spec hvw2 hinv.cache.envChain hrep hr0
      have hnf : ¬ HasFree W e := not_hasFree_bound hndW'
      refine ⟨a, hreadA, fun k hσB => CEnv.Below.cell hσB hcellA, ?_, ?_⟩
      · rw [evalOrigin_no_free hnf]
        exact hinv.envOrigin env1 σ p.a.val v hrep hcell
      · exact fun _ _ _ => .bound hndW' hcellA
    | Err err =>
      obtain ⟨⟨f, self1⟩, hfl, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.of_fail_lookup hinv hfl, FailureIn.of_plain (fail_lookup_plain hfl)⟩
  case App | Lam | Pi | Let | Proj =>
    exact hEvalMemo q1 hleg1 hinv hrep hbel hallow hpat (atCursor_of (MBody.evalWith_call_ok h))
  case Free | «Sort» | Const | Nat | Str =>
    exact hEvalLeaf q1 hleg1 hinv hrep hbel hallow hpat (atCursor_of (MBody.evalWith_call_ok h))

private noncomputable abbrev evalLetMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_let.member

/-- `eval_let_step` over the twin's pure member. -/
theorem eval_let_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEvalLetLoop : ∀ q, AllReplies (LegalReply cl own) q →
      EvalLetLoopSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_let_loop.index) q (x1, x2, x3, x4))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalLetSpec W (fun en env1 val body =>
        atCursor (fun x => (evalLetMember x).evalWith cc (evalLetMember x).entry) q (en, env1, val, body)) := by
  intro q hleg G Δ en en' env1 e t val body σ r hinv hrep hbel hallow hndW h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalLetMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_let.member.eq_body] at h
  exact hEvalLetLoop q hleg hinv hrep hbel hallow hndW (atCursor_of (MBody.evalWith_call_ok h))

end Layered.Nbe.Physical
