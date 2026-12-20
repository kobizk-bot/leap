import Layered.Stateful.EvalPollSimChecker
import Layered.Stateful.EvalPollSimEntry
import Layered.Stateful.EvalPollSimIndHelpers
import Layered.Stateful.Query
import Layered.Stateful.WorkerPhysWiringP
import Layered.Stateful.QueryQuoteSoundP
import Layered.Stateful.NativeBackingP
import Layered.Stateful.EngineBackingKeyP
import Layered.Check.NativeVerdicts
import Layered.Check.Declarations
import LeapRefinement.Host.Twin.Bodies.L006_3
import LeapRefinement.Host.Twin.Bodies.L018_2
import LeapRefinement.Host.Twin.Bodies.L022_0
import LeapRefinement.Host.Twin.Bodies.L024_2
import LeapRefinement.Transfer.Twin.Error
import LeapRefinement.Transfer.Twin.VerifiedLevelScope

/-!
# Query Loop Simulation and Twin-Body Soundness (`QueryLoopP`)

Twin-to-source transfers for the non-polling query helpers (`parse.query.open`,
`parse.query.check_levels`), unconditional physical/backing/packing/readback frames for
`parse.query.answer`, and general Twin-body soundness for `parse.query.answer` and
`parse.query.Input.query_loop0_loop0`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Fixpoint Leap.Refinement.Levels Leap.Refinement.Terms
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Sim Layered.Terms
open Layered.Stateful.EvalPollSim

namespace Layered.Stateful

/-! ### 1. Non-polling Twin transfers for `parse.query.open` and `parse.query.check_levels` -/

private theorem checker_deref_storage_eq {t : term.Terms} {s : scope_backend.Storage}
    (h : term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = .ok s) : s = t.scope := by
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h
  exact (Result.ok_injective h).symm

private theorem withTokenChecker_self (ck : check.Checker) :
    withTokenChecker ck.en.budget.cancel ck = ck := by
  rfl

private theorem checker_local_cancel {ck ck' : check.Checker} {ty : U32} {val binder : Option U32} {out : U32}
    (h : check.Checker.local ck ty val binder = .ok (out, ck')) :
    ck'.en.budget.cancel = ck.en.budget.cancel := by
  unfold check.Checker.local at h
  obtain ⟨⟨i0, en1⟩, hpl, hret⟩ := bind_eq_ok h
  unfold nbe.Engine.push_local at hpl
  obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
  obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
  obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpl)
  cases binder with
  | none =>
    obtain ⟨⟨_, _⟩, _, hret⟩ := bind_eq_ok hret
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    rfl
  | some _ =>
    obtain ⟨_, _, hret⟩ := bind_eq_ok hret
    obtain ⟨⟨_, _⟩, _, hret⟩ := bind_eq_ok hret
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    rfl

private theorem parse_query_open_loop0_loop0_sim_gen (tok₀ : limits.CancelToken)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck : check.Checker} {n qidx i : Usize} {e : U32} {locals : alloc.vec.Vec U32}
    {out : _root_.Sum (error_ast.Error error.Diagnostic × check.Checker)
      (check.Checker × alloc.vec.Vec U32 × U32)}
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.query.open_loop0_loop0 ck n locals qidx e i).eval
      (Twin.Body.Kernel.parse.query.open_loop0_loop0 ck n locals qidx e i).entry q = .ok (out, rest)) :
    parse.query.open_loop0_loop0 (withTokenChecker tok₀ ck) n locals qidx e i =
      .ok (match (generalizing := false) out with
        | .inl (err, ck') => .inl (err, withTokenChecker tok₀ ck')
        | .inr (ck', ls, body) => .inr (withTokenChecker tok₀ ck', ls, body)) ∧
      (match (generalizing := false) out with
        | .inl (_, ck') => EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
            ck'.en.budget.cancel = ck.en.budget.cancel
        | .inr (ck', _, _) => EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
            ck'.en.budget.cancel = ck.en.budget.cancel) := by
  rw [Twin.Body.Kernel.parse.query.open_loop0_loop0.eq_body] at hrun
  have hspec := Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : check.Checker × Usize × alloc.vec.Vec U32 × Usize × U32 × Usize) qc
      (res : _root_.Sum (error_ast.Error error.Diagnostic × check.Checker)
        (check.Checker × alloc.vec.Vec U32 × U32)) _ =>
      EvalTransferWF p.1.en →
      AllReplies (LegalReply pureClosures own) qc →
      parse.query.open_loop0_loop0 (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 =
        .ok (match (generalizing := false) res with
          | .inl (err, ck') => .inl (err, withTokenChecker tok₀ ck')
          | .inr (ck', ls, body) => .inr (withTokenChecker tok₀ ck', ls, body)) ∧
        (match (generalizing := false) res with
          | .inl (_, ck') => EvalTransferWF ck'.en ∧ EngineStepFrame p.1.en ck'.en ∧
              ck'.en.budget.cancel = p.1.en.budget.cancel
          | .inr (ck', _, _) => EvalTransferWF ck'.en ∧ EngineStepFrame p.1.en ck'.en ∧
              ck'.en.budget.cancel = p.1.en.budget.cancel))
    _ ?_ () (ck, n, locals, qidx, e, i) q out rest hrun
  · exact hspec hwf hleg
  · intro _ ⟨c, n, locals, qidx, e, i⟩ calls ih qc res rest run hwf hleg
    dsimp only at run hwf ⊢
    rw [parse.query.open_loop0_loop0.eq_def]
    by_cases hlt : i < n
    · rw [ite_eq_left hlt]
      replace run := (evalWith_dite_pos hlt).symm.trans run
      obtain ⟨s, hs, run⟩ := bind_lift_ok run
      have hsEq := checker_deref_storage_eq hs
      erw [hs, bind_ok]
      obtain ⟨nv, mid0, hvn, run⟩ := bind_body_ok run
      have hvnSrc := scope_backend.Storage.view_node_src (hsEq ▸ hwf.storeWF.packed)
        (hsEq ▸ hwf.storeWF.extra) hleg hvn
      rw [hvnSrc, bind_ok]
      obtain ⟨_, pre0⟩ := body_prefix _ _ hvn
      have hleg0 := allReplies_suffix (pre0 ▸ hleg)
      obtain ⟨s1, mid1, hs1, run⟩ := MBody.evalWith_bind_ok run
      cases nv with
      | Lam ty b =>
        dsimp only at hs1 ⊢
        obtain ⟨⟨c1, v1⟩, midA, hbr, hs1⟩ := MBody.evalWith_bind_ok hs1
        have hfin := MBody.evalWith_lift_ok hs1
        cases Result.ok_injective hfin.1
        have hfinEq : mid1 = midA := hfin.2
        subst mid1
        have hbrPost :
            (if qidx = 0#usize then
              do
              let s2 := alloc.vec.Vec.deref locals
              let (ty1, t) ← term.Terms.subst_many (withTokenChecker tok₀ c).en.t ty s2
              let (i1, ck1) ← check.Checker.local { (withTokenChecker tok₀ c) with en := { (withTokenChecker tok₀ c).en with t } } ty1 none none
              let locals1 ← alloc.vec.Vec.push locals i1
              Result.ok (ck1, locals1)
            else Result.ok (withTokenChecker tok₀ c, locals)) = .ok (withTokenChecker tok₀ c1, v1) ∧
            (∃ pre1, mid0 = pre1 ++ midA) ∧
            EvalTransferWF c1.en ∧ EngineStepFrame c.en c1.en ∧
            c1.en.budget.cancel = c.en.budget.cancel := by
          by_cases hq0 : qidx = 0#usize
          · rw [ite_eq_left hq0]
            replace hbr := (evalWith_dite_pos hq0).symm.trans hbr
            obtain ⟨⟨ty1, t1⟩, midB, hsub, hbr⟩ := bind_body_ok hbr
            obtain ⟨hsubSrc, ht1, hu1, hpre1⟩ :=
              terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf) hleg0 hsub
            dsimp only at ht1 hu1 hpre1
            obtain ⟨pB, preB⟩ := body_prefix _ _ hsub
            have hlegB := allReplies_suffix (preB ▸ hleg0)
            have hwf1 : EvalTransferWF { c.en with t := t1 } := hwf.withTerms ht1 hu1
            obtain ⟨⟨i1, ck1⟩, midC, hloc, hbr⟩ := bind_body_ok hbr
            obtain ⟨hlocSrc, hwf2, hfr2, _⟩ := checker_local_flat_sim_gen tok₀ hwf1 hlegB hloc
            obtain ⟨usedC, cutC, truncC⟩ := Body.eval_truncate _ hloc
            have hlegC : AllReplies (LegalReply pureClosures own) usedC :=
              fun x hx => hlegB x (cutC ▸ List.mem_append_left _ hx)
            have hlocCancel := checker_local_cancel (checker_local_transfer hwf1 hlegC truncC).1
            obtain ⟨pC, preC⟩ := body_prefix _ _ hloc
            have hret := MBody.evalWith_lift_ok hbr
            obtain ⟨locals1, hpush, hretEq⟩ := bind_eq_ok hret.1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hretEq)
            have hmid : midA = midC := hret.2
            subst midA
            dsimp only
            erw [hsubSrc, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            erw [hlocSrc, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            rw [hpush, bind_ok]
            exact ⟨rfl, ⟨pB ++ pC, by rw [List.append_assoc, ← preC, ← preB]⟩,
              hwf2, EngineStepFrame.trans (⟨rfl, rfl, hpre1⟩ : EngineStepFrame c.en { c.en with t := t1 }) hfr2, hlocCancel⟩
          · rw [ite_eq_right hq0]
            replace hbr := (evalWith_dite_neg hq0).symm.trans hbr
            have hret := MBody.evalWith_lift_ok hbr
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret.1)
            exact ⟨rfl, ⟨[], by simp [hret.2]⟩, hwf, EngineStepFrame.refl _, rfl⟩
        obtain ⟨hbrSrc, ⟨pre1, hcut1⟩, hwf1, hfr1, hcan1⟩ := hbrPost
        rw [hbrSrc, bind_ok]
        change Std.bind (Result.ok (Sum.inl (withTokenChecker tok₀ c1, v1, b) :
            _root_.Sum (check.Checker × alloc.vec.Vec U32 × U32)
              (error_ast.Error error.Diagnostic × check.Checker))) (fun s1 =>
          match s1 with
          | Sum.inl t =>
            let (ck, locals1, body) := t
            do
            let i1 ← lift (Std.Usize.wrapping_add i 1#usize)
            parse.query.open_loop0_loop0 ck n locals1 qidx body i1
          | Sum.inr p => Result.ok (Sum.inl p)) = _ ∧ _
        rw [bind_ok]
        change Std.bind (lift (Std.Usize.wrapping_add i 1#usize)) (fun i1 =>
          parse.query.open_loop0_loop0 (withTokenChecker tok₀ c1) n v1 qidx b i1) = _ ∧ _
        dsimp only at run ⊢
        obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
        rw [hi1, bind_ok]
        obtain ⟨hrecSrc, hrecPost⟩ := ih () (c1, n, v1, qidx, b, i1) midA res rest
          (MBody.evalWith_call_ok run) hwf1 (allReplies_suffix (hcut1 ▸ hleg0))
        refine ⟨hrecSrc, ?_⟩
        cases res with
        | inl p => exact ⟨hrecPost.1, hfr1.trans hrecPost.2.1, hrecPost.2.2.trans hcan1⟩
        | inr p => exact ⟨hrecPost.1, hfr1.trans hrecPost.2.1, hrecPost.2.2.trans hcan1⟩
      | Let ty v b =>
        dsimp only at hs1 ⊢
        obtain ⟨⟨c1, v1⟩, midA, hbr, hs1⟩ := MBody.evalWith_bind_ok hs1
        have hfin := MBody.evalWith_lift_ok hs1
        cases Result.ok_injective hfin.1
        have hfinEq : mid1 = midA := hfin.2
        subst mid1
        have hbrPost :
            (if qidx = 0#usize then
              do
              let s2 := alloc.vec.Vec.deref locals
              let (ty1, t) ← term.Terms.subst_many (withTokenChecker tok₀ c).en.t ty s2
              let s3 := alloc.vec.Vec.deref locals
              let (v2, t1) ← term.Terms.subst_many t v s3
              let (i1, ck1) ← check.Checker.local { (withTokenChecker tok₀ c) with en := { (withTokenChecker tok₀ c).en with t := t1 } } ty1 (some v2) none
              let locals1 ← alloc.vec.Vec.push locals i1
              Result.ok (ck1, locals1)
            else Result.ok (withTokenChecker tok₀ c, locals)) = .ok (withTokenChecker tok₀ c1, v1) ∧
            (∃ pre1, mid0 = pre1 ++ midA) ∧
            EvalTransferWF c1.en ∧ EngineStepFrame c.en c1.en ∧
            c1.en.budget.cancel = c.en.budget.cancel := by
          by_cases hq0 : qidx = 0#usize
          · rw [ite_eq_left hq0]
            replace hbr := (evalWith_dite_pos hq0).symm.trans hbr
            obtain ⟨⟨ty1, t1⟩, midB, hsub1, hbr⟩ := bind_body_ok hbr
            obtain ⟨hsub1Src, ht1, hu1, hpre1⟩ :=
              terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf) hleg0 hsub1
            dsimp only at ht1 hu1 hpre1
            obtain ⟨pB, preB⟩ := body_prefix _ _ hsub1
            have hlegB := allReplies_suffix (preB ▸ hleg0)
            obtain ⟨⟨v2, t2⟩, midC, hsub2, hbr⟩ := bind_body_ok hbr
            obtain ⟨hsub2Src, ht2, hu2, hpre2⟩ := terms_subst_many_flat_src ht1 hlegB hsub2
            dsimp only at ht2 hu2 hpre2
            obtain ⟨pC, preC⟩ := body_prefix _ _ hsub2
            have hlegC := allReplies_suffix (preC ▸ hlegB)
            have hwf2 : EvalTransferWF { c.en with t := t2 } := hwf.withTerms ht2 (hu2.trans hu1)
            obtain ⟨⟨i1, ck1⟩, midD, hloc, hbr⟩ := bind_body_ok hbr
            obtain ⟨hlocSrc, hwf3, hfr3, _⟩ := checker_local_flat_sim_gen tok₀ hwf2 hlegC hloc
            obtain ⟨usedD, cutD, truncD⟩ := Body.eval_truncate _ hloc
            have hlegD : AllReplies (LegalReply pureClosures own) usedD :=
              fun x hx => hlegC x (cutD ▸ List.mem_append_left _ hx)
            have hlocCancel := checker_local_cancel (checker_local_transfer hwf2 hlegD truncD).1
            obtain ⟨pD, preD⟩ := body_prefix _ _ hloc
            have hret := MBody.evalWith_lift_ok hbr
            obtain ⟨locals1, hpush, hretEq⟩ := bind_eq_ok hret.1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hretEq)
            have hmid : midA = midD := hret.2
            subst midA
            dsimp only
            erw [hsub1Src, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            erw [hsub2Src, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            erw [hlocSrc, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            rw [hpush, bind_ok]
            exact ⟨rfl, ⟨pB ++ pC ++ pD, by simp [List.append_assoc, ← preD, ← preC, ← preB]⟩,
              hwf3, EngineStepFrame.trans (⟨rfl, rfl, hpre1.trans hpre2⟩ : EngineStepFrame c.en { c.en with t := t2 }) hfr3, hlocCancel⟩
          · rw [ite_eq_right hq0]
            replace hbr := (evalWith_dite_neg hq0).symm.trans hbr
            have hret := MBody.evalWith_lift_ok hbr
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret.1)
            exact ⟨rfl, ⟨[], by simp [hret.2]⟩, hwf, EngineStepFrame.refl _, rfl⟩
        obtain ⟨hbrSrc, ⟨pre1, hcut1⟩, hwf1, hfr1, hcan1⟩ := hbrPost
        rw [hbrSrc, bind_ok]
        change Std.bind (Result.ok (Sum.inl (withTokenChecker tok₀ c1, v1, b) :
            _root_.Sum (check.Checker × alloc.vec.Vec U32 × U32)
              (error_ast.Error error.Diagnostic × check.Checker))) (fun s1 =>
          match s1 with
          | Sum.inl t =>
            let (ck, locals1, body) := t
            do
            let i1 ← lift (Std.Usize.wrapping_add i 1#usize)
            parse.query.open_loop0_loop0 ck n locals1 qidx body i1
          | Sum.inr p => Result.ok (Sum.inl p)) = _ ∧ _
        rw [bind_ok]
        change Std.bind (lift (Std.Usize.wrapping_add i 1#usize)) (fun i1 =>
          parse.query.open_loop0_loop0 (withTokenChecker tok₀ c1) n v1 qidx b i1) = _ ∧ _
        dsimp only at run ⊢
        obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
        rw [hi1, bind_ok]
        obtain ⟨hrecSrc, hrecPost⟩ := ih () (c1, n, v1, qidx, b, i1) midA res rest
          (MBody.evalWith_call_ok run) hwf1 (allReplies_suffix (hcut1 ▸ hleg0))
        refine ⟨hrecSrc, ?_⟩
        cases res with
        | inl p => exact ⟨hrecPost.1, hfr1.trans hrecPost.2.1, hrecPost.2.2.trans hcan1⟩
        | inr p => exact ⟨hrecPost.1, hfr1.trans hrecPost.2.1, hrecPost.2.2.trans hcan1⟩
      | Bound _ | Free _ | «Sort» _ | Const _ _ | App _ _ | Pi _ _ | Nat | Str | Proj _ _ _ =>
        dsimp only at hs1 ⊢
        have hret := MBody.evalWith_lift_ok hs1
        obtain ⟨a, ha, hs1'⟩ := bind_eq_ok hret.1
        obtain ⟨a1, ha1, hs1'⟩ := bind_eq_ok hs1'
        obtain ⟨a2, ha2, hs1'⟩ := bind_eq_ok hs1'
        obtain ⟨s2, hs2, hs1'⟩ := bind_eq_ok hs1'
        obtain ⟨s3, hs3, hs1'⟩ := bind_eq_ok hs1'
        obtain ⟨e1, he1, hs1'⟩ := bind_eq_ok hs1'
        cases Result.ok_injective hs1'
        rw [ha, bind_ok, ha1, bind_ok, ha2, bind_ok, hs2, bind_ok, hs3, bind_ok, he1, bind_ok, bind_ok]
        have hret2 := MBody.evalWith_lift_ok run
        cases Result.ok_injective hret2.1
        exact ⟨rfl, hwf, EngineStepFrame.refl _, rfl⟩
    · rw [ite_eq_right hlt]
      replace run := (evalWith_dite_neg hlt).symm.trans run
      have hret := MBody.evalWith_lift_ok run
      cases Result.ok_injective hret.1
      exact ⟨rfl, hwf, EngineStepFrame.refl _, rfl⟩

private theorem parse_query_open_loop0_sim_gen (tok₀ : limits.CancelToken)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)}
    {ck : check.Checker} {n : Usize} {locals bodies : alloc.vec.Vec U32}
    {out : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.query.open_loop0 iter ck n locals bodies).eval
      (Twin.Body.Kernel.parse.query.open_loop0 iter ck n locals bodies).entry q = .ok (out, rest)) :
    parse.query.open_loop0 iter (withTokenChecker tok₀ ck) n locals bodies =
      .ok (out.1, withTokenChecker tok₀ out.2) ∧
      EvalTransferWF out.2.en ∧ EngineStepFrame ck.en out.2.en ∧
      out.2.en.budget.cancel = ck.en.budget.cancel := by
  rw [Twin.Body.Kernel.parse.query.open_loop0.eq_body] at hrun
  have hspec := Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32) × check.Checker × Usize ×
        alloc.vec.Vec U32 × alloc.vec.Vec U32) qc
      (res : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32)
        (error_ast.Error error.Diagnostic) × check.Checker) _ =>
      EvalTransferWF p.2.1.en →
      AllReplies (LegalReply pureClosures own) qc →
      parse.query.open_loop0 p.1 (withTokenChecker tok₀ p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2 =
        .ok (res.1, withTokenChecker tok₀ res.2) ∧
        EvalTransferWF res.2.en ∧ EngineStepFrame p.2.1.en res.2.en ∧
        res.2.en.budget.cancel = p.2.1.en.budget.cancel)
    _ ?_ () (iter, ck, n, locals, bodies) q out rest hrun
  · exact hspec hwf hleg
  · intro _ ⟨iter, c, n, locals, bodies⟩ calls ih qc res rest run hwf hleg
    dsimp only at run hwf ⊢
    rw [parse.query.open_loop0.eq_def]
    obtain ⟨⟨o, iter1⟩, hnext, run⟩ := bind_lift_ok run
    rw [hnext, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    dsimp only at run ⊢
    cases o with
    | none =>
      have hret := MBody.evalWith_lift_ok run
      cases Result.ok_injective hret.1
      exact ⟨rfl, hwf, EngineStepFrame.refl _, rfl⟩
    | some p =>
      obtain ⟨qidx, e⟩ := p
      dsimp only at run ⊢
      change (do
        let s ← parse.query.open_loop0_loop0 (withTokenChecker tok₀ c) n locals qidx e 0#usize
        match s with
        | Sum.inl p1 =>
          let (e1, c1) := p1
          Result.ok (core.result.Result.Err e1, c1)
        | Sum.inr t =>
          let (c1, locals1, body) := t
          let s1 := alloc.vec.Vec.deref locals1
          let (i, t1) ← term.Terms.subst_many c1.en.t body s1
          let bodies1 ← alloc.vec.Vec.push bodies i
          parse.query.open_loop0 iter1 { c1 with en := { c1.en with t := t1 } } n locals1 bodies1) =
        Result.ok (res.1, withTokenChecker tok₀ res.2) ∧ _
      obtain ⟨s, mid0, hinner, run⟩ := bind_body_ok run
      obtain ⟨hinnerSrc, hinnerWf⟩ := parse_query_open_loop0_loop0_sim_gen tok₀ hwf hleg hinner
      rw [hinnerSrc, bind_ok]
      obtain ⟨_, pre0⟩ := body_prefix _ _ hinner
      have hleg0 := allReplies_suffix (pre0 ▸ hleg)
      cases s with
      | inl p1 =>
        obtain ⟨e1, c1⟩ := p1
        dsimp only at run hinnerWf ⊢
        have hret := MBody.evalWith_lift_ok run
        cases Result.ok_injective hret.1
        exact ⟨rfl, hinnerWf.1, hinnerWf.2.1, hinnerWf.2.2⟩
      | inr t =>
        obtain ⟨c1, locals1, body⟩ := t
        dsimp only at run hinnerWf ⊢
        change (do
          let s1 := alloc.vec.Vec.deref locals1
          let (i, t1) ← term.Terms.subst_many (withTokenChecker tok₀ c1).en.t body s1
          let bodies1 ← alloc.vec.Vec.push bodies i
          parse.query.open_loop0 iter1
            { withTokenChecker tok₀ c1 with en := { (withTokenChecker tok₀ c1).en with t := t1 } }
            n locals1 bodies1) = Result.ok (res.1, withTokenChecker tok₀ res.2) ∧ _
        obtain ⟨⟨i, t1⟩, mid1, hsub, run⟩ := bind_body_ok run
        obtain ⟨hsubSrc, ht1, hu1, hpre1⟩ :=
          terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hinnerWf.1) hleg0 hsub
        dsimp only at ht1 hu1 hpre1
        obtain ⟨_, pre1⟩ := body_prefix _ _ hsub
        have hleg1 := allReplies_suffix (pre1 ▸ hleg0)
        dsimp only
        erw [hsubSrc, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        dsimp only at run ⊢
        obtain ⟨bodies1, hpush, run⟩ := bind_lift_ok run
        rw [hpush, bind_ok]
        have hwf1 : EvalTransferWF { c1.en with t := t1 } := hinnerWf.1.withTerms ht1 hu1
        obtain ⟨hrecSrc, hrecWf, hrecFr, hrecCan⟩ := ih () (iter1, { c1 with en := { c1.en with t := t1 } }, n, locals1, bodies1)
          mid1 res rest (MBody.evalWith_call_ok run) hwf1 hleg1
        exact ⟨hrecSrc, hrecWf,
          hinnerWf.2.1.trans (EngineStepFrame.trans (⟨rfl, rfl, hpre1⟩ : EngineStepFrame c1.en { c1.en with t := t1 }) hrecFr),
          hrecCan.trans hinnerWf.2.2⟩

/-- `parse.query.open` reaches no cancellation polls and agrees with its source body under any token. -/
theorem parse_query_open_sim_gen (tok₀ : limits.CancelToken)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {es : Slice U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.query.open ck es n).eval
      (Twin.Body.Kernel.parse.query.open ck es n).entry q = .ok ((r, ck'), rest)) :
    parse.query.open (withTokenChecker tok₀ ck) es n = .ok (r, withTokenChecker tok₀ ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      ck'.en.budget.cancel = ck.en.budget.cancel := by
  rw [Twin.Body.Kernel.parse.query.open.eq_body] at hrun
  unfold parse.query.open
  obtain ⟨i, hi, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨iter, hiter, hrun⟩ := body_bind_lift_ok hrun
  rw [hi, bind_ok, hiter, bind_ok]
  exact parse_query_open_loop0_sim_gen tok₀ hwf hleg hrun

theorem parse_query_open_src
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {es : Slice U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (hwf : EvalTransferWF ck.en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.query.open ck es n).eval
      (Twin.Body.Kernel.parse.query.open ck es n).entry q = .ok ((r, ck'), rest)) :
    parse.query.open ck es n = .ok (r, ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en := by
  obtain ⟨hsrc, hwf', hfr', hcan⟩ := parse_query_open_sim_gen ck.en.budget.cancel hwf hleg hrun
  have hwt : withTokenChecker ck.en.budget.cancel ck' = ck' := by
    rw [← hcan]; rfl
  rw [withTokenChecker_self, hwt] at hsrc
  exact ⟨hsrc, hwf', hfr'⟩

private abbrev CheckLevelsInnerIn :=
  check.Checker × term.Terms × nbe.Store × alloc.vec.Vec U32 ×
  alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32 × U32) ×
  table.Table nbe.V × table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool ×
  nbe.Known × limits.Config × Option Bool × Bool × nbe.Native × Option U32 ×
  U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission × Bool ×
  U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
      Usize × Option nbe.region.RegionFrame ×
      std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global ×
      Option U32 × Bool ×
  Option nbe.Failure × Option inductive.Gadgets × U32 × term.Terms ×
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
  alloc.vec.Vec U32 × U32 × U32 × U32 × Bool ×
  scope_backend.Storage × Bool × smallvec.SmallVec (Array U32 4#usize) U32 × Usize

private theorem parse_query_check_levels_loop0_loop0_src
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck : check.Checker} {t : term.Terms} {s : nbe.Store} {params : alloc.vec.Vec U32}
    {v : alloc.vec.Vec (U32 × Option U32)} {v1 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v2 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i1 i2 i3 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool}
    {i4 : U32} {v3 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {o4 : Option inductive.Gadgets} {root : U32} {t3 : term.Terms}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {expr expr1 i5 : U32} {empty : Bool}
    {s1 : scope_backend.Storage} {empty1 : Bool}
    {ls : smallvec.SmallVec (Array U32 4#usize) U32} {i6 : Usize}
    {out : _root_.Sum (error_ast.Error error.Diagnostic) term.Terms}
    (hnames : ArenaWF ck.en.env.names) (hlevels : ArenaWF t3.u.levels)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.query.check_levels_loop0_loop0 ck t s params v v1 t1 t2 v2 i b k cf o b1 n o1
        i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o2 b4 o3 o4 root t3 seen todo expr expr1 i5 empty s1 empty1 ls i6).eval
      (Twin.Body.Kernel.parse.query.check_levels_loop0_loop0 ck t s params v v1 t1 t2 v2 i b k cf o b1 n o1
        i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o2 b4 o3 o4 root t3 seen todo expr expr1 i5 empty s1 empty1 ls i6).entry q =
      .ok (out, rest)) :
    parse.query.check_levels_loop0_loop0 ck t s params v v1 t1 t2 v2 i b k cf o b1 n o1
        i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o2 b4 o3 o4 root t3 seen todo expr expr1 i5 empty s1 empty1 ls i6 = .ok out ∧
      (∀ t4, out = .inr t4 → t4 = t3) := by
  rw [Twin.Body.Kernel.parse.query.check_levels_loop0_loop0.eq_body] at hrun
  have hspec := Body.mutual_spec
    (spec := fun (_ : Unit) (p : CheckLevelsInnerIn) qc
      (res : _root_.Sum (error_ast.Error error.Diagnostic) term.Terms) _ =>
      let (ck, t, s, params, v, v1, t1, t2, v2, i, b, k, cf, o, b1, n, o1,
          i1, i2, i3, b2, a, b3, i4, v3, threshold, region, fps, keys, closures, o2, b4, o3, o4, root, t3, seen, todo, expr, expr1, i5, empty, s1, empty1, ls, i6) := p
      ArenaWF ck.en.env.names → ArenaWF t3.u.levels →
      AllReplies (LegalReply pureClosures own) qc →
      parse.query.check_levels_loop0_loop0 ck t s params v v1 t1 t2 v2 i b k cf o b1 n o1
        i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o2 b4 o3 o4 root t3 seen todo expr expr1 i5 empty s1 empty1 ls i6 = .ok res ∧
        (∀ t4, res = .inr t4 → t4 = t3))
    _ ?_ () (ck, t, s, params, v, v1, t1, t2, v2, i, b, k, cf, o, b1, n, o1,
        i1, i2, i3, b2, a, b3, i4, v3, threshold, region, fps, keys, closures, o2, b4, o3, o4, root, t3, seen, todo, expr, expr1, i5, empty, s1, empty1, ls, i6)
      q out rest hrun
  · exact hspec hnames hlevels hleg
  · intro _ ⟨ck, t, s, params, v, v1, t1, t2, v2, i, b, k, cf, o, b1, n, o1,
        i1, i2, i3, b2, a, b3, i4, v3, threshold, region, fps, keys, closures, o2, b4, o3, o4, root, t3, seen, todo, expr, expr1, i5, empty, s1, empty1, ls, i6⟩
      calls ih qc res rest run hnames hlevels hleg
    dsimp only at run hnames hlevels ⊢
    rw [parse.query.check_levels_loop0_loop0.eq_def]
    obtain ⟨i7, hi7, run⟩ := bind_lift_ok run
    rw [hi7, bind_ok]
    by_cases hlt : i6 < i7
    · rw [ite_eq_left hlt]
      replace run := (evalWith_dite_pos hlt).symm.trans run
      obtain ⟨level, hlevel, run⟩ := bind_lift_ok run
      rw [hlevel, bind_ok]
      obtain ⟨b5, mid0, hall, run⟩ := bind_body_ok run
      have hallSrc := term.Universes.level_allowed_src hlevels hleg hall
      dsimp only
      erw [hallSrc, bind_ok]
      obtain ⟨_, pre0⟩ := body_prefix _ _ hall
      have hleg0 := allReplies_suffix (pre0 ▸ hleg)
      by_cases hb5 : b5 = true
      · rw [ite_eq_left hb5]
        replace run := (evalWith_dite_pos hb5).symm.trans run
        obtain ⟨i8, hi8, run⟩ := bind_lift_ok run
        rw [hi8, bind_ok]
        exact ih () _ mid0 res rest (MBody.evalWith_call_ok run) hnames hlevels hleg0
      · rw [ite_eq_right hb5]
        replace run := (evalWith_dite_neg hb5).symm.trans run
        obtain ⟨e, mid1, herr, run⟩ := bind_body_ok run
        have herrSrc := error.undefined_universe_src hnames hlevels hleg0 herr
        erw [herrSrc, bind_ok]
        have hret := MBody.evalWith_lift_ok run
        cases Result.ok_injective hret.1
        exact ⟨rfl, fun _ h => by cases h⟩
    · rw [ite_eq_right hlt]
      replace run := (evalWith_dite_neg hlt).symm.trans run
      have hret := MBody.evalWith_lift_ok run
      cases Result.ok_injective hret.1
      exact ⟨rfl, fun _ h => (Sum.inr.inj h).symm⟩

private abbrev CheckLevelsOuterIn :=
  check.Checker × alloc.vec.Vec U32 × term.Terms × nbe.Store × alloc.vec.Vec U32 ×
  alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32 × U32) ×
  table.Table nbe.V × table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool ×
  nbe.Known × limits.Config × Option Bool × Bool × nbe.Native × Option U32 ×
  U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission × Bool ×
  U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
      Usize × Option nbe.region.RegionFrame ×
      std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global ×
      Option U32 × Bool ×
  Option nbe.Failure × Option inductive.Gadgets × U32 × term.Terms ×
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private theorem parse_query_check_levels_loop0_src
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck : check.Checker} {todo : alloc.vec.Vec U32} {t : term.Terms} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {v : alloc.vec.Vec (U32 × Option U32)} {v1 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v2 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i1 i2 i3 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool}
    {i4 : U32} {v3 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {o4 : Option inductive.Gadgets} {root : U32} {t3 : term.Terms}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnames : ArenaWF ck.en.env.names) (hstore : TermStoreWF t3.scope) (hlevels : ArenaWF t3.u.levels)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.query.check_levels_loop0 ck todo t s params v v1 t1 t2 v2 i b k cf o b1 n o1
        i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o2 b4 o3 o4 root t3 seen).eval
      (Twin.Body.Kernel.parse.query.check_levels_loop0 ck todo t s params v v1 t1 t2 v2 i b k cf o b1 n o1
        i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o2 b4 o3 o4 root t3 seen).entry q = .ok (out, rest)) :
    parse.query.check_levels_loop0 ck todo t s params v v1 t1 t2 v2 i b k cf o b1 n o1
        i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o2 b4 o3 o4 root t3 seen = .ok out := by
  rw [Twin.Body.Kernel.parse.query.check_levels_loop0.eq_body] at hrun
  have hspec := Body.mutual_spec
    (spec := fun (_ : Unit) (p : CheckLevelsOuterIn) qc
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic)) _ =>
      let (ck, todo, t, s, params, v, v1, t1, t2, v2, i, b, k, cf, o, b1, n, o1,
          i1, i2, i3, b2, a, b3, i4, v3, threshold, region, fps, keys, closures, o2, b4, o3, o4, root, t3, seen) := p
      ArenaWF ck.en.env.names → TermStoreWF t3.scope → ArenaWF t3.u.levels →
      AllReplies (LegalReply pureClosures own) qc →
      parse.query.check_levels_loop0 ck todo t s params v v1 t1 t2 v2 i b k cf o b1 n o1
        i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o2 b4 o3 o4 root t3 seen = .ok res)
    _ ?_ () (ck, todo, t, s, params, v, v1, t1, t2, v2, i, b, k, cf, o, b1, n, o1,
        i1, i2, i3, b2, a, b3, i4, v3, threshold, region, fps, keys, closures, o2, b4, o3, o4, root, t3, seen)
      q out rest hrun
  · exact hspec hnames hstore hlevels hleg
  · intro _ ⟨ck, todo, t, s, params, v, v1, t1, t2, v2, i, b, k, cf, o, b1, n, o1,
        i1, i2, i3, b2, a, b3, i4, v3, threshold, region, fps, keys, closures, o2, b4, o3, o4, root, t3, seen⟩
      calls ih qc res rest run hnames hstore hlevels hleg
    dsimp only at run hnames hstore hlevels ⊢
    rw [parse.query.check_levels_loop0.eq_def]
    obtain ⟨⟨o5, todo1⟩, hpop, run⟩ := bind_lift_ok run
    rw [hpop, bind_ok]
    simp only []
    dsimp only at run ⊢
    cases o5 with
    | none =>
      have hret := MBody.evalWith_lift_ok run
      cases Result.ok_injective hret.1
      rfl
    | some expr =>
      dsimp only at run ⊢
      let stepBody (b5 : Bool)
          (seen1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
          Result (core.result.Result Unit (error_ast.Error error.Diagnostic)) :=
        if b5 = true then
          do
          let s1 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref t3
          let nv ← scope_backend.Storage.view_node s1 expr
          let s2 : _root_.Sum
              (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
                alloc.vec.Vec U32 × U32 × U32)
              (_root_.Sum
                (term.Terms ×
                  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
                  alloc.vec.Vec U32)
                (core.result.Result Unit (error_ast.Error error.Diagnostic))) ←
            match nv with
            | scope_backend.NodeView.Sort level =>
              let s3 := alloc.vec.Vec.deref ck.en.params
              let b6 ← term.Universes.level_allowed t3.u level s3
              if b6 = true then Result.ok (Sum.inr (Sum.inl (t3, seen1, todo1)))
              else
                let s4 := alloc.vec.Vec.deref ck.en.params
                let e ← error.undefined_universe ck.en.env t3.u.levels level s4
                Result.ok (Sum.inr (Sum.inr (core.result.Result.Err e)))
            | scope_backend.NodeView.Const i5 empty =>
              if empty = true then Result.ok (Sum.inr (Sum.inl (t3, seen1, todo1)))
              else
                let s3 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref t3
                let ls ← scope_backend.Storage.const_universe_args s3 expr
                let s4 : _root_.Sum (error_ast.Error error.Diagnostic) term.Terms ←
                  parse.query.check_levels_loop0_loop0 ck t s params v v1 t1 t2 v2
                    i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o2 b4 o3 o4 root t3
                    seen1 todo1 expr expr i5 empty s1 empty ls 0#usize
                match s4 with
                | Sum.inl e => Result.ok (Sum.inr (Sum.inr (core.result.Result.Err e)))
                | Sum.inr t4 => Result.ok (Sum.inr (Sum.inl (t4, seen1, todo1)))
            | scope_backend.NodeView.App a1 b6 => Result.ok (Sum.inl (seen1, todo1, a1, b6))
            | scope_backend.NodeView.Lam a1 b6 => Result.ok (Sum.inl (seen1, todo1, a1, b6))
            | scope_backend.NodeView.Pi a1 b6 => Result.ok (Sum.inl (seen1, todo1, a1, b6))
            | scope_backend.NodeView.Let a1 b6 c =>
              let todo2 ← alloc.vec.Vec.push todo1 a1
              let todo3 ← alloc.vec.Vec.push todo2 b6
              let todo4 ← alloc.vec.Vec.push todo3 c
              Result.ok (Sum.inr (Sum.inl (t3, seen1, todo4)))
            | scope_backend.NodeView.Proj _ _ s3 =>
              let todo2 ← alloc.vec.Vec.push todo1 s3
              Result.ok (Sum.inr (Sum.inl (t3, seen1, todo2)))
            | _ => Result.ok (Sum.inr (Sum.inl (t3, seen1, todo1)))
          let s3 : _root_.Sum
              (term.Terms ×
                std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
                alloc.vec.Vec U32)
              (core.result.Result Unit (error_ast.Error error.Diagnostic)) ←
            match s2 with
            | Sum.inl t4 =>
              let (seen2, todo2, a1, b6) := t4
              let todo3 ← alloc.vec.Vec.push todo2 a1
              let todo4 ← alloc.vec.Vec.push todo3 b6
              Result.ok (Sum.inl (t3, seen2, todo4))
            | Sum.inr s4 => Result.ok s4
          match s3 with
          | Sum.inl t4 =>
            let (t5, seen2, todo2) := t4
            parse.query.check_levels_loop0 ck todo2 t s params v v1 t1 t2 v2 i b k cf o b1 n o1
              i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o2 b4 o3 o4 root t5 seen2
          | Sum.inr r => Result.ok r
        else
          parse.query.check_levels_loop0 ck todo1 t s params v v1 t1 t2 v2 i b k cf o b1 n o1
            i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o2 b4 o3 o4 root t3 seen1
      change (do
        let (b5, seen1) ←
          std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen expr
        stepBody b5 seen1) = Result.ok res
      obtain ⟨⟨b5, seen1⟩, hins, run⟩ := bind_lift_ok run
      rw [hins, bind_ok]
      dsimp only at run ⊢
      change stepBody b5 seen1 = Result.ok res
      dsimp only [stepBody]
      by_cases hb5 : b5 = true
      · rw [ite_eq_left hb5]
        replace run := (evalWith_dite_pos hb5).symm.trans run
        obtain ⟨s1, hs1, run⟩ := bind_lift_ok run
        have hs1Eq := checker_deref_storage_eq hs1
        rw [hs1, bind_ok]
        obtain ⟨nv, mid0, hvn, run⟩ := bind_body_ok run
        have hvnSrc := scope_backend.Storage.view_node_src (hs1Eq ▸ hstore.packed)
          (hs1Eq ▸ hstore.extra) hleg hvn
        rw [hvnSrc, bind_ok]
        obtain ⟨_, pre0⟩ := body_prefix _ _ hvn
        have hleg0 := allReplies_suffix (pre0 ▸ hleg)
        obtain ⟨s2, mid1, hs2, run⟩ := MBody.evalWith_bind_ok run
        have hs2Post :
            (match nv with
            | scope_backend.NodeView.Sort level =>
              do
              let s3 := alloc.vec.Vec.deref ck.en.params
              let b6 ← term.Universes.level_allowed t3.u level s3
              if b6 = true then Result.ok (Sum.inr (Sum.inl (t3, seen1, todo1)))
              else
                let s4 := alloc.vec.Vec.deref ck.en.params
                let e ← error.undefined_universe ck.en.env t3.u.levels level s4
                Result.ok (Sum.inr (Sum.inr (core.result.Result.Err e)))
            | scope_backend.NodeView.Const i5 empty =>
              if empty = true then Result.ok (Sum.inr (Sum.inl (t3, seen1, todo1)))
              else
                do
                let s3 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref t3
                let ls ← scope_backend.Storage.const_universe_args s3 expr
                let s4 : _root_.Sum (error_ast.Error error.Diagnostic) term.Terms ←
                  parse.query.check_levels_loop0_loop0 ck t s params v v1 t1 t2 v2
                    i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v3 threshold region fps keys closures o2 b4 o3 o4 root t3
                    seen1 todo1 expr expr i5 empty s1 empty ls 0#usize
                match s4 with
                | Sum.inl e => Result.ok (Sum.inr (Sum.inr (core.result.Result.Err e)))
                | Sum.inr t4 => Result.ok (Sum.inr (Sum.inl (t4, seen1, todo1)))
            | scope_backend.NodeView.App a1 b6 => Result.ok (Sum.inl (seen1, todo1, a1, b6))
            | scope_backend.NodeView.Lam a1 b6 => Result.ok (Sum.inl (seen1, todo1, a1, b6))
            | scope_backend.NodeView.Pi a1 b6 => Result.ok (Sum.inl (seen1, todo1, a1, b6))
            | scope_backend.NodeView.Let a1 b6 c =>
              do
              let todo2 ← alloc.vec.Vec.push todo1 a1
              let todo3 ← alloc.vec.Vec.push todo2 b6
              let todo4 ← alloc.vec.Vec.push todo3 c
              Result.ok (Sum.inr (Sum.inl (t3, seen1, todo4)))
            | scope_backend.NodeView.Proj _ _ s3 =>
              do
              let todo2 ← alloc.vec.Vec.push todo1 s3
              Result.ok (Sum.inr (Sum.inl (t3, seen1, todo2)))
            | _ => Result.ok (Sum.inr (Sum.inl (t3, seen1, todo1)))) = .ok s2 ∧
            (∃ pre1, mid0 = pre1 ++ mid1) ∧
            (∀ t4 sn td, s2 = .inr (.inl (t4, sn, td)) → t4 = t3) := by
          cases nv with
          | «Sort» level =>
            dsimp only at hs2 ⊢
            obtain ⟨b6, midA, hall, hs2⟩ := bind_body_ok hs2
            have hallSrc := term.Universes.level_allowed_src hlevels hleg0 hall
            erw [hallSrc]
            simp only [Bind.bind, bind_ok]
            obtain ⟨pA, preA⟩ := body_prefix _ _ hall
            have hlegA := allReplies_suffix (preA ▸ hleg0)
            by_cases hb6 : b6 = true
            · rw [ite_eq_left hb6]
              replace hs2 := (evalWith_dite_pos hb6).symm.trans hs2
              have hret := MBody.evalWith_lift_ok hs2
              cases Result.ok_injective hret.1
              exact ⟨rfl, ⟨pA, by simp [hret.2, preA]⟩, fun _ _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm⟩
            · rw [ite_eq_right hb6]
              replace hs2 := (evalWith_dite_neg hb6).symm.trans hs2
              obtain ⟨e, midB, herr, hs2⟩ := bind_body_ok hs2
              have herrSrc := error.undefined_universe_src hnames hlevels hlegA herr
              erw [herrSrc, bind_ok]
              obtain ⟨pB, preB⟩ := body_prefix _ _ herr
              have hret := MBody.evalWith_lift_ok hs2
              cases Result.ok_injective hret.1
              exact ⟨rfl, ⟨pA ++ pB, by simp [List.append_assoc, hret.2, ← preB, ← preA]⟩,
                fun _ _ _ h => by cases h⟩
          | Const i5 empty =>
            dsimp only at hs2 ⊢
            by_cases hemp : empty = true
            · rw [ite_eq_left hemp]
              replace hs2 := (evalWith_dite_pos hemp).symm.trans hs2
              have hret := MBody.evalWith_lift_ok hs2
              cases Result.ok_injective hret.1
              exact ⟨rfl, ⟨[], by simp [hret.2]⟩, fun _ _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm⟩
            · rw [ite_eq_right hemp]
              replace hs2 := (evalWith_dite_neg hemp).symm.trans hs2
              obtain ⟨s3, hs3, hs2⟩ := bind_lift_ok hs2
              have hs3Eq := checker_deref_storage_eq hs3
              rw [hs3, bind_ok]
              obtain ⟨ls, midA, hls, hs2⟩ := bind_body_ok hs2
              have hlsSrc := scope_backend.Storage.const_universe_args_src (hs3Eq ▸ hstore.packed)
                (hs3Eq ▸ hstore.level_args) hleg0 hls
              rw [hlsSrc, bind_ok]
              obtain ⟨pA, preA⟩ := body_prefix _ _ hls
              have hlegA := allReplies_suffix (preA ▸ hleg0)
              obtain ⟨s4, midB, hlp, hs2⟩ := bind_body_ok hs2
              obtain ⟨hlpSrc, hlpEq⟩ := parse_query_check_levels_loop0_loop0_src hnames hlevels hlegA hlp
              rw [hlpSrc, bind_ok]
              obtain ⟨pB, preB⟩ := body_prefix _ _ hlp
              cases s4 with
              | inl e =>
                have hret := MBody.evalWith_lift_ok hs2
                cases Result.ok_injective hret.1
                exact ⟨rfl, ⟨pA ++ pB, by simp [List.append_assoc, hret.2, ← preB, ← preA]⟩,
                  fun _ _ _ h => by cases h⟩
              | inr t4 =>
                have ht4 := hlpEq t4 rfl
                have hret := MBody.evalWith_lift_ok hs2
                cases Result.ok_injective hret.1
                exact ⟨rfl, ⟨pA ++ pB, by simp [List.append_assoc, hret.2, ← preB, ← preA]⟩,
                  fun _ _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm.trans ht4⟩
          | App a1 b6 | Lam a1 b6 | Pi a1 b6 =>
            dsimp only at hs2 ⊢
            have hret := MBody.evalWith_lift_ok hs2
            cases Result.ok_injective hret.1
            exact ⟨rfl, ⟨[], by simp [hret.2]⟩, fun _ _ _ h => by cases h⟩
          | Let a1 b6 c =>
            dsimp only at hs2 ⊢
            have hret := MBody.evalWith_lift_ok hs2
            obtain ⟨td2, h2, hs2'⟩ := bind_eq_ok hret.1
            obtain ⟨td3, h3, hs2'⟩ := bind_eq_ok hs2'
            obtain ⟨td4, h4, hs2'⟩ := bind_eq_ok hs2'
            cases Result.ok_injective hs2'
            rw [h2, bind_ok, h3, bind_ok, h4, bind_ok]
            exact ⟨rfl, ⟨[], by simp [hret.2]⟩, fun _ _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm⟩
          | Proj _ _ s3 =>
            dsimp only at hs2 ⊢
            have hret := MBody.evalWith_lift_ok hs2
            obtain ⟨td2, h2, hs2'⟩ := bind_eq_ok hret.1
            cases Result.ok_injective hs2'
            rw [h2, bind_ok]
            exact ⟨rfl, ⟨[], by simp [hret.2]⟩, fun _ _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm⟩
          | Bound _ | Free _ | Nat | Str =>
            dsimp only at hs2 ⊢
            have hret := MBody.evalWith_lift_ok hs2
            cases Result.ok_injective hret.1
            exact ⟨rfl, ⟨[], by simp [hret.2]⟩, fun _ _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm⟩
        obtain ⟨hs2Src, ⟨pre1, hcut1⟩, hs2Eq⟩ := hs2Post
        rw [hs1] at hs2Src
        erw [hs2Src, bind_ok]
        have hleg1 := allReplies_suffix (hcut1 ▸ hleg0)
        obtain ⟨s3, mid2, hs3, run⟩ := MBody.evalWith_bind_ok run
        have hs3Post :
            (match s2 with
            | Sum.inl t4 =>
              do
              let (seen2, todo2, a1, b6) := t4
              let todo3 ← alloc.vec.Vec.push todo2 a1
              let todo4 ← alloc.vec.Vec.push todo3 b6
              Result.ok (Sum.inl (t3, seen2, todo4))
            | Sum.inr s4 => Result.ok s4) = .ok s3 ∧
            mid2 = mid1 ∧
            (∀ t5 sn td, s3 = .inl (t5, sn, td) → t5 = t3) := by
          cases s2 with
          | inl t4 =>
            obtain ⟨seen2, todo2, a1, b6⟩ := t4
            dsimp only at hs3 ⊢
            have hret := MBody.evalWith_lift_ok hs3
            obtain ⟨td3, h3, hs3'⟩ := bind_eq_ok hret.1
            obtain ⟨td4, h4, hs3'⟩ := bind_eq_ok hs3'
            cases Result.ok_injective hs3'
            refine ⟨?_, hret.2, fun _ _ _ h => (Prod.mk.inj (Sum.inl.inj h)).1.symm⟩
            simp only [h3, h4, Bind.bind, bind_ok]
          | inr s4 =>
            dsimp only at hs3 ⊢
            have hret := MBody.evalWith_lift_ok hs3
            cases Result.ok_injective hret.1
            exact ⟨rfl, hret.2, fun t5 sn td h => hs2Eq t5 sn td (by rw [h])⟩
        obtain ⟨hs3Src, hmidEq, hs3Eq⟩ := hs3Post
        subst mid2
        erw [hs3Src, bind_ok]
        cases s3 with
        | inl t4 =>
          obtain ⟨t5, seen2, todo2⟩ := t4
          have ht5 := hs3Eq t5 seen2 todo2 rfl
          subst t5
          exact ih () _ mid1 res rest (MBody.evalWith_call_ok run) hnames hstore hlevels hleg1
        | inr r =>
          have hret := MBody.evalWith_lift_ok run
          cases Result.ok_injective hret.1
          rfl
      · rw [ite_eq_right hb5]
        replace run := (evalWith_dite_neg hb5).symm.trans run
        exact ih () _ qc res rest (MBody.evalWith_call_ok run) hnames hstore hlevels hleg

/-- `parse.query.check_levels` agrees with its source body under the name, term-store, and level-arena invariants. -/
theorem parse_query_check_levels_src
    {own : Option InputId} {q rest : Cursor pureSignature}
    {ck : check.Checker} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnames : ArenaWF ck.en.env.names) (hstore : TermStoreWF ck.en.t.scope) (hlevels : ArenaWF ck.en.t.u.levels)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.query.check_levels ck root).eval
      (Twin.Body.Kernel.parse.query.check_levels ck root).entry q = .ok (r, rest)) :
    parse.query.check_levels ck root = .ok r := by
  rw [Twin.Body.Kernel.parse.query.check_levels.eq_body] at hrun
  unfold parse.query.check_levels
  obtain ⟨seen, hseen, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨y, hy, hrun⟩ := body_bind_lift_ok hrun
  rw [hseen, bind_ok, hy, bind_ok]
  exact parse_query_check_levels_loop0_src hnames hstore hlevels hleg hrun

/-! ### 2. Unconditional physical, backing, packing, and readback frames for `parse.query.answer` -/

private theorem packingKeep_of_readbackPost {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} (h : ReadbackPostIn true rows G Δ en en' G') :
    PackingKeep en.t en'.t :=
  let fk := h.grow.2.2.2.1
  let lk := h.grow.2.2.2.2.1
  ⟨congrArg storage.Base.flat fk.packed.1,
   congrArg storage.Base.flat fk.extra.1,
   congrArg storage.Base.flat fk.level_args.1,
   congrArg storage.Base.flat fk.wide_masks.1,
   congrArg storage.Base.flat fk.nats.1,
   congrArg storage.Base.flat fk.strs.1,
   congrArg (fun a => a.base.flat) fk.freeBounds,
   congrArg storage.Base.flat lk.1,
   fun hA => h.map hA⟩

private theorem packingKeep_of_storageGrowth {t t' : term.Terms}
    (hg : StorageGrowth t.scope t'.scope) (hu : t'.u = t.u) : PackingKeep t t' :=
  ⟨congrArg storage.Base.flat hg.packed.base,
   congrArg storage.Base.flat hg.extra.base,
   congrArg storage.Base.flat hg.level_args.base,
   congrArg storage.Base.flat hg.wide_masks.base,
   congrArg storage.Base.flat hg.nats.base,
   congrArg storage.Base.flat hg.strs.base,
   congrArg (fun a => a.base.flat) hg.freeBounds,
   by rw [hu],
   fun _ => by rw [hu]⟩

local macro "strs_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  simp_all only))

local macro "range_strs_call " run:ident ih:ident " as "
    id:ident state:ident cache:ident keep:ident : tactic => `(tactic| (
  obtain ⟨⟨$id, $state, $cache⟩, step, $run⟩ := bind_eq_ok $run
  have $keep := $ih _ _ _ _ _ step
))

local macro "range_strs_finish " run:ident before:term : tactic => `(tactic| (
  obtain ⟨⟨result, next⟩, make, $run⟩ := bind_eq_ok $run
  have keep := terms_node_strs_eq (fun str impossible => by cases impossible) make
  obtain ⟨cacheUpdate, -, $run⟩ := bind_eq_ok $run
  cases Result.ok_injective $run
  exact keep.trans $before
))

private theorem terms_abstract_range_go_strs (bounds : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32)
      (cache : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : U32 × term.Terms × std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      term.Terms.abstract_range.go t e bounds depth cache = .ok out →
      out.2.1.scope.strs = t.scope.strs := by
  obtain ⟨lo, hi⟩ := bounds
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache result run
  obtain ⟨store, deref, run⟩ := bind_eq_ok run
  obtain ⟨free, readFree, run⟩ := bind_eq_ok run
  by_cases outside : free ≤ lo
  · rw [ite_eq_left outside] at run
    cases Result.ok_injective run
    rfl
  · rw [ite_eq_right outside] at run
    obtain ⟨found, lookup, run⟩ := bind_eq_ok run
    cases found with
    | some index =>
      cases Result.ok_injective run
      rfl
    | none =>
      obtain ⟨store, deref, run⟩ := bind_eq_ok run
      obtain ⟨view, read, run⟩ := bind_eq_ok run
      cases view <;> dsimp only at run
      case Free index =>
        by_cases inside : index ≤ hi
        · rw [ite_eq_left inside] at run
          obtain ⟨offset, sub, run⟩ := bind_eq_ok run
          obtain ⟨sum, add, run⟩ := bind_eq_ok run
          obtain ⟨bound, expect, run⟩ := bind_eq_ok run
          range_strs_finish run rfl
        · rw [ite_eq_right inside] at run
          cases Result.ok_injective run
          rfl
      case App lhs rhs =>
        range_strs_call run ih as left afterLeft leftCache leftKept
        range_strs_call run ih as right afterRight rightCache rightKept
        range_strs_finish run (rightKept.trans leftKept)
      case Lam ty body =>
        range_strs_call run ih as domain afterDomain domainCache domainKept
        obtain ⟨succ, nextDepth, run⟩ := bind_eq_ok run
        obtain ⟨depth, expect, run⟩ := bind_eq_ok run
        range_strs_call run ih as codomain afterBody bodyCache bodyKept
        range_strs_finish run (bodyKept.trans domainKept)
      case Pi ty body =>
        range_strs_call run ih as domain afterDomain domainCache domainKept
        obtain ⟨succ, nextDepth, run⟩ := bind_eq_ok run
        obtain ⟨depth, expect, run⟩ := bind_eq_ok run
        range_strs_call run ih as codomain afterBody bodyCache bodyKept
        range_strs_finish run (bodyKept.trans domainKept)
      case Let ty value body =>
        range_strs_call run ih as domain afterDomain domainCache domainKept
        range_strs_call run ih as val afterValue valueCache valueKept
        obtain ⟨succ, nextDepth, run⟩ := bind_eq_ok run
        obtain ⟨depth, expect, run⟩ := bind_eq_ok run
        range_strs_call run ih as rebuilt afterBody bodyCache bodyKept
        range_strs_finish run (bodyKept.trans (valueKept.trans domainKept))
      case Proj fieldName index subject =>
        range_strs_call run ih as rebuilt afterSubject subjectCache subjectKept
        range_strs_finish run subjectKept
      all_goals
        cases Result.ok_injective run
        rfl

private theorem terms_abstract_range_strs_eq {t t' : term.Terms} {e lo hi r : U32}
    (h : term.Terms.abstract_range t e lo hi = .ok (r, t')) :
    t'.scope.strs = t.scope.strs := by
  unfold term.Terms.abstract_range at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, hgo, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact terms_abstract_range_go_strs _ _ _ _ _ _ hgo

private theorem save_abstract_strs_eq {s s' : scope_backend.Storage} {e target depth v : U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth v = .ok s') :
    s'.strs = s.strs := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at h
  wind_using h []
  strs_return h

private def closeStageStorage
    (stage : (scope_backend.Storage × scope_store.Shape) ⊕ (Option U32 × scope_backend.Storage)) :
    scope_backend.Storage :=
  match stage with
  | .inl rebuilt => rebuilt.1
  | .inr finished => finished.2

local macro "close_strs_call " choose:ident ih:ident " as "
    found:ident store:ident keep:ident : tactic => `(tactic| (
  obtain ⟨⟨$found, $store⟩, step, $choose⟩ := bind_eq_ok $choose
  have $keep := $ih _ _ _ _ step
))

local macro "close_stage_return " run:ident keep:term : tactic => `(tactic| (
  cases Result.ok_injective $run:ident
  exact $keep
))

private theorem scope_close_strs_eq (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = .ok out →
      out.2.strs = s.strs := by
  partial_induct verified_scope_engine.close_atom
  intro go ih s e depth out run
  obtain ⟨mayContain, inspect, run⟩ := bind_eq_ok run
  cases mayContain with
  | false => close_stage_return run rfl
  | true =>
    obtain ⟨cached, lookup, run⟩ := bind_eq_ok run
    cases cached with
    | some index => close_stage_return run rfl
    | none =>
      obtain ⟨shape, read, run⟩ := bind_eq_ok run
      obtain ⟨stage, choose, finish⟩ := bind_eq_ok run
      have walked : (closeStageStorage stage).strs = s.strs := by
        cases shape <;> dsimp only at choose
        case Bound index => close_stage_return choose rfl
        case Rigid atom =>
          split at choose <;> close_stage_return choose rfl
        case App lhs rhs =>
          close_strs_call choose ih as left afterLeft leftKept
          cases left with
          | none => close_stage_return choose leftKept
          | some f =>
            close_strs_call choose ih as right afterRight rightKept
            cases right <;> close_stage_return choose (rightKept.trans leftKept)
        case Bind kind ty body =>
          obtain ⟨nextDepth, inc, choose⟩ := bind_eq_ok choose
          cases nextDepth with
          | none => close_stage_return choose rfl
          | some deeper =>
            close_strs_call choose ih as domain afterDomain domainKept
            cases domain with
            | none => close_stage_return choose domainKept
            | some a =>
              close_strs_call choose ih as codomain afterBody bodyKept
              cases codomain <;> close_stage_return choose (bodyKept.trans domainKept)
        case Let ty value body =>
          obtain ⟨nextDepth, inc, choose⟩ := bind_eq_ok choose
          cases nextDepth with
          | none => close_stage_return choose rfl
          | some deeper =>
            close_strs_call choose ih as domain afterDomain domainKept
            cases domain with
            | none => close_stage_return choose domainKept
            | some a =>
              close_strs_call choose ih as val afterValue valueKept
              cases val with
              | none => close_stage_return choose (valueKept.trans domainKept)
              | some v =>
                close_strs_call choose ih as closed afterBody bodyKept
                cases closed <;> close_stage_return choose (bodyKept.trans (valueKept.trans domainKept))
        case Proj fieldName index subject =>
          close_strs_call choose ih as closed afterSubject subjectKept
          cases closed <;> close_stage_return choose subjectKept
      clear run choose
      cases stage with
      | inr stopped => close_stage_return finish walked
      | inl selected =>
        obtain ⟨state, rebuilt⟩ := selected
        obtain ⟨⟨written, next⟩, write, finish⟩ := bind_eq_ok finish
        have writeKept := storageIntern_strs write
        cases written with
        | none => close_stage_return finish (writeKept.trans walked)
        | some index =>
          obtain ⟨afterSave, save, finish⟩ := bind_eq_ok finish
          close_stage_return finish ((save_abstract_strs_eq save).trans (writeKept.trans walked))

private theorem terms_abstract_free_strs_eq {t t' : term.Terms} {e var depth r : U32}
    (h : term.Terms.abstract_free t e var depth = .ok (r, t')) :
    t'.scope.strs = t.scope.strs := by
  unfold term.Terms.abstract_free at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; rfl
  · unfold term.scope_adapter.close scope_backend.Storage.close at h
    obtain ⟨⟨idx, t1⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, sc⟩, hcl, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (scope_close_strs_eq idx t1.scope e depth _ hcl).trans
      (terms_node_strs_eq (fun _ heq => by cases heq) hn)

private theorem checker_bind_loop0_packing_strs {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {o4 : Option inductive.Gadgets} {lambda : Bool}
    {first last first1 last1 lo : U32} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 o4 body lambda first last first1 last1 lo = Result.ok out →
      PackingKeep t out.1 ∧ out.1.scope.strs = t.scope.strs ∧ out.1.u = t.u := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact ⟨PackingKeep.refl _, rfl, rfl⟩
  | some idx =>
    obtain ⟨locals, read, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at read
    cases Result.ok_injective read
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1', ty'⟩, openDomain, h⟩ := bind_eq_ok h
    have hDom : PackingKeep t t1' ∧ t1'.scope.strs = t.scope.strs ∧ t1'.u = t.u := by
      split at openDomain
      · obtain ⟨⟨_, terms⟩, habs, openDomain⟩ := bind_eq_ok openDomain
        cases Result.ok_injective openDomain
        exact ⟨packingKeep_of_storageGrowth (terms_abstract_range_growth habs) (abstract_range_scope habs).u,
          terms_abstract_range_strs_eq habs, (abstract_range_scope habs).u⟩
      · cases Result.ok_injective openDomain
        exact ⟨PackingKeep.refl _, rfl, rfl⟩
    obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
    obtain ⟨⟨e2, t2'⟩, hn, h⟩ := bind_eq_ok h
    have hneStr : ∀ str, nd ≠ .Str str := by
      cases val <;> split at hnd <;> (cases Result.ok_injective hnd; intro _ heq; cases heq)
    have hp2 : PackingKeep t1' t2' :=
      packingKeep_of_storageGrowth (term_node_arena_growth hn).scope (terms_node_backing hn).1
    obtain ⟨hp3, hs3, hu3⟩ := ih h
    exact ⟨(hDom.1.trans hp2).trans hp3,
      hs3.trans ((terms_node_strs_eq hneStr hn).trans hDom.2.1),
      hu3.trans ((terms_node_backing hn).1.trans hDom.2.2)⟩

private theorem checker_bind_loop1_packing_strs {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {lambda : Bool} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 body lambda = Result.ok out →
      PackingKeep t out.1 ∧ out.1.scope.strs = t.scope.strs ∧ out.1.u = t.u := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact ⟨PackingKeep.refl _, rfl, rfl⟩
  | some _ =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨nv, _, h⟩ := bind_eq_ok h
    cases nv with
    | Free idx =>
      obtain ⟨⟨abs, t1'⟩, habs, h⟩ := bind_eq_ok h
      have habs' : term.Terms.abstract_free t body idx 0#u32 = .ok (abs, t1') := habs
      simp only [nbe.Engine.impl.locals, lift, bind_ok] at h
      obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
      obtain ⟨⟨e2, t2'⟩, hn, h⟩ := bind_eq_ok h
      have hneStr : ∀ str, nd ≠ .Str str := by
        cases val <;> split at hnd <;> (cases Result.ok_injective hnd; intro _ heq; cases heq)
      have hu1 : t1'.u = t.u := by
        unfold term.Terms.abstract_free at habs'
        obtain ⟨_, _, habs'⟩ := bind_eq_ok habs'
        obtain ⟨_, _, habs'⟩ := bind_eq_ok habs'
        split at habs'
        · cases Result.ok_injective habs'; rfl
        · unfold term.scope_adapter.close scope_backend.Storage.close at habs'
          obtain ⟨⟨_, ta⟩, hna, habs'⟩ := bind_eq_ok habs'
          obtain ⟨⟨_, _⟩, _, habs'⟩ := bind_eq_ok habs'
          obtain ⟨_, _, habs'⟩ := bind_eq_ok habs'
          cases Result.ok_injective habs'
          exact (terms_node_backing hna).1
      have hp1 : PackingKeep t t1' := packingKeep_of_storageGrowth (terms_abstract_free_growth habs') hu1
      have hp2 : PackingKeep t1' t2' :=
        packingKeep_of_storageGrowth (term_node_arena_growth hn).scope (terms_node_backing hn).1
      obtain ⟨hp3, hs3, hu3⟩ := ih h
      exact ⟨(hp1.trans hp2).trans hp3,
        hs3.trans ((terms_node_strs_eq hneStr hn).trans (terms_abstract_free_strs_eq habs')),
        hu3.trans ((terms_node_backing hn).1.trans hu1)⟩
    | _ => simp at h

private theorem checker_bind_extra {ck ck' : check.Checker} {vars : Slice U32} {body res : U32} {lam : Bool}
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) :
    TermsBackingKept ck.en.t ck'.en.t ∧ Layered.Session.MapKeep ck.en.t ck'.en.t ∧
      PackingKeep ck.en.t ck'.en.t ∧ ck'.en.t.scope.strs = ck.en.t.scope.strs ∧
      ck'.en = { ck.en with t := ck'.en.t } := by
  have hback := checker_bind_backing h
  have hscope := checker_bind_scopeOnly h
  have hmap : Layered.Session.MapKeep ck.en.t ck'.en.t := by
    unfold Layered.Session.MapKeep; rw [hscope.u]
  obtain ⟨t', hckEq, _⟩ := checker_bind_scope h
  have henEq : ck'.en = { ck.en with t := ck'.en.t } := by rw [hckEq]
  suffices PackingKeep ck.en.t ck'.en.t ∧ ck'.en.t.scope.strs = ck.en.t.scope.strs by
    exact ⟨hback, hmap, this.1, this.2, henEq⟩
  unfold check.Checker.bind at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inl _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, _⟩, hloop1, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hpk, hst, _⟩ := checker_bind_loop1_packing_strs hloop1
    exact ⟨hpk, hst⟩
  | inr p =>
    obtain rfl : p = (res, ck') := Result.ok_injective h
    cases o with
    | none => cases Result.ok_injective hs
    | some first =>
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      cases s1 with
      | inl _ => cases Result.ok_injective hs
      | inr p1 =>
        obtain rfl : p1 = (res, ck') := Sum.inr.inj (Result.ok_injective hs)
        cases o1 with
        | none => cases Result.ok_injective hs1
        | some last =>
          obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
          cases b with
          | false => cases Result.ok_injective hs1
          | true =>
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨_, ta⟩, habs, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨t1, _⟩, hloop0, hs1⟩ := bind_eq_ok hs1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
            obtain ⟨hpk2, hst2, _⟩ := checker_bind_loop0_packing_strs hloop0
            exact ⟨(packingKeep_of_storageGrowth (terms_abstract_range_growth habs)
              (abstract_range_scope habs).u).trans hpk2,
              hst2.trans (terms_abstract_range_strs_eq habs)⟩

private theorem checker_local_extra {ck ck' : check.Checker} {ty e : U32} {val binder : Option U32}
    (h : check.Checker.local ck ty val binder = .ok (e, ck')) :
    TermsBackingKept ck.en.t ck'.en.t ∧ Layered.Session.MapKeep ck.en.t ck'.en.t ∧
      PackingKeep ck.en.t ck'.en.t ∧ ck'.en.t.scope.strs = ck.en.t.scope.strs ∧
      ck'.en.env = ck.en.env ∧ ck'.en.context = ck.en.context ∧ ck'.en.known = ck.en.known ∧
      ck'.en.s.verdict_known = ck.en.s.verdict_known ∧ ck'.en.s.native = ck.en.s.native := by
  have hback := queryCheckerLocalBacking h
  unfold check.Checker.local at h
  obtain ⟨⟨idx, en1⟩, hpl, h⟩ := bind_eq_ok h
  unfold nbe.Engine.push_local at hpl
  obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
  obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
  obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpl)
  cases binder with
  | none =>
    obtain ⟨⟨_, t1⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hu := (terms_node_backing hn).1
    exact ⟨hback, by unfold Layered.Session.MapKeep; rw [hu],
      packingKeep_of_storageGrowth (term_node_arena_growth hn).scope hu,
      terms_node_strs_eq (fun _ heq => by cases heq) hn, rfl, rfl, rfl, rfl, rfl⟩
  | some _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, t1⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hu := (terms_node_backing hn).1
    exact ⟨hback, by unfold Layered.Session.MapKeep; rw [hu],
      packingKeep_of_storageGrowth (term_node_arena_growth hn).scope hu,
      terms_node_strs_eq (fun _ heq => by cases heq) hn, rfl, rfl, rfl, rfl, rfl⟩

private theorem parse_query_open_extra {ck ck' : check.Checker} {args : Slice U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (h : parse.query.open ck args n = .ok (r, ck')) :
    TermsBackingKept ck.en.t ck'.en.t ∧ Layered.Session.MapKeep ck.en.t ck'.en.t ∧
      PackingKeep ck.en.t ck'.en.t ∧ ck'.en.t.scope.strs = ck.en.t.scope.strs ∧
      ck'.en.env = ck.en.env ∧ ck'.en.context = ck.en.context ∧ ck'.en.known = ck.en.known ∧
      ck'.en.s.verdict_known = ck.en.s.verdict_known ∧ ck'.en.s.native = ck.en.s.native := by
  let P (a b : nbe.Engine) : Prop :=
    TermsBackingKept a.t b.t ∧ Layered.Session.MapKeep a.t b.t ∧
      PackingKeep a.t b.t ∧ b.t.scope.strs = a.t.scope.strs ∧
      b.env = a.env ∧ b.context = a.context ∧ b.known = a.known ∧
      b.s.verdict_known = a.s.verdict_known ∧ b.s.native = a.s.native
  have Prefl : ∀ a, P a a := fun a =>
    ⟨by simp [TermsBackingKept], .refl _, .refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have Ptrans : ∀ {a b c}, P a b → P b c → P a c := fun h1 h2 =>
    ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
     h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
     h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
     h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2⟩
  have Psubst : ∀ {en : nbe.Engine} {e r : U32} {vs : Slice U32} {t' : term.Terms},
      term.Terms.subst_many en.t e vs = .ok (r, t') → P en { en with t := t' } := by
    intro en e r vs t' hsub
    obtain ⟨hstrs, hu⟩ := terms_subst_many_strs_u_eq hsub
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, _⟩ := terms_subst_many_bases hsub
    exact ⟨terms_subst_many_backing hsub, by unfold Layered.Session.MapKeep; rw [hu],
      ⟨congrArg storage.Base.flat b1, congrArg storage.Base.flat b2, congrArg storage.Base.flat b3,
       congrArg storage.Base.flat b4, congrArg storage.Base.flat b5, congrArg storage.Base.flat b6,
       congrArg storage.Base.flat b7, by rw [hu], fun _ => by rw [hu]⟩,
      hstrs, rfl, rfl, rfl, rfl, rfl⟩
  have inner (n q : Usize) :
      ∀ (c : check.Checker) (ls : alloc.vec.Vec U32) (e : U32) (i : Usize) (out),
        parse.query.open_loop0_loop0 c n ls q e i = .ok out →
        match out with
        | .inl (_, c') => P c.en c'.en
        | .inr (c', _, _) => P c.en c'.en := by
    partial_induct parse.query.open_loop0_loop0
    intro loop ih c ls e i out h
    by_cases inRange : i < n
    · simp only [inRange, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨nv, _, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have hStep : match s1 with
          | .inl (c1, _, _) => P c.en c1.en
          | .inr (_, c1) => P c.en c1.en := by
        cases nv with
        | Lam ty b =>
          by_cases first : q = 0#usize
          · simp only [first, ↓reduceIte] at hs1
            peel hs1 as ⟨sub, hsub⟩
            obtain ⟨_, t1⟩ := sub
            peel hs1 as ⟨loc, hloc⟩
            obtain ⟨_, c1'⟩ := loc
            peel hs1 as ⟨vars, hpush⟩
            cases Result.ok_injective hs1
            exact Ptrans (Psubst hsub) (checker_local_extra hloc)
          · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at hs1
            cases Result.ok_injective hs1
            exact Prefl _
        | Let ty v b =>
          by_cases first : q = 0#usize
          · simp only [first, ↓reduceIte] at hs1
            peel hs1 as ⟨sub1, hsub1⟩
            obtain ⟨_, t1⟩ := sub1
            peel hs1 as ⟨sub2, hsub2⟩
            obtain ⟨_, t2⟩ := sub2
            peel hs1 as ⟨loc, hloc⟩
            obtain ⟨_, c1'⟩ := loc
            peel hs1 as ⟨vars, hpush⟩
            cases Result.ok_injective hs1
            exact Ptrans (Ptrans (Psubst hsub1) (Psubst (en := { c.en with t := t1 }) hsub2))
              (checker_local_extra hloc)
          · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at hs1
            cases Result.ok_injective hs1
            exact Prefl _
        | Bound _ | Free _ | «Sort» _ | Const _ _ | App _ _ | Pi _ _ | Nat | Str | Proj _ _ _ =>
          iterate 6 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          exact Prefl _
      cases s1 with
      | inl st =>
        obtain ⟨c1, ls1, b1⟩ := st
        obtain ⟨i1, _, h⟩ := bind_eq_ok h
        have hrec := ih c1 ls1 b1 i1 out h
        cases out with
        | inl p => exact Ptrans hStep hrec
        | inr p => exact Ptrans hStep hrec
      | inr p =>
        cases Result.ok_injective h
        exact hStep
    · simp only [inRange, ↓reduceIte] at h
      cases Result.ok_injective h
      exact Prefl _
  have outer (n : Usize) :
      ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (c : check.Checker)
        (ls bs : alloc.vec.Vec U32) (out),
        parse.query.open_loop0 it c n ls bs = .ok out → P c.en out.2.en := by
    partial_induct parse.query.open_loop0
    intro loop ih it c ls bs out h
    obtain ⟨⟨next, it'⟩, _, h⟩ := bind_eq_ok h
    cases next with
    | none =>
      cases Result.ok_injective h
      exact Prefl _
    | some p =>
      obtain ⟨q, id⟩ := p
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨step, hstep, h⟩ := bind_eq_ok h
      have hin := inner n q c ls id 0#usize step hstep
      cases step with
      | inl err =>
        cases Result.ok_injective h
        exact hin
      | inr st =>
        obtain ⟨c1, ls1, b1⟩ := st
        obtain ⟨⟨_, t1⟩, hsub, h⟩ := bind_eq_ok h
        obtain ⟨bs1, _, h⟩ := bind_eq_ok h
        exact Ptrans (Ptrans hin (Psubst hsub)) (ih it' { c1 with en := { c1.en with t := t1 } } ls1 bs1 out h)
  unfold parse.query.open at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact outer n _ ck _ _ _ h

private theorem weak_head_whnf_backing {o : Option InputId} {q rest : Cursor pureSignature}
    {key : BackingKey.TermsBackingKey} {en en' : nbe.Engine} {v : nbe.V}
    {result : core.result.Result nbe.V nbe.Fail}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Twin.Body.Kernel.nbe.Engine.whnf en v).entry q = .ok ((result, en'), rest))
    (kept : BackingKey.TermsFit key en.t) : BackingKey.TermsFit key en'.t := by
  rw [Twin.Body.Kernel.nbe.Engine.whnf.eq_body] at run
  have fit : True ∧ BackingKey.TermsFit key en'.t :=
    (BackingKey.scopeBackingFrame o run).2 legal key ⟨kept, trivial⟩
  exact fit.2

private theorem verdict_attach_keeps_engine
    {first : Body pureSignature (error_ast.Error error.Diagnostic)}
    {en en' : nbe.Engine} {q rest : Cursor pureSignature}
    {result : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (run : let body := first.bind fun err => Body.lift (.ok (.Err err, en))
      body.eval body.entry q = .ok ((result, en'), rest)) : en = en' := by
  obtain ⟨err, mid, attach, finish⟩ := body_bind_ok run
  exact (Prod.mk.inj (Result.ok_injective (body_lift_ok finish).1)).2

private theorem weak_head_verdict_backing {o : Option InputId} {q rest : Cursor pureSignature}
    {key : BackingKey.TermsBackingKey} {en en' : nbe.Engine}
    {value : core.result.Result nbe.V nbe.Fail}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body :=
        Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0 en value
      body.eval body.entry q = .ok ((out, en'), rest))
    (kept : BackingKey.TermsFit key en.t) : BackingKey.TermsFit key en'.t := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body] at run
  cases value with
  | Ok val =>
    exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2 ▸ kept
  | Err err =>
    obtain ⟨⟨failure, stopped⟩, take, run⟩ := body_bind_lift_ok run
    have stoppedFit : BackingKey.TermsFit key stopped.t := (nbe.Engine.take_failure.terms_kept _ _ take).2.symm ▸ kept
    obtain ⟨wanted, -, run⟩ := body_bind_lift_ok run
    cases wanted with
    | some token =>
      obtain ⟨diagnostic, -, finish⟩ := bind_eq_ok (body_lift_ok run).1
      exact (Prod.mk.inj (Result.ok_injective finish)).2 ▸ stoppedFit
    | none =>
      obtain ⟨⟨diagnostic, next⟩, mid, exceptionRun, run⟩ := body_bind_ok run
      have exceptionFit := (BackingKey.Leap.Host.Twin.Body.Kernel.nbe.diagnostic.exception.backing_body_frame
        o key stopped failure q mid (diagnostic, next) legal exceptionRun stoppedFit).2
      obtain ⟨⟨context, attach⟩, -, run⟩ := body_bind_lift_ok run
      cases context with
      | none => exact verdict_attach_keeps_engine run ▸ exceptionFit
      | some found =>
        obtain ⟨ctx, -, run⟩ := body_bind_lift_ok run
        exact verdict_attach_keeps_engine run ▸ exceptionFit

private theorem weak_head_backingP {o : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.weak_head en v).eval
      (Twin.Body.Kernel.nbe.Engine.weak_head en v).entry q = .ok ((r, en'), rest)) :
    TermsBackingKept en.t en'.t ∧ Layered.Session.MapKeep en.t en'.t := by
  rw [Twin.Body.Kernel.nbe.Engine.weak_head.eq_body] at run
  obtain ⟨⟨value, next⟩, mid, front, back⟩ := body_bind_ok run
  have frontFit := weak_head_whnf_backing legal front (BackingKey.TermsFit.self en.t)
  obtain ⟨used, pre⟩ := body_prefix _ _ front
  have midLegal := allReplies_suffix (pre ▸ legal)
  exact BackingKey.TermsFit.to_kept_map (weak_head_verdict_backing midLegal back frontFit)

private theorem workerReduce_stepP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en)
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hflat : LevelMapBaseOK ck.en.t) (he : e.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.reduce ck e).eval
      (Twin.Body.Kernel.check.Checker.reduce ck e).entry q = .ok ((r, ck'), rest)) :
    EnginePhysOK rows ck'.en ∧ EvalTransferWF ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
      ck'.en.t.scope.strs = ck.en.t.scope.strs ∧
      TermsBackingKept ck.en.t ck'.en.t ∧ Layered.Session.MapKeep ck.en.t ck'.en.t ∧
      PackingKeep ck.en.t ck'.en.t ∧
      (∃ G', ReadbackPostIn true rows G Δ ck.en ck'.en G') ∧
      (∀ w, r = .Ok w → w.val < termLen ck'.en.t.scope) := by
  have hExc : WorkerExceptionReadback o rows := workerException_frameP workerDiagnosticExpr_frameP
  rw [Twin.Body.Kernel.check.Checker.reduce.eq_body] at run
  obtain ⟨b, mid0, iwRun, run⟩ := body_bind_ok run
  obtain ⟨_, cut0⟩ := body_prefix _ _ iwRun
  have legal0 := allReplies_suffix (cut0 ▸ legal)
  by_cases hb : b = true
  · replace run := (body_dite_pos hb).symm.trans run
    obtain ⟨fin, _⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨hp, hwf, TermsPrefix.refl _, rfl, by simp [TermsBackingKept], .refl _, .refl _,
      ⟨G, ReadbackPostIn.refl hinv (ho.toIn true)⟩, fun w hw => by cases hw; exact he⟩
  · replace run := (body_dite_neg hb).symm.trans run
    obtain ⟨⟨r0, en1⟩, mid1, hev, run⟩ := body_bind_ok run
    obtain ⟨hp1, legal1⟩ := workerEvalTerm_physP (rows := rows) hwf hp.terms legal0 hev
    obtain ⟨G1, rb1, val1⟩ := workerEval_readbackP hExc hinv ho hflat legal0 hev
    have hbk1 := BackingKey.TermsFit.to_kept_map
      (BackingKey.Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_term.backing_body_frame
        o (BackingKey.termsBackingKey ck.en.t) ck.en e mid0 mid1 (r0, en1) legal0 hev
        (BackingKey.TermsFit.self ck.en.t)).2
    have hPhys1 : EnginePhysOK rows en1 := ⟨hp1.1.1.1.1, hp1.1.1.1.2.2.2.2 hp.names⟩
    have hWf1 : EvalTransferWF en1 := hp1.1.1.2.2.1
    have hFlat1 : LevelMapBaseOK en1.t := hflat.of_mapKeep hbk1.2
    cases r0 with
    | Err _ =>
      obtain ⟨fin, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨hPhys1, hWf1, hp1.1.1.1.2.1, hp1.1.2, hbk1.1, hbk1.2, packingKeep_of_readbackPost rb1,
        ⟨G1, rb1⟩, fun _ h => by cases h⟩
    | Ok v0 =>
      obtain ⟨⟨r1, en2⟩, mid2, hwh, run⟩ := body_bind_ok run
      obtain ⟨hp2, legal2⟩ := workerWeakHead_physP (rows := rows) hWf1 hPhys1.terms legal1 hwh
      obtain ⟨G2, rb2, val2⟩ := workerWeakHead_readbackP rb1.inv rb1.outer.toOuter hFlat1
        (val1 v0 rfl) legal1 hwh
      have hbk2 := weak_head_backingP legal1 hwh
      have hPhys2 : EnginePhysOK rows en2 := ⟨hp2.1.1.1.1, hp2.1.1.1.2.2.2.2 hPhys1.names⟩
      have hWf2 : EvalTransferWF en2 := hp2.1.1.2.2.1
      have hFlat2 : LevelMapBaseOK en2.t := hFlat1.of_mapKeep hbk2.2
      cases r1 with
      | Err _ =>
        obtain ⟨fin, _⟩ := body_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨hPhys2, hWf2, hp1.1.1.1.2.1.trans hp2.1.1.1.2.1, hp2.1.2.trans hp1.1.2,
          hbk1.1.trans hbk2.1, hbk1.2.trans hbk2.2,
          (packingKeep_of_readbackPost rb1).trans (packingKeep_of_readbackPost rb2),
          ⟨G2, rb1.trans rb2⟩, fun _ h => by cases h⟩
      | Ok v1 =>
        obtain ⟨⟨r2, en3⟩, mid3, hrb, run⟩ := body_bind_ok run
        obtain ⟨hp3, _⟩ := workerReadBack_physP (rows := rows) hWf2 hPhys2.terms legal2 hrb
        obtain ⟨G3, rb3, hbd3⟩ := workerReadBack_frameP hExc rb2.inv rb2.outer.toOuter hFlat2
          (val2 v1 rfl) legal2 hrb
        have hbk3 := BackingKey.TermsFit.to_kept_map
          (BackingKey.Leap.Host.Twin.Body.Kernel.nbe.Engine.read_back.backing_body_frame
            o (BackingKey.termsBackingKey en2.t) en2 v1 mid2 mid3 (r2, en3) legal2 hrb
            (BackingKey.TermsFit.self en2.t)).2
        obtain ⟨fin, _⟩ := body_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨⟨hp3.1.1.1.1, hp3.1.1.1.2.2.2.2 hPhys2.names⟩, hp3.1.1.2.2.1,
          (hp1.1.1.1.2.1.trans hp2.1.1.1.2.1).trans hp3.1.1.1.2.1,
          hp3.1.2.trans (hp2.1.2.trans hp1.1.2),
          (hbk1.1.trans hbk2.1).trans hbk3.1, (hbk1.2.trans hbk2.2).trans hbk3.2,
          ((packingKeep_of_readbackPost rb1).trans (packingKeep_of_readbackPost rb2)).trans
            (packingKeep_of_readbackPost rb3),
          ⟨G3, (rb1.trans rb2).trans rb3⟩, hbd3⟩

private theorem workerInfer_stepP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en)
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hflat : LevelMapBaseOK ck.en.t)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.infer ck e true).eval
      (Twin.Body.Kernel.check.Checker.infer ck e true).entry q = .ok ((r, ck'), rest)) :
    EnginePhysOK rows ck'.en ∧ EvalTransferWF ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
      ck'.en.t.scope.strs = ck.en.t.scope.strs ∧
      TermsBackingKept ck.en.t ck'.en.t ∧ Layered.Session.MapKeep ck.en.t ck'.en.t ∧
      PackingKeep ck.en.t ck'.en.t ∧
      (∃ G', ReadbackPostIn true rows G Δ ck.en ck'.en G') ∧
      (∀ w, r = .Ok w → w.val < termLen ck'.en.t.scope) := by
  have hExc : WorkerExceptionReadback o rows := workerException_frameP workerDiagnosticExpr_frameP
  rw [Twin.Body.Kernel.check.Checker.infer.eq_body] at run
  obtain ⟨⟨r0, en1⟩, mid1, hinf, run⟩ := body_bind_ok run
  obtain ⟨hp1, legal1⟩ := workerInferTerm_physP (rows := rows) hwf hp.terms legal hinf
  obtain ⟨G1, rb1, val1⟩ := workerInfer_readbackP hExc hinv ho hflat legal hinf
  have hbk1 := BackingKey.TermsFit.to_kept_map
    (BackingKey.Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_term.backing_body_frame
      o (BackingKey.termsBackingKey ck.en.t) ck.en true e q mid1 (r0, en1) legal hinf
      (BackingKey.TermsFit.self ck.en.t)).2
  have hPhys1 : EnginePhysOK rows en1 := ⟨hp1.1.1.1.1, hp1.1.1.1.2.2.2.2 hp.names⟩
  have hWf1 : EvalTransferWF en1 := hp1.1.1.2.2.1
  have hFlat1 : LevelMapBaseOK en1.t := hflat.of_mapKeep hbk1.2
  cases r0 with
  | Err _ =>
    obtain ⟨fin, _⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨hPhys1, hWf1, hp1.1.1.1.2.1, hp1.1.2, hbk1.1, hbk1.2, packingKeep_of_readbackPost rb1,
      ⟨G1, rb1⟩, fun _ h => by cases h⟩
  | Ok v0 =>
    obtain ⟨⟨r1, en2⟩, mid2, hrb, run⟩ := body_bind_ok run
    obtain ⟨hp2, _⟩ := workerReadBack_physP (rows := rows) hWf1 hPhys1.terms legal1 hrb
    obtain ⟨G2, rb2, hbd2⟩ := workerReadBack_frameP hExc rb1.inv rb1.outer.toOuter hFlat1
      (val1 v0 rfl) legal1 hrb
    have hbk2 := BackingKey.TermsFit.to_kept_map
      (BackingKey.Leap.Host.Twin.Body.Kernel.nbe.Engine.read_back.backing_body_frame
        o (BackingKey.termsBackingKey en1.t) en1 v0 mid1 mid2 (r1, en2) legal1 hrb
        (BackingKey.TermsFit.self en1.t)).2
    obtain ⟨fin, _⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨⟨hp2.1.1.1.1, hp2.1.1.1.2.2.2.2 hPhys1.names⟩, hp2.1.1.2.2.1,
      hp1.1.1.1.2.1.trans hp2.1.1.1.2.1, hp2.1.2.trans hp1.1.2,
      hbk1.1.trans hbk2.1, hbk1.2.trans hbk2.2,
      (packingKeep_of_readbackPost rb1).trans (packingKeep_of_readbackPost rb2),
      ⟨G2, rb1.trans rb2⟩, hbd2⟩

private theorem workerDefeq_stepP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {a b : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en)
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hflat : LevelMapBaseOK ck.en.t)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Twin.Body.Kernel.check.Checker.defeq ck a b).entry q = .ok ((r, ck'), rest)) :
    EnginePhysOK rows ck'.en ∧ EvalTransferWF ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
      ck'.en.t.scope.strs = ck.en.t.scope.strs ∧
      TermsBackingKept ck.en.t ck'.en.t ∧ Layered.Session.MapKeep ck.en.t ck'.en.t ∧
      PackingKeep ck.en.t ck'.en.t ∧
      (∃ G', ReadbackPostIn true rows G Δ ck.en ck'.en G') := by
  have hExc : WorkerExceptionReadback o rows := workerException_frameP workerDiagnosticExpr_frameP
  rw [Twin.Body.Kernel.check.Checker.defeq.eq_body] at run
  obtain ⟨⟨r0, en1⟩, mid1, hev1, run⟩ := body_bind_ok run
  obtain ⟨hp1, legal1⟩ := workerEvalTerm_physP (rows := rows) hwf hp.terms legal hev1
  obtain ⟨G1, rb1, val1⟩ := workerEval_readbackP hExc hinv ho hflat legal hev1
  have hbk1 := BackingKey.TermsFit.to_kept_map
    (BackingKey.Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_term.backing_body_frame
      o (BackingKey.termsBackingKey ck.en.t) ck.en a q mid1 (r0, en1) legal hev1
      (BackingKey.TermsFit.self ck.en.t)).2
  have hPhys1 : EnginePhysOK rows en1 := ⟨hp1.1.1.1.1, hp1.1.1.1.2.2.2.2 hp.names⟩
  have hWf1 : EvalTransferWF en1 := hp1.1.1.2.2.1
  have hFlat1 : LevelMapBaseOK en1.t := hflat.of_mapKeep hbk1.2
  cases r0 with
  | Err _ =>
    obtain ⟨fin, _⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨hPhys1, hWf1, hp1.1.1.1.2.1, hp1.1.2, hbk1.1, hbk1.2, packingKeep_of_readbackPost rb1, ⟨G1, rb1⟩⟩
  | Ok va =>
    obtain ⟨⟨r1, en2⟩, mid2, hev2, run⟩ := body_bind_ok run
    obtain ⟨hp2, legal2⟩ := workerEvalTerm_physP (rows := rows) hWf1 hPhys1.terms legal1 hev2
    obtain ⟨G2, rb2, val2⟩ := workerEval_readbackP hExc rb1.inv rb1.outer.toOuter hFlat1 legal1 hev2
    have hbk2 := BackingKey.TermsFit.to_kept_map
      (BackingKey.Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_term.backing_body_frame
        o (BackingKey.termsBackingKey en1.t) en1 b mid1 mid2 (r1, en2) legal1 hev2
        (BackingKey.TermsFit.self en1.t)).2
    have hPhys2 : EnginePhysOK rows en2 := ⟨hp2.1.1.1.1, hp2.1.1.1.2.2.2.2 hPhys1.names⟩
    have hWf2 : EvalTransferWF en2 := hp2.1.1.2.2.1
    have hFlat2 : LevelMapBaseOK en2.t := hFlat1.of_mapKeep hbk2.2
    cases r1 with
    | Err _ =>
      obtain ⟨fin, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨hPhys2, hWf2, hp1.1.1.1.2.1.trans hp2.1.1.1.2.1, hp2.1.2.trans hp1.1.2,
        hbk1.1.trans hbk2.1, hbk1.2.trans hbk2.2,
        (packingKeep_of_readbackPost rb1).trans (packingKeep_of_readbackPost rb2),
        ⟨G2, rb1.trans rb2⟩⟩
    | Ok vb =>
      obtain ⟨⟨r2, en3⟩, mid3, hconv, run⟩ := body_bind_ok run
      obtain ⟨hp3, _⟩ := workerTypesAgree_physP (rows := rows) hWf2 hPhys2.terms legal2 hconv
      obtain ⟨G3, rb3, _⟩ := workerTypesAgree_readbackP hExc rb2.inv rb2.outer.toOuter hFlat2
        (by
          obtain ⟨a1, hr1, hb1, ha1⟩ := val1 va rfl
          exact ⟨a1, hr1.mono rb2.ext, by rw [rb2.d]; exact hb1, by rw [rb2.ghost.valOrigin hr1]; exact ha1⟩)
        (val2 vb rfl) legal2 hconv
      have hbk3 := BackingKey.TermsFit.to_kept_map
        (BackingKey.Leap.Host.Twin.Body.Kernel.nbe.Engine.types_agree.backing_body_frame
          o (BackingKey.termsBackingKey en2.t) en2 va vb mid2 mid3 (r2, en3) legal2 hconv
          (BackingKey.TermsFit.self en2.t)).2
      obtain ⟨fin, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨⟨hp3.1.1.1.1, hp3.1.1.1.2.2.2.2 hPhys2.names⟩, hp3.1.1.2.2.1,
        (hp1.1.1.1.2.1.trans hp2.1.1.1.2.1).trans hp3.1.1.1.2.1,
        hp3.1.2.trans (hp2.1.2.trans hp1.1.2),
        (hbk1.1.trans hbk2.1).trans hbk3.1, (hbk1.2.trans hbk2.2).trans hbk3.2,
        ((packingKeep_of_readbackPost rb1).trans (packingKeep_of_readbackPost rb2)).trans
          (packingKeep_of_readbackPost rb3),
        ⟨G3, (rb1.trans rb2).trans rb3⟩⟩

/-- Unconditional physical, transfer, backing, packing, string-arena, retry-readback, and output-bound
frame for `Twin.Body.Kernel.parse.query.answer`. -/
theorem query_answer_frameP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {qry : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en)
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hflat : LevelMapBaseOK ck.en.t) (hloc : ck.en.locals.val = []) (hw : ck.en.wanted = none)
    (hops : ∀ x ∈ queryOperands qry, x.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.query.answer ck qry n).eval
      (Twin.Body.Kernel.parse.query.answer ck qry n).entry q = .ok ((r, ck'), rest)) :
    EnginePhysOK rows ck'.en ∧ EvalTransferWF ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
      ck'.en.t.scope.strs = ck.en.t.scope.strs ∧
      ck'.en.env = ck.en.env ∧ ck'.en.context = ck.en.context ∧ ck'.en.known = ck.en.known ∧
      ck'.en.s.verdict_known = ck.en.s.verdict_known ∧ ck'.en.s.native = ck.en.s.native ∧
      TermsBackingKept ck.en.t ck'.en.t ∧ Layered.Session.MapKeep ck.en.t ck'.en.t ∧
      PackingKeep ck.en.t ck'.en.t ∧
      (∀ op, ck'.en.wanted = some op → ∃ G', QuotePost rows G Δ ck.en ck'.en G') ∧
      (∀ e, r = .Ok (.Term e) → e.val < termLen ck'.en.t.scope) := by
  rw [Twin.Body.Kernel.parse.query.answer.eq_body] at run
  cases qry
  case DefEq a b =>
    dsimp only at run
    obtain ⟨sl, hsl, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨r0, ck1⟩, mid0, hopen, run⟩ := body_bind_ok run
    obtain ⟨hopenSrc, hwf1, _⟩ := parse_query_open_src hwf legal hopen
    obtain ⟨_, cut0⟩ := body_prefix _ _ hopen
    have legal0 := allReplies_suffix (cut0 ▸ legal)
    have hslv : sl.val = [a, b] := by rw [← Result.ok_injective hsl]; rfl
    have hhes : ∀ x ∈ sl.val, x.val < termLen ck.en.t.scope := by
      rw [hslv]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact hops x (by simp [queryOperands])
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hops x (by simp [queryOperands])
        · cases hx
    obtain ⟨hp1, hpre1, hopenBds⟩ := query_open_phys_frame hp hhes hopenSrc
    obtain ⟨hbk1, hmap1, hpk1, hstr1, henv1, hctx1, hkn1, hvk1, hnat1⟩ := parse_query_open_extra hopenSrc
    have hflat1 : LevelMapBaseOK ck1.en.t := hflat.of_mapKeep hmap1
    cases r0 with
    | Err _ =>
      obtain ⟨fin, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      refine ⟨hp1, hwf1, hpre1, hstr1, henv1, hctx1, hkn1, hvk1, hnat1, hbk1, hmap1, hpk1, ?_, fun _ h => by cases h⟩
      intro op hop; rw [open_wanted hopenSrc, hw] at hop; cases hop
    | Ok p =>
      obtain ⟨ls, bs⟩ := p
      have hrun := open_ok hopenSrc
      rw [hslv] at hrun
      obtain ⟨ta, hta⟩ := ho.decodes (hops a (by simp [queryOperands]))
      obtain ⟨tb, htb⟩ := ho.decodes (hops b (by simp [queryOperands]))
      obtain ⟨hqp1, -, -, -⟩ := openRun_post hrun hinv ho (tes := [ta, tb])
        (.cons hta (.cons htb .nil)) .nil .nil (fun h => absurd rfl h)
      obtain ⟨ia, _, run⟩ := body_bind_lift_ok run
      obtain ⟨ib, _, run⟩ := body_bind_lift_ok run
      obtain ⟨⟨r1, ck2⟩, mid1, hdeq, run⟩ := body_bind_ok run
      obtain ⟨hp2, hwf2, hpre2, hstr2, hbk2, hmap2, hpk2, ⟨G2, rb2⟩⟩ :=
        workerDefeq_stepP hwf1 hp1 hqp1.inv hqp1.outer hflat1 legal0 hdeq
      cases r1 with
      | Err _ =>
        obtain ⟨fin, _⟩ := body_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨hp2, hwf2, hpre1.trans hpre2, hstr2.trans hstr1,
          rb2.env.trans henv1, rb2.context.trans hctx1, rb2.known.trans hkn1,
          rb2.verdictKnown.trans hvk1, rb2.native.trans hnat1,
          hbk1.trans hbk2, hmap1.trans hmap2, hpk1.trans hpk2,
          fun _ _ => ⟨G2, hqp1.trans rb2.toQuotePost⟩, fun _ h => by cases h⟩
      | Ok bv =>
        obtain ⟨fin, _⟩ := body_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨hp2, hwf2, hpre1.trans hpre2, hstr2.trans hstr1,
          rb2.env.trans henv1, rb2.context.trans hctx1, rb2.known.trans hkn1,
          rb2.verdictKnown.trans hvk1, rb2.native.trans hnat1,
          hbk1.trans hbk2, hmap1.trans hmap2, hpk1.trans hpk2,
          fun _ _ => ⟨G2, hqp1.trans rb2.toQuotePost⟩, fun _ h => by cases h⟩
  all_goals
    rename_i e
    dsimp only at run
    obtain ⟨sl, hsl, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨r0, ck1⟩, mid0, hopen, run⟩ := body_bind_ok run
    obtain ⟨hopenSrc, hwf1, _⟩ := parse_query_open_src hwf legal hopen
    obtain ⟨_, cut0⟩ := body_prefix _ _ hopen
    have legal0 := allReplies_suffix (cut0 ▸ legal)
    have hslv : sl.val = [e] := by rw [← Result.ok_injective hsl]; rfl
    have hhes : ∀ x ∈ sl.val, x.val < termLen ck.en.t.scope := by
      rw [hslv]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact hops x (by simp [queryOperands])
      · cases hx
    obtain ⟨hp1, hpre1, hopenBds⟩ := query_open_phys_frame hp hhes hopenSrc
    obtain ⟨hbk1, hmap1, hpk1, hstr1, henv1, hctx1, hkn1, hvk1, hnat1⟩ := parse_query_open_extra hopenSrc
    have hflat1 : LevelMapBaseOK ck1.en.t := hflat.of_mapKeep hmap1
    cases r0 with
    | Err _ =>
      obtain ⟨fin, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      refine ⟨hp1, hwf1, hpre1, hstr1, henv1, hctx1, hkn1, hvk1, hnat1, hbk1, hmap1, hpk1, ?_, fun _ h => by cases h⟩
      intro op hop; rw [open_wanted hopenSrc, hw] at hop; cases hop
    | Ok p =>
      obtain ⟨ls, bs⟩ := p
      have hrun := open_ok hopenSrc
      rw [hslv] at hrun
      obtain ⟨ta, hta⟩ := ho.decodes (hops e (by simp [queryOperands]))
      obtain ⟨r1, hbs, hqp1, hr1, hbindF⟩ := retry_open_first hinv ho hloc hta hrun
      obtain ⟨_, _, hlsBds, _⟩ := hopenBds ls bs rfl
      obtain ⟨i2, hi2, run⟩ := body_bind_lift_ok run
      have e2 := vec_index_usize_val hi2
      rw [hbs] at e2
      obtain rfl : r1 = i2 := by simpa using e2
      obtain ⟨⟨r3, ck2⟩, mid1, hstep, run⟩ := body_bind_ok run
      obtain ⟨_, cut1⟩ := body_prefix _ _ hstep
      have legal1 := allReplies_suffix (cut1 ▸ legal0)
      have hstepPost : EnginePhysOK rows ck2.en ∧ EvalTransferWF ck2.en ∧ TermsPrefix ck1.en.t ck2.en.t ∧
          ck2.en.t.scope.strs = ck1.en.t.scope.strs ∧
          TermsBackingKept ck1.en.t ck2.en.t ∧ Layered.Session.MapKeep ck1.en.t ck2.en.t ∧
          PackingKeep ck1.en.t ck2.en.t ∧
          (∃ G2, ReadbackPostIn true rows G Δ ck1.en ck2.en G2) ∧
          (∀ w, r3 = .Ok w → w.val < termLen ck2.en.t.scope) := by
        first
        | exact workerReduce_stepP hwf1 hp1 hqp1.inv hqp1.outer hflat1 hr1 legal0 hstep
        | exact workerInfer_stepP hwf1 hp1 hqp1.inv hqp1.outer hflat1 legal0 hstep
      obtain ⟨hp2, hwf2, hpre2, hstr2, hbk2, hmap2, hpk2, ⟨G2, rb2⟩, hbd2⟩ := hstepPost
      cases r3 with
      | Err _ =>
        obtain ⟨fin, _⟩ := body_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨hp2, hwf2, hpre1.trans hpre2, hstr2.trans hstr1,
          rb2.env.trans henv1, rb2.context.trans hctx1, rb2.known.trans hkn1,
          rb2.verdictKnown.trans hvk1, rb2.native.trans hnat1,
          hbk1.trans hbk2, hmap1.trans hmap2, hpk1.trans hpk2,
          fun _ _ => ⟨G2, hqp1.trans rb2.toQuotePost⟩, fun _ h => by cases h⟩
      | Ok w0 =>
        obtain ⟨rLv, mid2, hcl, run⟩ := body_bind_ok run
        obtain ⟨_, cut2⟩ := body_prefix _ _ hcl
        have legal2 := allReplies_suffix (cut2 ▸ legal1)
        cases rLv with
        | Err _ =>
          obtain ⟨fin, _⟩ := body_lift_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          exact ⟨hp2, hwf2, hpre1.trans hpre2, hstr2.trans hstr1,
            rb2.env.trans henv1, rb2.context.trans hctx1, rb2.known.trans hkn1,
            rb2.verdictKnown.trans hvk1, rb2.native.trans hnat1,
            hbk1.trans hbk2, hmap1.trans hmap2, hpk1.trans hpk2,
            fun _ _ => ⟨G2, hqp1.trans rb2.toQuotePost⟩, fun _ h => by cases h⟩
        | Ok u =>
          cases u
          obtain ⟨b, hb, run⟩ := body_bind_lift_ok run
          have hbv : b = ls.val.isEmpty := by
            simp only [alloc.vec.Vec.is_empty] at hb
            exact (Result.ok_injective hb).symm
          by_cases hbt : b = true
          · replace run := (body_dite_pos hbt).symm.trans run
            obtain ⟨fin, _⟩ := body_lift_ok run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
            exact ⟨hp2, hwf2, hpre1.trans hpre2, hstr2.trans hstr1,
              rb2.env.trans henv1, rb2.context.trans hctx1, rb2.known.trans hkn1,
              rb2.verdictKnown.trans hvk1, rb2.native.trans hnat1,
              hbk1.trans hbk2, hmap1.trans hmap2, hpk1.trans hpk2,
              fun _ _ => ⟨G2, hqp1.trans rb2.toQuotePost⟩,
              fun x hx => by cases hx; exact hbd2 w0 rfl⟩
          · replace run := (body_dite_neg hbt).symm.trans run
            obtain ⟨⟨val2, ck3⟩, mid3, hbind, run⟩ := body_bind_ok run
            obtain ⟨usedBind, hcutBind, htruncBind⟩ := Body.eval_truncate _ hbind
            have hlegBind : AllReplies (LegalReply pureClosures o) usedBind :=
              fun r hr => legal2 r (hcutBind ▸ List.mem_append_left _ hr)
            obtain ⟨hbindSrc, hwf3, _⟩ := checker_bind_transfer hwf2 hlegBind htruncBind
            have hlsBds2 : ∀ v ∈ (alloc.vec.Vec.deref ls).val, v.val < termLen ck2.en.t.scope := by
              intro v hv
              have hv' : v ∈ ls.val := by simpa [alloc.vec.Vec.deref] using hv
              exact Nat.lt_of_lt_of_le (hlsBds v hv')
                (termLen_le_of_prefix hp1.terms.terms.store.terms.store hp2.terms.terms.store.terms.store hpre2)
            obtain ⟨hp3, hpre3, hbd3⟩ := checker_bind_phys_frame hp2 hlsBds2 (hbd2 w0 rfl) hbindSrc
            obtain ⟨hbk3, hmap3, hpk3, hstr3, hen3Eq⟩ := checker_bind_extra hbindSrc
            have hne : ls.val ≠ [] := fun h0 => hbt (by rw [hbv, h0]; rfl)
            have hqp3 := hbindF rb2.toQuotePost rb2.sameLocals (hbd2 w0 rfl) hne hbindSrc
            obtain ⟨fin, _⟩ := body_lift_ok run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
            exact ⟨hp3, hwf3, (hpre1.trans hpre2).trans hpre3,
              hstr3.trans (hstr2.trans hstr1),
              (congrArg nbe.Engine.env hen3Eq).trans (rb2.env.trans henv1),
              (congrArg nbe.Engine.context hen3Eq).trans (rb2.context.trans hctx1),
              (congrArg nbe.Engine.known hen3Eq).trans (rb2.known.trans hkn1),
              (congrArg (fun e => e.s.verdict_known) hen3Eq).trans (rb2.verdictKnown.trans hvk1),
              (congrArg (fun e => e.s.native) hen3Eq).trans (rb2.native.trans hnat1),
              (hbk1.trans hbk2).trans hbk3, (hmap1.trans hmap2).trans hmap3,
              (hpk1.trans hpk2).trans hpk3,
              fun _ _ => ⟨G2, (hqp1.trans rb2.toQuotePost).trans hqp3⟩,
              fun x hx => by cases hx; exact hbd3⟩

/-! ### 3. Twin-body soundness for `parse.query.answer` on `.Ok a` when `wanted = none` -/

private theorem checkerEqModToken_en_t {ck₁ ck₂ : check.Checker} (h : CheckerEqModToken ck₁ ck₂) :
    ck₁.en.t = ck₂.en.t := by have h1 := h.1; unfold EngineEqModToken at h1; rw [h1]

private theorem checkerEqModToken_en_env {ck₁ ck₂ : check.Checker} (h : CheckerEqModToken ck₁ ck₂) :
    ck₁.en.env = ck₂.en.env := by have h1 := h.1; unfold EngineEqModToken at h1; rw [h1]

private theorem checkerEqModToken_en_context {ck₁ ck₂ : check.Checker} (h : CheckerEqModToken ck₁ ck₂) :
    ck₁.en.context = ck₂.en.context := by have h1 := h.1; unfold EngineEqModToken at h1; rw [h1]

private theorem checkerEqModToken_en_known {ck₁ ck₂ : check.Checker} (h : CheckerEqModToken ck₁ ck₂) :
    ck₁.en.known = ck₂.en.known := by have h1 := h.1; unfold EngineEqModToken at h1; rw [h1]

private theorem checkerEqModToken_en_d {ck₁ ck₂ : check.Checker} (h : CheckerEqModToken ck₁ ck₂) :
    ck₁.en.d = ck₂.en.d := by have h1 := h.1; unfold EngineEqModToken at h1; rw [h1]

private theorem checkerEqModToken_en_locals {ck₁ ck₂ : check.Checker} (h : CheckerEqModToken ck₁ ck₂) :
    ck₁.en.locals = ck₂.en.locals := by have h1 := h.1; unfold EngineEqModToken at h1; rw [h1]

theorem inv_of_eqModToken {W : Layered.Nbe.World} {G : Ghost} {Δ : Ctx}
    {en₁ en₂ : nbe.Engine} (heq : EngineEqModToken en₁ en₂) (hinv : Inv W G Δ en₂) :
    Inv W G Δ en₁ := by
  unfold EngineEqModToken at heq
  rw [heq]
  exact (hinv.of_control (en' := { en₂ with budget := { en₂.budget with cancel := en₁.budget.cancel } })
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals).inv

theorem outerOK_of_eqModToken {rows : U32 → Option env.Decl}
    {en₁ en₂ : nbe.Engine} (heq : EngineEqModToken en₁ en₂) (ho : OuterOK rows en₂) :
    OuterOK rows en₁ := by
  unfold EngineEqModToken at heq
  rw [heq]
  exact ⟨ho.store, ho.levels, ho.inst, ho.nodes, ho.declMeta, ho.env, ho.known, ho.nat⟩

private theorem engineWorld_of_eqModToken {en₁ en₂ : nbe.Engine} (heq : EngineEqModToken en₁ en₂) :
    engineWorld en₁ = engineWorld en₂ := by
  unfold EngineEqModToken at heq
  rw [heq]
  rfl

/-- General Twin-body answer soundness for `parse.query.answer` on `.Ok ans`:
composes `QueryQuoteSoundP.{reduce_soundP, infer_soundP, checker_defeq_trueP}` with
`QueryRead`/`QueryReclose` and `Query.query_answer_*_of_sem` for every returning answer. -/
theorem query_answer_soundP
    {o : Option InputId} {used : Cursor pureSignature}
    {s : parse.Input} {k : Model.K} {g : RepGhost}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck₀ ck' : check.Checker} {qry : parse.query.Query} {n : Usize}
    {mq : Model.Query} {ans : parse.query.Answer} {mans : Model.QueryAnswer}
    (keys : NameKeysOK s.env) (store0 : StoreOK s.t.u.levels s.t.scope) (rows : QuerySafeRows s k g)
    (hinvM : Model.Inv k)
    (hps : List.Forall₂ (DenotesName s) params.val mq.params) (hnd : mq.params.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hqc : QueryChecker mask s.env params t st ck₀) (heq : CheckerEqModToken ck ck₀)
    (hwf : EvalTransferWF ck.en) (hp : EnginePhysOK g.rows ck.en) (hflat : LevelMapBaseOK ck.en.t)
    (hq : match qry, mq with
      | .Whnf e, .whnf _ tm m => DenotesTerm s e tm ∧ m = n.val
      | .Infer e, .infer _ tm m => DenotesTerm s e tm ∧ m = n.val
      | .DefEq a b, .defEq _ ta tb m => DenotesTerm s a ta ∧ DenotesTerm s b tb ∧ m = n.val
      | _, _ => False)
    (hnoFree : match qry with
      | .Whnf e | .Infer e => scope_backend.Storage.has_free_at s.t.scope e = .ok false
      | .DefEq a b =>
          scope_backend.Storage.has_free_at s.t.scope a = .ok false ∧
          scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hleg : AllReplies (LegalReply pureClosures o) used)
    (hrun : (Twin.Body.Kernel.parse.query.answer ck qry n).eval
      (Twin.Body.Kernel.parse.query.answer ck qry n).entry used = .ok ((.Ok ans, ck'), []))
    (hdenAns : match ans, mans with
      | .Term e, .term tm => DenotesTerm { s with t := ck'.en.t } e tm
      | .DefEq b, .flag b' => b = b'
      | _, _ => False) :
    Model.Answers k.entries mq mans := by
  obtain ⟨G0, storeInv⟩ := hstate.inv
  have hnat := hstate.nat hkn
  obtain ⟨G', Δ, hinv₀, ho₀, -, -, ht₀, henv₀, hctx₀, hkn₀, hloc₀, hpar₀, hus₀, -, -⟩ :=
    query_checker_ok (rows := g.rows) hqc hstate.store hstate.levels hstate.inst hstate.env hkn hnat storeInv
  have hinv : Inv (engineWorld ck.en) G' Δ ck.en := by
    rw [engineWorld_of_eqModToken heq.1]; exact inv_of_eqModToken heq.1 hinv₀
  have ho : OuterOK g.rows ck.en := outerOK_of_eqModToken heq.1 ho₀
  have ht : ck.en.t = t := (checkerEqModToken_en_t heq).trans ht₀
  have henv : ck.en.env = s.env := (checkerEqModToken_en_env heq).trans henv₀
  have hctx : ck.en.context = liveContext mask := (checkerEqModToken_en_context heq).trans hctx₀
  have hknEq : ck.en.known = kn := (checkerEqModToken_en_known heq).trans hkn₀
  have hloc : ck.en.locals.val = [] := by rw [checkerEqModToken_en_locals heq]; exact hloc₀
  have hd0 : ck.en.d = 0#u32 := (checkerEqModToken_en_d heq).trans hqc.d
  rw [Twin.Body.Kernel.parse.query.answer.eq_body] at hrun
  cases qry with
  | Whnf e =>
    cases mq with
    | infer _ _ _ | defEq _ _ _ _ => exact False.elim hq
    | whnf ps' tm m =>
      obtain ⟨hdenE, rfl⟩ := hq
      dsimp only at hrun hps hnd ⊢
      obtain ⟨sl, hsl, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨⟨ro, ck1⟩, mid0, hopen, hrun⟩ := body_bind_ok hrun
      obtain ⟨hopenSrc, hwf1, _⟩ := parse_query_open_src hwf hleg hopen
      obtain ⟨_, cut0⟩ := body_prefix _ _ hopen
      have hleg0 := allReplies_suffix (cut0 ▸ hleg)
      have hslv : sl.val = [e] := by rw [← Result.ok_injective hsl]; rfl
      cases ro with
      | Err _ =>
        obtain ⟨fin, _⟩ := body_lift_ok hrun
        cases (Prod.mk.inj (Result.ok_injective fin)).1
      | Ok p =>
        obtain ⟨ls, bs⟩ := p
        obtain ⟨_, hmap1, _, _, _, _, _, _, _⟩ := parse_query_open_extra hopenSrc
        have hflat1 : LevelMapBaseOK ck1.en.t := hflat.of_mapKeep hmap1
        have hboundE : e.val < termLen t.scope := by
          have ⟨nd, hndCell⟩ : ∃ nd, termCell s.t.scope e.val = some nd := by
            cases hdenE <;> exact ⟨_, ‹_›⟩
          exact termCell_some_lt hstate.store.terms.store.packed (hext.1.cells _ _ hndCell)
        obtain ⟨i, hi, hrun2⟩ := body_bind_lift_ok hrun
        obtain ⟨⟨r1, ck2⟩, mid1, hred, hrun3⟩ := body_bind_ok hrun2
        obtain ⟨_, cut1⟩ := body_prefix _ _ hred
        have hleg1 := allReplies_suffix (cut1 ▸ hleg0)
        cases r1 with
        | Err _ =>
          obtain ⟨fin, _⟩ := body_lift_ok hrun3
          cases (Prod.mk.inj (Result.ok_injective fin)).1
        | Ok w0 =>
          obtain ⟨rLv, mid2, hcl, hrun4⟩ := body_bind_ok hrun3
          obtain ⟨_, cut2⟩ := body_prefix _ _ hcl
          have hleg2 := allReplies_suffix (cut2 ▸ hleg1)
          cases rLv with
          | Err _ =>
            obtain ⟨fin, _⟩ := body_lift_ok hrun4
            cases (Prod.mk.inj (Result.ok_injective fin)).1
          | Ok u =>
            cases u
            obtain ⟨b, hb, hrun5⟩ := body_bind_lift_ok hrun4
            have hbv : b = ls.val.isEmpty := by
              simp only [alloc.vec.Vec.is_empty] at hb; exact (Result.ok_injective hb).symm
            by_cases hn : n.val = 0
            · have ⟨hopenEq, hls0, hbs0⟩ : ck1 = ck ∧ ls.val = [] ∧ bs.val = [e] := by
                obtain ⟨bodies, heqRes, hbv0, hck1Eq⟩ := open_zero hn hopenSrc
                rw [hslv] at hbv0
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj heqRes)
                exact ⟨hck1Eq, rfl, hbv0⟩
              subst ck1
              have hiEq : i = e := by
                have := vec_index_usize_val hi; rw [hbs0] at this; exact (Option.some.inj (by simpa using this)).symm
              subst i
              have hbt : b = true := by rw [hbv, hls0]; rfl
              have hrun6 := (body_dite_pos hbt).symm.trans hrun5
              obtain ⟨fin, _⟩ := body_lift_ok hrun6
              obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
              cases ans with
              | DefEq _ => cases hr
              | Term ansE =>
                cases hr
                cases mans with
                | flag _ => exact False.elim hdenAns
                | term ansTm =>
                  have heCk : e.val < termLen ck.en.t.scope := by rw [ht]; exact hboundE
                  obtain ⟨_, hwf2, _, _, _, _, _, _, _⟩ :=
                    workerReduce_stepP hwf hp hinv ho hflat heCk hleg0 hred
                  have hclSrc := parse_query_check_levels_src hwf2.namesWF hwf2.storeWF hwf2.termLevelsWF hleg1 hcl
                  obtain ⟨G'', hqp, -, -, -, hmot⟩ := reduce_soundP hflat hinv ho heCk hleg0 hred
                  exact query_answer_whnf_zero_of_sem keys store0 rows hinvM hps hnd hkn hstate hext hdenE hn
                    (whnf_zero_of_reduce hd0 hclSrc ht henv hctx hknEq hpar₀ hqp hmot) hdenAns
            · have hnpos : 0 < n.val := Nat.pos_of_ne_zero hn
              have hrun0 := open_ok hopenSrc
              rw [hslv] at hrun0
              have hhes : ∀ x ∈ sl.val, x.val < termLen ck.en.t.scope := by
                rw [hslv]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
                · rw [ht]; exact hboundE
                · cases hx
              obtain ⟨hp1, _, hopenBds⟩ := query_open_phys_frame hp hhes hopenSrc
              obtain ⟨hlsLen, _, _, _⟩ := hopenBds ls bs rfl
              have hlsNe : ls.val ≠ [] := by
                intro hnil
                rw [hnil, List.length_nil, hslv] at hlsLen
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hlsLen
                omega
              have hbf : b ≠ true := by
                rw [hbv]; intro ht'
                cases hls : ls.val with
                | nil => exact hlsNe hls
                | cons _ _ => rw [hls] at ht'; cases ht'
              have hrun6 := (body_dite_neg hbf).symm.trans hrun5
              obtain ⟨⟨val2, ck3⟩, mid3, hbind, hrun7⟩ := body_bind_ok hrun6
              obtain ⟨fin, _⟩ := body_lift_ok hrun7
              obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
              cases ans with
              | DefEq _ => cases hr
              | Term ansE =>
                cases hr
                cases mans with
                | flag _ => exact False.elim hdenAns
                | term ansTm =>
                  obtain ⟨ta, hta⟩ := ho.decodes (by rw [ht]; exact hboundE)
                  obtain ⟨r1, hbs1, hqp1, hr1, _⟩ := retry_open_first hinv ho hloc hta hrun0
                  have hiEq : i = r1 := by
                    have := vec_index_usize_val hi; rw [hbs1] at this; exact (Option.some.inj (by simpa using this)).symm
                  subst hiEq
                  obtain ⟨_, hwf2, _, _, _, _, _, _, _⟩ :=
                    workerReduce_stepP hwf1 hp1 hqp1.inv hqp1.outer hflat1 hr1 hleg0 hred
                  have hclSrc := parse_query_check_levels_src hwf2.namesWF hwf2.storeWF hwf2.termLevelsWF hleg1 hcl
                  obtain ⟨usedBind, hcutBind, htruncBind⟩ := Body.eval_truncate _ hbind
                  have hlegBind : AllReplies (LegalReply pureClosures o) usedBind :=
                    fun r hr => hleg2 r (hcutBind ▸ List.mem_append_left _ hr)
                  obtain ⟨hbindSrc', _, _⟩ := checker_bind_transfer hwf2 hlegBind htruncBind
                  obtain ⟨G'', hqp2, hlocs2, -, hwl, hmot⟩ := reduce_soundP hflat1 hqp1.inv hqp1.outer hr1 hleg0 hred
                  exact query_answer_whnf_pos_of_sem keys store0 rows hinvM hps hnd hkn hstate hext hdenE
                    (whnf_pos_of_reduce hnpos hd0 hrun0 hbs1 hclSrc hbindSrc'
                      hinv ho ht henv hctx hknEq hloc hpar₀ hboundE hqp2 hlocs2 hwl hmot) hdenAns
  | Infer e =>
    cases mq with
    | whnf _ _ _ | defEq _ _ _ _ => exact False.elim hq
    | infer ps' tm m =>
      obtain ⟨hdenE, rfl⟩ := hq
      dsimp only at hrun hps hnd ⊢
      obtain ⟨sl, hsl, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨⟨ro, ck1⟩, mid0, hopen, hrun⟩ := body_bind_ok hrun
      obtain ⟨hopenSrc, hwf1, _⟩ := parse_query_open_src hwf hleg hopen
      obtain ⟨_, cut0⟩ := body_prefix _ _ hopen
      have hleg0 := allReplies_suffix (cut0 ▸ hleg)
      have hslv : sl.val = [e] := by rw [← Result.ok_injective hsl]; rfl
      cases ro with
      | Err _ =>
        obtain ⟨fin, _⟩ := body_lift_ok hrun
        cases (Prod.mk.inj (Result.ok_injective fin)).1
      | Ok p =>
        obtain ⟨ls, bs⟩ := p
        obtain ⟨_, hmap1, _, _, _, _, _, _, _⟩ := parse_query_open_extra hopenSrc
        have hflat1 : LevelMapBaseOK ck1.en.t := hflat.of_mapKeep hmap1
        have hboundE : e.val < termLen t.scope := by
          have ⟨nd, hndCell⟩ : ∃ nd, termCell s.t.scope e.val = some nd := by
            cases hdenE <;> exact ⟨_, ‹_›⟩
          exact termCell_some_lt hstate.store.terms.store.packed (hext.1.cells _ _ hndCell)
        obtain ⟨i, hi, hrun2⟩ := body_bind_lift_ok hrun
        obtain ⟨⟨r1, ck2⟩, mid1, hinf, hrun3⟩ := body_bind_ok hrun2
        obtain ⟨_, cut1⟩ := body_prefix _ _ hinf
        have hleg1 := allReplies_suffix (cut1 ▸ hleg0)
        cases r1 with
        | Err _ =>
          obtain ⟨fin, _⟩ := body_lift_ok hrun3
          cases (Prod.mk.inj (Result.ok_injective fin)).1
        | Ok w0 =>
          obtain ⟨rLv, mid2, hcl, hrun4⟩ := body_bind_ok hrun3
          obtain ⟨_, cut2⟩ := body_prefix _ _ hcl
          have hleg2 := allReplies_suffix (cut2 ▸ hleg1)
          cases rLv with
          | Err _ =>
            obtain ⟨fin, _⟩ := body_lift_ok hrun4
            cases (Prod.mk.inj (Result.ok_injective fin)).1
          | Ok u =>
            cases u
            obtain ⟨b, hb, hrun5⟩ := body_bind_lift_ok hrun4
            have hbv : b = ls.val.isEmpty := by
              simp only [alloc.vec.Vec.is_empty] at hb; exact (Result.ok_injective hb).symm
            by_cases hn : n.val = 0
            · have ⟨hopenEq, hls0, hbs0⟩ : ck1 = ck ∧ ls.val = [] ∧ bs.val = [e] := by
                obtain ⟨bodies, heqRes, hbv0, hck1Eq⟩ := open_zero hn hopenSrc
                rw [hslv] at hbv0
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj heqRes)
                exact ⟨hck1Eq, rfl, hbv0⟩
              subst ck1
              have hiEq : i = e := by
                have := vec_index_usize_val hi; rw [hbs0] at this; exact (Option.some.inj (by simpa using this)).symm
              subst i
              have hbt : b = true := by rw [hbv, hls0]; rfl
              have hrun6 := (body_dite_pos hbt).symm.trans hrun5
              obtain ⟨fin, _⟩ := body_lift_ok hrun6
              obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
              cases ans with
              | DefEq _ => cases hr
              | Term ansE =>
                cases hr
                cases mans with
                | flag _ => exact False.elim hdenAns
                | term ansTm =>
                  obtain ⟨_, hwf2, _, _, _, _, _, _, _⟩ :=
                    workerInfer_stepP hwf hp hinv ho hflat hleg0 hinf
                  have hclSrc := parse_query_check_levels_src hwf2.namesWF hwf2.storeWF hwf2.termLevelsWF hleg1 hcl
                  obtain ⟨G'', hqp, hlocs, -, -, -, hmot⟩ := infer_soundP hflat hinv ho hus₀ hleg0 hinf
                  exact query_answer_infer_zero_of_sem keys store0 rows hinvM hps hnd hkn hstate hext hdenE hn
                    (infer_zero_of_infer hd0 hclSrc ht henv hctx hknEq hloc hpar₀ hqp hlocs hmot) hdenAns
            · have hnpos : 0 < n.val := Nat.pos_of_ne_zero hn
              have hrun0 := open_ok hopenSrc
              rw [hslv] at hrun0
              have hhes : ∀ x ∈ sl.val, x.val < termLen ck.en.t.scope := by
                rw [hslv]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
                · rw [ht]; exact hboundE
                · cases hx
              obtain ⟨hp1, _, hopenBds⟩ := query_open_phys_frame hp hhes hopenSrc
              obtain ⟨hlsLen, _, _, _⟩ := hopenBds ls bs rfl
              have hlsNe : ls.val ≠ [] := by
                intro hnil
                rw [hnil, List.length_nil, hslv] at hlsLen
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hlsLen
                omega
              have hbf : b ≠ true := by
                rw [hbv]; intro ht'
                cases hls : ls.val with
                | nil => exact hlsNe hls
                | cons _ _ => rw [hls] at ht'; cases ht'
              have hrun6 := (body_dite_neg hbf).symm.trans hrun5
              obtain ⟨⟨val2, ck3⟩, mid3, hbind, hrun7⟩ := body_bind_ok hrun6
              obtain ⟨fin, _⟩ := body_lift_ok hrun7
              obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
              cases ans with
              | DefEq _ => cases hr
              | Term ansE =>
                cases hr
                cases mans with
                | flag _ => exact False.elim hdenAns
                | term ansTm =>
                  obtain ⟨ta, hta⟩ := ho.decodes (by rw [ht]; exact hboundE)
                  obtain ⟨r1, hbs1, hqp1, _, _⟩ := retry_open_first hinv ho hloc hta hrun0
                  have hiEq : i = r1 := by
                    have := vec_index_usize_val hi; rw [hbs1] at this; exact (Option.some.inj (by simpa using this)).symm
                  subst hiEq
                  obtain ⟨_, hwf2, _, _, _, _, _, _, _⟩ :=
                    workerInfer_stepP hwf1 hp1 hqp1.inv hqp1.outer hflat1 hleg0 hinf
                  have hclSrc := parse_query_check_levels_src hwf2.namesWF hwf2.storeWF hwf2.termLevelsWF hleg1 hcl
                  obtain ⟨usedBind, hcutBind, htruncBind⟩ := Body.eval_truncate _ hbind
                  have hlegBind : AllReplies (LegalReply pureClosures o) usedBind :=
                    fun r hr => hleg2 r (hcutBind ▸ List.mem_append_left _ hr)
                  obtain ⟨hbindSrc', _, _⟩ := checker_bind_transfer hwf2 hlegBind htruncBind
                  obtain ⟨G'', hqp2, hlocs2, -, hwl, havoids, hmot⟩ := infer_soundP hflat1 hqp1.inv hqp1.outer hus₀ hleg0 hinf
                  exact query_answer_infer_pos_of_sem keys store0 rows hinvM hps hnd hkn hstate hext hdenE hnoFree
                    (infer_pos_of_infer hnpos hd0 hrun0 hbs1 hclSrc hbindSrc'
                      hinv ho ht henv hctx hknEq hloc hpar₀ hboundE hqp2 hlocs2 hwl hmot havoids) hdenAns
  | DefEq a b =>
    cases mq with
    | whnf _ _ _ | infer _ _ _ => exact False.elim hq
    | defEq ps' ta tb m =>
      obtain ⟨hdenA, hdenB, rfl⟩ := hq
      dsimp only at hrun hps hnd ⊢
      obtain ⟨sl, hsl, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨⟨ro, ck1⟩, mid0, hopen, hrun⟩ := body_bind_ok hrun
      obtain ⟨hopenSrc, _, _⟩ := parse_query_open_src hwf hleg hopen
      obtain ⟨_, cut0⟩ := body_prefix _ _ hopen
      have hleg0 := allReplies_suffix (cut0 ▸ hleg)
      have hslv : sl.val = [a, b] := by rw [← Result.ok_injective hsl]; rfl
      cases ro with
      | Err _ =>
        obtain ⟨fin, _⟩ := body_lift_ok hrun
        cases (Prod.mk.inj (Result.ok_injective fin)).1
      | Ok p =>
        obtain ⟨ls, bs⟩ := p
        have hrun0 := open_ok hopenSrc
        rw [hslv] at hrun0
        have hboundA : a.val < termLen t.scope := by
          have ⟨nd, hndCell⟩ : ∃ nd, termCell s.t.scope a.val = some nd := by
            cases hdenA <;> exact ⟨_, ‹_›⟩
          exact termCell_some_lt hstate.store.terms.store.packed (hext.1.cells _ _ hndCell)
        have hboundB : b.val < termLen t.scope := by
          have ⟨nd, hndCell⟩ : ∃ nd, termCell s.t.scope b.val = some nd := by
            cases hdenB <;> exact ⟨_, ‹_›⟩
          exact termCell_some_lt hstate.store.terms.store.packed (hext.1.cells _ _ hndCell)
        have hhes : ∀ x ∈ sl.val, x.val < termLen ck.en.t.scope := by
          rw [hslv]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          · rw [ht]; exact hboundA
          · rcases List.mem_cons.mp hx with rfl | hx
            · rw [ht]; exact hboundB
            · cases hx
        obtain ⟨_, _, hopenBds⟩ := query_open_phys_frame hp hhes hopenSrc
        obtain ⟨_, hbsLen0, _, _⟩ := hopenBds ls bs rfl
        have hbsLen : bs.val.length = 2 := by rw [hbsLen0, hslv]; rfl
        obtain ⟨rta, hrta⟩ := ho.decodes (by rw [ht]; exact hboundA)
        obtain ⟨rtb, hrtb⟩ := ho.decodes (by rw [ht]; exact hboundB)
        obtain ⟨hqp1, -, _, _, _, _⟩ := openRun_post hrun0 hinv ho
          (tes := [rta, rtb]) (.cons hrta (.cons hrtb .nil)) .nil .nil (fun h => absurd rfl h)
        obtain ⟨ra, rb, hbs⟩ : ∃ ra rb, bs.val = [ra, rb] := by
          rcases h1 : bs.val with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [h1] at hbsLen
          exact ⟨x, y, rfl⟩
        obtain ⟨i0, hi0, hrun⟩ := body_bind_lift_ok hrun
        obtain ⟨i1, hi1, hrun⟩ := body_bind_lift_ok hrun
        have hi0Eq : i0 = ra := by
          have := vec_index_usize_val hi0; rw [hbs] at this; exact (Option.some.inj (by simpa using this)).symm
        have hi1Eq : i1 = rb := by
          have := vec_index_usize_val hi1; rw [hbs] at this; exact (Option.some.inj (by simpa using this)).symm
        subst hi0Eq hi1Eq
        obtain ⟨⟨r1, ck2⟩, mid1, hdeq, hrun⟩ := body_bind_ok hrun
        cases r1 with
        | Err _ =>
          obtain ⟨fin, _⟩ := body_lift_ok hrun
          cases (Prod.mk.inj (Result.ok_injective fin)).1
        | Ok bres =>
          obtain ⟨fin, _⟩ := body_lift_ok hrun
          obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          cases ans with
          | Term _ => cases hr
          | DefEq bv =>
            have hbv : bres = bv := by cases hr; rfl
            subst hbv
            cases mans with
            | term _ => exact False.elim hdenAns
            | flag bv' =>
              cases hdenAns
              cases bres with
              | false =>
                intro P _
                exact ⟨hnd, fun _ _ _ _ _ _ _ => trivial⟩
              | true =>
                obtain ⟨G'', va, vb, hpost2, _, hevA, hevB, hconv⟩ :=
                  checker_defeq_trueP (engineWorld ck1.en) hqp1.inv hleg0 hdeq
                exact query_answer_defeq_true_of_sem keys store0 rows hinvM hps hnd hkn hstate hext hdenA hdenB
                  (defeq_of_true hrun0 hbs hinv ho ht henv hctx hknEq hloc hrta hrtb
                    hqp1 hpost2 hevA hevB hconv)

/-! ### 4. Live-context `native.authorized` frame for `query_loop0_loop0` -/

/-- Live-context counterpart of `workerAuthorized_stepP`: `Twin.Body.Kernel.native.authorized`
at `synthetic.Context.LIVE` preserves term-store physics, prefix, backing, map-flat, packing,
environment, decl-closedness, verdict-holder, store invariant, and exact cells. -/
theorem queryAuthorized_stepP
    {t terms : term.Terms} {ev : env.Environment} {kn : nbe.Known}
    {rows : U32 → Option env.Decl} {s : nbe.Store} {G : Ghost}
    {op : U32} {settledDecls : Bool} {native' : NativeVerdicts}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (phys : TermsPhysOK t) (flat : LevelMapBaseOK t)
    (envOK : EnvOK t ev synthetic.Context.LIVE rows)
    (keysBase : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (knownNew : nbe.Known.new ev synthetic.Context.LIVE = .ok kn)
    (knownRes : KnownResolutions ev synthetic.Context.LIVE kn)
    (closed : DeclsClosed t ev) (holder : HolderOK t ev s.verdict_known s.native)
    (key : s.verdict_known = kn)
    (storeInv : StoreInv (staticWorld t ev synthetic.Context.LIVE kn) G s ev)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let body := Twin.Body.Kernel.native.authorized t ev synthetic.Context.LIVE s.native op
      body.eval body.entry q = .ok ((settledDecls, terms, native'), rest)) :
    TermsPhysOK terms ∧ TermsPrefix t terms ∧
      TermsBackingKept t terms ∧ Layered.Session.MapKeep t terms ∧
      PackingKeep t terms ∧ LevelMapBaseOK terms ∧
      EnvOK terms ev synthetic.Context.LIVE rows ∧ DeclsClosed terms ev ∧
      HolderOK terms ev kn native' ∧
      staticWorld terms ev synthetic.Context.LIVE kn = staticWorld t ev synthetic.Context.LIVE kn ∧
      StoreInv (staticWorld terms ev synthetic.Context.LIVE kn) G { s with native := native' } ev ∧
      TermArenasEq terms.scope t.scope ∧
      arenaCell terms.u.levels = arenaCell t.u.levels ∧
      termCell terms.scope = termCell t.scope := by
  have prior : VerdictsOK t ev synthetic.Context.LIVE s.native := (key ▸ holder) synthetic.Context.LIVE knownRes.headsAt
  obtain ⟨post, _⟩ :=
    authorized_verdictsP phys.store phys.levels phys.inst envOK keysBase knownNew knownRes closed prior legal run
  obtain ⟨backing, mapKeep⟩ := native_authorized_backingP legal run
  have termsPhys : TermsPhysOK terms := ⟨post.store, post.levels, post.inst⟩
  have levelVals : arenaVals terms.u.levels = arenaVals t.u.levels :=
    arenaVals_eq_of_cells phys.levels.mem post.levels.mem (congrFun post.levelCells)
  have termsPre : TermsPrefix t terms :=
    TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl t) post.arenas levelVals
  have holderOut : HolderOK terms ev kn native' := by
    intro ctx' agrees
    exact post.verdicts.grow (.refl _) (.refl _) (fun _ _ h => h) (fun _ _ h => h)
      (knownRes.headsKept agrees) (fun _ d hd => ⟨d, hd, .refl d⟩)
  have worldEq : staticWorld terms ev synthetic.Context.LIVE kn = staticWorld t ev synthetic.Context.LIVE kn :=
    staticWorld_of_cells post.arenas phys.store.terms.store post.store.terms.store post.levelCells
  have storeInvOut :
      StoreInv (staticWorld terms ev synthetic.Context.LIVE kn) G { s with native := native' } ev := by
    rw [worldEq]
    exact storeInv.mono_world_with_native (WorldExtends.refl _)
      (by rw [← worldEq]; exact VerdictsOK.nativeOK_static (s := { s with native := native' }) post.verdicts)
  exact ⟨termsPhys, termsPre, backing, mapKeep, post.packing, flat.of_mapKeep mapKeep,
    post.env, post.closed, holderOut, worldEq, storeInvOut, post.arenas, post.levelCells, post.nodes⟩

end Layered.Stateful
