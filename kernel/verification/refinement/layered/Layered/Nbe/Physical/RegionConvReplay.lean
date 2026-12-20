import Layered.Nbe.Physical.RegionReplay

/-! # Replaying conversion through a checkpoint in the pure host program -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.PureTrial

open Region

private noncomputable abbrev ConvOracle :=
  ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
    Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)

private noncomputable abbrev convLoop0Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_inner_loop0.member

theorem conv_loop0_stepP {W : World} {cl : PureClosures} {own : Option InputId} {cc : ConvOracle}
    (hpre : ∀ i x q v mid, cc i x q = ok (v, mid) → ∃ u, q = u ++ mid)
    (hSameClosureSrc : ∀ {G Δ} q en x y, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ res mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en x y).entry q = ok (res, mid) →
        nbe.Engine.same_closure en x y = ok res)
    (hConvC : ∀ q, AllReplies (LegalReply cl own) q →
      ConvClosureSpec W (fun c en =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index) q (c, en)))
    (hConvLoop0 : ∀ q, AllReplies (LegalReply cl own) q →
      ConvLoop0Spec W (fun en x y eager owned visited entry unfolded e c =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_inner_loop0.index) q (en, x, y, eager, owned, visited, entry, unfolded, e, c))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvLoop0Spec W (fun en x y eager owned visited entry unfolded e c =>
        atCursor (fun arg => (convLoop0Member arg).evalWith cc (convLoop0Member arg).entry) q (en, x, y, eager, owned, visited, entry, unfolded, e, c)) := by
  intro q hleg initial G Δ start en x y owned unfolded visited eager entry e c a b answer state
    left right lo hi useX useY seen run
  obtain ⟨rest, call⟩ := of_atCursor run
  dsimp only [convLoop0Member] at call
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_inner_loop0.member.eq_body] at call
  dsimp only at call
  obtain ⟨eq, check, call⟩ := bind_lift_ok call
  cases eq with
  | true =>
    replace call := (evalWith_dite_pos (p := true = true) rfl).symm.trans call
    obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
    cases Result.ok_injective call
    have same : x = y := by
      unfold nbe.V.Insts.CoreCmpPartialEqV.eq at check
      exact of_decide_eq_true (Result.ok_injective check)
    subst y
    cases Reads.functional left right
    exact state.converted seen (.refl state.inv) (fun _ _ _ _ => .inl .convRefl)
  | false =>
    replace call := (evalWith_dite_neg (p := false = true) (by decide)).symm.trans call
    obtain ⟨⟨r, first⟩, qSc, compare, call⟩ := bind_body_ok call
    have hqSc : AllReplies (LegalReply cl own) qSc := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ compare
      exact allReplies_suffix hleg
    have direct := hSameClosureSrc q en x y state.inv hleg _ _ compare
    obtain ⟨post, same, err, sound⟩ := Inv.of_same_closure state.inv left right direct
    cases r with
    | Err f =>
      obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
      cases Result.ok_injective call
      exact state.conv_error post (err f rfl)
    | Ok val =>
      cases same val rfl
      cases val with
      | true =>
        replace call := (evalWith_dite_pos (p := true = true) rfl).symm.trans call
        obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
        cases Result.ok_injective call
        exact state.converted seen (.refl state.inv)
          (fun _ _ _ _ => .inl (.convCong (.congClosure (sound rfl))))
      | false =>
        replace call := (evalWith_dite_neg (p := false = true) (by decide)).symm.trans call
        obtain ⟨⟨probe, mid⟩, qCh, charge, call⟩ := bind_body_ok call
        have hqCh : AllReplies (LegalReply cl own) qCh := by
          obtain ⟨_, rfl⟩ := body_prefix _ _ charge
          exact allReplies_suffix hqSc
        have charged := charge_probe_specP state.inv (bodyAt_of charge)
        cases probe with
        | Err f =>
          obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
          cases Result.ok_injective call
          exact state.conv_error charged (FailureIn.of_plain (charge_probe_errP (bodyAt_of charge)))
        | Ok _ =>
          obtain ⟨⟨resumed, u, v, pairs⟩, reset, call⟩ := bind_lift_ok call
          have link : ConvLink W G G x y x y a b a b := .copy charged.ghost.locals rfl rfl
          obtain ⟨H, now, prior⟩ := resume_conv (visited := visited) (state.advance charged)
            (left.mono charged.ext) (right.mono charged.ext)
            (fun k m => (seen k m).advance charged link) reset
          apply ConvWalkResult.prepend (H := H) (u := u) (v := v) _
            (ConvLink.copy now.grows now.left.1 now.right.1)
          have l := now.left.read (left.mono charged.ext)
          have r := now.right.read (right.mono charged.ext)
          have belowL : a.Below resumed.d.val := by rw [now.depth, charged.sameD]; exact lo
          have belowR : b.Below resumed.d.val := by rw [now.depth, charged.sameD]; exact hi
          have usableL : (H.handles.val u).Allows Δ := by rw [now.left.1]; exact useX
          have usableR : (H.handles.val v).Allows Δ := by rw [now.right.1]; exact useY
          obtain ⟨_, order, call⟩ := bind_lift_ok call
          obtain ⟨key, pack, call⟩ := bind_lift_ok call
          have packed := pack_ordered_spec order pack
          obtain ⟨equal, lookup, call⟩ := bind_lift_ok call
          cases equal with
          | true =>
            replace call := (evalWith_dite_pos (p := true = true) (by decide)).symm.trans call
            obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
            cases Result.ok_injective call
            apply now.state.converted prior (.refl now.state.inv)
            intro _
            rcases packed with ⟨_, xy⟩ | ⟨_, yx⟩
            · exact is_equal_spec now.state.inv lookup xy l r
            · exact conv_evidence_comm usableR usableL (is_equal_spec now.state.inv lookup yx r l)
          | false =>
            replace call := (evalWith_dite_neg (p := false = true) (by decide)).symm.trans call
            obtain ⟨unequal, _, call⟩ := bind_lift_ok call
            cases unequal with
            | true =>
              replace call := (evalWith_dite_pos (p := true = true) (by decide)).symm.trans call
              obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
              cases Result.ok_injective call
              exact now.state.converted prior (.refl now.state.inv) (fun h => nomatch h)
            | false =>
              replace call := (evalWith_dite_neg (p := false = true) (by decide)).symm.trans call
              obtain ⟨_, _, call⟩ := bind_lift_ok call
              obtain ⟨more, append, call⟩ := bind_lift_ok call
              have all : ∀ k ∈ more.data.val, VisitedPair W (EngineRd resumed) H u v a b k := by
                split at append
                · exact push_preserves append prior (VisitedPair.current l r usableL usableR packed)
                · cases Result.ok_injective append; exact prior
              obtain ⟨⟨reduced, dst⟩, qG, guard, call⟩ := MBody.evalWith_bind_ok call
              have checked : AllReplies (LegalReply cl own) qG ∧
                  ∃ J, EnginePost W H Δ resumed dst J ∧
                    (∀ st, reduced = .Ok st →
                      ConversionStep W ((H.handles.val u).join (H.handles.val v)) a b J dst st) ∧
                    (∀ err, reduced = .Err err → FailureIn W J Δ dst err) := by
                obtain ⟨dp, _, guard⟩ := bind_lift_ok guard
                by_cases limit : dp > resumed.depth_limit
                · replace guard := (evalWith_dite_pos limit).symm.trans guard
                  obtain ⟨tail, final⟩ := MBody.evalWith_lift_ok guard
                  obtain ⟨dp', _, tail⟩ := bind_eq_ok tail
                  obtain ⟨⟨_, _⟩, fail, tail⟩ := bind_eq_ok tail
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
                  have before := now.state.inv.withDepth dp'
                  exact ⟨final ▸ hqCh, H, before.trans (EnginePost.of_fail_depth_limit before.inv fail),
                    (fun _ h => nomatch h), (fun _ _ => FailureIn.of_plain (fail_depth_limit_plain fail))⟩
                · replace guard := (evalWith_dite_neg limit).symm.trans guard
                  obtain ⟨⟨_, _⟩, qCall, run, guard⟩ := bind_call_ok guard
                  have legal : AllReplies (LegalReply cl own) qCall := by
                    obtain ⟨_, rfl⟩ := hpre _ _ _ _ _ run
                    exact allReplies_suffix hqCh
                  obtain ⟨tail, final⟩ := MBody.evalWith_lift_ok guard
                  obtain ⟨dp', _, tail⟩ := bind_eq_ok tail
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
                  have before := now.state.inv.withDepth dp
                  obtain ⟨J, after, step⟩ := hConvC qCh hqCh before.inv l r belowL belowR
                    usableL usableR (atCursor_of run)
                  refine ⟨final ▸ legal, J, (before.trans after).trans (after.inv.withDepth dp'), ?_, ?_⟩
                  · intro val eq; subst eq; cases val <;> exact step
                  · intro f eq; subst eq; exact step
              obtain ⟨hqG, J, done, success, failure⟩ := checked
              cases reduced with
              | Err f =>
                obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
                cases Result.ok_injective call
                exact now.state.conv_error done (failure f rfl)
              | Ok st =>
                have result := success st rfl
                obtain ⟨s0, hs0, call⟩ := bind_lift_ok call
                cases st with
                | Done verdict =>
                  cases Result.ok_injective hs0
                  obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
                  cases Result.ok_injective call
                  exact now.state.converted all done result
                | Next s t =>
                  cases Result.ok_injective hs0
                  obtain ⟨p, q, first, second, bdP, bdQ, useP, useQ, back⟩ := result
                  have both := (LocalOrigin.join_allows_refines usableL usableR).1
                  have follow : ConvLink W H J u v s t a b p q :=
                    ⟨done.ghost.locals, fun d h =>
                      (LocalOrigin.join_allows_refines (useP d h) (useQ d h)).1, back⟩
                  apply ConvWalkResult.prepend _ follow
                  apply (now.state.advance done).conv_recur (eager := eager) (entry := entry)
                    (unfolded := unfolded) (e := e) (c := c) (trail := more) (hConvLoop0 qG hqG)
                    first second bdP bdQ (useP _ both) (useQ _ both) (fun k m => (all k m).advance done follow)
                  by_cases size : dst.s.vals.len ≥ dst.region_at
                  · rw [ite_eq_left size]
                    replace call := (evalWith_dite_pos size).symm.trans call
                    by_cases idle : core.option.Option.is_none dst.region = true
                    · rw [ite_eq_left idle]
                      replace call := (evalWith_dite_pos idle).symm.trans call
                      obtain ⟨⟨opened, next⟩, create, call⟩ := bind_lift_ok call
                      rw [create, bind_ok]
                      cases opened with
                      | true =>
                        replace call := (evalWith_dite_pos (p := true = true) rfl).symm.trans call
                        exact atCursor_of (MBody.evalWith_call_ok call)
                      | false =>
                        replace call := (evalWith_dite_neg (p := false = true) (by decide)).symm.trans call
                        exact atCursor_of (MBody.evalWith_call_ok call)
                    · rw [ite_eq_right idle]
                      exact atCursor_of (MBody.evalWith_call_ok ((evalWith_dite_neg idle).symm.trans call))
                  · rw [ite_eq_right size]
                    exact atCursor_of (MBody.evalWith_call_ok ((evalWith_dite_neg size).symm.trans call))
                | Unfolded s t =>
                  cases Result.ok_injective hs0
                  obtain ⟨p, q, first, second, bdP, bdQ, useP, useQ, back⟩ := result
                  have both := (LocalOrigin.join_allows_refines usableL usableR).1
                  have follow : ConvLink W H J u v s t a b p q :=
                    ⟨done.ghost.locals, fun d h =>
                      (LocalOrigin.join_allows_refines (useP d h) (useQ d h)).1, back⟩
                  apply ConvWalkResult.prepend _ follow
                  apply (now.state.advance done).conv_recur (eager := eager) (entry := entry)
                    (unfolded := true) (e := e) (c := c) (trail := more) (hConvLoop0 qG hqG)
                    first second bdP bdQ (useP _ both) (useQ _ both) (fun k m => (all k m).advance done follow)
                  by_cases size : dst.s.vals.len ≥ dst.region_at
                  · rw [ite_eq_left size]
                    replace call := (evalWith_dite_pos size).symm.trans call
                    by_cases idle : core.option.Option.is_none dst.region = true
                    · rw [ite_eq_left idle]
                      replace call := (evalWith_dite_pos idle).symm.trans call
                      obtain ⟨⟨opened, next⟩, create, call⟩ := bind_lift_ok call
                      rw [create, bind_ok]
                      cases opened with
                      | true =>
                        replace call := (evalWith_dite_pos (p := true = true) rfl).symm.trans call
                        exact atCursor_of (MBody.evalWith_call_ok call)
                      | false =>
                        replace call := (evalWith_dite_neg (p := false = true) (by decide)).symm.trans call
                        exact atCursor_of (MBody.evalWith_call_ok call)
                    · rw [ite_eq_right idle]
                      exact atCursor_of (MBody.evalWith_call_ok ((evalWith_dite_neg idle).symm.trans call))
                  · rw [ite_eq_right size]
                    exact atCursor_of (MBody.evalWith_call_ok ((evalWith_dite_neg size).symm.trans call))

end Layered.Nbe.Physical.PureTrial
