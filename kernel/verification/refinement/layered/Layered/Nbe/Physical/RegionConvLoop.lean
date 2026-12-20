import Layered.Nbe.Physical.RegionConversion

/-! # The conversion loop with movable operands -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {start en dst : nbe.Engine} {initial G H : Ghost}
  {x y : nbe.V} {owned : Bool} {a b : CVal} {answer : ConvAnswer}
  {trail : ConvTrail}

/-- The checked operands may have coalesced during evacuation. -/
def ConversionStep (W : World) (origin : LocalOrigin) (a b : CVal) (H : Ghost)
    (dst : nbe.Engine) (st : nbe.Step) : Prop :=
  match st with
  | .Done yes => yes = true → ConversionEvidence W H.locals origin a b
  | .Next u v | .Unfolded u v =>
    ∃ p q, ReadsVal (EngineRd dst) u p ∧ ReadsVal (EngineRd dst) v q ∧
      p.Below dst.d.val ∧ q.Below dst.d.val ∧
      UsableBy origin (H.handles.val u) ∧ UsableBy origin (H.handles.val v) ∧
      ∀ d, LocalsExtends (H.locals d.context) d.locals → origin.Allows d →
        (Derives W d (.conv p q) ∨ Derives W d (.conv q p)) →
        (Derives W d (.conv a b) ∨ Derives W d (.conv b a))

theorem conv_guard {reduce result} {unfolded : Bool} (spec : ConvClosureSpec W reduce)
    (valid : Inv W G Δ en) (left : ReadsVal (EngineRd en) x a) (right : ReadsVal (EngineRd en) y b)
    (lo : a.Below en.d.val) (hi : b.Below en.d.val)
    (useX : (G.handles.val x).Allows Δ) (useY : (G.handles.val y).Allows Δ)
    (call : nbe.Engine.guarded ({ call_once := reduce } : core.ops.function.FnOnce
      nbe.Engine.conv_inner.closure nbe.Engine ((core.result.Result nbe.Step nbe.Fail) × nbe.Engine))
      en (x, y, unfolded) = ok (result, dst)) :
    ∃ H, EnginePost W G Δ en dst H ∧
      (∀ s, result = .Ok s → ConversionStep W ((G.handles.val x).join (G.handles.val y)) a b H dst s) ∧
      (∀ err, result = .Err err → FailureIn W H Δ dst err) := by
  apply guarded_step_spec (P := ConversionStep W ((G.handles.val x).join (G.handles.val y)) a b)
    valid call
  · intro dp r next run
    obtain ⟨J, post, resultOK⟩ := spec (valid.withDepth dp).inv left right lo hi useX useY run
    exact ⟨J, post, (fun val eq => by subst eq; cases val <;> exact resultOK),
      (fun err eq => by subst eq; exact resultOK)⟩
  · intro _ _ st _ h
    cases st <;> exact h

theorem conv_loop {loop reduce} (spec : ConvLoop0Spec W loop)
    (reduceSpec : ConvClosureSpec W reduce) :
    ConvLoop0Spec W (nbe.Engine.conv_inner_loop0_open loop reduce) := by
  intro initial G Δ start en x y owned unfolded visited eager entry e c a b answer state
    left right lo hi useX useY seen call
  unfold nbe.Engine.conv_inner_loop0_open at call
  obtain ⟨eq, check, call⟩ := bind_eq_ok call
  cases eq with
  | true =>
    cases Result.ok_injective call
    have same : x = y := by
      unfold nbe.V.Insts.CoreCmpPartialEqV.eq at check
      exact of_decide_eq_true (Result.ok_injective check)
    subst y
    cases Reads.functional left right
    exact state.converted seen (.refl state.inv) (fun _ _ _ _ => .inl .convRefl)
  | false =>
    obtain ⟨⟨r, first⟩, compare, call⟩ := bind_eq_ok call
    obtain ⟨post, same, err, sound⟩ := Inv.of_same_closure state.inv left right compare
    cases r with
    | Err f =>
      cases Result.ok_injective call
      exact state.conv_error post (err f rfl)
    | Ok val =>
      cases same val rfl
      cases val with
      | true =>
        cases Result.ok_injective call
        exact state.converted seen (.refl state.inv)
          (fun _ _ _ _ => .inl (.convCong (.congClosure (sound rfl))))
      | false =>
        obtain ⟨⟨probe, mid⟩, charge, call⟩ := bind_eq_ok call
        have charged := charge_probe_step_spec state.inv charge
        cases probe with
        | Err f =>
          cases Result.ok_injective call
          exact state.conv_error charged (FailureIn.of_plain (charge_probe_err charge))
        | Ok _ =>
          obtain ⟨⟨resumed, u, v, pairs⟩, reset, call⟩ := bind_eq_ok call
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
          obtain ⟨_, order, call⟩ := bind_eq_ok call
          obtain ⟨key, pack, call⟩ := bind_eq_ok call
          have packed := pack_ordered_spec order pack
          obtain ⟨equal, lookup, call⟩ := bind_eq_ok call
          cases equal with
          | true =>
            cases Result.ok_injective call
            apply now.state.converted prior (.refl now.state.inv)
            intro _
            rcases packed with ⟨_, xy⟩ | ⟨_, yx⟩
            · exact is_equal_spec now.state.inv lookup xy l r
            · exact conv_evidence_comm usableR usableL (is_equal_spec now.state.inv lookup yx r l)
          | false =>
            obtain ⟨unequal, _, call⟩ := bind_eq_ok call
            cases unequal with
            | true =>
              cases Result.ok_injective call
              exact now.state.converted prior (.refl now.state.inv) (fun h => nomatch h)
            | false =>
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              obtain ⟨more, append, call⟩ := bind_eq_ok call
              have all : ∀ k ∈ more.data.val, VisitedPair W (EngineRd resumed) H u v a b k := by
                split at append
                · exact push_preserves append prior (VisitedPair.current l r usableL usableR packed)
                · cases Result.ok_injective append; exact prior
              obtain ⟨⟨reduced, dst⟩, guard, call⟩ := bind_eq_ok call
              obtain ⟨J, done, success, failure⟩ := conv_guard reduceSpec now.state.inv
                l r belowL belowR usableL usableR guard
              cases reduced with
              | Err f =>
                cases Result.ok_injective call
                exact now.state.conv_error done (failure f rfl)
              | Ok st =>
                have result := success st rfl
                obtain ⟨s0, hs0, call⟩ := bind_eq_ok call
                cases st with
                | Done verdict =>
                  cases Result.ok_injective hs0
                  cases Result.ok_injective call
                  exact now.state.converted all done result
                | Next s t =>
                  cases Result.ok_injective hs0
                  obtain ⟨p, q, first, second, bdP, bdQ, useP, useQ, back⟩ := result
                  have both := (LocalOrigin.join_allows_refines usableL usableR).1
                  have follow : ConvLink W H J u v s t a b p q :=
                    ⟨done.ghost.locals, fun d h =>
                      (LocalOrigin.join_allows_refines (useP d h) (useQ d h)).1, back⟩
                  have tail := (now.state.advance done).conv_recur (eager := eager) (entry := entry)
                    (unfolded := unfolded) (e := e) (c := c) (trail := more) spec first second bdP bdQ
                    (useP _ both) (useQ _ both) (fun k m => (all k m).advance done follow) call
                  exact tail.prepend follow
                | Unfolded s t =>
                  cases Result.ok_injective hs0
                  obtain ⟨p, q, first, second, bdP, bdQ, useP, useQ, back⟩ := result
                  have both := (LocalOrigin.join_allows_refines usableL usableR).1
                  have follow : ConvLink W H J u v s t a b p q :=
                    ⟨done.ghost.locals, fun d h =>
                      (LocalOrigin.join_allows_refines (useP d h) (useQ d h)).1, back⟩
                  have tail := (now.state.advance done).conv_recur (eager := eager) (entry := entry)
                    (unfolded := true) (e := e) (c := c) (trail := more) spec first second bdP bdQ
                    (useP _ both) (useQ _ both) (fun k m => (all k m).advance done follow) call
                  exact tail.prepend follow

end Layered.Nbe.Physical.Region
