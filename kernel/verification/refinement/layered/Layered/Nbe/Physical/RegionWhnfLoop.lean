import Layered.Nbe.Physical.RegionReduction

/-! # The reduction loop with a movable cursor -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {start en dst : nbe.Engine} {initial G H : Ghost}
  {cur next : nbe.V} {owned : Bool} {a b : CVal} {answer : WalkAnswer}
  {trail : WhnfTrail}

theorem finish_step {scan : Bool} (state : WalkState W Δ start initial owned en G)
    (read : ReadsVal (EngineRd en) cur a) (neutral : a.IsNeutral)
    (prior : TrailOK W G en cur a trail.data.val)
    (post : EnginePost W G Δ en dst H) (target : ReadsVal (EngineRd dst) next b)
    (bound : ScopedBy a.Below b) (use : UsableBy (G.handles.val cur) (H.handles.val next))
    (ev : Evidence W H.locals (G.handles.val cur) (.whnf a b))
    (call : (if scan then ok (core.result.Result.Ok next, dst, owned, trail)
      else do
        let more ← smallvec.SmallVec.push (ArrayT8.Insts.SmallvecArray nbe.V) trail cur
        ok (.Ok next, dst, owned, more)) = ok answer) :
    WalkResult W Δ start initial G cur a answer := by
  cases scan with
  | true =>
    cases Result.ok_injective call
    exact ⟨H, state.advance post, post.ghost.locals, b, target, bound, use, ev,
      prior.advance post bound use ev⟩
  | false =>
    obtain ⟨nodes, push, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨H, state.advance post, post.ghost.locals, b, target, bound, use, ev,
      prior.afterStep post read neutral bound use ev (.inr push)⟩

theorem whnf_loop {loop reduce} (spec : WhnfWalkLoop0Spec W loop)
    (reduceSpec : StepSpec W reduce) :
    WhnfWalkLoop0Spec W (nbe.Engine.whnf_walk_inner_loop0_open loop reduce) := by
  intro initial G Δ start en arg cur tortoise scan owned power steps entry trail e c
    slot hd sp a answer state hit neutral read below allows live prior call
  unfold nbe.Engine.whnf_walk_inner_loop0_open at call
  obtain ⟨memo, lookup, call⟩ := bind_eq_ok call
  cases memo with
  | some target =>
    cases Result.ok_injective call
    obtain ⟨b, targetRead, scope, use, ev⟩ := state.inv.lookupWhnf hit neutral read lookup
    exact ⟨G, state, fun _ _ _ h => h, b, targetRead, scope, use, ev,
      prior.advance (.refl state.inv) scope use ev⟩
  | none =>
    obtain ⟨gate, hs2, call⟩ := bind_eq_ok call
    have check : gate = .inl en.known ∨ ∃ ans, gate = .inr ans ∧
        WalkResult W Δ start initial G cur a ans := by
      cases scan with
      | false => exact .inl (Result.ok_injective hs2).symm
      | true =>
        obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨v3, -, hs2⟩ := bind_eq_ok hs2
        cases v3 <;> try exact .inl (Result.ok_injective hs2).symm
        rename_i hd3 sp3
        cases hd3 <;> try exact .inl (Result.ok_injective hs2).symm
        rename_i n3 l3 c3
        cases c3 <;> try exact .inl (Result.ok_injective hs2).symm
        obtain ⟨b, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs3
          cases Result.ok_injective hs3
          exact .inl (Result.ok_injective hs2).symm
        | true =>
          simp only [↓reduceIte] at hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨len, -, hs3⟩ := bind_eq_ok hs3
          split at hs3
          · obtain ⟨s4, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            split at hs3
            · obtain ⟨⟨rp, en1⟩, hprobe, hs3⟩ := bind_eq_ok hs3
              have hpp := Inv.of_charge_probe state.inv hprobe
              cases rp with
              | Ok _ =>
                cases Result.ok_injective hs3
                exact .inr ⟨_, (Result.ok_injective hs2).symm, (state.advance hpp).success
                  (read.mono hpp.ext) (prior.advance hpp (fun _ h => h) (LocalOrigin.Refines.refl _)
                    (fun _ _ _ => .whnfRefl))⟩
              | Err err =>
                cases Result.ok_injective hs3
                exact .inr ⟨_, (Result.ok_injective hs2).symm, state.failure hpp
                  (FailureIn.of_plain (charge_probe_err hprobe))⟩
            · cases Result.ok_injective hs3
              exact .inr ⟨_, (Result.ok_injective hs2).symm, state.success read prior⟩
          · cases Result.ok_injective hs3
            exact .inl (Result.ok_injective hs2).symm
    rcases check with rfl | ⟨ans, rfl, done⟩
    case inr => cases Result.ok_injective call; exact done
    obtain ⟨⟨mid, nodes, x, y⟩, reset, call⟩ := bind_eq_ok call
    obtain ⟨H, now, prior'⟩ := resume_whnf state read live prior reset
    apply WalkResult.copy (next := x) (H := H) _ now.grows now.left.1
    have current := now.left.read read
    have tag : a.IsNeutral := read.isNeutral_of_slot (head := hd) (spine := sp)
      (by simp [Rd.slotVal, hit, neutral])
    have depth : a.Below mid.d.val := by rw [now.depth]; exact below
    have usable : (H.handles.val x).Allows Δ := by rw [now.left.1]; exact allows
    obtain ⟨⟨result, dst⟩, run, call⟩ := bind_eq_ok call
    obtain ⟨J, post, resultOK⟩ := reduceSpec now.state.inv current depth usable run
    cases result with
    | Err err =>
      cases Result.ok_injective call
      exact now.state.failure post resultOK
    | Ok val =>
      cases val with
      | none =>
        exact finish_step (scan := scan) (next := x) now.state current tag prior' post
          (current.mono post.ext) (fun _ h => h)
          (by rw [post.ghost.valOrigin current]; exact LocalOrigin.Refines.refl _)
          (fun _ _ _ => .whnfRefl) call
      | some z =>
        obtain ⟨b, target, scope, use, ev⟩ := resultOK
        have wh : Evidence W J.locals (H.handles.val x) (.whnf a b) :=
          fun d ls ok => .whnfStep (ev d ls ok) .whnfRefl
        obtain ⟨_, view, call⟩ := bind_eq_ok call
        obtain ⟨raw, atZ, call⟩ := bind_eq_ok call
        obtain ⟨_, _, _, atSlot⟩ := view_val_spec view atZ
        obtain ⟨isNeu, checkTag, call⟩ := bind_eq_ok call
        cases isNeu with
        | false =>
          exact finish_step (scan := scan) now.state current tag prior' post target scope use wh call
        | true =>
          have tagZ : b.IsNeutral := by
            cases raw <;> cases Result.ok_injective checkTag
            exact target.isNeutral_of_slot atSlot
          obtain ⟨cycle, _, call⟩ := bind_eq_ok call
          cases cycle with
          | true =>
            simp only [↓reduceIte] at call
            split at call
            · obtain ⟨_, _, call⟩ := bind_eq_ok call
              obtain ⟨⟨f, _⟩, fail, call⟩ := bind_eq_ok call
              cases Result.ok_injective call
              have aborted : EnginePost W J Δ dst { dst with aborted := true } J :=
                post.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl post.inv.trialEvals
              exact now.state.failure (post.trans (aborted.trans (EnginePost.of_fail aborted.inv fail)))
                (FailureIn.of_plain (fail_from_diag_plain fail))
            · obtain ⟨limited, _, call⟩ := bind_eq_ok call
              cases limited with
              | false =>
                obtain ⟨_, _, call⟩ := bind_eq_ok call
                obtain ⟨⟨f, _⟩, fail, call⟩ := bind_eq_ok call
                cases Result.ok_injective call
                exact now.state.failure (post.trans (EnginePost.of_fail post.inv fail))
                  (FailureIn.of_plain (fail_from_diag_plain fail))
              | true =>
                obtain ⟨budget, _, call⟩ := bind_eq_ok call
                have stopped : EnginePost W J Δ dst { dst with budget } J :=
                  post.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl post.inv.trialEvals
                obtain ⟨⟨beat, _⟩, hb, call⟩ := bind_eq_ok call
                have checked := post.trans (stopped.trans (Inv.of_heartbeat stopped.inv hb))
                cases beat with
                | Ok _ =>
                  obtain ⟨_, _, call⟩ := bind_eq_ok call
                  obtain ⟨⟨f, _⟩, fail, call⟩ := bind_eq_ok call
                  cases Result.ok_injective call
                  exact now.state.failure (checked.trans (EnginePost.of_fail checked.inv fail))
                    (FailureIn.of_plain (fail_from_diag_plain fail))
                | Err err =>
                  cases Result.ok_injective call
                  exact now.state.failure checked (FailureIn.of_plain (heartbeat_err hb))
          | false =>
            obtain ⟨more, append, call⟩ := bind_eq_ok call
            have includeNode : more = nodes ∨ smallvec.SmallVec.push
                (ArrayT8.Insts.SmallvecArray nbe.V) nodes x = ok more := by
              split at append
              · exact .inl (Result.ok_injective append).symm
              · exact .inr append
            have nextTrail := prior'.afterStep post current tag scope use wh includeNode
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            obtain ⟨⟨t, p, count⟩, choose, call⟩ := bind_eq_ok call
            have nextLive : ((EngineRd dst).slotVal t).isSome := by
              split at choose
              · obtain ⟨_, _, choose⟩ := bind_eq_ok choose
                cases Result.ok_injective choose
                exact ReadsVal.isSome target
              · cases Result.ok_injective choose
                obtain ⟨_, _, _, seen⟩ := now.right
                exact ReadsVal.isSome (seen.mono post.ext)
            have tail := (now.state.advance post).whnf_recur (arg := arg) (scan := scan)
              (entry := entry) (power := p) (steps := count) (e := e) (c := c) spec target tagZ
              (by rw [post.sameD]; exact scope _ depth) (use _ usable) nextLive nextTrail call
            exact tail.prepend post.ghost.locals scope use wh

end Layered.Nbe.Physical.Region
