import Layered.Nbe.Physical.RegionReplay

/-! # Replaying the WHNF loop with the host reply cursor -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical

open Region

private noncomputable abbrev whnfWalkLoop0Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_inner_loop0.member

theorem whnf_walk_loop0_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hStep : ∀ q, AllReplies (LegalReply cl own) q →
      StepSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index) q (x1, x2, x3)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkLoop0Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_inner_loop0.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkLoop0Spec W (fun cur en arg scan owned trail entry tortoise power steps e c =>
        atCursor (fun x => (whnfWalkLoop0Member x).evalWith cc (whnfWalkLoop0Member x).entry) q
          (cur, en, arg, scan, owned, trail, entry, tortoise, power, steps, e, c)) := by
  intro q hleg initial G Δ start en arg cur tortoise scan owned power steps entry trail e c
    slot hd sp a answer state hit neutral read below allows live prior run
  obtain ⟨rest, call⟩ := of_atCursor run
  dsimp only [whnfWalkLoop0Member] at call
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_inner_loop0.member.eq_body] at call
  obtain ⟨memo, lookup, nextCall⟩ := bind_lift_ok call
  clear call
  cases memo with
  | some target =>
    obtain ⟨call, -⟩ := MBody.evalWith_lift_ok nextCall
    cases Result.ok_injective call
    obtain ⟨b, targetRead, scope, use, ev⟩ := state.inv.lookupWhnf hit neutral read lookup
    exact ⟨G, state, fun _ _ _ h => h, b, targetRead, scope, use, ev,
      prior.advance (.refl state.inv) scope use ev⟩
  | none =>
    obtain ⟨s2, qg, hg, call⟩ := MBody.evalWith_bind_ok nextCall
    clear nextCall
    have hgate : (s2 = .inl en.known ∧ qg = q) ∨
        ∃ ans, s2 = .inr ans ∧ WalkResult W Δ start initial G cur a ans := by
      cases scan with
      | false =>
        rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hg
        obtain ⟨hgv, hgq⟩ := MBody.evalWith_lift_ok hg
        exact .inl ⟨(Result.ok_injective hgv).symm, hgq⟩
      | true =>
        rw [evalWith_dite_pos (p := (true = true)) rfl] at hg
        obtain ⟨_, -, hg⟩ := bind_lift_ok hg
        obtain ⟨v3, -, hg⟩ := bind_lift_ok hg
        cases v3 <;> try (obtain ⟨hgv, hgq⟩ := MBody.evalWith_lift_ok hg
                          exact .inl ⟨(Result.ok_injective hgv).symm, hgq⟩)
        rename_i hd3 sp3
        cases hd3 <;> try (obtain ⟨hgv, hgq⟩ := MBody.evalWith_lift_ok hg
                           exact .inl ⟨(Result.ok_injective hgv).symm, hgq⟩)
        rename_i n3 l3 c3
        cases c3 <;> try (obtain ⟨hgv, hgq⟩ := MBody.evalWith_lift_ok hg
                          exact .inl ⟨(Result.ok_injective hgv).symm, hgq⟩)
        obtain ⟨b, -, hg⟩ := bind_lift_ok hg
        obtain ⟨s3, q3, h3a, h3b⟩ := MBody.evalWith_bind_ok hg
        obtain ⟨h3bv, h3bq⟩ := MBody.evalWith_lift_ok h3b
        cases b with
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h3a
          obtain ⟨h3av, h3aq⟩ := MBody.evalWith_lift_ok h3a
          cases Result.ok_injective h3av
          exact .inl ⟨(Result.ok_injective h3bv).symm, h3bq.trans h3aq⟩
        | true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at h3a
          obtain ⟨_, -, h3a⟩ := bind_lift_ok h3a
          obtain ⟨len, -, h3a⟩ := bind_lift_ok h3a
          by_cases hlen : len = 1#u32
          · rw [evalWith_dite_pos (p := (len = 1#u32)) hlen] at h3a
            obtain ⟨_, -, h3a⟩ := bind_lift_ok h3a
            obtain ⟨s4, -, h3a⟩ := bind_lift_ok h3a
            by_cases hred : s4.red = nbe.NONE
            · rw [evalWith_dite_pos (p := (s4.red = nbe.NONE)) hred] at h3a
              obtain ⟨⟨rp, en1⟩, qp, hcp, h3a⟩ := bind_body_ok h3a
              have hpp := charge_probe_specP state.inv (bodyAt_of hcp)
              obtain ⟨h3a, -⟩ := MBody.evalWith_lift_ok h3a
              cases rp with
              | Ok _ =>
                cases Result.ok_injective h3a
                exact .inr ⟨_, (Result.ok_injective h3bv).symm, (state.advance hpp).success
                  (read.mono hpp.ext) (prior.advance hpp (fun _ h => h) (LocalOrigin.Refines.refl _)
                    (fun _ _ _ => .whnfRefl))⟩
              | Err e2 =>
                cases Result.ok_injective h3a
                exact .inr ⟨_, (Result.ok_injective h3bv).symm, state.failure hpp
                  (FailureIn.of_plain (charge_probe_errP (bodyAt_of hcp)))⟩
            · rw [evalWith_dite_neg (p := (s4.red = nbe.NONE)) hred] at h3a
              obtain ⟨h3a, -⟩ := MBody.evalWith_lift_ok h3a
              cases Result.ok_injective h3a
              exact .inr ⟨_, (Result.ok_injective h3bv).symm, state.success read prior⟩
          · rw [evalWith_dite_neg (p := (len = 1#u32)) hlen] at h3a
            obtain ⟨h3av, h3aq⟩ := MBody.evalWith_lift_ok h3a
            cases Result.ok_injective h3av
            exact .inl ⟨(Result.ok_injective h3bv).symm, h3bq.trans h3aq⟩
    rcases hgate with ⟨rfl, rfl⟩ | ⟨ans, rfl, done⟩
    case inr =>
      obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
      cases Result.ok_injective call
      exact done
    obtain ⟨⟨mid, nodes, x, y⟩, reset, call⟩ := bind_lift_ok call
    obtain ⟨H, now, prior'⟩ := resume_whnf state read live prior reset
    apply WalkResult.copy (next := x) (H := H) _ now.grows now.left.1
    have current := now.left.read read
    have tag : a.IsNeutral := read.isNeutral_of_slot (head := hd) (spine := sp)
      (by simp [Rd.slotVal, hit, neutral])
    have depth : a.Below mid.d.val := by rw [now.depth]; exact below
    have usable : (H.handles.val x).Allows Δ := by rw [now.left.1]; exact allows
    obtain ⟨⟨result, dst⟩, reply, run, call⟩ := bind_call_ok call
    have legal : AllReplies (LegalReply cl own) reply := by
      obtain ⟨_, rfl⟩ := hpre _ _ _ _ _ run
      exact allReplies_suffix hleg
    obtain ⟨J, post, resultOK⟩ := hStep _ hleg now.state.inv current depth usable (atCursor_of run)
    cases result with
    | Err err =>
      obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
      cases Result.ok_injective call
      exact now.state.failure post resultOK
    | Ok val =>
      cases val with
      | none =>
        obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
        exact finish_step (scan := scan) (next := x) now.state current tag prior' post
          (current.mono post.ext) (fun _ h => h)
          (by rw [post.ghost.valOrigin current]; exact LocalOrigin.Refines.refl _)
          (fun _ _ _ => .whnfRefl) call
      | some z =>
        obtain ⟨b, target, scope, use, ev⟩ := resultOK
        have wh : Evidence W J.locals (H.handles.val x) (.whnf a b) :=
          fun d ls ok => .whnfStep (ev d ls ok) .whnfRefl
        obtain ⟨_, view, call⟩ := bind_lift_ok call
        obtain ⟨raw, atZ, call⟩ := bind_lift_ok call
        obtain ⟨_, _, _, atSlot⟩ := view_val_spec view atZ
        obtain ⟨isNeu, checkTag, call⟩ := bind_lift_ok call
        cases isNeu with
        | false =>
          replace call := (evalWith_dite_neg (p := false = true) (by decide)).symm.trans call
          obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
          exact finish_step (scan := scan) now.state current tag prior' post target scope use wh call
        | true =>
          have tagZ : b.IsNeutral := by
            cases raw <;> cases Result.ok_injective checkTag
            exact target.isNeutral_of_slot atSlot
          replace call := (evalWith_dite_pos (p := true = true) rfl).symm.trans call
          obtain ⟨cycle, _, call⟩ := bind_lift_ok call
          cases cycle with
          | true =>
            replace call := (evalWith_dite_pos (p := true = true) rfl).symm.trans call
            by_cases probing : core.option.Option.is_some dst.probe = true
            · replace call := (evalWith_dite_pos probing).symm.trans call
              obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              obtain ⟨⟨f, _⟩, fail, call⟩ := bind_eq_ok call
              cases Result.ok_injective call
              have aborted : EnginePost W J Δ dst { dst with aborted := true } J :=
                post.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl post.inv.trialEvals
              exact now.state.failure (post.trans (aborted.trans (EnginePost.of_fail aborted.inv fail)))
                (FailureIn.of_plain (fail_from_diag_plain fail))
            · replace call := (evalWith_dite_neg probing).symm.trans call
              obtain ⟨limited, _, call⟩ := bind_lift_ok call
              cases limited with
              | false =>
                replace call := (evalWith_dite_neg (p := false = true) (by decide)).symm.trans call
                obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
                obtain ⟨_, _, call⟩ := bind_eq_ok call
                obtain ⟨⟨f, _⟩, fail, call⟩ := bind_eq_ok call
                cases Result.ok_injective call
                exact now.state.failure (post.trans (EnginePost.of_fail post.inv fail))
                  (FailureIn.of_plain (fail_from_diag_plain fail))
              | true =>
                replace call := (evalWith_dite_pos (p := true = true) rfl).symm.trans call
                obtain ⟨budget, _, call⟩ := bind_lift_ok call
                have stopped : EnginePost W J Δ dst { dst with budget } J :=
                  post.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl post.inv.trialEvals
                obtain ⟨⟨beat, _⟩, _, hb, call⟩ := bind_body_ok call
                obtain ⟨call, -⟩ := MBody.evalWith_lift_ok call
                have checked := post.trans (stopped.trans (Inv.of_heartbeatP stopped.inv (bodyAt_of hb)))
                cases beat with
                | Ok _ =>
                  obtain ⟨_, _, call⟩ := bind_eq_ok call
                  obtain ⟨⟨f, _⟩, fail, call⟩ := bind_eq_ok call
                  cases Result.ok_injective call
                  exact now.state.failure (checked.trans (EnginePost.of_fail checked.inv fail))
                    (FailureIn.of_plain (fail_from_diag_plain fail))
                | Err err =>
                  cases Result.ok_injective call
                  exact now.state.failure checked (FailureIn.of_plain (heartbeat_errP (bodyAt_of hb)))
          | false =>
            replace call := (evalWith_dite_neg (p := false = true) (by decide)).symm.trans call
            obtain ⟨more, append, call⟩ := bind_lift_ok call
            have includeNode : more = nodes ∨ smallvec.SmallVec.push
                (ArrayT8.Insts.SmallvecArray nbe.V) nodes x = ok more := by
              split at append
              · exact .inl (Result.ok_injective append).symm
              · exact .inr append
            have nextTrail := prior'.afterStep post current tag scope use wh includeNode
            obtain ⟨_, _, call⟩ := bind_lift_ok call
            obtain ⟨⟨t, p, count⟩, choose, call⟩ := bind_lift_ok call
            have nextLive : ((EngineRd dst).slotVal t).isSome := by
              split at choose
              · obtain ⟨_, _, choose⟩ := bind_eq_ok choose
                cases Result.ok_injective choose
                exact ReadsVal.isSome target
              · cases Result.ok_injective choose
                obtain ⟨_, _, _, seen⟩ := now.right
                exact ReadsVal.isSome (seen.mono post.ext)
            apply WalkResult.prepend _ post.ghost.locals scope use wh
            apply (now.state.advance post).whnf_recur (arg := arg) (scan := scan)
              (entry := entry) (power := p) (steps := count) (e := e) (c := c) (hLoop _ legal) target tagZ
              (by rw [post.sameD]; exact scope _ depth) (use _ usable) nextLive nextTrail
            by_cases scanning : scan = true
            · rw [ite_eq_left scanning]
              exact atCursor_of (MBody.evalWith_call_ok ((evalWith_dite_pos scanning).symm.trans call))
            rw [ite_eq_right scanning]
            replace call := (evalWith_dite_neg scanning).symm.trans call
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

end Layered.Nbe.Physical
