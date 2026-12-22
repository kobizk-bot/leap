import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L012_0
import LeapRefinement.Transfer.Twin.NbeEngineExtra
set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Nbe.Physical

namespace ChainReplay
variable {P : nbe.Engine → Prop}
  (hHead : ∀ {e x y own q rest b e'}, P e → AllReplies (LegalReply pureClosures own) q →
    (Twin.Body.Kernel.nbe.Engine.same_head e x y).eval
      (Twin.Body.Kernel.nbe.Engine.same_head e x y).entry q = Result.ok ((b, e'), rest) →
    nbe.Engine.same_head e x y = Result.ok (b, e') ∧ P e')
  (hAbsent : ∀ {e n own q rest r}, P e → AllReplies (LegalReply pureClosures own) q →
    (Twin.Body.Kernel.nbe.Engine.absent_arguments e n).eval
      (Twin.Body.Kernel.nbe.Engine.absent_arguments e n).entry q = Result.ok (r, rest) →
    nbe.Engine.absent_arguments e n = Result.ok r)
  (hKept : ∀ {e x y b e'}, P e → nbe.Engine.absent_pair e x y = Result.ok (b, e') → P e')
include hHead hAbsent

private theorem absent_pair_src {en : nbe.Engine} {x y : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hwf : P en) (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.nbe.Engine.absent_pair en x y).eval
      (Twin.Body.Kernel.nbe.Engine.absent_pair en x y).entry q = Result.ok (r, rest)) :
    nbe.Engine.absent_pair en x y = Result.ok r := by
  rw [Twin.Body.Kernel.nbe.Engine.absent_pair.eq_body] at h
  unfold nbe.Engine.absent_pair
  obtain ⟨vw, hv, h⟩ := body_bind_lift_ok h
  obtain ⟨vx, hx, h⟩ := body_bind_lift_ok h
  obtain ⟨vw', hv', h⟩ := body_bind_lift_ok h
  obtain ⟨vy, hy, h⟩ := body_bind_lift_ok h
  nth_rw 1 [hv]
  rw [bind_ok, hx, bind_ok]
  nth_rw 1 [hv']
  rw [bind_ok, hy, bind_ok]
  cases vx with
  | Neutral hd sx =>
    cases vy with
    | Neutral _ sy =>
      cases hd with
      | Const n lv cls =>
        cases cls <;> try exact (body_lift_ok h).1
        obtain ⟨v, hview, h⟩ := body_bind_lift_ok h
        obtain ⟨len, hlen, h⟩ := body_bind_lift_ok h
        dsimp only
        nth_rw 1 [hview]
        rw [bind_ok, hlen, bind_ok]
        by_cases wide : len > 64#u32
        · rw [ite_eq_left wide]
          exact (body_lift_ok ((body_dite_pos wide).symm.trans h)).1
        replace h := (body_dite_neg wide).symm.trans h
        rw [ite_eq_right wide]
        obtain ⟨v1, hv1, h⟩ := body_bind_lift_ok h
        obtain ⟨len1, hl1, h⟩ := body_bind_lift_ok h
        obtain ⟨v2, hv2, h⟩ := body_bind_lift_ok h
        obtain ⟨len2, hl2, h⟩ := body_bind_lift_ok h
        nth_rw 1 [hv1]
        rw [bind_ok, hl1, bind_ok, hv2, bind_ok, hl2, bind_ok]
        by_cases diff : (len1 != len2) = true
        · rw [ite_eq_left diff]
          exact (body_lift_ok ((body_dite_pos diff).symm.trans h)).1
        replace h := (body_dite_neg diff).symm.trans h
        rw [ite_eq_right diff]
        obtain ⟨⟨same, e⟩, mid, run, h⟩ := body_bind_ok h
        obtain ⟨src, wf'⟩ := hHead hwf hq run
        rw [src, bind_ok]
        cases same
        · exact (body_lift_ok h).1
        obtain ⟨u, hu⟩ := body_prefix _ _ run
        obtain ⟨ret, _, ha, tail⟩ := body_bind_ok h
        have arg := hAbsent wf' (allReplies_suffix (hu ▸ hq)) ha
        change (do
          let (mask, e2) ← nbe.Engine.absent_arguments e n
          let res ← nbe.Engine.absent_pair_loop e2 sx sy mask 0#usize
          match res with
          | .inl a => Result.ok (false, a)
          | .inr a => Result.ok (true, a)) = Result.ok r
        change nbe.Engine.absent_arguments e n = Result.ok ret at arg
        rw [arg, bind_ok]
        exact (body_lift_ok tail).1
      | _ => exact (body_lift_ok h).1
    | _ => exact (body_lift_ok h).1
  | _ => exact (body_lift_ok h).1

include hKept

private theorem scan_src {en : nbe.Engine} {x y : nbe.V} {fuel i : Usize}
    {sx sy : U32} {next : Option (nbe.V × nbe.V)}
    {e1 e2 e3 : env.Environment} {c c1 c2 : synthetic.Context}
    {s s3 : Slice scope_backend.PackedNode} {s1 s4 : Slice (Array U32 2#usize)}
    {s2 s5 : Slice env.DeclMeta} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Sum (Bool × nbe.Engine) (nbe.Engine × nbe.V × nbe.V)}
    (hwf : P en) (hq : AllReplies (LegalReply pureClosures own) q)
    (h : let body := Twin.Body.Kernel.nbe.Engine.congruent_chain_loop0_loop0 en x y fuel sx sy next i
           e1 c s s1 s2 e2 c1 s3 s4 s5 e3 c2
         body.eval body.entry q = Result.ok (r, rest)) :
    nbe.Engine.congruent_chain_loop0_loop0 en x y fuel sx sy next i
      e1 c s s1 s2 e2 c1 s3 s4 s5 e3 c2 = Result.ok r ∧
      (∀ e a b, r = .inr (e, a, b) → P e) := by
  dsimp only at h
  rw [Twin.Body.Kernel.nbe.Engine.congruent_chain_loop0_loop0.eq_body] at h
  refine Body.mutual_spec (spec := fun _ (p : nbe.Engine × _ × _ × _ × _ × _ × _ × _ ×
      _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _) start out _ =>
      let (e, x, y, fuel, sx, sy, next, i, e1, c, s, s1, s2, e2, c1, s3, s4, s5, e3, c2) := p
      P e → AllReplies (LegalReply pureClosures own) start →
        nbe.Engine.congruent_chain_loop0_loop0 e x y fuel sx sy next i e1 c s s1 s2 e2 c1 s3 s4 s5 e3 c2 =
          Result.ok out ∧ (∀ e a b, out = .inr (e, a, b) → P e))
    _ ?_ () (en, x, y, fuel, sx, sy, next, i, e1, c, s, s1, s2, e2, c1, s3, s4, s5, e3, c2) q r rest h hwf hq
  intro _ ⟨e, x, y, fuel, sx, sy, next, i, e1, c, s, s1, s2, e2, c1, s3, s4, s5, e3, c2⟩ cc ih start out finish run wf legal
  dsimp only at run ⊢
  rw [nbe.Engine.congruent_chain_loop0_loop0.eq_def]
  obtain ⟨vw, hv, run⟩ := bind_lift_ok run
  obtain ⟨sl, hs, run⟩ := bind_lift_ok run
  nth_rw 1 [hv]
  rw [bind_ok]
  nth_rw 1 [hs]
  rw [bind_ok]
  obtain ⟨step, mid, stepRun, tail⟩ := MBody.evalWith_bind_ok run
  by_cases hi : i < sl.len
  case neg =>
    replace stepRun := (evalWith_dite_neg hi).symm.trans stepRun
    simp only [hi, ↓reduceIte]
    obtain ⟨st, _⟩ := MBody.evalWith_lift_ok stepRun
    rw [st, bind_ok]
    cases next with
    | none =>
      cases Result.ok_injective st
      cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
      exact ⟨rfl, fun _ _ _ he => by cases he⟩
    | some p =>
      cases Result.ok_injective st
      cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
      exact ⟨rfl, fun _ _ _ he => by cases he; exact wf⟩
  replace stepRun := (evalWith_dite_pos hi).symm.trans stepRun
  simp only [hi, ↓reduceIte]
  obtain ⟨v1, hv1, stepRun⟩ := bind_lift_ok stepRun
  obtain ⟨sa, hsa, stepRun⟩ := bind_lift_ok stepRun
  obtain ⟨a, ha, stepRun⟩ := bind_lift_ok stepRun
  obtain ⟨v2, hv2, stepRun⟩ := bind_lift_ok stepRun
  obtain ⟨sb, hsb, stepRun⟩ := bind_lift_ok stepRun
  obtain ⟨b, hb, stepRun⟩ := bind_lift_ok stepRun
  obtain ⟨ne, hne, stepRun⟩ := bind_lift_ok stepRun
  nth_rw 1 [hv1]
  rw [bind_ok, hsa, bind_ok, ha, bind_ok, hv2, bind_ok, hsb, bind_ok, hb, bind_ok, hne, bind_ok]
  obtain ⟨choice, cut, choose, follow⟩ := MBody.evalWith_bind_ok stepRun
  have choiceSpec :
      (if ne then do
          let (hit, e') ← nbe.Engine.absent_pair e a b
          let d : Sum (nbe.Engine × Option (nbe.V × nbe.V)) (Bool × nbe.Engine) ←
            if hit then Result.ok (.inl (e', next))
            else if core.option.Option.is_some next then Result.ok (.inr (false, e'))
            else Result.ok (.inl (e', some (a, b)))
          match d with
          | .inl _ => Result.ok d
          | .inr _ => Result.ok d
        else Result.ok (.inl (e, next))) = Result.ok choice ∧
        AllReplies (LegalReply pureClosures own) cut ∧
        (∀ e' o, choice = .inl (e', o) → P e') := by
    cases ne
    · obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok choose
      cases Result.ok_injective eq
      exact ⟨rfl, legal, fun _ _ he => by cases he; exact wf⟩
    obtain ⟨⟨hit, e'⟩, q', hr, last⟩ := MBody.evalWith_bind_ok choose
    have hr' := MBody.evalWith_ofBody_ok hr
    have src := absent_pair_src hHead hAbsent wf legal hr'
    obtain ⟨_, hu⟩ := body_prefix _ _ hr'
    obtain ⟨lastEq, rfl⟩ := MBody.evalWith_lift_ok last
    have wf' := hKept wf src
    refine ⟨?_, allReplies_suffix (hu ▸ legal), ?_⟩
    · simp only [↓reduceIte, src, bind_ok]; exact lastEq
    · obtain ⟨d, hd, heq⟩ := bind_eq_ok lastEq
      cases hit <;> cases next <;> cases Result.ok_injective hd <;> cases Result.ok_injective heq <;>
        intro e2 o he <;> cases he <;> exact wf'
  obtain ⟨hchoice, hlegal, kept⟩ := choiceSpec
  erw [hchoice, bind_ok]
  obtain ⟨final, rfl⟩ := MBody.evalWith_lift_ok follow
  erw [final, bind_ok]
  rcases choice with ⟨e', o⟩ | ⟨v, e'⟩
  · have wf' := kept e' o rfl
    obtain ⟨_, _, final⟩ := bind_eq_ok final
    cases Result.ok_injective final
    exact ih () _ _ _ _ (MBody.evalWith_call_ok tail) wf' hlegal
  · cases Result.ok_injective final
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    exact ⟨rfl, fun _ _ _ he => by cases he⟩

theorem congruent_chain_src {en : nbe.Engine} {x y : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hwf : P en) (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).eval
      (Twin.Body.Kernel.nbe.Engine.congruent_chain en x y).entry q = Result.ok (r, rest)) :
    nbe.Engine.congruent_chain en x y = Result.ok r := by
  rw [Twin.Body.Kernel.nbe.Engine.congruent_chain.eq_body,
    Twin.Body.Kernel.nbe.Engine.congruent_chain_loop0.eq_body] at h
  unfold nbe.Engine.congruent_chain
  refine Body.mutual_spec (spec := fun _ (p : nbe.Engine × nbe.V × nbe.V × Usize × env.Environment × synthetic.Context)
      start out _ =>
      let (e, x, y, fuel, env', ctx) := p
      P e →
        AllReplies (LegalReply pureClosures own) start →
        nbe.Engine.congruent_chain_loop0 e x y fuel env' ctx = Result.ok out)
    _ ?_ () (en, x, y, alloc.vec.Vec.len en.s.vals, en.env, en.context) q r rest h
    hwf hq
  intro _ ⟨e, x, y, fuel, ev, ctx⟩ cc ih start out finish run frame legal
  dsimp only at run ⊢
  rw [nbe.Engine.congruent_chain_loop0.eq_def]
  obtain ⟨ne, hne, run⟩ := bind_lift_ok run
  rw [hne, bind_ok]
  cases ne
  · exact (MBody.evalWith_lift_ok run).1
  simp only [↓reduceIte]
  by_cases hz : fuel = 0#usize
  · rw [ite_eq_left hz]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_pos hz).symm.trans run)).1
  replace run := (evalWith_dite_neg hz).symm.trans run
  rw [ite_eq_right hz]
  obtain ⟨fuel1, hf, run⟩ := bind_lift_ok run
  obtain ⟨vw, hv, run⟩ := bind_lift_ok run
  obtain ⟨vx, hx, run⟩ := bind_lift_ok run
  obtain ⟨vw', hv', run⟩ := bind_lift_ok run
  obtain ⟨vy, hy, run⟩ := bind_lift_ok run
  rw [hf, bind_ok]
  nth_rw 1 [hv]
  rw [bind_ok, hx, bind_ok, hv', bind_ok, hy, bind_ok]
  cases vx with
  | Neutral _ sx =>
    cases vy with
    | Neutral _ sy =>
      obtain ⟨⟨same, e'⟩, mid, sh, run⟩ := MBody.evalWith_bind_ok run
      have headRun := MBody.evalWith_ofBody_ok sh
      obtain ⟨src, frame'⟩ := hHead frame legal headRun
      dsimp only
      rw [src, bind_ok]
      cases same
      · exact (MBody.evalWith_lift_ok run).1
      obtain ⟨u, hu⟩ := body_prefix _ _ headRun
      have legal' : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ legal)
      obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
      obtain ⟨len, hl, run⟩ := bind_lift_ok run
      obtain ⟨v2, hv2, run⟩ := bind_lift_ok run
      obtain ⟨len2, hl2, run⟩ := bind_lift_ok run
      change (do
        let va ← e'.view
        let la ← va.spine_len sx
        let vb ← e'.view
        let lb ← vb.spine_len sy
        if la != lb then Result.ok (false, e') else
          let result ← nbe.Engine.congruent_chain_loop0_loop0 e' x y fuel1 sx sy none 0#usize ev ctx
            e.packed e.extra e.decl_meta e.env e.context e'.packed e'.extra e'.decl_meta e'.env e'.context
          match result with
          | .inl p => Result.ok p
          | .inr t => let (z, a, b) := t
                      nbe.Engine.congruent_chain_loop0 z a b fuel1 ev ctx) = Result.ok out
      dsimp only at hv1 hv2
      nth_rw 1 [hv1]
      rw [bind_ok, hl, bind_ok, hv2, bind_ok, hl2, bind_ok]
      by_cases diff : (len != len2) = true
      · rw [ite_eq_left diff]
        exact (MBody.evalWith_lift_ok ((evalWith_dite_pos diff).symm.trans run)).1
      replace run := (evalWith_dite_neg diff).symm.trans run
      rw [ite_eq_right diff]
      obtain ⟨answer, cut, scan, tail⟩ := MBody.evalWith_bind_ok run
      have scanRun := MBody.evalWith_ofBody_ok scan
      obtain ⟨found, kept⟩ := scan_src hHead hAbsent hKept frame' legal' scanRun
      rw [found, bind_ok]
      rcases answer with p | ⟨e'', a, b⟩
      · exact (MBody.evalWith_lift_ok tail).1
      obtain ⟨_, hcut⟩ := body_prefix _ _ scanRun
      exact ih () _ _ _ _ (MBody.evalWith_call_ok tail) (kept _ _ _ rfl) (allReplies_suffix (hcut ▸ legal'))
    | _ => exact (MBody.evalWith_lift_ok run).1
  | _ => exact (MBody.evalWith_lift_ok run).1
end ChainReplay
end Layered.Nbe.Physical
