import Layered.Nbe.Physical.WhnfTrial
import Layered.Nbe.Physical.RegionLookup

/-! # Dispatch and return of weak head reduction

An active frame may supply the memo hit. Observation requires an idle
engine. The ordinary walk is valid both in a frame and outside it. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem close_whnf {W G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Fail} (idle : en.in_whnf ≠ true)
    (hbody : WhnfResult W G Δ en en' v a r) :
    WhnfResult W G Δ en { en' with in_whnf := false } v a r := by
  obtain ⟨G', post, hres⟩ := hbody
  refine ⟨G', post.controlAfter rfl post.inv.trialEvals
    (fun h => False.elim (idle h)) post.effect.active, ?_⟩
  cases r with
  | Err _ => exact FailureIn.of_rd_failure (en := en') rfl rfl hres
  | Ok _ => exact hres

private theorem walk_result {W G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Fail}
    (post : EnginePost W G Δ en { en with in_whnf := true } G)
    (hbody : WhnfResult W G Δ { en with in_whnf := true } en' v a r) :
    WhnfResult W G Δ en en' v a r := by
  obtain ⟨G', tail, result⟩ := hbody
  exact ⟨G', post.trans tail, result⟩

private theorem inactive {en : nbe.Engine} {b : Bool}
    (test : nbe.region.Engine.in_region { en with in_whnf := true } = ok b)
    (off : b ≠ true) : en.region = none := by
  cases Result.ok_injective test
  cases h : en.region with
  | none => rfl
  | some _ => exact False.elim (off (by simp [h, core.option.Option.is_some]))

theorem whnf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    WhnfSpec W (Proof.Core.whnf (Proof.Core.body fs)) := by
  rw [Proof.Core.whnf.eq_body]
  intro G Δ en en' v a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.whnf.body] at h
  obtain ⟨vw, hvw, h1⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h2⟩ := bind_eq_ok h1
  obtain ⟨slot, hget, hslVal, hsv⟩ := view_val_spec hvw hv2
  obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
  cases v2 with
  | Neutral hd sp =>
    cases Result.ok_injective hb
    simp only [↓reduceIte] at h3
    obtain ⟨memo, hit, h4⟩ := bind_eq_ok h3
    cases memo with
    | some w =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
      exact ⟨G, .refl hinv, hinv.lookupWhnf hget hslVal hread hit⟩
    | none =>
      dsimp only at h4
      by_cases hin : en.in_whnf = true
      · simp only [hin, ↓reduceIte] at h4
        exact hc.whnf_walk hinv hget hslVal hread hbel hallow h4
      · simp only [hin, Bool.false_eq_true, ↓reduceIte] at h4
        have start : EnginePost W G Δ en { en with in_whnf := true } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
            (eff := .growth (.refl _) (trial := fun _ _ => ⟨rfl, rfl, rfl⟩))
        have orig : { en with in_whnf := false } = en := by
          rw [← Bool.eq_false_iff.mpr hin]
        have inv0 : Inv W G Δ { en with in_whnf := false } := orig.symm ▸ hinv
        have hwalkTail : ∀ (hcall : (do
            let (result, self1) ← Proof.Core.whnf_walk fs { en with in_whnf := true } v false
            ok (result, { self1 with in_whnf := false })) = ok (r, en')),
            WhnfResult W G Δ en en' v a r := by
          intro hcall
          obtain ⟨⟨res, self1⟩, hwk, hret⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact close_whnf hin (walk_result start
            (hc.whnf_walk start.inv hget hslVal hread hbel hallow hwk))
        obtain ⟨active, test, h4⟩ := bind_eq_ok h4
        by_cases onFrame : active = true
        · rw [ite_eq_left onFrame] at h4
          exact hwalkTail h4
        rw [ite_eq_right onFrame] at h4
        have noFrame := inactive (en := en) test onFrame
        split at h4
        · split at h4
          · obtain ⟨v3, _, h4⟩ := bind_eq_ok h4
            obtain ⟨v4, _, h4⟩ := bind_eq_ok h4
            cases v4 with
            | Neutral h4hd _ =>
              cases h4hd with
              | Const nm _ c =>
                cases c with
                | Definition =>
                  obtain ⟨⟨res, self1⟩, hobs, hret⟩ := bind_eq_ok h4
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
                  apply close_whnf hin
                  have obs := hc.observe_whnf (en := { en with in_whnf := true })
                    inv0 noFrame rfl hget hslVal hread hbel hallow hobs
                  change WhnfResult W G Δ { en with in_whnf := false } _ _ _ _ at obs
                  rw [orig] at obs
                  exact obs
                | Opaque | Inductive | Constructor | Recursor | QuotMk | QuotLift | QuotInd =>
                  exact hwalkTail h4
              | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ => exact hwalkTail h4
            | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
              exact hwalkTail h4
          · exact hwalkTail h4
        · exact hwalkTail h4
  | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    cases Result.ok_injective hb
    simp only [Bool.false_eq_true, ↓reduceIte] at h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h3)
    exact ⟨G, EnginePost.refl hinv, a, hread, fun _ hk => hk,
      LocalOrigin.Refines.refl _, fun _ _ _ => .whnfRefl⟩


open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private noncomputable abbrev whnfMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.member

theorem whnf_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hWalk : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk.index) q (x1, x2, x3)))
    (hObs : ∀ q, AllReplies (LegalReply cl own) q →
      ObserveWhnfSpec W (fun x1 x2 x3 x4 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.observe_whnf.index) q (x1, x2, x3, x4))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (fun x => (whnfMember x).evalWith cc (whnfMember x).entry) q (en, v)) := by
  intro q hleg G Δ en en' v a r hinv hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [whnfMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.member.eq_body] at h
  obtain ⟨vw, hvw, h1⟩ := bind_lift_ok h
  obtain ⟨v2, hv2, h2⟩ := bind_lift_ok h1
  obtain ⟨slot, hget, hslVal, hsv⟩ := view_val_spec hvw hv2
  obtain ⟨b, hb, h3⟩ := bind_lift_ok h2
  cases v2 with
  | Neutral hd sp =>
    cases Result.ok_injective hb
    replace h3 := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h3
    obtain ⟨memo, hit, h4⟩ := bind_lift_ok h3
    cases memo with
    | some w =>
      dsimp only at h4
      obtain ⟨h4, -⟩ := MBody.evalWith_lift_ok h4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
      exact ⟨G, .refl hinv, hinv.lookupWhnf hget hslVal hread hit⟩
    | none =>
      dsimp only at h4
      by_cases hin : en.in_whnf = true
      · replace h4 := (evalWith_dite_pos hin).symm.trans h4
        exact hWalk q hleg hinv hget hslVal hread hbel hallow (atCursor_of (MBody.evalWith_call_ok h4))
      · replace h4 := (evalWith_dite_neg hin).symm.trans h4
        have start : EnginePost W G Δ en { en with in_whnf := true } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
            (eff := .growth (.refl _) (trial := fun _ _ => ⟨rfl, rfl, rfl⟩))
        have orig : { en with in_whnf := false } = en := by
          rw [← Bool.eq_false_iff.mpr hin]
        have inv0 : Inv W G Δ { en with in_whnf := false } := orig.symm ▸ hinv
        let walkBody : MBody pureSignature _
            Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
            Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out _ :=
          (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk.index
            ({ en with in_whnf := true }, v, false)).bind fun p =>
            MBody.lift (ok (p.1, { p.2 with in_whnf := false }))
        have hwalkTail : ∀ (hcall : walkBody.evalWith cc walkBody.entry q = ok ((r, en'), rest)),
            WhnfResult W G Δ en en' v a r := by
          intro hcall
          obtain ⟨⟨res, self1⟩, _, hwkT, hret⟩ := bind_call_ok hcall
          obtain ⟨hret, -⟩ := MBody.evalWith_lift_ok hret
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact close_whnf hin (walk_result start
            (hWalk q hleg start.inv hget hslVal hread hbel hallow (atCursor_of hwkT)))
        obtain ⟨active, test, h4⟩ := bind_lift_ok h4
        by_cases onFrame : active = true
        · exact hwalkTail ((evalWith_dite_pos onFrame).symm.trans h4)
        replace h4 := (evalWith_dite_neg onFrame).symm.trans h4
        have noFrame := inactive (en := en) test onFrame
        by_cases h1 : en.s.vals.len ≥ en.admission.observe_at
        · replace h4 := (evalWith_dite_pos h1).symm.trans h4
          by_cases h2 : core.option.Option.is_none en.probe = true
          · replace h4 := (evalWith_dite_pos h2).symm.trans h4
            obtain ⟨v3, _, h4⟩ := bind_lift_ok h4
            obtain ⟨v4, _, h4⟩ := bind_lift_ok h4
            cases v4 with
            | Neutral h4hd _ =>
              dsimp only at h4
              cases h4hd with
              | Const nm _ c =>
                dsimp only at h4
                cases c with
                | Definition =>
                  dsimp only at h4
                  obtain ⟨⟨res, self1⟩, _, hobsT, hret⟩ := bind_call_ok h4
                  obtain ⟨hret, -⟩ := MBody.evalWith_lift_ok hret
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
                  apply close_whnf hin
                  have obs := hObs q hleg (en := { en with in_whnf := true })
                    inv0 noFrame rfl hget hslVal hread hbel hallow (atCursor_of hobsT)
                  change WhnfResult W G Δ { en with in_whnf := false } _ _ _ _ at obs
                  rw [orig] at obs
                  exact obs
                | Opaque | Inductive | Constructor | Recursor | QuotMk | QuotLift | QuotInd =>
                  dsimp only at h4; exact hwalkTail h4
              | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ => dsimp only at h4; exact hwalkTail h4
            | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
              dsimp only at h4; exact hwalkTail h4
          · replace h4 := (evalWith_dite_neg h2).symm.trans h4
            exact hwalkTail h4
        · replace h4 := (evalWith_dite_neg h1).symm.trans h4
          exact hwalkTail h4
  | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    cases Result.ok_injective hb
    replace h3 := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans h3
    obtain ⟨h3, -⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h3)
    exact ⟨G, EnginePost.refl hinv, a, hread, fun _ hk => hk,
      LocalOrigin.Refines.refl _, fun _ _ _ => .whnfRefl⟩

end Layered.Nbe.Physical
