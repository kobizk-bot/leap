import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L014_0
import Layered.Nbe.Physical.Contracts

/-!
# Physical-Gate Proof 6: `whnf` + `observe_whnf` + `whnf_walk` + `whnf_walk_loop0` + `scoped_whnf`

Proves all five `Proof.Core` WHNF components on the `CoreBlock`:
- `whnf_walk_loop0_step`: loop invariant `TrailOK`, `CacheOK.whnf` hits, `step` transitions,
  and trail accumulation via `SmallVec.push`.
- `whnf_walk_step`: initializes empty trail, runs `whnf_walk_loop0`, and stamps trail nodes
  via `whnf_walk_loop1_spec`.
- `scoped_whnf_step`: exercises `ReductionCheckpoint.new`, `Vec.resize` of `trial_evals`,
  `whnf_walk`, **checkpoint rollback** (`checkpoint_restore_spec`), and **`trial_evals` drain**
  (`scoped_whnf_loop_spec`) on BOTH commit (`Ok`) and error (`Err`) exits.
- `observe_whnf_step`: delegates to `scoped_whnf` or `whnf_walk` and updates `admission.head`.
- `whnf_step`: non-neutral identity (`Derives.whnfRefl`), `CacheOK.whnf` hit, and `in_whnf`
  flag toggle around `observe_whnf` / `whnf_walk`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem whnf_trans {W : World} {Δ : Ctx} {a b c : CVal}
    (h1 : Derives W Δ (.whnf a b)) (h2 : Derives W Δ (.whnf b c)) :
    Derives W Δ (.whnf a c) := by
  generalize hf : Form.whnf a b = f at h1
  induction h1 generalizing a b c with
  | whnfRefl => cases hf; exact h2
  | whnfStep hs _ _ ih => cases hf; exact .whnfStep hs (ih h2 rfl)
  | _ => cases hf

private theorem trailOK_step {W G G' Δ} {en en' : nbe.Engine} {cur next : nbe.V}
    {aCur aNext : CVal} {trail : List nbe.V}
    (htrail : TrailOK W G en cur aCur trail)
    (hp : EnginePost W G Δ en en' G')
    (hsc : ScopedBy aCur.Below aNext)
    (hu : UsableBy (G.handles.val cur) (G'.handles.val next))
    (hev : Evidence W G'.locals (G.handles.val cur) (.whnf aCur aNext)) :
    TrailOK W G' en' next aNext trail := by
  intro node hmem
  obtain ⟨sl, h0, sp0, a0, hget, hneu, ha0, hsc0, hu0, hev0⟩ := htrail node hmem
  have hsv' := hp.ext.vals node (.Neutral h0 sp0) (by simp [Rd.slotVal, hget, hneu])
  unfold Rd.slotVal at hsv'
  cases hg' : en'.s.vals.val[node.val]? with
  | none => simp [hg'] at hsv'
  | some sl' =>
    simp [hg'] at hsv'
    have hnodeOrig : G'.handles.val node = G.handles.val node := hp.ghost.valOrigin ha0
    refine ⟨sl', h0, sp0, a0, rfl, hsv', ha0.mono hp.ext,
      fun k hk => hsc k (hsc0 k hk),
      by rw [hnodeOrig]; exact hu.trans hu0,
      fun Δ' hcur hΔ' => ?_⟩
    rw [hnodeOrig] at hΔ'
    have h1 := Evidence.mono_locals hp.ghost.locals hev0 Δ' hcur hΔ'
    have h2 := hev Δ' hcur (hu0 Δ' hΔ')
    exact whnf_trans h1 h2

private theorem smallvec_push_val {α : Type} {A : Type} {inst : smallvec.Array A α}
    {v v' : smallvec.SmallVec A α} {x : α}
    (h : smallvec.SmallVec.push inst v x = ok v') :
    v'.data.val = v.data.val ++ [x] := by
  unfold smallvec.SmallVec.push at h
  obtain ⟨data, hpush, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact vec_push_eq hpush

private theorem vec_clear_val {T : Type} {A : Type} {v v' : alloc.vec.Vec T}
    (h : alloc.vec.Vec.clear A v = ok v') :
    v'.val = [] := by
  unfold alloc.vec.Vec.clear at h
  cases Result.ok_injective h
  rfl

private theorem vec_drain_full_spec {T : Type} {A : Type} {v v' : alloc.vec.Vec T}
    {iter : alloc.vec.drain.Drain T A}
    (h : alloc.vec.Vec.drain A (core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds Usize) v () =
      ok (iter, v')) :
    iter.remaining = v.val ∧ v'.val = [] := by
  unfold alloc.vec.Vec.drain
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound at h
  simp only [bind_ok] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp [alloc.vec.Vec.len], ?_⟩
    simp [alloc.vec.Vec.len, alloc.vec.Vec.from]
    rfl
  · exact absurd h (by simp)

private theorem vec_resize_eval_mem {v v' : alloc.vec.Vec nbe.reduction.Evaluation}
    {n : Usize} {fill : nbe.reduction.Evaluation}
    (h : alloc.vec.Vec.resize nbe.reduction.Evaluation.Insts.CoreCloneClone v n fill = ok v') :
    ∀ x ∈ v'.val, x ∈ v.val ∨ x = fill := by
  have hsp := alloc.vec.Vec.resize_spec nbe.reduction.Evaluation.Insts.CoreCloneClone v n fill rfl
  rw [h, WP.spec_ok] at hsp
  intro x hx
  rw [hsp] at hx
  unfold List.resize at hx
  simp only [Nat.zero_le, ↓reduceIte] at hx
  rcases List.mem_append.mp hx with ht | hr
  · exact .inl (List.mem_of_mem_take ht)
  · exact .inr (List.eq_of_mem_replicate hr)

private theorem whnf_in_whnf_toggle {W G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (hbody : WhnfResult W G Δ { en with in_whnf := true } en' v a r) :
    WhnfResult W G Δ en { en' with in_whnf := false } v a r := by
  have hpA : EnginePost W G Δ en { en with in_whnf := true } G :=
    hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
  obtain ⟨G', hpB, hres⟩ := hbody
  have hpC : EnginePost W G' Δ en' { en' with in_whnf := false } G' :=
    hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
  refine ⟨G', (hpA.trans hpB).trans hpC, ?_⟩
  cases r with
  | Err _ => receipt
  | Ok out => exact hres

/-- Physical-gate step theorem for `nbe.Engine.whnf_walk_loop0` on `Proof.Core`. -/
theorem whnf_walk_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    WhnfWalkLoop0Spec W (Proof.Core.whnf_walk_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.whnf_walk_loop0.eq_body]
  intro G Δ en v0 cur tortoise scanning power steps trail e1 c1 slot hd sp aCur out hinv hget hneu hread hbel hallow htrail h
  core_opaque dsimp only [Proof.Core.whnf_walk_loop0.body] at h
  simp only [lift, bind_ok] at h
  obtain ⟨s, hs, h1⟩ := bind_eq_ok h
  have hsEq : s = slot := by
    have hg := vec_index_usize_eq hs
    rw [cast_u32_usize_val, hget] at hg
    exact (Option.some.inj hg).symm
  subst hsEq
  obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
  by_cases hhit : (s.whnf_or_domain != nbe.NONE) = true
  · -- Cache hit on `s.whnf_or_domain`
    simp only [hhit, ↓reduceIte] at hs1
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    have hs2Eq : s2 = s := by
      have hg := vec_index_usize_eq hs2
      rw [cast_u32_usize_val, hget] at hg
      exact (Option.some.inj hg).symm
    subst s2
    have hs1Eq : s1 = .inl (en, s.whnf_or_domain, trail, nbe.NONE) := (Result.ok_injective hs1).symm
    subst hs1Eq
    have houtEq : out = .inl (en, s.whnf_or_domain, tortoise, power, steps, trail, nbe.NONE) := (Result.ok_injective h2).symm
    subst houtEq
    have hneNone : s.whnf_or_domain ≠ nbe.NONE := by
      simpa [bne_iff_ne] using hhit
    have hmemoEq : s.whnfMemo = s.whnf_or_domain := by
      simp [nbe.Slot.whnfMemo, hneu]
    obtain ⟨a0, b0, ha0, hb0, hsc0, hu0, hev0⟩ := hinv.cache.whnf cur s hget (by rw [hmemoEq]; exact hneNone)
    rw [hmemoEq] at hb0 hu0
    have haEq : a0 = aCur := Reads.functional ha0 hread
    subst haEq
    constructor
    · intro res en' hc'; cases hc'
    · intro en' res tort' pow' stp' trail' u hc'
      cases hc'
      exact ⟨G, b0, EnginePost.refl hinv, hb0, hsc0, hu0, hev0,
        trailOK_step htrail (EnginePost.refl hinv) hsc0 hu0 hev0⟩
  · -- Cache miss: a successor scan stops at a successor, otherwise call `Proof.Core.step fs en cur true`
    simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hs1
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    have hgate : s2 = .inl en.known ∨
        (∃ en1, s2 = .inr (.inl (en1, cur, trail, nbe.NONE)) ∧ EnginePost W G Δ en en1 G) ∨
        (∃ e2 en1, s2 = .inr (.inr (.Err e2, en1)) ∧ EnginePost W G Δ en en1 G ∧
          FailureIn W G Δ en1 e2) := by
      cases scanning with
      | false => exact .inl (Result.ok_injective hs2).symm
      | true =>
        simp only [↓reduceIte] at hs2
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
            split at hs3
            · obtain ⟨⟨rp, en1⟩, hprobe, hs3⟩ := bind_eq_ok hs3
              have hpp := Inv.of_charge_probe hinv hprobe
              cases rp with
              | Ok _ =>
                cases Result.ok_injective hs3
                exact .inr (.inl ⟨en1, (Result.ok_injective hs2).symm, hpp⟩)
              | Err e2 =>
                cases Result.ok_injective hs3
                exact .inr (.inr ⟨e2, en1, (Result.ok_injective hs2).symm, hpp,
                  FailureIn.of_plain (charge_probe_err hprobe)⟩)
            · cases Result.ok_injective hs3
              exact .inr (.inl ⟨en, (Result.ok_injective hs2).symm, EnginePost.refl hinv⟩)
          · cases Result.ok_injective hs3
            exact .inl (Result.ok_injective hs2).symm
    rcases hgate with rfl | ⟨en1, rfl, hpp⟩ | ⟨e2, en1, rfl, hpp, hf⟩
    rotate_left
    · cases Result.ok_injective hs1
      cases Result.ok_injective h2
      constructor
      · intro _ _ hc'; cases hc'
      · intro en' res tort' pow' stp' trail' u hc'
        cases hc'
        exact ⟨G, aCur, hpp, hread.mono hpp.ext, fun _ hk => hk, LocalOrigin.Refines.refl _,
          fun _ _ _ => .whnfRefl,
          trailOK_step htrail hpp (fun _ hk => hk) (LocalOrigin.Refines.refl _) (fun _ _ _ => .whnfRefl)⟩
    · cases Result.ok_injective hs1
      cases Result.ok_injective h2
      constructor
      · intro res en' hc'; cases hc'; exact ⟨G, e2, rfl, hpp, hf⟩
      · intro _ _ _ _ _ _ _ hc'; cases hc'
    obtain ⟨⟨r0, self1⟩, hstep, hs1⟩ := bind_eq_ok hs1
    obtain ⟨G1, hp1, hstepOut⟩ := hc.step hinv hread hbel hallow hstep
    cases r0 with
    | Err e2 =>
      have hs1Eq : s1 = Sum.inr (Sum.inr (core.result.Result.Err e2, self1)) := (Result.ok_injective hs1).symm
      subst hs1Eq
      have houtEq : out = .inr (.Err e2, self1) := (Result.ok_injective h2).symm
      subst houtEq
      constructor
      · intro res en' hc'; cases hc'; exact ⟨G1, e2, rfl, hp1, by receipt⟩
      · intro _ _ _ _ _ _ _ hc'; cases hc'
    | Ok val =>
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      have hcurSlot1 : ∃ sl1, self1.s.vals.val[cur.val]? = some sl1 ∧ sl1.val = .Neutral hd sp := by
        have hsv1 := hp1.ext.vals cur (.Neutral hd sp) (by simp [Rd.slotVal, hget, hneu])
        unfold Rd.slotVal at hsv1
        cases hg1 : self1.s.vals.val[cur.val]? with
        | none => simp [hg1] at hsv1
        | some sl1 => simp [hg1] at hsv1; exact ⟨sl1, rfl, hsv1⟩
      obtain ⟨sl1, hget1, hneu1⟩ := hcurSlot1
      have hcurOrig1 : G1.handles.val cur = G.handles.val cur := hp1.ghost.valOrigin hread
      cases val with
      | none =>
        -- Stuck: push `cur` onto `trail` and return `cur`
        obtain ⟨trail1, hpush, hs2⟩ := bind_eq_ok hs2
        have hs2Eq : s2 = .inl (self1, cur, trail1) := (Result.ok_injective hs2).symm
        subst hs2Eq
        have hs1Eq : s1 = .inl (self1, cur, trail1, nbe.NONE) := (Result.ok_injective hs1).symm
        subst hs1Eq
        have houtEq : out = .inl (self1, cur, tortoise, power, steps, trail1, nbe.NONE) := (Result.ok_injective h2).symm
        subst houtEq
        have htrVal := smallvec_push_val hpush
        have htrail1 : TrailOK W G1 self1 cur aCur trail1.data.val := by
          intro node hmem
          rw [htrVal] at hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact trailOK_step htrail hp1 (fun _ hk => hk)
              (by rw [hcurOrig1]; exact LocalOrigin.Refines.refl _)
              (fun _ _ _ => .whnfRefl) node hmem
          · simp at hmem; subst hmem
            exact ⟨sl1, hd, sp, aCur, hget1, hneu1, hread.mono hp1.ext, fun _ hk => hk,
              LocalOrigin.Refines.refl _, fun _ _ _ => .whnfRefl⟩
        constructor
        · intro _ _ hc'; cases hc'
        · intro en' res tort' pow' stp' trail' u hc'
          cases hc'
          exact ⟨G1, aCur, hp1, hread.mono hp1.ext, fun _ hk => hk,
            by rw [hcurOrig1]; exact LocalOrigin.Refines.refl _,
            fun _ _ _ => .whnfRefl, htrail1⟩
      | some r1 =>
        obtain ⟨b1, hb1R, hsc1, hu1, hstepEv⟩ := hstepOut
        have hwhnf1 : Evidence W G1.locals (G.handles.val cur) (.whnf aCur b1) :=
          fun Δ' hcur hΔ' => .whnfStep (hstepEv Δ' hcur hΔ') .whnfRefl
        obtain ⟨v2, hv2, hs2⟩ := bind_eq_ok hs2
        obtain ⟨v3, hv3, hs2⟩ := bind_eq_ok hs2
        obtain ⟨slR1, hgetR1, hslR1Val, hsvR1⟩ := view_val_spec hv2 hv3
        obtain ⟨b, hb, hs2⟩ := bind_eq_ok hs2
        cases v3 with
        | Neutral hdR1 spR1 =>
          -- `r1` is neutral: Brent cycle check, then push `cur` onto `trail` and recurse
          cases Result.ok_injective hb
          obtain ⟨b1Eq, -, hs2⟩ := bind_eq_ok hs2
          cases b1Eq with
          | true =>
            simp only [↓reduceIte] at hs2
            have hfailBranch : ∃ f selfF, s2 = .inr (.inr (.Err f, selfF)) ∧
                EnginePost W G1 Δ self1 selfF G1 ∧ FailureIn W G1 Δ selfF f := by
              split at hs2
              · obtain ⟨d, -, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨f, selfF⟩, hfl, hs2⟩ := bind_eq_ok hs2
                have hpAb : EnginePost W G1 Δ self1 { self1 with aborted := true } G1 :=
                  hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
                exact ⟨f, selfF, (Result.ok_injective hs2).symm,
                  hpAb.trans (EnginePost.of_fail hpAb.inv hfl),
                  FailureIn.of_plain (fail_from_diag_plain hfl)⟩
              · obtain ⟨b3, -, hs2⟩ := bind_eq_ok hs2
                cases b3 with
                | true =>
                  simp only [↓reduceIte] at hs2
                  obtain ⟨b4, -, hs2⟩ := bind_eq_ok hs2
                  have hpStop : EnginePost W G1 Δ self1 { self1 with budget := b4 } G1 :=
                    hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
                  obtain ⟨⟨r2, selfH⟩, hhb, hs2⟩ := bind_eq_ok hs2
                  have hpH := hpStop.trans (Inv.of_heartbeat hpStop.inv hhb)
                  cases r2 with
                  | Ok _ =>
                    obtain ⟨d, -, hs2⟩ := bind_eq_ok hs2
                    obtain ⟨⟨f, selfF⟩, hfl, hs2⟩ := bind_eq_ok hs2
                    exact ⟨f, selfF, (Result.ok_injective hs2).symm,
                      hpH.trans (EnginePost.of_fail hpH.inv hfl),
                      FailureIn.of_plain (fail_from_diag_plain hfl)⟩
                  | Err e2 =>
                    exact ⟨e2, selfH, (Result.ok_injective hs2).symm, hpH,
                      FailureIn.of_plain (heartbeat_err hhb)⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs2
                  obtain ⟨d, -, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨⟨f, selfF⟩, hfl, hs2⟩ := bind_eq_ok hs2
                  exact ⟨f, selfF, (Result.ok_injective hs2).symm,
                    EnginePost.of_fail hp1.inv hfl,
                    FailureIn.of_plain (fail_from_diag_plain hfl)⟩
            obtain ⟨f, selfF, hs2Eq, hpF, hfF⟩ := hfailBranch
            subst hs2Eq
            have hs1Eq : s1 = .inr (.inr (.Err f, selfF)) := (Result.ok_injective hs1).symm
            subst hs1Eq
            have houtEq : out = .inr (.Err f, selfF) := (Result.ok_injective h2).symm
            subst houtEq
            constructor
            · intro res en' hc'; cases hc'; exact ⟨G1, f, rfl, hp1.trans hpF, hfF⟩
            · intro _ _ _ _ _ _ _ hc'; cases hc'
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs2
            obtain ⟨trail1, hpush, hs2⟩ := bind_eq_ok hs2
            have htrVal := smallvec_push_val hpush
            have htrail1 : TrailOK W G1 self1 r1 b1 trail1.data.val := by
              intro node hmem
              rw [htrVal] at hmem
              rcases List.mem_append.mp hmem with hmem | hmem
              · exact trailOK_step htrail hp1 hsc1 hu1 hwhnf1 node hmem
              · simp at hmem; subst hmem
                exact ⟨sl1, hd, sp, aCur, hget1, hneu1, hread.mono hp1.ext, hsc1,
                  hcurOrig1.symm ▸ hu1, hcurOrig1.symm ▸ hwhnf1⟩
            have hrecArg : ∃ tort1 pow1 stp1,
                s2 = .inr (.inl (self1, v0, scanning, r1, tort1, pow1, stp1, trail1, e1, c1)) := by
              by_cases hpow : core.num.Usize.saturating_add steps 1#usize = power
              · simp only [hpow, ↓reduceIte] at hs2
                obtain ⟨power1, -, hs2⟩ := bind_eq_ok hs2
                exact ⟨r1, power1, 0#usize, (Result.ok_injective hs2).symm⟩
              · simp only [hpow, ↓reduceIte] at hs2
                exact ⟨tortoise, power, core.num.Usize.saturating_add steps 1#usize, (Result.ok_injective hs2).symm⟩
            obtain ⟨tort1, pow1, stp1, hs2Eq⟩ := hrecArg
            subst hs2Eq
            have hs1Eq : s1 = .inr (.inl (self1, v0, scanning, r1, tort1, pow1, stp1, trail1, e1, c1)) :=
              (Result.ok_injective hs1).symm
            subst hs1Eq
            obtain ⟨hrecErr, hrecOk⟩ := hc.whnf_walk_loop0
              hp1.inv hgetR1 hslR1Val hb1R (hp1.sameD.symm ▸ hsc1 _ hbel) (hu1 Δ hallow) htrail1 h2
            constructor
            · intro res en' hout
              obtain ⟨G2, err, rfl, hp2, hf2⟩ := hrecErr res en' hout
              exact ⟨G2, err, rfl, hp1.trans hp2, hf2⟩
            · intro en' res tort' pow' stp' trail' u hout
              obtain ⟨G2, b2, hp2, hresR, hsc2, hu2, hwhnf2, htrail2⟩ := hrecOk en' res tort' pow' stp' trail' u hout
              refine ⟨G2, b2, hp1.trans hp2, hresR, fun k hk => hsc2 k (hsc1 k hk),
                hu2.trans hu1, fun Δ' hcur hΔ' => ?_, htrail2⟩
              have h1 := Evidence.mono_locals hp2.ghost.locals hwhnf1 Δ' hcur hΔ'
              have h2' := hwhnf2 Δ' hcur (hu1 Δ' hΔ')
              exact whnf_trans h1 h2'
        | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
          -- `r1` is non-neutral: push `cur` onto `trail` and stop!
          cases Result.ok_injective hb
          obtain ⟨trail1, hpush, hs2⟩ := bind_eq_ok hs2
          have hs2Eq : s2 = .inl (self1, r1, trail1) := (Result.ok_injective hs2).symm
          subst hs2Eq
          have hs1Eq : s1 = .inl (self1, r1, trail1, nbe.NONE) := (Result.ok_injective hs1).symm
          subst hs1Eq
          have houtEq : out = .inl (self1, r1, tortoise, power, steps, trail1, nbe.NONE) := (Result.ok_injective h2).symm
          subst houtEq
          have htrVal := smallvec_push_val hpush
          have htrail1 : TrailOK W G1 self1 r1 b1 trail1.data.val := by
            intro node hmem
            rw [htrVal] at hmem
            rcases List.mem_append.mp hmem with hmem | hmem
            · exact trailOK_step htrail hp1 hsc1 hu1 hwhnf1 node hmem
            · simp at hmem; subst hmem
              exact ⟨sl1, hd, sp, aCur, hget1, hneu1, hread.mono hp1.ext, hsc1,
                hcurOrig1.symm ▸ hu1, hcurOrig1.symm ▸ hwhnf1⟩
          constructor
          · intro _ _ hc'; cases hc'
          · intro en' res tort' pow' stp' trail' u hc'
            cases hc'
            exact ⟨G1, b1, hp1, hb1R, hsc1, hu1, hwhnf1, htrail1⟩

/-- Physical-gate step theorem for `nbe.Engine.whnf_walk` on `Proof.Core`. -/
theorem whnf_walk_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    WhnfWalkSpec W (Proof.Core.whnf_walk (Proof.Core.body fs)) := by
  rw [Proof.Core.whnf_walk.eq_body]
  intro G Δ en en' v scanning slot hd sp a r hinv hget hneu hread hbel hallow h
  core_opaque dsimp only [Proof.Core.whnf_walk.body] at h
  obtain ⟨trail, hnew, h1⟩ := bind_eq_ok h
  have htrEmpty : trail.data.val = [] := by
    unfold smallvec.SmallVec.new at hnew
    cases Result.ok_injective hnew
    rfl
  obtain ⟨s, hloop0, h2⟩ := bind_eq_ok h1
  obtain ⟨hErr, hOk⟩ := hc.whnf_walk_loop0
    hinv hget hneu hread hbel hallow (fun _ hmem => by rw [htrEmpty] at hmem; cases hmem) hloop0
  cases s with
  | inr p =>
    obtain ⟨res, e1⟩ := p
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    obtain ⟨G1, err, rfl, hp1, hf1⟩ := hErr res e1 rfl
    exact ⟨G1, hp1, hf1⟩
  | inl t =>
    obtain ⟨e, cur, tort, pow, stp, trail1, u⟩ := t
    obtain ⟨G1, b, hp1, hcurR, hsc1, hu1, hwhnf1, htrail1⟩ := hOk e cur tort pow stp trail1 u rfl
    cases scanning with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
      exact ⟨G1, hp1, b, hcurR, hsc1, hu1, hwhnf1⟩
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨iter, hiter, h3⟩ := bind_eq_ok h2
    obtain ⟨⟨e1, cur1⟩, hloop1, h4⟩ := bind_eq_ok h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
    have hiterEq : iter.remaining = trail1.data.val := by
      unfold smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter at hiter
      cases Result.ok_injective hiter
      rfl
    obtain ⟨hp2, rfl⟩ := whnf_walk_loop1_spec hp1.inv hcurR (hiterEq ▸ htrail1) hloop1
    exact ⟨G1, hp1.trans hp2, b, hcurR.mono hp2.ext, hsc1, hu1,
      Evidence.mono_locals hp2.ghost.locals hwhnf1⟩

/-- Physical-gate step theorem for `nbe.reduction.Engine.scoped_whnf` on `Proof.Core`:
verifies checkpoint capture, `trial_evals` resize, `whnf_walk`, **rollback** via
`checkpoint_restore_spec`, and **`trial_evals` drain** via `scoped_whnf_loop_spec` on both
commit (`Ok`) and error (`Err`) exits. -/
theorem scoped_whnf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NeutralWhnfSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf (Proof.Core.body fs)) := by
  rw [Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf.eq_body]
  intro G Δ en en' v slot hd sp a r hinv hget hneu hread hbel hallow h
  core_opaque dsimp only [Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf.body] at h
  obtain ⟨cp, hcp, h1⟩ := bind_eq_ok h
  obtain ⟨i1, _, h2⟩ := bind_eq_ok h1
  obtain ⟨i2, _, h3⟩ := bind_eq_ok h2
  obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
  have htrial1 : TrialEvalsOK W G { en with first_trial_env := i1, trial_evals := v1 } := by
    intro entry hmem hne
    rcases vec_resize_eval_mem hv1 entry hmem with hold | hfill
    · exact hinv.trialEvals entry hold hne
    · subst hfill; exact absurd rfl hne
  have hpPrep : EnginePost W G Δ en { en with first_trial_env := i1, trial_evals := v1 } G :=
    hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl htrial1
  obtain ⟨⟨result, self1⟩, hwalk, h5⟩ := bind_eq_ok h4
  obtain ⟨G1, hpWalk, hwalkOut⟩ := hc.whnf_walk
    hpPrep.inv hget hneu hread hbel hallow hwalk
  have hp01 : EnginePost W G Δ en self1 G1 := hpPrep.trans hpWalk
  obtain ⟨b, _, h6⟩ := bind_eq_ok h5
  obtain ⟨adm, _, h7⟩ := bind_eq_ok h6
  obtain ⟨s, hs, h8⟩ := bind_eq_ok h7
  -- Helper for the `Sum.inl (self1.s, result)` drain path (shared by commit `Ok` and error `Err`).
  have hdrain : ∀ (s1 : nbe.Store) (result1 : core.result.Result nbe.V nbe.Fail),
      s1 = self1.s → result1 = result →
      (do
        let (iter, v2) ← alloc.vec.Vec.drain alloc.alloc.Global
          (core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds Usize) self1.trial_evals ()
        let s2 ← nbe.reduction.Engine.scoped_whnf_loop iter s1
        ok (result1, { self1 with s := s2, admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 })) =
        ok (r, en') →
      WhnfResult W G Δ en en' v a r := by
    intro s1 result1 hs1Eq hres1Eq hTail
    subst s1; subst result1
    obtain ⟨⟨iter, v2⟩, hdrv, hTail⟩ := bind_eq_ok hTail
    obtain ⟨s2, hloop, hTail⟩ := bind_eq_ok hTail
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hTail)
    obtain ⟨hrem, hv2Empty⟩ := vec_drain_full_spec hdrv
    have hpLoop : EnginePost W G1 Δ self1 { self1 with s := s2 } G1 :=
      scoped_whnf_loop_spec hpWalk.inv (hrem ▸ hpWalk.inv.trialEvals) hloop
    have hpTail : EnginePost W G1 Δ { self1 with s := s2 }
        { self1 with s := s2, admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 } G1 :=
      hpLoop.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ hmem => by rw [hv2Empty] at hmem; cases hmem)
    have hpAll := hp01.trans (hpLoop.trans hpTail)
    refine ⟨G1, hpAll, ?_⟩
    cases result with
    | Err _ => exact FailureIn.post (hpLoop.trans hpTail) rfl hwalkOut
    | Ok out =>
      obtain ⟨bOut, hbOut, hsc, hu, hev⟩ := hwalkOut
      exact ⟨bOut, hbOut.mono (hpLoop.trans hpTail).ext, hsc, hu, hev⟩
  cases result with
  | Err e0 =>
    have hsEq : s = .inl (self1.s, .Err e0) := (Result.ok_injective hs).symm
    subst hsEq
    exact hdrain self1.s (.Err e0) rfl rfl h8
  | Ok out =>
    obtain ⟨bOut, hbOut, hsc, hu, hev⟩ := hwalkOut
    simp only [lift, bind_ok] at hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    cases s1 with
    | inl s2 =>
      have hsEq : s = .inl (s2, .Ok out) := (Result.ok_injective hs).symm
      subst hsEq
      have hs2Eq : s2 = self1.s := by
        split at hs1
        · split at hs1
          · obtain ⟨v2, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨self2, _, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
          · exact (Sum.inl.inj (Result.ok_injective hs1)).symm
        · exact (Sum.inl.inj (Result.ok_injective hs1)).symm
      exact hdrain s2 (.Ok out) hs2Eq rfl h8
    | inr p =>
      have hsEq : s = .inr p := (Result.ok_injective hs).symm
      subst hsEq
      have hpEq : p = (r, en') := Result.ok_injective h8
      subst hpEq
      split at hs1
      · rename_i hlt
        split at hs1
        · rename_i hlocEq
          obtain ⟨v2, hv2Clear, hs1⟩ := bind_eq_ok hs1
          obtain ⟨self2, hrest, hs1⟩ := bind_eq_ok hs1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
          have hv2Empty := vec_clear_val hv2Clear
          have houtLt : out.val < cp.vals.val.length := by
            simpa [UScalar.lt_equiv, cast_u32_usize_val, alloc.vec.Vec.len] using hlt
          have hlocLen : self1.s.locals.val.length = cp.locals.val := by
            simpa [alloc.vec.Vec.len] using congrArg UScalar.val hlocEq
          have hvOrig1 : G1.handles.val v = G.handles.val v := hp01.ghost.valOrigin hread
          obtain ⟨hpRest, hbOut2⟩ := checkpoint_restore_spec
            (en1' := { self1 with admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 })
            hinv hcp hp01
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv2Empty⟩
            hget hneu hread houtLt hlocLen hbOut hsc (hvOrig1.symm ▸ hu) (hvOrig1.symm ▸ hev) hrest
          exact ⟨G1, hpRest, bOut, hbOut2, hsc, hu, hev⟩
        · cases Result.ok_injective hs1
      · cases Result.ok_injective hs1

/-- Physical-gate step theorem for `nbe.Engine.observe_whnf` on `Proof.Core`. -/
theorem observe_whnf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ObserveWhnfSpec W (Proof.Core.observe_whnf (Proof.Core.body fs)) := by
  rw [Proof.Core.observe_whnf.eq_body]
  intro G Δ en en' v nm start slot hd sp a r hinv hget hneu hread hbel hallow h
  core_opaque dsimp only [Proof.Core.observe_whnf.body] at h
  obtain ⟨b, _, h1⟩ := bind_eq_ok h
  obtain ⟨s, hs, h2⟩ := bind_eq_ok h1
  cases s with
  | inl u =>
    obtain ⟨⟨result, self1⟩, hwalk, h3⟩ := bind_eq_ok h2
    obtain ⟨b1, _, h4⟩ := bind_eq_ok h3
    obtain ⟨G1, hp1, hwalkOut⟩ := hc.whnf_walk
      hinv hget hneu hread hbel hallow hwalk
    cases b1 with
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
      exact ⟨G1, hp1, hwalkOut⟩
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
      have hpAdm : EnginePost W G1 Δ self1
          { self1 with admission := { self1.admission with head := some nm } } G1 :=
        hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
      refine ⟨G1, hp1.trans hpAdm, ?_⟩
      cases result with
      | Err _ => receipt
      | Ok out => exact hwalkOut
  | inr p =>
    have hpEq : p = (r, en') := Result.ok_injective h2
    subst hpEq
    have hscoped : Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf fs en v = ok (r, en') := by
      split at hs
      · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        simp only [lift, bind_ok] at hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inl _ => cases Result.ok_injective hs
        | inr p1 =>
          have hp1Eq : p1 = (r, en') := Sum.inr.inj (Result.ok_injective hs)
          subst hp1Eq
          split at hs1
          · obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
            cases s2 with
            | inl _ => cases Result.ok_injective hs1
            | inr p2 =>
              have hp2Eq : p2 = (r, en') := Sum.inr.inj (Result.ok_injective hs1)
              subst hp2Eq
              split at hs2
              · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                split at hs2
                · obtain ⟨⟨res, self1⟩, hsc, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))
                  exact hsc
                · cases Result.ok_injective hs2
              · cases Result.ok_injective hs2
          · cases Result.ok_injective hs1
      · cases Result.ok_injective hs
    exact hc.scoped_whnf hinv hget hneu hread hbel hallow hscoped

/-- Physical-gate step theorem for `nbe.Engine.whnf` on `Proof.Core`. -/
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
    simp only [↓reduceIte, lift, bind_ok] at h3
    obtain ⟨s, hs, h4⟩ := bind_eq_ok h3
    have hsEq : s = slot := by
      have hg := vec_index_usize_eq hs
      rw [cast_u32_usize_val, hget] at hg
      exact (Option.some.inj hg).symm
    subst hsEq
    by_cases hhit : (s.whnf_or_domain != nbe.NONE) = true
    · simp only [hhit, ↓reduceIte] at h4
      obtain ⟨s1, hs1, h5⟩ := bind_eq_ok h4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h5)
      have hs1Eq : s1 = s := by
        have hg := vec_index_usize_eq hs1
        rw [cast_u32_usize_val, hget] at hg
        exact (Option.some.inj hg).symm
      subst s1
      have hneNone : s.whnf_or_domain ≠ nbe.NONE := by simpa [bne_iff_ne] using hhit
      have hmemoEq : s.whnfMemo = s.whnf_or_domain := by
        simp [nbe.Slot.whnfMemo, hslVal]
      obtain ⟨a0, b0, ha0, hb0, hsc0, hu0, hev0⟩ := hinv.cache.whnf v s hget (by rw [hmemoEq]; exact hneNone)
      rw [hmemoEq] at hb0 hu0
      have haEq : a0 = a := Reads.functional ha0 hread
      subst haEq
      exact ⟨G, EnginePost.refl hinv, b0, hb0, hsc0, hu0, hev0⟩
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at h4
      by_cases hin : en.in_whnf = true
      · simp only [hin, ↓reduceIte] at h4
        exact hc.whnf_walk hinv hget hslVal hread hbel hallow h4
      · simp only [hin, Bool.false_eq_true, ↓reduceIte] at h4
        have hinvT : Inv W G Δ { en with in_whnf := true } :=
          (hinv.of_control (en' := { en with in_whnf := true })
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals).inv
        have hwalkTail : ∀ (hcall : (do
            let (result, self1) ← Proof.Core.whnf_walk fs { en with in_whnf := true } v false
            ok (result, { self1 with in_whnf := false })) = ok (r, en')),
            WhnfResult W G Δ en en' v a r := by
          intro hcall
          obtain ⟨⟨res, self1⟩, hwk, hret⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact whnf_in_whnf_toggle hinv
            (hc.whnf_walk hinvT hget hslVal hread hbel hallow hwk)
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
                  exact whnf_in_whnf_toggle hinv
                    (hc.observe_whnf hinvT hget hslVal hread hbel hallow hobs)
                | Opaque | Inductive | Constructor | Recursor | QuotMk | QuotLift | QuotInd =>
                  exact hwalkTail h4
              | Var _ _ | Local _ | Proj _ _ _ => exact hwalkTail h4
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


/-! ### Twin replays of all 5 `Whnf` members -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private noncomputable abbrev whnfWalkLoop0Member := Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_loop0.member
private noncomputable abbrev whnfWalkMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk.member
private noncomputable abbrev scopedWhnfMember := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.member
private noncomputable abbrev observeWhnfMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.observe_whnf.member
private noncomputable abbrev whnfMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.member

theorem whnf_walk_loop0_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hStep : ∀ q, AllReplies (LegalReply cl own) q →
      StepSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.step.index) q (x1, x2, x3)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkLoop0Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_loop0.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkLoop0Spec W (fun en v0 scanning cur tortoise power steps trail e1 c1 =>
        atCursor (fun x => (whnfWalkLoop0Member x).evalWith cc (whnfWalkLoop0Member x).entry) q
          (en, v0, scanning, cur, tortoise, power, steps, trail, e1, c1)) := by
  intro q hleg G Δ en v0 cur tortoise scanning power steps trail e1 c1 slot hd sp aCur out hinv hget hneu hread hbel hallow htrail h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [whnfWalkLoop0Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_loop0.member.eq_body] at h
  obtain ⟨i, hi, h⟩ := bind_lift_ok h
  have hiEq : i = UScalar.cast .Usize cur := (Result.ok_injective hi).symm
  subst hiEq
  obtain ⟨s, hs, h⟩ := bind_lift_ok h
  have hsEq : s = slot := by
    have hg := vec_index_usize_eq hs
    rw [cast_u32_usize_val, hget] at hg
    exact (Option.some.inj hg).symm
  subst hsEq
  obtain ⟨s1, q1, hs1, h2⟩ := MBody.evalWith_bind_ok h
  by_cases hhit : (s.whnf_or_domain != nbe.NONE) = true
  · replace hs1 := (evalWith_dite_pos hhit).symm.trans hs1
    obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
    simp only [lift, bind_ok] at hs1
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    have hs2Eq : s2 = s := by
      have hg := vec_index_usize_eq hs2
      rw [cast_u32_usize_val, hget] at hg
      exact (Option.some.inj hg).symm
    subst s2
    have hs1Eq : s1 = .inl (en, s.whnf_or_domain, trail, nbe.NONE) := (Result.ok_injective hs1).symm
    subst hs1Eq
    dsimp only at h2
    obtain ⟨h2, -⟩ := MBody.evalWith_lift_ok h2
    have houtEq : out = .inl (en, s.whnf_or_domain, tortoise, power, steps, trail, nbe.NONE) := (Result.ok_injective h2).symm
    subst houtEq
    have hneNone : s.whnf_or_domain ≠ nbe.NONE := by simpa [bne_iff_ne] using hhit
    have hmemoEq : s.whnfMemo = s.whnf_or_domain := by simp [nbe.Slot.whnfMemo, hneu]
    obtain ⟨a0, b0, ha0, hb0, hsc0, hu0, hev0⟩ := hinv.cache.whnf cur s hget (by rw [hmemoEq]; exact hneNone)
    rw [hmemoEq] at hb0 hu0
    have haEq : a0 = aCur := Reads.functional ha0 hread
    subst haEq
    constructor
    · intro res en' hc'; cases hc'
    · intro en' res tort' pow' stp' trail' u hc'
      cases hc'
      exact ⟨G, b0, EnginePost.refl hinv, hb0, hsc0, hu0, hev0,
        trailOK_step htrail (EnginePost.refl hinv) hsc0 hu0 hev0⟩
  · replace hs1 := (evalWith_dite_neg hhit).symm.trans hs1
    obtain ⟨s2, qg, hg, hk⟩ := MBody.evalWith_bind_ok hs1
    clear hs1
    have hgate : (s2 = .inl en.known ∧ qg = q) ∨
        (∃ en1, s2 = .inr (.inl (en1, cur, trail, nbe.NONE)) ∧ EnginePost W G Δ en en1 G) ∨
        (∃ e2 en1, s2 = .inr (.inr (.Err e2, en1)) ∧ EnginePost W G Δ en en1 G ∧
          FailureIn W G Δ en1 e2) := by
      cases scanning with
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
              have hpp := charge_probe_specP hinv (bodyAt_of hcp)
              obtain ⟨h3a, -⟩ := MBody.evalWith_lift_ok h3a
              cases rp with
              | Ok _ =>
                cases Result.ok_injective h3a
                exact .inr (.inl ⟨en1, (Result.ok_injective h3bv).symm, hpp⟩)
              | Err e2 =>
                cases Result.ok_injective h3a
                exact .inr (.inr ⟨e2, en1, (Result.ok_injective h3bv).symm, hpp,
                  FailureIn.of_plain (charge_probe_errP (bodyAt_of hcp))⟩)
            · rw [evalWith_dite_neg (p := (s4.red = nbe.NONE)) hred] at h3a
              obtain ⟨h3a, -⟩ := MBody.evalWith_lift_ok h3a
              cases Result.ok_injective h3a
              exact .inr (.inl ⟨en, (Result.ok_injective h3bv).symm, EnginePost.refl hinv⟩)
          · rw [evalWith_dite_neg (p := (len = 1#u32)) hlen] at h3a
            obtain ⟨h3av, h3aq⟩ := MBody.evalWith_lift_ok h3a
            cases Result.ok_injective h3av
            exact .inl ⟨(Result.ok_injective h3bv).symm, h3bq.trans h3aq⟩
    rcases hgate with ⟨rfl, hqg⟩ | ⟨en1, rfl, hpp⟩ | ⟨e2, en1, rfl, hpp, hf⟩
    rotate_left
    · obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hk
      cases Result.ok_injective hs1
      dsimp only at h2
      obtain ⟨h2, -⟩ := MBody.evalWith_lift_ok h2
      cases Result.ok_injective h2
      constructor
      · intro _ _ hc'; cases hc'
      · intro en' res tort' pow' stp' trail' u hc'
        cases hc'
        exact ⟨G, aCur, hpp, hread.mono hpp.ext, fun _ hk => hk, LocalOrigin.Refines.refl _,
          fun _ _ _ => .whnfRefl,
          trailOK_step htrail hpp (fun _ hk => hk) (LocalOrigin.Refines.refl _) (fun _ _ _ => .whnfRefl)⟩
    · obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hk
      cases Result.ok_injective hs1
      dsimp only at h2
      obtain ⟨h2, -⟩ := MBody.evalWith_lift_ok h2
      cases Result.ok_injective h2
      constructor
      · intro res en' hc'; cases hc'; exact ⟨G, e2, rfl, hpp, hf⟩
      · intro _ _ _ _ _ _ _ hc'; cases hc'
    rw [hqg] at hk
    obtain ⟨⟨r0, self1⟩, qStep, hstepT, hs1⟩ := bind_call_ok hk
    have hlegStep : AllReplies (LegalReply cl own) qStep := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hstepT; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hstepOut⟩ := hStep q hleg hinv hread hbel hallow (atCursor_of hstepT)
    cases r0 with
    | Err e2 =>
      obtain ⟨hs1', hq1Eq⟩ := MBody.evalWith_lift_ok hs1
      subst hq1Eq
      have hs1Eq : s1 = .inr (.inr (.Err e2, self1)) := (Result.ok_injective hs1').symm
      subst hs1Eq
      dsimp only at h2
      obtain ⟨h2, -⟩ := MBody.evalWith_lift_ok h2
      have houtEq : out = .inr (.Err e2, self1) := (Result.ok_injective h2).symm
      subst houtEq
      constructor
      · intro res en' hc'; cases hc'; exact ⟨G1, e2, rfl, hp1, by receipt⟩
      · intro _ _ _ _ _ _ _ hc'; cases hc'
    | Ok val =>
      obtain ⟨s2, q2, hs2, hs1⟩ := MBody.evalWith_bind_ok hs1
      obtain ⟨hs1', hq1Eq⟩ := MBody.evalWith_lift_ok hs1
      subst hq1Eq
      have hcurSlot1 : ∃ sl1, self1.s.vals.val[cur.val]? = some sl1 ∧ sl1.val = .Neutral hd sp := by
        have hsv1 := hp1.ext.vals cur (.Neutral hd sp) (by simp [Rd.slotVal, hget, hneu])
        unfold Rd.slotVal at hsv1
        cases hg1 : self1.s.vals.val[cur.val]? with
        | none => simp [hg1] at hsv1
        | some sl1 => simp [hg1] at hsv1; exact ⟨sl1, rfl, hsv1⟩
      obtain ⟨sl1, hget1, hneu1⟩ := hcurSlot1
      have hcurOrig1 : G1.handles.val cur = G.handles.val cur := hp1.ghost.valOrigin hread
      cases val with
      | none =>
        obtain ⟨hs2', -⟩ := MBody.evalWith_lift_ok hs2
        obtain ⟨trail1, hpush, hs2'⟩ := bind_eq_ok hs2'
        have hs2Eq : s2 = Sum.inl (self1, cur, trail1) := (Result.ok_injective hs2').symm
        subst hs2Eq
        have hs1Eq : s1 = .inl (self1, cur, trail1, nbe.NONE) := (Result.ok_injective hs1').symm
        subst hs1Eq
        dsimp only at h2
        obtain ⟨h2, -⟩ := MBody.evalWith_lift_ok h2
        have houtEq : out = .inl (self1, cur, tortoise, power, steps, trail1, nbe.NONE) := (Result.ok_injective h2).symm
        subst houtEq
        have htrVal := smallvec_push_val hpush
        have htrail1 : TrailOK W G1 self1 cur aCur trail1.data.val := by
          intro node hmem
          rw [htrVal] at hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact trailOK_step htrail hp1 (fun _ hk => hk)
              (by rw [hcurOrig1]; exact LocalOrigin.Refines.refl _)
              (fun _ _ _ => .whnfRefl) node hmem
          · simp at hmem; subst hmem
            exact ⟨sl1, hd, sp, aCur, hget1, hneu1, hread.mono hp1.ext, fun _ hk => hk,
              LocalOrigin.Refines.refl _, fun _ _ _ => .whnfRefl⟩
        constructor
        · intro _ _ hc'; cases hc'
        · intro en' res tort' pow' stp' trail' u hc'
          cases hc'
          exact ⟨G1, aCur, hp1, hread.mono hp1.ext, fun _ hk => hk,
            by rw [hcurOrig1]; exact LocalOrigin.Refines.refl _,
            fun _ _ _ => .whnfRefl, htrail1⟩
      | some r1 =>
        obtain ⟨b1, hb1R, hsc1, hu1, hstepEv⟩ := hstepOut
        have hwhnf1 : Evidence W G1.locals (G.handles.val cur) (.whnf aCur b1) :=
          fun Δ' hcur hΔ' => .whnfStep (hstepEv Δ' hcur hΔ') .whnfRefl
        obtain ⟨v2, hv2, hs2⟩ := bind_lift_ok hs2
        obtain ⟨v3, hv3, hs2⟩ := bind_lift_ok hs2
        obtain ⟨slR1, hgetR1, hslR1Val, hsvR1⟩ := view_val_spec hv2 hv3
        obtain ⟨b, hb, hs2⟩ := bind_lift_ok hs2
        by_cases hbT : b = true
        · have hs2a := (evalWith_dite_pos hbT).symm.trans hs2
          subst hbT
          have ⟨hdR1, spR1, hv3Eq⟩ : ∃ hdR1 spR1, v3 = .Neutral hdR1 spR1 := by
            cases v3 with
            | Neutral hdR1 spR1 => exact ⟨hdR1, spR1, rfl⟩
            | _ => cases Result.ok_injective hb
          subst hv3Eq
          obtain ⟨b1Eq, -, hs2⟩ := bind_lift_ok hs2a
          by_cases hcyc : b1Eq = true
          · replace hs2 := (evalWith_dite_pos hcyc).symm.trans hs2
            have hfailBranch : ∃ f selfF, s2 = .inr (.inr (.Err f, selfF)) ∧
                EnginePost W G1 Δ self1 selfF G1 ∧ FailureIn W G1 Δ selfF f := by
              by_cases hprobe : core.option.Option.is_some self1.probe = true
              · replace hs2 := (evalWith_dite_pos hprobe).symm.trans hs2
                obtain ⟨hs2', -⟩ := MBody.evalWith_lift_ok hs2
                obtain ⟨d, -, hs2'⟩ := bind_eq_ok hs2'
                obtain ⟨⟨f, selfF⟩, hfl, hs2'⟩ := bind_eq_ok hs2'
                have hpAb : EnginePost W G1 Δ self1 { self1 with aborted := true } G1 :=
                  hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
                exact ⟨f, selfF, (Result.ok_injective hs2').symm,
                  hpAb.trans (EnginePost.of_fail hpAb.inv hfl),
                  FailureIn.of_plain (fail_from_diag_plain hfl)⟩
              · replace hs2 := (evalWith_dite_neg hprobe).symm.trans hs2
                obtain ⟨b3, -, hs2⟩ := bind_lift_ok hs2
                by_cases hlim : b3 = true
                · replace hs2 := (evalWith_dite_pos hlim).symm.trans hs2
                  obtain ⟨b4, -, hs2⟩ := bind_lift_ok hs2
                  have hpStop : EnginePost W G1 Δ self1 { self1 with budget := b4 } G1 :=
                    hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
                  obtain ⟨⟨r2, selfH⟩, qH, hhb, hs2⟩ := bind_body_ok hs2
                  have hpH := hpStop.trans (Inv.of_heartbeatP hpStop.inv (bodyAt_of hhb))
                  obtain ⟨hs2', -⟩ := MBody.evalWith_lift_ok hs2
                  cases r2 with
                  | Ok _ =>
                    obtain ⟨d, -, hs2'⟩ := bind_eq_ok hs2'
                    obtain ⟨⟨f, selfF⟩, hfl, hs2'⟩ := bind_eq_ok hs2'
                    exact ⟨f, selfF, (Result.ok_injective hs2').symm,
                      hpH.trans (EnginePost.of_fail hpH.inv hfl),
                      FailureIn.of_plain (fail_from_diag_plain hfl)⟩
                  | Err e2 =>
                    exact ⟨e2, selfH, (Result.ok_injective hs2').symm, hpH,
                      FailureIn.of_plain (heartbeat_errP (bodyAt_of hhb))⟩
                · replace hs2 := (evalWith_dite_neg hlim).symm.trans hs2
                  obtain ⟨hs2', -⟩ := MBody.evalWith_lift_ok hs2
                  obtain ⟨d, -, hs2'⟩ := bind_eq_ok hs2'
                  obtain ⟨⟨f, selfF⟩, hfl, hs2'⟩ := bind_eq_ok hs2'
                  exact ⟨f, selfF, (Result.ok_injective hs2').symm,
                    EnginePost.of_fail hp1.inv hfl,
                    FailureIn.of_plain (fail_from_diag_plain hfl)⟩
            obtain ⟨f, selfF, hs2Eq, hpF, hfF⟩ := hfailBranch
            subst hs2Eq
            have hs1Eq : s1 = .inr (.inr (.Err f, selfF)) := (Result.ok_injective hs1').symm
            subst hs1Eq
            dsimp only at h2
            obtain ⟨h2, -⟩ := MBody.evalWith_lift_ok h2
            have houtEq : out = .inr (.Err f, selfF) := (Result.ok_injective h2).symm
            subst houtEq
            constructor
            · intro res en' hc'; cases hc'; exact ⟨G1, f, rfl, hp1.trans hpF, hfF⟩
            · intro _ _ _ _ _ _ _ hc'; cases hc'
          · replace hs2 := (evalWith_dite_neg hcyc).symm.trans hs2
            obtain ⟨hs2', hq2Eq⟩ := MBody.evalWith_lift_ok hs2
            subst hq2Eq
            obtain ⟨trail1, hpush, hs2'⟩ := bind_eq_ok hs2'
            obtain ⟨steps1, -, hs2'⟩ := bind_eq_ok hs2'
            have htrVal := smallvec_push_val hpush
            have htrail1 : TrailOK W G1 self1 r1 b1 trail1.data.val := by
              intro node hmem
              rw [htrVal] at hmem
              rcases List.mem_append.mp hmem with hmem | hmem
              · exact trailOK_step htrail hp1 hsc1 hu1 hwhnf1 node hmem
              · simp at hmem; subst hmem
                exact ⟨sl1, hd, sp, aCur, hget1, hneu1, hread.mono hp1.ext, hsc1,
                  hcurOrig1.symm ▸ hu1, hcurOrig1.symm ▸ hwhnf1⟩
            have hrecArg : ∃ tort1 pow1 stp1,
                s2 = .inr (.inl (self1, v0, scanning, r1, tort1, pow1, stp1, trail1, e1, c1)) := by
              by_cases hpow : steps1 = power
              · simp only [hpow, ↓reduceIte] at hs2'
                obtain ⟨power1, -, hs2'⟩ := bind_eq_ok hs2'
                exact ⟨r1, power1, 0#usize, (Result.ok_injective hs2').symm⟩
              · simp only [hpow, ↓reduceIte] at hs2'
                exact ⟨tortoise, power, steps1, (Result.ok_injective hs2').symm⟩
            obtain ⟨tort1, pow1, stp1, hs2Eq⟩ := hrecArg
            subst hs2Eq
            have hs1Eq : s1 = .inr (.inl (self1, v0, scanning, r1, tort1, pow1, stp1, trail1, e1, c1)) :=
              (Result.ok_injective hs1').symm
            subst hs1Eq
            dsimp only at h2
            obtain ⟨hrecErr, hrecOk⟩ := hLoop q1 hlegStep
              hp1.inv hgetR1 hslR1Val hb1R (hp1.sameD.symm ▸ hsc1 _ hbel) (hu1 Δ hallow) htrail1
              (atCursor_of (MBody.evalWith_call_ok h2))
            constructor
            · intro res en' hout
              obtain ⟨G2, err, rfl, hp2, hf2⟩ := hrecErr res en' hout
              exact ⟨G2, err, rfl, hp1.trans hp2, hf2⟩
            · intro en' res tort' pow' stp' trail' u hout
              obtain ⟨G2, b2, hp2, hresR, hsc2, hu2, hwhnf2, htrail2⟩ := hrecOk en' res tort' pow' stp' trail' u hout
              refine ⟨G2, b2, hp1.trans hp2, hresR, fun k hk => hsc2 k (hsc1 k hk),
                hu2.trans hu1, fun Δ' hcur hΔ' => ?_, htrail2⟩
              have h1 := Evidence.mono_locals hp2.ghost.locals hwhnf1 Δ' hcur hΔ'
              have h2' := hwhnf2 Δ' hcur (hu1 Δ' hΔ')
              exact whnf_trans h1 h2'
        · replace hs2 := (evalWith_dite_neg hbT).symm.trans hs2
          obtain ⟨hs2', -⟩ := MBody.evalWith_lift_ok hs2
          obtain ⟨trail1, hpush, hs2'⟩ := bind_eq_ok hs2'
          have hs2Eq : s2 = .inl (self1, r1, trail1) := (Result.ok_injective hs2').symm
          subst hs2Eq
          have hs1Eq : s1 = .inl (self1, r1, trail1, nbe.NONE) := (Result.ok_injective hs1').symm
          subst hs1Eq
          dsimp only at h2
          obtain ⟨h2, -⟩ := MBody.evalWith_lift_ok h2
          have houtEq : out = .inl (self1, r1, tortoise, power, steps, trail1, nbe.NONE) := (Result.ok_injective h2).symm
          subst houtEq
          have htrVal := smallvec_push_val hpush
          have htrail1 : TrailOK W G1 self1 r1 b1 trail1.data.val := by
            intro node hmem
            rw [htrVal] at hmem
            rcases List.mem_append.mp hmem with hmem | hmem
            · exact trailOK_step htrail hp1 hsc1 hu1 hwhnf1 node hmem
            · simp at hmem; subst hmem
              exact ⟨sl1, hd, sp, aCur, hget1, hneu1, hread.mono hp1.ext, hsc1,
                hcurOrig1.symm ▸ hu1, hcurOrig1.symm ▸ hwhnf1⟩
          constructor
          · intro _ _ hc'; cases hc'
          · intro en' res tort' pow' stp' trail' u hc'
            cases hc'
            exact ⟨G1, b1, hp1, hb1R, hsc1, hu1, hwhnf1, htrail1⟩

theorem whnf_walk_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkLoop0Spec W (fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_loop0.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8, x9, x10))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkSpec W (fun en v b =>
        atCursor (fun x => (whnfWalkMember x).evalWith cc (whnfWalkMember x).entry) q (en, v, b)) := by
  intro q hleg G Δ en en' v scanning slot hd sp a r hinv hget hneu hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [whnfWalkMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk.member.eq_body] at h
  obtain ⟨trail, hnew, h1⟩ := bind_lift_ok h
  have htrEmpty : trail.data.val = [] := by
    unfold smallvec.SmallVec.new at hnew
    cases Result.ok_injective hnew
    rfl
  obtain ⟨s, _, hloop0T, h2⟩ := bind_call_ok h1
  obtain ⟨hErr, hOk⟩ := hLoop q hleg
    hinv hget hneu hread hbel hallow (fun _ hmem => by rw [htrEmpty] at hmem; cases hmem) (atCursor_of hloop0T)
  obtain ⟨h2, -⟩ := MBody.evalWith_lift_ok h2
  cases s with
  | inr p =>
    obtain ⟨res, e1⟩ := p
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    obtain ⟨G1, err, rfl, hp1, hf1⟩ := hErr res e1 rfl
    exact ⟨G1, hp1, hf1⟩
  | inl t =>
    obtain ⟨e, cur, tort, pow, stp, trail1, u⟩ := t
    obtain ⟨G1, b, hp1, hcurR, hsc1, hu1, hwhnf1, htrail1⟩ := hOk e cur tort pow stp trail1 u rfl
    cases scanning with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
      exact ⟨G1, hp1, b, hcurR, hsc1, hu1, hwhnf1⟩
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨iter, hiter, h3⟩ := bind_eq_ok h2
    obtain ⟨⟨e1, cur1⟩, hloop1, h4⟩ := bind_eq_ok h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
    have hiterEq : iter.remaining = trail1.data.val := by
      unfold smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter at hiter
      cases Result.ok_injective hiter
      rfl
    obtain ⟨hp2, rfl⟩ := whnf_walk_loop1_spec hp1.inv hcurR (hiterEq ▸ htrail1) hloop1
    exact ⟨G1, hp1.trans hp2, b, hcurR.mono hp2.ext, hsc1, hu1,
      Evidence.mono_locals hp2.ghost.locals hwhnf1⟩

theorem scoped_whnf_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hWalk : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      NeutralWhnfSpec W (fun en v =>
        atCursor (fun x => (scopedWhnfMember x).evalWith cc (scopedWhnfMember x).entry) q (en, v)) := by
  intro q hleg G Δ en en' v slot hd sp a r hinv hget hneu hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [scopedWhnfMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.member.eq_body] at h
  obtain ⟨cp, hcp, h1⟩ := bind_lift_ok h
  obtain ⟨i1, hi1, h2⟩ := bind_lift_ok h1
  obtain ⟨i2, hi2, h3⟩ := bind_lift_ok h2
  obtain ⟨v1, hv1, h4⟩ := bind_lift_ok h3
  have htrial1 : TrialEvalsOK W G { en with first_trial_env := i1, trial_evals := v1 } := by
    intro entry hmem hne
    rcases vec_resize_eval_mem hv1 entry hmem with hold | hfill
    · exact hinv.trialEvals entry hold hne
    · subst hfill; exact absurd rfl hne
  have hpPrep : EnginePost W G Δ en { en with first_trial_env := i1, trial_evals := v1 } G :=
    hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl htrial1
  obtain ⟨⟨result, self1⟩, _, hwalkT, h5⟩ := bind_call_ok h4
  obtain ⟨G1, hpWalk, hwalkOut⟩ := hWalk q hleg hpPrep.inv hget hneu hread hbel hallow (atCursor_of hwalkT)
  have hp01 : EnginePost W G Δ en self1 G1 := hpPrep.trans hpWalk
  obtain ⟨h5, -⟩ := MBody.evalWith_lift_ok h5
  obtain ⟨b, _, h6⟩ := bind_eq_ok h5
  obtain ⟨adm, _, h7⟩ := bind_eq_ok h6
  obtain ⟨s, hs, h8⟩ := bind_eq_ok h7
  have hdrain : ∀ (s1 : nbe.Store) (result1 : core.result.Result nbe.V nbe.Fail),
      s1 = self1.s → result1 = result →
      (do
        let (iter, v2) ← alloc.vec.Vec.drain alloc.alloc.Global
          (core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds Usize) self1.trial_evals ()
        let s2 ← nbe.reduction.Engine.scoped_whnf_loop iter s1
        ok (result1, { self1 with s := s2, admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 })) =
        ok (r, en') →
      WhnfResult W G Δ en en' v a r := by
    intro s1 result1 hs1Eq hres1Eq hTail
    subst s1; subst result1
    obtain ⟨⟨iter, v2⟩, hdrv, hTail⟩ := bind_eq_ok hTail
    obtain ⟨s2, hloop, hTail⟩ := bind_eq_ok hTail
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hTail)
    obtain ⟨hrem, hv2Empty⟩ := vec_drain_full_spec hdrv
    have hpLoop : EnginePost W G1 Δ self1 { self1 with s := s2 } G1 :=
      scoped_whnf_loop_spec hpWalk.inv (hrem ▸ hpWalk.inv.trialEvals) hloop
    have hpTail : EnginePost W G1 Δ { self1 with s := s2 }
        { self1 with s := s2, admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 } G1 :=
      hpLoop.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ hmem => by rw [hv2Empty] at hmem; cases hmem)
    have hpAll := hp01.trans (hpLoop.trans hpTail)
    refine ⟨G1, hpAll, ?_⟩
    cases result with
    | Err _ => exact FailureIn.post (hpLoop.trans hpTail) rfl hwalkOut
    | Ok out =>
      obtain ⟨bOut, hbOut, hsc, hu, hev⟩ := hwalkOut
      exact ⟨bOut, hbOut.mono (hpLoop.trans hpTail).ext, hsc, hu, hev⟩
  cases result with
  | Err e0 =>
    have hsEq : s = .inl (self1.s, .Err e0) := (Result.ok_injective hs).symm
    subst hsEq
    exact hdrain self1.s (.Err e0) rfl rfl h8
  | Ok out =>
    obtain ⟨bOut, hbOut, hsc, hu, hev⟩ := hwalkOut
    simp only [lift, bind_ok] at hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    cases s1 with
    | inl s2 =>
      have hsEq : s = .inl (s2, .Ok out) := (Result.ok_injective hs).symm
      subst hsEq
      have hs2Eq : s2 = self1.s := by
        split at hs1
        · split at hs1
          · obtain ⟨v2, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨self2, _, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
          · exact (Sum.inl.inj (Result.ok_injective hs1)).symm
        · exact (Sum.inl.inj (Result.ok_injective hs1)).symm
      exact hdrain s2 (.Ok out) hs2Eq rfl h8
    | inr p =>
      have hsEq : s = .inr p := (Result.ok_injective hs).symm
      subst hsEq
      have hpEq : p = (r, en') := Result.ok_injective h8
      subst hpEq
      split at hs1
      · rename_i hlt
        split at hs1
        · rename_i hlocEq
          obtain ⟨v2, hv2Clear, hs1⟩ := bind_eq_ok hs1
          obtain ⟨self2, hrest, hs1⟩ := bind_eq_ok hs1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
          have hv2Empty := vec_clear_val hv2Clear
          have houtLt : out.val < cp.vals.val.length := by
            simpa [UScalar.lt_equiv, cast_u32_usize_val, alloc.vec.Vec.len] using hlt
          have hlocLen : self1.s.locals.val.length = cp.locals.val := by
            simpa [alloc.vec.Vec.len] using congrArg UScalar.val hlocEq
          have hvOrig1 : G1.handles.val v = G.handles.val v := hp01.ghost.valOrigin hread
          obtain ⟨hpRest, hbOut2⟩ := checkpoint_restore_spec
            (en1' := { self1 with admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 })
            hinv hcp hp01
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv2Empty⟩
            hget hneu hread houtLt hlocLen hbOut hsc (hvOrig1.symm ▸ hu) (hvOrig1.symm ▸ hev) hrest
          exact ⟨G1, hpRest, bOut, hbOut2, hsc, hu, hev⟩
        · cases Result.ok_injective hs1
      · cases Result.ok_injective hs1

theorem observe_whnf_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hScoped : ∀ q, AllReplies (LegalReply cl own) q →
      NeutralWhnfSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.index) q (x1, x2)))
    (hWalk : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ObserveWhnfSpec W (fun en v nm start =>
        atCursor (fun x => (observeWhnfMember x).evalWith cc (observeWhnfMember x).entry) q (en, v, nm, start)) := by
  intro q hleg G Δ en en' v nm start slot hd sp a r hinv hget hneu hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [observeWhnfMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.observe_whnf.member.eq_body] at h
  obtain ⟨b, _, h1⟩ := bind_lift_ok h
  obtain ⟨s, q1, hs, h2⟩ := MBody.evalWith_bind_ok h1
  cases s with
  | inl u =>
    dsimp only at h2
    have hq1Eq : q1 = q := by
      by_cases hb : b = true
      · replace hs := (evalWith_dite_pos hb).symm.trans hs
        obtain ⟨a1, _, hs⟩ := bind_lift_ok hs
        obtain ⟨a2, _, hs⟩ := bind_lift_ok hs
        obtain ⟨s1, q_1, hs1, hs⟩ := MBody.evalWith_bind_ok hs
        obtain ⟨hs, hq1⟩ := MBody.evalWith_lift_ok hs
        by_cases hge : start ≥ a2
        · replace hs1 := (evalWith_dite_pos hge).symm.trans hs1
          obtain ⟨a3, _, hs1⟩ := bind_lift_ok hs1
          obtain ⟨s2, q_2, hs2, hs1⟩ := MBody.evalWith_bind_ok hs1
          obtain ⟨hs1, hq2⟩ := MBody.evalWith_lift_ok hs1
          by_cases hlt1 : start < a3
          · replace hs2 := (evalWith_dite_pos hlt1).symm.trans hs2
            obtain ⟨lsz, _, hs2⟩ := bind_lift_ok hs2
            obtain ⟨a4, _, hs2⟩ := bind_lift_ok hs2
            obtain ⟨a5, _, hs2⟩ := bind_lift_ok hs2
            by_cases hlt2 : lsz < a5
            · replace hs2 := (evalWith_dite_pos hlt2).symm.trans hs2
              obtain ⟨⟨_, _⟩, _, _, hs2⟩ := bind_call_ok hs2
              obtain ⟨hs2, -⟩ := MBody.evalWith_lift_ok hs2
              cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
            · replace hs2 := (evalWith_dite_neg hlt2).symm.trans hs2
              obtain ⟨_, hq3⟩ := MBody.evalWith_lift_ok hs2
              exact hq1.trans (hq2.trans hq3)
          · replace hs2 := (evalWith_dite_neg hlt1).symm.trans hs2
            obtain ⟨_, hq3⟩ := MBody.evalWith_lift_ok hs2
            exact hq1.trans (hq2.trans hq3)
        · replace hs1 := (evalWith_dite_neg hge).symm.trans hs1
          obtain ⟨_, hq2⟩ := MBody.evalWith_lift_ok hs1
          exact hq1.trans hq2
      · replace hs := (evalWith_dite_neg hb).symm.trans hs
        obtain ⟨_, hq1⟩ := MBody.evalWith_lift_ok hs
        exact hq1
    subst q1
    obtain ⟨⟨result, self1⟩, _, hwalkT, h3⟩ := bind_call_ok h2
    obtain ⟨h3, -⟩ := MBody.evalWith_lift_ok h3
    obtain ⟨b1, _, h4⟩ := bind_eq_ok h3
    obtain ⟨G1, hp1, hwalkOut⟩ := hWalk q hleg hinv hget hneu hread hbel hallow (atCursor_of hwalkT)
    cases b1 with
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
      exact ⟨G1, hp1, hwalkOut⟩
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
      have hpAdm : EnginePost W G1 Δ self1
          { self1 with admission := { self1.admission with head := some nm } } G1 :=
        hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
      refine ⟨G1, hp1.trans hpAdm, ?_⟩
      cases result with
      | Err _ => receipt
      | Ok out => exact hwalkOut
  | inr p =>
    dsimp only at h2
    obtain ⟨h2, -⟩ := MBody.evalWith_lift_ok h2
    have hpEq : p = (r, en') := Result.ok_injective h2
    subst hpEq
    have hscoped : ∃ q', cc Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.index (en, v) q = ok ((r, en'), q') := by
      by_cases hb : b = true
      · replace hs := (evalWith_dite_pos hb).symm.trans hs
        obtain ⟨a1, _, hs⟩ := bind_lift_ok hs
        obtain ⟨a2, _, hs⟩ := bind_lift_ok hs
        obtain ⟨s1, _, hs1, hs⟩ := MBody.evalWith_bind_ok hs
        obtain ⟨hs, -⟩ := MBody.evalWith_lift_ok hs
        cases s1 with
        | inl _ => cases Result.ok_injective hs
        | inr p1 =>
          have hp1Eq : p1 = (r, en') := Sum.inr.inj (Result.ok_injective hs)
          subst hp1Eq
          by_cases hge : start ≥ a2
          · replace hs1 := (evalWith_dite_pos hge).symm.trans hs1
            obtain ⟨a3, _, hs1⟩ := bind_lift_ok hs1
            obtain ⟨s2, _, hs2, hs1⟩ := MBody.evalWith_bind_ok hs1
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            cases s2 with
            | inl _ => cases Result.ok_injective hs1
            | inr p2 =>
              have hp2Eq : p2 = (r, en') := Sum.inr.inj (Result.ok_injective hs1)
              subst hp2Eq
              by_cases hlt1 : start < a3
              · replace hs2 := (evalWith_dite_pos hlt1).symm.trans hs2
                obtain ⟨lsz, _, hs2⟩ := bind_lift_ok hs2
                obtain ⟨a4, _, hs2⟩ := bind_lift_ok hs2
                obtain ⟨a5, _, hs2⟩ := bind_lift_ok hs2
                by_cases hlt2 : lsz < a5
                · replace hs2 := (evalWith_dite_pos hlt2).symm.trans hs2
                  obtain ⟨⟨res, self1⟩, q', hsc, hs2⟩ := bind_call_ok hs2
                  obtain ⟨hs2, -⟩ := MBody.evalWith_lift_ok hs2
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))
                  exact ⟨q', hsc⟩
                · replace hs2 := (evalWith_dite_neg hlt2).symm.trans hs2
                  obtain ⟨hs2, -⟩ := MBody.evalWith_lift_ok hs2
                  cases Result.ok_injective hs2
              · replace hs2 := (evalWith_dite_neg hlt1).symm.trans hs2
                obtain ⟨hs2, -⟩ := MBody.evalWith_lift_ok hs2
                cases Result.ok_injective hs2
          · replace hs1 := (evalWith_dite_neg hge).symm.trans hs1
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            cases Result.ok_injective hs1
      · replace hs := (evalWith_dite_neg hb).symm.trans hs
        obtain ⟨hs, -⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective hs
    obtain ⟨q', hsc⟩ := hscoped
    exact hScoped q hleg hinv hget hneu hread hbel hallow (atCursor_of hsc)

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
    obtain ⟨i, hi, h3⟩ := bind_lift_ok h3
    have hiEq : i = UScalar.cast .Usize v := (Result.ok_injective hi).symm
    subst hiEq
    obtain ⟨s, hs, h4⟩ := bind_lift_ok h3
    have hsEq : s = slot := by
      have hg := vec_index_usize_eq hs
      rw [cast_u32_usize_val, hget] at hg
      exact (Option.some.inj hg).symm
    subst hsEq
    by_cases hhit : (s.whnf_or_domain != nbe.NONE) = true
    · replace h4 := (evalWith_dite_pos hhit).symm.trans h4
      obtain ⟨h4, -⟩ := MBody.evalWith_lift_ok h4
      simp only [lift, bind_ok] at h4
      obtain ⟨s1, hs1, h5⟩ := bind_eq_ok h4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h5)
      have hs1Eq : s1 = s := by
        have hg := vec_index_usize_eq hs1
        rw [cast_u32_usize_val, hget] at hg
        exact (Option.some.inj hg).symm
      subst s1
      have hneNone : s.whnf_or_domain ≠ nbe.NONE := by simpa [bne_iff_ne] using hhit
      have hmemoEq : s.whnfMemo = s.whnf_or_domain := by simp [nbe.Slot.whnfMemo, hslVal]
      obtain ⟨a0, b0, ha0, hb0, hsc0, hu0, hev0⟩ := hinv.cache.whnf v s hget (by rw [hmemoEq]; exact hneNone)
      rw [hmemoEq] at hb0 hu0
      have haEq : a0 = a := Reads.functional ha0 hread
      subst haEq
      exact ⟨G, EnginePost.refl hinv, b0, hb0, hsc0, hu0, hev0⟩
    · replace h4 := (evalWith_dite_neg hhit).symm.trans h4
      by_cases hin : en.in_whnf = true
      · replace h4 := (evalWith_dite_pos hin).symm.trans h4
        exact hWalk q hleg hinv hget hslVal hread hbel hallow (atCursor_of (MBody.evalWith_call_ok h4))
      · replace h4 := (evalWith_dite_neg hin).symm.trans h4
        have hinvT : Inv W G Δ { en with in_whnf := true } :=
          (hinv.of_control (en' := { en with in_whnf := true })
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals).inv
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
          exact whnf_in_whnf_toggle hinv
            (hWalk q hleg hinvT hget hslVal hread hbel hallow (atCursor_of hwkT))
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
                  exact whnf_in_whnf_toggle hinv
                    (hObs q hleg hinvT hget hslVal hread hbel hallow (atCursor_of hobsT))
                | Opaque | Inductive | Constructor | Recursor | QuotMk | QuotLift | QuotInd =>
                  dsimp only at h4; exact hwalkTail h4
              | Var _ _ | Local _ | Proj _ _ _ => dsimp only at h4; exact hwalkTail h4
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
