import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L015_0
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.RegionRoute

/-!
# Physical-Gate Proof 5: `apply` (`Proof.Core.apply`) and `apply_stuck`

Proves `apply_stuck_spec`, `apply_step`, and `apply_stepP`:
- `Neutral head sp`: allocates via `Inv.of_neutral_apply_slice`, using `Inv.valsClass` to
  establish `NeutralApplication` (`Derives.neutralApp`).
- `Lam d env1 body`: extends via `eval_under_args`, combining `ClosureOriginOK` with
  `Derives.beta`.
- `Sort | Pi | Nat | Str`: allocates a stuck neutral application via `apply_stuck`
  (`Derives.stuckApp` + `Derives.neutralApp`).
- Internal values (`LamType | Unused`): returns `Err` via `fail_str`, preserving `EnginePost`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private def ApplyResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (f a : nbe.V) (vf va : CVal) (r : core.result.Result nbe.V nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok out =>
      ∃ vr, ReadsVal (EngineRd en') out vr ∧
        ScopedBy (fun k => vf.Below k ∧ va.Below k) vr ∧
        UsableBy ((G.handles.val f).join (G.handles.val a)) (G'.handles.val out) ∧
        Evidence W G'.locals ((G.handles.val f).join (G.handles.val a)) (.apply vf va vr)

theorem neutralApp_of_slot {W G Δ} {en : nbe.Engine} {f : nbe.V} {hd : nbe.Head} {sp : U32}
    {ch : CHead} {args : List CVal} {va : CVal}
    (hinv : Inv W G Δ en) (hsv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch) :
    NeutralApplication W ch args va := by
  intro n _ _ hhd _ _
  subst hhd
  cases hh with
  | const _ =>
    rcases hinv.valsClass f _ sp n _ .Constructor hsv rfl with heq | hne
    · exact ⟨heq.symm, fun h => by cases h⟩
    · cases hne

private theorem apply_neutral_ok {W G Δ} {en en' : nbe.Engine}
    {f a : nbe.V} {hd : nbe.Head} {sp : U32} {ch : CHead} {args : List CVal}
    {bvs : List nbe.V} {va : CVal} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch)
    (hspR : Reads (EngineRd en) .spine sp args)
    (hbvs : SpineHandles (EngineRd en) sp bvs)
    (hreadA : ReadsVal (EngineRd en) a va)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowA : (G.handles.val a).Allows Δ)
    (hna : NeutralApplication W ch args va)
    (h : (do
      let s ← lift (Array.to_slice (Array.make 1#usize [a]))
      let (v2, self1) ← nbe.Engine.neutral_apply_slice en hd sp s
      ok (core.result.Result.Ok v2, self1)) = ok (r, en')) :
    ApplyResult W G Δ en en' f a (.neutral ch args) va r := by
  simp only [lift, bind_ok] at h
  obtain ⟨⟨v2, self1⟩, hnas, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hsliceVal : (Array.to_slice (Array.make 1#usize [a])).val = [a] := rfl
  have hextra : List.Forall₂ (ReadsVal (EngineRd en))
      (Array.to_slice (Array.make 1#usize [a])).val [va] := by
    rw [hsliceVal]
    exact .cons hreadA .nil
  have ⟨hGfEq, hargUs, hheadCh⟩ := hinv.neuOrigin f hd sp bvs hsv hbvs
  have hfa := LocalOrigin.join_allows_refines hallowF hallowA
  have hjoinEq :
      ((headOrigin G (EngineRd en) hd).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
        (LocalOrigin.joinList ((Array.to_slice (Array.make 1#usize [a])).val.map G.handles.val)) =
      (G.handles.val f).join (G.handles.val a) := by
    rw [← hGfEq, hsliceVal]
    simp [LocalOrigin.joinList, LocalOrigin.join_independent_right]
  have hcompat : ∀ u ∈ bvs ++ (Array.to_slice (Array.make 1#usize [a])).val,
      UsableBy (((headOrigin G (EngineRd en) hd).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
        (LocalOrigin.joinList ((Array.to_slice (Array.make 1#usize [a])).val.map G.handles.val)))
        (G.handles.val u) := by
    rw [hjoinEq]
    intro u hu
    rw [hsliceVal] at hu
    rcases List.mem_append.mp hu with hub | hua
    · exact (hargUs u hub).trans hfa.2.1
    · simp at hua; subst hua; exact hfa.2.2
  obtain ⟨G', hp, hreadV2, hGv2⟩ := Inv.of_neutral_apply_slice hinv hh hspR hbvs hextra
    (fun n ls c hh' => hinv.valsClass f hd sp n ls c hsv hh') hheadCh hcompat hnas
  rw [hjoinEq] at hGv2
  refine ⟨G', hp, .neutral ch (args ++ [va]), hreadV2, ?_, ?_, fun _ _ _ => .neutralApp hna⟩
  · intro k ⟨hfB, haB⟩
    cases hfB with
    | neutral hhB hargsB =>
      refine .neutral hhB (fun x hx => ?_)
      rcases List.mem_append.mp hx with hx | hx
      · exact hargsB x hx
      · simp at hx; subst hx; exact haB
  · rw [hGv2]; exact LocalOrigin.Refines.refl _

private theorem applySpine_stuck_rest {W : World} {Δ : Ctx} {vf : CVal} :
    ∀ {base rest : List CVal}, base ≠ [] →
      Derives W Δ (.applySpine (.neutral (.stuck vf) base) rest (.neutral (.stuck vf) (base ++ rest)))
  | _, [], _ => by simpa using (Derives.applySpineNil (W := W) (Δ := Δ))
  | base, x :: xs, hne => by
    have h1 : Derives W Δ (.apply (.neutral (.stuck vf) base) x (.neutral (.stuck vf) (base ++ [x]))) :=
      .neutralApp (fun _ _ _ hhd _ _ => by cases hhd)
    have h2 := applySpine_stuck_rest (W := W) (Δ := Δ) (vf := vf) (base := base ++ [x]) (rest := xs) (by simp)
    rw [List.append_assoc, List.singleton_append] at h2
    exact .applySpineCons h1 h2

private theorem neutral_apply_head_to_slice {en en' : nbe.Engine} {hd : nbe.Head} {s : Slice nbe.V}
    {v : nbe.V} (h : nbe.Engine.neutral_apply_head en hd s = ok (v, en')) :
    nbe.Engine.neutral_apply_slice en hd 0#u32 s = ok (v, en') := by
  rw [Region.neutral_apply_slice_route]
  simpa [nbe.Engine.neutral_apply_slice_inner] using h

private theorem origin_joinList_allows_usable {Δ : Ctx} {H : Handles} :
    ∀ {vs : List nbe.V}, (∀ u ∈ vs, (H.val u).Allows Δ) →
      (LocalOrigin.joinList (vs.map H.val)).Allows Δ ∧
      ∀ u ∈ vs, UsableBy (LocalOrigin.joinList (vs.map H.val)) (H.val u)
  | [], _ => ⟨trivial, fun _ hu => nomatch hu⟩
  | u :: us, hall => by
    have hu := hall u (List.mem_cons_self ..)
    obtain ⟨hrestA, hrestU⟩ := origin_joinList_allows_usable (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    have hpair := LocalOrigin.join_allows_refines hu hrestA
    refine ⟨hpair.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hpair.2.1
    · exact (hrestU x hx).trans hpair.2.2

/-- Physical-gate specification for `nbe.Engine.apply_stuck` on a non-empty argument slice. -/
theorem apply_stuck_spec {W G Δ} {en en' : nbe.Engine}
    {f : nbe.V} {args : Slice nbe.V} {vf : CVal} {argCodes : List CVal}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hreadF : ReadsVal (EngineRd en) f vf)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes)
    (hne : args.val ≠ [])
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowA : ∀ u ∈ args.val, (G.handles.val u).Allows Δ)
    (h : nbe.Engine.apply_stuck en f args = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err e => FailureIn W G' Δ en' e
      | .Ok out =>
        ∃ vr, ReadsVal (EngineRd en') out vr ∧
          ScopedBy (fun k => vf.Below k ∧ ∀ a ∈ argCodes, a.Below k) vr ∧
          UsableBy ((G.handles.val f).join (LocalOrigin.joinList (args.val.map G.handles.val)))
            (G'.handles.val out) ∧
          Evidence W G'.locals
            ((G.handles.val f).join (LocalOrigin.joinList (args.val.map G.handles.val)))
            (.applySpine vf argCodes vr) := by
  unfold nbe.Engine.apply_stuck at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  have finish_stuck : ∀ (r' : core.result.Result nbe.V nbe.Fail), StuckHead vf →
      (do
        let (v2, self1) ← nbe.Engine.neutral_apply_head en (.Stuck f) args
        ok (core.result.Result.Ok v2, self1)) = ok (r', en') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        match r' with
        | .Err e => FailureIn W G' Δ en' e
        | .Ok out =>
          ∃ vr, ReadsVal (EngineRd en') out vr ∧
            ScopedBy (fun k => vf.Below k ∧ ∀ a ∈ argCodes, a.Below k) vr ∧
            UsableBy ((G.handles.val f).join (LocalOrigin.joinList (args.val.map G.handles.val)))
              (G'.handles.val out) ∧
            Evidence W G'.locals
              ((G.handles.val f).join (LocalOrigin.joinList (args.val.map G.handles.val)))
              (.applySpine vf argCodes vr) := by
    intro r' hst hcall
    obtain ⟨⟨v2, self1⟩, hnah, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    have hsp0 : Reads (EngineRd en) .spine 0#u32 [] := Reads.spine_zero hinv.cache.spines0
    have hbvs0 : SpineHandles (EngineRd en) 0#u32 [] := SpineHandles.zero hinv.cache.spines0
    have hheadR : Reads (EngineRd en) .head (.Stuck f) (.stuck vf) := Reads.stuck hreadF hst
    obtain ⟨hlistA, hlistU⟩ := origin_joinList_allows_usable hallowA
    have hfa := LocalOrigin.join_allows_refines hallowF hlistA
    have hjoinEq :
        ((headOrigin G (EngineRd en) (.Stuck f)).join (LocalOrigin.joinList ([].map G.handles.val))).join
          (LocalOrigin.joinList (args.val.map G.handles.val)) =
        (G.handles.val f).join (LocalOrigin.joinList (args.val.map G.handles.val)) := by
      simp [headOrigin, LocalOrigin.joinList, LocalOrigin.join_independent_right]
    have hcompat : ∀ u ∈ [] ++ args.val,
        UsableBy (((headOrigin G (EngineRd en) (.Stuck f)).join (LocalOrigin.joinList ([].map G.handles.val))).join
          (LocalOrigin.joinList (args.val.map G.handles.val))) (G.handles.val u) := by
      rw [hjoinEq]
      intro u hu
      exact (hlistU u hu).trans hfa.2.2
    obtain ⟨G', hp, hreadV2, hGv2⟩ := Inv.of_neutral_apply_slice hinv hheadR hsp0 hbvs0 hargs
      (fun _ _ _ hh' => by cases hh') trivial hcompat (neutral_apply_head_to_slice hnah)
    rw [hjoinEq] at hGv2
    simp only [List.nil_append] at hreadV2
    refine ⟨G', hp, .neutral (.stuck vf) argCodes, hreadV2, ?_, ?_, ?_⟩
    · intro k ⟨hfB, hargsB⟩
      exact .neutral (.stuck hfB) hargsB
    · rw [hGv2]; exact LocalOrigin.Refines.refl _
    · intro Δ' _ _
      cases argCodes with
      | nil => exact absurd (List.Forall₂.length_eq hargs |>.trans rfl |> List.eq_nil_of_length_eq_zero) hne
      | cons a0 rest =>
        exact .applySpineCons (.stuckApp hst)
          (by simpa using applySpine_stuck_rest (W := W) (Δ := Δ') (vf := vf) (base := [a0]) (rest := rest) (by simp))
  cases v1 with
  | Pi _ _ _ =>
    cases hreadF with
    | pi hv _ => rw [hsv] at hv; cases hv; obtain ⟨G', hp, hr⟩ := finish_stuck r trivial h; exact ⟨G', hp, by cases r <;> exact hr⟩
    | sort hv | nat hv | str hv | neutral hv _ _ | lam hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ =>
    cases hreadF with
    | sort hv _ => rw [hsv] at hv; cases hv; obtain ⟨G', hp, hr⟩ := finish_stuck r trivial h; exact ⟨G', hp, by cases r <;> exact hr⟩
    | pi hv _ | nat hv | str hv | neutral hv _ _ | lam hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | Nat _ =>
    cases hreadF with
    | nat hv _ => rw [hsv] at hv; cases hv; obtain ⟨G', hp, hr⟩ := finish_stuck r trivial h; exact ⟨G', hp, by cases r <;> exact hr⟩
    | sort hv | pi hv _ | str hv | neutral hv _ _ | lam hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | Str _ =>
    cases hreadF with
    | str hv => rw [hsv] at hv; cases hv; obtain ⟨G', hp, hr⟩ := finish_stuck r trivial h; exact ⟨G', hp, by cases r <;> exact hr⟩
    | sort hv | pi hv _ | nat hv | neutral hv _ _ | lam hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | Neutral _ _ | Lam _ _ _ | LamType _ _ _ | Unused =>
    obtain ⟨⟨f1, self1⟩, hfs, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.of_fail_str hinv hfs, FailureIn.of_plain (fail_str_plain hfs)⟩

private theorem apply_stuck_single_ok {W G Δ} {en en' : nbe.Engine}
    {f a : nbe.V} {vf va : CVal} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hreadF : ReadsVal (EngineRd en) f vf)
    (hreadA : ReadsVal (EngineRd en) a va)
    (hallowF : (G.handles.val f).Allows Δ) (hallowA : (G.handles.val a).Allows Δ)
    (h : (do
      let s ← lift (Array.to_slice (Array.make 1#usize [a]))
      nbe.Engine.apply_stuck en f s) = ok (r, en')) :
    ApplyResult W G Δ en en' f a vf va r := by
  simp only [lift, bind_ok] at h
  have hsliceVal : (Array.to_slice (Array.make 1#usize [a])).val = [a] := rfl
  obtain ⟨G', hp, hpost⟩ := apply_stuck_spec hinv hreadF (argCodes := [va])
    (by rw [hsliceVal]; exact .cons hreadA .nil) (by rw [hsliceVal]; simp)
    hallowF (by intro u hu; rw [hsliceVal] at hu; simp at hu; subst hu; exact hallowA) h
  cases r with
  | Err e => exact ⟨G', hp, hpost⟩
  | Ok out =>
    obtain ⟨vr, hvr, hsc, hu, hev⟩ := hpost
    have hjoinEq : (G.handles.val f).join (LocalOrigin.joinList ((Array.to_slice (Array.make 1#usize [a])).val.map G.handles.val)) =
        (G.handles.val f).join (G.handles.val a) := by
      rw [hsliceVal]; simp [LocalOrigin.joinList, LocalOrigin.join_independent_right]
    rw [hjoinEq] at hu hev
    refine ⟨G', hp, vr, hvr, fun k ⟨hfB, haB⟩ => hsc k ⟨hfB, fun x hx => by simp at hx; subst hx; exact haB⟩,
      hu, fun Δ' hcur hΔ' => ?_⟩
    have hsp := hev Δ' hcur hΔ'
    cases hsp with
    | applySpineCons happ hnil =>
      cases hnil
      exact happ

/-- Physical-gate step theorem for `nbe.Engine.apply` on `Proof.Core`. -/
theorem apply_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ApplySpec W (Proof.Core.apply (Proof.Core.body fs)) := by
  rw [Proof.Core.apply.eq_body]
  intro G Δ en en' f a vf va r hinv hreadF hreadA hbelF hbelA hallowF hallowA h
  core_opaque dsimp only [Proof.Core.apply.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Neutral hd sp =>
    cases hreadF with
    | @neutral _ _ _ ch args hv hh hspR =>
      rw [hsv] at hv; cases hv
      obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
      exact apply_neutral_ok hinv hsv hh hspR hbvs hreadA hallowF hallowA
        (neutralApp_of_slot hinv hsv hh) h
    | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | Lam d env1 body =>
    cases hreadF with
    | @lam _ _ _ _ σ hv hσ =>
      rw [hsv] at hv; cases hv
      obtain ⟨hlamUs, _, hlamFree⟩ := hinv.closureOrigin.1 f d env1 body (.inl hsv)
      have hfa := LocalOrigin.join_allows_refines hallowF hallowA
      obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
      have hslVal : sl.val = [a] := by
        rw [← Result.ok_injective hsl]; simp [Array.to_slice, Array.make]
      obtain ⟨G2, hp2, hevOut⟩ := hc.eval_under_args (o := (G.handles.val f).join (G.handles.val a))
        (as_ := [va]) hinv hσ (CVal.Below.lam_inv hbelF) (by rw [hslVal]; exact .cons hreadA .nil)
        (by intro x hx; simp at hx; subst hx; exact hbelA) hfa.1 (hlamUs.trans hfa.2.1)
        (by intro u hu; rw [hslVal] at hu; simp at hu; subst hu; exact hfa.2.2)
        (fun hf => by
          obtain ⟨c, hcp⟩ := hlamFree hf
          exact ⟨c, by rw [hcp]; cases G.handles.val a <;> rfl⟩) h
      cases r with
      | Err e0 => exact ⟨G2, hp2, (by receipt)⟩
      | Ok out =>
        obtain ⟨vr, hvr, hsc, hu, hev⟩ := hevOut
        refine ⟨G2, hp2, vr, hvr, ?_, hu, ?_⟩
        · intro k ⟨hfB, haB⟩
          cases hfB with
          | lam hσB => exact hsc k (CEnv.Below.push hσB haB)
        · intro Δ' hcur hΔ'
          exact .beta (hev Δ' hcur hΔ')
    | sort hv | nat hv | str hv | neutral hv _ _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Str _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    exact apply_stuck_single_ok hinv hreadF hreadA hallowF hallowA h


/-! ### Twin replay of `apply_step` over the pure member -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private noncomputable abbrev applyMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.member

/-- `apply_step` over the twin's pure member. -/
theorem apply_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEvalUnderArgs : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.index) q (x1, x2, x3, x4))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpec W (fun en f a =>
        atCursor (fun x => (applyMember x).evalWith cc (applyMember x).entry) q (en, f, a)) := by
  intro q hleg G Δ en en' f a vf va r hinv hreadF hreadA hbelF hbelA hallowF hallowA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [applyMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.member.eq_body] at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Neutral hd sp =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    cases hreadF with
    | @neutral _ _ _ ch args hv hh hspR =>
      rw [hsv] at hv; cases hv
      obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
      exact apply_neutral_ok hinv hsv hh hspR hbvs hreadA hallowF hallowA
        (neutralApp_of_slot hinv hsv hh) h
    | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | Lam d env1 body =>
    dsimp only at h
    cases hreadF with
    | @lam _ _ _ _ σ hv hσ =>
      rw [hsv] at hv; cases hv
      obtain ⟨hlamUs, _, hlamFree⟩ := hinv.closureOrigin.1 f d env1 body (.inl hsv)
      have hfa := LocalOrigin.join_allows_refines hallowF hallowA
      obtain ⟨sl, hsl, h⟩ := bind_lift_ok h
      have hslVal : sl.val = [a] := by
        rw [← Result.ok_injective hsl]; simp [Array.to_slice, Array.make]
      have hcall := MBody.evalWith_call_ok h
      obtain ⟨G2, hp2, hevOut⟩ := hEvalUnderArgs q hleg (o := (G.handles.val f).join (G.handles.val a))
        (as_ := [va]) hinv hσ (CVal.Below.lam_inv hbelF) (by rw [hslVal]; exact .cons hreadA .nil)
        (by intro x hx; simp at hx; subst hx; exact hbelA) hfa.1 (hlamUs.trans hfa.2.1)
        (by intro u hu; rw [hslVal] at hu; simp at hu; subst hu; exact hfa.2.2)
        (fun hf => by
          obtain ⟨c, hcp⟩ := hlamFree hf
          exact ⟨c, by rw [hcp]; cases G.handles.val a <;> rfl⟩) (atCursor_of hcall)
      cases r with
      | Err e0 => exact ⟨G2, hp2, (by receipt)⟩
      | Ok out =>
        obtain ⟨vr, hvr, hsc, hu, hev⟩ := hevOut
        refine ⟨G2, hp2, vr, hvr, ?_, hu, ?_⟩
        · intro k ⟨hfB, haB⟩
          cases hfB with
          | lam hσB => exact hsc k (CEnv.Below.push hσB haB)
        · intro Δ' hcur hΔ'
          exact .beta (hev Δ' hcur hΔ')
    | sort hv | nat hv | str hv | neutral hv _ _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Str _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    exact apply_stuck_single_ok hinv hreadF hreadA hallowF hallowA h

end Layered.Nbe.Physical
