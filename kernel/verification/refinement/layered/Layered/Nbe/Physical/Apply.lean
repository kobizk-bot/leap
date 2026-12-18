import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L014_0
import Layered.Nbe.Physical.Contracts

/-!
# Physical-Gate Proof 5: `apply` (`Proof.Core.apply`)

Proves `apply_step` on the `Proof.Core` block:
- `Neutral (.Const n _ .Constructor) 0#u32` with `some n = en.known.nat_succ` and `nat_value a = some bu`:
  allocates `nat (bu + 1)` via `Inv.of_nat` (`Derives.succLit`) when `bu + 1` fits the numeral bound
  (`numeral_bytes (bu + 1) ≤ NUMERAL_MAX_BYTES`), and otherwise a neutral application as below.
- All other `Neutral head sp`: allocates via `Inv.of_neutral_apply_slice`, using `Inv.valsClass` to
  establish `NeutralApplication` (`Derives.neutralApp`).
- `Lam d env1 body`: extends via `Inv.of_extend`, combines `ClosureOriginOK` (`HasFree W body →
  ∃ c, G.handles.val f = .dependent c`) with `hc.eval` (`Derives.beta`).
- Non-function values: returns `Err` via `diagnostic`, preserving `EnginePost.refl`.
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

private theorem view_nat_value_none {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal}
    (hvw : nbe.Engine.view en = ok vw) (hread : ReadsVal (EngineRd en) v a)
    (hnat : nbe.View.nat_value vw v = ok none) :
    ∀ k, a ≠ .nat k := by
  unfold nbe.View.nat_value at hnat
  obtain ⟨v1, hv1, hnat⟩ := bind_eq_ok hnat
  obtain ⟨sl, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Nat idx =>
    simp only [lift, bind_ok] at hnat
    obtain ⟨_, _, hnat⟩ := bind_eq_ok hnat
    cases Result.ok_injective hnat
  | «Sort» _ | Str _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    intro k hEq; subst hEq
    cases hread with
    | nat hv _ => rw [hsv] at hv; cases hv

private theorem option_u32_eq_iff {x y : Option U32} {b : Bool}
    (h : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 x y = ok b) :
    b = true ↔ x = y := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at h
  cases x <;> cases y <;> simp at h
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · cases h; simp

private theorem evalOrigin_refines_join {W : World} {Δ : Ctx} {H : Handles}
    {f a : nbe.V} {env1 env2 : nbe.EnvId} {body : U32}
    (hallowF : (H.val f).Allows Δ) (hallowA : (H.val a).Allows Δ)
    (hlamUs : UsableBy (H.val f) (H.env env1))
    (hlamFree : HasFree W body → ∃ c, H.val f = .dependent c)
    (henv2 : UsableBy ((H.env env1).join (H.val a)) (H.env env2)) :
    (evalOrigin W Δ H env2 body).Refines ((H.val f).join (H.val a)) := by
  intro Δ' hΔ'
  have hfa := LocalOrigin.join_allows_refines hallowF hallowA
  have hF' : (H.val f).Allows Δ' := hfa.2.1 Δ' hΔ'
  have hA' : (H.val a).Allows Δ' := hfa.2.2 Δ' hΔ'
  unfold evalOrigin
  by_cases hfree : HasFree W body
  · simp only [hfree, ↓reduceIte]
    obtain ⟨c, hfc⟩ := hlamFree hfree
    have hcΔ : Δ.context = c := by rw [hfc] at hallowF; exact hallowF
    have hcΔ' : Δ'.context = c := by rw [hfc] at hF'; exact hF'
    change Δ'.context = Δ.context
    omega
  · simp only [hfree, ↓reduceIte]
    have he1A' : ((H.env env1).join (H.val a)).Allows Δ' :=
      (LocalOrigin.join_allows_refines (hlamUs Δ' hF') hA').1
    exact henv2 Δ' he1A'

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
  have ⟨hGfEq, hargUs⟩ := hinv.neuOrigin f hd sp bvs hsv hbvs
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
    (fun n ls c hh' => hinv.valsClass f hd sp n ls c hsv hh') hcompat hnas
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

/-- `apply_neutral_ok` for an application built by `neutral_apply`, which reads the head and
spine of `f` again. -/
private theorem apply_neutral_app_ok {W G Δ} {en en' : nbe.Engine} {vw : nbe.View}
    {f a : nbe.V} {hd : nbe.Head} {sp : U32} {ch : CHead} {args : List CVal}
    {bvs : List nbe.V} {va : CVal} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (hvw : nbe.Engine.view en = ok vw) (hv1 : nbe.View.val vw f = ok (.Neutral hd sp))
    (hsv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch)
    (hspR : Reads (EngineRd en) .spine sp args)
    (hbvs : SpineHandles (EngineRd en) sp bvs)
    (hreadA : ReadsVal (EngineRd en) a va)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowA : (G.handles.val a).Allows Δ)
    (hna : NeutralApplication W ch args va)
    (h : (do
      let (v4, self1) ← nbe.Engine.neutral_apply en f a
      ok (core.result.Result.Ok v4, self1)) = ok (r, en')) :
    ApplyResult W G Δ en en' f a (.neutral ch args) va r := by
  obtain ⟨⟨v4, self1⟩, hnapp, h⟩ := bind_eq_ok h
  unfold nbe.Engine.neutral_apply at hnapp
  simp only [hvw, bind_ok, nbe.View.spine, hv1, lift] at hnapp
  refine apply_neutral_ok hinv hsv hh hspR hbvs hreadA hallowF hallowA hna ?_
  simp only [lift, bind_ok]
  change nbe.Engine.neutral_apply_slice en hd sp _ = ok (v4, self1) at hnapp
  rw [hnapp, bind_ok]
  exact h

/-- Physical-gate step theorem for `nbe.Engine.apply` on `Proof.Core`. -/
theorem apply_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ApplySpec W (Proof.Core.apply (Proof.Core.body fs)) := by
  rw [Proof.Core.apply.eq_body]
  intro G Δ en en' f a vf va r hinv hreadF hreadA hbelF hbelA hallowF hallowA h
  core_opaque dsimp only [Proof.Core.apply.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨slot, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Neutral hd sp =>
    cases hreadF with
    | @neutral _ _ _ ch args hv hh hspR =>
      rw [hsv] at hv; cases hv
      obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
      cases hd with
      | Const n lvls c =>
        cases hh with
        | @const _ _ _ us hlvls =>
          dsimp only at h
          split at h
          · have hargsNil : args = [] := by
              cases hspR with
              | @spine _ nd vs _ hnd hvs hlen _ _ =>
                change (EngineRd en).s.spines.val[0]? = some nd at hnd
                rw [hinv.cache.spines0] at hnd; cases hnd
                exact List.eq_nil_of_length_eq_zero (by rw [← hlen, hvs]; rfl)
            subst hargsNil
            cases c with
            | Constructor =>
              obtain ⟨b, hb, h⟩ := bind_eq_ok h
              have hbIff := option_u32_eq_iff hb
              cases b with
              | true =>
                have hns : W.known.nat_succ = some n := by
                  rw [← hinv.world.known]; exact (hbIff.mp rfl).symm
                obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
                simp only [hv2, bind_ok] at h
                obtain ⟨o, ho, h⟩ := bind_eq_ok h
                cases o with
                | some bu0 =>
                  have hvaEq : va = .nat bu0.val := view_nat_value_spec hv2 hreadA ho
                  subst hvaEq
                  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
                  obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
                  obtain ⟨bu1, hbu1, h⟩ := bind_eq_ok h
                  obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
                  obtain ⟨_, -, h⟩ := bind_eq_ok h
                  obtain ⟨_, -, h⟩ := bind_eq_ok h
                  split at h
                  rotate_left
                  · have hcis : W.ClassIs n .Constructor := by
                      rcases hinv.valsClass f (.Const n lvls .Constructor) 0#u32 n lvls .Constructor hsv rfl with
                        heq | hne
                      · exact ⟨heq.symm, fun h' => by cases h'⟩
                      · cases hne
                    exact apply_neutral_app_ok hinv hvw hv1 hsv (.const hlvls) hspR hbvs hreadA
                      hallowF hallowA (fun _ _ _ hhd _ _ => by cases hhd; exact hcis) h
                  obtain ⟨⟨v3, self1⟩, hnat, h⟩ := bind_eq_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  cases o1 with
                  | none => exact absurd rfl (view_nat_value_none hv2 hreadA ho1 bu0.val)
                  | some bu' =>
                    have hbu'Val : bu0.val = bu'.val :=
                      CVal.nat.inj (view_nat_value_spec hv2 hreadA ho1)
                    have hbuEq : bu = bu' := by
                      unfold core.option.Option.unwrap at hbu
                      exact (Result.ok_injective hbu).symm
                    subst hbuEq
                    have hbu1Eq : bu1 = ⟨1⟩ := by
                      rw [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one_spec] at hbu1
                      exact (Result.ok_injective hbu1).symm
                    subst hbu1Eq
                    have hn1Eq : n1 = ⟨bu.val + 1⟩ := by
                      rw [Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec] at hn1
                      exact (Result.ok_injective hn1).symm
                    subst hn1Eq
                    obtain ⟨G', hp, hreadV3, hGv3⟩ := Inv.of_nat hinv hnat
                    rw [← hbu'Val] at hreadV3
                    refine ⟨G', hp, .nat (bu0.val + 1), hreadV3, fun _ _ => CVal.Below.nat, ?_, ?_⟩
                    · rw [hGv3]; exact LocalOrigin.Refines.independent _
                    · exact fun _ _ _ => .succLit hns
                | none =>
                  have hnotNat : ∀ k, va ≠ .nat k := view_nat_value_none hv2 hreadA ho
                  have hna : NeutralApplication W (.const n us .Constructor) [] va :=
                    fun _ _ k _ _ hnatEq => absurd hnatEq (hnotNat k)
                  exact apply_neutral_ok hinv hsv (.const hlvls) hspR hbvs hreadA
                    hallowF hallowA hna h
              | false =>
                have hcis : W.ClassIs n .Constructor := by
                  rcases hinv.valsClass f (.Const n lvls .Constructor) 0#u32 n lvls .Constructor hsv rfl with
                    heq | hne
                  · exact ⟨heq.symm, fun h' => by cases h'⟩
                  · cases hne
                have hna : NeutralApplication W (.const n us .Constructor) [] va :=
                  fun _ _ _ hhd _ _ => by
                    cases hhd; exact hcis
                exact apply_neutral_ok hinv hsv (.const hlvls) hspR hbvs hreadA
                  hallowF hallowA hna h
            | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
              exact apply_neutral_ok hinv hsv (.const hlvls) hspR hbvs hreadA
                hallowF hallowA
                (fun _ _ _ hhd _ _ => by cases hhd) h
          · rename_i hspNe
            have hargsNe : args ≠ [] := hinv.spine_nonempty_of_ne_zero hspR hspNe
            have hna : NeutralApplication W (.const n us c) args va :=
              fun _ _ _ _ hnil _ => absurd hnil hargsNe
            exact apply_neutral_ok hinv hsv (.const hlvls) hspR hbvs hreadA
              hallowF hallowA hna h
      | Var _ _ | Local _ | Proj _ _ _ =>
        dsimp only at h
        have hna : NeutralApplication W ch args va :=
          fun _ _ _ hhd _ _ => by cases hh; cases hhd
        exact apply_neutral_ok hinv hsv hh hspR hbvs hreadA hallowF hallowA hna h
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
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨f1, self1⟩, hdiag, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.of_diagnostic hinv hdiag, diagnostic_failureOK (by
      simp only [KindAt, ExprAt]
      exact ⟨⟨vf, hreadF, hbelF, hallowF⟩, ⟨va, hreadA, hbelA, hallowA⟩⟩) hdiag⟩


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
  obtain ⟨slot, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Neutral hd sp =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    cases hreadF with
    | @neutral _ _ _ ch args hv hh hspR =>
      rw [hsv] at hv; cases hv
      obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
      cases hd with
      | Const n lvls c =>
        cases hh with
        | @const _ _ _ us hlvls =>
          dsimp only at h
          split at h
          · have hargsNil : args = [] := by
              cases hspR with
              | @spine _ nd vs _ hnd hvs hlen _ _ =>
                change (EngineRd en).s.spines.val[0]? = some nd at hnd
                rw [hinv.cache.spines0] at hnd; cases hnd
                exact List.eq_nil_of_length_eq_zero (by rw [← hlen, hvs]; rfl)
            subst hargsNil
            cases c with
            | Constructor =>
              obtain ⟨b, hb, h⟩ := bind_eq_ok h
              have hbIff := option_u32_eq_iff hb
              cases b with
              | true =>
                have hns : W.known.nat_succ = some n := by
                  rw [← hinv.world.known]; exact (hbIff.mp rfl).symm
                obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
                simp only [hv2, bind_ok] at h
                obtain ⟨o, ho, h⟩ := bind_eq_ok h
                cases o with
                | some bu0 =>
                  have hvaEq : va = .nat bu0.val := view_nat_value_spec hv2 hreadA ho
                  subst hvaEq
                  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
                  obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
                  obtain ⟨bu1, hbu1, h⟩ := bind_eq_ok h
                  obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
                  obtain ⟨_, -, h⟩ := bind_eq_ok h
                  obtain ⟨_, -, h⟩ := bind_eq_ok h
                  split at h
                  rotate_left
                  · have hcis : W.ClassIs n .Constructor := by
                      rcases hinv.valsClass f (.Const n lvls .Constructor) 0#u32 n lvls .Constructor hsv rfl with
                        heq | hne
                      · exact ⟨heq.symm, fun h' => by cases h'⟩
                      · cases hne
                    exact apply_neutral_app_ok hinv hvw hv1 hsv (.const hlvls) hspR hbvs hreadA
                      hallowF hallowA (fun _ _ _ hhd _ _ => by cases hhd; exact hcis) h
                  obtain ⟨⟨v3, self1⟩, hnat, h⟩ := bind_eq_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  cases o1 with
                  | none => exact absurd rfl (view_nat_value_none hv2 hreadA ho1 bu0.val)
                  | some bu' =>
                    have hbu'Val : bu0.val = bu'.val :=
                      CVal.nat.inj (view_nat_value_spec hv2 hreadA ho1)
                    have hbuEq : bu = bu' := by
                      unfold core.option.Option.unwrap at hbu
                      exact (Result.ok_injective hbu).symm
                    subst hbuEq
                    have hbu1Eq : bu1 = ⟨1⟩ := by
                      rw [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one_spec] at hbu1
                      exact (Result.ok_injective hbu1).symm
                    subst hbu1Eq
                    have hn1Eq : n1 = ⟨bu.val + 1⟩ := by
                      rw [Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec] at hn1
                      exact (Result.ok_injective hn1).symm
                    subst hn1Eq
                    obtain ⟨G', hp, hreadV3, hGv3⟩ := Inv.of_nat hinv hnat
                    rw [← hbu'Val] at hreadV3
                    refine ⟨G', hp, .nat (bu0.val + 1), hreadV3, fun _ _ => CVal.Below.nat, ?_, ?_⟩
                    · rw [hGv3]; exact LocalOrigin.Refines.independent _
                    · intro Δ' _ _
                      exact .succLit hns
                | none =>
                  have hnotNat : ∀ k, va ≠ .nat k := view_nat_value_none hv2 hreadA ho
                  have hna : NeutralApplication W (.const n us .Constructor) [] va :=
                    fun _ _ k _ _ hnatEq => absurd hnatEq (hnotNat k)
                  exact apply_neutral_ok hinv hsv (.const hlvls) hspR hbvs hreadA
                    hallowF hallowA hna h
              | false =>
                have hcis : W.ClassIs n .Constructor := by
                  rcases hinv.valsClass f (.Const n lvls .Constructor) 0#u32 n lvls .Constructor hsv rfl with
                    heq | hne
                  · exact ⟨heq.symm, fun h' => by cases h'⟩
                  · cases hne
                have hna : NeutralApplication W (.const n us .Constructor) [] va :=
                  fun _ _ _ hhd _ _ => by
                    cases hhd; exact hcis
                exact apply_neutral_ok hinv hsv (.const hlvls) hspR hbvs hreadA
                  hallowF hallowA hna h
            | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
              exact apply_neutral_ok hinv hsv (.const hlvls) hspR hbvs hreadA
                hallowF hallowA
                (fun _ _ _ hhd _ _ => by cases hhd) h
          · rename_i hspNe
            have hargsNe : args ≠ [] := hinv.spine_nonempty_of_ne_zero hspR hspNe
            have hna : NeutralApplication W (.const n us c) args va :=
              fun _ _ _ _ hnil _ => absurd hnil hargsNe
            exact apply_neutral_ok hinv hsv (.const hlvls) hspR hbvs hreadA
              hallowF hallowA hna h
      | Var _ _ | Local _ | Proj _ _ _ =>
        dsimp only at h
        have hna : NeutralApplication W ch args va :=
          fun _ _ _ hhd _ _ => by cases hh; cases hhd
        exact apply_neutral_ok hinv hsv hh hspR hbvs hreadA hallowF hallowA hna h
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
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨f1, self1⟩, hdiag, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.of_diagnostic hinv hdiag, diagnostic_failureOK (by
      simp only [KindAt, ExprAt]
      exact ⟨⟨vf, hreadF, hbelF, hallowF⟩, ⟨va, hreadA, hbelA, hallowA⟩⟩) hdiag⟩

end Layered.Nbe.Physical
