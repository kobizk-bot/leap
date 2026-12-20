import Layered.Stateful.WorkerTypedP
import Layered.Check.QuoteSound

/-!
# Query Read-Back and Checker Soundness on Twin Bodies (`QueryQuoteSoundP`)

Lifts `Layered.Check.QuoteSound.{quote_sound, reduce_sound, infer_sound}` and
`Layered.Check.QuoteInv.checker_defeq_true` from pure source calls to legal `Twin.Body`
executions.

Used by `Layered.Stateful.QueryLoopP` on the general Twin route for `parse.query.answer`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Fixpoint Leap.Refinement.Levels Leap.Refinement.Terms
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Layered.Check Layered.Session
open Metalean Metalean.Checker.Value
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Stateful

/-! ### 1. Twin `nbe.Engine.quote` read-back soundness mutual induction -/

private def QuoteSoundSpecP (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (worldIn true en) G Δ en → OuterOKIn true rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn en v = Result.ok (r, en') →
    ∃ G', ReadbackPostIn true rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuote g en' G' Δ en.d.val a e

private def QuoteCallSoundSpecP (rows : U32 → Option env.Decl)
    (fn : nbe.Engine.quote.closure → nbe.Engine → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) :
    Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (worldIn true en) G Δ en → OuterOKIn true rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn v en = Result.ok (r, en') →
    ∃ G', ReadbackPostIn true rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuote g en' G' Δ en.d.val a e

private def QuoteBodySoundSpecP (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v x : nbe.V} {a b : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (worldIn true en) G Δ en → OuterOKIn true rows en →
    ReadsVal (EngineRd en) v a → ((∃ d σ body, a = .lam d σ body) ∨ IsPi a) →
    ReadsVal (EngineRd en) x b → a.Below en.d.val → b.Below en.d.val →
    (G.handles.val v).Allows Δ → (G.handles.val x).Allows Δ →
    fn en v x = Result.ok (r, en') →
    ∃ G', ReadbackPostIn true rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuoteBody g en' G' Δ en.d.val a b e

private def QuoteLoopSoundSpecP (rows : U32 → Option env.Decl)
    (fn : core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result (_root_.Sum (nbe.Engine × U32) ((core.result.Result U32 nbe.Fail) × nbe.Engine))) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {iter : core.ops.range.Range Usize} {en : nbe.Engine} {e start : U32}
    {out : _root_.Sum (nbe.Engine × U32) ((core.result.Result U32 nbe.Fail) × nbe.Engine)},
    Inv (worldIn true en) G Δ en → OuterOKIn true rows en → e.val < termLen en.t.scope →
    (∀ j, iter.start.val ≤ j → j < iter.«end».val → ∃ w a,
      en.s.spine_args.val[start.val + j]? = some w ∧ ReadsVal (EngineRd en) w a ∧ a.Below en.d.val ∧
        (G.handles.val w).Allows Δ) →
    fn iter en e start = Result.ok out →
    match out with
    | .inl (en', e') => ∃ G', ReadbackPostIn true rows G Δ en en' G' ∧
        e'.val < termLen en'.t.scope ∧
        AppSpineOver (engineWorld en') e e' ∧ ∀ g, MotiveQuoteLoop g en en' G' Δ en.d.val iter start e e'
    | .inr (r, en') => ∃ G', ReadbackPostIn true rows G Δ en en' G' ∧ QuoteOut r en' ∧
        ∀ e', r ≠ .Ok e'

private def quoteSoundMemberSpec (o : Option InputId) (rows : U32 → Option env.Decl) (i : Fin 4)
    (x : QuoteIn i) (q : Cursor pureSignature) (out : QuoteResult i) (rest : Cursor pureSignature) : Prop :=
  (∃ pre : Cursor pureSignature, q = pre ++ rest) ∧
  (AllReplies (LegalReply pureSessionProgram.closures o) q → LevelMapBaseOK (quoteInputTerms i x) →
    match i, x, out with
    | ⟨0, _⟩, x, out => QuoteSoundSpecP rows (fun e v => Knot.point x out (e, v))
    | ⟨1, _⟩, x, out => QuoteCallSoundSpecP rows (fun v e => Knot.point x out (v, e))
    | ⟨2, _⟩, x, out => QuoteBodySoundSpecP rows (fun e v w => Knot.point x out (e, v, w))
    | ⟨3, _⟩, x, out => QuoteLoopSoundSpecP rows (fun it e r s => Knot.point x out (it, e, r, s))
    | ⟨n + 4, h⟩, _, _ => absurd h (by omega))

private theorem workerQuoteSound_member0 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 0) :
    MBodySpec (quoteSoundMemberSpec o rows) (quoteSoundMemberSpec o rows 0 x) (quoteMembers 0 x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro legal flat G Δ en en' v a r inv outer read bound allows matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  change (Twin.Body.Kernel.nbe.Engine.quote.member (en, v)).evalWith calls
    (Twin.Body.Kernel.nbe.Engine.quote.member (en, v)).entry q = .ok ((r, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.member at run
  obtain ⟨i, _, run⟩ := bind_lift_ok run
  by_cases overflow : i > en.depth_limit
  · replace run := (evalWith_dite_pos overflow).symm.trans run
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨depth, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨fail, next⟩, failed, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    obtain ⟨payload, rfl, _, _⟩ := fail_depth_limit_engine_eq failed
    have post := ReadbackPostIn.of_engine (outer.with_depths en.d depth)
      (EnginePost.of_failure (o := some payload) (inv.with_depths en.d depth))
    exact ⟨G, post.redepth (en := en) (z := depth) rfl rfl, (fun _ he => by cases he),
      fun _ _ he => by cases he⟩
  · replace run := (evalWith_dite_neg overflow).symm.trans run
    obtain ⟨⟨r₁, out₁⟩, mid, call, run⟩ := bind_call_ok run
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨depth, _, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    obtain ⟨G', frame, hout, hm⟩ := (ih 1 _ q (r₁, out₁) mid call).2 legal flat
      (inv.with_depths en.d i) (outer.with_depths en.d i) read bound allows (Knot.point_self _ _)
    exact ⟨G', frame.redepth (en := en) (z := depth) rfl frame.d, hout,
      fun g e he => (hm g e he).of_world_eq (engineWorld_congr rfl rfl rfl rfl)⟩

private theorem workerQuoteSound_member2 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 2) :
    MBodySpec (quoteSoundMemberSpec o rows) (quoteSoundMemberSpec o rows 2 x) (quoteMembers 2 x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro legal flat G Δ en en' v x a b r hinv ho hrv hshape hrx hbv hbx hav hax matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  change (Twin.Body.Kernel.nbe.Engine.quote_body.member (en, v, x)).evalWith calls
    (Twin.Body.Kernel.nbe.Engine.quote_body.member (en, v, x)).entry q = .ok ((r, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote_body.member at run
  obtain ⟨vw, hvw, run⟩ := bind_lift_ok run
  obtain ⟨xv, hxv, run⟩ := bind_lift_ok run
  obtain ⟨bb, hbb, run⟩ := bind_lift_ok run
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hxv
  have hj := LocalOrigin.join_allows hav hax
  by_cases hbt : bb = true
  · replace run := (evalWith_dite_pos hbt).symm.trans run
    have hlam : ∃ d σ body, a = .lam d σ body := by
      cases hrv with
      | lam _ _ => exact ⟨_, _, _, rfl⟩
      | neutral hv _ _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | str hv | unused hv =>
        rw [hsv] at hv; cases hv; simp only at hbb; cases Result.ok_injective hbb; cases hbt
    obtain ⟨⟨r0, en1⟩, mid, applyRun, run⟩ := bind_body_ok run
    obtain ⟨G1, hp1e, hout⟩ :=
      Knot.engine_apply_soundP (engineWorld en) o q legal hinv hrv hrx hbv hbx hav hax (bodyAt_of applyRun)
    have hp1 := ReadbackPostIn.of_engine ho hp1e
    obtain ⟨_, cut⟩ := body_prefix _ _ applyRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r0 with
    | Err _ =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨G1, hp1, (fun _ he => by cases he), fun _ _ he => by cases he⟩
    | Ok val =>
      obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hm2⟩ :=
        (ih 0 _ mid (r, en') rest (MBody.evalWith_call_ok run)).2 legal
          (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer hvr
          (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩) (hus Δ hj) (Knot.point_self _ _)
      refine ⟨G2, hp1.trans hp2, hout2,
        fun g e he W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr => ⟨?_, ?_⟩⟩
      · intro f' x' _ hrepa hrepb htyped
        obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        obtain ⟨hX0, -⟩ := hp1.later hX1 hT1
        have hMA : MotiveApply W g Δ' a b vr :=
          derives_sound hL.knownMatch (Evidence.derives_at hev hX0 hT1 hO hj)
        have hLA : WorldAgreesC W g (Form.inputNames W Δ' (.apply a b vr)) L :=
          hL.of_sub fun c hc => by
            rcases hc with hc | hc | hc
            · exact .inr (.inr hc)
            · exact .inl hc
            · exact .inr (.inl hc)
        have ⟨hfrok, _, _, _, hloc, hrig, _⟩ := hfr
        obtain ⟨-, R, hRepR, hEqR⟩ := hMA.2 L hLA en.d.val Γ ρ f' x' hfrok hrig hloc hbv hbx hrepa hrepb htyped
        have hLV : WorldAgreesC W g (fun c => CValNames W.node vr c ∨ CCtxNames W.node Δ' c) L :=
          hL.mono fun c hc => by
            rcases hc with hc | hc
            · exact (hMA.1 c hc).of_sub fun c' hc' => by
                rcases hc' with hc' | hc' | hc'
                · exact .inr (.inr hc')
                · exact .inl hc'
                · exact .inr (.inl hc')
            · exact .ofKey (.inr (.inr hc))
        have hRB := hm2 g e he W T Δ' L hX hT hO hLV hps hu hlev Γ ρ Ξ φ sub (by rw [hp1.d]; exact hfr) R hRepR
          (htyped.imp fun T hT => (hEqR T hT).right)
        exact readsBack_trans hRB hEqR
      · intro D B' u x' hpi
        obtain ⟨_, _, _, rfl⟩ := hlam
        exact absurd hpi (by simp [IsPi])
  · replace run := (evalWith_dite_neg hbt).symm.trans run
    have hpi : IsPi a := by
      rcases hshape with ⟨d, σ, bd, rfl⟩ | hpi
      · exfalso
        cases hrv with
        | lam hv _ =>
          rw [hsv] at hv
          cases hv
          exact hbt (Result.ok_injective hbb).symm
      · exact hpi
    obtain ⟨⟨r0, en1⟩, mid, instRun, run⟩ := bind_body_ok run
    obtain ⟨G1, hp1e, hout⟩ :=
      Knot.engine_instantiate_soundP (engineWorld en) o q legal hinv hrv hpi hrx hbv hbx hav hax (bodyAt_of instRun)
    have hp1 := ReadbackPostIn.of_engine ho hp1e
    obtain ⟨_, cut⟩ := body_prefix _ _ instRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases r0 with
    | Err _ =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨G1, hp1, (fun _ he => by cases he), fun _ _ he => by cases he⟩
    | Ok val =>
      obtain ⟨τ, hτr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hm2⟩ :=
        (ih 0 _ mid (r, en') rest (MBody.evalWith_call_ok run)).2 legal
          (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer hτr
          (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩) (hus Δ hj) (Knot.point_self _ _)
      refine ⟨G2, hp1.trans hp2, hout2,
        fun g e he W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr => ⟨?_, ?_⟩⟩
      · intro f' x' hlam
        obtain ⟨_, _, _, rfl⟩ := hlam
        exact absurd hpi (by simp [IsPi])
      · intro D B' u x' _ hrepa hpiTy hx'D hrepb
        obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        obtain ⟨hX0, -⟩ := hp1.later hX1 hT1
        have hMI : MotiveInst W g Δ' a b τ :=
          derives_sound hL.knownMatch (Evidence.derives_at hev hX0 hT1 hO hj)
        have hLI : WorldAgreesC W g (Form.inputNames W Δ' (.inst a b τ)) L :=
          hL.of_sub fun c hc => by
            rcases hc with hc | hc | hc
            · exact .inr (.inr hc)
            · exact .inl hc
            · exact .inr (.inl hc)
        have ⟨hfrok, _, _, _, hloc, hrig, _⟩ := hfr
        obtain ⟨-, R, hRepR, hEqR⟩ :=
          (hMI.2 L hLI en.d.val Γ ρ D B' u hfrok hrig hloc hbv hbx hrepa hpiTy).1 x' hx'D (.inl hrepb)
        obtain ⟨_, v', _, hB, _⟩ := Defeq.forallE_ty_inv hpiTy
        have hBx : L.E[Γ] ⊢ B'.subst (Subst.id.extend x') : .sort v' := (Defeq.inst_congr hB hx'D).left
        have hLV : WorldAgreesC W g (fun c => CValNames W.node τ c ∨ CCtxNames W.node Δ' c) L :=
          hL.mono fun c hc => by
            rcases hc with hc | hc
            · exact (hMI.1 c hc).of_sub fun c' hc' => by
                rcases hc' with hc' | hc' | hc'
                · exact .inr (.inr hc')
                · exact .inl hc'
                · exact .inr (.inl hc')
            · exact .ofKey (.inr (.inr hc))
        have hRB := hm2 g e he W T Δ' L hX hT hO hLV hps hu hlev Γ ρ Ξ φ sub (by rw [hp1.d]; exact hfr) R hRepR
          ⟨_, (hEqR v' hBx).right⟩
        exact readsBackType_of_readsBack hRB hEqR

private theorem workerQuoteSound_member3 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 3) :
    MBodySpec (quoteSoundMemberSpec o rows) (quoteSoundMemberSpec o rows 3 x) (quoteMembers 3 x) := by
  intro calls ih q result rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro legal flat G Δ iter en e start out hinv ho he hargs matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member
      (iter, en, e, start)).evalWith calls _ q = .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member at run
  obtain ⟨⟨next, iter1⟩, hnext, run⟩ := bind_lift_ok run
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hs1, he1⟩
  · dsimp only at hge
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    refine ⟨G, ReadbackPostIn.refl hinv ho, he, .refl,
      fun g W T Δ' L _ _ _ _ _ _ _ k n Γ ρ Ξ φ sub _ pre rest hlen _ _ hpre => ?_⟩
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact hpre
  · dsimp only at hlt hs1 he1
    obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
    obtain ⟨i2, hi2, run⟩ := bind_lift_ok run
    obtain ⟨w, hw, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, en1⟩, mid, quoteRun, run⟩ := bind_call_ok run
    have hi1v : i1.val = start.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_u32_usize_val start
    obtain ⟨w0, a0, hw0, hr0, hb0, ha0⟩ := hargs iter.start.val (Nat.le_refl _) hlt
    have hi2v : i2.val = start.val + iter.start.val := by
      have hsum := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
        (by simpa only [hi1v] using hw0)
      simpa only [hi1v] using hsum
    have hww : w0 = w := by
      have := vec_index hw
      rw [hi2v] at this
      exact Option.some.inj (hw0.symm.trans this)
    subst hww
    obtain ⟨G1, hp1, hout1, hm1⟩ :=
      (ih 0 _ q (r, en1) mid quoteRun).2 legal flat hinv ho hr0 hb0 ha0 (Knot.point_self _ _)
    obtain ⟨_, cut⟩ := (ih 0 _ q (r, en1) mid quoteRun).1
    have legalMid := allReplies_suffix (cut ▸ legal)
    cases r with
    | Err _ =>
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨G1, hp1, hout1, fun _ h => by cases h⟩
    | Ok val =>
      obtain ⟨⟨e2, t⟩, after, happ, run⟩ := bind_body_ok run
      have happSource := workerTerms_app_src ⟨hp1.outer.store, hp1.outer.levels, hp1.outer.inst⟩ legalMid happ
      unfold term.Terms.app at happSource
      have he1' := hp1.lt ho he
      have hval := hout1 val rfl
      obtain ⟨rf, hrf⟩ := hp1.outer.decodes he1'
      obtain ⟨ra, hra⟩ := hp1.outer.decodes hval
      obtain ⟨hp2, he2, hfd2⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .App e val)
        ⟨rf, ra, rfl, hrf, hra⟩ (fun _ hv => by cases hv) happSource
      have hp12 := hp1.trans hp2
      have hc2 : (engineWorld { en1 with t := t }).node e2 = some (.App e val) := Found.app hfd2
      obtain ⟨_, cut⟩ := body_prefix _ _ happ
      have legal := allReplies_suffix (cut ▸ legalMid)
      have hrec := (ih 3 _ after out rest (MBody.evalWith_call_ok run)).2 legal
        (flat.of_mapKeep (hp12.map arcGetMutLaw)) hp12.inv hp12.outer he2
        (G := G1) (iter := iter1) (start := start) ?_ (Knot.point_self _ _)
      · cases out with
        | inl p =>
          obtain ⟨en', e'⟩ := p
          obtain ⟨G2, hp3, h3, hsp3, hmL⟩ := hrec
          refine ⟨G2, hp12.trans hp3, h3, (AppSpineOver.app (hp3.wx.node _ _ hc2) .refl).trans hsp3,
            fun g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr pre rest hlen hrepR htyR hpre => ?_⟩
          obtain ⟨hX2, hT2⟩ := hp3.later hX hT
          obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
          obtain ⟨a0', rest', rfl⟩ : ∃ a0' rest', rest = a0' :: rest' := by
            cases rest with
            | nil => simp at hlen; omega
            | cons x xs => exact ⟨x, xs, rfl⟩
          obtain ⟨x0, hx0, hrep0⟩ := hrepR iter.start.val w0 a0 (Nat.le_refl _) hlt hw0 hr0
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hx0
          subst hx0
          obtain ⟨Tall, hTall⟩ := htyR
          obtain ⟨⟨Tpa, hTpa⟩, -⟩ := applyArgs_typed_parts (f := .app pre a0') (args := rest') hTall
          obtain ⟨_, _, _, hat0, _⟩ := Defeq.app_inv hTpa
          have hcW : W.node e2 = some (.App e val) := hX2.node _ _ hc2
          have hlev2 : TermLevelsIn W Δ.params e2 := hlev.of_spine (hsp3.mono hX)
          have hargRB : ReadsBack L Γ Ξ φ sub val a0' :=
            hm1 g val rfl W T Δ' L hX1 hT1 hO (hL.of_sub fun c hc => by
                rcases hc with hc | hc
                · exact .inr ⟨iter.start.val, w0, a0, Nat.le_refl _, hlt, hw0, hr0, hc⟩
                · exact .inl hc)
              hps hu (hlev2.app_inv hcW).2 Γ ρ Ξ φ sub hfr a0' hrep0 ⟨_, hat0⟩
          have hRB2 : ReadsBack L Γ Ξ φ sub e2 (.app pre a0') :=
            readsBack_app (hL.nodesAgree e2 _ hcW) hpre hargRB
          have hd : ({ en1 with t := t } : nbe.Engine).d.val = en.d.val := by rw [hp12.d]
          refine hmL g W T Δ' L hX hT hO ?_ hps hu hlev Γ ρ Ξ φ sub (by rw [hd]; exact hfr) (.app pre a0') rest'
            (by simp only [List.length_cons] at hlen; rw [hs1, he1]; omega) ?_ ⟨Tall, hTall⟩ hRB2
          · refine hL.of_sub fun c hc => ?_
            rcases hc with hc | ⟨j, w', a', hj1, hj2, hw', hr', hcv⟩
            · exact .inl hc
            · rw [hs1] at hj1
              rw [he1] at hj2
              obtain ⟨w'', a'', hw'', hr'', -, -⟩ := hargs j (by omega) hj2
              have hwe : w'' = w' := Option.some.inj ((hp12.ext.spine_args _ _ hw'').symm.trans hw')
              subst hwe
              have hae := Reads.functional (hr''.mono hp12.ext) hr'
              subst hae
              exact .inr ⟨j, w'', a'', by omega, hj2, hw'', hr'', hcv⟩
          · intro j w' a' hj1 hj2 hw' hr'
            rw [hs1] at hj1
            rw [he1] at hj2
            obtain ⟨w'', a'', hw'', hr'', -, -⟩ := hargs j (by omega) hj2
            have hwe : w'' = w' := Option.some.inj ((hp12.ext.spine_args _ _ hw'').symm.trans hw')
            subst hwe
            have hae := Reads.functional (hr''.mono hp12.ext) hr'
            subst hae
            obtain ⟨x, hx, hrx⟩ := hrepR j w'' a'' (by omega) hj2 hw'' hr''
            refine ⟨x, ?_, hrx⟩
            rw [hs1]
            have hj' : j - iter.start.val = (j - (iter.start.val + 1)) + 1 := by omega
            rw [hj', List.getElem?_cons_succ] at hx
            exact hx
        | inr p =>
          obtain ⟨G2, hp3, h3, hne⟩ := hrec
          exact ⟨G2, hp12.trans hp3, h3, hne⟩
      · intro j hj1 hj2
        rw [hs1] at hj1
        rw [he1] at hj2
        obtain ⟨w', a', hw', hr', hb', ha'⟩ := hargs j (by omega) hj2
        refine ⟨w', a', hp12.ext.spine_args _ _ hw', hr'.mono hp12.ext, ?_, ?_⟩
        · rw [hp12.d]; exact hb'
        · rw [hp12.ghost.valOrigin hr']; exact ha'

private theorem quote_below_succ {a : CVal} {n m : Nat}
    (h : a.Below n) (hm : m = n + 1) : a.Below m := by
  rw [hm]
  exact Physical.CVal.Below.mono (Nat.le_succ n) h

private theorem workerQuoteSound_binder {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {body : MBody pureSignature (Fin 4) QuoteIn QuoteResult (QuoteResult 1)}
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {slot : nbe.Val}
    {r : core.result.Result U32 nbe.Fail} {q rest : Cursor pureSignature}
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteSoundMemberSpec o rows i x q out rest)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q) (flat : LevelMapBaseOK en.t)
    (hinv : Inv (worldIn true en) G Δ en) (ho : OuterOKIn true rows en)
    (hr : ReadsVal (EngineRd en) v a) (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hsv : (EngineRd en).slotVal v = some slot)
    (hshape : (∃ d σ b, a = .lam d σ b) ∨ IsPi a)
    (h : body.evalWith calls body.entry q = .ok ((r, en'), rest))
    (bodyEq : body = VerifierHoldsImpl.quoteBinderBody en v) :
    ∃ G', ReadbackPostIn true rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuote g en' G' Δ en.d.val a e := by
  rw [bodyEq] at h
  unfold VerifierHoldsImpl.quoteBinderBody at h
  obtain ⟨⟨r0, en1⟩, q₁, hld, h⟩ := bind_body_ok h
  have domain : LamDomainSpec (engineWorld en) (fun en v => bodyAt (Twin.Body.Kernel.nbe.Engine.lam_domain en v) q) :=
    Knot.engine_lam_domain_soundP (engineWorld en) o q legal
  obtain ⟨G1, hp1e, hdom⟩ := domain hinv hr hshape hb ha (bodyAt_of hld)
  obtain ⟨_, cut⟩ := body_prefix _ _ hld
  have legal := allReplies_suffix (cut ▸ legal)
  have hp1 := ReadbackPostIn.of_engine ho hp1e
  cases r0 with
  | Err _ =>
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (fun _ he => by cases he), fun _ _ he => by cases he⟩
  | Ok val =>
    obtain ⟨D, hDr, hDsc, hDus, hDev⟩ := hdom
    obtain ⟨⟨r1, en2⟩, q₂, hq, h⟩ := bind_call_ok h
    have hDb : D.Below en1.d.val := by rw [hp1.d]; exact hDsc _ hb
    have hDa : (G1.handles.val val).Allows Δ := hDus Δ ha
    obtain ⟨G2, hp2, hout2, hmD⟩ := (ih 0 _ q₁ (r1, en2) q₂ hq).2 legal
      (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer hDr hDb hDa (Knot.point_self _ _)
    obtain ⟨_, cut⟩ := (ih 0 _ q₁ (r1, en2) q₂ hq).1
    have legal := allReplies_suffix (cut ▸ legal)
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err _ =>
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, hout2, fun _ _ he => by cases he⟩
    | Ok val1 =>
      obtain ⟨⟨x, en3⟩, hfr, h⟩ := bind_lift_ok h
      obtain ⟨G3, hp3e, hxr, hGx⟩ := Inv.of_fresh hp2.inv (hDr.mono hp2.ext) hfr
      have hp3 := ReadbackPostIn.of_engine hp2.outer hp3e
      have hp123 := hp12.trans hp3
      obtain ⟨i, hi, h⟩ := bind_lift_ok h
      obtain ⟨⟨res, en4⟩, q₃, hqb, h⟩ := bind_call_ok h
      obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
      have hd2 : en2.d = en.d := hp12.d
      have hiv : i.val = en.d.val + 1 := by
        rw [← Result.ok_injective hi]
        change (en3.d.wrapping_add 1#u32).val = _
        rw [hp3.d, Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits hfr), hd2,
          show (1#u32).val = 1 from rfl]
      have hxb : (CVal.rigidVar en2.d.val D).Below i.val :=
        .neutral (.rigid (by rw [hd2, hiv]; exact Nat.lt_succ_self _) (hDsc _ (quote_below_succ hb hiv)))
          (fun _ hm => nomatch hm)
      have hva : (G3.handles.val v).Allows Δ := by rw [hp123.ghost.valOrigin hr]; exact ha
      have hxa : (G3.handles.val x).Allows Δ := by rw [hGx, hp2.ghost.valOrigin hDr]; exact hDa
      obtain ⟨G4, hp4, hout4, hmB⟩ := (ih 2 _ q₂ (res, en4) q₃ hqb).2 legal
        (flat.of_mapKeep (hp123.map arcGetMutLaw)) (hp3.inv.with_depths i en3.depth) (hp3.outer.with_depths i en3.depth)
        (hr.mono hp123.ext) hshape hxr (quote_below_succ hb hiv) hxb hva hxa (Knot.point_self _ _)
      obtain ⟨_, cut⟩ := (ih 2 _ q₂ (res, en4) q₃ hqb).1
      have legal := allReplies_suffix (cut ▸ legal)
      have hi1v : i1 = en3.d := by
        apply UScalar.eq_of_val_eq
        have h4 : en4.d = i := hp4.d
        rw [u32_sub_one_val hi1 (by rw [h4]; omega), h4, hiv, hp3.d, hd2]
        omega
      have hseg := hp4.redepth (en := en3) (z := en4.depth) rfl hi1v
      have hp1234 := hp123.trans hseg
      cases res with
      | Ok body =>
        obtain ⟨vw2, hvw2, h⟩ := bind_lift_ok h
        obtain ⟨xv2, hxv2, h⟩ := bind_lift_ok h
        obtain ⟨bb, hbb, h⟩ := bind_lift_ok h
        have hlt1 := hseg.lt hp3.outer (hp3.lt hp2.outer (hout2 val1 rfl))
        have hlt2 : body.val < termLen en4.t.scope := hout4 body rfl
        obtain ⟨rd, hrd⟩ := hseg.outer.decodes hlt1
        obtain ⟨rbd, hrbd⟩ := hseg.outer.decodes hlt2
        obtain ⟨-, -, -, hsv2⟩ := view_val_spec hvw2 hxv2
        have hxv2e : xv2 = _ := Option.some.inj (hsv2.symm.trans (hp1234.ext.vals _ _ hsv))
        have hbbv : bb = true ↔ ∃ d σ b, a = .lam d σ b := by
          subst hxv2e
          exact view_lam_iff hr hsv (by cases xv2 <;> exact hbb)
        have hsem : ∀ (isLam : Bool) (E4 : nbe.Engine),
            engineWorld E4 = engineWorld en4 → ∀ (res : U32) (G5 : Ghost) (en5 : nbe.Engine),
            ReadbackPostIn true rows G4 Δ E4 en5 G5 →
            (engineWorld en5).node res = some (if isLam then .Lam val1 body else .Pi val1 body) →
            (isLam = true ↔ ∃ d σ b, a = .lam d σ b) →
            ∀ g, MotiveQuote g en5 G5 Δ en.d.val a res := by
          intro isLam E4 hWE4 res G5 en5 hp5 hcn hlam g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr
            e hrep htyped
          obtain ⟨hX4, hT4⟩ := hp5.later hX hT
          have hX4' : WorldExtends (engineWorld en4) W := hWE4 ▸ hX4
          have hX3 : WorldExtends (engineWorld en3) W :=
            hseg.wx.trans (by
              have hw : worldIn true { en4 with d := i1, depth := en4.depth } = engineWorld en4 :=
                engineWorld_congr rfl rfl rfl rfl
              exact hw ▸ hX4')
          have hT3 : LocalTable.Grows G3.locals T := fun c i l hl => hT4 c i l (hseg.ghost.locals c i l hl)
          obtain ⟨hX2, hT2⟩ := hp3.later hX3 hT3
          obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
          obtain ⟨hX0, -⟩ := hp1.later hX1 hT1
          have hcW := hX.node _ _ hcn
          have hcL := hL.nodesAgree _ _ hcW
          have hfr0 := hfr
          obtain ⟨hΓ, hctx, hsub, hfa, hloc, hrig, hdk, hslot⟩ := hfr
          have hMD : MotiveDom W g Δ' a D := derives_sound hL.knownMatch (Evidence.derives_at hDev hX0 hT1 hO ha)
          have hLD : WorldAgreesC W g (Form.inputNames W Δ' (.dom a D)) L :=
            hL.of_sub fun c hc => by
              rcases hc with hc | hc
              · exact .inr hc
              · exact .inl hc
          have hfootD : ∀ c, CValNames W.node D c →
              CFootprint W g (fun c => CValNames W.node a c ∨ CCtxNames W.node Δ' c) c :=
            fun c hc => (hMD.1 c hc).of_sub fun c' hc' => by
              rcases hc' with hc' | hc'
              · exact .inr hc'
              · exact .inl hc'
          have hLDom : WorldAgreesC W g (fun c => CValNames W.node D c ∨ CCtxNames W.node Δ' c) L :=
            hL.mono fun c hc => by
              rcases hc with hc | hc
              · exact hfootD c hc
              · exact .ofKey (.inr hc)
          have hLB : WorldAgreesC W g (fun c => CValNames W.node a c ∨
              CValNames W.node (CVal.rigidVar en2.d.val D) c ∨ CCtxNames W.node Δ' c) L :=
            hL.mono fun c hc => by
              rcases hc with hc | hc | hc
              · exact .ofKey (.inl hc)
              · cases hc with
                | neuHead hh => cases hh with | rigid hr => exact hfootD c hr
                | neuSpine hm _ => cases hm
              · exact .ofKey (.inr hc)
          have hrepB : ∀ (Drep : Expr L.ζ L.ps.length n), RepC W L Γ ρ D Drep →
              RepC W L (Γ.snoc Drep) (ρ.extendRigid en.d.val) (CVal.rigidVar en2.d.val D) (.var (Fin.last n)) := by
            intro Drep hRepD
            rw [hd2]
            exact .neutral (h' := .var (Fin.last n)) (args' := [])
              (.rigid (by simp [VarMap.extendRigid, Layered.Nbe.extendRigid])
                (by rw [Metalean.Ctx.get_last]; exact repC_extendRigid Drep (hDsc _ hb) hRepD))
              rfl (fun i hi => absurd hi (by simp))
          cases isLam
          · simp only [Bool.false_eq_true, ↓reduceIte] at hcL hcW
            have hnl : ¬ ∃ d σ b, a = .lam d σ b := fun h => by cases hlam.mpr h
            have hrep0 := hrep
            obtain ⟨D₀, B₀, rfl⟩ := repC_pi_shape (hshape.resolve_left hnl) hrep
            obtain ⟨T0, hT0⟩ := htyped
            obtain ⟨u0, v0, hD0, hB0, hT0inv⟩ := Defeq.forallE_ty_inv hT0
            obtain ⟨-, Drep, hRepD, hEqD⟩ :=
              hMD.2.1 L hLD en.d.val Γ ρ D₀ B₀ hΓ hrig hloc hb (.inl hrep0) ⟨u0, hD0⟩
            have hDD := hEqD u0 hD0
            obtain ⟨Dr', hdd, hdp, hde, -⟩ := hmD g val1 rfl W T Δ' L hX2 hT2 hO hLDom hps hu
              (hlev.pi_inv hcW).1 Γ ρ Ξ φ sub (by rw [hp1.d]; exact hfr0) Drep hRepD ⟨_, hDD.right⟩
            have hde' := hde _ hDD.right
            have hfr2 := QuoteFrame.snoc hfr0 hde'
            have hpiWk : (Expr.forallE D₀ B₀).wk = .forallE D₀.wk (B₀.wkFrom n) := by simp [Expr.wk]
            have hPiTy := Defeq.wk Drep (hT0inv.conv hT0)
            rw [hpiWk] at hPiTy
            have hx' : L.E[Γ.snoc Drep] ⊢ .var (Fin.last n) : D₀.wk := by
              have hv := hfr2.1.var (Fin.last n)
              rw [Metalean.Ctx.get_last] at hv
              exact Defeq.defeqDF (Defeq.wk Drep hDD).symm hv
            have hrepA : RepC W L (Γ.snoc Drep) (ρ.extendRigid en.d.val) a (.forallE D₀.wk (B₀.wkFrom n)) := by
              rw [← hpiWk]; exact repC_extendRigid Drep hb hrep0
            have hRBT := ((hmB g body rfl W T Δ' L hX4' hT4 hO hLB hps hu (hlev.pi_inv hcW).2 (Γ.snoc Drep)
              (ρ.extendRigid en.d.val) (Ξ.snocVar Dr') (liftFree φ) sub.lift (by rw [hiv]; exact hfr2)).2
              D₀.wk (B₀.wkFrom n) _ (.var (Fin.last n)) (hshape.resolve_left hnl) hrepA hPiTy hx' (hrepB Drep hRepD))
            rw [show (B₀.wkFrom n).subst (Subst.id.extend (.var (Fin.last n))) = B₀ by
              rw [← Expr.inst]; exact Expr.inst_wkFrom_last B₀] at hRBT
            exact readsBack_pi hΓ hctx hsub hcL hDD hdd hdp hde' hRBT
          · simp only [↓reduceIte] at hcL hcW
            have hrep0 := hrep
            obtain ⟨D₀, B₀, rfl⟩ := repC_lam_shape (hlam.mp rfl) hrep
            obtain ⟨T0, hT0⟩ := htyped
            obtain ⟨B0T, hbodyT, hT0inv⟩ := Defeq.lam_inv hT0 hΓ
            obtain ⟨_, hπ⟩ := hT0inv.right
            obtain ⟨⟨u0, hD0⟩, -⟩ := hπ.forallE_inv
            obtain ⟨-, Drep, hRepD, hEqD⟩ :=
              hMD.2.1 L hLD en.d.val Γ ρ D₀ B₀ hΓ hrig hloc hb (.inr hrep0) ⟨u0, hD0⟩
            have hDD := hEqD u0 hD0
            obtain ⟨Dr', hdd, hdp, hde, -⟩ := hmD g val1 rfl W T Δ' L hX2 hT2 hO hLDom hps hu
              (hlev.lam_inv hcW).1 Γ ρ Ξ φ sub (by rw [hp1.d]; exact hfr0) Drep hRepD ⟨_, hDD.right⟩
            have hde' := hde _ hDD.right
            have hfr2 := QuoteFrame.snoc hfr0 hde'
            have hRBapp := (hmB g body rfl W T Δ' L hX4' hT4 hO hLB hps hu (hlev.lam_inv hcW).2 (Γ.snoc Drep)
              (ρ.extendRigid en.d.val) (Ξ.snocVar Dr') (liftFree φ) sub.lift (by rw [hiv]; exact hfr2)).1
              (Expr.lam D₀ B₀).wk (.var (Fin.last n)) (hlam.mp rfl) (repC_extendRigid Drep hb hrep0)
              (hrepB Drep hRepD) ⟨_, (Defeq.beta_wk_last hΓ hDD hbodyT).left⟩
            have hRBB := readsBack_trans hRBapp
              (fun T hT => (Defeq.beta_wk_last hΓ hDD (Defeq.snocConv hDD.symm hT)).symm)
            exact readsBack_lam hΓ hctx hsub hcL hDD hdd hdp hde' hRBB
        by_cases lam : bb = true
        · replace h := (evalWith_dite_pos lam).symm.trans h
          obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
          have hn := Leap.Host.Transfer.term.Terms.node_src hseg.outer.store.terms.store hseg.outer.levels.mem
            legal nodeRun
          obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hp5, hlt, hfd⟩ := ReadbackPostIn.node hseg.inv hseg.outer (n := .Lam val1 body)
            ⟨rd, rbd, rfl, hrd, hrbd⟩ (fun _ hv => by cases hv) hn
          refine ⟨G4, hp1234.trans hp5, (fun e he => by cases he; exact hlt), fun g e he => ?_⟩
          cases he
          refine hsem true { en4 with d := i1, depth := en4.depth } (engineWorld_congr rfl rfl rfl rfl) _ G4 _ hp5 (Found.lam hfd)
            ⟨fun _ => hbbv.mp lam, fun _ => rfl⟩ g
        · replace h := (evalWith_dite_neg lam).symm.trans h
          obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
          have hn := Leap.Host.Transfer.term.Terms.node_src hseg.outer.store.terms.store hseg.outer.levels.mem
            legal nodeRun
          obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hp5, hlt, hfd⟩ := ReadbackPostIn.node hseg.inv hseg.outer (n := .Pi val1 body)
            ⟨rd, rbd, rfl, hrd, hrbd⟩ (fun _ hv => by cases hv) hn
          refine ⟨G4, hp1234.trans hp5, (fun e he => by cases he; exact hlt), fun g e he => ?_⟩
          cases he
          refine hsem false { en4 with d := i1, depth := en4.depth } (engineWorld_congr rfl rfl rfl rfl) _ G4 _ hp5 (Found.pi hfd)
            ⟨fun h => (by cases h), fun hex => absurd (hbbv.mpr hex) lam⟩ g
      | Err _ =>
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨⟨f, en5⟩, hfail, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hp5 := ReadbackPostIn.of_engine hseg.outer (EnginePost.of_binder_failure hseg.inv hfail)
        exact ⟨G4, hp1234.trans hp5, (fun _ he => by cases he), fun _ _ he => by cases he⟩

private theorem workerQuoteSound_neutral {o : Option InputId} {rows : U32 → Option env.Decl}
    {calls : ∀ i, QuoteIn i → Core pureSignature (QuoteResult i)}
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {hd : nbe.Head} {sp : U32}
    {r : core.result.Result U32 nbe.Fail} {q rest : Cursor pureSignature}
    (ih : ∀ i x q out rest, calls i x q = .ok (out, rest) → quoteSoundMemberSpec o rows i x q out rest)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q) (flat : LevelMapBaseOK en.t)
    (hinv : Inv (worldIn true en) G Δ en) (ho : OuterOKIn true rows en)
    (hr : ReadsVal (EngineRd en) v a) (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp))
    (h : (quoteMembers 1 (v, en)).evalWith calls (quoteMembers 1 (v, en)).entry q = .ok ((r, en'), rest)) :
    ∃ G', ReadbackPostIn true rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuote g en' G' Δ en.d.val a e := by
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = .ok ((r, en'), rest) at h
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨xv, hxv, h⟩ := bind_lift_ok h
  obtain ⟨-, -, -, observed⟩ := view_val_spec hvw hxv
  have hxv' := Option.some.inj (observed.symm.trans hsv)
  subst xv
  clear hxv
  obtain ⟨ch, es, rfl, hhr, hspr⟩ := reads_neutral_inv hr hsv
  obtain ⟨hbh, hbel⟩ : ch.Below en.d.val ∧ ∀ x ∈ es, x.Below en.d.val := by
    cases hb with
    | neutral hh hargs => exact ⟨hh, hargs⟩
  obtain ⟨s, mid, hs, h⟩ := MBody.evalWith_bind_ok h
  obtain ⟨_, cut⟩ := member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ hs
  have midLegal := allReplies_suffix (cut ▸ legal)
  have hS : (∃ G1 E hd' e1, s = .inl (E, hd', sp, e1) ∧ ReadbackPostIn true rows G Δ en E G1 ∧
        e1.val < termLen E.t.scope ∧ QuoteHeadMotive E G1 Δ en.d.val ch es e1) ∨
      (∃ G1 p, s = .inr p ∧ ReadbackPostIn true rows G Δ en p.2 G1 ∧ QuoteOut p.1 p.2 ∧
        ∀ g e, p.1 = .Ok e → MotiveQuote g p.2 G1 Δ en.d.val (.neutral ch es) e) := by
    cases hd with
    | Var level ty =>
      dsimp only at hs
      by_cases far : level ≥ en.d
      · replace hs := (evalWith_dite_pos far).symm.trans hs
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        obtain ⟨⟨f, en1⟩, hf, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
        obtain ⟨_, _, rfl⟩ := fail_str_engine_eq hf
        exact .inr ⟨G, _, rfl, ReadbackPostIn.of_engine ho (EnginePost.of_failure hinv),
          (fun _ he => by cases he), fun _ _ he => by cases he⟩
      · replace hs := (evalWith_dite_neg far).symm.trans hs
        obtain ⟨i, hi, hs⟩ := bind_lift_ok hs
        obtain ⟨i1, hi1, hs⟩ := bind_lift_ok hs
        obtain ⟨⟨e, t⟩, _, nodeRun, hs⟩ := bind_body_ok hs
        have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem
          legal nodeRun
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        have hlv : level.val < en.d.val := by
          have : ¬ (en.d.val ≤ level.val) := far
          omega
        have hiv : i.val = en.d.val - 1 := u32_sub_one_val hi (by omega)
        have hi1v : i1.val = en.d.val - 1 - level.val := by
          rw [← Result.ok_injective hi1]
          change (UScalar.wrapping_sub i level).val = _
          rw [Leap.Refinement.Models.uscalar_wrapping_sub_val i level (by omega), hiv]
        obtain ⟨hp, hlt', hfd⟩ := ReadbackPostIn.node hinv ho (n := .Bound i1)
          (r := .bound i1.val) rfl (fun _ hv => by cases hv) hn
        refine .inl ⟨G, _, _, _, rfl, hp, hlt', fun g W T Δ' L hX _ _ hL _ _ _ k n Γ ρ Ξ φ sub hfr h' hh _ => ?_⟩
        have hcW := hX.node _ _ (Found.bound hfd)
        cases hhr with
        | rigid _ =>
          cases hh with
          | rigid hx _ => exact readsBack_bound hfr (hL.nodesAgree _ _ hcW) hi1v hlv hx
    | Local id =>
      dsimp only at hs
      obtain ⟨i, hi, hs⟩ := bind_lift_ok hs
      obtain ⟨li, hli, hs⟩ := bind_lift_ok hs
      obtain ⟨⟨e, t⟩, _, nodeRun, hs⟩ := bind_body_ok hs
      have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem
        legal nodeRun
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective finish
      have hiv : i.val = id.val := by
        simp only [lift] at hi; cases Result.ok_injective hi; exact cast_u32_usize_val id
      have hli' : en.s.locals.val[id.val]? = some li := by rw [← hiv]; exact vec_index hli
      obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
      have hne := hinv.locals_ne_of_local hsv hsph hli' ha
      obtain ⟨hp, hlt, hfd⟩ := ReadbackPostIn.node hinv ho (n := .Free li.index)
        (r := .free li.index) rfl (fun _ _ => hne) hn
      refine .inl ⟨G, _, _, _, rfl, hp, hlt, fun g W T Δ' L hX _ _ hL _ _ _ k n Γ ρ Ξ φ sub hfr h' hh _ => ?_⟩
      have hcW := hX.node _ _ (Found.free hfd)
      cases hhr with
      | loc hi' _ =>
        have hli2 : li = _ := Option.some.inj (hli'.symm.trans hi')
        subst hli2
        cases hh with
        | loc he _ _ => exact readsBack_free hfr (hL.nodesAgree _ _ hcW) he
    | Let val0 ty0 =>
      dsimp only at hs
      obtain ⟨⟨r1, en1⟩, after, applyRun, hs⟩ := bind_body_ok hs
      obtain ⟨xv, tv, rfl, hxv, _⟩ : ∃ xv tv, ch = .letVal xv tv ∧ ReadsVal (EngineRd en) val0 xv ∧ ReadsVal (EngineRd en) ty0 tv := by
        cases hhr with | letVal hv ht => exact ⟨_, _, rfl, hv, ht⟩
      have hbx : xv.Below en.d.val := by cases hbh with | letVal hx _ => exact hx
      obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
      obtain ⟨hGv, husable, hheadCh⟩ := hinv.neuOrigin v (.Let val0 ty0) sp vs hsv hsph
      have hheadA : (headOrigin G (EngineRd en) (.Let val0 ty0)).Allows Δ := by
        rw [hGv] at ha; exact LocalOrigin.join_allows_left ha
      have hvalA : (G.handles.val val0).Allows Δ := hheadCh.1 Δ hheadA
      have hvsA : ∀ u ∈ vs, (G.handles.val u).Allows Δ := fun u hu => husable u hu Δ ha
      have hj : ((G.handles.val val0).join (LocalOrigin.joinList (vs.map G.handles.val))).Allows Δ :=
        (LocalOrigin.joinList_allows_refines hvalA (fun o' ho' => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'; exact hvsA u hu)).1
      obtain ⟨G1, hp1e, hout⟩ := Knot.engine_apply_spine_soundP (engineWorld en) o q legal hinv
        hxv hspr hsph hbx hbel hvalA hvsA (bodyAt_of applyRun)
      obtain ⟨_, cut⟩ := body_prefix _ _ applyRun
      have afterLegal := allReplies_suffix (cut ▸ legal)
      have hp1 := ReadbackPostIn.of_engine ho hp1e
      cases r1 with
      | Err _ =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        exact .inr ⟨G1, _, rfl, hp1, (fun _ he => by cases he), fun _ _ he => by cases he⟩
      | Ok applied =>
        obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
        obtain ⟨p, after2, hq, hs⟩ := bind_call_ok hs
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        obtain ⟨G2, hp2, hout2, hm2⟩ := (ih 0 _ after p after2 hq).2 afterLegal
          (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer hvr
          (by rw [hp1.d]; exact hsc _ ⟨hbx, hbel⟩) (hus Δ hj) (Knot.point_self _ _)
        refine .inr ⟨G2, p, rfl, hp1.trans hp2, hout2,
          fun g e he W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr eTerm hrep htyped => ?_⟩
        cases hrep with
        | @neutral _ _ h' args' hhr' hlen hargsR =>
          cases hhr' with
          | letVal hrepx _ _ =>
            obtain ⟨hX1, hT1⟩ := hp2.later hX hT
            obtain ⟨hX0, -⟩ := hp1.later hX1 hT1
            have hMA : MotiveApplySpine W g Δ' xv es vr :=
              derives_sound hL.knownMatch (Evidence.derives_at hev hX0 hT1 hO hj)
            have hLA : WorldAgreesC W g (Form.inputNames W Δ' (.applySpine xv es vr)) L :=
              hL.of_sub fun c hc => by
                rcases hc with hc | hc | ⟨a0, ha0, hca⟩
                · exact .inr hc
                · exact .inl (.neuHead (.letVal hc))
                · exact .inl (.neuSpine ha0 hca)
            have ⟨hfrok, _, _, _, hloc, hrig, _⟩ := hfr
            have hargsF2 : List.Forall₂ (RepC W L Γ ρ) es args' :=
              List.forall₂_iff_get.mpr ⟨hlen, fun j hj1 hj2 => hargsR j hj1⟩
            obtain ⟨-, R, hRepR, hEqR⟩ := hMA.2 L hLA en.d.val Γ ρ h' args' hfrok hrig hloc hbx hbel hrepx hargsF2 htyped
            have hLV : WorldAgreesC W g (fun c => CValNames W.node vr c ∨ CCtxNames W.node Δ' c) L :=
              hL.mono fun c hc => by
                rcases hc with hc | hc
                · exact (hMA.1 c hc).of_sub fun c' hc' => by
                    rcases hc' with hc' | hc' | ⟨a0, ha0, hca⟩
                    · exact .inr hc'
                    · exact .inl (.neuHead (.letVal hc'))
                    · exact .inl (.neuSpine ha0 hca)
                · exact .ofKey (.inr hc)
            have hRB := hm2 g e he W T Δ' L hX hT hO hLV hps hu hlev Γ ρ Ξ φ sub (by rw [hp1.d]; exact hfr) R hRepR
              (htyped.imp fun T hT => (hEqR T hT).right)
            exact readsBack_trans hRB hEqR
    | Proj n i s1 =>
      dsimp only at hs
      obtain ⟨⟨r1, en1⟩, after, hq, hs⟩ := bind_call_ok hs
      obtain ⟨r0, rfl, hrs⟩ : ∃ r0, ch = .proj n i.val r0 ∧ ReadsVal (EngineRd en) s1 r0 := by
        cases hhr with
        | proj hrs => exact ⟨_, rfl, hrs⟩
      have hbs : r0.Below en.d.val := by
        cases hbh with
        | proj h0 => exact h0
      have has : (G.handles.val s1).Allows Δ := by
        obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
        obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Proj n i s1) sp vs hsv hsph
        rw [hGv] at ha
        exact LocalOrigin.join_allows_left ha
      obtain ⟨G1, hp1, hout1, hm1⟩ := (ih 0 _ q (r1, en1) after hq).2 legal flat hinv ho hrs hbs has (Knot.point_self _ _)
      obtain ⟨_, cut⟩ := (ih 0 _ q (r1, en1) after hq).1
      have afterLegal := allReplies_suffix (cut ▸ legal)
      cases r1 with
      | Err _ =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        exact .inr ⟨G1, _, rfl, hp1, hout1, fun _ _ he => by cases he⟩
      | Ok val =>
        obtain ⟨⟨e, t⟩, _, nodeRun, hs⟩ := bind_body_ok hs
        have hn := Leap.Host.Transfer.term.Terms.node_src hp1.outer.store.terms.store hp1.outer.levels.mem
          afterLegal nodeRun
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective finish
        obtain ⟨rs, hrs'⟩ := hp1.outer.decodes (hout1 val rfl)
        obtain ⟨hp2, hlt, hfd⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .Proj n i val)
          ⟨rs, rfl, hrs'⟩ (fun _ hv => by cases hv) hn
        refine .inl ⟨G1, _, _, _, rfl, hp1.trans hp2, hlt,
          fun g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr h' hh _ => ?_⟩
        obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        have hcW := hX.node _ _ (Found.proj hfd)
        refine readsBack_proj hfr (hL.nodesAgree _ _ hcW) hh fun recv' hrr hrt => ?_
        exact hm1 g val rfl W T Δ' L hX1 hT1 hO (hL.of_sub fun c hc => by
            rcases hc with hc | hc
            · exact .inl (.neuHead (.projRecv hc))
            · exact .inr hc)
          hps hu (hlev.proj_inv hcW) Γ ρ Ξ φ sub hfr recv' hrr hrt
    | Stuck f =>
      dsimp only at hs
      obtain ⟨⟨r1, en1⟩, after, hq, hs⟩ := bind_call_ok hs
      obtain ⟨f0, rfl, hrf⟩ : ∃ f0, ch = .stuck f0 ∧ ReadsVal (EngineRd en) f f0 := by
        cases hhr with
        | stuck hrf => exact ⟨_, rfl, hrf⟩
      have hbf : f0.Below en.d.val := by
        cases hbh with
        | stuck h0 => exact h0
      have haf : (G.handles.val f).Allows Δ := by
        obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
        obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Stuck f) sp vs hsv hsph
        rw [hGv] at ha
        exact LocalOrigin.join_allows_left ha
      obtain ⟨G1, hp1, hout1, hm1⟩ := (ih 0 _ q (r1, en1) after hq).2 legal flat hinv ho hrf hbf haf (Knot.point_self _ _)
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
      cases r1 with
      | Err _ =>
        cases Result.ok_injective finish
        exact .inr ⟨G1, _, rfl, hp1, hout1, fun _ _ he => by cases he⟩
      | Ok val =>
        cases Result.ok_injective finish
        refine .inl ⟨G1, _, _, _, rfl, hp1, hout1 val rfl,
          fun g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr h' hh ht => ?_⟩
        cases hh with
        | stuck hrep =>
          exact hm1 g val rfl W T Δ' L hX hT hO (hL.of_sub fun c hc => by
              rcases hc with hc | hc
              · exact .inl (.neuHead (.stuck hc))
              · exact .inr hc)
            hps hu hlev Γ ρ Ξ φ sub hfr h' hrep ht
    | Const n l c1 =>
      dsimp only at hs
      obtain ⟨vw1, hvw1, hs⟩ := bind_lift_ok hs
      obtain ⟨s1, hs1, hs⟩ := bind_lift_ok hs
      obtain ⟨levels, hlevs, hs⟩ := bind_lift_ok hs
      obtain ⟨⟨exported, levels1⟩, after, loopRun, hs⟩ := bind_body_ok hs
      obtain ⟨t1, shape, hls, wf, flat₁, hl0⟩ := workerQuoteLevels_src hinv.levels.mem ho.levels.mem flat legal loopRun
      obtain ⟨_, cut⟩ := body_prefix _ _ loopRun
      have afterLegal := allReplies_suffix (cut ▸ legal)
      have eq : exported = {en with t := t1} := shape
      subst exported
      have hp1 : ReadbackPostIn true rows G Δ en { en with t := t1 } G :=
        ReadbackPostIn.of_levels hinv ho hls
      obtain ⟨⟨e1, t⟩, _, constRun, hs⟩ := bind_body_ok hs
      have hcst := Leap.Host.Transfer.term.Terms.constant_src hp1.outer.store.terms.store wf
        afterLegal constRun
      obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok hs
      cases Result.ok_injective finish
      obtain ⟨us, rfl, hus⟩ : ∃ us, ch = .const n us c1 ∧ (EngineRd en).LvlsReads l us := by
        cases hhr with
        | const hus => exact ⟨_, rfl, hus⟩
      have hsl := view_levels_spec hvw1 hus hs1
      have hlv : levels.val = s1.val := by
        have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s1 (fun _ _ => rfl)
        rw [hlevs, WP.spec_ok] at hsp
        exact (congrArg Slice.val hsp).symm
      have hlen := hsl.length_eq
      have hev := quote_loop0_eval _ _ _ _ _ _ _ _ _ _ _ us _ _ _ _ hl0 ho.levels hinv.levels.mem
        (by rw [hlv, hlen]) (by simp [alloc.vec.Vec.len, hlv, hlen])
        (fun j hj hu => ⟨fun h0 => absurd h0 (by simp), fun _ => by
          have := List.forall₂_iff_get.mp hsl
          simp only [hlv]; exact this.2 j (by rw [← hlv]; exact hj) hu⟩)
      unfold term.Terms.constant at hcst
      obtain ⟨ua, hua, hcst⟩ := bind_eq_ok hcst
      obtain ⟨hp2, hlt, hfd⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .Const n ua) rfl
        (fun _ hv => by cases hv) hcst
      refine .inl ⟨G, _, _, _, rfl, hp1.trans hp2, hlt,
        fun g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr h' hh _ => ?_⟩
      obtain ⟨hX2, -⟩ := hp2.later hX hT
      obtain ⟨old, hcold, hsame⟩ := hfd
      cases old with
      | Const n' ua' =>
        obtain ⟨rfl, hua'⟩ := hsame
        have hcW := hX.node _ _ hcold
        refine readsBack_const (hL.nodesAgree _ _ hcW) ?_ hh
        have hlist : UniverseArgs.toList ua' = levels1.val := by
          rw [hua', universe_args_toList hua]; simp [alloc.vec.Vec.deref]
        have hscope := hlev.const_inv hcW
        rw [hlist] at hscope ⊢
        refine (forall₂_and_left hev hscope).imp fun j u ⟨hj, hju⟩ => ⟨?_, ?_⟩
        · obtain ⟨rr, hrr⟩ := levelUsesOnly_toRawUnivDenotes hL L.hnodup (hps ▸ hj)
          exact ⟨_, rr, hrr, rfl⟩
        · exact hL.levelsAgree j u (hX2.level j u (engineWorld_level.mpr hju))
      | _ => simp [NodeSame] at hsame
  rcases hS with ⟨G1, E, hd', e1, rfl, hp1, he1, hcl1⟩ | ⟨G1, p, rfl, hp1, hout1, hcl1⟩
  · simp only at h
    obtain ⟨i, hi, h⟩ := bind_lift_ok h
    obtain ⟨s1, hs1, h⟩ := bind_lift_ok h
    obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
    obtain ⟨s2, after, hloop, h⟩ := bind_call_ok h
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    have hiv : i.val = sp.val := by
      simp only [lift] at hi; cases Result.ok_injective hi; exact cast_u32_usize_val sp
    have hs1' : E.s.spines.val[sp.val]? = some s1 := by rw [← hiv]; exact vec_index hs1
    have hi1v : i1.val = s1.len.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_u32_usize_val s1.len
    have hpre := spine_args_preIn hinv hsv hspr hbel ha hp1 hs1'
    have hrec := (ih 3 _ mid s2 after hloop).2 midLegal (flat.of_mapKeep (hp1.map arcGetMutLaw)) hp1.inv hp1.outer
      he1 (G := G1) (iter := { start := 0#usize, «end» := i1 })
      (start := s1.start) (fun j _ hj => hpre j (by rw [← hi1v]; exact hj)) (Knot.point_self _ _)
    have hesl : es.length = s1.len.val := by
      cases hspr with
      | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
        have hns : s1 = node := Option.some.inj (hs1'.symm.trans (hp1.ext.spines _ _ hnd))
        subst hns
        rw [← hlen, hvlen]
    have hidx := spine_arg_index hspr hp1.toQuotePost hs1'
    cases s2 with
    | inl q =>
      obtain ⟨E2, e3⟩ := q
      simp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨G2, hp2, hlt, hsp, hmL⟩ := hrec
      refine ⟨G2, hp1.trans hp2, (fun e he => by cases he; exact hlt), fun g e he => ?_⟩
      cases he
      intro W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr e hrep htyped
      cases hrep with
      | @neutral _ _ h' args' hhr' hlen hargsR =>
        obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        obtain ⟨T0, hT0⟩ := htyped
        have hRBh := hcl1 g W T Δ' L hX1 hT1 hO hL hps hu (hlev.of_spine (hsp.mono hX)) Γ ρ Ξ φ sub hfr h'
          hhr' (applyArgs_head_typed hT0)
        have hd : E.d.val = en.d.val := by rw [hp1.d]
        refine hmL g W T Δ' L hX hT hO ?_ hps hu hlev Γ ρ Ξ φ sub (by rw [hd]; exact hfr) h' args'
          (by rw [← hlen, hesl, hi1v]; rfl) ?_ ⟨T0, hT0⟩ hRBh
        · refine hL.of_sub fun c hc => ?_
          rcases hc with hc | ⟨j, w, a, -, hj, hw, hra, hca⟩
          · exact .inr hc
          · exact .inl (.neuSpine (List.mem_of_getElem? (hidx j w a (by rw [← hi1v]; exact hj) hw hra)) hca)
        · intro j w a _ hj hw hra
          have hja := hidx j w a (by rw [← hi1v]; exact hj) hw hra
          have hjl : j < es.length := by rw [hesl, ← hi1v]; exact hj
          obtain ⟨hes, -⟩ := List.getElem?_eq_some_iff.mp hja
          refine ⟨args'[j]'(by rw [← hlen]; exact hjl), by simp [← hlen, hjl], ?_⟩
          have := hargsR j hjl
          rwa [show es[j]'hjl = a from (List.getElem?_eq_some_iff.mp hja).2] at this
    | inr q =>
      simp only at h
      cases Result.ok_injective h
      obtain ⟨G2, hp2, hout, hne⟩ := hrec
      exact ⟨G2, hp1.trans hp2, hout, fun g e he => absurd he (hne e)⟩
  · obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h
    exact ⟨G1, hp1, hout1, hcl1⟩

-- Mirrors `QuoteSound.quote_sound_call_step` over the Twin `MBody` value dispatch.
private theorem workerQuoteSound_member1 {o : Option InputId} {rows : U32 → Option env.Decl} (x : QuoteIn 1) :
    MBodySpec (quoteSoundMemberSpec o rows) (quoteSoundMemberSpec o rows 1 x) (quoteMembers 1 x) := by
  intro calls ih q out rest h
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ h, ?_⟩
  intro legal flat G Δ en en' v a r hinv ho hr hb ha matchCall
  obtain ⟨hx, hout⟩ := Knot.point_ok matchCall
  subst hx hout
  have memberRun := h
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = .ok ((r, en'), rest) at h
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨xv, hxv, h⟩ := bind_lift_ok h
  obtain ⟨-, -, -, hsv⟩ := view_val_spec hvw hxv
  clear hxv
  cases xv
  case Neutral hd sp =>
    exact workerQuoteSound_neutral ih legal flat hinv ho hr hb ha hsv memberRun
  case «Sort» l =>
    obtain ⟨⟨l1, en1⟩, after, exportRun, h⟩ := bind_body_ok h
    obtain ⟨t1, shape, hls, wf, flat₁, hex⟩ := workerExportLevel_src hinv.levels.mem ho.levels.mem flat legal exportRun
    obtain ⟨_, cut⟩ := body_prefix _ _ exportRun
    have afterLegal := allReplies_suffix (cut ▸ legal)
    have eq : en1 = {en with t := t1} := shape
    subst en1
    have hp1 : ReadbackPostIn true rows G Δ en { en with t := t1 } G :=
      ReadbackPostIn.of_levels hinv ho hls
    obtain ⟨⟨i, t⟩, _, nodeRun, h⟩ := bind_body_ok h
    have hn := Leap.Host.Transfer.term.Terms.node_src hp1.outer.store.terms.store wf
      afterLegal nodeRun
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨u, rfl, hlu⟩ : ∃ u, a = .sort u ∧ (EngineRd en).LvlReads l u := by
      cases hr with
      | sort hv hl => rw [hsv] at hv; cases hv; exact ⟨_, rfl, hl⟩
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | nat hv _ | str hv | unused hv =>
        rw [hsv] at hv; cases hv
    obtain ⟨-, -, -, hev⟩ := export_level_eval _ _ _ hex u ho.levels hinv.levels.mem hlu
    obtain ⟨hp2, hlt, hfd⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .«Sort» l1) rfl
      (fun _ hv => by cases hv) hn
    refine ⟨G, hp1.trans hp2, (fun e he => by cases he; exact hlt), fun g e he => ?_⟩
    cases he
    exact motiveQuote_sort (Found.sort hfd) (LvlEval.mono hp2.xL hev)
  case Nat i =>
    obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
    obtain ⟨a0, ha0, h⟩ := bind_lift_ok h
    obtain ⟨a1, ha1, h⟩ := bind_lift_ok h
    obtain ⟨⟨i2, t⟩, _, nodeRun, h⟩ := bind_body_ok h
    have hn := Leap.Host.Transfer.term.Terms.node_src ho.store.terms.store ho.levels.mem
      legal nodeRun
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨m, rfl, b, hb', hbv⟩ : ∃ m, a = .nat m ∧ ∃ b, en.s.nats.val[i.val]? = some b ∧ b.val = m := by
      cases hr with
      | nat hv hna => rw [hsv] at hv; cases hv; exact ⟨_, rfl, hna⟩
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | str hv | unused hv =>
        rw [hsv] at hv; cases hv
    have hi1v : i1.val = i.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_u32_usize_val i
    have ha0' := vec_index ha0
    rw [hi1v, hb'] at ha0'
    cases ha0'
    simp only [lift, alloc.sync.Arc.clone] at ha1
    cases Result.ok_injective ha1
    obtain ⟨hp, hlt, hfd⟩ := ReadbackPostIn.node hinv ho (n := .Nat a0) rfl
      (fun _ hv => by cases hv) hn
    refine ⟨G, hp, (fun e he => by cases he; exact hlt), fun g e he => ?_⟩
    cases he
    obtain ⟨old, hco, hso⟩ := hfd
    cases old with
    | Nat b2 =>
      have hb2 : b2.val = a0.val := hso
      rw [← hbv, ← hb2]
      exact motiveQuote_nat hco
    | _ => simp [NodeSame] at hso
  case Str e =>
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨s, hs⟩ := hinv.extra.valsStr v e hsv
    obtain rfl : a = .str e := by
      cases hr with
      | str hv => rw [hsv] at hv; cases hv; rfl
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | unused hv =>
        rw [hsv] at hv; cases hv
    refine ⟨G, ReadbackPostIn.refl hinv ho, fun e' he => ?_, fun g e' he => ?_⟩
    · cases he
      exact termCell_some_lt ho.store.terms.store.packed hs
    · cases he
      exact motiveQuote_str
  case Unused =>
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨⟨f, en1⟩, hfail, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨_, _, rfl⟩ := fail_str_engine_eq hfail
    exact ⟨G, ReadbackPostIn.of_engine ho (EnginePost.of_failure hinv),
      (fun _ he => by cases he), fun _ _ he => by cases he⟩
  all_goals
    have hshape := reads_shape_of_slot hr hsv (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    dsimp only at h
    refine workerQuoteSound_binder ih legal flat hinv ho hr hb ha hsv hshape h ?_
    unfold VerifierHoldsImpl.quoteBinderBody
    rfl

/-- Legal Twin execution of `nbe.Engine.quote` establishes `ReadbackPostIn`, term bound,
and `MotiveQuote` on `.Ok`. -/
theorem workerQuote_soundP {o : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {G : Ghost} {Δ : Ctx} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail} {q rest : Cursor pureSignature}
    (flat : LevelMapBaseOK en.t) (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (hr : ReadsVal (EngineRd en) v a) (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Twin.Body.Kernel.nbe.Engine.quote en v).entry q = .ok ((r, en'), rest)) :
    ∃ G', ReadbackPostIn true rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuote g en' G' Δ en.d.val a e := by
  rw [Twin.Body.Kernel.nbe.Engine.quote.eq_body] at run
  have post := Body.mutual_spec (spec := quoteSoundMemberSpec o rows) quoteMembers
    (fun
      | ⟨0, _⟩, x => workerQuoteSound_member0 x
      | ⟨1, _⟩, x => workerQuoteSound_member1 x
      | ⟨2, _⟩, x => workerQuoteSound_member2 x
      | ⟨3, _⟩, x => workerQuoteSound_member3 x
      | ⟨n + 4, h⟩, _ => absurd h (by omega))
    0 (en, v) q (r, en') rest run
  exact post.2 legal flat inv (outer.toIn true) hr hb ha (Knot.point_self _ _)

/-! ### 3. Twin `eval_term`, `types_agree`, `reduce`, `infer`, `defeq` soundness -/

/-- Accepting Twin run of `nbe.Engine.eval_term` produces a valid root-environment evaluation
with `Replays`. -/
theorem eval_term_okP (W : Layered.Nbe.World) {o : Option InputId} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {e : U32} {v : nbe.V} {q rest : Cursor pureSignature}
    (hinv : Inv W G Δ en) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.nbe.Engine.eval_term en e).eval
      (Twin.Body.Kernel.nbe.Engine.eval_term en e).entry q = .ok ((.Ok v, en'), rest)) :
    ∃ G' a, EnginePost W G Δ en en' G' ∧ ReadsVal (EngineRd en') v a ∧ (∀ k, a.Below k) ∧
      (G'.handles.val v).Allows Δ ∧ Replays W G'.locals Δ (.eval CEnv.empty e a) := by
  rw [Twin.Body.Kernel.nbe.Engine.eval_term.eq_body] at h
  obtain ⟨⟨r0, en1⟩, after, hev, h⟩ := body_bind_ok h
  have hroot : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [hinv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, hp1, hout⟩ := Knot.engine_eval_soundP W o q legal hinv hroot CEnv.Below.root hrootA (bodyAt_of hev)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body] at h
  obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP h
  obtain ⟨a, har, hsc, hus, hevd⟩ := hout
  have heA : (evalOrigin W Δ G1.handles nbe.ROOT e).Allows Δ :=
    evalOrigin_allows_of_env (by rw [hp1.ghost.envOrigin hroot]; exact hrootA)
  exact ⟨G1, a, hp1, har, fun k => hsc k CEnv.Below.root, hus Δ heA, Evidence.replays hevd heA⟩

/-- Accepting (`true`) Twin run of `nbe.Engine.types_agree` establishes `ConvReplays`. -/
theorem types_agree_trueP (W : Layered.Nbe.World) {o : Option InputId} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal} {q rest : Cursor pureSignature}
    (hinv : Inv W G Δ en) (hx : ReadsVal (EngineRd en) x ax) (hy : ReadsVal (EngineRd en) y ay)
    (hbx : ax.Below en.d.val) (hby : ay.Below en.d.val)
    (hax : (G.handles.val x).Allows Δ) (hay : (G.handles.val y).Allows Δ)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.nbe.Engine.types_agree en x y).eval
      (Twin.Body.Kernel.nbe.Engine.types_agree en x y).entry q = .ok ((.Ok true, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvReplays W G'.locals Δ ax ay := by
  rw [Twin.Body.Kernel.nbe.Engine.types_agree.eq_body] at h
  obtain ⟨⟨r0, en1⟩, after, hcv, h⟩ := body_bind_ok h
  obtain ⟨G1, hp1, hout⟩ := Knot.engine_conv_entry_soundP W o q legal hinv hx hy hbx hby hax hay (bodyAt_of hcv)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1581052555.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body] at h
  obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP h
  exact ⟨G1, hp1, ConversionEvidence.replays (hout rfl) (LocalOrigin.join_allows hax hay)⟩

/-- Accepting Twin run of `check.Checker.reduce` establishes `QuotePost`, term bound, and `ReduceMotive`. -/
theorem reduce_soundP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32} {q rest : Cursor pureSignature}
    (flat : LevelMapBaseOK ck.en.t) (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.check.Checker.reduce ck e).eval
      (Twin.Body.Kernel.check.Checker.reduce ck e).entry q = .ok ((.Ok w, ck'), rest)) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck'.en.locals = ck.en.locals ∧ ck' = { ck with en := ck'.en } ∧
      w.val < termLen ck'.en.t.scope ∧ ∀ g, ReduceMotive g ck'.en G' Δ ck.en.d.val e w := by
  rw [Twin.Body.Kernel.check.Checker.reduce.eq_body] at h
  obtain ⟨b, mid0, iwRun, h⟩ := body_bind_ok h
  obtain ⟨_, cut0⟩ := body_prefix _ _ iwRun
  have legal0 := allReplies_suffix (cut0 ▸ legal)
  by_cases hb : b = true
  · replace h := (body_dite_pos hb).symm.trans h
    obtain ⟨fin, _⟩ := body_lift_ok h
    obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    cases hr
    refine ⟨G, QuotePost.refl hinv ho, rfl, rfl, he,
      fun g W T Δ' L _ _ _ _ _ _ _ k n Γ ρ Ξ φ sub hfr _ _ e' hd hp _ => ?_⟩
    obtain ⟨hΓ, hctx, hsub, -⟩ := hfr
    exact readsBack_of_eq hΓ hctx hsub hd hp (fun _ h => h)
  · replace h := (body_dite_neg hb).symm.trans h
    obtain ⟨⟨r0, en1⟩, mid1, hev, h⟩ := body_bind_ok h
    obtain ⟨_, cut1⟩ := body_prefix _ _ hev
    have legal1 := allReplies_suffix (cut1 ▸ legal0)
    cases r0 with
    | Err _ =>
      obtain ⟨fin, _⟩ := body_lift_ok h
      cases (Prod.mk.inj (Result.ok_injective fin)).1
    | Ok val =>
      obtain ⟨G1, a, hp1, hr1, hb1, ha1, hre⟩ := eval_term_okP (engineWorld ck.en) hinv legal0 hev
      have hq1 := ReadbackPostIn.of_engine (ho.toIn true) hp1
      obtain ⟨⟨r1, en2⟩, mid2, hwh, h⟩ := body_bind_ok h
      obtain ⟨_, cut2⟩ := body_prefix _ _ hwh
      have legal2 := allReplies_suffix (cut2 ▸ legal1)
      cases r1 with
      | Err _ =>
        obtain ⟨fin, _⟩ := body_lift_ok h
        cases (Prod.mk.inj (Result.ok_injective fin)).1
      | Ok val1 =>
        rw [Twin.Body.Kernel.nbe.Engine.weak_head.eq_body] at hwh
        obtain ⟨⟨r2, en2'⟩, after2, hw2, hv2⟩ := body_bind_ok hwh
        obtain ⟨G2, hp2, hout2⟩ := Knot.engine_whnf_soundP (engineWorld en1) o mid1 legal1
          hq1.inv hr1 (hb1 _) ha1 (bodyAt_of hw2)
        rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body] at hv2
        obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP hv2
        have hq2 := ReadbackPostIn.of_engine hq1.outer hp2
        obtain ⟨⟨r3, en3⟩, mid3, hrb, h⟩ := body_bind_ok h
        obtain ⟨fin, _⟩ := body_lift_ok h
        obtain ⟨hr3, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        rw [Twin.Body.Kernel.nbe.Engine.read_back.eq_body] at hrb
        obtain ⟨⟨r4, en4⟩, after3, hq, hv3⟩ := body_bind_ok hrb
        rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body] at hv3
        cases hr3
        obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP hv3
        obtain ⟨bv, hbr, hbsc, hbus, hwev⟩ := hout2
        have hq12 := hq1.trans hq2
        obtain ⟨G3, hq3, hout3, hm3⟩ := workerQuote_soundP
          (flat.of_mapKeep (hq12.map arcGetMutLaw)) hq2.inv hq2.outer.toOuter hbr
          (by rw [hp2.sameD]; exact hbsc _ (hb1 _)) (hbus Δ ha1) legal2 hq
        refine ⟨G3, (hq12.trans hq3).toQuotePost, hq3.sameLocals.trans (hp2.sameLocalsVec.trans hp1.sameLocalsVec),
          rfl, hout3 _ rfl,
          fun g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr hEnv hav e' hd hp hty => ?_⟩
        obtain ⟨hX2, hT2⟩ := hq3.later hX hT
        obtain ⟨hX1, hT1⟩ := hq2.later hX2 hT2
        obtain ⟨hX0, -⟩ := hq1.later hX1 hT1
        have hfr0 := hfr
        obtain ⟨hΓ, hctx, hsub, hfa, hloc, hrig, -⟩ := hfr
        have hME : MotiveEval W g Δ' CEnv.empty e a :=
          derives_sound hL.knownMatch ((hre.mono hX0 hT1) Δ' hO)
        have hLE : WorldAgreesC W g (Form.inputNames W Δ' (.eval CEnv.empty e a)) L :=
          hL.of_sub fun c hc => by
            rcases hc with hc | hc | hc
            · exact .inr hc
            · exact (CEnvNames.empty_cells hc).elim
            · exact .inl hc
        obtain ⟨T0, hT0⟩ := hty
        obtain ⟨-, A, hRepA, hEqA⟩ := hME.2 L hLE ck.en.d.val Γ ρ L.ps L.hnodup k Ξ φ Level.param sub e'
          hΓ hrig hloc (CEnv.Below.mk (fun _ h => by cases h)) hfa.1 (cenvRepOn_empty_of_avoids hEnv hav) hd hp
          ⟨T0, by simpa using hT0⟩
        have hEqA' : ∀ T', L.E[Γ] ⊢ e'.subst sub : T' → L.E[Γ] ⊢ e'.subst sub ≡ A : T' :=
          fun T' h => by simpa using hEqA T' (by simpa using h)
        have hMW : MotiveWhnf W g Δ' a bv := derives_sound hL.knownMatch (Evidence.derives_at hwev hX1 hT2 hO ha1)
        have hfootA : ∀ c, CValNames W.node a c →
            CFootprint W g (fun c => CTermNames W.node e c ∨ CCtxNames W.node Δ' c) c :=
          fun c hc => (hME.1 c hc).of_sub fun c' hc' => by
            rcases hc' with hc' | hc' | hc'
            · exact .inr hc'
            · exact (CEnvNames.empty_cells hc').elim
            · exact .inl hc'
        have hLW : WorldAgreesC W g (Form.inputNames W Δ' (.whnf a bv)) L :=
          hL.mono fun c hc => by
            rcases hc with hc | hc
            · exact .ofKey (.inr hc)
            · exact hfootA c hc
        obtain ⟨-, B, hRepB, hEqB⟩ := hMW.2 L hLW ck.en.d.val Γ ρ A hΓ hrig hloc (hb1 _) hRepA
          ⟨_, (hEqA' _ hT0).right⟩
        have hLq : WorldAgreesC W g (fun c => CValNames W.node bv c ∨ CCtxNames W.node Δ' c) L :=
          hL.mono fun c hc => by
            rcases hc with hc | hc
            · exact (hMW.1 c hc).mono fun c' hc' => by
                rcases hc' with hc' | hc'
                · exact .ofKey (.inr hc')
                · exact hfootA c' hc'
            · exact .ofKey (.inr hc)
        have hRB := hm3 g w rfl W T Δ' L hX hT hO hLq hps hu hlev Γ ρ Ξ φ sub
          (by rw [hp2.sameD, hp1.sameD]; exact hfr0) B hRepB ⟨_, (hEqB _ (hEqA' _ hT0).right).right⟩
        exact readsBack_trans hRB fun T' h => (hEqA' T' h).trans (hEqB T' (hEqA' T' h).right)

/-- Accepting Twin run of `check.Checker.infer` with full checking establishes `QuotePost`,
term bound, `InferMotive`, and `Avoids` for every de Bruijn index. -/
theorem infer_soundP {o : Option InputId} {rows : U32 → Option env.Decl}
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32} {q rest : Cursor pureSignature}
    (flat : LevelMapBaseOK ck.en.t) (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hus : Δ.unsafe_ = false)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.check.Checker.infer ck e true).eval
      (Twin.Body.Kernel.check.Checker.infer ck e true).entry q = .ok ((.Ok w, ck'), rest)) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck'.en.locals = ck.en.locals ∧ ck' = { ck with en := ck'.en } ∧
      w.val < termLen ck'.en.t.scope ∧ (∀ i, Avoids (engineWorld ck.en) e i) ∧
      ∀ g, InferMotive g ck'.en G' Δ ck.en.d.val e w := by
  rw [Twin.Body.Kernel.check.Checker.infer.eq_body] at h
  obtain ⟨⟨r0, en1⟩, mid1, hit, h⟩ := body_bind_ok h
  obtain ⟨_, cut1⟩ := body_prefix _ _ hit
  have legal1 := allReplies_suffix (cut1 ▸ legal)
  cases r0 with
  | Err _ =>
    obtain ⟨fin, _⟩ := body_lift_ok h
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  | Ok val =>
    rw [Twin.Body.Kernel.nbe.Engine.infer_term.eq_body] at hit
    obtain ⟨⟨ri, eni⟩, after1, hinf, hv1⟩ := body_bind_ok hit
    have hroot : EnvRep (EngineRd ck.en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
    have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [hinv.cache.substRootsOrigin.1]; trivial
    obtain ⟨G1, hp1, hinfOut⟩ := Knot.engine_infer_soundP (engineWorld ck.en) o q legal
      hinv hroot CEnv.Below.root hrootA (bodyAt_of hinf)
    rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body] at hv1
    obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP hv1
    obtain ⟨τ, hvR, hvSc, hvUs, hvEv⟩ := hinfOut
    have hvEv' : ScopedEvidence (engineWorld ck.en) G1 (evalOrigin (engineWorld ck.en) Δ G.handles nbe.ROOT e)
        Δ.scope (.infer .full CEnv.empty e τ) := hvEv
    have heA : (evalOrigin (engineWorld ck.en) Δ G.handles nbe.ROOT e).Allows Δ := evalOrigin_allows_of_env hrootA
    have hR : Replays (engineWorld ck.en) G1.locals Δ (.infer .full CEnv.empty e τ) :=
      Replays.of_frames (fun Δ' hf => ScopedEvidence.oreplay hp1.inv.frame.scopeEntry hvEv' (.refl _)
        (fun _ _ _ h => h) Δ' hf) heA
    have havoids : ∀ i, Avoids (engineWorld ck.en) e i := by
      let Δ1 : Ctx := { Δ with locals := G1.locals Δ.context }
      have frame : ScopeFrame G1.locals Δ Δ1 := ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
      have derived : Derives (engineWorld ck.en) Δ1 (.infer .full CEnv.empty e τ) :=
        ScopedEvidence.replay hp1.inv.frame.scopeEntry hvEv' heA Δ1 frame
      exact fun i => avoids_of_infer_full derived i (by simp [CEnv.empty, CEnv.cell, CEnv.cells])
    have hq1 := ReadbackPostIn.of_engine (ho.toIn true) hp1
    obtain ⟨⟨r1, en2⟩, mid2, hrb, h⟩ := body_bind_ok h
    obtain ⟨fin, _⟩ := body_lift_ok h
    obtain ⟨hr1, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    rw [Twin.Body.Kernel.nbe.Engine.read_back.eq_body] at hrb
    obtain ⟨⟨r2, en3⟩, after2, hq, hv2⟩ := body_bind_ok hrb
    rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body] at hv2
    cases hr1
    obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP hv2
    obtain ⟨G3, hq3, hout3, hm3⟩ := workerQuote_soundP
      (flat.of_mapKeep (hq1.map arcGetMutLaw)) hq1.inv hq1.outer.toOuter hvR
      (by rw [hp1.sameD]; exact hvSc _ CEnv.Below.root) (hvUs Δ heA) legal1 hq
    refine ⟨G3, (hq1.trans hq3).toQuotePost, hq3.sameLocals.trans hp1.sameLocalsVec, rfl, hout3 _ rfl, havoids,
      fun g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr hlocOK hEnv hav => ?_⟩
    obtain ⟨hX1, hT1⟩ := hq3.later hX hT
    obtain ⟨hX0, -⟩ := hq1.later hX1 hT1
    have hfr0 := hfr
    obtain ⟨hΓ, hctx, hsub, hfa, -, hrig, -⟩ := hfr
    have hMI : MotiveInferFull W g Δ' CEnv.empty e τ :=
      derives_sound hL.knownMatch ((hR.mono hX0 hT1) Δ' hO)
    have hLI : WorldAgreesC W g (Form.inputNames W Δ' (.infer .full CEnv.empty e τ)) L :=
      hL.of_sub fun c hc => by
        rcases hc with hc | hc | hc
        · exact .inr hc
        · exact (CEnvNames.empty_cells hc).elim
        · exact .inl hc
    obtain ⟨-, e', T', hd, hp, hRepT, hty, halt⟩ := hMI.2 (hO.2.2.2.1.trans hus) L hLI (hps.trans hO.2.1.symm) hu
      ck.en.d.val Γ ρ Ξ φ sub hΓ hctx hsub hrig hlocOK (CEnv.Below.mk (fun _ h => by cases h)) rfl hfa
      (cenvRepOn_empty_of_avoids hEnv hav)
    have hLq : WorldAgreesC W g (fun c => CValNames W.node τ c ∨ CCtxNames W.node Δ' c) L :=
      hL.mono fun c hc => by
        rcases hc with hc | hc
        · exact (hMI.1.1 c hc).of_sub fun c' hc' => by
            rcases hc' with hc' | hc' | hc'
            · exact .inr hc'
            · exact (CEnvNames.empty_cells hc').elim
            · exact .inl hc'
        · exact .ofKey (.inr hc)
    obtain ⟨u, hTs⟩ := hty.regular
    exact ⟨e', T', hd, hp, hty, halt, hm3 g w rfl W T Δ' L hX hT hO hLq hps hu hlev Γ ρ Ξ φ sub
      (by rw [hp1.sameD]; exact hfr0) T' hRepT ⟨_, hTs⟩⟩

/-- Accepting (`true`) Twin run of `check.Checker.defeq` evaluates both terms and converts their values. -/
theorem checker_defeq_trueP (W : Layered.Nbe.World) {o : Option InputId} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {a b : U32} {q rest : Cursor pureSignature}
    (hinv : Inv W G Δ ck.en) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Twin.Body.Kernel.check.Checker.defeq ck a b).entry q = .ok ((.Ok true, ck'), rest)) :
    ∃ G' va vb, EnginePost W G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      Replays W G'.locals Δ (.eval CEnv.empty a va) ∧ Replays W G'.locals Δ (.eval CEnv.empty b vb) ∧
      ConvReplays W G'.locals Δ va vb := by
  rw [Twin.Body.Kernel.check.Checker.defeq.eq_body] at h
  obtain ⟨⟨r0, en1⟩, mid1, h0, h⟩ := body_bind_ok h
  obtain ⟨_, cut1⟩ := body_prefix _ _ h0
  have legal1 := allReplies_suffix (cut1 ▸ legal)
  cases r0 with
  | Err _ =>
    obtain ⟨fin, _⟩ := body_lift_ok h
    cases (Prod.mk.inj (Result.ok_injective fin)).1
  | Ok va =>
    obtain ⟨G1, a1, hp1, hr1, hb1, ha1, hev1⟩ := eval_term_okP W hinv legal h0
    obtain ⟨⟨r1, en2⟩, mid2, h1, h⟩ := body_bind_ok h
    obtain ⟨_, cut2⟩ := body_prefix _ _ h1
    have legal2 := allReplies_suffix (cut2 ▸ legal1)
    cases r1 with
    | Err _ =>
      obtain ⟨fin, _⟩ := body_lift_ok h
      cases (Prod.mk.inj (Result.ok_injective fin)).1
    | Ok vb =>
      obtain ⟨G2, b2, hp2, hr2, hb2, ha2, hev2⟩ := eval_term_okP W hp1.inv legal1 h1
      obtain ⟨⟨r2, en3⟩, mid3, h2, h⟩ := body_bind_ok h
      obtain ⟨fin, _⟩ := body_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      obtain ⟨G3, hp3, hconv⟩ := types_agree_trueP W hp2.inv (hr1.mono hp2.ext) hr2 (hb1 _) (hb2 _)
        (by rw [hp2.ghost.valOrigin hr1]; exact ha1) ha2 legal2 h2
      have hp23 := hp2.trans hp3
      exact ⟨G3, a1, b2, (hp1.trans hp2).trans hp3, rfl,
        hev1.mono (WorldExtends.refl _) hp23.ghost.locals, hev2.mono (WorldExtends.refl _) hp3.ghost.locals,
        hconv⟩

end Layered.Stateful
