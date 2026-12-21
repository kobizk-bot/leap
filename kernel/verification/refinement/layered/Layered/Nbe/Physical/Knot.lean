import Layered.Nbe.Physical.KnotSteps1
import Layered.Nbe.Physical.KnotSteps2
import Layered.Nbe.Physical.KnotSteps3
import LeapRefinement.Host.Twin.Bodies.L015_1
import LeapRefinement.Host.Twin.Bodies.L016_2

/-!
# Evaluator Mutual Fixed-Point Soundness on Pure Twin Bodies (`Knot`)

Assembles all 149 member step obligations into `Body.mutual_spec`
(`evaluator_knot`), proving `evaluator_twin_spec` for every member of the 149-function
evaluator mutual block on any legal pure-host cursor `q`, together with direct specializations
to the generated `Twin.Body.Kernel.nbe.Engine` entry points.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical.Knot

open Leap.Host.Twin.Body.Kernel.nbe

open Layered.Nbe.Physical

/-- Combined one-step obligation over all 149 members of the evaluator mutual block. -/
theorem evaluator_knot_step (W : World) (o : Option InputId) :
    ∀ i x, MBodySpec (memberSpec W pureClosures o) (memberSpec W pureClosures o i x) (members i x) := by
  knot_dispatch step W o

/-- **Headline M5 (A) evaluator pure-run knot:** every member of the 149-function evaluator
mutual block satisfies its `memberSpec` (prefix consumption + `CoreContract` postcondition
on any legal pure-host cursor). -/
theorem evaluator_twin_spec (W : World) (o : Option InputId) (i : Fin 149) (x : In i) :
    CoreSpec (memberSpec W pureClosures o i x)
      ((Body.mutual members i x).eval (Body.mutual members i x).entry) :=
  evaluator_knot (evaluator_knot_step W o) i x

/-! ### Direct Specializations to the Twin `Kernel.nbe.Engine` Entry Points -/

theorem engine_eval_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    EvalFnSpec W (fun en env1 e => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e) q) :=
  of_post.Engine_eval (fun x w mid h => (evaluator_twin_spec W o Engine.eval.index x q w mid h).2 hq)

theorem engine_whnf_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    WhnfSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v) q) :=
  of_post.Engine_whnf (fun x w mid h => (evaluator_twin_spec W o Engine.whnf.index x q w mid h).2 hq)

theorem engine_scoped_whnf_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    NeutralWhnfSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf en v) q) :=
  of_post.reduction_Engine_scoped_whnf (fun x w mid h => (evaluator_twin_spec W o reduction.Engine.scoped_whnf.index x q w mid h).2 hq)

theorem engine_infer_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    InferSpec W (fun en env1 e c => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer en env1 e c) q) :=
  of_post.Engine_infer (fun x w mid h => (evaluator_twin_spec W o Engine.infer.index x q w mid h).2 hq)


theorem engine_conv_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ConvTypesSpec W (fun en x y => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv en x y) q) :=
  of_post.Engine_conv (fun x w mid h => (evaluator_twin_spec W o Engine.conv.index x q w mid h).2 hq)

theorem engine_conv_types_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ConvTypesSpec W (fun en x y => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types en x y) q) :=
  of_post.Engine_conv_types (fun x w mid h => (evaluator_twin_spec W o Engine.conv_types.index x q w mid h).2 hq)

theorem engine_step_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    StepSpec W (fun en v all => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.step en v all) q) :=
  of_post.Engine_step (fun x w mid h => (evaluator_twin_spec W o Engine.step.index x q w mid h).2 hq)

theorem engine_static_proof_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    StaticProofSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.static_proof en v) q) :=
  of_post.Engine_static_proof (fun x w mid h => (evaluator_twin_spec W o Engine.static_proof.index x q w mid h).2 hq)

theorem engine_infer_for_conv_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    InferForConvSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_for_conv en v) q) :=
  of_post.Engine_infer_for_conv (fun x w mid h => (evaluator_twin_spec W o Engine.infer_for_conv.index x q w mid h).2 hq)

private def KnotConvEntryPost (W : World) (G : Ghost) (Δ : Ctx) (en' : nbe.Engine) (x y : nbe.V)
    (ax ay : CVal) (r : core.result.Result Bool nbe.Fail) (G' : Ghost) : Prop :=
  match r with
  | .Err f => FailureIn W G' Δ en' f
  | .Ok b =>
    b = true → ConversionEvidence W G'.locals ((G.handles.val x).join (G.handles.val y)) ax ay

private theorem conv_entry_after_spP {W : World} {o : Option InputId}
    {I : Type} {In Out : I → Type} {cc : ∀ i : I, In i → Core pureSignature (Out i)}
    {G G6 : Ghost} {Δ : Ctx} {self e6 en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail} {qC2 rest : Cursor pureSignature}
    (hqC2 : AllReplies (LegalReply pureClosures o) qC2)
    (hp6 : EnginePost W G Δ self e6 G6)
    (hxR : ReadsVal (EngineRd self) x ax) (hyR : ReadsVal (EngineRd self) y ay)
    (haxB : ax.Below self.d.val) (hayB : ay.Below self.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (run :
      let m : MBody pureSignature I In Out ((core.result.Result Bool nbe.Fail) × nbe.Engine) :=
        (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.static_proof e6 x)).bind fun a =>
          core.result.Result.casesOn a.1
            (fun val1 =>
              (MBody.lift (core.cmp.PartialEq.ne.trait_default
                (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqBool)
                val1 (some false))).bind fun b6 =>
                if _ : b6 = true then
                  (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_for_conv a.2 x)).bind fun a1 =>
                    core.result.Result.casesOn a1.1
                      (fun _ => MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv a1.2 x y))
                      (fun e1 => MBody.lift (ok (core.result.Result.Err e1, a1.2)))
                else MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv a.2 x y))
            (fun e1 => MBody.lift (ok (core.result.Result.Err e1, a.2)))
      m.evalWith cc m.entry qC2 = ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ self en' G' ∧
      KnotConvEntryPost W G Δ en' x y ax ay r G' := by
  have finishConv : ∀ {GCur eCur qCur} (hqCur : AllReplies (LegalReply pureClosures o) qCur)
      (hpCur : EnginePost W G Δ self eCur GCur),
      (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv eCur x y)).evalWith cc
        (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv eCur x y)).entry qCur =
          ok ((r, en'), rest) →
      ∃ G', EnginePost W G Δ self en' G' ∧
        KnotConvEntryPost W G Δ en' x y ax ay r G' := by
    intro GCur eCur qCur hqCur hpCur hcv
    have hcv' := MBody.evalWith_ofBody_ok hcv
    have hGx := hpCur.ghost.valOrigin hxR
    have hGy := hpCur.ghost.valOrigin hyR
    obtain ⟨G', hp', hP⟩ := engine_conv_soundP W o qCur hqCur hpCur.inv
      (hxR.mono hpCur.ext) (hyR.mono hpCur.ext)
      (hpCur.sameD.symm ▸ haxB) (hpCur.sameD.symm ▸ hayB)
      (hGx.symm ▸ hxA) (hGy.symm ▸ hyA) (bodyAt_of hcv')
    refine ⟨G', hpCur.trans hp', ?_⟩
    cases r with
    | Err _ => exact hP
    | Ok b => rw [hGx, hGy] at hP; exact hP
  obtain ⟨⟨r3, e7⟩, qSp, hspB, run⟩ := bind_body_ok run
  have hqSp : AllReplies (LegalReply pureClosures o) qSp := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hspB; exact allReplies_suffix hqC2
  obtain ⟨G7, hp67, hspFail⟩ := engine_static_proof_soundP W o qC2 hqC2 hp6.inv (bodyAt_of hspB)
  have hp7 := hp6.trans hp67
  cases r3 with
  | Err f =>
    obtain ⟨run', _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run')
    exact ⟨G7, hp7, hspFail f rfl⟩
  | Ok _ =>
    obtain ⟨b6, _, run⟩ := bind_lift_ok run
    cases b6 with
    | false => exact finishConv hqSp hp7 ((evalWith_dite_neg (by decide)).symm.trans run)
    | true =>
      replace run := (evalWith_dite_pos rfl).symm.trans run
      have hG7x : G7.handles.val x = G.handles.val x := hp7.ghost.valOrigin hxR
      obtain ⟨⟨r4, e8⟩, qIfc, hifcB, run⟩ := bind_body_ok run
      have hqIfc : AllReplies (LegalReply pureClosures o) qIfc := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hifcB; exact allReplies_suffix hqSp
      obtain ⟨G8, hp78, hifcP⟩ := engine_infer_for_conv_soundP W o qSp hqSp hp7.inv
        (hxR.mono hp7.ext) (hp7.sameD.symm ▸ haxB) (hG7x.symm ▸ hxA) (bodyAt_of hifcB)
      have hp8 := hp7.trans hp78
      cases r4 with
      | Err f =>
        obtain ⟨run', _⟩ := MBody.evalWith_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run')
        exact ⟨G8, hp8, hifcP⟩
      | Ok _ => exact finishConv hqIfc hp8 run

private theorem conv_entry_loop_specP (W : World) (o : Option InputId)
    (self : nbe.Engine) (x y : nbe.V) (e : env.Environment) (c : synthetic.Context) :
    CoreSpec
      (fun q res mid =>
        (∃ u, q = u ++ mid) ∧
        (AllReplies (LegalReply pureClosures o) q →
          ∀ {G Δ} {ax ay : CVal},
            Inv W G Δ self → ReadsVal (EngineRd self) x ax → ReadsVal (EngineRd self) y ay →
            ax.Below self.d.val → ay.Below self.d.val →
            (G.handles.val x).Allows Δ → (G.handles.val y).Allows Δ →
            ∃ G', EnginePost W G Δ self res.2 G' ∧
              KnotConvEntryPost W G Δ res.2 x y ax ay res.1 G'))
      ((Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_entry_loop self x y e c).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_entry_loop self x y e c).entry) := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_entry_loop
  let spec : Unit → (nbe.Engine × nbe.V × nbe.V × env.Environment × synthetic.Context) →
      Cursor pureSignature → ((core.result.Result Bool nbe.Fail) × nbe.Engine) → Cursor pureSignature → Prop :=
    fun _ p q res mid =>
      (∃ u, q = u ++ mid) ∧
      (AllReplies (LegalReply pureClosures o) q →
        ∀ {G Δ} {ax ay : CVal},
          Inv W G Δ p.1 → ReadsVal (EngineRd p.1) p.2.1 ax → ReadsVal (EngineRd p.1) p.2.2.1 ay →
          ax.Below p.1.d.val → ay.Below p.1.d.val →
          (G.handles.val p.2.1).Allows Δ → (G.handles.val p.2.2.1).Allows Δ →
          ∃ G', EnginePost W G Δ p.1 res.2 G' ∧
            KnotConvEntryPost W G Δ res.2 p.2.1 p.2.2.1 ax ay res.1 G')
  change CoreSpec (spec () (self, x, y, e, c)) _
  refine Body.mutual_spec (spec := spec) _ ?_ () (self, x, y, e, c)
  intro _ ⟨self, x, y, e, c⟩ cc hcc q ⟨r, en'⟩ rest run
  have hpre : ∀ i a q w mid, cc i a q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i a q w mid h => (hcc i a q w mid h).1
  refine ⟨member_prefix hpre _ _ run, fun hq G Δ ax ay hinv hxR hyR haxB hayB hxA hyA => ?_⟩
  obtain ⟨bEq, hbEq, run⟩ := bind_lift_ok run
  cases bEq with
  | true =>
    obtain ⟨run', _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run')
    have hxy : x = y := of_decide_eq_true (Result.ok_injective hbEq)
    subst hxy
    have haEq : ax = ay := Reads.functional hxR hyR
    subst haEq
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl .convRefl⟩
  | false =>
    obtain ⟨⟨rSc, e1⟩, qSc, hscB, run⟩ := bind_body_ok run
    have hqSc : AllReplies (LegalReply pureClosures o) qSc := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hscB; exact allReplies_suffix hq
    have hsc := KnotSrc.same_closure_src hinv hq hscB
    obtain ⟨hpSc, hsameSc, herrSc, hscSound⟩ := Inv.of_same_closure hinv hxR hyR hsc
    cases rSc with
    | Err f =>
      obtain ⟨run', _⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run')
      exact ⟨G, hpSc, herrSc f rfl⟩
    | Ok bSc =>
      have he1Eq : e1 = self := hsameSc bSc rfl
      subst e1
      cases bSc with
      | true =>
        obtain ⟨run', _⟩ := MBody.evalWith_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run')
        exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl (.convCong (.congClosure (hscSound rfl)))⟩
      | false =>
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨b1, _, run⟩ := bind_lift_ok run
        obtain ⟨s, qS, hs, run⟩ := MBody.evalWith_bind_ok run
        have hqS : AllReplies (LegalReply pureClosures o) qS := by
          obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs; exact allReplies_suffix hqSc
        have hsSpec :
            (∀ e2, s = .inl e2 → ∃ G2, EnginePost W G Δ self e2 G2) ∧
            (∀ e2 x2 y2 e' c', s = .inr (.inl (e2, x2, y2, e', c')) →
              ∃ G2 ax2, EnginePost W G Δ self e2 G2 ∧
                y2 = y ∧ ReadsVal (EngineRd e2) x2 ax2 ∧ ax2.Below e2.d.val ∧
                UsableBy (G.handles.val x) (G2.handles.val x2) ∧
                Evidence W G2.locals (G.handles.val x) (.step ax ax2)) ∧
            (∀ r' e2, s = .inr (.inr (r', e2)) →
              ∃ G2, EnginePost W G Δ self e2 G2 ∧
                match r' with
                | .Err f => FailureIn W G2 Δ e2 f
                | .Ok _ => False) := by
          clear run
          cases b1 with
          | false =>
            obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
            cases Result.ok_injective hs'
            exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩),
              (fun _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
          | true =>
            obtain ⟨_, _, hs⟩ := bind_lift_ok hs
            obtain ⟨b2, _, hs⟩ := bind_lift_ok hs
            cases b2 with
            | false =>
              obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
              cases Result.ok_injective hs'
              exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩),
                (fun _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
            | true =>
              obtain ⟨⟨r1, e2⟩, _, hstB, hs⟩ := bind_body_ok hs
              obtain ⟨G2, hp2, hstP⟩ := engine_step_soundP W o qSc hqSc hinv hxR haxB hxA (bodyAt_of hstB)
              obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
              cases r1 with
              | Err f =>
                cases Result.ok_injective hs'
                exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ _ hc => by cases hc),
                  (fun _ _ hc => by cases hc; exact ⟨G2, hp2, hstP⟩)⟩
              | Ok opt =>
                cases opt with
                | none =>
                  cases Result.ok_injective hs'
                  exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩),
                    (fun _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
                | some x2 =>
                  cases Result.ok_injective hs'
                  obtain ⟨ax2, hx2R, hax2Sc, hx2Us, hx2Ev⟩ := hstP
                  refine ⟨(fun _ hc => by cases hc), ?_, (fun _ _ hc => by cases hc)⟩
                  intro _ _ _ _ _ hc; cases hc
                  exact ⟨G2, ax2, hp2, rfl, hx2R, hp2.sameD.symm ▸ hax2Sc self.d.val haxB, hx2Us, hx2Ev⟩
        cases s with
        | inr s1 =>
          cases s1 with
          | inr p =>
            rcases p with ⟨r', e2⟩
            obtain ⟨run', _⟩ := MBody.evalWith_lift_ok run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run')
            obtain ⟨G2, hp2, hf2⟩ := hsSpec.2.2 r' e2 rfl
            refine ⟨G2, hp2, ?_⟩
            cases r' with
            | Err _ => exact hf2
            | Ok _ => exact False.elim hf2
          | inl t =>
            rcases t with ⟨e2, x2, y2, e', c'⟩
            obtain ⟨G2, ax2, hp2, hy2Eq, hx2R, hax2B, hx2Us, hx2Ev⟩ := hsSpec.2.1 e2 x2 y2 e' c' rfl
            subst y2
            have hG2y : G2.handles.val y = G.handles.val y := hp2.ghost.valOrigin hyR
            have hcall := MBody.evalWith_call_ok run
            obtain ⟨G', hp', hres⟩ := (hcc () (e2, x2, y, e', c') qS (r, en') rest hcall).2 hqS
              hp2.inv hx2R (hyR.mono hp2.ext) hax2B (hp2.sameD.symm ▸ hayB)
              (hx2Us Δ hxA) (hG2y.symm ▸ hyA)
            refine ⟨G', hp2.trans hp', ?_⟩
            cases r with
            | Err _ => exact hres
            | Ok b =>
              intro hb Δ' hcur hal'
              have hxA' : (G.handles.val x).Allows Δ' :=
                (LocalOrigin.join_allows_refines hxA hyA).2.1 Δ' hal'
              have hyA' : (G.handles.val y).Allows Δ' :=
                (LocalOrigin.join_allows_refines hxA hyA).2.2 Δ' hal'
              have hal2' : ((G2.handles.val x2).join (G2.handles.val y)).Allows Δ' :=
                (LocalOrigin.join_allows_refines (hx2Us Δ' hxA') (hG2y.symm ▸ hyA')).1
              have hconv := hres hb Δ' hcur hal2'
              have hs' := (Evidence.mono_locals hp'.ghost.locals hx2Ev) Δ' hcur hxA'
              rcases hconv with hc | hc
              · exact .inl (.convStepL (dir := true) hs' (fun _ => hc) (fun hf => by cases hf))
              · exact .inl (.convStepL (dir := false) hs' (fun hf => by cases hf) (fun _ => hc))
        | inl e2 =>
          obtain ⟨G2, hp2⟩ := hsSpec.1 e2 rfl
          have hG2x : G2.handles.val x = G.handles.val x := hp2.ghost.valOrigin hxR
          have hG2y : G2.handles.val y = G.handles.val y := hp2.ghost.valOrigin hyR
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨b2, _, run⟩ := bind_lift_ok run
          obtain ⟨s1, qS1, hs1, run⟩ := MBody.evalWith_bind_ok run
          have hqS1 : AllReplies (LegalReply pureClosures o) qS1 := by
            obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs1; exact allReplies_suffix hqS
          have hs1Spec :
              (∀ e3, s1 = .inl e3 → ∃ G3, EnginePost W G Δ self e3 G3) ∧
              (∀ e3 x3 y3 e' c', s1 = .inr (.inl (e3, x3, y3, e', c')) →
                ∃ G3 ay3, EnginePost W G Δ self e3 G3 ∧
                  x3 = x ∧ ReadsVal (EngineRd e3) y3 ay3 ∧ ay3.Below e3.d.val ∧
                  UsableBy (G.handles.val y) (G3.handles.val y3) ∧
                  Evidence W G3.locals (G.handles.val y) (.step ay ay3)) ∧
              (∀ r' e3, s1 = .inr (.inr (r', e3)) →
                ∃ G3, EnginePost W G Δ self e3 G3 ∧
                  match r' with
                  | .Err f => FailureIn W G3 Δ e3 f
                  | .Ok _ => False) := by
            clear run
            cases b2 with
            | false =>
              obtain ⟨hs1', _⟩ := MBody.evalWith_lift_ok hs1
              cases Result.ok_injective hs1'
              exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩),
                (fun _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
            | true =>
              obtain ⟨_, _, hs1⟩ := bind_lift_ok hs1
              obtain ⟨b3, _, hs1⟩ := bind_lift_ok hs1
              cases b3 with
              | false =>
                obtain ⟨hs1', _⟩ := MBody.evalWith_lift_ok hs1
                cases Result.ok_injective hs1'
                exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩),
                  (fun _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
              | true =>
                obtain ⟨⟨r1, e3⟩, _, hstB, hs1⟩ := bind_body_ok hs1
                obtain ⟨G3, hp3, hstP⟩ := engine_step_soundP W o qS hqS hp2.inv (hyR.mono hp2.ext)
                  (hp2.sameD.symm ▸ hayB) (hG2y.symm ▸ hyA) (bodyAt_of hstB)
                have hp23 := hp2.trans hp3
                obtain ⟨hs1', _⟩ := MBody.evalWith_lift_ok hs1
                cases r1 with
                | Err f =>
                  cases Result.ok_injective hs1'
                  exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ _ hc => by cases hc),
                    (fun _ _ hc => by cases hc; exact ⟨G3, hp23, hstP⟩)⟩
                | Ok opt =>
                  cases opt with
                  | none =>
                    cases Result.ok_injective hs1'
                    exact ⟨(fun _ hc => by cases hc; exact ⟨G3, hp23⟩),
                      (fun _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
                  | some y3 =>
                    cases Result.ok_injective hs1'
                    obtain ⟨ay3, hy3R, hay3Sc, hy3Us, hy3Ev⟩ := hstP
                    rw [hG2y] at hy3Us hy3Ev
                    refine ⟨(fun _ hc => by cases hc), ?_, (fun _ _ hc => by cases hc)⟩
                    intro _ _ _ _ _ hc; cases hc
                    exact ⟨G3, ay3, hp23, rfl, hy3R, hp23.sameD.symm ▸ hay3Sc self.d.val hayB, hy3Us, hy3Ev⟩
          cases s1 with
          | inr s2 =>
            cases s2 with
            | inr p =>
              rcases p with ⟨r', e3⟩
              obtain ⟨run', _⟩ := MBody.evalWith_lift_ok run
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run')
              obtain ⟨G3, hp3, hf3⟩ := hs1Spec.2.2 r' e3 rfl
              refine ⟨G3, hp3, ?_⟩
              cases r' with
              | Err _ => exact hf3
              | Ok _ => exact False.elim hf3
            | inl t =>
              rcases t with ⟨e3, x3, y3, e', c'⟩
              obtain ⟨G3, ay3, hp3, hx3Eq, hy3R, hay3B, hy3Us, hy3Ev⟩ := hs1Spec.2.1 e3 x3 y3 e' c' rfl
              subst x3
              have hG3x : G3.handles.val x = G.handles.val x := hp3.ghost.valOrigin hxR
              have hcall := MBody.evalWith_call_ok run
              obtain ⟨G', hp', hres⟩ := (hcc () (e3, x, y3, e', c') qS1 (r, en') rest hcall).2 hqS1
                hp3.inv (hxR.mono hp3.ext) hy3R (hp3.sameD.symm ▸ haxB) hay3B
                (hG3x.symm ▸ hxA) (hy3Us Δ hyA)
              refine ⟨G', hp3.trans hp', ?_⟩
              cases r with
              | Err _ => exact hres
              | Ok b =>
                intro hb Δ' hcur hal'
                have hxA' : (G.handles.val x).Allows Δ' :=
                  (LocalOrigin.join_allows_refines hxA hyA).2.1 Δ' hal'
                have hyA' : (G.handles.val y).Allows Δ' :=
                  (LocalOrigin.join_allows_refines hxA hyA).2.2 Δ' hal'
                have hal3' : ((G3.handles.val x).join (G3.handles.val y3)).Allows Δ' :=
                  (LocalOrigin.join_allows_refines (hG3x.symm ▸ hxA') (hy3Us Δ' hyA')).1
                have hconv := hres hb Δ' hcur hal3'
                have hs' := (Evidence.mono_locals hp'.ghost.locals hy3Ev) Δ' hcur hyA'
                rcases hconv with hc | hc
                · exact .inl (.convStepR (dir := true) hs' (fun _ => hc) (fun hf => by cases hf))
                · exact .inl (.convStepR (dir := false) hs' (fun hf => by cases hf) (fun _ => hc))
          | inl e3 =>
            obtain ⟨G3, hp3⟩ := hs1Spec.1 e3 rfl
            have finishConv : ∀ {GCur eCur qCur} (hqCur : AllReplies (LegalReply pureClosures o) qCur)
                (hpCur : EnginePost W G Δ self eCur GCur),
                (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv eCur x y)).evalWith cc
                  (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv eCur x y)).entry qCur =
                    ok ((r, en'), rest) →
                ∃ G', EnginePost W G Δ self en' G' ∧
                  KnotConvEntryPost W G Δ en' x y ax ay r G' := by
              intro GCur eCur qCur hqCur hpCur hcv
              have hcv' := MBody.evalWith_ofBody_ok hcv
              have hGx := hpCur.ghost.valOrigin hxR
              have hGy := hpCur.ghost.valOrigin hyR
              obtain ⟨G', hp', hP⟩ := engine_conv_soundP W o qCur hqCur hpCur.inv
                (hxR.mono hpCur.ext) (hyR.mono hpCur.ext)
                (hpCur.sameD.symm ▸ haxB) (hpCur.sameD.symm ▸ hayB)
                (hGx.symm ▸ hxA) (hGy.symm ▸ hyA) (bodyAt_of hcv')
              refine ⟨G', hpCur.trans hp', ?_⟩
              cases r with
              | Err _ => exact hP
              | Ok b => rw [hGx, hGy] at hP; exact hP
            obtain ⟨⟨b3, e4⟩, qSoa, hsoaB, run⟩ := bind_body_ok run
            have hqSoa : AllReplies (LegalReply pureClosures o) qSoa := by
              obtain ⟨u, rfl⟩ := body_prefix _ _ hsoaB; exact allReplies_suffix hqS1
            have hsoa := KnotSrc.same_opaque_atom_src hp3.inv hqS1 hsoaB
            have hp34 := same_opaque_atom_spec hp3.inv (hxR.mono hp3.ext) (hyR.mono hp3.ext) hsoa
            have hp4 := hp3.trans hp34
            cases b3 with
            | true => exact finishConv hqSoa hp4 run
            | false =>
              obtain ⟨⟨r1, e5⟩, qC1, hcpo1B, run⟩ := bind_body_ok run
              have hqC1 : AllReplies (LegalReply pureClosures o) qC1 := by
                obtain ⟨u, rfl⟩ := body_prefix _ _ hcpo1B; exact allReplies_suffix hqSoa
              have hcpo1 := KnotSrc.check_proj_opaque_src hp4.inv hqSoa hcpo1B
              obtain ⟨hp45, hfail1⟩ := check_proj_opaque_spec hp4.inv hcpo1
              have hp5 := hp4.trans hp45
              cases r1 with
              | Err f =>
                obtain ⟨run', _⟩ := MBody.evalWith_lift_ok run
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run')
                exact ⟨G3, hp5, hfail1 f rfl⟩
              | Ok _ =>
                obtain ⟨⟨r2, e6⟩, qC2, hcpo2B, run⟩ := bind_body_ok run
                have hqC2 : AllReplies (LegalReply pureClosures o) qC2 := by
                  obtain ⟨u, rfl⟩ := body_prefix _ _ hcpo2B; exact allReplies_suffix hqC1
                have hcpo2 := KnotSrc.check_proj_opaque_src hp5.inv hqC1 hcpo2B
                obtain ⟨hp56, hfail2⟩ := check_proj_opaque_spec hp5.inv hcpo2
                have hp6 := hp5.trans hp56
                cases r2 with
                | Err f =>
                  obtain ⟨run', _⟩ := MBody.evalWith_lift_ok run
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run')
                  exact ⟨G3, hp6, hfail2 f rfl⟩
                | Ok _ =>
                  obtain ⟨_, _, run⟩ := bind_lift_ok run
                  obtain ⟨_, _, run⟩ := bind_lift_ok run
                  obtain ⟨_, _, run⟩ := bind_lift_ok run
                  obtain ⟨_, _, run⟩ := bind_lift_ok run
                  obtain ⟨_, _, run⟩ := bind_lift_ok run
                  obtain ⟨_, _, run⟩ := bind_lift_ok run
                  obtain ⟨_, _, run⟩ := bind_lift_ok run
                  obtain ⟨cheap, _, run⟩ := bind_lift_ok run
                  cases cheap with
                  | true => exact finishConv hqC2 hp6 run
                  | false =>
                    obtain ⟨_, _, run⟩ := bind_lift_ok run
                    obtain ⟨b5, _, run⟩ := bind_lift_ok run
                    cases b5 with
                    | true => exact finishConv hqC2 hp6 run
                    | false =>
                      exact conv_entry_after_spP hqC2 hp6 hxR hyR haxB hayB hxA hyA run

theorem engine_conv_entry_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ConvTypesSpec W (fun en x y => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_entry en x y) q) := by
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  obtain ⟨rest, hrun⟩ := of_bodyAt h
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_entry at hrun
  exact (conv_entry_loop_specP W o en x y en.env en.context q (r, en') rest hrun).2 hq
    hinv hxR hyR haxB hayB hxA hyA

theorem engine_is_prop_type_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    IsPropTypeSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type en v) q) :=
  of_post.Engine_is_prop_type (fun x w mid h => (evaluator_twin_spec W o Engine.is_prop_type.index x q w mid h).2 hq)

theorem engine_sort_level_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    SortLevelSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.sort_level en v) q) :=
  of_post.Engine_sort_level (fun x w mid h => (evaluator_twin_spec W o Engine.sort_level.index x q w mid h).2 hq)

theorem engine_type_level_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    TypeLevelSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level en v) q) :=
  of_post.Engine_type_level (fun x w mid h => (evaluator_twin_spec W o Engine.type_level.index x q w mid h).2 hq)

theorem engine_value_type_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ValueTypeSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type en v) q) :=
  of_post.Engine_value_type (fun x w mid h => (evaluator_twin_spec W o Engine.value_type.index x q w mid h).2 hq)

theorem engine_checked_type_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    CheckedTypeSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type en v) q) :=
  of_post.Engine_checked_type (fun x w mid h => (evaluator_twin_spec W o Engine.checked_type.index x q w mid h).2 hq)

theorem engine_apply_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ApplySpec W (fun en f a => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply en f a) q) :=
  of_post.Engine_apply (fun x w mid h => (evaluator_twin_spec W o Engine.apply.index x q w mid h).2 hq)

theorem engine_apply_spine_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ApplySpineSpec W (fun en f sp => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_spine en f sp) q) :=
  of_post.Engine_apply_spine (fun x w mid h => (evaluator_twin_spec W o Engine.apply_spine.index x q w mid h).2 hq)

theorem engine_project_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    ProjectSpec W (fun en s n i => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.project en s n i) q) :=
  of_post.Engine_project (fun x w mid h => (evaluator_twin_spec W o Engine.project.index x q w mid h).2 hq)

theorem engine_local_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    LocalSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.local en v) q) :=
  of_post.Engine_local (fun x w mid h => (evaluator_twin_spec W o Engine.local.index x q w mid h).2 hq)

theorem engine_instantiate_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    InstantiateSpec W (fun en p x => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate en p x) q) :=
  of_post.Engine_instantiate (fun x w mid h => (evaluator_twin_spec W o Engine.instantiate.index x q w mid h).2 hq)

theorem engine_ty_value_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    TyValueSpec W (fun en t => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value en t) q) :=
  of_post.Engine_ty_value (fun x w mid h => (evaluator_twin_spec W o Engine.ty_value.index x q w mid h).2 hq)

theorem engine_lam_domain_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    LamDomainSpec W (fun en v => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain en v) q) :=
  of_post.Engine_lam_domain (fun x w mid h => (evaluator_twin_spec W o Engine.lam_domain.index x q w mid h).2 hq)

theorem engine_source_sort_level_soundP (W : World) (o : Option InputId) (q : Cursor pureSignature)
    (hq : AllReplies (LegalReply pureClosures o) q) :
    SourceSortLevelSpec W (fun en v env e => bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.source_sort_level en v env e) q) :=
  of_post.Engine_source_sort_level (fun x w mid h => (evaluator_twin_spec W o Engine.source_sort_level.index x q w mid h).2 hq)


end Layered.Nbe.Physical.Knot
