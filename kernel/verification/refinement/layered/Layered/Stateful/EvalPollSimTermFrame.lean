import Model.ProofParts
import Layered.Stateful.CheckerTermFrameLeaves
import Layered.Stateful.EvalPollSimChecker

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host.Twin.Body.Kernel.nbe
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement
open Layered.Check Layered.Stateful.EvalPollSim.Rec
open Layered.Stateful.EvalPollSim.WF Layered.Stateful.EvalPollSim.RecL014
open scoped Model.ProofParts

/-- The state carried between generated readback and diagnostic calls. The
backing relation supplies unpacked hint bases at the next call. -/
structure TermFrameRunPost (keeps : term.Terms → term.Terms → Prop)
    (before after : nbe.Engine) : Prop where
  wf : EvalTransferWF after
  mode : HasRecMode false after
  backing : TermsBackingKept before.t after.t
  kept : keeps before.t after.t

private theorem transferWF_of_stores {en en' : nbe.Engine} (wf : EvalTransferWF en)
    (ht : en'.t = en.t) (he : en'.env = en.env) (hs : en'.s.u = en.s.u) : EvalTransferWF en' :=
  { storeWF := ht.symm ▸ wf.storeWF
    termLevelsWF := ht.symm ▸ wf.termLevelsWF
    termLevelMapFlat := ht.symm ▸ wf.termLevelMapFlat
    namesWF := he.symm ▸ wf.namesWF
    declsFlat := he.symm ▸ wf.declsFlat
    nameMapFlat := he.symm ▸ wf.nameMapFlat
    storeLevelsWF := hs.symm ▸ wf.storeLevelsWF
    storeLevelMapFlat := hs.symm ▸ wf.storeLevelMapFlat }

private theorem TermFrameRunPost.of_terms
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {before after : nbe.Engine} (wf : EvalTransferWF after) (mode : HasRecMode false after)
    (same : after.t = before.t) : TermFrameRunPost keeps before after := by
  refine ⟨wf, mode, ?_, ?_⟩
  · rw [same]
    exact checkerBackingFrame.sameStores rfl rfl
  · rw [same]
    exact laws.sameStores rfl rfl

private theorem TermFrameRunPost.trans
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {a b c : nbe.Engine} (ab : TermFrameRunPost keeps a b) (bc : TermFrameRunPost keeps b c) :
    TermFrameRunPost keeps a c :=
  ⟨bc.wf, bc.mode, ab.backing.trans bc.backing, laws.trans ab.kept bc.kept⟩

private theorem TermFrameRunPost.of_teuc
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {before after : nbe.Engine} (wf : EvalTransferWF before)
    (step : TEUCFrame.holds before.t before.env before.context after)
    (mode : HasRecMode false after) : TermFrameRunPost keeps before after := by
  obtain ⟨ht, he, _, hs, hm⟩ := step
  exact .of_terms laws
    { storeWF := ht.symm ▸ wf.storeWF
      termLevelsWF := ht.symm ▸ wf.termLevelsWF
      termLevelMapFlat := ht.symm ▸ wf.termLevelMapFlat
      namesWF := he.symm ▸ wf.namesWF
      declsFlat := he.symm ▸ wf.declsFlat
      nameMapFlat := he.symm ▸ wf.nameMapFlat
      storeLevelsWF := hs
      storeLevelMapFlat := hm } mode ht

private theorem engine_export_level_term_frame_run
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {l out : U32}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.export_level en l).eval
      (Twin.Body.Kernel.nbe.Engine.export_level en l).entry q = .ok ((out, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  obtain ⟨source, wf', _, mode'⟩ := engine_export_level_flat_sim en.budget.cancel wf legal run
  exact ⟨wf', mode' false mode, checkerExportLevelFrame checkerBackingFrame _ _ _ source,
    checkerExportLevelFrame laws _ _ _ source⟩

private theorem l014_apply_term_frame_run
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {f a : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.apply en f a).eval
      (Twin.Body.Kernel.nbe.Engine.apply en f a).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.apply.eq_body] at run
  have post := (l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    Engine.apply.index (en, f, a) q (res, en') rest run).2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial, trivial⟩ false ⟨mode, trivial, trivial⟩
  exact .of_teuc laws wf post.1.2 post.2.2

private theorem l014_apply_spine_term_frame_run
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {f : nbe.V} {sp : U32}
    {res : core.result.Result nbe.V nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.apply_spine en f sp).eval
      (Twin.Body.Kernel.nbe.Engine.apply_spine en f sp).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.apply_spine.eq_body] at run
  have post := (l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    Engine.apply_spine.index (en, f, sp) q (res, en') rest run).2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial, trivial⟩ false ⟨mode, trivial, trivial⟩
  exact .of_teuc laws wf post.1.2 post.2.2

private theorem l014_instantiate_term_frame_run
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {p a : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.instantiate en p a).eval
      (Twin.Body.Kernel.nbe.Engine.instantiate en p a).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.instantiate.eq_body] at run
  have post := (l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    Engine.instantiate.index (en, p, a) q (res, en') rest run).2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial, trivial⟩ false ⟨mode, trivial, trivial⟩
  exact .of_teuc laws wf post.1.2 post.2.2

private theorem l014_lam_domain_term_frame_run
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.lam_domain en v).eval
      (Twin.Body.Kernel.nbe.Engine.lam_domain en v).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.lam_domain.eq_body] at run
  have post := (l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    Engine.lam_domain.index (en, v) q (res, en') rest run).2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial⟩ false ⟨mode, trivial⟩
  exact .of_teuc laws wf post.1.2 post.2.2

open Twin.Body.Kernel.nbe.Engine.quote in
def quoteEngineIn : (i : Fin 4) → In i → nbe.Engine
  | ⟨0, _⟩, x => x.1
  | ⟨1, _⟩, x => x.2
  | ⟨2, _⟩, x => x.1
  | ⟨3, _⟩, x => x.2.1
  | ⟨n + 4, h⟩, _ => (show False by omega).elim

open Twin.Body.Kernel.nbe.Engine.quote in
def quoteEngineOut : (i : Fin 4) → Out i → nbe.Engine
  | ⟨0, _⟩, out => out.2
  | ⟨1, _⟩, out => out.2
  | ⟨2, _⟩, out => out.2
  | ⟨3, _⟩, out =>
    match (show (nbe.Engine × U32) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine) from out) with
    | .inl next => next.1
    | .inr next => next.2
  | ⟨n + 4, h⟩, _ => (show False by omega).elim

/-- The readback mutual induction relates each member's entry engine to its
returned engine on a legal consumed prefix, including error verdicts. -/
private def quoteTermRunSpec (own : Option InputId) (keeps : term.Terms → term.Terms → Prop)
    (i : Fin 4) (x : Twin.Body.Kernel.nbe.Engine.quote.In i) (q : Cursor pureSignature)
    (out : Twin.Body.Kernel.nbe.Engine.quote.Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
    (AllReplies (LegalReply pureClosures own) q →
      EvalTransferWF (quoteEngineIn i x) →
      HasRecMode false (quoteEngineIn i x) →
      HintBasesUnpacked (quoteEngineIn i x).t.scope.hints →
      TermFrameRunPost keeps (quoteEngineIn i x) (quoteEngineOut i out))

private theorem term_node_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en : nbe.Engine} {node : expr_ast.Node} {out : U32 × term.Terms}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.node en.t node).eval
      (Twin.Body.Kernel.term.Terms.node en.t node).entry q = .ok (out, rest)) :
    TermFrameRunPost keeps en { en with t := out.2 } := by
  obtain ⟨source, terms, levels, _⟩ :=
    term_node_flat_src (TermsFlatWF.of_evalTransferWF wf) legal run
  exact ⟨EvalTransferWF.withTerms wf terms levels, mode,
    checkerBackingFrame.node source, laws.node source⟩

noncomputable abbrev quoteLoop0Body :=
  Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0

abbrev QuoteLoop0In :=
  core.ops.range.Range Usize × nbe.V × nbe.Engine × nbe.Head × U32 × U32 × nbe.List × nbe.Class ×
    U32 × U32 × nbe.List × alloc.vec.Vec U32 × env.Environment × synthetic.Context

private theorem quote_levels_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {it : core.ops.range.Range Usize} {v : nbe.V} {en : nbe.Engine}
    {h : nbe.Head} {sp n : U32} {l : nbe.List} {c : nbe.Class}
    {sp₁ n₁ : U32} {l₁ : nbe.List} {levels : alloc.vec.Vec U32}
    {ev : env.Environment} {ctx : synthetic.Context} {en' : nbe.Engine} {levels' : alloc.vec.Vec U32}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (quoteLoop0Body it v en h sp n l c sp₁ n₁ l₁ levels ev ctx).eval
      (quoteLoop0Body it v en h sp n l c sp₁ n₁ l₁ levels ev ctx).entry q =
        .ok ((en', levels'), rest)) : TermFrameRunPost keeps en en' := by
  unfold quoteLoop0Body at run
  rw [Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0.eq_body] at run
  let spec (_ : Unit) (p : QuoteLoop0In) (start : Cursor pureSignature)
      (out : nbe.Engine × alloc.vec.Vec U32) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.2.2.1 → HasRecMode false p.2.2.1 →
        AllReplies (LegalReply pureClosures own) start → TermFrameRunPost keeps p.2.2.1 out.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ ()
    (it, v, en, h, sp, n, l, c, sp₁, n₁, l₁, levels, ev, ctx) q (en', levels') rest run).2 wf mode legal
  intro _ ⟨it, v, en, h, sp, n, l, c, sp₁, n₁, l₁, levels, ev, ctx⟩ calls ih start out finish run
  refine ⟨member_prefix (fun j x q w mid r => (ih j x q w mid r).1) _ _ run, ?_⟩
  intro wf mode legal
  dsimp only at run ⊢
  obtain ⟨⟨next, it'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact .of_terms laws wf mode rfl
  | some idx =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨level, en₁⟩, mid, step, run⟩ := bind_body_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ step
    have post := engine_export_level_term_frame_run laws wf mode legal step
    obtain ⟨⟨_, back⟩, _, run⟩ := bind_lift_ok run
    have nextPost := (ih () (it', v, en₁, h, sp, n, l, c, sp₁, n₁, l₁, back level, ev, ctx)
      mid out finish (MBody.evalWith_call_ok run)).2 post.wf post.mode
        (allReplies_suffix (pre ▸ legal))
    exact post.trans laws nextPost

private theorem term_constant_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en : nbe.Engine} {nm : U32} {us : Slice U32} {out : U32 × term.Terms}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.constant en.t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant en.t nm us).entry q = .ok (out, rest)) :
    TermFrameRunPost keeps en { en with t := out.2 } := by
  obtain ⟨source, terms, levels, _⟩ :=
    term_constant_flat_src (TermsFlatWF.of_evalTransferWF wf) legal run
  unfold term.Terms.constant at source
  obtain ⟨_, _, node⟩ := bind_eq_ok source
  exact ⟨EvalTransferWF.withTerms wf terms levels, mode,
    checkerBackingFrame.node node, laws.node node⟩

private theorem fail_str_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {en : nbe.Engine} {msg : Str} {out : nbe.Fail × nbe.Engine}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (run : nbe.Engine.fail_str en msg = .ok out) : TermFrameRunPost keeps en out.2 := by
  have step := (WF.nbe.Engine.fail_str.teuc_wf en.t en.env en.context en msg out
    ⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩ run).2
  have fields := Rec.nbe.Engine.fail_str.rec_mode en.native en.wanted en.aborted en.probe
    en msg out ⟨rfl, rfl, rfl, rfl⟩ run
  exact .of_teuc laws wf step
    (mode.of_eq fields.2.1 fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2)

private theorem fresh_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {en : nbe.Engine} {d : U32} {ty : nbe.V} {out : nbe.V × nbe.Engine}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (run : nbe.Engine.fresh en d ty = .ok out) : TermFrameRunPost keeps en out.2 := by
  have step := (WF.nbe.Engine.fresh.teuc_wf en.t en.env en.context en d ty out
    ⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩ run).2
  have fields := Rec.nbe.Engine.fresh.rec_mode en.native en.wanted en.aborted en.probe
    en d ty out ⟨rfl, rfl, rfl, rfl⟩ run
  exact .of_teuc laws wf step
    (mode.of_eq fields.2.1 fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2)

private theorem binder_failure_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {en : nbe.Engine} {dom : nbe.V} {out : nbe.Fail × nbe.Engine}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (run : nbe.diagnostic.Engine.binder_failure en dom = .ok out) :
    TermFrameRunPost keeps en out.2 := by
  have step := (WF.nbe.diagnostic.Engine.binder_failure.teuc_wf en.t en.env en.context en dom out
    ⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩ run).2
  have fields := Rec.nbe.diagnostic.Engine.binder_failure.rec_mode en.native en.wanted en.aborted en.probe
    en dom out ⟨rfl, rfl, rfl, rfl⟩ run
  exact .of_teuc laws wf step
    (mode.of_eq fields.2.1 fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2)

private theorem quote_binder_node_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {before en : nbe.Engine} {depth : U32} {node : expr_ast.Node}
    {out : U32 × term.Terms}
    (post : TermFrameRunPost keeps before en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.node en.t node).eval
      (Twin.Body.Kernel.term.Terms.node en.t node).entry q = .ok (out, rest)) :
    TermFrameRunPost keeps before { en with d := depth, t := out.2 } := by
  have step := term_node_run_post laws (en := { en with d := depth })
    (transferWF_of_stores post.wf rfl rfl rfl) post.mode legal run
  exact ⟨step.wf, step.mode, post.backing.trans step.backing, laws.trans post.kept step.kept⟩

local macro "quote_binder_return " laws:ident r₂:ident run:ident en₃:ident d':ident
    wholePost:ident legal₂:ident : tactic =>
  `(tactic| (
      cases $r₂:ident with
      | Err _ =>
        obtain ⟨⟨_, _⟩, fail, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok $run:ident).1
        obtain ⟨_, engineEq⟩ := Prod.mk.inj (Result.ok_injective finish)
        rw [← engineEq]
        have failPost := binder_failure_run_post $laws:ident (en := { $en₃:ident with d := $d':ident })
          (transferWF_of_stores ($wholePost:ident).wf rfl rfl rfl) ($wholePost:ident).mode fail
        exact ⟨failPost.wf, failPost.mode,
          ($wholePost:ident).backing.trans failPost.backing,
          ($laws:ident).trans ($wholePost:ident).kept failPost.kept⟩
      | Ok body =>
        obtain ⟨_, _, run⟩ := bind_lift_ok $run:ident
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨isLam, _, run⟩ := bind_lift_ok run
        by_cases isLamTrue : isLam = true
        · replace run := (evalWith_dite_pos isLamTrue).symm.trans run
          obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
          obtain ⟨_, engineEq⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          rw [← engineEq]
          clear * - $laws:ident $wholePost:ident $legal₂:ident node
          exact quote_binder_node_post $laws:ident $wholePost:ident $legal₂:ident node
        · replace run := (evalWith_dite_neg isLamTrue).symm.trans run
          obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
          obtain ⟨_, engineEq⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          rw [← engineEq]
          clear * - $laws:ident $wholePost:ident $legal₂:ident node
          exact quote_binder_node_post $laws:ident $wholePost:ident $legal₂:ident node))

local macro "quote_binder_step " keeps:ident laws:ident ih:ident legal:ident wf:ident mode:ident
    hints:ident v:ident en:ident run:ident : tactic =>
  `(tactic| (
      obtain ⟨⟨r, en₀⟩, mid, domain, run⟩ := bind_body_ok $run:ident
      obtain ⟨_, pre⟩ := body_prefix _ _ domain
      have legal₀ := allReplies_suffix (pre ▸ $legal:ident)
      have evalDomain := l014_lam_domain_term_frame_run $laws:ident $wf:ident $mode:ident $legal:ident domain
      cases r with
      | Err _ =>
        obtain ⟨_, engineEq⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
        rw [← engineEq]
        exact evalDomain
      | Ok dom =>
        obtain ⟨⟨r₁, en₁⟩, mid₁, call, run⟩ := bind_call_ok run
        obtain ⟨⟨_, pre₁⟩, readDomain⟩ := $ih:ident (0 : Fin 4) (en₀, dom) mid (r₁, en₁) mid₁ call
        have domainPost := evalDomain.trans $laws:ident
          (readDomain legal₀ evalDomain.wf evalDomain.mode (evalDomain.backing.hintBasesUnpacked $hints:ident))
        have legal₁ := allReplies_suffix (pre₁ ▸ legal₀)
        cases r₁ with
        | Err _ =>
          obtain ⟨_, engineEq⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          rw [← engineEq]
          exact domainPost
        | Ok domExpr =>
          obtain ⟨⟨arg, en₂⟩, fresh, run⟩ := bind_lift_ok run
          have freshPost := domainPost.trans $laws:ident (fresh_run_post $laws:ident domainPost.wf domainPost.mode fresh)
          obtain ⟨d, _, run⟩ := bind_lift_ok run
          obtain ⟨⟨r₂, en₃⟩, mid₂, call, run⟩ := bind_call_ok run
          obtain ⟨⟨_, pre₂⟩, readBody⟩ := $ih:ident (2 : Fin 4) ({ en₂ with d := d }, $v:ident, arg)
            mid₁ (r₂, en₃) mid₂ call
          have bodyPost := readBody legal₁
            ⟨freshPost.wf.1, freshPost.wf.2, freshPost.wf.3, freshPost.wf.4, freshPost.wf.5,
             freshPost.wf.6, freshPost.wf.7, freshPost.wf.8⟩
            freshPost.mode (freshPost.backing.hintBasesUnpacked $hints:ident)
          have wholePost : TermFrameRunPost $keeps:ident $en:ident en₃ :=
            ⟨bodyPost.wf, bodyPost.mode,
              freshPost.backing.trans bodyPost.backing, ($laws:ident).trans freshPost.kept bodyPost.kept⟩
          have legal₂ := allReplies_suffix (pre₂ ▸ legal₁)
          obtain ⟨d', _, run⟩ := bind_lift_ok run
          quote_binder_return $laws:ident r₂ run en₃ d' wholePost legal₂))

start_proof quote_step (own : Option InputId) {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) :
    ∀ i x, MBodySpec (quoteTermRunSpec own keeps) (quoteTermRunSpec own keeps i x)
      (Twin.Body.Kernel.nbe.Engine.quote.members i x) := by
  intro i x calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal wf mode hints
  match i with
  | ⟨0, _⟩ =>
    rcases x with ⟨en, v⟩
    rcases out with ⟨res, en'⟩
    dsimp only [quoteEngineIn, quoteEngineOut] at wf mode hints ⊢
    change (Twin.Body.Kernel.nbe.Engine.quote.member (en, v)).evalWith calls _ q =
      .ok ((res, en'), rest) at run
    unfold Twin.Body.Kernel.nbe.Engine.quote.member at run
    obtain ⟨depth, _, run⟩ := bind_lift_ok run
    by_cases tooDeep : depth > en.depth_limit
    · replace run := (evalWith_dite_pos tooDeep).symm.trans run
      have finish := (MBody.evalWith_lift_ok run).1
      obtain ⟨d, _, finish⟩ := bind_eq_ok finish
      obtain ⟨⟨fail, en₁⟩, failRun, finish⟩ := bind_eq_ok finish
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      unfold nbe.Engine.fail_depth_limit at failRun
      obtain ⟨_, _, failRun⟩ := bind_eq_ok failRun
      obtain ⟨_, _, failRun⟩ := bind_eq_ok failRun
      cases Result.ok_injective failRun
      exact .of_terms laws (transferWF_of_stores wf rfl rfl rfl) mode rfl
    · replace run := (evalWith_dite_neg tooDeep).symm.trans run
      obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
      have post := (ih (1 : Fin 4) (v, { en with depth := depth }) q (r, en₁) mid step).2
        legal ⟨wf.1, wf.2, wf.3, wf.4, wf.5, wf.6, wf.7, wf.8⟩ mode hints
      have finish := (MBody.evalWith_lift_ok run).1
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨transferWF_of_stores post.wf rfl rfl rfl, post.mode, post.backing, post.kept⟩
  | ⟨1, _⟩ => ?closure
  | ⟨2, _⟩ =>
    rcases x with ⟨en, v, arg⟩
    rcases out with ⟨res, en'⟩
    dsimp only [quoteEngineIn, quoteEngineOut] at wf mode hints ⊢
    change (Twin.Body.Kernel.nbe.Engine.quote_body.member (en, v, arg)).evalWith calls _ q =
      .ok ((res, en'), rest) at run
    unfold Twin.Body.Kernel.nbe.Engine.quote_body.member at run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨isLam, _, run⟩ := bind_lift_ok run
    have finishBranch : ∀ {r : core.result.Result nbe.V nbe.Fail} {en₁ mid} {b : MBody pureSignature (Fin 4)
        Twin.Body.Kernel.nbe.Engine.quote.In Twin.Body.Kernel.nbe.Engine.quote.Out
        (core.result.Result U32 nbe.Fail × nbe.Engine)},
        (match r with
        | .Err err => b = .lift (.ok (.Err err, en₁))
        | .Ok val => b = .call (0 : Fin 4) (en₁, val)) →
        AllReplies (LegalReply pureClosures own) mid →
        TermFrameRunPost keeps en en₁ →
        b.evalWith calls b.entry mid = .ok ((res, en'), rest) →
        TermFrameRunPost keeps en en' := by
      intro r en₁ mid b shape legal₁ step ran
      cases r with
      | Err err =>
        subst b
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok ran).1)
        exact step
      | Ok val =>
        subst b
        have post := (ih (0 : Fin 4) (en₁, val) mid (res, en') rest
          (MBody.evalWith_call_ok ran)).2 legal₁ step.wf step.mode
            (step.backing.hintBasesUnpacked hints)
        exact step.trans laws post
    by_cases isLamTrue : isLam = true
    · replace run := (evalWith_dite_pos isLamTrue).symm.trans run
      obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_body_ok run
      obtain ⟨_, pre⟩ := body_prefix _ _ step
      exact finishBranch (r := r) (by cases r <;> rfl) (allReplies_suffix (pre ▸ legal))
        (l014_apply_term_frame_run laws wf mode legal step) run
    · replace run := (evalWith_dite_neg isLamTrue).symm.trans run
      obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_body_ok run
      obtain ⟨_, pre⟩ := body_prefix _ _ step
      exact finishBranch (r := r) (by cases r <;> rfl) (allReplies_suffix (pre ▸ legal))
        (l014_instantiate_term_frame_run laws wf mode legal step) run
  | ⟨3, _⟩ =>
    rcases x with ⟨iter, en, expr, start⟩
    dsimp only [quoteEngineIn] at wf mode hints ⊢
    change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member
      (iter, en, expr, start)).evalWith calls _ q = .ok (out, rest) at run
    unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member at run
    obtain ⟨⟨next, iter'⟩, _, run⟩ := bind_lift_ok run
    cases next with
    | none =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact .of_terms laws wf mode rfl
    | some idx =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨arg, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨r, en₁⟩, mid, call, run⟩ := bind_call_ok run
      obtain ⟨⟨_, pre⟩, ih₁⟩ := ih (0 : Fin 4) (en, arg) q (r, en₁) mid call
      have step := ih₁ legal wf mode hints
      have legal₁ := allReplies_suffix (pre ▸ legal)
      cases r with
      | Err err =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact step
      | Ok val =>
        obtain ⟨⟨expr', terms⟩, mid₂, app, run⟩ := bind_body_ok run
        obtain ⟨_, pre₂⟩ := body_prefix _ _ app
        rw [Twin.Body.Kernel.term.Terms.app.eq_body] at app
        have appStep := term_node_run_post laws step.wf step.mode legal₁ app
        have loop := (ih (3 : Fin 4) (iter', { en₁ with t := terms }, expr', start) mid₂ out rest
          (MBody.evalWith_call_ok run)).2 (allReplies_suffix (pre₂ ▸ legal₁)) appStep.wf
            appStep.mode ((step.backing.trans appStep.backing).hintBasesUnpacked hints)
        exact (step.trans laws appStep).trans laws loop
  | ⟨n + 4, h⟩ => exact absurd h (by omega)

resume_proof quote_step := by
  rcases x with ⟨v, en⟩
  rcases out with ⟨res, en'⟩
  dsimp only [quoteEngineIn, quoteEngineOut] at wf mode hints ⊢
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = .ok ((res, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at run
  obtain ⟨view, viewEq, run⟩ := bind_lift_ok run
  obtain ⟨val, _, run⟩ := bind_lift_ok run
  cases val
  case «Sort» =>
    obtain ⟨⟨_, _⟩, mid, level, run⟩ := bind_body_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ level
    have readLevel := engine_export_level_term_frame_run laws wf mode legal level
    obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    exact readLevel.trans laws
      (term_node_run_post laws readLevel.wf readLevel.mode (allReplies_suffix (pre ▸ legal)) node)
  case Nat =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    exact term_node_run_post laws wf mode legal node
  case Str =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    exact .of_terms laws wf mode rfl
  case Unused =>
    obtain ⟨⟨_, _⟩, fail, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact fail_str_run_post laws wf mode fail
  case' Lam | Pi | LamType =>
    clear * - laws ih legal wf mode hints v en run
  case' Neutral head _ _ =>
    clear * - laws ih consumed legal wf mode hints en head viewEq run

resume_proof quote_step := by
  obtain ⟨result, mid, step, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
  have legal₁ := allReplies_suffix (pre ▸ legal)
  have readHead : TermFrameRunPost keeps en (match result with
      | .inl out => out.1
      | .inr out => out.2) := by
    cases head with
    | Var level _ =>
      by_cases outOfScope : level >= en.d
      · replace step := (evalWith_dite_pos outOfScope).symm.trans step
        obtain ⟨⟨_, _⟩, fail, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok step).1
        cases Result.ok_injective finish
        exact fail_str_run_post laws wf mode fail
      · replace step := (evalWith_dite_neg outOfScope).symm.trans step
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        obtain ⟨⟨_, _⟩, _, node, step⟩ := bind_body_ok step
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        exact term_node_run_post laws wf mode legal node
    | Local id =>
      obtain ⟨_, _, step⟩ := bind_lift_ok step
      obtain ⟨_, _, step⟩ := bind_lift_ok step
      obtain ⟨⟨_, _⟩, _, node, step⟩ := bind_body_ok step
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      exact term_node_run_post laws wf mode legal node
    | Let val0 _ =>
      obtain ⟨⟨r, en₁⟩, mid, applyRun, step⟩ := bind_body_ok step
      obtain ⟨_, pre⟩ := body_prefix _ _ applyRun
      have appliedPost := l014_apply_spine_term_frame_run laws wf mode legal applyRun
      cases r with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        exact appliedPost
      | Ok applied =>
        obtain ⟨⟨r₂, en₂⟩, mid₂, call, step⟩ := bind_call_ok step
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        have post := (ih (0 : Fin 4) (en₁, applied) mid (r₂, en₂) mid₂ call).2
          (allReplies_suffix (pre ▸ legal)) appliedPost.wf appliedPost.mode
          (appliedPost.backing.hintBasesUnpacked hints)
        exact appliedPost.trans laws post
    | Proj _ _ target =>
      obtain ⟨⟨r, en₁⟩, mid, call, step⟩ := bind_call_ok step
      obtain ⟨⟨_, pre⟩, post⟩ := ih (0 : Fin 4) (en, target) q (r, en₁) mid call
      have readTarget := post legal wf mode hints
      cases r with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        exact readTarget
      | Ok _ =>
        obtain ⟨⟨_, _⟩, _, node, step⟩ := bind_body_ok step
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        exact readTarget.trans laws
          (term_node_run_post laws readTarget.wf readTarget.mode (allReplies_suffix (pre ▸ legal)) node)
    | Stuck fn =>
      obtain ⟨⟨r, en₁⟩, mid, call, step⟩ := bind_call_ok step
      obtain ⟨_, post⟩ := ih (0 : Fin 4) (en, fn) q (r, en₁) mid call
      have readFn := post legal wf mode hints
      cases r with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        exact readFn
      | Ok _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        exact readFn
    | Const _ _ _ =>
      obtain ⟨view₁, viewEq₁, step⟩ := bind_lift_ok step
      cases Result.ok_injective (viewEq.symm.trans viewEq₁)
      obtain ⟨_, _, step⟩ := bind_lift_ok step
      obtain ⟨_, _, step⟩ := bind_lift_ok step
      obtain ⟨⟨_, _⟩, mid, levels, step⟩ := bind_body_ok step
      obtain ⟨_, pre⟩ := body_prefix _ _ levels
      have readLevels := quote_levels_run_post laws wf mode legal levels
      obtain ⟨⟨_, _⟩, _, constant, step⟩ := bind_body_ok step
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      exact readLevels.trans laws
        (term_constant_run_post laws readLevels.wf readLevels.mode (allReplies_suffix (pre ▸ legal)) constant)
  cases result with
  | inr out =>
    rcases out with ⟨_, _⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    exact readHead
  | inl out =>
    rcases out with ⟨en₁, head₁, spine₁, expr⟩
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨spineNodes, _, run⟩ := bind_lift_ok run
    obtain ⟨len, _, run⟩ := bind_lift_ok run
    obtain ⟨finish, mid₂, readSpine, run⟩ := bind_call_ok run
    have post := (ih (3 : Fin 4) ({ start := 0#usize, «end» := len }, en₁, expr, spineNodes.start)
      mid finish mid₂ readSpine).2 legal₁ readHead.wf readHead.mode
        (readHead.backing.hintBasesUnpacked hints)
    cases finish with
    | inl finish =>
      rcases finish with ⟨_, _⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      exact readHead.trans laws post
    | inr finish =>
      rcases finish with ⟨_, _⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      exact readHead.trans laws post

resume_proof quote_step := by
  quote_binder_step keeps laws ih legal wf mode hints v en run

resume_proof quote_step := by
  quote_binder_step keeps laws ih legal wf mode hints v en run

finish_proof quote_step := by
  quote_binder_step keeps laws ih legal wf mode hints v en run

/-- Readback in recorded mode preserves each relation closed under checker
term writes across both returning verdicts. -/
theorem engine_quote_term_frame_run
    {keeps : term.Terms → term.Terms → Prop}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail}
    (laws : CheckerTermFrame keeps)
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Twin.Body.Kernel.nbe.Engine.quote en v).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.quote.eq_body] at run
  exact (Body.mutual_spec (spec := quoteTermRunSpec own keeps)
    Twin.Body.Kernel.nbe.Engine.quote.members (quote_step own laws)
    (0 : Fin 4) (en, v) q (res, en') rest run).2 legal wf mode hints

private theorem term_instantiate_levels_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en : nbe.Engine} {e : U32} {params levels : Slice U32} {out : U32 × term.Terms}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels en.t e params levels).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels en.t e params levels).entry q = .ok (out, rest)) :
    TermFrameRunPost keeps en { en with t := out.2 } := by
  obtain ⟨source, terms, levels, _⟩ := terms_instantiate_levels_flat_src
    (TermsFlatWF.of_evalTransferWF wf) wf.termLevelMapFlat legal run
  exact ⟨evalTransferWF_withTerms_levels wf terms levels, mode,
    checkerBackingFrame.instantiate source, laws.instantiate source⟩

private theorem term_subst_many_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en : nbe.Engine} {e : U32} {values : Slice U32} {out : U32 × term.Terms}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst_many en.t e values).eval
      (Twin.Body.Kernel.term.Terms.subst_many en.t e values).entry q = .ok (out, rest)) :
    TermFrameRunPost keeps en { en with t := out.2 } := by
  obtain ⟨source, terms, levels, _⟩ := terms_subst_many_flat_src
    (TermsFlatWF.of_evalTransferWF wf) legal run
  exact ⟨EvalTransferWF.withTerms wf terms levels, mode,
    checkerBackingFrame.substMany source, laws.substMany source⟩

private theorem lookup_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {en : nbe.Engine} {env₁ : nbe.EnvId} {i : U32}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (run : nbe.Engine.lookup en env₁ i = .ok out) : TermFrameRunPost keeps en out.2 := by
  have step := (WF.nbe.Engine.lookup.teuc_wf en.t en.env en.context en env₁ i out
    ⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩ run).2
  have fields := Rec.nbe.Engine.lookup.rec_mode en.native en.wanted en.aborted en.probe
    en env₁ i out ⟨rfl, rfl, rfl, rfl⟩ run
  exact .of_teuc laws wf step
    (mode.of_eq fields.2.1 fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2)

private abbrev DiagExprLoop00In :=
  core.slice.iter.IterMut U32 × (core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32) ×
  nbe.Engine × U32 × U32 × U32 × alloc.vec.Vec U32 × Usize × alloc.vec.Vec U32 × U32 ×
  alloc.sync.Arc (Slice U32) × U32 × Slice scope_backend.PackedNode × Slice (Array U32 2#usize) ×
  Slice env.DeclMeta × env.Environment × synthetic.Context ×
  Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
  env.Environment × synthetic.Context

private theorem diagnostic_expr_levels_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {p : DiagExprLoop00In}
    {res : nbe.Engine × core.slice.iter.IterMut U32 × (core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32)}
    (wf : EvalTransferWF p.2.2.1) (mode : HasRecMode false p.2.2.1)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).entry q = Result.ok (res, rest)) :
    TermFrameRunPost keeps p.2.2.1 res.1 := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0.eq_body] at run
  let spec (_ : Unit) (p : DiagExprLoop00In) (start : Cursor pureSignature)
      (res : nbe.Engine × core.slice.iter.IterMut U32 × (core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32))
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.2.2.1 → HasRecMode false p.2.2.1 →
        AllReplies (LegalReply pureClosures own) start → TermFrameRunPost keeps p.2.2.1 res.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ () p q res rest run).2 wf mode legal
  intro _ p calls ih start out finish run
  rcases p with ⟨it, bk, en, i, e, len, vars, ment, vals, sub, ps, i₁, s, s₁, s₂, ev₁, c, s₃, s₄, s₅, ev₂, c₁⟩
  refine ⟨member_prefix (fun j x q w mid r => (ih j x q w mid r).1) _ _ run, ?_⟩
  intro wf mode legal
  dsimp only at run ⊢
  obtain ⟨⟨next, it', back⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact .of_terms laws wf mode rfl
  | some _ =>
    obtain ⟨⟨level, en₁⟩, mid, step, run⟩ := bind_body_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ step
    have post := engine_export_level_term_frame_run laws wf mode legal step
    have nextPost := (ih () (it', fun im => bk (back im (some level)), en₁, i, e, len, vars, ment,
      vals, sub, ps, i₁, s, s₁, s₂, ev₁, c, s₃, s₄, s₅, ev₂, c₁) mid out finish
        (MBody.evalWith_call_ok run)).2 post.wf post.mode (allReplies_suffix (pre ▸ legal))
    exact post.trans laws nextPost

private abbrev DiagExprLoop0In :=
  core.iter.adapters.rev.Rev (core.ops.range.Range U32) × nbe.Engine × U32 × U32 × U32 ×
  alloc.vec.Vec U32 × Usize × alloc.vec.Vec U32 × Slice scope_backend.PackedNode ×
  Slice (Array U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context

private abbrev DiagExprLoop0Out :=
  _root_.Sum (U32 × nbe.Engine)
    (core.result.Result U32 nbe.Fail × nbe.Engine ×
     core.iter.adapters.rev.Rev (core.ops.range.Range U32) ×
     (core.iter.adapters.rev.Rev (core.ops.range.Range U32) →
      core.iter.adapters.rev.Rev (core.ops.range.Range U32)))

private def diagLoopEngine : DiagExprLoop0Out → nbe.Engine
  | .inl p => p.2
  | .inr p => p.2.1

private theorem diagnostic_expr_loop_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {it : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {e : nbe.Engine}
    {i e1 len : U32} {vars : alloc.vec.Vec U32} {ment : Usize} {vals : alloc.vec.Vec U32}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e2 : env.Environment} {c : synthetic.Context}
    {res : DiagExprLoop0Out}
    (wf : EvalTransferWF e) (mode : HasRecMode false e)
    (hints : HintBasesUnpacked e.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0
      it e i e1 len vars ment vals s s1 s2 e2 c).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0
      it e i e1 len vars ment vals s s1 s2 e2 c).entry q = Result.ok (res, rest)) :
    TermFrameRunPost keeps e (diagLoopEngine res) := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0.eq_body] at run
  let spec (_ : Unit) (p : DiagExprLoop0In) (start : Cursor pureSignature)
      (out : DiagExprLoop0Out) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.2.1 → HasRecMode false p.2.1 → HintBasesUnpacked p.2.1.t.scope.hints →
        AllReplies (LegalReply pureClosures own) start → TermFrameRunPost keeps p.2.1 (diagLoopEngine out))
  apply (Body.mutual_spec (spec := spec) _ ?_ ()
    (it, e, i, e1, len, vars, ment, vals, s, s1, s2, e2, c) q res rest run).2 wf mode hints legal
  intro _ p calls ih start out finish run
  rcases p with ⟨it, en, i, expr, len, vars, ment, vals, s, s₁, s₂, ev, ctx⟩
  have consumed := fun j x q w mid r => (ih j x q w mid r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf mode hints legal
  dsimp only at run ⊢
  obtain ⟨⟨next, it'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨envNode, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨en₁, _⟩, mid, subst, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, pre⟩ := member_prefix consumed _ _ subst
    have substituted : TermFrameRunPost keeps en en₁ := by
      by_cases noSubst : envNode.subst = nbe.NONE
      · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos noSubst).symm.trans subst)).1
        exact .of_terms laws wf mode rfl
      · replace subst := (evalWith_dite_neg noSubst).symm.trans subst
        obtain ⟨_, _, subst⟩ := bind_lift_ok subst
        obtain ⟨_, _, subst⟩ := bind_lift_ok subst
        obtain ⟨params, _, subst⟩ := bind_lift_ok subst
        obtain ⟨_, _, subst⟩ := bind_lift_ok subst
        obtain ⟨_, _, subst⟩ := bind_lift_ok subst
        obtain ⟨_, _, subst⟩ := bind_lift_ok subst
        obtain ⟨_, _, subst⟩ := bind_lift_ok subst
        obtain ⟨_, _, subst⟩ := bind_lift_ok subst
        obtain ⟨⟨it₂, _⟩, _, subst⟩ := bind_lift_ok subst
        obtain ⟨⟨en₂, _, _⟩, mid₂, levels, subst⟩ := bind_body_ok subst
        obtain ⟨_, pre₂⟩ := body_prefix _ _ levels
        have levelsPost := diagnostic_expr_levels_run_post laws
          (p := (it₂, fun im => im, en, i, expr, len, vars, ment, vals, envNode.subst, params, nbe.NONE,
            s, s₁, s₂, ev, ctx, en.packed, en.extra, en.decl_meta, en.env, en.context))
          wf mode legal levels
        obtain ⟨_, _, subst⟩ := bind_lift_ok subst
        obtain ⟨⟨_, _⟩, _, instantiate, subst⟩ := bind_body_ok subst
        cases Result.ok_injective (MBody.evalWith_lift_ok subst).1
        exact levelsPost.trans laws (term_instantiate_levels_run_post laws levelsPost.wf levelsPost.mode
          (allReplies_suffix (pre₂ ▸ legal)) instantiate)
    obtain ⟨⟨_, _⟩, _, applySubst, run⟩ := bind_body_ok run
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact substituted.trans laws (term_subst_many_run_post laws substituted.wf substituted.mode
      (allReplies_suffix (pre ▸ legal)) applySubst)
  | some idx =>
    obtain ⟨read, mid, step, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
    have legal₁ := allReplies_suffix (pre ▸ legal)
    have readPost : TermFrameRunPost keeps en (match read with
      | .inl _ => en
      | .inr (.inl out) => out.1
      | .inr (.inr out) => out.2.1) := by
      by_cases hasVar : ment > 0#usize
      · replace step := (evalWith_dite_pos hasVar).symm.trans step
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        obtain ⟨idx', _, step⟩ := bind_lift_ok step
        by_cases sameVar : idx' = idx
        · replace step := (evalWith_dite_pos sameVar).symm.trans step
          obtain ⟨_, _, step⟩ := bind_lift_ok step
          obtain ⟨⟨r, en₁⟩, lookup, step⟩ := bind_lift_ok step
          have lookedUp := lookup_run_post laws wf mode lookup
          cases r with
          | Err _ =>
            cases Result.ok_injective (MBody.evalWith_lift_ok step).1
            exact lookedUp
          | Ok _ =>
            obtain ⟨⟨r₁, en₂⟩, _, quote, step⟩ := bind_body_ok step
            have quoted := engine_quote_term_frame_run laws lookedUp.wf lookedUp.mode
              (lookedUp.backing.hintBasesUnpacked hints) legal quote
            cases r₁ <;> cases Result.ok_injective (MBody.evalWith_lift_ok step).1 <;>
              exact lookedUp.trans laws quoted
        · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg sameVar).symm.trans step)).1
          exact .of_terms laws wf mode rfl
      · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hasVar).symm.trans step)).1
        exact .of_terms laws wf mode rfl
    obtain ⟨arg, mid₂, step₂, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, pre₂⟩ := member_prefix consumed _ _ step₂
    have legal₂ := allReplies_suffix (pre₂ ▸ legal₁)
    cases read with
    | inl it₁ =>
      obtain ⟨⟨termIdx, terms⟩, _, node, step₂⟩ := bind_body_ok step₂
      cases Result.ok_injective (MBody.evalWith_lift_ok step₂).1
      have nodePost := term_node_run_post laws wf mode legal₁ node
      obtain ⟨vals', _, run⟩ := bind_lift_ok run
      have post := (ih () (it₁, { en with t := terms }, i, expr, len, vars, ment, vals', s, s₁, s₂, ev, ctx)
        mid₂ out finish (MBody.evalWith_call_ok run)).2 nodePost.wf nodePost.mode
          (nodePost.backing.hintBasesUnpacked hints) legal₂
      exact nodePost.trans laws post
    | inr out' =>
      rcases out' with ⟨en₁, ment', it₁, termIdx⟩ | ⟨r, en₁, it₁, back⟩
      · cases Result.ok_injective (MBody.evalWith_lift_ok step₂).1
        obtain ⟨vals', _, run⟩ := bind_lift_ok run
        have post := (ih () (it₁, en₁, i, expr, len, vars, ment', vals', s, s₁, s₂, ev, ctx)
          mid₂ out finish (MBody.evalWith_call_ok run)).2 readPost.wf readPost.mode
            (readPost.backing.hintBasesUnpacked hints) legal₂
        exact readPost.trans laws post
      · cases Result.ok_injective (MBody.evalWith_lift_ok step₂).1
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact readPost

private theorem l014_ty_value_term_frame_run
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {ty : nbe.Ty}
    {res : core.result.Result nbe.V nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.ty_value en ty).eval
      (Twin.Body.Kernel.nbe.Engine.ty_value en ty).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.ty_value.eq_body] at run
  have post := (l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    Engine.ty_value.index (en, ty) q (res, en') rest run).2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial⟩ false ⟨mode, trivial⟩
  exact .of_teuc laws wf post.1.2 post.2.2

private theorem diagnostic_expr_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {env₁ : nbe.EnvId} {e : U32}
    {res : core.result.Result U32 nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr en env₁ e).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr en env₁ e).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨en₁, mid, vars, run⟩ := body_bind_ok run
  have source := nbe.Engine.exact_vars_src wf.storeWF.packed wf.storeWF.extra wf.storeWF.wide_masks legal vars
  have step := WF.nbe.Engine.exact_vars.teuc_wf en.t en.env en.context en e en₁
    ⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩ source
  have fields := Rec.nbe.Engine.exact_vars.rec_mode en.native en.wanted en.aborted en.probe
    en e en₁ ⟨rfl, rfl, rfl, rfl⟩ source
  have post := TermFrameRunPost.of_teuc laws wf step
    (mode.of_eq fields.1 fields.2.1 fields.2.2.1 fields.2.2.2)
  obtain ⟨_, pre⟩ := body_prefix _ _ vars
  have legal₁ := allReplies_suffix (pre ▸ legal)
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨loose, _, run⟩ := body_bind_lift_ok run
  by_cases looseVar : loose = true
  · have finish := (body_lift_ok ((body_dite_pos looseVar).symm.trans run)).1
    obtain ⟨⟨fail, en₂⟩, failRun, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    have step := (WF.nbe.Engine.fail.teuc_wf en₁.t en₁.env en₁.context _ en₁ _ (fail, en₂)
      ⟨rfl, rfl, rfl, post.wf.storeLevelsWF, post.wf.storeLevelMapFlat⟩ failRun).2
    have fields := Rec.nbe.Engine.fail.rec_mode en₁.native en₁.wanted en₁.aborted en₁.probe
      _ en₁ _ (fail, en₂) ⟨rfl, rfl, rfl, rfl⟩ failRun
    exact post.trans laws (.of_teuc laws post.wf step
      (post.mode.of_eq fields.2.1 fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2))
  · replace run := (body_dite_neg looseVar).symm.trans run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨out, _, loop, run⟩ := body_bind_ok run
    have loopPost := diagnostic_expr_loop_run_post laws post.wf post.mode
      (post.backing.hintBasesUnpacked hints) legal₁ loop
    rcases out with ⟨_, _⟩ | ⟨_, _, _, _⟩ <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1) <;>
      exact post.trans laws loopPost

private theorem diagnostic_term_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {expr : nbe.diagnostic.DiagnosticExpr}
    {res : core.result.Result U32 nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_term en expr).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_term en expr).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_term.eq_body] at run
  cases expr with
  | Value _ => exact engine_quote_term_frame_run laws wf mode hints legal run
  | Source _ _ => exact diagnostic_expr_run_post laws wf mode hints legal run
  | Application _ _ =>
    obtain ⟨⟨r, en₁⟩, mid, quote, run⟩ := body_bind_ok run
    have quotePost := engine_quote_term_frame_run laws wf mode hints legal quote
    obtain ⟨_, pre⟩ := body_prefix _ _ quote
    have legal₁ := allReplies_suffix (pre ▸ legal)
    cases r with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      exact quotePost
    | Ok _ =>
      obtain ⟨⟨r₁, en₂⟩, mid₂, quote, run⟩ := body_bind_ok run
      have post := quotePost.trans laws (engine_quote_term_frame_run laws quotePost.wf quotePost.mode
        (quotePost.backing.hintBasesUnpacked hints) legal₁ quote)
      obtain ⟨_, pre₂⟩ := body_prefix _ _ quote
      cases r₁ with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
        exact post
      | Ok _ =>
        obtain ⟨⟨_, _⟩, _, app, run⟩ := body_bind_ok run
        rw [Twin.Body.Kernel.term.Terms.app.eq_body] at app
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
        exact post.trans laws
          (term_node_run_post laws post.wf post.mode (allReplies_suffix (pre₂ ▸ legal₁)) app)
  | Projection _ _ _ =>
    obtain ⟨⟨r, _⟩, mid, quote, run⟩ := body_bind_ok run
    have post := engine_quote_term_frame_run laws wf mode hints legal quote
    cases r with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      exact post
    | Ok _ =>
      obtain ⟨_, pre⟩ := body_prefix _ _ quote
      obtain ⟨⟨_, _⟩, _, node, run⟩ := body_bind_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      exact post.trans laws
        (term_node_run_post laws post.wf post.mode (allReplies_suffix (pre ▸ legal)) node)

set_option hygiene false in
local macro "diagnostic_frame_step " tacticTerm:term : tactic => `(tactic| (
  obtain ⟨⟨rStep, enStep⟩, midStep, subRun, run⟩ := body_bind_ok run
  obtain ⟨_, preStep⟩ := body_prefix _ _ subRun
  replace post := post.trans laws ($tacticTerm subRun)
  replace legal := allReplies_suffix (preStep ▸ legal)
  cases rStep with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    exact post
  | Ok _ => ?_
))

private theorem build_diagnostic_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {kind : nbe.diagnostic.DiagnosticKind}
    {res : core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.build_diagnostic en kind).eval
      (Twin.Body.Kernel.nbe.diagnostic.build_diagnostic en kind).entry q = Result.ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.diagnostic.build_diagnostic.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  have post := TermFrameRunPost.of_terms laws wf mode rfl
  cases kind with
  | Mismatch _ =>
    diagnostic_frame_step (engine_quote_term_frame_run laws post.wf post.mode
      (post.backing.hintBasesUnpacked hints) legal)
    diagnostic_frame_step (engine_quote_term_frame_run laws post.wf post.mode
      (post.backing.hintBasesUnpacked hints) legal)
    diagnostic_frame_step (l014_ty_value_term_frame_run laws post.wf post.mode legal)
    diagnostic_frame_step (engine_quote_term_frame_run laws post.wf post.mode
      (post.backing.hintBasesUnpacked hints) legal)
    obtain ⟨_, _, loop, run⟩ := body_bind_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ loop
    replace legal := allReplies_suffix (pre ▸ legal)
    diagnostic_frame_step (diagnostic_expr_run_post laws post.wf post.mode
      (post.backing.hintBasesUnpacked hints) legal)
    obtain ⟨_, _, finish⟩ := bind_eq_ok (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact post
  | FunExpected _ _ | TypeExpected _ | InvalidProj _ _ =>
    diagnostic_frame_step (diagnostic_term_run_post laws post.wf post.mode
      (post.backing.hintBasesUnpacked hints) legal)
    obtain ⟨_, _, finish⟩ := bind_eq_ok (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact post
  | ExprTypeMismatch _ _ | LetTypeMismatch _ _ _ =>
    diagnostic_frame_step (engine_quote_term_frame_run laws post.wf post.mode
      (post.backing.hintBasesUnpacked hints) legal)
    diagnostic_frame_step (engine_quote_term_frame_run laws post.wf post.mode
      (post.backing.hintBasesUnpacked hints) legal)
    obtain ⟨_, _, finish⟩ := bind_eq_ok (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact post
  | AppTypeMismatch _ _ _ =>
    diagnostic_frame_step (diagnostic_term_run_post laws post.wf post.mode
      (post.backing.hintBasesUnpacked hints) legal)
    diagnostic_frame_step (l014_ty_value_term_frame_run laws post.wf post.mode legal)
    diagnostic_frame_step (engine_quote_term_frame_run laws post.wf post.mode
      (post.backing.hintBasesUnpacked hints) legal)
    diagnostic_frame_step (engine_quote_term_frame_run laws post.wf post.mode
      (post.backing.hintBasesUnpacked hints) legal)
    obtain ⟨_, _, finish⟩ := bind_eq_ok (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact post

private theorem restore_diagnostic_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {en en' : nbe.Engine} {state : nbe.diagnostic.DiagnosticState}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (run : nbe.diagnostic.Engine.restore_diagnostic_state en state = .ok en') :
    TermFrameRunPost keeps en en' := by
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at run
  cases Result.ok_injective run
  exact .of_terms laws (transferWF_of_stores wf rfl rfl rfl) ⟨mode.1, mode.2.1, fun h => by cases h⟩ rfl

private theorem take_failure_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {en en' : nbe.Engine} {failure : nbe.Failure}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (run : nbe.Engine.take_failure en = .ok (failure, en')) :
    TermFrameRunPost keeps en en' := by
  unfold nbe.Engine.take_failure at run
  dsimp only [core.option.Option.take] at run
  simp only [Aeneas.Std.uncurry_apply_pair] at run
  cases h : en.failure with
  | none => rw [h] at run; simp [core.option.Option.expect, ofOption] at run
  | some _ =>
    rw [h] at run
    dsimp only [core.option.Option.expect, ofOption] at run
    rw [bind_ok] at run
    cases Result.ok_injective run
    exact .of_terms laws (transferWF_of_stores wf rfl rfl rfl) mode rfl

private theorem source_binder_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {en : nbe.Engine} {binder : U32} {out : nbe.Fail × nbe.Engine}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (run : nbe.diagnostic.Engine.source_binder en binder = .ok out) :
    TermFrameRunPost keeps en out.2 := by
  have step := (WF.nbe.diagnostic.Engine.source_binder.teuc_wf en.t en.env en.context en binder out
    ⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩ run).2
  have fields := Rec.nbe.diagnostic.Engine.source_binder.rec_mode en.native en.wanted en.aborted en.probe
    en binder out ⟨rfl, rfl, rfl, rfl⟩ run
  exact .of_teuc laws wf step
    (mode.of_eq fields.2.1 fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2)

private abbrev ExcLoop00In :=
  alloc.vec.into_iter.IntoIter (nbe.diagnostic.DiagnosticState × nbe.V × Option U32) ×
  nbe.Engine × nbe.diagnostic.DiagnosticState × nbe.diagnostic.DiagnosticState ×
  core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail ×
  env.Environment × synthetic.Context ×
  Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
  env.Environment × synthetic.Context ×
  Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
  env.Environment × synthetic.Context

private theorem exception_binders_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {it : alloc.vec.into_iter.IntoIter (nbe.diagnostic.DiagnosticState × nbe.V × Option U32)}
    {en : nbe.Engine} {ds saved : nbe.diagnostic.DiagnosticState}
    {result : core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail}
    {e : env.Environment} {c : synthetic.Context}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode} {s4 : Slice (Array U32 2#usize)} {s5 : Slice env.DeclMeta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {res : nbe.Engine × core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0
      it en ds saved result e c s s1 s2 e1 c1 s3 s4 s5 e2 c2).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0
      it en ds saved result e c s s1 s2 e1 c1 s3 s4 s5 e2 c2).entry q = Result.ok (res, rest)) :
    TermFrameRunPost keeps en res.1 := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0.eq_body] at run
  let spec (_ : Unit) (p : ExcLoop00In) (start : Cursor pureSignature)
      (out : nbe.Engine × core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.2.1 → HasRecMode false p.2.1 → HintBasesUnpacked p.2.1.t.scope.hints →
        AllReplies (LegalReply pureClosures own) start → TermFrameRunPost keeps p.2.1 out.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ ()
    (it, en, ds, saved, result, e, c, s, s1, s2, e1, c1, s3, s4, s5, e2, c2) q res rest run).2
      wf mode hints legal
  intro _ p calls ih start out finish run
  rcases p with ⟨it, en, ds, saved, result, e, c, s, s₁, s₂, ev₁, c₁, s₃, s₄, s₅, ev₂, c₂⟩
  have consumed := fun j x q w mid r => (ih j x q w mid r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf mode hints legal
  dsimp only at run ⊢
  obtain ⟨⟨next, it'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact .of_terms laws wf mode rfl
  | some next =>
    rcases next with ⟨state, dom, binder⟩
    obtain ⟨en₁, restore, run⟩ := bind_lift_ok run
    have restored := restore_diagnostic_run_post laws wf mode restore
    obtain ⟨⟨en₂, res₁⟩, mid, step, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
    have bodyPost : TermFrameRunPost keeps en₁ en₂ := by
      cases result with
      | Ok err =>
        obtain ⟨⟨ctx, _⟩, _, step⟩ := bind_lift_ok step
        by_cases present : core.option.Option.is_some0Mut1T0 ctx = true
        · replace step := (evalWith_dite_pos present).symm.trans step
          obtain ⟨⟨r, en₃⟩, _, quote, step⟩ := bind_body_ok step
          have post := engine_quote_term_frame_run laws restored.wf restored.mode
            (restored.backing.hintBasesUnpacked hints) legal quote
          have finish := (MBody.evalWith_lift_ok step).1
          cases r with
          | Err _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
            exact post
          | Ok _ =>
            obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
            obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
            obtain ⟨_, _, finish⟩ := bind_eq_ok finish
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
            exact post
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj
            (Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg present).symm.trans step)).1)
          exact .of_terms laws restored.wf restored.mode rfl
      | Err _ =>
        obtain ⟨⟨_, en₃⟩, fail, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok step).1
        have post := binder_failure_run_post laws restored.wf restored.mode fail
        cases binder with
        | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
          exact post
        | some _ =>
          obtain ⟨⟨_, _⟩, fail, finish⟩ := bind_eq_ok finish
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
          exact post.trans laws (source_binder_run_post laws post.wf post.mode fail)
    have post := restored.trans laws bodyPost
    have tail := (ih () (it', en₂, ds, saved, res₁, e, c, s, s₁, s₂, ev₁, c₁, s₃, s₄, s₅, ev₂, c₂)
      mid out finish (MBody.evalWith_call_ok run)).2 post.wf post.mode
        (post.backing.hintBasesUnpacked hints) (allReplies_suffix (pre ▸ legal))
    exact post.trans laws tail

private theorem exception_loop_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {failure : nbe.Failure} {ev : env.Environment} {ctx : synthetic.Context}
    {err : error_ast.Error error.Diagnostic}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception_loop0 en failure ev ctx).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception_loop0 en failure ev ctx).entry q =
        Result.ok ((err, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception_loop0.eq_body] at run
  let spec (_ : Unit) (p : nbe.Engine × nbe.Failure × env.Environment × synthetic.Context)
      (start : Cursor pureSignature) (out : error_ast.Error error.Diagnostic × nbe.Engine)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.1 → HasRecMode false p.1 → HintBasesUnpacked p.1.t.scope.hints →
        AllReplies (LegalReply pureClosures own) start → TermFrameRunPost keeps p.1 out.2)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (en, failure, ev, ctx) q (err, en') rest run).2
    wf mode hints legal
  intro _ ⟨en, failure, ev, ctx⟩ calls ih start out finish run
  have consumed := fun j x q w mid r => (ih j x q w mid r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf mode hints legal
  dsimp only at run ⊢
  obtain ⟨res, mid, step, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
  have stepPost : TermFrameRunPost keeps en (match res with
    | .inl out => out.2
    | .inr out => out.1) := by
    cases failure with
    | Error _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      exact .of_terms laws wf mode rfl
    | Diagnostic pending =>
      obtain ⟨saved, _, step⟩ := bind_lift_ok step
      obtain ⟨en₁, restore, step⟩ := bind_lift_ok step
      have restored := restore_diagnostic_run_post laws wf mode restore
      obtain ⟨⟨r, en₂⟩, mid₂, build, step⟩ := bind_body_ok step
      obtain ⟨_, pre₂⟩ := body_prefix _ _ build
      have built := restored.trans laws (build_diagnostic_run_post laws restored.wf restored.mode
        (restored.backing.hintBasesUnpacked hints) legal build)
      obtain ⟨_, _, step⟩ := bind_lift_ok step
      obtain ⟨⟨en₃, r₁⟩, _, binders, step⟩ := bind_body_ok step
      have bound := built.trans laws (exception_binders_run_post laws built.wf built.mode
        (built.backing.hintBasesUnpacked hints) (allReplies_suffix (pre₂ ▸ legal)) binders)
      obtain ⟨_, restore, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok step).1
      have post := bound.trans laws (restore_diagnostic_run_post laws bound.wf bound.mode restore)
      cases r₁ with
      | Ok _ =>
        cases Result.ok_injective finish
        exact post
      | Err _ =>
        obtain ⟨⟨_, _⟩, take, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
        exact post.trans laws (take_failure_run_post laws post.wf post.mode take)
  rcases res with ⟨_, _⟩ | ⟨en₁, failure₁, ev₁, ctx₁⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    exact stepPost
  · have post := (ih () (en₁, failure₁, ev₁, ctx₁) mid out finish (MBody.evalWith_call_ok run)).2
      stepPost.wf stepPost.mode (stepPost.backing.hintBasesUnpacked hints) (allReplies_suffix (pre ▸ legal))
    exact stepPost.trans laws post

private theorem exception_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {failure : nbe.Failure} {err : error_ast.Error error.Diagnostic}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception en failure).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception en failure).entry q = .ok ((err, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception.eq_body] at run
  exact exception_loop_run_post laws wf mode hints legal run

private theorem l014_sort_level_term_frame_run
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result U32 nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.sort_level en v).eval
      (Twin.Body.Kernel.nbe.Engine.sort_level en v).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.sort_level.eq_body] at run
  have post := (l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    Engine.sort_level.index (en, v) q (res, en') rest run).2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial⟩ false ⟨mode, trivial⟩
  exact .of_teuc laws wf post.1.2 post.2.2

/-- Diagnostic verdict handling preserves any `CheckerTermFrame` relation and term backing across
both `.Ok` and `.Err` (including native-stop, `exception`, and `attach`) in recorded mode. -/
theorem verdict_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {α : Type} {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {r : core.result.Result α nbe.Fail}
    {res : core.result.Result α (error_ast.Error error.Diagnostic)}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (b : Body pureSignature (core.result.Result α (error_ast.Error error.Diagnostic) × nbe.Engine))
    (hb : b = core.result.Result.casesOn r
      (fun a => Body.lift (Result.ok (core.result.Result.Ok a, en)))
      (fun _ =>
        (Body.lift en.take_failure).bind fun a =>
          (Body.lift (nbe.Engine.impl.wanted a.2)).bind fun a_1 =>
            if core.option.Option.is_some a_1 = true then
              Body.lift do
                let d ← core.convert.IntoFrom.into error.Diagnostic.Insts.CoreConvertFromShared0Str
                  (toStr "stopped for a native verdict")
                Result.ok (core.result.Result.Err (error_ast.Error.Unsupported d), a.2)
            else
              (Twin.Body.Kernel.nbe.diagnostic.exception a.2 a.1).bind fun a =>
                (Body.lift (error.ErrorDiagnostic.local_context_mut a.1)).bind fun a_2 =>
                  Option.casesOn a_2.1
                    ((Twin.Body.Kernel.error.ErrorDiagnostic.attach (a_2.2 none) a.2.t a.2.env).bind fun a_3 =>
                      Body.lift (Result.ok (core.result.Result.Err a_3, a.2)))
                    fun val =>
                      (Body.lift (nbe.diagnostic.Engine.diagnostic_context a.2)).bind fun a_3 =>
                        (Twin.Body.Kernel.error.ErrorDiagnostic.attach
                          (a_2.2 (some { locals := a_3.locals, bound := val.bound })) a.2.t a.2.env).bind
                          fun a_4 => Body.lift (Result.ok (core.result.Result.Err a_4, a.2))))
    (run : b.eval b.entry q = Result.ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  subst hb
  cases r with
  | Ok _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    exact .of_terms laws wf mode rfl
  | Err _ =>
    obtain ⟨⟨failure, en₁⟩, take, run⟩ := body_bind_lift_ok run
    have post := take_failure_run_post laws wf mode take
    obtain ⟨wanted, _, run⟩ := body_bind_lift_ok run
    by_cases present : core.option.Option.is_some wanted = true
    · obtain ⟨_, _, finish⟩ := bind_eq_ok (body_lift_ok ((body_dite_pos present).symm.trans run)).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact post
    · replace run := (body_dite_neg present).symm.trans run
      obtain ⟨⟨err, en₂⟩, _, except, run⟩ := body_bind_ok run
      have post := post.trans laws (exception_run_post laws post.wf post.mode
        (post.backing.hintBasesUnpacked hints) legal except)
      obtain ⟨⟨ctx, _⟩, _, run⟩ := body_bind_lift_ok run
      cases ctx with
      | none =>
        obtain ⟨_, _, _, run⟩ := body_bind_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
        exact post
      | some _ =>
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, _, run⟩ := body_bind_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
        exact post

private theorem l014_infer_term_frame_run
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {check₁ : Bool} {env₁ : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.infer en check₁ env₁ e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en check₁ env₁ e).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.infer.eq_body] at run
  have post := (l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    Engine.infer.index (en, check₁, env₁, e) q (res, en') rest run).2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial, trivial, trivial⟩
      false ⟨mode, trivial, trivial, trivial⟩
  exact .of_teuc laws wf post.1.2 post.2.2

private theorem infer_term_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {check₁ : Bool} {e : U32}
    {res : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.infer_term en check₁ e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_term en check₁ e).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.infer_term.eq_body] at run
  obtain ⟨⟨inferred, en₁⟩, mid, step, run⟩ := body_bind_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ step
  have post := l014_infer_term_frame_run laws wf mode legal step
  exact post.trans laws (verdict_run_post laws post.wf post.mode (post.backing.hintBasesUnpacked hints)
    (allReplies_suffix (pre ▸ legal)) _
    (Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body en₁ inferred) run)

private theorem level_of_sort_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.level_of_sort en v).eval
      (Twin.Body.Kernel.nbe.Engine.level_of_sort en v).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.level_of_sort.eq_body] at run
  obtain ⟨⟨inferred, en₁⟩, mid, step, run⟩ := body_bind_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ step
  have post := l014_sort_level_term_frame_run laws wf mode legal step
  exact post.trans laws (verdict_run_post laws post.wf post.mode (post.backing.hintBasesUnpacked hints)
    (allReplies_suffix (pre ▸ legal)) _
    (Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body en₁ inferred) run)

/-- Inference and diagnostic readback in recorded mode preserve each relation
closed under checker term writes, including on cancellation. -/
theorem checker_infer_sort_term_frame_run
    {keeps : term.Terms → term.Terms → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (laws : CheckerTermFrame keeps)
    (wf : EvalTransferWF ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) used)
    (run : (Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry used = .ok ((res, ck'), [])) :
    TermFrameRunPost keeps ck.en ck'.en := by
  rw [Twin.Body.Kernel.check.Checker.infer_sort.eq_body] at run
  obtain ⟨⟨r, en₁⟩, mid, infer, run⟩ := body_bind_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ infer
  have post := infer_term_run_post laws wf mode hints legal infer
  have legal₁ := allReplies_suffix (pre ▸ legal)
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    exact post
  | Ok _ =>
    obtain ⟨⟨r₁, en₂⟩, mid₂, sort, run⟩ := body_bind_ok run
    obtain ⟨_, pre₂⟩ := body_prefix _ _ sort
    have post := post.trans laws (level_of_sort_run_post laws post.wf post.mode
      (post.backing.hintBasesUnpacked hints) legal₁ sort)
    obtain ⟨result, _, run⟩ := body_bind_lift_ok run
    cases result with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      exact post
    | Ok _ =>
      obtain ⟨⟨_, _⟩, _, exportRun, run⟩ := body_bind_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      exact post.trans laws
        (engine_export_level_term_frame_run laws post.wf post.mode (allReplies_suffix (pre₂ ▸ legal₁)) exportRun)

end Layered.Stateful.EvalPollSim
