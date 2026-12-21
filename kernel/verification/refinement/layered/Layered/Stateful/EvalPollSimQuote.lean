import Model.ProofParts
import Layered.Stateful.EvalPollSimSubst
import Layered.Stateful.EvalPollSimMutual
import Layered.Stateful.EvalPollSimRecMutual
import LeapRefinement.Host.Twin.Bodies.L003_1
import LeapRefinement.Host.Twin.Bodies.L005_3
import LeapRefinement.Host.Twin.Bodies.L016_1
import LeapRefinement.Host.Twin.Bodies.L017_1
import LeapRefinement.Host.Twin.Bodies.L018_1
import LeapRefinement.Host.Twin.Bodies.L019_1
import LeapRefinement.Host.Twin.Bodies.L020_1
import LeapRefinement.Host.Twin.Bodies.L021_0
import LeapRefinement.Host.Twin.Bodies.L022_0
import LeapRefinement.Host.Twin.Bodies.L022_1

/-! False-poll simulation and recorded-mode preservation for `nbe.Engine.export_level`,
`nbe.Engine.quote` (4-member mutual group `L015_1`), `nbe.diagnostic.*`, and the seven
`nbe.Engine.*` verdict wrappers (`L021_1`). -/

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host.Twin.Body.Kernel.nbe
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer Leap.Host.Accessors
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful Layered.Check
open Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.Pure
open Layered.Stateful.EvalPollSim.WF
open Layered.Stateful.EvalPollSim.Rec
open Layered.Stateful.EvalPollSim.L014
open Layered.Stateful.EvalPollSim.RecL014
open scoped Model.ProofParts

/-! ### 1. Token / `EvalTransferWF` / `HasRecMode` bridge helpers -/

theorem engineEqModToken_eq_withToken {en en₀ : nbe.Engine} (h : EngineEqModToken en en₀) :
    en₀ = withToken en₀.budget.cancel en := by
  unfold EngineEqModToken at h
  cases en₀ with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b₀ =>
  cases b₀
  rw [h]; rfl

theorem engineEqModToken_withToken_right (en : nbe.Engine) (tok₀ : limits.CancelToken) :
    EngineEqModToken en (withToken tok₀ en) := by
  unfold EngineEqModToken withToken withTokenBudget
  cases en with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b =>
  cases b; rfl

theorem EngineStepFrame.refl (en : nbe.Engine) : EngineStepFrame en en :=
  ⟨rfl, rfl, TermsPrefix.refl en.t⟩

theorem EngineStepFrame.trans {a b c : nbe.Engine}
    (h₁ : EngineStepFrame a b) (h₂ : EngineStepFrame b c) : EngineStepFrame a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₁.2.2.trans h₂.2.2⟩

theorem evalTransferWF_withTerms_levels {en : nbe.Engine} {t' : term.Terms}
    (h : EvalTransferWF en) (ht : TermsFlatWF t') (hlm : Layered.Nbe.LevelMapFlatOK t'.u) :
    EvalTransferWF { en with t := t' } :=
  { h with
    storeWF := ht.storeWF
    termLevelsWF := ht.levelsWF
    termLevelMapFlat := hlm }

private theorem staticTransferWF_of_evalTransferWF {en : nbe.Engine} (h : EvalTransferWF en) :
    StaticTransferWF en.t en.env :=
  WF.EvalTransferWF.toStatic h

private theorem teuc_of_evalTransferWF {en : nbe.Engine} (h : EvalTransferWF en) :
    TEUCFrame.holds en.t en.env en.context en :=
  ⟨rfl, rfl, rfl, h.storeLevelsWF, h.storeLevelMapFlat⟩

private theorem evalTransferWF_of_teuc_from {en en' : nbe.Engine}
    (h : EvalTransferWF en) (hteuc : TEUCFrame.holds en.t en.env en.context en') :
    EvalTransferWF en' :=
  { storeWF := hteuc.1.symm ▸ h.storeWF
    termLevelsWF := hteuc.1.symm ▸ h.termLevelsWF
    termLevelMapFlat := hteuc.1.symm ▸ h.termLevelMapFlat
    namesWF := hteuc.2.1.symm ▸ h.namesWF
    declsFlat := hteuc.2.1.symm ▸ h.declsFlat
    nameMapFlat := hteuc.2.1.symm ▸ h.nameMapFlat
    storeLevelsWF := hteuc.2.2.2.1
    storeLevelMapFlat := hteuc.2.2.2.2 }

private theorem engineStepFrame_of_teuc {en en' : nbe.Engine}
    (hteuc : TEUCFrame.holds en.t en.env en.context en') :
    EngineStepFrame en en' :=
  ⟨hteuc.2.1, hteuc.2.2.1, by rw [hteuc.1]; exact TermsPrefix.refl _⟩

theorem allFalsePolls_split {q₁ q₂ rest : Cursor pureSignature}
    (hfalse : ∀ used, q₁ = used ++ rest → AllFalsePolls used)
    (hp₁ : ∃ u₁, q₁ = u₁ ++ q₂) (hp₂ : ∃ u₂, q₂ = u₂ ++ rest) :
    (∀ u₁, q₁ = u₁ ++ q₂ → AllFalsePolls u₁) ∧ (∀ u₂, q₂ = u₂ ++ rest → AllFalsePolls u₂) := by
  obtain ⟨u₁, hu₁⟩ := hp₁
  obtain ⟨u₂, hu₂⟩ := hp₂
  have h12 : q₁ = (u₁ ++ u₂) ++ rest := by rw [hu₁, hu₂, List.append_assoc]
  have hall := hfalse (u₁ ++ u₂) h12
  have hsp : AllFalsePolls u₁ ∧ AllFalsePolls u₂ := by
    unfold AllFalsePolls at hall ⊢
    exact ⟨fun r hr => hall r (List.mem_append_left u₂ hr),
           fun r hr => hall r (List.mem_append_right u₁ hr)⟩
  refine ⟨fun u₁' hu₁' => ?_, fun u₂' hu₂' => ?_⟩
  · have : u₁' = u₁ := List.append_cancel_right (hu₁'.symm.trans hu₁)
    subst this; exact hsp.1
  · have : u₂' = u₂ := List.append_cancel_right (hu₂'.symm.trans hu₂)
    subst this; exact hsp.2

private theorem bind_ok_and {α β : Type} {f : Result α} {g : α → Result β}
    {a : α} {b : β} {P : α → Prop} {Q : Prop}
    (h1 : f = Result.ok a ∧ P a) (h2 : P a → g a = Result.ok b ∧ Q) :
    (Aeneas.Std.bind f g) = Result.ok b ∧ Q := by
  rw [h1.1, bind_ok]; exact h2 h1.2

private theorem verified_level_store_intern_extends_q
    {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {node : level_ast.Univ} {r : Option U32}
    (hw : ArenaWF source)
    (h : verified_level_store.intern source hints node = Result.ok (r, source', hints')) :
    ArenaWF source' ∧ ArenaExtends source source' := by
  unfold verified_level_store.intern at h
  obtain ⟨length, hl, h⟩ := bind_eq_ok h
  have hlen' := arena_len_of_bounded hw.bounded hl
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  have hpush_branch :
      ((if length = core.num.Usize.MAX then Result.ok (none, source, hints)
        else do
          let i ← lift (UScalar.cast .Usize core.num.U32.MAX)
          if length > i then Result.ok (none, source, hints)
          else do
            let index ← lift (UScalar.cast .U32 length)
            let source1 ← verified_arena.Arena.push source node
            let hints1 ← verified_interner.Interner.insert
              level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
              level_ast.Univ.Insts.Leap_kernelStorageStableHash
              level_ast.Univ.Insts.CoreCloneClone
              PairUnivU32.Insts.Leap_kernelStoragePageRecord hints node index
            Result.ok (some index, source1, hints1)) :
        Result (Option U32 × verified_arena.Arena level_ast.Univ × verified_interner.Interner level_ast.Univ U32)) =
      Result.ok (r, source', hints') →
      ArenaWF source' ∧ ArenaExtends source source' := by
    intro hp
    by_cases hm : length = core.num.Usize.MAX
    · rw [ite_eq_left hm] at hp; cases Result.ok_injective hp; exact ⟨hw, ArenaExtends.refl _⟩
    · rw [ite_eq_right hm] at hp
      obtain ⟨i, _, hp⟩ := bind_eq_ok hp
      by_cases hg : length > i
      · rw [ite_eq_left hg] at hp; cases Result.ok_injective hp; exact ⟨hw, ArenaExtends.refl _⟩
      · rw [ite_eq_right hg] at hp
        obtain ⟨_, _, hp⟩ := bind_eq_ok hp
        obtain ⟨source1, hpush, hp⟩ := bind_eq_ok hp
        obtain ⟨_, _, hp⟩ := bind_eq_ok hp
        cases Result.ok_injective hp
        have hlt : arenaLen source < Usize.max := by
          rw [← hlen']
          have hmax : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
          have hle : length.val ≤ Usize.max := by scalar_tac
          have hne : length.val ≠ Usize.max := fun heq =>
            hm (UScalar.eq_of_val_eq (heq.trans hmax.symm))
          omega
        have hres := arena_push_wf hw hlt hpush
        exact ⟨hres.1, hres.2.1⟩
  by_cases hc : b = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      simp only at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inl _ => simp only at h; exact hpush_branch h
      | inr _ => simp at hs
    | some _ =>
      simp only at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inl _ => simp only at h; exact hpush_branch h
      | inr v =>
        simp only at h
        cases Result.ok_injective h
        have hv : source' = source := by
          simp only [lift, bind_ok] at hs
          obtain ⟨o1, -, hs⟩ := bind_eq_ok hs
          cases o1 with
          | none => simp at hs
          | some old =>
            simp only [Aeneas.Std.bind_assoc] at hs
            obtain ⟨b1, -, hs⟩ := bind_eq_ok hs
            by_cases hb1 : b1 = true
            · simp only [hb1, ↓reduceIte, bind_ok] at hs; cases Result.ok_injective hs; rfl
            · simp [hb1] at hs
        subst hv; exact ⟨hw, ArenaExtends.refl _⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h; exact ⟨hw, ArenaExtends.refl _⟩

/-! ### 2. `L014_0` single-member false-poll + `HasRecMode` specializations -/

theorem l014_eval_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.eval (withToken tok₀ en) env1 e = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.eval.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.eval.index (en, env1, e)
    q rest (res, en') hleg hfalse ⟨hte, trivial, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.eval.index (en, env1, e)
    q (res, en') rest run).2 hleg ⟨hte, trivial, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial, trivial⟩).2.2⟩

theorem l014_whnf_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Twin.Body.Kernel.nbe.Engine.whnf en v).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.whnf (withToken tok₀ en) v = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.whnf.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.whnf.index (en, v)
    q rest (res, en') hleg hfalse ⟨hte, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.whnf.index (en, v)
    q (res, en') rest run).2 hleg ⟨hte, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial⟩).2.2⟩

private theorem l014_infer_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.infer en check1 env1 e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en check1 env1 e).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.infer (withToken tok₀ en) check1 env1 e = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.infer.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.infer.index (en, check1, env1, e)
    q rest (res, en') hleg hfalse ⟨hte, trivial, trivial, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.infer.index (en, check1, env1, e)
    q (res, en') rest run).2 hleg ⟨hte, trivial, trivial, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial, trivial, trivial⟩).2.2⟩

private theorem l014_step_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {eager : Bool}
    {res : core.result.Result (Option nbe.V) nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.step en v eager).eval
      (Twin.Body.Kernel.nbe.Engine.step en v eager).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.step (withToken tok₀ en) v eager = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.step.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.step.index (en, v, eager)
    q rest (res, en') hleg hfalse ⟨hte, trivial, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.step.index (en, v, eager)
    q (res, en') rest run).2 hleg ⟨hte, trivial, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial, trivial⟩).2.2⟩

private theorem l014_conv_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {x y : nbe.V}
    {res : core.result.Result Bool nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.conv en x y).eval
      (Twin.Body.Kernel.nbe.Engine.conv en x y).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.conv (withToken tok₀ en) x y = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.conv.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.conv.index (en, x, y)
    q rest (res, en') hleg hfalse ⟨hte, trivial, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.conv.index (en, x, y)
    q (res, en') rest run).2 hleg ⟨hte, trivial, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial, trivial⟩).2.2⟩

private theorem l014_static_proof_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result (Option Bool) nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.static_proof en v).eval
      (Twin.Body.Kernel.nbe.Engine.static_proof en v).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.static_proof (withToken tok₀ en) v = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.static_proof.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.static_proof.index (en, v)
    q rest (res, en') hleg hfalse ⟨hte, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.static_proof.index (en, v)
    q (res, en') rest run).2 hleg ⟨hte, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial⟩).2.2⟩

private theorem l014_infer_for_conv_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result Unit nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.infer_for_conv en v).eval
      (Twin.Body.Kernel.nbe.Engine.infer_for_conv en v).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.infer_for_conv (withToken tok₀ en) v = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.infer_for_conv.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.infer_for_conv.index (en, v)
    q rest (res, en') hleg hfalse ⟨hte, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.infer_for_conv.index (en, v)
    q (res, en') rest run).2 hleg ⟨hte, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial⟩).2.2⟩

private theorem conv_entry_step_rec
    {own : Option InputId} {strict : Bool}
    {In : Unit → Type} {Out : Unit → Type}
    {calls : ∀ i : Unit, In i → Core pureSignature (Out i)}
    {self1 : nbe.Engine} {v : nbe.V} {b1 : Bool}
    {mkNext : nbe.Engine → nbe.V → nbe.Engine × nbe.V × nbe.V × env.Environment × synthetic.Context}
    {s : _root_.Sum nbe.Engine (_root_.Sum (nbe.Engine × nbe.V × nbe.V × env.Environment × synthetic.Context)
      ((core.result.Result Bool nbe.Fail) × nbe.Engine))}
    {mid0 mid1 : Cursor pureSignature}
    (hwf1 : EvalTransferWF self1) (hm1 : HasRecMode strict self1)
    (hleg0 : AllReplies (LegalReply pureClosures own) mid0)
    (hMk : ∀ e r, (mkNext e r).1 = e)
    (hstep : (if b1 = true then
      (MBody.lift self1.view).bind fun v2 =>
        (MBody.lift (v2.reducible self1.context v)).bind fun b2 =>
          if b2 = true then
            (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.step self1 v false)).bind fun a =>
              MBody.lift (match a.1 with
                | core.result.Result.Ok val1 =>
                  match val1 with
                  | none => Result.ok (Sum.inl a.2)
                  | some r2 => Result.ok (Sum.inr (Sum.inl (mkNext a.2 r2)))
                | core.result.Result.Err e1 => Result.ok (Sum.inr (Sum.inr (core.result.Result.Err e1, a.2))))
          else MBody.lift (Result.ok (Sum.inl self1))
      else MBody.lift (Result.ok (Sum.inl self1))).evalWith calls
        (if b1 = true then
          (MBody.lift self1.view).bind fun v2 =>
            (MBody.lift (v2.reducible self1.context v)).bind fun b2 =>
              if b2 = true then
                (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.step self1 v false)).bind fun a =>
                  MBody.lift (match a.1 with
                    | core.result.Result.Ok val1 =>
                      match val1 with
                      | none => Result.ok (Sum.inl a.2)
                      | some r2 => Result.ok (Sum.inr (Sum.inl (mkNext a.2 r2)))
                    | core.result.Result.Err e1 => Result.ok (Sum.inr (Sum.inr (core.result.Result.Err e1, a.2))))
              else MBody.lift (Result.ok (Sum.inl self1))
          else MBody.lift (Result.ok (Sum.inl self1))).entry mid0 = Result.ok (s, mid1)) :
    s.elim (fun self2 => EvalTransferWF self2 ∧ EngineStepFrame self1 self2 ∧ HasRecMode strict self2)
      (fun s' => s'.elim (fun t => EvalTransferWF t.1 ∧ EngineStepFrame self1 t.1 ∧ HasRecMode strict t.1)
        (fun p => EvalTransferWF p.2 ∧ EngineStepFrame self1 p.2 ∧ HasRecMode strict p.2)) := by
  cases b1 with
  | false =>
    cases Result.ok_injective (MBody.evalWith_lift_ok hstep).1
    exact ⟨hwf1, EngineStepFrame.refl _, hm1⟩
  | true =>
    obtain ⟨_, _, hstep⟩ := bind_lift_ok hstep
    obtain ⟨b2, _, hstep⟩ := bind_lift_ok hstep
    cases b2 with
    | false =>
      cases Result.ok_injective (MBody.evalWith_lift_ok hstep).1
      exact ⟨hwf1, EngineStepFrame.refl _, hm1⟩
    | true =>
      obtain ⟨⟨r1, self2⟩, _, stRun, hstep⟩ := bind_body_ok hstep
      rw [Twin.Body.Kernel.nbe.Engine.step.eq_body] at stRun
      have hst := (l014_rec_uncond own self1.t self1.env self1.context
        (staticTransferWF_of_evalTransferWF hwf1) Engine.step.index (self1, v, false)
        mid0 (r1, self2) _ stRun).2 hleg0 ⟨teuc_of_evalTransferWF hwf1, trivial, trivial⟩
        strict ⟨hm1, trivial, trivial⟩
      have hwf2 := evalTransferWF_of_teuc_from hwf1 hst.1.2
      have hfr2 := engineStepFrame_of_teuc hst.1.2
      have hm2 : HasRecMode strict self2 := hst.2.2
      cases r1 with
      | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok hstep).1; exact ⟨hwf2, hfr2, hm2⟩
      | Ok o1 =>
        cases o1 with
        | none => cases Result.ok_injective (MBody.evalWith_lift_ok hstep).1; exact ⟨hwf2, hfr2, hm2⟩
        | some r2 =>
          cases Result.ok_injective (MBody.evalWith_lift_ok hstep).1
          dsimp only [Sum.elim]
          rw [hMk self2 r2]; exact ⟨hwf2, hfr2, hm2⟩

theorem conv_entry_rec_uncond
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {x y : nbe.V}
    {res : core.result.Result Bool nbe.Fail}
    (strict : Bool)
    (hwf : EvalTransferWF en)
    (hmode : HasRecMode strict en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.conv_entry en x y).eval
      (Twin.Body.Kernel.nbe.Engine.conv_entry en x y).entry q = Result.ok ((res, en'), rest)) :
    EvalTransferWF en' ∧ EngineStepFrame en en' ∧ HasRecMode strict en' := by
  rw [Twin.Body.Kernel.nbe.Engine.conv_entry.eq_body] at run
  rw [Twin.Body.Kernel.nbe.Engine.conv_entry_loop.eq_body] at run
  let spec (_ : Unit) (p : nbe.Engine × nbe.V × nbe.V × env.Environment × synthetic.Context)
      (start : Cursor pureSignature) (out : core.result.Result Bool nbe.Fail × nbe.Engine)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.1 → HasRecMode strict p.1 → AllReplies (LegalReply pureClosures own) start →
        EvalTransferWF out.2 ∧ EngineStepFrame p.1 out.2 ∧ HasRecMode strict out.2)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (en, x, y, en.env, en.context) q (res, en') rest run).2
    hwf hmode hleg
  intro _ p calls ih start value finish run
  rcases p with ⟨self, x, y, e, c⟩
  rcases value with ⟨rv, en_out⟩
  have consumed := fun j a q w mid d => (ih j a q w mid d).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hwf hmode hleg
  dsimp only at run ⊢
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  cases b with
  | true =>
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨hwf, EngineStepFrame.refl _, hmode⟩
  | false =>
    obtain ⟨⟨r0, self1⟩, mid0, scRun, run⟩ := bind_body_ok run
    obtain ⟨_, pre0⟩ := body_prefix _ _ scRun
    have hleg0 := allReplies_suffix (pre0 ▸ hleg)
    obtain ⟨hte1, hrec1⟩ := Rec.nbe.Engine.same_closure.ext_rec (staticTransferWF_of_evalTransferWF hwf) strict
      (teuc_of_evalTransferWF hwf) hmode hleg scRun
    have hwf1 := evalTransferWF_of_teuc_from hwf hte1.2
    have hfr1 := engineStepFrame_of_teuc hte1.2
    have hm1 : HasRecMode strict self1 := hrec1.2
    cases r0 with
    | Err _ =>
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨hwf1, hfr1, hm1⟩
    | Ok val0 =>
      cases val0 with
      | true =>
        have fin := (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨hwf1, hfr1, hm1⟩
      | false =>
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨b1, _, run⟩ := bind_lift_ok run
        obtain ⟨s, mid1, step1, run⟩ := MBody.evalWith_bind_ok run
        obtain ⟨_, pre1⟩ := member_prefix consumed _ _ step1
        have hleg1 := allReplies_suffix (pre1 ▸ hleg0)
        have hs1 := conv_entry_step_rec (mkNext := fun e1 r2 => (e1, r2, y, e, c))
          hwf1 hm1 hleg0 (fun _ _ => rfl) step1
        cases s with
        | inr s1 =>
          cases s1 with
          | inr p =>
            have fin := (MBody.evalWith_lift_ok run).1
            cases Result.ok_injective fin
            exact ⟨hs1.1, hfr1.trans hs1.2.1, hs1.2.2⟩
          | inl t =>
            rcases t with ⟨e1, v2, v3, e2, c1⟩
            obtain ⟨hwf', hfr', hm'⟩ :=
              (ih () (e1, v2, v3, e2, c1) mid1 (rv, en_out) finish (MBody.evalWith_call_ok run)).2
                hs1.1 hs1.2.2 hleg1
            exact ⟨hwf', (hfr1.trans hs1.2.1).trans hfr', hm'⟩
        | inl self2 =>
          obtain ⟨hwf2, hfr12, hm2⟩ := hs1
          have hfr2 := hfr1.trans hfr12
          clear scRun step1
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨b2, _, run⟩ := bind_lift_ok run
          obtain ⟨s1, mid2, step2, run⟩ := MBody.evalWith_bind_ok run
          obtain ⟨_, pre2⟩ := member_prefix consumed _ _ step2
          have hleg2 := allReplies_suffix (pre2 ▸ hleg1)
          have hs2 := conv_entry_step_rec (mkNext := fun e1 r2 => (e1, x, r2, e, c))
            hwf2 hm2 hleg1 (fun _ _ => rfl) step2
          cases s1 with
          | inr s2 =>
            cases s2 with
            | inr p =>
              have fin := (MBody.evalWith_lift_ok run).1
              cases Result.ok_injective fin
              exact ⟨hs2.1, hfr2.trans hs2.2.1, hs2.2.2⟩
            | inl t =>
              rcases t with ⟨e1, v4, v5, e2, c1⟩
              obtain ⟨hwf', hfr', hm'⟩ :=
                (ih () (e1, v4, v5, e2, c1) mid2 (rv, en_out) finish (MBody.evalWith_call_ok run)).2
                  hs2.1 hs2.2.2 hleg2
              exact ⟨hwf', (hfr2.trans hs2.2.1).trans hfr', hm'⟩
          | inl self3 =>
            obtain ⟨hwf3, hfr23, hm3⟩ := hs2
            have hfr3 := hfr2.trans hfr23
            clear step2
            have finishConv : ∀ {eCur qCur}, EvalTransferWF eCur → EngineStepFrame self eCur →
                HasRecMode strict eCur → AllReplies (LegalReply pureClosures own) qCur →
                (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.conv eCur x y)).evalWith calls
                  (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.conv eCur x y)).entry qCur =
                    Result.ok ((rv, en_out), finish) →
                EvalTransferWF en_out ∧ EngineStepFrame self en_out ∧ HasRecMode strict en_out := by
              intro eCur qCur hwfC hfrC hmC hlegC hcv
              have hcv' := MBody.evalWith_ofBody_ok hcv
              rw [Twin.Body.Kernel.nbe.Engine.conv.eq_body] at hcv'
              have hres := (l014_rec_uncond own eCur.t eCur.env eCur.context
                (staticTransferWF_of_evalTransferWF hwfC) Engine.conv.index (eCur, x, y)
                qCur (rv, en_out) finish hcv').2 hlegC ⟨teuc_of_evalTransferWF hwfC, trivial, trivial⟩
                strict ⟨hmC, trivial, trivial⟩
              exact ⟨evalTransferWF_of_teuc_from hwfC hres.1.2,
                hfrC.trans (engineStepFrame_of_teuc hres.1.2), hres.2.2⟩
            obtain ⟨⟨b3, self4⟩, mid3, soaRun, run⟩ := bind_body_ok run
            obtain ⟨_, pre3⟩ := body_prefix _ _ soaRun
            have hleg3 := allReplies_suffix (pre3 ▸ hleg2)
            obtain ⟨hte4, hrec4⟩ := Rec.nbe.Engine.same_opaque_atom.ext_rec
              (staticTransferWF_of_evalTransferWF hwf3) strict (teuc_of_evalTransferWF hwf3) hm3 hleg2 soaRun
            have hwf4 := evalTransferWF_of_teuc_from hwf3 hte4.2
            have hfr4 := hfr3.trans (engineStepFrame_of_teuc hte4.2)
            have hm4 : HasRecMode strict self4 := hrec4.2
            cases b3 with
            | true => exact finishConv hwf4 hfr4 hm4 hleg3 run
            | false =>
              obtain ⟨⟨r1, self5⟩, mid4, c1Run, run⟩ := bind_body_ok run
              obtain ⟨_, pre4⟩ := body_prefix _ _ c1Run
              have hleg4 := allReplies_suffix (pre4 ▸ hleg3)
              obtain ⟨hte5, hrec5⟩ := Rec.nbe.Engine.check_proj_opaque.ext_rec
                (staticTransferWF_of_evalTransferWF hwf4) strict (teuc_of_evalTransferWF hwf4) hm4 hleg3 c1Run
              have hwf5 := evalTransferWF_of_teuc_from hwf4 hte5.2
              have hfr5 := hfr4.trans (engineStepFrame_of_teuc hte5.2)
              have hm5 : HasRecMode strict self5 := hrec5.2
              cases r1 with
              | Err _ =>
                have fin := (MBody.evalWith_lift_ok run).1
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
                exact ⟨hwf5, hfr5, hm5⟩
              | Ok _ =>
                obtain ⟨⟨r2, self6⟩, mid5, c2Run, run⟩ := bind_body_ok run
                obtain ⟨_, pre5⟩ := body_prefix _ _ c2Run
                have hleg5 := allReplies_suffix (pre5 ▸ hleg4)
                obtain ⟨hte6, hrec6⟩ := Rec.nbe.Engine.check_proj_opaque.ext_rec
                  (staticTransferWF_of_evalTransferWF hwf5) strict (teuc_of_evalTransferWF hwf5) hm5 hleg4 c2Run
                have hwf6 := evalTransferWF_of_teuc_from hwf5 hte6.2
                have hfr6 := hfr5.trans (engineStepFrame_of_teuc hte6.2)
                have hm6 : HasRecMode strict self6 := hrec6.2
                cases r2 with
                | Err _ =>
                  have fin := (MBody.evalWith_lift_ok run).1
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
                  exact ⟨hwf6, hfr6, hm6⟩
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
                  | true => exact finishConv hwf6 hfr6 hm6 hleg5 run
                  | false =>
                    obtain ⟨_, _, run⟩ := bind_lift_ok run
                    obtain ⟨b5, _, run⟩ := bind_lift_ok run
                    cases b5 with
                    | true => exact finishConv hwf6 hfr6 hm6 hleg5 run
                    | false =>
                      obtain ⟨⟨r3, self7⟩, mid6, spRun, run⟩ := bind_body_ok run
                      obtain ⟨_, pre6⟩ := body_prefix _ _ spRun
                      have hleg6 := allReplies_suffix (pre6 ▸ hleg5)
                      rw [Twin.Body.Kernel.nbe.Engine.static_proof.eq_body] at spRun
                      have hsp := (l014_rec_uncond own self6.t self6.env self6.context
                        (staticTransferWF_of_evalTransferWF hwf6) Engine.static_proof.index (self6, x)
                        mid5 (r3, self7) mid6 spRun).2 hleg5 ⟨teuc_of_evalTransferWF hwf6, trivial⟩
                        strict ⟨hm6, trivial⟩
                      have hwf7 := evalTransferWF_of_teuc_from hwf6 hsp.1.2
                      have hfr7 := hfr6.trans (engineStepFrame_of_teuc hsp.1.2)
                      have hm7 : HasRecMode strict self7 := hsp.2.2
                      cases r3 with
                      | Err _ =>
                        have fin := (MBody.evalWith_lift_ok run).1
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
                        exact ⟨hwf7, hfr7, hm7⟩
                      | Ok _ =>
                        clear c1Run c2Run spRun
                        obtain ⟨b6, _, run⟩ := bind_lift_ok run
                        cases b6 with
                        | false => exact finishConv hwf7 hfr7 hm7 hleg6 run
                        | true =>
                          obtain ⟨⟨r4, self8⟩, mid7, ifcRun, run⟩ := bind_body_ok run
                          obtain ⟨_, pre7⟩ := body_prefix _ _ ifcRun
                          have hleg7 := allReplies_suffix (pre7 ▸ hleg6)
                          rw [Twin.Body.Kernel.nbe.Engine.infer_for_conv.eq_body] at ifcRun
                          have hifc := (l014_rec_uncond own self7.t self7.env self7.context
                            (staticTransferWF_of_evalTransferWF hwf7) Engine.infer_for_conv.index (self7, x)
                            mid6 (r4, self8) mid7 ifcRun).2 hleg6 ⟨teuc_of_evalTransferWF hwf7, trivial⟩
                            strict ⟨hm7, trivial⟩
                          have hwf8 := evalTransferWF_of_teuc_from hwf7 hifc.1.2
                          have hfr8 := hfr7.trans (engineStepFrame_of_teuc hifc.1.2)
                          have hm8 : HasRecMode strict self8 := hifc.2.2
                          cases r4 with
                          | Err _ =>
                            have fin := (MBody.evalWith_lift_ok run).1
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
                            exact ⟨hwf8, hfr8, hm8⟩
                          | Ok _ => exact finishConv hwf8 hfr8 hm8 hleg7 run

private theorem l014_conv_entry_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {x y : nbe.V}
    {res : core.result.Result Bool nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.conv_entry en x y).eval
      (Twin.Body.Kernel.nbe.Engine.conv_entry en x y).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.conv_entry (withToken tok₀ en) x y = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  have hrecAll : ∀ strict, HasRecMode strict en → HasRecMode strict en' :=
    fun strict hm => (conv_entry_rec_uncond strict hwf hm hleg run).2.2
  rw [Twin.Body.Kernel.nbe.Engine.conv_entry.eq_body] at run
  rw [Twin.Body.Kernel.nbe.Engine.conv_entry_loop.eq_body] at run
  let spec (_ : Unit) (p : nbe.Engine × nbe.V × nbe.V × env.Environment × synthetic.Context)
      (start : Cursor pureSignature) (out : core.result.Result Bool nbe.Fail × nbe.Engine)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.1 → AllReplies (LegalReply pureClosures own) start →
        (∀ used, start = used ++ finish → AllFalsePolls used) →
        nbe.Engine.conv_entry_loop (withToken tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 =
          Result.ok (out.1, withToken tok₀ out.2) ∧
          EvalTransferWF out.2 ∧ EngineStepFrame p.1 out.2)
  have hmain := (Body.mutual_spec (spec := spec) _ ?_ () (en, x, y, en.env, en.context) q (res, en') rest run).2
    hwf hleg hfalse
  · exact ⟨hmain.1, hmain.2.1, hmain.2.2, hrecAll⟩
  intro _ p calls ih start value finish run
  rcases p with ⟨self, x, y, e, c⟩
  rcases value with ⟨rv, en_out⟩
  have consumed := fun j a q w mid d => (ih j a q w mid d).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hwf hleg hfalse
  dsimp only at run ⊢
  rw [nbe.Engine.conv_entry_loop.eq_def]
  obtain ⟨b, hb, run⟩ := bind_lift_ok run
  rw [hb, bind_ok]
  cases b with
  | true =>
    rw [ite_eq_left rfl]
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf, EngineStepFrame.refl _⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    obtain ⟨⟨r0, self1⟩, mid0, scRun, run⟩ := bind_body_ok run
    obtain ⟨_, pre0⟩ := body_prefix _ _ scRun
    have hsp0 := allFalsePolls_split hfalse ⟨_, pre0⟩ (member_prefix consumed _ _ run)
    have hleg0 := allReplies_suffix (pre0 ▸ hleg)
    obtain ⟨scSrc, hte1⟩ := Mutual.nbe.Engine.same_closure.ext_sim
      (staticTransferWF_of_evalTransferWF hwf) tok₀ (teuc_of_evalTransferWF hwf) hleg hsp0.1 scRun
    have hwf1 := evalTransferWF_of_teuc_from hwf hte1.2
    have hfr1 := engineStepFrame_of_teuc hte1.2
    rw [show (withToken tok₀ self).same_closure x y = Result.ok (r0, withToken tok₀ self1) from scSrc, bind_ok]
    rw [Aeneas.Std.uncurry_apply_pair]
    cases r0 with
    | Err _ =>
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf1, hfr1⟩
    | Ok val0 =>
      dsimp only
      cases val0 with
      | true =>
        rw [ite_eq_left rfl]
        have fin := (MBody.evalWith_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨rfl, hwf1, hfr1⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        obtain ⟨vw1, hvw1, run⟩ := bind_lift_ok run
        obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
        obtain ⟨b1, hb1, run⟩ := bind_lift_ok run
        rw [show nbe.Engine.view (withToken tok₀ self1) = Result.ok vw1 from by rw [engine_view_tok]; exact hvw1,
          bind_ok, hv1, bind_ok, hb1, bind_ok]
        obtain ⟨s, mid1, step1, run⟩ := MBody.evalWith_bind_ok run
        have hp1 := member_prefix consumed _ _ step1
        have hp2 := member_prefix consumed _ _ run
        have hsp1 := allFalsePolls_split hsp0.2 hp1 hp2
        obtain ⟨_, pre1⟩ := hp1
        have hleg1 := allReplies_suffix (pre1 ▸ hleg0)
        let sTok : _root_.Sum nbe.Engine (_root_.Sum (nbe.Engine × nbe.V × nbe.V × env.Environment × synthetic.Context)
            ((core.result.Result Bool nbe.Fail) × nbe.Engine)) :=
          s.elim (fun e2 => Sum.inl (withToken tok₀ e2))
            (fun s' => s'.elim (fun t => Sum.inr (Sum.inl (withToken tok₀ t.1, t.2)))
              (fun p => Sum.inr (Sum.inr (p.1, withToken tok₀ p.2))))
        refine bind_ok_and (a := sTok)
          (P := fun _ => s.elim (fun self2 => EvalTransferWF self2 ∧ EngineStepFrame self1 self2)
            (fun s' => s'.elim (fun t => EvalTransferWF t.1 ∧ EngineStepFrame self1 t.1)
              (fun p => EvalTransferWF p.2 ∧ EngineStepFrame self1 p.2))) ?_ (fun hs1 => ?_)
        · clear run
          cases b1 with
          | false =>
            rw [ite_eq_right Bool.false_ne_true]
            have fin := (MBody.evalWith_lift_ok step1).1
            cases Result.ok_injective fin
            exact ⟨rfl, hwf1, EngineStepFrame.refl _⟩
          | true =>
            rw [ite_eq_left rfl]
            obtain ⟨vw2, hvw2, step1⟩ := bind_lift_ok step1
            obtain ⟨b2, hb2, step1⟩ := bind_lift_ok step1
            cases Result.ok_injective (hvw2.symm.trans hvw1)
            change vw1.reducible (withToken tok₀ self1).context x = Result.ok b2 at hb2
            rw [bind_ok, hb2, bind_ok]
            cases b2 with
            | false =>
              rw [ite_eq_right Bool.false_ne_true]
              have fin := (MBody.evalWith_lift_ok step1).1
              cases Result.ok_injective fin
              exact ⟨rfl, hwf1, EngineStepFrame.refl _⟩
            | true =>
              rw [ite_eq_left rfl]
              obtain ⟨⟨r1, self2⟩, midS1, stRun, step1⟩ := bind_body_ok step1
              obtain ⟨_, preS1⟩ := body_prefix _ _ stRun
              have hspS1 := allFalsePolls_split hsp1.1 ⟨_, preS1⟩ (member_prefix consumed _ _ step1)
              obtain ⟨stSrc, hwf2, hfr2, _⟩ := l014_step_false_poll_gen tok₀ hwf1 hleg0 hspS1.1 stRun
              rw [show (withToken tok₀ self1).step x false = Result.ok (r1, withToken tok₀ self2) from stSrc, bind_ok]
              rw [Aeneas.Std.uncurry_apply_pair]
              cases r1 with
              | Err _ =>
                have fin := (MBody.evalWith_lift_ok step1).1
                cases Result.ok_injective fin
                exact ⟨rfl, hwf2, hfr2⟩
              | Ok o1 =>
                cases o1 with
                | none =>
                  have fin := (MBody.evalWith_lift_ok step1).1
                  cases Result.ok_injective fin
                  exact ⟨rfl, hwf2, hfr2⟩
                | some _ =>
                  have fin := (MBody.evalWith_lift_ok step1).1
                  cases Result.ok_injective fin
                  exact ⟨rfl, hwf2, hfr2⟩
        · cases s with
          | inr s1 =>
            cases s1 with
            | inr p =>
              rcases p with ⟨r', e2⟩
              dsimp only [sTok, Sum.elim]
              have fin := (MBody.evalWith_lift_ok run).1
              cases Result.ok_injective fin
              exact ⟨rfl, hs1.1, hfr1.trans hs1.2⟩
            | inl t =>
              rcases t with ⟨e2, v2, v3, e', c'⟩
              dsimp only [sTok, Sum.elim]
              obtain ⟨src', hwf', hfr'⟩ :=
                (ih () (e2, v2, v3, e', c') mid1 (rv, en_out) finish (MBody.evalWith_call_ok run)).2
                  hs1.1 hleg1 hsp1.2
              exact ⟨src', hwf', (hfr1.trans hs1.2).trans hfr'⟩
          | inl self2 =>
            dsimp only [sTok, Sum.elim]
            obtain ⟨hwf2, hfr12⟩ := hs1
            have hfr2 := hfr1.trans hfr12
            obtain ⟨vw3, hvw3, run⟩ := bind_lift_ok run
            obtain ⟨v3, hv3, run⟩ := bind_lift_ok run
            obtain ⟨b2, hb2, run⟩ := bind_lift_ok run
            rw [show nbe.Engine.view (withToken tok₀ self2) = Result.ok vw3 from by rw [engine_view_tok]; exact hvw3,
              bind_ok, hv3, bind_ok, hb2, bind_ok]
            obtain ⟨s1, mid2, step2, run⟩ := MBody.evalWith_bind_ok run
            have hp3 := member_prefix consumed _ _ step2
            have hp4 := member_prefix consumed _ _ run
            have hsp2 := allFalsePolls_split hsp1.2 hp3 hp4
            obtain ⟨_, pre2⟩ := hp3
            have hleg2 := allReplies_suffix (pre2 ▸ hleg1)
            let s1Tok : _root_.Sum nbe.Engine (_root_.Sum (nbe.Engine × nbe.V × nbe.V × env.Environment × synthetic.Context)
                ((core.result.Result Bool nbe.Fail) × nbe.Engine)) :=
              s1.elim (fun e3 => Sum.inl (withToken tok₀ e3))
                (fun s' => s'.elim (fun t => Sum.inr (Sum.inl (withToken tok₀ t.1, t.2)))
                  (fun p => Sum.inr (Sum.inr (p.1, withToken tok₀ p.2))))
            refine bind_ok_and (a := s1Tok)
              (P := fun _ => s1.elim (fun self3 => EvalTransferWF self3 ∧ EngineStepFrame self2 self3)
                (fun s' => s'.elim (fun t => EvalTransferWF t.1 ∧ EngineStepFrame self2 t.1)
                  (fun p => EvalTransferWF p.2 ∧ EngineStepFrame self2 p.2))) ?_ (fun hs2 => ?_)
            · clear run
              cases b2 with
              | false =>
                rw [ite_eq_right Bool.false_ne_true]
                have fin := (MBody.evalWith_lift_ok step2).1
                cases Result.ok_injective fin
                exact ⟨rfl, hwf2, EngineStepFrame.refl _⟩
              | true =>
                rw [ite_eq_left rfl]
                obtain ⟨vw4, hvw4, step2⟩ := bind_lift_ok step2
                obtain ⟨b3, hb3, step2⟩ := bind_lift_ok step2
                cases Result.ok_injective (hvw4.symm.trans hvw3)
                change vw3.reducible (withToken tok₀ self2).context y = Result.ok b3 at hb3
                rw [bind_ok, hb3, bind_ok]
                cases b3 with
                | false =>
                  rw [ite_eq_right Bool.false_ne_true]
                  have fin := (MBody.evalWith_lift_ok step2).1
                  cases Result.ok_injective fin
                  exact ⟨rfl, hwf2, EngineStepFrame.refl _⟩
                | true =>
                  rw [ite_eq_left rfl]
                  obtain ⟨⟨r1, self3⟩, midS2, stRun, step2⟩ := bind_body_ok step2
                  obtain ⟨_, preS2⟩ := body_prefix _ _ stRun
                  have hspS2 := allFalsePolls_split hsp2.1 ⟨_, preS2⟩ (member_prefix consumed _ _ step2)
                  obtain ⟨stSrc, hwf3, hfr3, _⟩ := l014_step_false_poll_gen tok₀ hwf2 hleg1 hspS2.1 stRun
                  rw [show (withToken tok₀ self2).step y false = Result.ok (r1, withToken tok₀ self3) from stSrc, bind_ok]
                  rw [Aeneas.Std.uncurry_apply_pair]
                  cases r1 with
                  | Err _ =>
                    have fin := (MBody.evalWith_lift_ok step2).1
                    cases Result.ok_injective fin
                    exact ⟨rfl, hwf3, hfr3⟩
                  | Ok o1 =>
                    cases o1 with
                    | none =>
                      have fin := (MBody.evalWith_lift_ok step2).1
                      cases Result.ok_injective fin
                      exact ⟨rfl, hwf3, hfr3⟩
                    | some _ =>
                      have fin := (MBody.evalWith_lift_ok step2).1
                      cases Result.ok_injective fin
                      exact ⟨rfl, hwf3, hfr3⟩
            · cases s1 with
              | inr s2 =>
                cases s2 with
                | inr p =>
                  rcases p with ⟨r', e3⟩
                  dsimp only [s1Tok, Sum.elim]
                  have fin := (MBody.evalWith_lift_ok run).1
                  cases Result.ok_injective fin
                  exact ⟨rfl, hs2.1, hfr2.trans hs2.2⟩
                | inl t =>
                  rcases t with ⟨e3, v4, v5, e', c'⟩
                  dsimp only [s1Tok, Sum.elim]
                  obtain ⟨src', hwf', hfr'⟩ :=
                    (ih () (e3, v4, v5, e', c') mid2 (rv, en_out) finish (MBody.evalWith_call_ok run)).2
                      hs2.1 hleg2 hsp2.2
                  exact ⟨src', hwf', (hfr2.trans hs2.2).trans hfr'⟩
              | inl self3 =>
                dsimp only [s1Tok, Sum.elim]
                obtain ⟨hwf3, hfr23⟩ := hs2
                have hfr3 := hfr2.trans hfr23
                have finishConv : ∀ {eCur qCur}, EvalTransferWF eCur → EngineStepFrame self eCur →
                    AllReplies (LegalReply pureClosures own) qCur →
                    (∀ used, qCur = used ++ finish → AllFalsePolls used) →
                    (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.conv eCur x y)).evalWith calls
                      (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.conv eCur x y)).entry qCur =
                        Result.ok ((rv, en_out), finish) →
                    nbe.Engine.conv (withToken tok₀ eCur) x y = Result.ok (rv, withToken tok₀ en_out) ∧
                      EvalTransferWF en_out ∧ EngineStepFrame self en_out := by
                  intro eCur qCur hwfC hfrC hlegC hfpC hcv
                  obtain ⟨cSrc, hwfC', hfrC', _⟩ :=
                    l014_conv_false_poll_gen tok₀ hwfC hlegC hfpC (MBody.evalWith_ofBody_ok hcv)
                  exact ⟨cSrc, hwfC', hfrC.trans hfrC'⟩
                obtain ⟨⟨b3, self4⟩, mid3, soaRun, run⟩ := bind_body_ok run
                obtain ⟨_, pre3⟩ := body_prefix _ _ soaRun
                have hsp3 := allFalsePolls_split hsp2.2 ⟨_, pre3⟩ (member_prefix consumed _ _ run)
                have hleg3 := allReplies_suffix (pre3 ▸ hleg2)
                obtain ⟨soaSrc, hte4⟩ := Mutual.nbe.Engine.same_opaque_atom.ext_sim
                  (staticTransferWF_of_evalTransferWF hwf3) tok₀ (teuc_of_evalTransferWF hwf3) hleg2 hsp3.1 soaRun
                have hwf4 := evalTransferWF_of_teuc_from hwf3 hte4.2
                have hfr4 := hfr3.trans (engineStepFrame_of_teuc hte4.2)
                rw [show (withToken tok₀ self3).same_opaque_atom x y = Result.ok (b3, withToken tok₀ self4) from soaSrc, bind_ok]
                rw [Aeneas.Std.uncurry_apply_pair]
                cases b3 with
                | true => rw [ite_eq_left rfl]; exact finishConv hwf4 hfr4 hleg3 hsp3.2 run
                | false =>
                  rw [ite_eq_right Bool.false_ne_true]
                  obtain ⟨⟨r1, self5⟩, mid4, c1Run, run⟩ := bind_body_ok run
                  obtain ⟨_, pre4⟩ := body_prefix _ _ c1Run
                  have hsp4 := allFalsePolls_split hsp3.2 ⟨_, pre4⟩ (member_prefix consumed _ _ run)
                  have hleg4 := allReplies_suffix (pre4 ▸ hleg3)
                  obtain ⟨c1Src, hte5⟩ := Mutual.nbe.Engine.check_proj_opaque.ext_sim
                    (staticTransferWF_of_evalTransferWF hwf4) tok₀ (teuc_of_evalTransferWF hwf4) hleg3 hsp4.1 c1Run
                  have hwf5 := evalTransferWF_of_teuc_from hwf4 hte5.2
                  have hfr5 := hfr4.trans (engineStepFrame_of_teuc hte5.2)
                  rw [show (withToken tok₀ self4).check_proj_opaque x = Result.ok (r1, withToken tok₀ self5) from c1Src, bind_ok]
                  rw [Aeneas.Std.uncurry_apply_pair]
                  cases r1 with
                  | Err _ =>
                    have fin := (MBody.evalWith_lift_ok run).1
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
                    exact ⟨rfl, hwf5, hfr5⟩
                  | Ok _ =>
                    dsimp only
                    obtain ⟨⟨r2, self6⟩, mid5, c2Run, run⟩ := bind_body_ok run
                    obtain ⟨_, pre5⟩ := body_prefix _ _ c2Run
                    have hsp5 := allFalsePolls_split hsp4.2 ⟨_, pre5⟩ (member_prefix consumed _ _ run)
                    have hleg5 := allReplies_suffix (pre5 ▸ hleg4)
                    obtain ⟨c2Src, hte6⟩ := Mutual.nbe.Engine.check_proj_opaque.ext_sim
                      (staticTransferWF_of_evalTransferWF hwf5) tok₀ (teuc_of_evalTransferWF hwf5) hleg4 hsp5.1 c2Run
                    have hwf6 := evalTransferWF_of_teuc_from hwf5 hte6.2
                    have hfr6 := hfr5.trans (engineStepFrame_of_teuc hte6.2)
                    rw [show (withToken tok₀ self5).check_proj_opaque y = Result.ok (r2, withToken tok₀ self6) from c2Src, bind_ok]
                    rw [Aeneas.Std.uncurry_apply_pair]
                    cases r2 with
                    | Err _ =>
                      have fin := (MBody.evalWith_lift_ok run).1
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
                      exact ⟨rfl, hwf6, hfr6⟩
                    | Ok _ =>
                      dsimp only
                      obtain ⟨v4, hv4, run⟩ := bind_lift_ok run
                      obtain ⟨v5, hv5, run⟩ := bind_lift_ok run
                      obtain ⟨v6, hv6, run⟩ := bind_lift_ok run
                      obtain ⟨v7, hv7, run⟩ := bind_lift_ok run
                      obtain ⟨s2, hs2, run⟩ := bind_lift_ok run
                      obtain ⟨b4, hb4, run⟩ := bind_lift_ok run
                      obtain ⟨s3, hs3, run⟩ := bind_lift_ok run
                      obtain ⟨cheap, hcheap, run⟩ := bind_lift_ok run
                      cases Result.ok_injective (hv6.symm.trans hv4)
                      rw [hv4] at hs3
                      rw [show nbe.Engine.view (withToken tok₀ self6) = Result.ok v4 from by rw [engine_view_tok]; exact hv4,
                        bind_ok, hv5, bind_ok, bind_ok, hv7, bind_ok, hs2, bind_ok, hb4, bind_ok, hs3, bind_ok, hcheap, bind_ok]
                      cases cheap with
                      | true => rw [ite_eq_left rfl]; exact finishConv hwf6 hfr6 hleg5 hsp5.2 run
                      | false =>
                        rw [ite_eq_right Bool.false_ne_true]
                        obtain ⟨v8, hv8, run⟩ := bind_lift_ok run
                        obtain ⟨b5, hb5, run⟩ := bind_lift_ok run
                        cases Result.ok_injective (hv8.symm.trans hv4)
                        rw [bind_ok, hb5, bind_ok]
                        cases b5 with
                        | true => rw [ite_eq_left rfl]; exact finishConv hwf6 hfr6 hleg5 hsp5.2 run
                        | false =>
                          rw [ite_eq_right Bool.false_ne_true]
                          obtain ⟨⟨r3, self7⟩, mid6, spRun, run⟩ := bind_body_ok run
                          obtain ⟨_, pre6⟩ := body_prefix _ _ spRun
                          have hsp6 := allFalsePolls_split hsp5.2 ⟨_, pre6⟩ (member_prefix consumed _ _ run)
                          have hleg6 := allReplies_suffix (pre6 ▸ hleg5)
                          obtain ⟨spSrc, hwf7, hfr67, _⟩ := l014_static_proof_false_poll_gen tok₀ hwf6 hleg5 hsp6.1 spRun
                          have hfr7 := hfr6.trans hfr67
                          rw [show (withToken tok₀ self6).static_proof x = Result.ok (r3, withToken tok₀ self7) from spSrc, bind_ok]
                          rw [Aeneas.Std.uncurry_apply_pair]
                          cases r3 with
                          | Err _ =>
                            have fin := (MBody.evalWith_lift_ok run).1
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
                            exact ⟨rfl, hwf7, hfr7⟩
                          | Ok _ =>
                            dsimp only
                            obtain ⟨b6, hb6, run⟩ := bind_lift_ok run
                            rw [hb6, bind_ok]
                            cases b6 with
                            | false => rw [ite_eq_right Bool.false_ne_true]; exact finishConv hwf7 hfr7 hleg6 hsp6.2 run
                            | true =>
                              rw [ite_eq_left rfl]
                              obtain ⟨⟨r4, self8⟩, mid7, ifcRun, run⟩ := bind_body_ok run
                              obtain ⟨_, pre7⟩ := body_prefix _ _ ifcRun
                              have hsp7 := allFalsePolls_split hsp6.2 ⟨_, pre7⟩ (member_prefix consumed _ _ run)
                              have hleg7 := allReplies_suffix (pre7 ▸ hleg6)
                              obtain ⟨ifcSrc, hwf8, hfr78, _⟩ := l014_infer_for_conv_false_poll_gen tok₀ hwf7 hleg6 hsp7.1 ifcRun
                              have hfr8 := hfr7.trans hfr78
                              rw [show (withToken tok₀ self7).infer_for_conv x = Result.ok (r4, withToken tok₀ self8) from ifcSrc, bind_ok]
                              rw [Aeneas.Std.uncurry_apply_pair]
                              cases r4 with
                              | Err _ =>
                                have fin := (MBody.evalWith_lift_ok run).1
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
                                exact ⟨rfl, hwf8, hfr8⟩
                              | Ok _ => dsimp only; exact finishConv hwf8 hfr8 hleg7 hsp7.2 run

private theorem l014_sort_level_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result U32 nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.sort_level en v).eval
      (Twin.Body.Kernel.nbe.Engine.sort_level en v).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.sort_level (withToken tok₀ en) v = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.sort_level.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.sort_level.index (en, v)
    q rest (res, en') hleg hfalse ⟨hte, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.sort_level.index (en, v)
    q (res, en') rest run).2 hleg ⟨hte, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial⟩).2.2⟩

private theorem l014_lam_domain_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.lam_domain en v).eval
      (Twin.Body.Kernel.nbe.Engine.lam_domain en v).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.lam_domain (withToken tok₀ en) v = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.lam_domain.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.lam_domain.index (en, v)
    q rest (res, en') hleg hfalse ⟨hte, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.lam_domain.index (en, v)
    q (res, en') rest run).2 hleg ⟨hte, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial⟩).2.2⟩

private theorem l014_apply_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {f a : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.apply en f a).eval
      (Twin.Body.Kernel.nbe.Engine.apply en f a).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.apply (withToken tok₀ en) f a = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.apply.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.apply.index (en, f, a)
    q rest (res, en') hleg hfalse ⟨hte, trivial, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.apply.index (en, f, a)
    q (res, en') rest run).2 hleg ⟨hte, trivial, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial, trivial⟩).2.2⟩

private theorem l014_apply_spine_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {f : nbe.V} {sp : U32}
    {res : core.result.Result nbe.V nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.apply_spine en f sp).eval
      (Twin.Body.Kernel.nbe.Engine.apply_spine en f sp).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.apply_spine (withToken tok₀ en) f sp = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.apply_spine.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.apply_spine.index (en, f, sp)
    q rest (res, en') hleg hfalse ⟨hte, trivial, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.apply_spine.index (en, f, sp)
    q (res, en') rest run).2 hleg ⟨hte, trivial, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial, trivial⟩).2.2⟩

private theorem l014_instantiate_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {p a : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.instantiate en p a).eval
      (Twin.Body.Kernel.nbe.Engine.instantiate en p a).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.instantiate (withToken tok₀ en) p a = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.instantiate.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.instantiate.index (en, p, a)
    q rest (res, en') hleg hfalse ⟨hte, trivial, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.instantiate.index (en, p, a)
    q (res, en') rest run).2 hleg ⟨hte, trivial, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial, trivial⟩).2.2⟩

private theorem l014_ty_value_false_poll_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {ty : nbe.Ty}
    {res : core.result.Result nbe.V nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.ty_value en ty).eval
      (Twin.Body.Kernel.nbe.Engine.ty_value en ty).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.ty_value (withToken tok₀ en) ty = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.ty_value.eq_body] at run
  have hst := staticTransferWF_of_evalTransferWF hwf
  have hte := teuc_of_evalTransferWF hwf
  have hsim := l014_false_poll_sim own en.t en.env en.context tok₀ hst Engine.ty_value.index (en, ty)
    q rest (res, en') hleg hfalse ⟨hte, trivial⟩ run
  have hrec := (l014_rec_uncond own en.t en.env en.context hst Engine.ty_value.index (en, ty)
    q (res, en') rest run).2 hleg ⟨hte, trivial⟩
  exact ⟨hsim.1, evalTransferWF_of_teuc_from hwf hsim.2.2, engineStepFrame_of_teuc hsim.2.2,
    fun strict hr => (hrec strict ⟨hr, trivial⟩).2.2⟩

/-! ### 3. Pure token-independence and frame helpers for diagnostics & quote -/

private theorem take_failure_tok (tok₀ : limits.CancelToken) (en : nbe.Engine)
    (r : nbe.Failure × nbe.Engine) (h : nbe.Engine.take_failure en = Result.ok r) :
    nbe.Engine.take_failure (withToken tok₀ en) = Result.ok (r.1, withToken tok₀ r.2) := by
  unfold nbe.Engine.take_failure at h ⊢
  dsimp only [core.option.Option.take, withToken] at h ⊢
  simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
  cases hf : en.failure with
  | none => rw [hf] at h; simp [core.option.Option.expect, ofOption] at h
  | some fl =>
    rw [hf] at h
    dsimp only [core.option.Option.expect, ofOption] at h ⊢
    rw [bind_ok] at h ⊢
    cases Result.ok_injective h; rfl

private theorem take_failure_frame {en : nbe.Engine} {f : nbe.Failure} {en' : nbe.Engine}
    (h : nbe.Engine.take_failure en = Result.ok (f, en')) :
    en' = { en with failure := none } := by
  unfold nbe.Engine.take_failure at h
  dsimp only [core.option.Option.take] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hf : en.failure with
  | none => rw [hf] at h; simp [core.option.Option.expect, ofOption] at h
  | some fl =>
    rw [hf] at h
    dsimp only [core.option.Option.expect, ofOption] at h
    rw [bind_ok] at h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm

private theorem restore_diagnostic_state_tok (tok₀ : limits.CancelToken) (en : nbe.Engine)
    (st : nbe.diagnostic.DiagnosticState) (en' : nbe.Engine)
    (h : nbe.diagnostic.Engine.restore_diagnostic_state en st = Result.ok en') :
    nbe.diagnostic.Engine.restore_diagnostic_state (withToken tok₀ en) st =
      Result.ok (withToken tok₀ en') := by
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at h ⊢
  cases Result.ok_injective h; rfl

private theorem restore_diagnostic_state_eq {en en' : nbe.Engine}
    {st : nbe.diagnostic.DiagnosticState}
    (h : nbe.diagnostic.Engine.restore_diagnostic_state en st = Result.ok en') :
    en' = { en with eager := st.eager, d := st.d, depth := st.depth, probe := st.probe, aborted := st.aborted } := by
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at h
  exact (Result.ok_injective h).symm

private theorem fail_depth_limit_tok (tok₀ : limits.CancelToken) (en : nbe.Engine)
    (r : nbe.Fail × nbe.Engine) (h : nbe.Engine.fail_depth_limit en = Result.ok r) :
    nbe.Engine.fail_depth_limit (withToken tok₀ en) = Result.ok (r.1, withToken tok₀ r.2) := by
  unfold nbe.Engine.fail_depth_limit at h ⊢
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rw [he, bind_ok, hf, bind_ok]; rfl

private theorem fail_depth_limit_frame {en : nbe.Engine} {r : nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en) (h : nbe.Engine.fail_depth_limit en = Result.ok r) :
    EvalTransferWF r.2 ∧ EngineStepFrame en r.2 ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict r.2) := by
  unfold nbe.Engine.fail_depth_limit at h
  obtain ⟨e, _, h⟩ := bind_eq_ok h
  obtain ⟨f, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨⟨hwf.1, hwf.2, hwf.3, hwf.4, hwf.5, hwf.6, hwf.7, hwf.8⟩,
    EngineStepFrame.refl _, fun _ hr => hr⟩

private theorem fail_str_frame {en : nbe.Engine} {msg : Str} {r : nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en) (h : nbe.Engine.fail_str en msg = Result.ok r) :
    EvalTransferWF r.2 ∧ EngineStepFrame en r.2 ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict r.2) := by
  have hte := (WF.nbe.Engine.fail_str.teuc_wf en.t en.env en.context en msg r (teuc_of_evalTransferWF hwf) h).2
  have hrm := Rec.nbe.Engine.fail_str.rec_mode en.native en.wanted en.aborted en.probe en msg r ⟨rfl, rfl, rfl, rfl⟩ h
  exact ⟨evalTransferWF_of_teuc_from hwf hte, engineStepFrame_of_teuc hte,
    fun strict hr => hr.of_eq hrm.2.1 hrm.2.2.1 hrm.2.2.2.1 hrm.2.2.2.2⟩

private theorem fresh_frame {en : nbe.Engine} {d : U32} {ty : nbe.V} {r : nbe.V × nbe.Engine}
    (hwf : EvalTransferWF en) (h : nbe.Engine.fresh en d ty = Result.ok r) :
    EvalTransferWF r.2 ∧ EngineStepFrame en r.2 ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict r.2) := by
  have hte := (WF.nbe.Engine.fresh.teuc_wf en.t en.env en.context en d ty r (teuc_of_evalTransferWF hwf) h).2
  have hrm := Rec.nbe.Engine.fresh.rec_mode en.native en.wanted en.aborted en.probe en d ty r ⟨rfl, rfl, rfl, rfl⟩ h
  exact ⟨evalTransferWF_of_teuc_from hwf hte, engineStepFrame_of_teuc hte,
    fun strict hr => hr.of_eq hrm.2.1 hrm.2.2.1 hrm.2.2.2.1 hrm.2.2.2.2⟩

private theorem binder_failure_frame {en : nbe.Engine} {dom : nbe.V} {r : nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en) (h : nbe.diagnostic.Engine.binder_failure en dom = Result.ok r) :
    EvalTransferWF r.2 ∧ EngineStepFrame en r.2 ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict r.2) := by
  have hte := (WF.nbe.diagnostic.Engine.binder_failure.teuc_wf en.t en.env en.context en dom r
    (teuc_of_evalTransferWF hwf) h).2
  have hrm := Rec.nbe.diagnostic.Engine.binder_failure.rec_mode en.native en.wanted en.aborted en.probe en dom r ⟨rfl, rfl, rfl, rfl⟩ h
  exact ⟨evalTransferWF_of_teuc_from hwf hte, engineStepFrame_of_teuc hte,
    fun strict hr => hr.of_eq hrm.2.1 hrm.2.2.1 hrm.2.2.2.1 hrm.2.2.2.2⟩

private theorem source_binder_frame {en : nbe.Engine} {b : U32} {r : nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en) (h : nbe.diagnostic.Engine.source_binder en b = Result.ok r) :
    EvalTransferWF r.2 ∧ EngineStepFrame en r.2 ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict r.2) := by
  have hte := (WF.nbe.diagnostic.Engine.source_binder.teuc_wf en.t en.env en.context en b r
    (teuc_of_evalTransferWF hwf) h).2
  have hrm := Rec.nbe.diagnostic.Engine.source_binder.rec_mode en.native en.wanted en.aborted en.probe en b r ⟨rfl, rfl, rfl, rfl⟩ h
  exact ⟨evalTransferWF_of_teuc_from hwf hte, engineStepFrame_of_teuc hte,
    fun strict hr => hr.of_eq hrm.2.1 hrm.2.2.1 hrm.2.2.2.1 hrm.2.2.2.2⟩

private theorem lookup_tok (tok₀ : limits.CancelToken) (en : nbe.Engine) (env1 : nbe.EnvId) (i : U32)
    (r : core.result.Result nbe.V nbe.Fail × nbe.Engine)
    (h : nbe.Engine.lookup en env1 i = Result.ok r) :
    nbe.Engine.lookup (withToken tok₀ en) env1 i = Result.ok (r.1, withToken tok₀ r.2) := by
  unfold nbe.Engine.lookup at h ⊢
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hv' : nbe.Engine.view (withToken tok₀ en) = Result.ok v := by
    rw [engine_view_tok]; exact hv
  rw [hv', bind_ok]
  obtain ⟨res, hres, h⟩ := bind_eq_ok h
  rw [hres, bind_ok]
  cases res with
  | Ok v1 => dsimp only at h ⊢; cases Result.ok_injective h; rfl
  | Err err =>
    dsimp only at h ⊢
    obtain ⟨⟨f, en1⟩, hfl, h⟩ := bind_eq_ok h
    have hfl' := Pure.nbe.Engine.fail_lookup.tok_ok tok₀ en err (f, en1) hfl
    erw [hfl', bind_ok]
    cases Result.ok_injective h; rfl

private theorem lookup_frame {en : nbe.Engine} {env1 : nbe.EnvId} {i : U32}
    {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (hwf : EvalTransferWF en) (h : nbe.Engine.lookup en env1 i = Result.ok r) :
    EvalTransferWF r.2 ∧ EngineStepFrame en r.2 ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict r.2) := by
  have hte := (WF.nbe.Engine.lookup.teuc_wf en.t en.env en.context en env1 i r (teuc_of_evalTransferWF hwf) h).2
  have hrm := Rec.nbe.Engine.lookup.rec_mode en.native en.wanted en.aborted en.probe en env1 i r ⟨rfl, rfl, rfl, rfl⟩ h
  exact ⟨evalTransferWF_of_teuc_from hwf hte, engineStepFrame_of_teuc hte,
    fun strict hr => hr.of_eq hrm.2.1 hrm.2.2.1 hrm.2.2.2.1 hrm.2.2.2.2⟩

private theorem exact_vars_frame {en en' : nbe.Engine} {e : U32}
    (hwf : EvalTransferWF en) (h : nbe.Engine.exact_vars en e = Result.ok en') :
    EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  have hte := WF.nbe.Engine.exact_vars.teuc_wf en.t en.env en.context en e en' (teuc_of_evalTransferWF hwf) h
  have hrm := Rec.nbe.Engine.exact_vars.rec_mode en.native en.wanted en.aborted en.probe en e en' ⟨rfl, rfl, rfl, rfl⟩ h
  exact ⟨evalTransferWF_of_teuc_from hwf hte, engineStepFrame_of_teuc hte,
    fun strict hr => hr.of_eq hrm.1 hrm.2.1 hrm.2.2.1 hrm.2.2.2⟩

private theorem replayChoice {α β : Type} {cond : Prop} [Decidable cond]
    {x y : Result α} {k : α → Result β} {r : β} (hit : cond)
    (h : Aeneas.Std.bind x k = Result.ok r) :
    Aeneas.Std.bind (if cond then x else y) k = Result.ok r := by
  rwa [ite_eq_left hit]

private theorem replayChoiceMiss {α β : Type} {cond : Prop} [Decidable cond]
    {x y : Result α} {k : α → Result β} {r : β} (miss : ¬ cond)
    (h : Aeneas.Std.bind y k = Result.ok r) :
    Aeneas.Std.bind (if cond then x else y) k = Result.ok r := by
  rwa [ite_eq_right miss]

private theorem diagnostic_context_call_mut_loop_tok (tok₀ : limits.CancelToken) :
    ∀ (t : term.Terms) (s : nbe.Store) (p : alloc.vec.Vec U32)
      (lc : alloc.vec.Vec (U32 × Option U32)) (lb : alloc.vec.Vec (U32 × U32))
      (li le : table.Table nbe.V) (lv : alloc.vec.Vec (Option nbe.V)) (sc : U32) (us : Bool)
      (kn : nbe.Known) (cf : limits.Config) (se : Option Bool) (eg : Bool) (nv : nbe.Native) (wn : Option U32)
      (d dp dl : U32) (bg : limits.Budget) (ad : nbe.reduction.Admission) (iw : Bool)
      (ft : U32) (te : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (pr : Option U32) (ab : Bool)
      (fl : Option nbe.Failure) (i : Usize) (ty : U32) (vo : Option U32)
      (i' : Usize) (ty' : U32) (vo' : Option U32) (idx : U32)
      (it : core.slice.iter.Iter (U32 × U32)) (out : Option U32),
      nbe.diagnostic.Engine.diagnostic_context.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2PairU32OptionU32LocalDeclaration.call_mut_loop
        t s p lc lb li le lv sc us kn cf se eg nv wn d dp dl bg ad iw ft te threshold region fps keys closures pr ab fl
        i ty vo i' ty' vo' idx it = Result.ok out →
      nbe.diagnostic.Engine.diagnostic_context.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2PairU32OptionU32LocalDeclaration.call_mut_loop
        t s p lc lb li le lv sc us kn cf se eg nv wn d dp dl (withTokenBudget tok₀ bg) ad iw ft te threshold region fps keys closures pr ab fl
        i ty vo i' ty' vo' idx it = Result.ok out := by
  let target :=
    nbe.diagnostic.Engine.diagnostic_context.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2PairU32OptionU32LocalDeclaration.call_mut_loop
  change ∀ t s p lc lb li le lv sc us kn cf se eg nv wn d dp dl bg ad iw ft te threshold region fps keys closures pr ab fl
      i ty vo i' ty' vo' idx it out,
      nbe.diagnostic.Engine.diagnostic_context.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2PairU32OptionU32LocalDeclaration.call_mut_loop
        t s p lc lb li le lv sc us kn cf se eg nv wn d dp dl bg ad iw ft te threshold region fps keys closures pr ab fl
        i ty vo i' ty' vo' idx it = Result.ok out →
      target t s p lc lb li le lv sc us kn cf se eg nv wn d dp dl (withTokenBudget tok₀ bg) ad iw ft te threshold region fps keys closures pr ab fl
        i ty vo i' ty' vo' idx it = Result.ok out
  partial_induct nbe.diagnostic.Engine.diagnostic_context.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2PairU32OptionU32LocalDeclaration.call_mut_loop
  intro go ih t s p lc lb li le lv sc us kn cf se eg nv wn d dp dl bg ad iw ft te threshold region fps keys closures pr ab fl
    i ty vo i' ty' vo' idx it out hl
  dsimp only [target]
  rw [nbe.diagnostic.Engine.diagnostic_context.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2PairU32OptionU32LocalDeclaration.call_mut_loop.eq_def]
  obtain ⟨⟨o, it1⟩, ho, hl⟩ := bind_eq_ok hl
  rw [ho, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair] at hl ⊢
  cases o with
  | none =>
    dsimp only at hl ⊢
    obtain ⟨s1, hs1, hl⟩ := bind_eq_ok hl
    cases Result.ok_injective hs1
    rw [bind_ok]
    exact hl
  | some p0 =>
    rcases p0 with ⟨a, b⟩
    obtain ⟨s1, hs1, hl⟩ := bind_eq_ok hl
    change (if a = idx then Result.ok (Sum.inl (some b))
      else Result.ok (Sum.inr (t, s, p, lc, lb, li, le, lv, sc, us, kn, cf, se, eg, nv, wn, d, dp, dl,
        bg, ad, iw, ft, te, threshold, region, fps, keys, closures, pr, ab, fl, i, ty, vo, i', ty', vo', idx, it1))) = Result.ok s1 at hs1
    by_cases heq : a = idx
    · rw [ite_eq_left heq] at hs1
      cases Result.ok_injective hs1
      refine replayChoice (cond := a = idx) heq ?_
      rw [bind_ok]
      exact hl
    · rw [ite_eq_right heq] at hs1
      cases Result.ok_injective hs1
      refine replayChoiceMiss (cond := a = idx) heq ?_
      rw [bind_ok]
      exact ih t s p lc lb li le lv sc us kn cf se eg nv wn d dp dl bg ad iw ft te threshold region fps keys closures pr ab fl
        i ty vo i' ty' vo' idx it1 out hl

theorem diagnostic_context_tok (tok₀ : limits.CancelToken) (en : nbe.Engine)
    (ctx : error.LocalContext) (h : nbe.diagnostic.Engine.diagnostic_context en = Result.ok ctx) :
    nbe.diagnostic.Engine.diagnostic_context (withToken tok₀ en) = Result.ok ctx := by
  unfold nbe.diagnostic.Engine.diagnostic_context at h ⊢
  obtain ⟨it0, hit0, h⟩ := bind_eq_ok h
  obtain ⟨it1, hit1, h⟩ := bind_eq_ok h
  obtain ⟨it2, hit2, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  change Result.ok { iter := it1, f := en } = Result.ok it2 at hit2
  have hit2eq : it2 = { iter := it1, f := en } := (Result.ok_injective hit2).symm
  subst hit2eq
  have hcall : ∀ arg ld,
      nbe.diagnostic.Engine.diagnostic_context.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2PairU32OptionU32LocalDeclaration.call_mut
        en arg = Result.ok (ld, en) →
      nbe.diagnostic.Engine.diagnostic_context.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2PairU32OptionU32LocalDeclaration.call_mut
        (withToken tok₀ en) arg = Result.ok (ld, withToken tok₀ en) := by
    intro arg ld hc
    rcases arg with ⟨i, ty, val⟩
    unfold nbe.diagnostic.Engine.diagnostic_context.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2PairU32OptionU32LocalDeclaration.call_mut at hc ⊢
    simp only [Aeneas.Std.uncurry_apply_pair] at hc ⊢
    obtain ⟨idx, hidx, hc⟩ := bind_eq_ok hc
    obtain ⟨it, hit, hc⟩ := bind_eq_ok hc
    obtain ⟨bn, hbn, hc⟩ := bind_eq_ok hc
    erw [hidx, bind_ok, hit, bind_ok]
    have hbn' := diagnostic_context_call_mut_loop_tok tok₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbn
    erw [hbn', bind_ok]
    cases Result.ok_injective hc; rfl
  let mapInst := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorEnumerate
      (core.iter.traits.iterator.IteratorSliceIter (U32 × Option U32)))
    nbe.diagnostic.Engine.diagnostic_context.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2PairU32OptionU32LocalDeclaration
  have hiter : ∀ (sl : Slice (U32 × Option U32)) (k pos : Nat) (cnt : Usize)
      (acc : List error.LocalDeclaration) (xs : List error.LocalDeclaration),
      sl.val.length - pos = k →
      alloc.vec.FromIteratorVec.iterToList mapInst
        { iter := { iter := ⟨sl, pos⟩, count := cnt }, f := en } acc = Result.ok xs →
      alloc.vec.FromIteratorVec.iterToList mapInst
        { iter := { iter := ⟨sl, pos⟩, count := cnt }, f := withToken tok₀ en } acc = Result.ok xs := by
    intro sl k
    induction k with
    | zero =>
      intro pos cnt acc xs hlen hl
      rw [alloc.vec.FromIteratorVec.iterToList.eq_def] at hl ⊢
      have hge : ¬ pos < sl.val.length := by omega
      have hnx : core.slice.iter.IteratorSliceIter.next ⟨sl, pos⟩ = Result.ok (none, ⟨sl, pos⟩) := by
        unfold core.slice.iter.IteratorSliceIter.next; simp [hge]
      have hmap : ∀ f0, mapInst.next { iter := { iter := ⟨sl, pos⟩, count := cnt }, f := f0 } =
          Result.ok (none, { iter := { iter := ⟨sl, pos⟩, count := cnt }, f := f0 }) := by
        intro f0
        dsimp only [mapInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator]
        unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
          StdModel.mapIterator StdModel.mapNext
        dsimp only [core.iter.traits.iterator.IteratorEnumerate]
        unfold core.iter.adapters.enumerate.IteratorEnumerate.next
        dsimp only [core.iter.traits.iterator.IteratorSliceIter]
        rw [hnx, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        rw [bind_ok]
        rfl
      rw [hmap en, bind_ok] at hl
      rw [hmap (withToken tok₀ en), bind_ok]
      exact hl
    | succ k ih =>
      intro pos cnt acc xs hlen hl
      rw [alloc.vec.FromIteratorVec.iterToList.eq_def] at hl ⊢
      have hlt : pos < sl.val.length := by omega
      have hnx : core.slice.iter.IteratorSliceIter.next ⟨sl, pos⟩ = Result.ok (some (sl.val[pos]'hlt), ⟨sl, pos + 1⟩) := by
        unfold core.slice.iter.IteratorSliceIter.next
        have hlt' : pos < sl.length := hlt
        simp [hlt']; rfl
      obtain ⟨⟨mo, m'⟩, hnext, hl⟩ := bind_eq_ok hl
      have hnext' : mapInst.next { iter := { iter := ⟨sl, pos⟩, count := cnt }, f := withToken tok₀ en } =
          Result.ok (mo, { m' with f := withToken tok₀ en }) ∧
          ∃ cnt', m' = { iter := { iter := ⟨sl, pos + 1⟩, count := cnt' }, f := en } := by
        dsimp only [mapInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator] at hnext ⊢
        unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
          StdModel.mapIterator StdModel.mapNext at hnext ⊢
        dsimp only at hnext ⊢
        obtain ⟨⟨ro, it'⟩, hr, hnext⟩ := bind_eq_ok hnext
        rw [hr, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair] at hnext ⊢
        have hro : ∃ cnt', ro = some (cnt, sl.val[pos]'hlt) ∧ it' = { iter := ⟨sl, pos + 1⟩, count := cnt' } := by
          unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hr
          dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hr
          rw [hnx, bind_ok] at hr
          obtain ⟨cnt', _, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr
          exact ⟨cnt', rfl, rfl⟩
        obtain ⟨cnt', rfl, rfl⟩ := hro
        dsimp only at hnext ⊢
        obtain ⟨⟨y, f'⟩, hcm, hnext⟩ := bind_eq_ok hnext
        have hf' : f' = en := by
          unfold nbe.diagnostic.Engine.diagnostic_context.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2PairU32OptionU32LocalDeclaration.call_mut at hcm
          simp only [Aeneas.Std.uncurry_apply_pair] at hcm
          obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
          obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
          obtain ⟨_, _, hcm⟩ := bind_eq_ok hcm
          exact (Prod.mk.inj (Result.ok_injective hcm)).2.symm
        rw [hf'] at hcm hnext
        rw [hcall (cnt, sl.val[pos]'hlt) y hcm, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair] at hnext ⊢
        cases Result.ok_injective hnext
        exact ⟨rfl, cnt', rfl⟩
      rw [hnext'.1, bind_ok]
      obtain ⟨cnt', hm'⟩ := hnext'.2
      subst hm'
      cases mo with
      | none => exact hl
      | some y => exact ih (pos + 1) cnt' (y :: acc) xs (by omega) hl
  dsimp only
  erw [hit0, bind_ok, hit1, bind_ok]
  change (do
    let m ← Result.ok { iter := it1, f := withToken tok₀ en }
    let locals ← core.iter.traits.iterator.Iterator.collect.default mapInst
      (core.iter.traits.collect.FromIteratorVec error.LocalDeclaration) m
    Result.ok { locals, bound := alloc.vec.Vec.new error.LocalDeclaration }) = Result.ok ctx
  rw [bind_ok]
  have hv0 := hv
  unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
    alloc.vec.FromIteratorVec.from_iter core.iter.traits.collect.IntoIterator.Blanket
    core.iter.traits.collect.IntoIterator.Blanket.into_iter at hv ⊢
  dsimp only at hv ⊢
  obtain ⟨m0, hm0, hv1⟩ := bind_eq_ok hv
  cases Result.ok_injective hm0
  obtain ⟨xs, hxs, hv2⟩ := bind_eq_ok hv1
  rcases it1 with ⟨⟨sl1, pos1⟩, cnt1⟩
  have hiter' := hiter sl1 (sl1.val.length - pos1) pos1 cnt1 ([] : List error.LocalDeclaration) xs rfl hxs
  rw [bind_ok, hiter', bind_ok, hv2, bind_ok]
  rw [hv0, bind_ok] at h
  exact h

/-! ### 4. `nbe.Engine.export_level` and `quote.call_once_loop0` -/

theorem engine_export_level_flat_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {l out : U32} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.export_level en l).eval
      (Twin.Body.Kernel.nbe.Engine.export_level en l).entry q = Result.ok ((out, en'), rest)) :
    nbe.Engine.export_level (withToken tok₀ en) l = Result.ok (out, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.export_level.eq_body] at run
  let spec (_ : Unit) (p : nbe.Engine × U32) (start : Cursor pureSignature)
      (res : U32 × nbe.Engine) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.1 → AllReplies (LegalReply pureClosures own) start →
        nbe.Engine.export_level (withToken tok₀ p.1) p.2 = Result.ok (res.1, withToken tok₀ res.2) ∧
          EvalTransferWF res.2 ∧ EngineStepFrame p.1 res.2 ∧
          (∀ strict, HasRecMode strict p.1 → HasRecMode strict res.2))
  apply (Body.mutual_spec (spec := spec) _ ?_ () (en, l) q (out, en') rest run).2 hwf hleg
  intro _ ⟨en, l⟩ calls ih start value finish run
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hwf hleg
  dsimp only at run ⊢
  rw [nbe.Engine.export_level.eq_def]
  obtain ⟨i, hi, run⟩ := bind_lift_ok run
  rw [hi, bind_ok]
  obtain ⟨u, mid, uRun, run⟩ := bind_body_ok run
  have uSrc : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord en.s.u.levels i = Result.ok u :=
    arena_index_transfer .Univ hwf.storeLevelsWF.base hleg uRun
  erw [uSrc, bind_ok]
  obtain ⟨_, pre0⟩ := body_prefix _ _ uRun
  replace hleg := allReplies_suffix (pre0 ▸ hleg)
  have hstep_level : ∀ (e1 : nbe.Engine) (nd : level_ast.Univ) (q1 q2 : Cursor pureSignature)
      (idx : U32) (t' : term.Terms)
      (hwf1 : EvalTransferWF e1) (hleg1 : AllReplies (LegalReply pureClosures own) q1)
      (lRun : (Twin.Body.Kernel.term.Terms.level e1.t nd).eval
        (Twin.Body.Kernel.term.Terms.level e1.t nd).entry q1 = Result.ok ((idx, t'), q2))
      (done : Result.ok (idx, { e1 with t := t' }) = Result.ok value),
      (do let (idx, t') ← term.Terms.level e1.t nd; Result.ok (idx, { withToken tok₀ e1 with t := t' })) =
          Result.ok (value.1, withToken tok₀ value.2) ∧
        EvalTransferWF value.2 ∧ EngineStepFrame e1 value.2 ∧
        (∀ strict, HasRecMode strict e1 → HasRecMode strict value.2) := by
    intro e1 nd q1 q2 idx t' hwf1 hleg1 lRun done
    have lSrc := term.Terms.level_src hwf1.termLevelsWF hwf1.termLevelMapFlat hleg1 lRun
    rw [lSrc, bind_ok]
    cases Result.ok_injective done
    have hlwf : ArenaWF t'.u.levels ∧ Layered.Nbe.LevelMapFlatOK t'.u ∧
        ArenaExtends e1.t.u.levels t'.u.levels ∧ t'.scope = e1.t.scope := by
      unfold term.Terms.level at lSrc
      obtain ⟨⟨i0, u0⟩, hu0, hret⟩ := bind_eq_ok lSrc
      cases Result.ok_injective hret
      have hw0 := term.Universes.level_wf hwf1.termLevelsWF hwf1.termLevelMapFlat hu0
      have hext : ArenaExtends e1.t.u.levels u0.levels := by
        unfold term.Universes.level at hu0
        obtain ⟨⟨o, src', hnt'⟩, hint, hret2⟩ := bind_eq_ok hu0
        obtain ⟨_, _, hret2⟩ := bind_eq_ok hret2
        cases Result.ok_injective hret2
        exact (verified_level_store_intern_extends_q hwf1.termLevelsWF hint).2
      exact ⟨hw0.1, hw0.2, hext, rfl⟩
    refine ⟨rfl,
      { hwf1 with
        storeWF := hlwf.2.2.2.symm ▸ hwf1.storeWF
        termLevelsWF := hlwf.1
        termLevelMapFlat := hlwf.2.1 },
      ⟨rfl, rfl, ⟨by rw [hlwf.2.2.2], by rw [hlwf.2.2.2], by rw [hlwf.2.2.2], by rw [hlwf.2.2.2],
        by rw [hlwf.2.2.2], by rw [hlwf.2.2.2],
        Layered.Check.arenaVals_prefix_of_extends hwf1.termLevelsWF hlwf.1 hlwf.2.2.1⟩⟩,
      fun _ hr => hr⟩
  cases u with
  | Zero =>
    dsimp only
    obtain ⟨⟨i1, t'⟩, _, lRun, done⟩ := bind_body_ok run
    exact hstep_level en level_ast.Univ.Zero mid _ i1 t' hwf hleg lRun (MBody.evalWith_lift_ok done).1
  | Param nm =>
    dsimp only
    obtain ⟨⟨i1, t'⟩, _, lRun, done⟩ := bind_body_ok run
    exact hstep_level en (level_ast.Univ.Param nm) mid _ i1 t' hwf hleg lRun (MBody.evalWith_lift_ok done).1
  | Succ a =>
    dsimp only
    obtain ⟨⟨i1, en1⟩, mid1, cRun, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre1⟩, hih1⟩ := ih () (en, a) mid (i1, en1) mid1 cRun
    obtain ⟨src1, hwf1, hfr1, hrec1⟩ := hih1 hwf hleg
    rw [src1, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨i2, t'⟩, _, lRun, done⟩ := bind_body_ok run
    obtain ⟨src2, hwf2, hfr2, hrec2⟩ := hstep_level en1 (level_ast.Univ.Succ i1) mid1 _ i2 t' hwf1
      (allReplies_suffix (pre1 ▸ hleg)) lRun (MBody.evalWith_lift_ok done).1
    exact ⟨src2, hwf2, hfr1.trans hfr2, fun s hr => hrec2 s (hrec1 s hr)⟩
  | Max a b =>
    dsimp only
    obtain ⟨⟨i1, en1⟩, mid1, c1Run, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre1⟩, hih1⟩ := ih () (en, a) mid (i1, en1) mid1 c1Run
    obtain ⟨src1, hwf1, hfr1, hrec1⟩ := hih1 hwf hleg
    rw [src1, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have hleg1 := allReplies_suffix (pre1 ▸ hleg)
    obtain ⟨⟨i2, en2⟩, mid2, c2Run, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre2⟩, hih2⟩ := ih () (en1, b) mid1 (i2, en2) mid2 c2Run
    obtain ⟨src2, hwf2, hfr2, hrec2⟩ := hih2 hwf1 hleg1
    rw [src2, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨i3, t'⟩, _, lRun, done⟩ := bind_body_ok run
    obtain ⟨src3, hwf3, hfr3, hrec3⟩ := hstep_level en2 (level_ast.Univ.Max i1 i2) mid2 _ i3 t' hwf2
      (allReplies_suffix (pre2 ▸ hleg1)) lRun (MBody.evalWith_lift_ok done).1
    exact ⟨src3, hwf3, (hfr1.trans hfr2).trans hfr3, fun s hr => hrec3 s (hrec2 s (hrec1 s hr))⟩
  | IMax a b =>
    dsimp only
    obtain ⟨⟨i1, en1⟩, mid1, c1Run, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre1⟩, hih1⟩ := ih () (en, a) mid (i1, en1) mid1 c1Run
    obtain ⟨src1, hwf1, hfr1, hrec1⟩ := hih1 hwf hleg
    rw [src1, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have hleg1 := allReplies_suffix (pre1 ▸ hleg)
    obtain ⟨⟨i2, en2⟩, mid2, c2Run, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre2⟩, hih2⟩ := ih () (en1, b) mid1 (i2, en2) mid2 c2Run
    obtain ⟨src2, hwf2, hfr2, hrec2⟩ := hih2 hwf1 hleg1
    rw [src2, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨i3, t'⟩, _, lRun, done⟩ := bind_body_ok run
    obtain ⟨src3, hwf3, hfr3, hrec3⟩ := hstep_level en2 (level_ast.Univ.IMax i1 i2) mid2 _ i3 t' hwf2
      (allReplies_suffix (pre2 ▸ hleg1)) lRun (MBody.evalWith_lift_ok done).1
    exact ⟨src3, hwf3, (hfr1.trans hfr2).trans hfr3, fun s hr => hrec3 s (hrec2 s (hrec1 s hr))⟩

private abbrev QuoteLoop0In :=
  core.ops.range.Range Usize × nbe.V × nbe.Engine × nbe.Head × U32 × U32 × nbe.List × nbe.Class ×
  U32 × U32 × nbe.List × alloc.vec.Vec U32 × env.Environment × synthetic.Context

private theorem quote_call_once_loop0_flat_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {it : core.ops.range.Range Usize} {v : nbe.V} {en : nbe.Engine}
    {h : nbe.Head} {sp n : U32} {l : nbe.List} {c : nbe.Class}
    {sp1 n1 : U32} {l1 : nbe.List} {levels : alloc.vec.Vec U32}
    {ev : env.Environment} {ctx : synthetic.Context}
    {en' : nbe.Engine} {levels' : alloc.vec.Vec U32} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
      it v en h sp n l c sp1 n1 l1 levels ev ctx).eval
      (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        it v en h sp n l c sp1 n1 l1 levels ev ctx).entry q = Result.ok ((en', levels'), rest)) :
    nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
      it v (withToken tok₀ en) h sp n l c sp1 n1 l1 levels ev ctx =
        Result.ok (withToken tok₀ en', levels') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0.eq_body] at run
  let spec (_ : Unit) (p : QuoteLoop0In) (start : Cursor pureSignature)
      (res : nbe.Engine × alloc.vec.Vec U32) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.2.2.1 → AllReplies (LegalReply pureClosures own) start →
        nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
          p.1 p.2.1 (withToken tok₀ p.2.2.1) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2 =
            Result.ok (withToken tok₀ res.1, res.2) ∧
          EvalTransferWF res.1 ∧ EngineStepFrame p.2.2.1 res.1 ∧
          (∀ strict, HasRecMode strict p.2.2.1 → HasRecMode strict res.1))
  apply (Body.mutual_spec (spec := spec) _ ?_ ()
    (it, v, en, h, sp, n, l, c, sp1, n1, l1, levels, ev, ctx) q (en', levels') rest run).2 hwf hleg
  intro _ ⟨it, v, en, h, sp, n, l, c, sp1, n1, l1, levels, ev, ctx⟩ calls ih start value finish run
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hwf hleg
  dsimp only at run ⊢
  rw [nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0.eq_def]
  obtain ⟨⟨o, it1⟩, ho, run⟩ := bind_lift_ok run
  rw [ho, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none =>
    have fin := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective fin
    exact ⟨rfl, hwf, EngineStepFrame.refl _, fun _ hr => hr⟩
  | some idx =>
    dsimp only
    obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
    rw [hi1, bind_ok]
    obtain ⟨⟨i2, en1⟩, mid, eRun, run⟩ := bind_body_ok run
    obtain ⟨eSrc, hwf1, hfr1, hrec1⟩ := engine_export_level_flat_sim tok₀ hwf hleg eRun
    rw [eSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, pre0⟩ := body_prefix _ _ eRun
    obtain ⟨⟨_, back⟩, hb, run⟩ := bind_lift_ok run
    rw [hb, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨src2, hwf2, hfr2, hrec2⟩ :=
      (ih () (it1, v, en1, h, sp, n, l, c, sp1, n1, l1, back i2, ev, ctx) mid value finish
        (MBody.evalWith_call_ok run)).2 hwf1 (allReplies_suffix (pre0 ▸ hleg))
    exact ⟨src2, hwf2, hfr1.trans hfr2, fun s hr => hrec2 s (hrec1 s hr)⟩

/-! ### 5. Four-member `nbe.Engine.quote` mutual group (`L015_1`) -/

private def quoteSpec (own : Option InputId) (tok₀ : limits.CancelToken) (i : Fin 4)
    (x : Twin.Body.Kernel.nbe.Engine.quote.In i) (q : Cursor pureSignature)
    (out : Twin.Body.Kernel.nbe.Engine.quote.Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
  (AllReplies (LegalReply pureClosures own) q →
    (∀ used, q = used ++ rest → AllFalsePolls used) →
    (Fin.cases (motive := fun i => Twin.Body.Kernel.nbe.Engine.quote.In i → Twin.Body.Kernel.nbe.Engine.quote.Out i → Prop)
      (fun (x : nbe.Engine × nbe.V) (out : core.result.Result U32 nbe.Fail × nbe.Engine) =>
        EvalTransferWF x.1 →
        nbe.Engine.quote (withToken tok₀ x.1) x.2 = Result.ok (out.1, withToken tok₀ out.2) ∧
          EvalTransferWF out.2 ∧ EngineStepFrame x.1 out.2 ∧
          (∀ strict, HasRecMode strict x.1 → HasRecMode strict out.2))
      (Fin.cases (motive := fun j => Twin.Body.Kernel.nbe.Engine.quote.In j.succ → Twin.Body.Kernel.nbe.Engine.quote.Out j.succ → Prop)
        (fun (x : nbe.Engine.quote.closure × nbe.Engine) (out : core.result.Result U32 nbe.Fail × nbe.Engine) =>
          EvalTransferWF x.2 →
          nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once
            x.1 (withToken tok₀ x.2) = Result.ok (out.1, withToken tok₀ out.2) ∧
            EvalTransferWF out.2 ∧ EngineStepFrame x.2 out.2 ∧
            (∀ strict, HasRecMode strict x.2 → HasRecMode strict out.2))
        (Fin.cases (motive := fun j => Twin.Body.Kernel.nbe.Engine.quote.In j.succ.succ → Twin.Body.Kernel.nbe.Engine.quote.Out j.succ.succ → Prop)
          (fun (x : nbe.Engine × nbe.V × nbe.V) (out : core.result.Result U32 nbe.Fail × nbe.Engine) =>
            EvalTransferWF x.1 →
            nbe.Engine.quote_body (withToken tok₀ x.1) x.2.1 x.2.2 = Result.ok (out.1, withToken tok₀ out.2) ∧
              EvalTransferWF out.2 ∧ EngineStepFrame x.1 out.2 ∧
              (∀ strict, HasRecMode strict x.1 → HasRecMode strict out.2))
          (Fin.cases (motive := fun j => Twin.Body.Kernel.nbe.Engine.quote.In j.succ.succ.succ → Twin.Body.Kernel.nbe.Engine.quote.Out j.succ.succ.succ → Prop)
            (fun (x : core.ops.range.Range Usize × nbe.Engine × U32 × U32)
                (s : _root_.Sum (nbe.Engine × U32) (core.result.Result U32 nbe.Fail × nbe.Engine)) =>
              EvalTransferWF x.2.1 →
              match s with
              | Sum.inl (en', e2) =>
                nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1
                  x.1 (withToken tok₀ x.2.1) x.2.2.1 x.2.2.2 = Result.ok (Sum.inl (withToken tok₀ en', e2)) ∧
                  EvalTransferWF en' ∧ EngineStepFrame x.2.1 en' ∧
                  (∀ strict, HasRecMode strict x.2.1 → HasRecMode strict en')
              | Sum.inr (res, en') =>
                nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1
                  x.1 (withToken tok₀ x.2.1) x.2.2.1 x.2.2.2 = Result.ok (Sum.inr (res, withToken tok₀ en')) ∧
                  EvalTransferWF en' ∧ EngineStepFrame x.2.1 en' ∧
                  (∀ strict, HasRecMode strict x.2.1 → HasRecMode strict en'))
            (fun j => j.elim0)))) i x out))

private theorem quote_entry_step (own : Option InputId) (tok₀ : limits.CancelToken)
    (x : Twin.Body.Kernel.nbe.Engine.quote.In (0 : Fin 4)) :
    MBodySpec (quoteSpec own tok₀) (quoteSpec own tok₀ (0 : Fin 4) x)
      (Twin.Body.Kernel.nbe.Engine.quote.members (0 : Fin 4) x) := by
  intro calls ih q out rest run
  have consumed := fun j y q1 w1 r1 c1 => (ih j y q1 w1 r1 c1).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hleg hfalse
  rcases x with ⟨en, v⟩; rcases out with ⟨res, en'⟩
  intro hwf
  dsimp only at run ⊢
  change (Twin.Body.Kernel.nbe.Engine.quote.member (en, v)).evalWith calls _ q = Result.ok ((res, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.member at run
  rw [nbe.Engine.quote.eq_def]
  unfold nbe.Engine.guarded
  obtain ⟨d1, hd1, run⟩ := bind_lift_ok run
  rw [show (withToken tok₀ en).depth = en.depth from rfl,
    show (withToken tok₀ en).depth_limit = en.depth_limit from rfl, hd1, bind_ok]
  by_cases hov : d1 > en.depth_limit
  · rw [ite_eq_left hov]
    replace run := (evalWith_dite_pos hov).symm.trans run
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨d0, hd0, fin⟩ := bind_eq_ok fin
    obtain ⟨⟨f, en1⟩, hfl, fin⟩ := bind_eq_ok fin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    rw [hd0, bind_ok]
    have hfl' := fail_depth_limit_tok tok₀ { en with depth := d0 } (f, en1) hfl
    erw [hfl', bind_ok]
    exact ⟨rfl, fail_depth_limit_frame (en := { en with depth := d0 })
      ⟨hwf.1, hwf.2, hwf.3, hwf.4, hwf.5, hwf.6, hwf.7, hwf.8⟩ hfl⟩
  · rw [ite_eq_right hov]
    replace run := (evalWith_dite_neg hov).symm.trans run
    obtain ⟨⟨r1, en1⟩, mid, call, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre1⟩, hih1⟩ := ih (1 : Fin 4) (v, { en with depth := d1 }) q (r1, en1) mid call
    have hp2 := member_prefix consumed _ _ run
    have hsp := allFalsePolls_split hfalse ⟨_, pre1⟩ hp2
    obtain ⟨src1, hwf1, hfr1, hrec1⟩ := hih1 hleg hsp.1
      ⟨hwf.1, hwf.2, hwf.3, hwf.4, hwf.5, hwf.6, hwf.7, hwf.8⟩
    have src1' : nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once
        v { withToken tok₀ en with depth := d1 } = Result.ok (r1, withToken tok₀ en1) := src1
    dsimp only
    erw [src1', bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨d0, hd0, fin⟩ := bind_eq_ok fin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    rw [show (withToken tok₀ en1).depth = en1.depth from rfl, hd0, bind_ok]
    exact ⟨rfl, ⟨hwf1.1, hwf1.2, hwf1.3, hwf1.4, hwf1.5, hwf1.6, hwf1.7, hwf1.8⟩,
      hfr1, fun s hr => hrec1 s hr⟩

private theorem quote_body_step (own : Option InputId) (tok₀ : limits.CancelToken)
    (x : Twin.Body.Kernel.nbe.Engine.quote.In (2 : Fin 4)) :
    MBodySpec (quoteSpec own tok₀) (quoteSpec own tok₀ (2 : Fin 4) x)
      (Twin.Body.Kernel.nbe.Engine.quote.members (2 : Fin 4) x) := by
  intro calls ih q out rest run
  have consumed := fun j y q1 w1 r1 c1 => (ih j y q1 w1 r1 c1).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hleg hfalse
  rcases x with ⟨en, v, xv⟩; rcases out with ⟨res, en'⟩
  intro hwf
  dsimp only at run ⊢
  change (Twin.Body.Kernel.nbe.Engine.quote_body.member (en, v, xv)).evalWith calls _ q =
    Result.ok ((res, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote_body.member at run
  rw [nbe.Engine.quote_body.eq_def]
  obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
  obtain ⟨v2, hv2, run⟩ := bind_lift_ok run
  obtain ⟨b, hb, run⟩ := bind_lift_ok run
  have hv1' : nbe.Engine.view (withToken tok₀ en) = Result.ok v1 := by rw [engine_view_tok]; exact hv1
  rw [hv1', bind_ok, hv2, bind_ok, hb, bind_ok]
  by_cases hlam : b = true
  · rw [ite_eq_left hlam]
    replace run := (evalWith_dite_pos hlam).symm.trans run
    obtain ⟨⟨r1, en1⟩, mid, aRun, run⟩ := bind_body_ok run
    obtain ⟨_, pre1⟩ := body_prefix _ _ aRun
    have hsp := allFalsePolls_split hfalse ⟨_, pre1⟩ (member_prefix consumed _ _ run)
    obtain ⟨aSrc, hwf1, hfr1, hrec1⟩ := l014_apply_false_poll_gen tok₀ hwf hleg hsp.1 aRun
    rw [aSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r1 with
    | Err e =>
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf1, hfr1, hrec1⟩
    | Ok val =>
      obtain ⟨src2, hwf2, hfr2, hrec2⟩ :=
        (ih (0 : Fin 4) (en1, val) mid (res, en') rest (MBody.evalWith_call_ok run)).2
          (allReplies_suffix (pre1 ▸ hleg)) hsp.2 hwf1
      exact ⟨src2, hwf2, hfr1.trans hfr2, fun s hr => hrec2 s (hrec1 s hr)⟩
  · rw [ite_eq_right hlam]
    replace run := (evalWith_dite_neg hlam).symm.trans run
    obtain ⟨⟨r1, en1⟩, mid, iRun, run⟩ := bind_body_ok run
    obtain ⟨_, pre1⟩ := body_prefix _ _ iRun
    have hsp := allFalsePolls_split hfalse ⟨_, pre1⟩ (member_prefix consumed _ _ run)
    obtain ⟨iSrc, hwf1, hfr1, hrec1⟩ := l014_instantiate_false_poll_gen tok₀ hwf hleg hsp.1 iRun
    rw [iSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r1 with
    | Err e =>
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf1, hfr1, hrec1⟩
    | Ok val =>
      obtain ⟨src2, hwf2, hfr2, hrec2⟩ :=
        (ih (0 : Fin 4) (en1, val) mid (res, en') rest (MBody.evalWith_call_ok run)).2
          (allReplies_suffix (pre1 ▸ hleg)) hsp.2 hwf1
      exact ⟨src2, hwf2, hfr1.trans hfr2, fun s hr => hrec2 s (hrec1 s hr)⟩

private theorem quote_spine_step (own : Option InputId) (tok₀ : limits.CancelToken)
    (x : Twin.Body.Kernel.nbe.Engine.quote.In (3 : Fin 4)) :
    MBodySpec (quoteSpec own tok₀) (quoteSpec own tok₀ (3 : Fin 4) x)
      (Twin.Body.Kernel.nbe.Engine.quote.members (3 : Fin 4) x) := by
  intro calls ih q out rest run
  have consumed := fun j y q1 w1 r1 c1 => (ih j y q1 w1 r1 c1).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hleg hfalse
  rcases x with ⟨it, en, e1, st⟩
  intro hwf
  dsimp only at run ⊢
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member
    (it, en, e1, st)).evalWith calls _ q = Result.ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member at run
  obtain ⟨⟨o, it1⟩, ho, run⟩ := bind_lift_ok run
  cases o with
  | none =>
    have fin := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective fin
    dsimp only
    rw [nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.eq_def,
      ho, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact ⟨trivial, hwf, EngineStepFrame.refl _, fun _ hr => hr⟩
  | some idx =>
    obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
    obtain ⟨i2, hi2, run⟩ := bind_lift_ok run
    obtain ⟨a, ha, run⟩ := bind_lift_ok run
    obtain ⟨⟨r1, en1⟩, mid1, qRun, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre1⟩, hih1⟩ := ih (0 : Fin 4) (en, a) q (r1, en1) mid1 qRun
    have hsp1 := allFalsePolls_split hfalse ⟨_, pre1⟩ (member_prefix consumed _ _ run)
    obtain ⟨qSrc, hwf1, hfr1, hrec1⟩ := hih1 hleg hsp1.1 hwf
    have hleg1 := allReplies_suffix (pre1 ▸ hleg)
    cases r1 with
    | Err err =>
      have fin := (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective fin
      dsimp only
      rw [nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.eq_def,
        ho, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      rw [hi1, bind_ok, hi2, bind_ok]; erw [ha, bind_ok]; rw [qSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      exact ⟨trivial, hwf1, hfr1, hrec1⟩
    | Ok val =>
      obtain ⟨⟨e2, t'⟩, mid2, appRun, run⟩ := bind_body_ok run
      obtain ⟨_, pre2⟩ := body_prefix _ _ appRun
      have hsp2 := allFalsePolls_split hsp1.2 ⟨_, pre2⟩ (member_prefix consumed _ _ run)
      rw [Twin.Body.Kernel.term.Terms.app.eq_body] at appRun
      obtain ⟨nSrc, ht', hu', hpre'⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF hwf1) hleg1 appRun
      have appSrc : term.Terms.app en1.t e1 val = Result.ok (e2, t') := nSrc
      have hwf1' : EvalTransferWF { en1 with t := t' } := EvalTransferWF.withTerms hwf1 ht' hu'
      have hfr1' : EngineStepFrame en { en1 with t := t' } := hfr1.trans ⟨rfl, rfl, hpre'⟩
      have hih2 := (ih (3 : Fin 4) (it1, { en1 with t := t' }, e2, st) mid2 out rest
        (MBody.evalWith_call_ok run)).2 (allReplies_suffix (pre2 ▸ hleg1)) hsp2.2 hwf1'
      cases out with
      | inl p =>
        rcases p with ⟨en', e3⟩
        dsimp only at hih2 ⊢
        rw [nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.eq_def,
          ho, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        rw [hi1, bind_ok, hi2, bind_ok]; erw [ha, bind_ok]; rw [qSrc, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        erw [appSrc, bind_ok]; simp only [Aeneas.Std.uncurry_apply_pair]
        exact ⟨hih2.1, hih2.2.1, hfr1'.trans hih2.2.2.1, fun st hr => hih2.2.2.2 st (hrec1 st hr)⟩
      | inr p =>
        rcases p with ⟨r', en'⟩
        dsimp only at hih2 ⊢
        rw [nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.eq_def,
          ho, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        rw [hi1, bind_ok, hi2, bind_ok]; erw [ha, bind_ok]; rw [qSrc, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        erw [appSrc, bind_ok]; simp only [Aeneas.Std.uncurry_apply_pair]
        exact ⟨hih2.1, hih2.2.1, hfr1'.trans hih2.2.2.1, fun st hr => hih2.2.2.2 st (hrec1 st hr)⟩

private def QuoteValueCase (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (val : nbe.Val) : Prop :=
  ∀ vw : nbe.View, nbe.Engine.view en = .ok vw → nbe.View.val vw v = .ok val →
      MBodySpec (quoteSpec own tok₀) (quoteSpec own tok₀ (1 : Fin 4) (v, en))
        (Twin.Body.Kernel.nbe.Engine.quote.members (1 : Fin 4) (v, en))

set_option hygiene false in
local macro "quote_value_observed" : tactic => `(tactic| (
  intro vw observedView observedValue calls ih q out rest run
  have consumed := fun j y q1 w1 r1 c1 => (ih j y q1 w1 r1 c1).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hleg hfalse
  rcases out with ⟨res, en'⟩
  intro hwf
  dsimp only at run ⊢
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = Result.ok ((res, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at run
  rw [nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.eq_def]
  obtain ⟨view, hvw, run⟩ := bind_lift_ok run
  have sameView := Result.ok_injective (hvw.symm.trans observedView)
  subst view
  obtain ⟨val, hval, run⟩ := bind_lift_ok run
  cases Result.ok_injective (hval.symm.trans observedValue)
  have hvw' : nbe.Engine.view (withToken tok₀ en) = Result.ok vw := by rw [engine_view_tok]; exact hvw
  rw [hvw', bind_ok, hval, bind_ok]
))

set_option hygiene false in
local macro "quote_neutral_prefix" : tactic => `(tactic| (
  dsimp only
  obtain ⟨s, mid1, hstep, run⟩ := MBody.evalWith_bind_ok run
  have hp1 := member_prefix consumed _ _ hstep
  have hp2 := member_prefix consumed _ _ run
  have hsp1 := allFalsePolls_split hfalse hp1 hp2
  obtain ⟨headPrefix, pre1⟩ := hp1
  have hleg1 := allReplies_suffix (u := headPrefix) (pre1 ▸ hleg)
  let sTok : _root_.Sum (nbe.Engine × nbe.Head × nbe.List × U32) (core.result.Result U32 nbe.Fail × nbe.Engine) :=
    match s with
    | Sum.inl (e, h', sp', e1) => Sum.inl (withToken tok₀ e, h', sp', e1)
    | Sum.inr (r, e) => Sum.inr (r, withToken tok₀ e)
  refine bind_ok_and (a := sTok)
    (P := Function.const _ (let target := s.elim Prod.fst Prod.snd
      EvalTransferWF target ∧ EngineStepFrame en target ∧ (∀ st, HasRecMode st en → HasRecMode st target)))
    ?_ (fun hHeadP => ?_)
))

set_option hygiene false in
local macro "quote_neutral_finish" : tactic => `(tactic| (
  cases s with
  | inr p =>
    rcases p with ⟨r0, e0⟩
    dsimp only [sTok]
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hHeadP⟩
  | inl p =>
    rcases p with ⟨e0, h0, sp1, e1⟩
    dsimp only [sTok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨hwf0, hfr0, hrec0⟩ := hHeadP
    obtain ⟨i0, hi0, run⟩ := bind_lift_ok run
    obtain ⟨spn, hspn, run⟩ := bind_lift_ok run
    obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
    rw [hi0, bind_ok]; erw [hspn, bind_ok]; rw [hi1, bind_ok]
    obtain ⟨s2, mid2, l1Run, run⟩ := bind_call_ok run
    obtain ⟨⟨consumedPrefix, pre2⟩, hih2⟩ := ih (3 : Fin 4) ({ start := 0#usize, «end» := i1 }, e0, e1, spn.start)
      mid1 s2 mid2 l1Run
    have hsp2 := allFalsePolls_split hsp1.2 ⟨consumedPrefix, pre2⟩ (member_prefix consumed _ _ run)
    have hih2' := hih2 hleg1 hsp2.1 hwf0
    cases s2 with
    | inl p2 =>
      rcases p2 with ⟨e2, e3⟩
      dsimp only at hih2' ⊢
      rw [hih2'.1, bind_ok]
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hih2'.2.1, hfr0.trans hih2'.2.2.1, fun st hr => hih2'.2.2.2 st (hrec0 st hr)⟩
    | inr p2 =>
      rcases p2 with ⟨r2, e2⟩
      dsimp only at hih2' ⊢
      rw [hih2'.1, bind_ok]
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hih2'.2.1, hfr0.trans hih2'.2.2.1, fun st hr => hih2'.2.2.2 st (hrec0 st hr)⟩
))

private theorem quote_neutral_var_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (level : U32) (payload : nbe.V) (sp : U32) :
    QuoteValueCase own tok₀ v en (.Neutral (.Var level payload) sp) := by
  quote_value_observed
  quote_neutral_prefix
  · dsimp only
    rw [show (withToken tok₀ en).d = en.d from rfl]
    by_cases hge : level >= en.d
    · rw [ite_eq_left hge]
      replace hstep := (evalWith_dite_pos hge).symm.trans hstep
      have fin := (MBody.evalWith_lift_ok hstep).1
      obtain ⟨⟨f, e1⟩, hf, fin⟩ := bind_eq_ok fin
      cases Result.ok_injective fin
      have hf' := Pure.nbe.Engine.fail_str.tok_ok tok₀ en _ (f, e1) hf
      erw [hf', bind_ok]
      exact ⟨rfl, fail_str_frame hwf hf⟩
    · rw [ite_eq_right hge]
      replace hstep := (evalWith_dite_neg hge).symm.trans hstep
      obtain ⟨i0, hi0, hstep⟩ := bind_lift_ok hstep
      obtain ⟨i1, hi1, hstep⟩ := bind_lift_ok hstep
      obtain ⟨⟨e0, t'⟩, checkedCursor, nRun, hstep⟩ := bind_body_ok hstep
      obtain ⟨nSrc, ht', hu', hpre'⟩ := term_node_flat_src (rest := checkedCursor) (TermsFlatWF.of_evalTransferWF hwf) hleg nRun
      have fin := (MBody.evalWith_lift_ok hstep).1
      cases Result.ok_injective fin
      refine ⟨?_, EvalTransferWF.withTerms hwf ht' hu', ⟨rfl, rfl, hpre'⟩, fun strict hr => show HasRecMode strict _ from hr⟩
      rw [hi0, bind_ok, hi1, bind_ok]
      erw [nSrc, bind_ok]
      rfl
  · quote_neutral_finish

private theorem quote_neutral_local_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (id : U32) (sp : U32) :
    QuoteValueCase own tok₀ v en (.Neutral (.Local id) sp) := by
  quote_value_observed
  quote_neutral_prefix
  · dsimp only
    obtain ⟨i0, hi0, hstep⟩ := bind_lift_ok hstep
    obtain ⟨li, hli, hstep⟩ := bind_lift_ok hstep
    have hli' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.LocalInfo) (withToken tok₀ en).s.locals i0 = Result.ok li := hli
    obtain ⟨⟨e0, t'⟩, checkedCursor, nRun, hstep⟩ := bind_body_ok hstep
    obtain ⟨nSrc, ht', hu', hpre'⟩ := term_node_flat_src (rest := checkedCursor) (TermsFlatWF.of_evalTransferWF hwf) hleg nRun
    have fin := (MBody.evalWith_lift_ok hstep).1
    cases Result.ok_injective fin
    refine ⟨?_, EvalTransferWF.withTerms hwf ht' hu', ⟨rfl, rfl, hpre'⟩, fun strict hr => show HasRecMode strict _ from hr⟩
    erw [hi0, bind_ok, hli', bind_ok, nSrc, bind_ok]
    rfl
  · quote_neutral_finish

private theorem quote_neutral_proj_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (n i : U32) (s1 : nbe.V) (sp : U32) :
    QuoteValueCase own tok₀ v en (.Neutral (.Proj n i s1) sp) := by
  quote_value_observed
  quote_neutral_prefix
  · dsimp only
    obtain ⟨⟨r0, e0⟩, mid2, qRun, hstep⟩ := bind_call_ok hstep
    obtain ⟨⟨consumedPrefix, pre2⟩, hih2⟩ := ih (0 : Fin 4) (en, s1) q (r0, e0) mid2 qRun
    have hsp2 := allFalsePolls_split hsp1.1 ⟨consumedPrefix, pre2⟩ (member_prefix consumed _ _ hstep)
    obtain ⟨qSrc, hwf0, hfr0, hrec0⟩ := hih2 hleg hsp2.1 hwf
    rw [qSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r0 with
    | Err err =>
      dsimp only
      have fin := (MBody.evalWith_lift_ok hstep).1
      cases Result.ok_injective fin
      exact ⟨rfl, hwf0, hfr0, hrec0⟩
    | Ok val0 =>
      dsimp only
      obtain ⟨⟨e1, t'⟩, checkedCursor, nRun, hstep⟩ := bind_body_ok hstep
      obtain ⟨nSrc, ht', hu', hpre'⟩ := term_node_flat_src (rest := checkedCursor) (TermsFlatWF.of_evalTransferWF hwf0)
        (allReplies_suffix (pre2 ▸ hleg)) nRun
      erw [nSrc, bind_ok]
      have fin := (MBody.evalWith_lift_ok hstep).1
      cases Result.ok_injective fin
      exact ⟨rfl, EvalTransferWF.withTerms hwf0 ht' hu', hfr0.trans ⟨rfl, rfl, hpre'⟩, hrec0⟩
  · quote_neutral_finish

private theorem quote_neutral_let_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (val0 ty0 : nbe.V) (sp : U32) :
    QuoteValueCase own tok₀ v en (.Neutral (.Let val0 ty0) sp) := by
  quote_value_observed
  quote_neutral_prefix
  · dsimp only
    obtain ⟨⟨r0, e0⟩, mid2, aRun, hstep⟩ := bind_body_ok hstep
    obtain ⟨_, pre2⟩ := body_prefix _ _ aRun
    have hsp2 := allFalsePolls_split hsp1.1 ⟨_, pre2⟩ (member_prefix consumed _ _ hstep)
    obtain ⟨aSrc, hwf0, hfr0, hrec0⟩ := l014_apply_spine_false_poll_gen tok₀ hwf hleg hsp2.1 aRun
    rw [aSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r0 with
    | Err err =>
      dsimp only
      have fin := (MBody.evalWith_lift_ok hstep).1
      cases Result.ok_injective fin
      exact ⟨rfl, hwf0, hfr0, hrec0⟩
    | Ok applied =>
      dsimp only
      obtain ⟨⟨r1, e1⟩, mid3, qRun, hstep⟩ := bind_call_ok hstep
      obtain ⟨⟨_, pre3⟩, hih3⟩ := ih (0 : Fin 4) (e0, applied) mid2 (r1, e1) mid3 qRun
      have hsp3 := allFalsePolls_split hsp2.2 ⟨_, pre3⟩ (member_prefix consumed _ _ hstep)
      obtain ⟨qSrc, hwf1, hfr1, hrec1⟩ := hih3 (allReplies_suffix (pre2 ▸ hleg)) hsp3.1 hwf0
      rw [qSrc, bind_ok]
      have fin := (MBody.evalWith_lift_ok hstep).1
      cases Result.ok_injective fin
      exact ⟨rfl, hwf1, hfr0.trans hfr1, fun s hr => hrec1 s (hrec0 s hr)⟩
  · quote_neutral_finish

private theorem quote_neutral_stuck_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (f : nbe.V) (sp : U32) :
    QuoteValueCase own tok₀ v en (.Neutral (.Stuck f) sp) := by
  quote_value_observed
  quote_neutral_prefix
  · dsimp only
    obtain ⟨⟨r0, e0⟩, mid2, qRun, hstep⟩ := bind_call_ok hstep
    obtain ⟨⟨consumedPrefix, pre2⟩, hih2⟩ := ih (0 : Fin 4) (en, f) q (r0, e0) mid2 qRun
    have hsp2 := allFalsePolls_split hsp1.1 ⟨consumedPrefix, pre2⟩ (member_prefix consumed _ _ hstep)
    obtain ⟨qSrc, hwf0, hfr0, hrec0⟩ := hih2 hleg hsp2.1 hwf
    rw [qSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r0 with
    | Err err =>
      dsimp only
      have fin := (MBody.evalWith_lift_ok hstep).1
      cases Result.ok_injective fin
      exact ⟨rfl, hwf0, hfr0, hrec0⟩
    | Ok val0 =>
      dsimp only
      have fin := (MBody.evalWith_lift_ok hstep).1
      cases Result.ok_injective fin
      exact ⟨rfl, hwf0, hfr0, hrec0⟩
  · quote_neutral_finish

private theorem quote_neutral_const_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (n : U32) (l : nbe.List) (c1 : nbe.Class) (sp : U32) :
    QuoteValueCase own tok₀ v en (.Neutral (.Const n l c1) sp) := by
  quote_value_observed
  quote_neutral_prefix
  · dsimp only
    obtain ⟨v2, hv2, hstep⟩ := bind_lift_ok hstep
    cases Result.ok_injective (hvw.symm.trans hv2)
    obtain ⟨s1, hs1, hstep⟩ := bind_lift_ok hstep
    obtain ⟨lv, hlv, hstep⟩ := bind_lift_ok hstep
    rw [bind_ok, hs1, bind_ok, hlv, bind_ok]
    obtain ⟨⟨e0, lv1⟩, mid2, l0Run, hstep⟩ := bind_body_ok hstep
    obtain ⟨l0Src, hwf0, hfr0, hrec0⟩ := quote_call_once_loop0_flat_sim tok₀ hwf hleg l0Run
    erw [l0Src, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨levelsPrefix, pre2⟩ := body_prefix _ _ l0Run
    obtain ⟨⟨e1, t'⟩, checkedCursor, cRun, hstep⟩ := bind_body_ok hstep
    obtain ⟨cSrc, ht', hu', hpre'⟩ := term_constant_flat_src (rest := checkedCursor) (TermsFlatWF.of_evalTransferWF hwf0)
      (allReplies_suffix (u := levelsPrefix) (pre2 ▸ hleg)) cRun
    erw [cSrc, bind_ok]
    have fin := (MBody.evalWith_lift_ok hstep).1
    cases Result.ok_injective fin
    exact ⟨rfl, EvalTransferWF.withTerms hwf0 ht' hu', hfr0.trans ⟨rfl, rfl, hpre'⟩, hrec0⟩
  · quote_neutral_finish

private theorem quote_value_sort_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (l : U32) : QuoteValueCase own tok₀ v en (.«Sort» l) := by
  quote_value_observed
  dsimp only
  obtain ⟨⟨l1, en1⟩, mid1, eRun, run⟩ := bind_body_ok run
  obtain ⟨eSrc, hwf1, hfr1, hrec1⟩ := engine_export_level_flat_sim tok₀ hwf hleg eRun
  rw [eSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨exportPrefix, pre1⟩ := body_prefix _ _ eRun
  obtain ⟨⟨i0, t'⟩, checkedCursor, nRun, run⟩ := bind_body_ok run
  obtain ⟨nSrc, ht', hu', hpre'⟩ := term_node_flat_src (rest := checkedCursor) (TermsFlatWF.of_evalTransferWF hwf1)
    (allReplies_suffix (u := exportPrefix) (pre1 ▸ hleg)) nRun
  erw [nSrc, bind_ok]
  have fin := (MBody.evalWith_lift_ok run).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  exact ⟨rfl, EvalTransferWF.withTerms hwf1 ht' hu', hfr1.trans ⟨rfl, rfl, hpre'⟩, hrec1⟩

private theorem quote_value_nat_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (i : U32) : QuoteValueCase own tok₀ v en (.Nat i) := by
  quote_value_observed
  dsimp only
  obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
  obtain ⟨a, ha, run⟩ := bind_lift_ok run
  obtain ⟨a1, ha1, run⟩ := bind_lift_ok run
  erw [hi1, bind_ok, ha, bind_ok, ha1, bind_ok]
  obtain ⟨⟨i2, t'⟩, checkedCursor, nRun, run⟩ := bind_body_ok run
  obtain ⟨nSrc, ht', hu', hpre'⟩ := term_node_flat_src (rest := checkedCursor) (TermsFlatWF.of_evalTransferWF hwf) hleg nRun
  erw [nSrc, bind_ok]
  have fin := (MBody.evalWith_lift_ok run).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  exact ⟨rfl, EvalTransferWF.withTerms hwf ht' hu', ⟨rfl, rfl, hpre'⟩, fun strict hr => show HasRecMode strict _ from hr⟩

private theorem quote_value_str_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (e : U32) : QuoteValueCase own tok₀ v en (.Str e) := by
  quote_value_observed
  dsimp only
  have fin := (MBody.evalWith_lift_ok run).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  exact ⟨rfl, hwf, EngineStepFrame.refl _, fun strict hr => show HasRecMode strict _ from hr⟩

private theorem quote_value_unused_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) : QuoteValueCase own tok₀ v en (.Unused) := by
  quote_value_observed
  dsimp only
  have fin := (MBody.evalWith_lift_ok run).1
  obtain ⟨⟨f, en1⟩, hf, fin⟩ := bind_eq_ok fin
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  erw [Pure.nbe.Engine.fail_str.tok_ok tok₀ en _ (f, en1) hf, bind_ok]
  exact ⟨rfl, fail_str_frame hwf hf⟩

set_option hygiene false in
local macro "quote_value_binder_node" : tactic => `(tactic| (
  obtain ⟨⟨i2, t'⟩, checkedCursor, nRun, run⟩ := bind_body_ok run
  obtain ⟨nSrc, ht', hu', hpre'⟩ := term_node_flat_src (rest := checkedCursor) (TermsFlatWF.of_evalTransferWF hwf3) hleg2 nRun
  erw [nSrc, bind_ok]
  have fin := (MBody.evalWith_lift_ok run).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  have hwf4 := EvalTransferWF.withTerms hwf3 ht' hu'
  exact ⟨rfl, ⟨hwf4.1, hwf4.2, hwf4.3, hwf4.4, hwf4.5, hwf4.6, hwf4.7, hwf4.8⟩,
    ((hfr0.trans hfr1).trans (hfr2.trans hfr3)).trans ⟨rfl, rfl, hpre'⟩,
    fun st hr => hrec3 st (hrec2 st (hrec1 st (hrec0 st hr)))⟩
))

set_option hygiene false in
local macro "quote_value_binder_ok" : tactic => `(tactic| (
  dsimp only
  obtain ⟨vw2, hvw2, run⟩ := bind_lift_ok run
  obtain ⟨vl2, hvl2, run⟩ := bind_lift_ok run
  obtain ⟨isLam, hisLam, run⟩ := bind_lift_ok run
  have hvw2' : nbe.Engine.view { withToken tok₀ en3 with d := ddec } = Result.ok vw2 := by
    rw [show { withToken tok₀ en3 with d := ddec } = withToken tok₀ { en3 with d := ddec } from rfl,
      engine_view_tok]
    exact hvw2
  rw [hvw2', bind_ok, hvl2, bind_ok, hisLam, bind_ok]
  by_cases hl : isLam = true
  · rw [ite_eq_left hl]
    replace run := (evalWith_dite_pos hl).symm.trans run
    quote_value_binder_node
  · rw [ite_eq_right hl]
    replace run := (evalWith_dite_neg hl).symm.trans run
    quote_value_binder_node
))

set_option hygiene false in
local macro "quote_value_binder_err" : tactic => `(tactic| (
  dsimp only
  have fin := (MBody.evalWith_lift_ok run).1
  obtain ⟨⟨f, en4⟩, hbf, fin⟩ := bind_eq_ok fin
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  have hbf' : nbe.diagnostic.Engine.binder_failure { withToken tok₀ en3 with d := ddec } val0 =
      Result.ok (f, withToken tok₀ en4) :=
    Pure.nbe.diagnostic.Engine.binder_failure.tok_ok tok₀ { en3 with d := ddec } val0 (f, en4) hbf
  rw [hbf', bind_ok]
  obtain ⟨hwf4, hfr4, hrec4⟩ := binder_failure_frame (en := { en3 with d := ddec })
    ⟨hwf3.1, hwf3.2, hwf3.3, hwf3.4, hwf3.5, hwf3.6, hwf3.7, hwf3.8⟩ hbf
  exact ⟨rfl, hwf4, ((hfr0.trans hfr1).trans (hfr2.trans hfr3)).trans hfr4,
    fun st hr => hrec4 st (hrec3 st (hrec2 st (hrec1 st (hrec0 st hr))))⟩
))

set_option hygiene false in
local macro "quote_value_binder_finish" : tactic => `(tactic| (
  obtain ⟨⟨xv, en2⟩, hfrsh, run⟩ := bind_lift_ok run
  obtain ⟨hwf2, hfr2, hrec2⟩ := fresh_frame hwf1 hfrsh
  have hfrsh' : nbe.Engine.fresh (withToken tok₀ en1) en1.d val0 = Result.ok (xv, withToken tok₀ en2) :=
    Pure.nbe.Engine.fresh.tok_ok tok₀ en1 en1.d val0 (xv, en2) hfrsh
  erw [hfrsh', bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨dinc, hdinc, run⟩ := bind_lift_ok run
  rw [show (withToken tok₀ en2).d = en2.d from rfl, hdinc, bind_ok]
  obtain ⟨⟨r2, en3⟩, mid2, qbRun, run⟩ := bind_call_ok run
  obtain ⟨⟨consumedPrefix, pre2⟩, hih2⟩ := ih (2 : Fin 4) ({ en2 with d := dinc }, v, xv) mid1 (r2, en3) mid2 qbRun
  have hsp2 := allFalsePolls_split hsp1.2 ⟨consumedPrefix, pre2⟩ (member_prefix consumed _ _ run)
  obtain ⟨qbSrc, hwf3, hfr3, hrec3⟩ := hih2 hleg1 hsp2.1
    ⟨hwf2.1, hwf2.2, hwf2.3, hwf2.4, hwf2.5, hwf2.6, hwf2.7, hwf2.8⟩
  rw [show { withToken tok₀ en2 with d := dinc } = withToken tok₀ { en2 with d := dinc } from rfl,
    qbSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have hleg2 := allReplies_suffix (pre2 ▸ hleg1)
  obtain ⟨ddec, hddec, run⟩ := bind_lift_ok run
  rw [show (withToken tok₀ en3).d = en3.d from rfl, hddec, bind_ok]
  cases r2 with
  | Err err => quote_value_binder_err
  | Ok body => quote_value_binder_ok
))

set_option hygiene false in
local macro "quote_value_binder_replay" : tactic => `(tactic| (
  dsimp only
  obtain ⟨⟨r0, en0⟩, mid0, ldRun, run⟩ := bind_body_ok run
  obtain ⟨consumedPrefix, pre0⟩ := body_prefix _ _ ldRun
  have hsp0 := allFalsePolls_split hfalse ⟨consumedPrefix, pre0⟩ (member_prefix consumed _ _ run)
  obtain ⟨ldSrc, hwf0, hfr0, hrec0⟩ := l014_lam_domain_false_poll_gen tok₀ hwf hleg hsp0.1 ldRun
  rw [ldSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have hleg0 := allReplies_suffix (pre0 ▸ hleg)
  cases r0 with
  | Err err =>
    dsimp only
    have fin := (MBody.evalWith_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf0, hfr0, hrec0⟩
  | Ok val0 =>
    dsimp only
    obtain ⟨⟨r1, en1⟩, mid1, qRun, run⟩ := bind_call_ok run
    obtain ⟨⟨consumedPrefix, pre1⟩, hih1⟩ := ih (0 : Fin 4) (en0, val0) mid0 (r1, en1) mid1 qRun
    have hsp1 := allFalsePolls_split hsp0.2 ⟨consumedPrefix, pre1⟩ (member_prefix consumed _ _ run)
    obtain ⟨qSrc, hwf1, hfr1, hrec1⟩ := hih1 hleg0 hsp1.1 hwf0
    rw [qSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have hleg1 := allReplies_suffix (pre1 ▸ hleg0)
    cases r1 with
    | Err err =>
      dsimp only
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf1, hfr0.trans hfr1, fun st hr => hrec1 st (hrec0 st hr)⟩
    | Ok val1 =>
      dsimp only
      quote_value_binder_finish
))

private theorem quote_value_lam_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (domain : U32) (scope : nbe.EnvId) (body : U32) :
    QuoteValueCase own tok₀ v en (.Lam domain scope body) := by
  quote_value_observed
  quote_value_binder_replay

private theorem quote_value_pi_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (domain : U32) (scope : nbe.EnvId) (body : U32) :
    QuoteValueCase own tok₀ v en (.Pi domain scope body) := by
  quote_value_observed
  quote_value_binder_replay

private theorem quote_value_lamType_case (own : Option InputId) (tok₀ : limits.CancelToken)
    (v : nbe.V) (en : nbe.Engine) (domain : nbe.V) (scope : nbe.EnvId) (body : U32) :
    QuoteValueCase own tok₀ v en (.LamType domain scope body) := by
  quote_value_observed
  quote_value_binder_replay

private theorem quote_value_step (own : Option InputId) (tok₀ : limits.CancelToken)
    (x : Twin.Body.Kernel.nbe.Engine.quote.In (1 : Fin 4)) :
    MBodySpec (quoteSpec own tok₀) (quoteSpec own tok₀ (1 : Fin 4) x)
      (Twin.Body.Kernel.nbe.Engine.quote.members (1 : Fin 4) x) := by
  intro calls ih q out rest run
  rcases x with ⟨v, en⟩
  have observed := run
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = .ok (out, rest) at observed
  dsimp only [Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member]
    at observed
  obtain ⟨vw, hvw, observed⟩ := bind_lift_ok observed
  obtain ⟨val, hval, -⟩ := bind_lift_ok observed
  cases val with
  | Neutral h sp =>
    cases h with
    | Var level payload => exact quote_neutral_var_case own tok₀ v en level payload sp vw hvw hval calls ih q out rest run
    | Local id => exact quote_neutral_local_case own tok₀ v en id sp vw hvw hval calls ih q out rest run
    | Let val0 ty0 => exact quote_neutral_let_case own tok₀ v en val0 ty0 sp vw hvw hval calls ih q out rest run
    | Proj n i s => exact quote_neutral_proj_case own tok₀ v en n i s sp vw hvw hval calls ih q out rest run
    | Stuck f => exact quote_neutral_stuck_case own tok₀ v en f sp vw hvw hval calls ih q out rest run
    | Const n l c => exact quote_neutral_const_case own tok₀ v en n l c sp vw hvw hval calls ih q out rest run
  | Lam domain scope body => exact quote_value_lam_case own tok₀ v en domain scope body vw hvw hval calls ih q out rest run
  | Pi domain scope body => exact quote_value_pi_case own tok₀ v en domain scope body vw hvw hval calls ih q out rest run
  | LamType domain scope body =>
    exact quote_value_lamType_case own tok₀ v en domain scope body vw hvw hval calls ih q out rest run
  | «Sort» level => exact quote_value_sort_case own tok₀ v en level vw hvw hval calls ih q out rest run
  | Nat literal => exact quote_value_nat_case own tok₀ v en literal vw hvw hval calls ih q out rest run
  | Str literal => exact quote_value_str_case own tok₀ v en literal vw hvw hval calls ih q out rest run
  | Unused => exact quote_value_unused_case own tok₀ v en vw hvw hval calls ih q out rest run

private theorem quote_knot_step (own : Option InputId) (tok₀ : limits.CancelToken) :
    ∀ i x, MBodySpec (quoteSpec own tok₀) (quoteSpec own tok₀ i x)
      (Twin.Body.Kernel.nbe.Engine.quote.members i x) := by
  intro i x
  match i with
  | ⟨0, bound⟩ => exact quote_entry_step own tok₀ x
  | ⟨1, bound⟩ => exact quote_value_step own tok₀ x
  | ⟨2, bound⟩ => exact quote_body_step own tok₀ x
  | ⟨3, bound⟩ => exact quote_spine_step own tok₀ x
  | ⟨remaining + 4, bound⟩ => exact absurd bound (by omega)

theorem engine_quote_false_poll_sim_gen
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Twin.Body.Kernel.nbe.Engine.quote en v).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.quote (withToken tok₀ en) v = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.Engine.quote.eq_body] at run
  exact (Body.mutual_spec (spec := quoteSpec own tok₀) Twin.Body.Kernel.nbe.Engine.quote.members
    (quote_knot_step own tok₀) (0 : Fin 4) (en, v) q (res, en') rest run).2 hleg hfalse hwf

/-! ### 6. `nbe.diagnostic.*` false-poll simulation & `RecordedModeOK` restoration -/

private abbrev DiagExprLoop00In :=
  core.slice.iter.IterMut U32 × (core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32) ×
  nbe.Engine × U32 × U32 × U32 × alloc.vec.Vec U32 × Usize × alloc.vec.Vec U32 × U32 ×
  alloc.sync.Arc (Slice U32) × U32 × Slice scope_backend.PackedNode × Slice (Array U32 2#usize) ×
  Slice env.DeclMeta × env.Environment × synthetic.Context ×
  Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
  env.Environment × synthetic.Context

private theorem diagnostic_expr_loop0_loop0_flat_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {p : DiagExprLoop00In}
    {res : nbe.Engine × core.slice.iter.IterMut U32 × (core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32)}
    (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF p.2.2.1)
    (hleg : AllReplies (LegalReply pureClosures own) q)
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
    nbe.diagnostic.diagnostic_expr_loop0_loop0
      p.1 p.2.1 (withToken tok₀ p.2.2.1) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = Result.ok (withToken tok₀ res.1, res.2.1, res.2.2) ∧
      EvalTransferWF res.1 ∧ EngineStepFrame p.2.2.1 res.1 ∧
      (∀ strict, HasRecMode strict p.2.2.1 → HasRecMode strict res.1) := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0.eq_body] at run
  let spec (_ : Unit) (p : DiagExprLoop00In) (start : Cursor pureSignature)
      (res : nbe.Engine × core.slice.iter.IterMut U32 × (core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32))
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.2.2.1 → AllReplies (LegalReply pureClosures own) start →
        nbe.diagnostic.diagnostic_expr_loop0_loop0
          p.1 p.2.1 (withToken tok₀ p.2.2.1) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = Result.ok (withToken tok₀ res.1, res.2.1, res.2.2) ∧
          EvalTransferWF res.1 ∧ EngineStepFrame p.2.2.1 res.1 ∧
          (∀ strict, HasRecMode strict p.2.2.1 → HasRecMode strict res.1))
  apply (Body.mutual_spec (spec := spec) _ ?_ () p q res rest run).2 hwf hleg
  intro _ p calls ih start value finish run
  rcases p with ⟨it, bk, en, i, e, len, vars, ment, vals, sub, ps, i1, s, s1, s2, e1, c, s3, s4, s5, e2, c1⟩
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hwf hleg
  dsimp only at run ⊢
  rw [nbe.diagnostic.diagnostic_expr_loop0_loop0.eq_def]
  obtain ⟨⟨o, it1, nb⟩, ho, run⟩ := bind_lift_ok run
  rw [ho, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none =>
    have fin := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective fin
    exact ⟨rfl, hwf, EngineStepFrame.refl _, fun _ hr => hr⟩
  | some lv =>
    dsimp only
    obtain ⟨⟨lv1, en1⟩, mid, eRun, run⟩ := bind_body_ok run
    obtain ⟨eSrc, hwf1, hfr1, hrec1⟩ := engine_export_level_flat_sim tok₀ hwf hleg eRun
    rw [eSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, pre0⟩ := body_prefix _ _ eRun
    obtain ⟨src2, hwf2, hfr2, hrec2⟩ :=
      (ih () (it1, fun im => bk (nb im (some lv1)), en1, i, e, len, vars, ment, vals, sub, ps, i1,
        s, s1, s2, e1, c, s3, s4, s5, e2, c1) mid value finish (MBody.evalWith_call_ok run)).2
        hwf1 (allReplies_suffix (pre0 ▸ hleg))
    exact ⟨src2, hwf2, hfr1.trans hfr2, fun st hr => hrec2 st (hrec1 st hr)⟩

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

start_proof diagnostic_expr_loop0_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {it : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {e : nbe.Engine}
    {i e1 len : U32} {vars : alloc.vec.Vec U32} {ment : Usize} {vals : alloc.vec.Vec U32}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e2 : env.Environment} {c : synthetic.Context}
    {res : DiagExprLoop0Out} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF e)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0
      it e i e1 len vars ment vals s s1 s2 e2 c).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0
      it e i e1 len vars ment vals s s1 s2 e2 c).entry q = Result.ok (res, rest)) :
    match res with
    | Sum.inl (out, en') =>
      nbe.diagnostic.diagnostic_expr_loop0
        it (withToken tok₀ e) i e1 len vars ment vals s s1 s2 e2 c =
          Result.ok (Sum.inl (out, withToken tok₀ en')) ∧
        EvalTransferWF en' ∧ EngineStepFrame e en' ∧
        (∀ strict, HasRecMode strict e → HasRecMode strict en')
    | Sum.inr (r, en', it', bk') =>
      nbe.diagnostic.diagnostic_expr_loop0
        it (withToken tok₀ e) i e1 len vars ment vals s s1 s2 e2 c =
          Result.ok (Sum.inr (r, withToken tok₀ en', it', bk')) ∧
        EvalTransferWF en' ∧ EngineStepFrame e en' ∧
        (∀ strict, HasRecMode strict e → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0.eq_body] at run
  let spec (_ : Unit) (p : DiagExprLoop0In) (start : Cursor pureSignature)
      (res : DiagExprLoop0Out) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.2.1 → AllReplies (LegalReply pureClosures own) start →
        (∀ used, start = used ++ finish → AllFalsePolls used) →
        match res with
        | Sum.inl (out, en') =>
          nbe.diagnostic.diagnostic_expr_loop0
            p.1 (withToken tok₀ p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2 =
              Result.ok (Sum.inl (out, withToken tok₀ en')) ∧
            EvalTransferWF en' ∧ EngineStepFrame p.2.1 en' ∧
            (∀ strict, HasRecMode strict p.2.1 → HasRecMode strict en')
        | Sum.inr (r, en', it', bk') =>
          nbe.diagnostic.diagnostic_expr_loop0
            p.1 (withToken tok₀ p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2 =
              Result.ok (Sum.inr (r, withToken tok₀ en', it', bk')) ∧
            EvalTransferWF en' ∧ EngineStepFrame p.2.1 en' ∧
            (∀ strict, HasRecMode strict p.2.1 → HasRecMode strict en'))
  suffices hmain : spec () (it, e, i, e1, len, vars, ment, vals, s, s1, s2, e2, c) q res rest by
    have hres := hmain.2 hwf hleg hfalse
    cases res with
    | inl pv => rcases pv with ⟨out, en'⟩; exact hres
    | inr pv => rcases pv with ⟨r', en', it', bk'⟩; exact hres
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (it, e, i, e1, len, vars, ment, vals, s, s1, s2, e2, c) q res rest run
  intro _ p calls ih start value finish run
  rcases p with ⟨it, e, i, e1, len, vars, ment, vals, s, s1, s2, e2, c⟩
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hwf hleg hfalse
  dsimp only at run ⊢
  rw [nbe.diagnostic.diagnostic_expr_loop0.eq_def]
  obtain ⟨⟨o, it1⟩, ho, run⟩ := bind_lift_ok run
  rw [ho, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o
  case' some i1 =>
    dsimp only
    clear * - hwf hleg hfalse consumed ih run tok₀ e i e1 len vars ment vals s s1 s2 e2 c it1 i1 value finish
  case' none =>
    dsimp only
    clear * - hwf hleg consumed run tok₀ e i e1 len vars ment vals s s1 s2 e2 c

resume_proof diagnostic_expr_loop0_false_poll_sim := by
  obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
  obtain ⟨envn, henvn, run⟩ := bind_lift_ok run
  have henvn' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode)
      (withToken tok₀ e).s.envs i1 = Result.ok envn := henvn
  rw [hi1, bind_ok, henvn', bind_ok]
  obtain ⟨⟨e3, e4⟩, mid1, subStep, run⟩ := MBody.evalWith_bind_ok run
  have hp1 := member_prefix consumed _ _ subStep
  obtain ⟨_, pre1⟩ := hp1
  have hleg1 := allReplies_suffix (pre1 ▸ hleg)
  have hSub : (if envn.subst = nbe.NONE then Result.ok (withToken tok₀ e, e1) else do
      let i2 ← lift (UScalar.cast .Usize envn.subst)
      let s3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Subst) e.s.substs i2
      let params ← lift (alloc.sync.Arc.clone s3.params)
      let v ← nbe.Engine.view (withToken tok₀ e)
      let i3 ← lift (UScalar.cast .Usize envn.subst)
      let s4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Subst) e.s.substs i3
      let s5 ← nbe.View.levels v s4.levels
      let levels ← alloc.slice.Slice.to_vec core.clone.CloneU32 s5
      let (iter2, into_iter_back) ← MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
        alloc.alloc.Global levels
      let (e5, im, back) ← nbe.diagnostic.diagnostic_expr_loop0_loop0 iter2 (fun im1 => im1)
        (withToken tok₀ e) i e1 len vars ment vals envn.subst params nbe.NONE s s1 s2 e2 c
        e.packed e.extra e.decl_meta e.env e.context
      let s6 ← lift (alloc.sync.Arc.deref params)
      let im1 := back im
      let levels1 := into_iter_back im1
      let s7 := alloc.vec.Vec.deref levels1
      let (e6, t) ← term.Terms.instantiate_levels e5.t e1 s6 s7
      Result.ok ({ e5 with t }, e6)) = Result.ok (withToken tok₀ e3, e4) ∧
      EvalTransferWF e3 ∧ EngineStepFrame e e3 ∧ (∀ st, HasRecMode st e → HasRecMode st e3) := by
    by_cases hnone : envn.subst = nbe.NONE
    · rw [ite_eq_left hnone]
      have fin := (MBody.evalWith_lift_ok ((evalWith_dite_pos hnone).symm.trans subStep)).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf, EngineStepFrame.refl _, fun _ hr => hr⟩
    · rw [ite_eq_right hnone]
      replace subStep := (evalWith_dite_neg hnone).symm.trans subStep
      obtain ⟨i2, hi2, subStep⟩ := bind_lift_ok subStep
      obtain ⟨s3, hs3, subStep⟩ := bind_lift_ok subStep
      obtain ⟨ps, hps, subStep⟩ := bind_lift_ok subStep
      obtain ⟨vw, hvw, subStep⟩ := bind_lift_ok subStep
      obtain ⟨i3, hi3, subStep⟩ := bind_lift_ok subStep
      obtain ⟨s4, hs4, subStep⟩ := bind_lift_ok subStep
      cases Result.ok_injective (hi2.symm.trans hi3)
      cases Result.ok_injective (hs3.symm.trans hs4)
      obtain ⟨s5, hs5, subStep⟩ := bind_lift_ok subStep
      obtain ⟨lvs, hlvs, subStep⟩ := bind_lift_ok subStep
      obtain ⟨⟨it2, iib⟩, hit2, subStep⟩ := bind_lift_ok subStep
      have hvw' : nbe.Engine.view (withToken tok₀ e) = Result.ok vw := by rw [engine_view_tok]; exact hvw
      rw [hi2, bind_ok, hs3, bind_ok, hps, bind_ok, hvw', bind_ok, bind_ok, hs3, bind_ok,
        hs5, bind_ok, hlvs, bind_ok, hit2, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨⟨e5, im, bk⟩, mid2, l00Run, subStep⟩ := bind_body_ok subStep
      obtain ⟨l00Src, hwf5, hfr5, hrec5⟩ := diagnostic_expr_loop0_loop0_flat_sim
        (p := (it2, fun im1 => im1, e, i, e1, len, vars, ment, vals, envn.subst, ps, nbe.NONE,
          s, s1, s2, e2, c, e.packed, e.extra, e.decl_meta, e.env, e.context))
        tok₀ hwf hleg l00Run
      rw [l00Src, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, pre2⟩ := body_prefix _ _ l00Run
      obtain ⟨s6, hs6, subStep⟩ := bind_lift_ok subStep
      rw [hs6, bind_ok]
      obtain ⟨⟨e6, t'⟩, _, ilRun, subStep⟩ := bind_body_ok subStep
      obtain ⟨ilSrc, ht', hlm', hpre'⟩ := terms_instantiate_levels_flat_src
        (TermsFlatWF.of_evalTransferWF hwf5) hwf5.termLevelMapFlat (allReplies_suffix (pre2 ▸ hleg)) ilRun
      erw [ilSrc, bind_ok]
      have fin := (MBody.evalWith_lift_ok subStep).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, evalTransferWF_withTerms_levels hwf5 ht' hlm', hfr5.trans ⟨rfl, rfl, hpre'⟩, hrec5⟩
  erw [hSub.1, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨hwf3, hfr3, hrec3⟩ := hSub.2
  obtain ⟨⟨i2, t'⟩, _, smRun, run⟩ := bind_body_ok run
  obtain ⟨smSrc, ht', hu', hpre'⟩ := terms_subst_many_flat_src (TermsFlatWF.of_evalTransferWF hwf3) hleg1 smRun
  erw [smSrc, bind_ok]
  have fin := (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective fin
  exact ⟨rfl, EvalTransferWF.withTerms hwf3 ht' hu', hfr3.trans ⟨rfl, rfl, hpre'⟩, hrec3⟩

resume_proof diagnostic_expr_loop0_false_poll_sim := by
  obtain ⟨s3, mid1, step3, run⟩ := MBody.evalWith_bind_ok run
  have hp1 := member_prefix consumed _ _ step3
  have hp2 := member_prefix consumed _ _ run
  have hsp1 := allFalsePolls_split hfalse hp1 hp2
  obtain ⟨_, pre1⟩ := hp1
  have hleg1 := allReplies_suffix (pre1 ▸ hleg)
  have hS3 : (if ment > 0#usize then do
      let i2 ← lift (Usize.wrapping_sub ment 1#usize)
      let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) vars i2
      if i3 = i1 then do
        let ment1 ← lift (Usize.wrapping_sub ment 1#usize)
        let (r, eng) ← nbe.Engine.lookup (withToken tok₀ e) i i1
        match r with
        | core.result.Result.Ok val => do
          let (r1, eng1) ← nbe.Engine.quote eng val
          match r1 with
          | core.result.Result.Ok val1 => Result.ok (Sum.inr (Sum.inl (eng1, ment1, it1, val1)))
          | core.result.Result.Err _ => Result.ok (Sum.inr (Sum.inr (r1, eng1, it1, fun r2 => r2)))
        | core.result.Result.Err e3 =>
          Result.ok (Sum.inr (Sum.inr (core.result.Result.Err e3, eng, it1, fun r1 => r1)))
      else Result.ok (Sum.inl it1)
    else Result.ok (Sum.inl it1)) =
    Result.ok (match s3 with
      | Sum.inl r => Sum.inl r
      | Sum.inr (Sum.inl (eng, m1, it2, v1)) => Sum.inr (Sum.inl (withToken tok₀ eng, m1, it2, v1))
      | Sum.inr (Sum.inr (r1, eng, it2, bk)) => Sum.inr (Sum.inr (r1, withToken tok₀ eng, it2, bk))) ∧
    (match s3 with
     | Sum.inl _ => True
     | Sum.inr (Sum.inl (eng, _, _, _)) =>
       EvalTransferWF eng ∧ EngineStepFrame e eng ∧ (∀ st, HasRecMode st e → HasRecMode st eng)
     | Sum.inr (Sum.inr (_, eng, _, _)) =>
       EvalTransferWF eng ∧ EngineStepFrame e eng ∧ (∀ st, HasRecMode st e → HasRecMode st eng)) := by
    by_cases hgt : ment > 0#usize
    · replace step3 := (evalWith_dite_pos hgt).symm.trans step3
      obtain ⟨i2, hi2, step3⟩ := bind_lift_ok step3
      obtain ⟨i3, hi3, step3⟩ := bind_lift_ok step3
      by_cases heq : i3 = i1
      · replace step3 := (evalWith_dite_pos heq).symm.trans step3
        obtain ⟨ment1, hment1, step3⟩ := bind_lift_ok step3
        cases Result.ok_injective (hi2.symm.trans hment1)
        obtain ⟨⟨r0, eng0⟩, hlk, step3⟩ := bind_lift_ok step3
        obtain ⟨hwf0, hfr0, hrec0⟩ := lookup_frame hwf hlk
        cases r0 with
        | Err err =>
          have fin := (MBody.evalWith_lift_ok step3).1
          cases Result.ok_injective fin
          refine ⟨?_, hwf0, hfr0, hrec0⟩
          rw [ite_eq_left hgt, hi2, bind_ok, hi3, bind_ok, ite_eq_left heq, bind_ok,
            lookup_tok tok₀ e i i1 (core.result.Result.Err err, eng0) hlk, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
        | Ok val0 =>
          obtain ⟨⟨r1, eng1⟩, midQ, qRun, step3⟩ := bind_body_ok step3
          obtain ⟨_, preQ⟩ := body_prefix _ _ qRun
          have hspQ := allFalsePolls_split hsp1.1 ⟨_, preQ⟩ (member_prefix consumed _ _ step3)
          obtain ⟨qSrc, hwf1, hfr1, hrec1⟩ := engine_quote_false_poll_sim_gen tok₀ hwf0 hleg hspQ.1 qRun
          have fin := (MBody.evalWith_lift_ok step3).1
          cases r1 with
          | Ok v1 =>
            cases Result.ok_injective fin
            refine ⟨?_, hwf1, hfr0.trans hfr1, fun st hr => hrec1 st (hrec0 st hr)⟩
            rw [ite_eq_left hgt, hi2, bind_ok, hi3, bind_ok, ite_eq_left heq, bind_ok,
              lookup_tok tok₀ e i i1 (core.result.Result.Ok val0, eng0) hlk, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            rw [qSrc, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
          | Err e3 =>
            cases Result.ok_injective fin
            refine ⟨?_, hwf1, hfr0.trans hfr1, fun st hr => hrec1 st (hrec0 st hr)⟩
            rw [ite_eq_left hgt, hi2, bind_ok, hi3, bind_ok, ite_eq_left heq, bind_ok,
              lookup_tok tok₀ e i i1 (core.result.Result.Ok val0, eng0) hlk, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            rw [qSrc, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
      · have fin := (MBody.evalWith_lift_ok ((evalWith_dite_neg heq).symm.trans step3)).1
        cases Result.ok_injective fin
        refine ⟨?_, trivial⟩
        rw [ite_eq_left hgt, hi2, bind_ok, hi3, bind_ok, ite_eq_right heq]
    · have fin := (MBody.evalWith_lift_ok ((evalWith_dite_neg hgt).symm.trans step3)).1
      cases Result.ok_injective fin
      exact ⟨by rw [ite_eq_right hgt], trivial⟩
  erw [hS3.1, bind_ok]
  obtain ⟨s4, mid2, step4, run⟩ := MBody.evalWith_bind_ok run
  have hp3 := member_prefix consumed _ _ step4
  have hp4 := member_prefix consumed _ _ run
  have hsp2 := allFalsePolls_split hsp1.2 hp3 hp4
  obtain ⟨_, pre3⟩ := hp3
  have hleg2 := allReplies_suffix (pre3 ▸ hleg1)
  clear * - hwf hleg1 hleg2 hsp2 ih run step4 s3 hS3 mid2 value finish tok₀ e i e1 len vars ment vals s s1 s2 e2 c

finish_proof diagnostic_expr_loop0_false_poll_sim := by
  cases s3 with
  | inl r =>
    dsimp only
    obtain ⟨⟨t1, t'⟩, _, nRun, step4⟩ := bind_body_ok step4
    obtain ⟨nSrc, ht', hu', hpre'⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF hwf) hleg1 nRun
    have fin := (MBody.evalWith_lift_ok step4).1
    cases Result.ok_injective fin
    have hwf4 : EvalTransferWF { e with t := t' } := EvalTransferWF.withTerms hwf ht' hu'
    have hfr4 : EngineStepFrame e { e with t := t' } := ⟨rfl, rfl, hpre'⟩
    obtain ⟨vals1, hvals1, run⟩ := bind_lift_ok run
    have hih2 := (ih () (r, { e with t := t' }, i, e1, len, vars, ment, vals1, s, s1, s2, e2, c) mid2 value finish
      (MBody.evalWith_call_ok run)).2 hwf4 hleg2 hsp2.2
    cases value with
    | inl pv =>
      rcases pv with ⟨out, en'⟩
      dsimp only at hih2 ⊢
      refine ⟨?_, hih2.2.1, hfr4.trans hih2.2.2.1, hih2.2.2.2⟩
      erw [nSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      rw [bind_ok]
      change Aeneas.Std.bind (vals.push t1) (fun values1 =>
        nbe.diagnostic.diagnostic_expr_loop0 r { withToken tok₀ e with t := t' } i e1 len vars ment values1 s s1 s2 e2 c) = _
      rw [hvals1, bind_ok]
      exact hih2.1
    | inr pv =>
      rcases pv with ⟨r', en', it', bk'⟩
      dsimp only at hih2 ⊢
      refine ⟨?_, hih2.2.1, hfr4.trans hih2.2.2.1, hih2.2.2.2⟩
      erw [nSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      rw [bind_ok]
      change Aeneas.Std.bind (vals.push t1) (fun values1 =>
        nbe.diagnostic.diagnostic_expr_loop0 r { withToken tok₀ e with t := t' } i e1 len vars ment values1 s s1 s2 e2 c) = _
      rw [hvals1, bind_ok]
      exact hih2.1
  | inr s5 =>
    rcases s5 with ⟨eng, m1, it2, v1⟩ | ⟨r1, eng, it2, bk⟩
    · dsimp only
      have fin := (MBody.evalWith_lift_ok step4).1
      cases Result.ok_injective fin
      obtain ⟨hwf4, hfr4, hrec4⟩ := hS3.2
      obtain ⟨vals1, hvals1, run⟩ := bind_lift_ok run
      have hih2 := (ih () (it2, eng, i, e1, len, vars, m1, vals1, s, s1, s2, e2, c) mid2 value finish
        (MBody.evalWith_call_ok run)).2 hwf4 hleg2 hsp2.2
      cases value with
      | inl pv =>
        rcases pv with ⟨out, en'⟩
        dsimp only at hih2 ⊢
        refine ⟨?_, hih2.2.1, hfr4.trans hih2.2.2.1, fun st hr => hih2.2.2.2 st (hrec4 st hr)⟩
        rw [bind_ok]
        change Aeneas.Std.bind (vals.push v1) (fun values1 =>
          nbe.diagnostic.diagnostic_expr_loop0 it2 (withToken tok₀ eng) i e1 len vars m1 values1 s s1 s2 e2 c) = _
        rw [hvals1, bind_ok]
        exact hih2.1
      | inr pv =>
        rcases pv with ⟨r', en', it', bk'⟩
        dsimp only at hih2 ⊢
        refine ⟨?_, hih2.2.1, hfr4.trans hih2.2.2.1, fun st hr => hih2.2.2.2 st (hrec4 st hr)⟩
        rw [bind_ok]
        change Aeneas.Std.bind (vals.push v1) (fun values1 =>
          nbe.diagnostic.diagnostic_expr_loop0 it2 (withToken tok₀ eng) i e1 len vars m1 values1 s s1 s2 e2 c) = _
        rw [hvals1, bind_ok]
        exact hih2.1
    · dsimp only
      have fin := (MBody.evalWith_lift_ok step4).1
      cases Result.ok_injective fin
      have fin2 := (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective fin2
      refine ⟨?_, hS3.2⟩
      rw [bind_ok]

private theorem diagnostic_expr_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {res : core.result.Result U32 nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr en env1 e).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr en env1 e).entry q = Result.ok ((res, en'), rest)) :
    nbe.diagnostic.diagnostic_expr (withToken tok₀ en) env1 e = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr.eq_body] at run
  unfold nbe.diagnostic.diagnostic_expr
  obtain ⟨i0, hi0, run⟩ := body_bind_lift_ok run
  obtain ⟨envn, henvn, run⟩ := body_bind_lift_ok run
  obtain ⟨en1, midEx, exRun, run⟩ := body_bind_ok run
  have hex := nbe.Engine.exact_vars_src hwf.storeWF.packed hwf.storeWF.extra hwf.storeWF.wide_masks hleg exRun
  obtain ⟨_, preEx⟩ := body_prefix _ _ exRun
  have hspEx := allFalsePolls_split hfalse ⟨_, preEx⟩ (body_prefix _ _ run)
  replace hleg := allReplies_suffix (preEx ▸ hleg)
  replace hfalse := hspEx.2
  obtain ⟨hwf1, hfr1, hrec1⟩ := exact_vars_frame hwf hex
  obtain ⟨v0, hv0, run⟩ := body_bind_lift_ok run
  obtain ⟨vars, hvars, run⟩ := body_bind_lift_ok run
  obtain ⟨o0, ho0, run⟩ := body_bind_lift_ok run
  obtain ⟨b0, hb0, run⟩ := body_bind_lift_ok run
  have hex' : nbe.Engine.exact_vars (withToken tok₀ en) e = Result.ok (withToken tok₀ en1) :=
    Pure.nbe.Engine.exact_vars.tok_ok tok₀ en e en1 hex
  erw [hi0, bind_ok, henvn, bind_ok, hex', bind_ok, hv0, bind_ok, hvars, bind_ok]
  dsimp only
  rw [ho0, bind_ok, hb0, bind_ok]
  by_cases hb : b0 = true
  · rw [ite_eq_left hb]
    have fin := (body_lift_ok ((body_dite_pos hb).symm.trans run)).1
    obtain ⟨⟨f, en2⟩, hf, fin⟩ := bind_eq_ok fin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    have hf' : nbe.Engine.fail (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromShared0Str)
        (withToken tok₀ en1) (toStr "loose bound variable") = Result.ok (f, withToken tok₀ en2) :=
      Pure.nbe.Engine.fail.tok_ok tok₀ _ en1 _ (f, en2) hf
    rw [hf', bind_ok]
    have hte := (WF.nbe.Engine.fail.teuc_wf en1.t en1.env en1.context _ en1 _ (f, en2)
      (teuc_of_evalTransferWF hwf1) hf).2
    have hrm := Rec.nbe.Engine.fail.rec_mode en1.native en1.wanted en1.aborted en1.probe _ en1 _ (f, en2) ⟨rfl, rfl, rfl, rfl⟩ hf
    exact ⟨rfl, evalTransferWF_of_teuc_from hwf1 hte, hfr1.trans (engineStepFrame_of_teuc hte),
      fun st hr => (hrec1 st hr).of_eq hrm.2.1 hrm.2.2.1 hrm.2.2.2.1 hrm.2.2.2.2⟩
  · rw [ite_eq_right hb]
    replace run := (body_dite_neg hb).symm.trans run
    obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
    obtain ⟨it0, hit0, run⟩ := body_bind_lift_ok run
    rw [hi1, bind_ok, hit0, bind_ok]
    obtain ⟨s1, _, l0Run, run⟩ := body_bind_ok run
    obtain ⟨_, pre1⟩ := body_prefix _ _ l0Run
    have hsp := allFalsePolls_split hfalse ⟨_, pre1⟩ (body_prefix _ _ run)
    have hl0 := diagnostic_expr_loop0_false_poll_sim tok₀ hwf1 hleg hsp.1 l0Run
    cases s1 with
    | inl p1 =>
      rcases p1 with ⟨out, en2⟩
      have hl0' : nbe.diagnostic.diagnostic_expr_loop0 it0 (withToken tok₀ en1) env1 e envn.len vars vars.len
          (alloc.vec.Vec.with_capacity U32 i1) (withToken tok₀ en1).packed (withToken tok₀ en1).extra
          (withToken tok₀ en1).decl_meta (withToken tok₀ en1).env (withToken tok₀ en1).context =
          Result.ok (Sum.inl (out, withToken tok₀ en2)) := hl0.1
      rw [hl0', bind_ok]
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hl0.2.1, hfr1.trans hl0.2.2.1, fun st hr => hl0.2.2.2 st (hrec1 st hr)⟩
    | inr p1 =>
      rcases p1 with ⟨r2, en2, it2, bk2⟩
      have hl0' : nbe.diagnostic.diagnostic_expr_loop0 it0 (withToken tok₀ en1) env1 e envn.len vars vars.len
          (alloc.vec.Vec.with_capacity U32 i1) (withToken tok₀ en1).packed (withToken tok₀ en1).extra
          (withToken tok₀ en1).decl_meta (withToken tok₀ en1).env (withToken tok₀ en1).context =
          Result.ok (Sum.inr (r2, withToken tok₀ en2, it2, bk2)) := hl0.1
      rw [hl0', bind_ok]
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hl0.2.1, hfr1.trans hl0.2.2.1, fun st hr => hl0.2.2.2 st (hrec1 st hr)⟩

private theorem diagnostic_term_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {expr : nbe.diagnostic.DiagnosticExpr}
    {res : core.result.Result U32 nbe.Fail} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_term en expr).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_term en expr).entry q = Result.ok ((res, en'), rest)) :
    nbe.diagnostic.diagnostic_term (withToken tok₀ en) expr = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_term.eq_body] at run
  unfold nbe.diagnostic.diagnostic_term
  cases expr with
  | Value v => exact engine_quote_false_poll_sim_gen tok₀ hwf hleg hfalse run
  | Source env1 e => exact diagnostic_expr_false_poll_sim tok₀ hwf hleg hfalse run
  | Application fn arg =>
    dsimp only
    obtain ⟨⟨r0, en1⟩, mid1, q1Run, run⟩ := body_bind_ok run
    obtain ⟨_, pre1⟩ := body_prefix _ _ q1Run
    have hsp1 := allFalsePolls_split hfalse ⟨_, pre1⟩ (body_prefix _ _ run)
    obtain ⟨q1Src, hwf1, hfr1, hrec1⟩ := engine_quote_false_poll_sim_gen tok₀ hwf hleg hsp1.1 q1Run
    rw [q1Src, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have hleg1 := allReplies_suffix (pre1 ▸ hleg)
    cases r0 with
    | Err err =>
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf1, hfr1, hrec1⟩
    | Ok val0 =>
      dsimp only
      obtain ⟨⟨r1, en2⟩, mid2, q2Run, run⟩ := body_bind_ok run
      obtain ⟨_, pre2⟩ := body_prefix _ _ q2Run
      have hsp2 := allFalsePolls_split hsp1.2 ⟨_, pre2⟩ (body_prefix _ _ run)
      obtain ⟨q2Src, hwf2, hfr2, hrec2⟩ := engine_quote_false_poll_sim_gen tok₀ hwf1 hleg1 hsp2.1 q2Run
      rw [q2Src, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have hleg2 := allReplies_suffix (pre2 ▸ hleg1)
      cases r1 with
      | Err err =>
        have fin := (body_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨rfl, hwf2, hfr1.trans hfr2, fun st hr => hrec2 st (hrec1 st hr)⟩
      | Ok val1 =>
        dsimp only
        obtain ⟨⟨i0, t'⟩, _, aRun, run⟩ := body_bind_ok run
        rw [Twin.Body.Kernel.term.Terms.app.eq_body] at aRun
        obtain ⟨aSrc, ht', hu', hpre'⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF hwf2) hleg2 aRun
        have appSrc : term.Terms.app en2.t val0 val1 = Result.ok (i0, t') := aSrc
        erw [appSrc, bind_ok]
        have fin := (body_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨rfl, EvalTransferWF.withTerms hwf2 ht' hu',
          (hfr1.trans hfr2).trans ⟨rfl, rfl, hpre'⟩, fun st hr => hrec2 st (hrec1 st hr)⟩
  | Projection v nm idx =>
    dsimp only
    obtain ⟨⟨r0, en1⟩, mid1, qRun, run⟩ := body_bind_ok run
    obtain ⟨_, pre1⟩ := body_prefix _ _ qRun
    have hsp1 := allFalsePolls_split hfalse ⟨_, pre1⟩ (body_prefix _ _ run)
    obtain ⟨qSrc, hwf1, hfr1, hrec1⟩ := engine_quote_false_poll_sim_gen tok₀ hwf hleg hsp1.1 qRun
    rw [qSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases r0 with
    | Err err =>
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf1, hfr1, hrec1⟩
    | Ok val0 =>
      dsimp only
      obtain ⟨⟨i0, t'⟩, _, nRun, run⟩ := body_bind_ok run
      obtain ⟨nSrc, ht', hu', hpre'⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF hwf1)
        (allReplies_suffix (pre1 ▸ hleg)) nRun
      erw [nSrc, bind_ok]
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, EvalTransferWF.withTerms hwf1 ht' hu', hfr1.trans ⟨rfl, rfl, hpre'⟩, hrec1⟩

private theorem build_diagnostic_loop_flat_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {it : core.ops.range.Range Usize} {en : nbe.Engine} {pref out : U32}
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.build_diagnostic_loop it en pref).eval
      (Twin.Body.Kernel.nbe.diagnostic.build_diagnostic_loop it en pref).entry q = Result.ok (out, rest)) :
    nbe.diagnostic.build_diagnostic_loop it (withToken tok₀ en) pref = Result.ok out := by
  rw [Twin.Body.Kernel.nbe.diagnostic.build_diagnostic_loop.eq_body] at run
  let spec (_ : Unit) (p : core.ops.range.Range Usize × nbe.Engine × U32)
      (start : Cursor pureSignature) (res : U32) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.2.1 → AllReplies (LegalReply pureClosures own) start →
        nbe.diagnostic.build_diagnostic_loop p.1 (withToken tok₀ p.2.1) p.2.2 = Result.ok res)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (it, en, pref) q out rest run).2 hwf hleg
  intro _ ⟨it, en, pref⟩ calls ih start value finish run
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hwf hleg
  dsimp only at run ⊢
  rw [nbe.diagnostic.build_diagnostic_loop.eq_def]
  obtain ⟨⟨o, it1⟩, ho, run⟩ := bind_lift_ok run
  rw [ho, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some _ =>
    dsimp only
    obtain ⟨vw, hvw, run⟩ := bind_lift_ok run
    have hvw' : nbe.Engine.view (withToken tok₀ en) = Result.ok vw := by rw [engine_view_tok]; exact hvw
    rw [hvw', bind_ok]
    obtain ⟨nv, mid, vRun, run⟩ := bind_body_ok run
    have hvwt : vw.t = en.t := by
      unfold nbe.Engine.view at hvw; cases Result.ok_injective hvw; rfl
    have vSrc : nbe.View.view_node vw pref = Result.ok nv :=
      nbe.View.view_node_src (hvwt ▸ hwf.storeWF.packed) (hvwt ▸ hwf.storeWF.extra) hleg vRun
    rw [vSrc, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ vRun
    cases nv with
    | App fn _ =>
      exact (ih () (it1, en, fn) mid value finish (MBody.evalWith_call_ok run)).2 hwf (allReplies_suffix (pre ▸ hleg))
    | _ =>
      exact (ih () (it1, en, pref) mid value finish (MBody.evalWith_call_ok run)).2 hwf (allReplies_suffix (pre ▸ hleg))

set_option hygiene false in
local macro "diag_step " lem:ident : tactic => `(tactic| (
  obtain ⟨⟨rStep, enStep⟩, midStep, subRun, run⟩ := body_bind_ok run
  obtain ⟨_, preStep⟩ := body_prefix _ _ subRun
  have hspStep := allFalsePolls_split hfalse ⟨_, preStep⟩ (body_prefix _ _ run)
  obtain ⟨subSrc, hwfStep, hfrStep, hrecStep⟩ := $lem tok₀ hwf hleg hspStep.1 subRun
  rw [subSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  replace hleg := allReplies_suffix (preStep ▸ hleg)
  replace hfalse := hspStep.2
  replace hwf := hwfStep
  replace hfr := hfr.trans hfrStep
  replace hrec := fun st hr => hrecStep st (hrec st hr)
  cases rStep with
  | Err err =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf, hfr, hrec⟩
  | Ok valStep => ?_
  dsimp only at run ⊢
))

private theorem build_diagnostic_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {kind : nbe.diagnostic.DiagnosticKind}
    {res : core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail}
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.diagnostic.build_diagnostic en kind).eval
      (Twin.Body.Kernel.nbe.diagnostic.build_diagnostic en kind).entry q = Result.ok ((res, en'), rest)) :
    nbe.diagnostic.build_diagnostic (withToken tok₀ en) kind = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (∀ strict, HasRecMode strict en → HasRecMode strict en') := by
  rw [Twin.Body.Kernel.nbe.diagnostic.build_diagnostic.eq_body] at run
  unfold nbe.diagnostic.build_diagnostic
  obtain ⟨lctx, hlctx, run⟩ := body_bind_lift_ok run
  rw [hlctx, bind_ok]
  have hfr : EngineStepFrame en en := EngineStepFrame.refl en
  have hrec : ∀ st, HasRecMode st en → HasRecMode st en := fun _ hr => hr
  cases kind with
  | Mismatch m =>
    dsimp only
    diag_step engine_quote_false_poll_sim_gen
    diag_step engine_quote_false_poll_sim_gen
    diag_step l014_ty_value_false_poll_gen
    diag_step engine_quote_false_poll_sim_gen
    obtain ⟨pref, _, lpRun, run⟩ := body_bind_ok run
    obtain ⟨_, preL⟩ := body_prefix _ _ lpRun
    have hspL := allFalsePolls_split hfalse ⟨_, preL⟩ (body_prefix _ _ run)
    rw [build_diagnostic_loop_flat_sim tok₀ hwf hleg lpRun, bind_ok]
    replace hleg := allReplies_suffix (preL ▸ hleg)
    replace hfalse := hspL.2
    diag_step diagnostic_expr_false_poll_sim
    have fin := (body_lift_ok run).1
    obtain ⟨e0, he0, fin⟩ := bind_eq_ok fin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [he0, bind_ok]
    exact ⟨rfl, hwf, hfr, hrec⟩
  | FunExpected expr err1 =>
    dsimp only
    diag_step diagnostic_term_false_poll_sim
    have fin := (body_lift_ok run).1
    obtain ⟨e0, he0, fin⟩ := bind_eq_ok fin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [he0, bind_ok]
    exact ⟨rfl, hwf, hfr, hrec⟩
  | TypeExpected expr =>
    dsimp only
    diag_step diagnostic_term_false_poll_sim
    have fin := (body_lift_ok run).1
    obtain ⟨e0, he0, fin⟩ := bind_eq_ok fin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [he0, bind_ok]
    exact ⟨rfl, hwf, hfr, hrec⟩
  | InvalidProj expr err1 =>
    dsimp only
    diag_step diagnostic_term_false_poll_sim
    have fin := (body_lift_ok run).1
    obtain ⟨e0, he0, fin⟩ := bind_eq_ok fin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [he0, bind_ok]
    exact ⟨rfl, hwf, hfr, hrec⟩
  | ExprTypeMismatch expr expTy =>
    dsimp only
    diag_step engine_quote_false_poll_sim_gen
    diag_step engine_quote_false_poll_sim_gen
    have fin := (body_lift_ok run).1
    obtain ⟨e0, he0, fin⟩ := bind_eq_ok fin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [he0, bind_ok]
    exact ⟨rfl, hwf, hfr, hrec⟩
  | LetTypeMismatch bdr givenTy expTy =>
    dsimp only
    diag_step engine_quote_false_poll_sim_gen
    diag_step engine_quote_false_poll_sim_gen
    have fin := (body_lift_ok run).1
    obtain ⟨e0, he0, fin⟩ := bind_eq_ok fin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [he0, bind_ok]
    exact ⟨rfl, hwf, hfr, hrec⟩
  | AppTypeMismatch app fnTy argTy =>
    dsimp only
    diag_step diagnostic_term_false_poll_sim
    diag_step l014_ty_value_false_poll_gen
    diag_step engine_quote_false_poll_sim_gen
    diag_step engine_quote_false_poll_sim_gen
    have fin := (body_lift_ok run).1
    obtain ⟨e0, he0, fin⟩ := bind_eq_ok fin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    erw [he0, bind_ok]
    exact ⟨rfl, hwf, hfr, hrec⟩

private abbrev ExcLoop00In :=
  alloc.vec.into_iter.IntoIter (nbe.diagnostic.DiagnosticState × nbe.V × Option U32) ×
  nbe.Engine × nbe.diagnostic.DiagnosticState × nbe.diagnostic.DiagnosticState ×
  core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail ×
  env.Environment × synthetic.Context ×
  Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
  env.Environment × synthetic.Context ×
  Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
  env.Environment × synthetic.Context

private theorem exception_loop0_loop0_false_poll_sim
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
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0
      it en ds saved result e c s s1 s2 e1 c1 s3 s4 s5 e2 c2).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0
      it en ds saved result e c s s1 s2 e1 c1 s3 s4 s5 e2 c2).entry q = Result.ok (res, rest)) :
    nbe.diagnostic.exception_loop0_loop0
      it (withToken tok₀ en) ds saved result e c s s1 s2 e1 c1 s3 s4 s5 e2 c2 =
        Result.ok (withToken tok₀ res.1, res.2) ∧
      EvalTransferWF res.1 ∧ EngineStepFrame en res.1 ∧
      (HasRecMode false en → HasRecMode false res.1) := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0.eq_body] at run
  let spec (_ : Unit) (p : ExcLoop00In) (start : Cursor pureSignature)
      (res : nbe.Engine × core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.2.1 → AllReplies (LegalReply pureClosures own) start →
        (∀ used, start = used ++ finish → AllFalsePolls used) →
        nbe.diagnostic.exception_loop0_loop0
          p.1 (withToken tok₀ p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 =
            Result.ok (withToken tok₀ res.1, res.2) ∧
          EvalTransferWF res.1 ∧ EngineStepFrame p.2.1 res.1 ∧
          (HasRecMode false p.2.1 → HasRecMode false res.1))
  apply (Body.mutual_spec (spec := spec) _ ?_ ()
    (it, en, ds, saved, result, e, c, s, s1, s2, e1, c1, s3, s4, s5, e2, c2) q res rest run).2 hwf hleg hfalse
  intro _ p calls ih start value finish run
  rcases p with ⟨it, en, ds, saved, result, e, c, s, s1, s2, e1, c1, s3, s4, s5, e2, c2⟩
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hwf hleg hfalse
  dsimp only at run ⊢
  rw [nbe.diagnostic.exception_loop0_loop0.eq_def]
  obtain ⟨⟨o, it1⟩, ho, run⟩ := bind_lift_ok run
  rw [ho, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none =>
    have fin := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective fin
    exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
  | some t =>
    rcases t with ⟨st, dom, bdr⟩
    dsimp only
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨en1, hen1, run⟩ := bind_lift_ok run
    have hen1Eq := restore_diagnostic_state_eq hen1
    rw [restore_diagnostic_state_tok tok₀ en st en1 hen1, bind_ok]
    have hwf1 : EvalTransferWF en1 := by rw [hen1Eq]; exact ⟨hwf.1, hwf.2, hwf.3, hwf.4, hwf.5, hwf.6, hwf.7, hwf.8⟩
    have hfr1 : EngineStepFrame en en1 := by rw [hen1Eq]; exact EngineStepFrame.refl _
    have hrec1 : HasRecMode false en → HasRecMode false en1 := fun hr => by rw [hen1Eq]; exact ⟨hr.1, hr.2.1, fun h => by cases h⟩
    obtain ⟨⟨en2, res1⟩, mid1, step, run⟩ := MBody.evalWith_bind_ok run
    have hp1 := member_prefix consumed _ _ step
    have hp2 := member_prefix consumed _ _ run
    have hsp := allFalsePolls_split hfalse hp1 hp2
    obtain ⟨_, pre1⟩ := hp1
    have hleg1 := allReplies_suffix (pre1 ▸ hleg)
    refine bind_ok_and (a := (withToken tok₀ en2, res1))
      (P := fun _ => EvalTransferWF en2 ∧ EngineStepFrame en1 en2 ∧ (HasRecMode false en1 → HasRecMode false en2)) ?_ (fun hStepP => ?_)
    · cases result with
      | Ok err1 =>
        dsimp only
        obtain ⟨⟨o1, lcb⟩, ho1, step⟩ := bind_lift_ok step
        rw [ho1, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        by_cases hb : core.option.Option.is_some0Mut1T0 o1 = true
        · rw [ite_eq_left hb]
          replace step := (evalWith_dite_pos hb).symm.trans step
          obtain ⟨⟨r, en3⟩, midQ, qRun, step⟩ := bind_body_ok step
          obtain ⟨_, preQ⟩ := body_prefix _ _ qRun
          have hspQ := allFalsePolls_split hsp.1 ⟨_, preQ⟩ (member_prefix consumed _ _ step)
          obtain ⟨qSrc, hwf3, hfr3, hrec3⟩ := engine_quote_false_poll_sim_gen tok₀ hwf1 hleg hspQ.1 qRun
          rw [qSrc, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          cases r with
          | Err _ =>
            dsimp only
            have fin := (MBody.evalWith_lift_ok step).1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
            exact ⟨rfl, hwf3, hfr3, hrec3 false⟩
          | Ok ty =>
            dsimp only
            have fin := (MBody.evalWith_lift_ok step).1
            obtain ⟨⟨o2, lcb1⟩, ho2, fin⟩ := bind_eq_ok fin
            obtain ⟨⟨lc, ub⟩, hul, fin⟩ := bind_eq_ok fin
            obtain ⟨v0, hv0, fin⟩ := bind_eq_ok fin
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
            rw [ho2, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            rw [hul, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            erw [hv0, bind_ok]
            exact ⟨rfl, hwf3, hfr3, hrec3 false⟩
        · rw [ite_eq_right hb]
          have fin := (MBody.evalWith_lift_ok ((evalWith_dite_neg hb).symm.trans step)).1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          exact ⟨rfl, hwf1, EngineStepFrame.refl _, id⟩
      | Err _ =>
        dsimp only
        have fin := (MBody.evalWith_lift_ok step).1
        obtain ⟨⟨f3, en3⟩, hbf, fin⟩ := bind_eq_ok fin
        obtain ⟨hwf3, hfr3, hrec3⟩ := binder_failure_frame hwf1 hbf
        have hbf' : nbe.diagnostic.Engine.binder_failure (withToken tok₀ en1) dom = Result.ok (f3, withToken tok₀ en3) :=
          Pure.nbe.diagnostic.Engine.binder_failure.tok_ok tok₀ en1 dom (f3, en3) hbf
        rw [hbf', bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        cases bdr with
        | none =>
          dsimp only
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          exact ⟨rfl, hwf3, hfr3, hrec3 false⟩
        | some b1 =>
          dsimp only
          obtain ⟨⟨f4, en4⟩, hsb, fin⟩ := bind_eq_ok fin
          obtain ⟨hwf4, hfr4, hrec4⟩ := source_binder_frame hwf3 hsb
          have hsb' : nbe.diagnostic.Engine.source_binder (withToken tok₀ en3) b1 = Result.ok (f4, withToken tok₀ en4) :=
            Pure.nbe.diagnostic.Engine.source_binder.tok_ok tok₀ en3 b1 (f4, en4) hsb
          rw [hsb', bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          exact ⟨rfl, hwf4, hfr3.trans hfr4, fun hr => hrec4 false (hrec3 false hr)⟩
    · simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨hwf2, hfr2, hrec2⟩ := hStepP
      obtain ⟨src3, hwf3, hfr3, hrec3⟩ :=
        (ih () (it1, en2, ds, saved, res1, e, c, s, s1, s2, e1, c1, s3, s4, s5, e2, c2)
          mid1 value finish (MBody.evalWith_call_ok run)).2 hwf2 hleg1 hsp.2
      exact ⟨src3, hwf3, (hfr1.trans hfr2).trans hfr3, fun hr => hrec3 (hrec2 (hrec1 hr))⟩

-- 17-arg exception_loop0_loop0 call inside Body.mutual_spec
private theorem exception_loop0_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {failure : nbe.Failure} {ev : env.Environment} {ctx : synthetic.Context}
    {err : error_ast.Error error.Diagnostic} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception_loop0 en failure ev ctx).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception_loop0 en failure ev ctx).entry q =
        Result.ok ((err, en'), rest)) :
    nbe.diagnostic.exception_loop0 (withToken tok₀ en) failure ev ctx =
      Result.ok (err, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (RecordedModeOK en → RecordedModeOK en') := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception_loop0.eq_body] at run
  let spec (_ : Unit) (p : nbe.Engine × nbe.Failure × env.Environment × synthetic.Context)
      (start : Cursor pureSignature) (res : error_ast.Error error.Diagnostic × nbe.Engine)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.1 → AllReplies (LegalReply pureClosures own) start →
        (∀ used, start = used ++ finish → AllFalsePolls used) →
        nbe.diagnostic.exception_loop0 (withToken tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2 =
          Result.ok (res.1, withToken tok₀ res.2) ∧
          EvalTransferWF res.2 ∧ EngineStepFrame p.1 res.2 ∧
          (RecordedModeOK p.1 → RecordedModeOK res.2))
  apply (Body.mutual_spec (spec := spec) _ ?_ () (en, failure, ev, ctx) q (err, en') rest run).2
    hwf hleg hfalse
  intro _ ⟨en, failure, ev, ctx⟩ calls ih start value finish run
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hwf hleg hfalse
  dsimp only at run ⊢
  rw [nbe.diagnostic.exception_loop0.eq_def]
  obtain ⟨s, mid1, step, run⟩ := MBody.evalWith_bind_ok run
  have hp1 := member_prefix consumed _ _ step
  have hp2 := member_prefix consumed _ _ run
  have hsp := allFalsePolls_split hfalse hp1 hp2
  obtain ⟨_, pre1⟩ := hp1
  have hleg1 := allReplies_suffix (pre1 ▸ hleg)
  let sTok : _root_.Sum (error_ast.Error error.Diagnostic × nbe.Engine)
      (nbe.Engine × nbe.Failure × env.Environment × synthetic.Context) :=
    match s with
    | Sum.inl (e1, en') => Sum.inl (e1, withToken tok₀ en')
    | Sum.inr (en', f1, ev1, ctx1) => Sum.inr (withToken tok₀ en', f1, ev1, ctx1)
  refine bind_ok_and (a := sTok)
    (P := fun _ => match s with
      | Sum.inl (_, en') => EvalTransferWF en' ∧ EngineStepFrame en en' ∧ (RecordedModeOK en → RecordedModeOK en')
      | Sum.inr (en', _, _, _) => EvalTransferWF en' ∧ EngineStepFrame en en' ∧ (RecordedModeOK en → RecordedModeOK en')) ?_ (fun hStepP => ?_)
  · cases failure with
    | Error err1 =>
      dsimp only
      have fin := (MBody.evalWith_lift_ok step).1
      cases Result.ok_injective fin
      exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
    | Diagnostic pending =>
      dsimp only
      obtain ⟨saved, hsaved, step⟩ := bind_lift_ok step
      have hsavedEq : saved = ({ eager := en.eager, d := en.d, depth := en.depth, probe := en.probe, aborted := en.aborted } : nbe.diagnostic.DiagnosticState) := by
        unfold nbe.diagnostic.Engine.diagnostic_state at hsaved
        exact (Result.ok_injective hsaved).symm
      have hds : nbe.diagnostic.Engine.diagnostic_state (withToken tok₀ en) = Result.ok saved :=
        Pure.nbe.diagnostic.Engine.diagnostic_state.tok_ok tok₀ en saved hsaved
      rw [hds, bind_ok]
      obtain ⟨en1, hen1, step⟩ := bind_lift_ok step
      have hen1Eq := restore_diagnostic_state_eq hen1
      rw [restore_diagnostic_state_tok tok₀ en pending.state en1 hen1, bind_ok]
      have hwf1 : EvalTransferWF en1 := by rw [hen1Eq]; exact ⟨hwf.1, hwf.2, hwf.3, hwf.4, hwf.5, hwf.6, hwf.7, hwf.8⟩
      have hfr1 : EngineStepFrame en en1 := by rw [hen1Eq]; exact EngineStepFrame.refl _
      have hrec1 : HasRecMode false en → HasRecMode false en1 := fun hr => by rw [hen1Eq]; exact ⟨hr.1, hr.2.1, fun h => by cases h⟩
      obtain ⟨⟨r0, en2⟩, mid2, bdRun, step⟩ := bind_body_ok step
      obtain ⟨_, pre2⟩ := body_prefix _ _ bdRun
      have hsp2 := allFalsePolls_split hsp.1 ⟨_, pre2⟩ (member_prefix consumed _ _ step)
      obtain ⟨bdSrc, hwf2, hfr2, hrec2⟩ := build_diagnostic_false_poll_sim tok₀ hwf1 hleg hsp2.1 bdRun
      rw [bdSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have hleg2 := allReplies_suffix (pre2 ▸ hleg)
      obtain ⟨it, hit, step⟩ := bind_lift_ok step
      obtain ⟨⟨e1, r1⟩, mid3, elRun, step⟩ := bind_body_ok step
      obtain ⟨_, pre3⟩ := body_prefix _ _ elRun
      have hsp3 := allFalsePolls_split hsp2.2 ⟨_, pre3⟩ (member_prefix consumed _ _ step)
      obtain ⟨elSrc, hwfe1, hfre1, hrece1⟩ := exception_loop0_loop0_false_poll_sim tok₀ hwf2 hleg2 hsp3.1 elRun
      have elSrc' : nbe.diagnostic.exception_loop0_loop0 it (withToken tok₀ en2) pending.state saved r0 ev ctx
          (withToken tok₀ en).packed (withToken tok₀ en).extra (withToken tok₀ en).decl_meta
          (withToken tok₀ en).env (withToken tok₀ en).context
          (withToken tok₀ en1).packed (withToken tok₀ en1).extra (withToken tok₀ en1).decl_meta
          (withToken tok₀ en1).env (withToken tok₀ en1).context = Result.ok (withToken tok₀ e1, r1) := elSrc
      have fin := (MBody.evalWith_lift_ok step).1
      obtain ⟨en3, hen3, fin⟩ := bind_eq_ok fin
      have hen3Eq := restore_diagnostic_state_eq hen3
      have hwf3 : EvalTransferWF en3 := by rw [hen3Eq]; exact ⟨hwfe1.1, hwfe1.2, hwfe1.3, hwfe1.4, hwfe1.5, hwfe1.6, hwfe1.7, hwfe1.8⟩
      have hfr3 : EngineStepFrame en en3 := (hfr1.trans hfr2).trans (hfre1.trans (by rw [hen3Eq]; exact EngineStepFrame.refl _))
      have hrec3 : RecordedModeOK en → RecordedModeOK en3 := by
        intro hrm
        have hfalse0 : HasRecMode false en := (HasRecMode.ofRecordedModeOK hrm).weaken
        have hfalse1 : HasRecMode false e1 := hrece1 (hrec2 false (hrec1 hfalse0))
        rw [hen3Eq, hsavedEq]
        exact ⟨hrm.1, hfalse1.1, hfalse1.2.1, hrm.2.2.2⟩
      cases r1 with
      | Ok err2 =>
        dsimp only at fin ⊢
        cases Result.ok_injective fin
        refine ⟨?_, hwf3, hfr3, hrec3⟩
        rw [hit, bind_ok, elSrc', bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        rw [restore_diagnostic_state_tok tok₀ e1 saved en3 hen3, bind_ok]
      | Err _ =>
        dsimp only at fin ⊢
        obtain ⟨⟨f1, en4⟩, htk, fin⟩ := bind_eq_ok fin
        cases Result.ok_injective fin
        have hen4Eq := take_failure_frame htk
        refine ⟨?_, by rw [hen4Eq]; exact ⟨hwf3.1, hwf3.2, hwf3.3, hwf3.4, hwf3.5, hwf3.6, hwf3.7, hwf3.8⟩,
          hfr3.trans (by rw [hen4Eq]; exact EngineStepFrame.refl _),
          fun hrm => by rw [hen4Eq]; exact hrec3 hrm⟩
        rw [hit, bind_ok, elSrc', bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        rw [restore_diagnostic_state_tok tok₀ e1 saved en3 hen3, bind_ok, take_failure_tok tok₀ en3 (f1, en4) htk, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        rfl
  · cases s with
    | inl p =>
      rcases p with ⟨e1, en'⟩
      dsimp only [sTok]
      have fin := (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hStepP⟩
    | inr p =>
      rcases p with ⟨en1, f1, ev1, ctx1⟩
      dsimp only [sTok]
      obtain ⟨hwf1, hfr1, hrec1⟩ := hStepP
      obtain ⟨src2, hwf2, hfr2, hrec2⟩ :=
        (ih () (en1, f1, ev1, ctx1) mid1 value finish (MBody.evalWith_call_ok run)).2 hwf1 hleg1 hsp.2
      exact ⟨src2, hwf2, hfr1.trans hfr2, fun hrm => hrec2 (hrec1 hrm)⟩

private theorem exception_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {failure : nbe.Failure}
    {err : error_ast.Error error.Diagnostic} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception en failure).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception en failure).entry q =
        Result.ok ((err, en'), rest)) :
    nbe.diagnostic.exception (withToken tok₀ en) failure =
      Result.ok (err, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (RecordedModeOK en → RecordedModeOK en') := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception.eq_body] at run
  unfold nbe.diagnostic.exception
  exact exception_loop0_false_poll_sim tok₀ hwf hleg hfalse run

/-- Shared false-poll simulation for `nbe.diagnostic.verdict` (covers all three monomorphized
bodies in `L021_1`). -/
private theorem verdict_body_false_poll_sim
    {α : Type} {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {r : core.result.Result α nbe.Fail}
    {res : core.result.Result α (error_ast.Error error.Diagnostic)}
    (tok₀ : limits.CancelToken) (hwf : EvalTransferWF en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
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
    nbe.diagnostic.verdict (withToken tok₀ en) r = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧
      (RecordedModeOK en → RecordedModeOK en') := by
  subst hb
  unfold nbe.diagnostic.verdict
  cases r with
  | Ok val =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf, EngineStepFrame.refl _, id⟩
  | Err f =>
    obtain ⟨⟨fl, en1⟩, htk, run⟩ := body_bind_lift_ok run
    have hen1Eq := take_failure_frame htk
    rw [take_failure_tok tok₀ en (fl, en1) htk, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have hwf1 : EvalTransferWF en1 := by rw [hen1Eq]; exact ⟨hwf.1, hwf.2, hwf.3, hwf.4, hwf.5, hwf.6, hwf.7, hwf.8⟩
    have hfr1 : EngineStepFrame en en1 := by rw [hen1Eq]; exact EngineStepFrame.refl _
    have hrec1 : RecordedModeOK en → RecordedModeOK en1 := by rw [hen1Eq]; exact id
    obtain ⟨wn, hwn, run⟩ := body_bind_lift_ok run
    rw [show nbe.Engine.impl.wanted (withToken tok₀ en1) = Result.ok wn from hwn, bind_ok]
    by_cases hsome : core.option.Option.is_some wn = true
    · rw [ite_eq_left hsome]
      have fin := (body_lift_ok ((body_dite_pos hsome).symm.trans run)).1
      obtain ⟨d, hd, fin⟩ := bind_eq_ok fin
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      rw [hd, bind_ok]
      exact ⟨rfl, hwf1, hfr1, hrec1⟩
    · rw [ite_eq_right hsome]
      replace run := (body_dite_neg hsome).symm.trans run
      obtain ⟨⟨err0, en2⟩, mid1, exRun, run⟩ := body_bind_ok run
      obtain ⟨_, pre1⟩ := body_prefix _ _ exRun
      have hsp := allFalsePolls_split hfalse ⟨_, pre1⟩ (body_prefix _ _ run)
      obtain ⟨exSrc, hwf2, hfr2, hrec2⟩ := exception_false_poll_sim tok₀ hwf1 hleg hsp.1 exRun
      rw [exSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have hleg1 := allReplies_suffix (pre1 ▸ hleg)
      obtain ⟨⟨o2, lcb⟩, ho2, run⟩ := body_bind_lift_ok run
      rw [ho2, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      cases o2 with
      | none =>
        dsimp only
        obtain ⟨err1, _, aRun, run⟩ := body_bind_ok run
        erw [error_attach_flat_src hwf2.storeWF hwf2.termLevelsWF hwf2.namesWF hleg1 aRun, bind_ok]
        have fin := (body_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨rfl, hwf2, hfr1.trans hfr2, fun hrm => hrec2 (hrec1 hrm)⟩
      | some val =>
        dsimp only
        obtain ⟨ctx, hctx, run⟩ := body_bind_lift_ok run
        rw [diagnostic_context_tok tok₀ en2 ctx hctx, bind_ok]
        obtain ⟨err1, _, aRun, run⟩ := body_bind_ok run
        erw [error_attach_flat_src hwf2.storeWF hwf2.termLevelsWF hwf2.namesWF hleg1 aRun, bind_ok]
        have fin := (body_lift_ok run).1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨rfl, hwf2, hfr1.trans hfr2, fun hrm => hrec2 (hrec1 hrm)⟩

/-! ### 7. Seven `nbe.Engine.*` verdict wrappers (`L021_1`) -/

theorem engine_eval_term_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {e : U32}
    {res : core.result.Result nbe.V (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.eval_term en e).eval
      (Twin.Body.Kernel.nbe.Engine.eval_term en e).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.eval_term (withToken tok₀ en) e = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧ (RecordedModeOK en → RecordedModeOK en') := by
  rw [Twin.Body.Kernel.nbe.Engine.eval_term.eq_body] at run
  unfold nbe.Engine.eval_term
  obtain ⟨⟨r1, en1⟩, mid1, eRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre1⟩ := body_prefix _ _ eRun
  have hsp := allFalsePolls_split hfalse ⟨_, pre1⟩ (body_prefix _ _ run)
  obtain ⟨eSrc, hwf1, hfr1, hrec1⟩ := l014_eval_false_poll_gen tok₀ hwf hleg hsp.1 eRun
  rw [eSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨vSrc, hwf2, hfr2, hrec2⟩ := verdict_body_false_poll_sim tok₀ hwf1
    (allReplies_suffix (pre1 ▸ hleg)) hsp.2 _
    (Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body en1 r1) run
  exact ⟨vSrc, hwf2, hfr1.trans hfr2,
    fun hrm => hrec2 (HasRecMode.toRecordedModeOK (hrec1 true (HasRecMode.ofRecordedModeOK hrm)))⟩

theorem engine_infer_term_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {check1 : Bool} {e : U32}
    {res : core.result.Result nbe.V (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.infer_term en check1 e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_term en check1 e).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.infer_term (withToken tok₀ en) check1 e = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧ (RecordedModeOK en → RecordedModeOK en') := by
  rw [Twin.Body.Kernel.nbe.Engine.infer_term.eq_body] at run
  unfold nbe.Engine.infer_term
  obtain ⟨⟨r1, en1⟩, mid1, iRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre1⟩ := body_prefix _ _ iRun
  have hsp := allFalsePolls_split hfalse ⟨_, pre1⟩ (body_prefix _ _ run)
  obtain ⟨iSrc, hwf1, hfr1, hrec1⟩ := l014_infer_false_poll_gen tok₀ hwf hleg hsp.1 iRun
  rw [iSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨vSrc, hwf2, hfr2, hrec2⟩ := verdict_body_false_poll_sim tok₀ hwf1
    (allReplies_suffix (pre1 ▸ hleg)) hsp.2 _
    (Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body en1 r1) run
  exact ⟨vSrc, hwf2, hfr1.trans hfr2,
    fun hrm => hrec2 (HasRecMode.toRecordedModeOK (hrec1 true (HasRecMode.ofRecordedModeOK hrm)))⟩

theorem engine_weak_head_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result nbe.V (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.weak_head en v).eval
      (Twin.Body.Kernel.nbe.Engine.weak_head en v).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.weak_head (withToken tok₀ en) v = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧ (RecordedModeOK en → RecordedModeOK en') := by
  rw [Twin.Body.Kernel.nbe.Engine.weak_head.eq_body] at run
  unfold nbe.Engine.weak_head
  obtain ⟨⟨r1, en1⟩, mid1, wRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre1⟩ := body_prefix _ _ wRun
  have hsp := allFalsePolls_split hfalse ⟨_, pre1⟩ (body_prefix _ _ run)
  obtain ⟨wSrc, hwf1, hfr1, hrec1⟩ := l014_whnf_false_poll_gen tok₀ hwf hleg hsp.1 wRun
  rw [wSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨vSrc, hwf2, hfr2, hrec2⟩ := verdict_body_false_poll_sim tok₀ hwf1
    (allReplies_suffix (pre1 ▸ hleg)) hsp.2 _
    (Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body en1 r1) run
  exact ⟨vSrc, hwf2, hfr1.trans hfr2,
    fun hrm => hrec2 (HasRecMode.toRecordedModeOK (hrec1 true (HasRecMode.ofRecordedModeOK hrm)))⟩

theorem engine_types_agree_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {x y : nbe.V}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.types_agree en x y).eval
      (Twin.Body.Kernel.nbe.Engine.types_agree en x y).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.types_agree (withToken tok₀ en) x y = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧ (RecordedModeOK en → RecordedModeOK en') := by
  rw [Twin.Body.Kernel.nbe.Engine.types_agree.eq_body] at run
  unfold nbe.Engine.types_agree
  obtain ⟨⟨r1, en1⟩, mid1, cRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre1⟩ := body_prefix _ _ cRun
  have hsp := allFalsePolls_split hfalse ⟨_, pre1⟩ (body_prefix _ _ run)
  obtain ⟨cSrc, hwf1, hfr1, hrec1⟩ := l014_conv_entry_false_poll_gen tok₀ hwf hleg hsp.1 cRun
  rw [cSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨vSrc, hwf2, hfr2, hrec2⟩ := verdict_body_false_poll_sim tok₀ hwf1
    (allReplies_suffix (pre1 ▸ hleg)) hsp.2 _
    (Twin.Body.Kernel.nbe.diagnostic.verdict.i1581052555.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body en1 r1) run
  exact ⟨vSrc, hwf2, hfr1.trans hfr2,
    fun hrm => hrec2 (HasRecMode.toRecordedModeOK (hrec1 true (HasRecMode.ofRecordedModeOK hrm)))⟩

theorem engine_level_of_sort_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.level_of_sort en v).eval
      (Twin.Body.Kernel.nbe.Engine.level_of_sort en v).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.level_of_sort (withToken tok₀ en) v = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧ (RecordedModeOK en → RecordedModeOK en') := by
  rw [Twin.Body.Kernel.nbe.Engine.level_of_sort.eq_body] at run
  unfold nbe.Engine.level_of_sort
  obtain ⟨⟨r1, en1⟩, mid1, sRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre1⟩ := body_prefix _ _ sRun
  have hsp := allFalsePolls_split hfalse ⟨_, pre1⟩ (body_prefix _ _ run)
  obtain ⟨sSrc, hwf1, hfr1, hrec1⟩ := l014_sort_level_false_poll_gen tok₀ hwf hleg hsp.1 sRun
  rw [sSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨vSrc, hwf2, hfr2, hrec2⟩ := verdict_body_false_poll_sim tok₀ hwf1
    (allReplies_suffix (pre1 ▸ hleg)) hsp.2 _
    (Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body en1 r1) run
  exact ⟨vSrc, hwf2, hfr1.trans hfr2,
    fun hrm => hrec2 (HasRecMode.toRecordedModeOK (hrec1 true (HasRecMode.ofRecordedModeOK hrm)))⟩

theorem engine_read_back_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.read_back en v).eval
      (Twin.Body.Kernel.nbe.Engine.read_back en v).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.read_back (withToken tok₀ en) v = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧ (RecordedModeOK en → RecordedModeOK en') := by
  rw [Twin.Body.Kernel.nbe.Engine.read_back.eq_body] at run
  unfold nbe.Engine.read_back
  obtain ⟨⟨r1, en1⟩, mid1, qRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre1⟩ := body_prefix _ _ qRun
  have hsp := allFalsePolls_split hfalse ⟨_, pre1⟩ (body_prefix _ _ run)
  obtain ⟨qSrc, hwf1, hfr1, hrec1⟩ := engine_quote_false_poll_sim_gen tok₀ hwf hleg hsp.1 qRun
  rw [qSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨vSrc, hwf2, hfr2, hrec2⟩ := verdict_body_false_poll_sim tok₀ hwf1
    (allReplies_suffix (pre1 ▸ hleg)) hsp.2 _
    (Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body en1 r1) run
  exact ⟨vSrc, hwf2, hfr1.trans hfr2,
    fun hrm => hrec2 (HasRecMode.toRecordedModeOK (hrec1 true (HasRecMode.ofRecordedModeOK hrm)))⟩

theorem engine_is_sort_zero_false_poll_sim
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)} (tok₀ : limits.CancelToken)
    (hwf : EvalTransferWF en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (Twin.Body.Kernel.nbe.Engine.is_sort_zero en v).eval
      (Twin.Body.Kernel.nbe.Engine.is_sort_zero en v).entry q = Result.ok ((res, en'), rest)) :
    nbe.Engine.is_sort_zero (withToken tok₀ en) v = Result.ok (res, withToken tok₀ en') ∧
      EvalTransferWF en' ∧ EngineStepFrame en en' ∧ (RecordedModeOK en → RecordedModeOK en') := by
  rw [Twin.Body.Kernel.nbe.Engine.is_sort_zero.eq_body] at run
  unfold nbe.Engine.is_sort_zero
  obtain ⟨⟨r1, en1⟩, mid1, wRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre1⟩ := body_prefix _ _ wRun
  have hsp1 := allFalsePolls_split hfalse ⟨_, pre1⟩ (body_prefix _ _ run)
  obtain ⟨wSrc, hwf1, hfr1, hrec1⟩ := l014_whnf_false_poll_gen tok₀ hwf hleg hsp1.1 wRun
  rw [wSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have hleg1 := allReplies_suffix (pre1 ▸ hleg)
  obtain ⟨⟨r2, en2⟩, mid2, vRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre2⟩ := body_prefix _ _ vRun
  have hsp2 := allFalsePolls_split hsp1.2 ⟨_, pre2⟩ (body_prefix _ _ run)
  obtain ⟨vSrc, hwf2, hfr2, hrec2⟩ := verdict_body_false_poll_sim tok₀ hwf1 hleg1 hsp2.1 _
    (Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body en1 r1) vRun
  rw [vSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have hleg2 := allReplies_suffix (pre2 ▸ hleg1)
  have hrec12 : RecordedModeOK en → RecordedModeOK en2 :=
    fun hrm => hrec2 (HasRecMode.toRecordedModeOK (hrec1 true (HasRecMode.ofRecordedModeOK hrm)))
  cases r2 with
  | Err err =>
    have fin := (body_lift_ok run).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact ⟨rfl, hwf2, hfr1.trans hfr2, hrec12⟩
  | Ok val =>
    dsimp only
    obtain ⟨vw, hvw, run⟩ := body_bind_lift_ok run
    obtain ⟨vl, hvl, run⟩ := body_bind_lift_ok run
    have hvw' : nbe.Engine.view (withToken tok₀ en2) = Result.ok vw := by rw [engine_view_tok]; exact hvw
    rw [hvw', bind_ok, hvl, bind_ok]
    cases vl with
    | «Sort» l =>
      dsimp only
      obtain ⟨⟨b, en3⟩, _, leRun, run⟩ := body_bind_ok run
      have hsrc := level_eq_src hwf2 hleg2 leRun
      have htok : nbe.Engine.level_eq (withToken tok₀ en2) l 0#u32 = Result.ok (b, withToken tok₀ en3) :=
        Pure.nbe.Engine.level_eq.tok_ok tok₀ en2 l 0#u32 (b, en3) hsrc
      have hte := (WF.nbe.Engine.level_eq.teuc_wf en2.t en2.env en2.context en2 l 0#u32 (b, en3)
        (teuc_of_evalTransferWF hwf2) hsrc).2
      have hrm3 := Rec.nbe.Engine.level_eq.rec_mode en2.native en2.wanted en2.aborted en2.probe en2 l 0#u32 (b, en3) ⟨rfl, rfl, rfl, rfl⟩ hsrc
      rw [htok, bind_ok]
      have fin := (body_lift_ok run).1
      simp only [Aeneas.Std.uncurry_apply_pair] at fin ⊢
      have hpost : EvalTransferWF en3 ∧ EngineStepFrame en en3 ∧ (RecordedModeOK en → RecordedModeOK en3) :=
        ⟨evalTransferWF_of_teuc_from hwf2 hte, (hfr1.trans hfr2).trans (engineStepFrame_of_teuc hte),
          fun hrm => HasRecMode.toRecordedModeOK ((HasRecMode.ofRecordedModeOK (hrec12 hrm)).of_eq hrm3.2.1 hrm3.2.2.1 hrm3.2.2.2.1 hrm3.2.2.2.2)⟩
      by_cases hb : b = true
      · rw [ite_eq_left hb] at fin ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨rfl, hpost⟩
      · rw [ite_eq_right hb] at fin ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact ⟨rfl, hpost⟩
    | _ =>
      have fin := (body_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨rfl, hwf2, hfr1.trans hfr2, hrec12⟩

end Layered.Stateful.EvalPollSim
