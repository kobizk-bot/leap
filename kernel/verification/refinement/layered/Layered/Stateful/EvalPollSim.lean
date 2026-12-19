import Layered.Nbe.Physical.Knot
import Layered.Stateful.EngineFrame
import Layered.Stateful.KeyDispatch
import LeapRefinement.Host.SessionPoolBody
import LeapRefinement.Host.Twin.Bodies.L006_0
import LeapRefinement.Host.Twin.Bodies.L007_0
import LeapRefinement.Host.Twin.Bodies.L012_0
import LeapRefinement.Host.Twin.Bodies.L016_0
import LeapRefinement.Host.Twin.Bodies.L022_0
import LeapRefinement.Host.Twin.Bodies.L023_0
import LeapRefinement.Host.Twin.Bodies.L024_0
import LeapRefinement.Host.Twin.Bodies.L025_0
import LeapRefinement.Host.Twin.Bodies.L027_0

/-!
# Shared Evaluator False-Poll Simulation, Cancellation, Physical Frame, and Name Preservation Interface (`EvalPollSim`)

Specification and helper module (placed strictly below `Layered.Stateful.Inductive`) for the
shared `Body.mutual_spec` run induction over the evaluator mutual group
(`Leap.Host.Twin.Body.Kernel.nbe.*`, `L014_0`), the `check.Checker` wrappers above it, and the
four polling `check.Checker.telescope` instantiations.

1. **Whole-cursor prefix cutting:** Callers holding a run `body.eval body.entry q = .ok (out, rest)`
   cut to its consumed prefix via `Body.eval_truncate` (`Host/SessionPoolBody.lean:286`, re-exported as
   `eval_to_consumed`) and split by `allFalsePolls_or_hasTruePoll`.
2. **False-poll simulation (`AllFalsePolls used`):** Relates a whole-cursor returning run on a legal
   pure-host cursor whose cancellation polls all answered `false` to the extracted source function
   (with `AtomicBoolAlign1U8.load` sealed to `ok false`), equal modulo `budget.cancel`
   (`EngineEqModToken` / `CheckerEqModToken` / `InEqModToken` / `OutEqModToken`), preserving
   `EvalTransferWF`, `TermsPrefix`, `env`, `context`, and `RecordedModeOK`. No entry restriction on
   `probe`/`aborted`/`wanted`/`native`.
3. **Token comparison across the group (`InEqModToken` / `OutEqModToken`):**
   - `limits.CancelToken` sits only at `budget.cancel` within `nbe.Engine` / `check.Checker`, and
     inside the three `def` closure aliases `conv_pis.closure`, `conv_lambdas.closure` and
     `conv_structure_eta.closure`. Explicit `EqModToken` instances on the closure aliases cover every
     member input (`InEqModToken`).
   - For every member output except the three closure writebacks, `OutEqModToken` is structural `EqModToken.rel` synthesized
     at each concrete member type, matching `Result`, `Option`, and all 20 `Sum` outputs tagwise
     (including `probe_spines_loop`'s `.inl` engine and `.inr` flattened `limits.Budget`, and the
     6 range-loop identity writebacks).
   - For the two conversion closure writebacks (`conv_lambdas` and `conv_pis`), `OutEqModToken`
     compares the verdicts `Result Bool Fail` by equality and applies each side's third writeback
     `back2` to its own returned closure `c`, comparing `back2 c` and `back2₀ c₀` on all four
     closure fields while discarding `back` and `back1`.
4. **Cancellation on successful sort checks.** From a non-aborted engine, a successful
   `infer_sort` run consumes only false polls. The evaluator induction must propagate the
   first true poll through probe recovery, signature fallback and sort catches. The budget
   alone cannot establish that execution stops because a later beat may overwrite `reached`.
   Both inference and sort reduction must succeed before level export, which consumes no
   polls. A failed verdict returns an error regardless of diagnostic readback, so acceptance
   requires no claim about polls during that readback.
5. **Separate both-exit physical frame:** `EngineStepFrame` alone does not supply
   `TermsPhysOK`, `TermNamesIn`, `StoreTermsIn`, `LocalsIn`, `EngineNamesOK`, `CkStep`, `StoreInv`,
   or re-entry names backing. Section 6b states the separate both-exit run-form physical frame
   surfaces (`EnginePhysRunPost`: name-blind `EngineTermsPhysOK` + `TermsPrefix` + `env`/`context`
   preservation, plus `EngineNamesOK` and `ErrorPhysOK` where held at entry, plus returned handle
   bounds on `.Ok`), supplying what callers need to re-establish `RepPhysFailed` / `IndFailCore` on
   a cancelled exit where no source equation exists.
6. **Sites reached:** `Kernel.nbe.*`, polling `check.Checker.*`, and the four polling
   `check.Checker.telescope` bodies reach only `cancelPoll` plus transfer sites (`pagesGet`,
   `arcGetMut`, discharged under `EvalTransferWF`); `Checker.{with_safety, new, continuing}`
   additionally read `cancelNever` (and `env.name_map` when `ctx.live = true`); `Checker.local`
   (calling `nbe.Engine.push_local`) and `Checker.bind` are row-T transfer-only with no
   `cancelPoll`. Their source physical frames follow from `checker_local_terms_phys_frame` and
   `checker_bind_phys_frame`.
7. **Self-chaining names half (`*NamesRunSpec`):** Strengthened locally with
   `EngineNamesBacking` (`EvalTransferWF`, `EngineTermsPhysOK`, `EnvRows`, `EnvHandlesIn`),
   leaving `EvalTransferWF` minimal on the false-poll/cancellation half so zero-rank private heads
   remain possible. Every `*NamesRunSpec` concludes `EngineNamesRunPost` (`EngineNamesBacking`,
   `EngineNamesPred`, `StoreNamesPred`, `TermsPrefix`, `env`/`context` preservation) on both exits,
   plus returned-expression bounds and `TermNamesPred` on `.Ok`, so consecutive calls chain directly.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host.Twin.Body.Kernel.nbe
open Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Transfer Leap.Statement Leap.EndStatement
open Layered.Sim Layered.Terms Layered.Check Layered.Nbe.Physical

namespace Layered.Stateful.EvalPollSim

/-! ### 1. Whole-cursor poll predicates and prefix cutting (`Body.eval_truncate`) -/

/-- A single pure-host reply is not a `true` cancellation poll. -/
def NoTruePoll (r : ReplyAt pureSignature) : Prop :=
  ∀ tok b tok' tk, r = ⟨.cancelPoll, tok, (b, tok'), tk⟩ → b = false

/-- Every cancellation poll in the consumed cursor `used` answered `false`. -/
abbrev AllFalsePolls (used : Cursor pureSignature) : Prop :=
  AllReplies NoTruePoll used

/-- Some cancellation poll in the consumed cursor `used` answered `true`. -/
def HasTruePoll (used : Cursor pureSignature) : Prop :=
  ∃ tok tok' tk, ⟨.cancelPoll, tok, (true, tok'), tk⟩ ∈ used

theorem allFalsePolls_append {u₁ u₂ : Cursor pureSignature} :
    AllFalsePolls (u₁ ++ u₂) ↔ AllFalsePolls u₁ ∧ AllFalsePolls u₂ := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append_left u₂ hr),
           fun r hr => h r (List.mem_append_right u₁ hr)⟩
  · rintro ⟨h₁, h₂⟩ r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h₁ r hr
    · exact h₂ r hr

theorem allFalsePolls_iff_not_hasTruePoll (used : Cursor pureSignature) :
    AllFalsePolls used ↔ ¬ HasTruePoll used := by
  constructor
  · rintro hall ⟨tok, tok', tk, hmem⟩
    have := hall _ hmem tok true tok' tk rfl
    cases this
  · intro hnot r hr tok b tok' tk hreq
    cases b with
    | false => rfl
    | true => exact absurd ⟨tok, tok', tk, hreq ▸ hr⟩ hnot

theorem allFalsePolls_or_hasTruePoll (used : Cursor pureSignature) :
    AllFalsePolls used ∨ HasTruePoll used := by
  by_cases h : HasTruePoll used
  · exact .inr h
  · exact .inl ((allFalsePolls_iff_not_hasTruePoll used).mpr h)

/-- Cut a run `body.eval body.entry q = .ok (out, rest)` to its exact consumed prefix `used`
(`Body.eval_truncate`, `Host/SessionPoolBody.lean:286`), preserving `LegalReply`. -/
theorem eval_to_consumed {α : Type} {own : Option InputId}
    (body : Body pureSignature α) {q rest : Cursor pureSignature} {out : α}
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : body.eval body.entry q = .ok (out, rest)) :
    ∃ used, q = used ++ rest ∧
      AllReplies (LegalReply pureClosures own) used ∧
      body.eval body.entry used = .ok (out, []) := by
  obtain ⟨used, hq, hused⟩ := Body.eval_truncate body hrun
  exact ⟨used, hq, fun r hr => hleg r (hq ▸ List.mem_append_left rest hr), hused⟩

/-! ### 2. Equality modulo `budget.cancel` (`EqModToken`) and recorded-mode preservation -/

/-- Two budgets agree on `left` and `reached`, differing at most in `cancel`. -/
def BudgetEqModToken (b₁ b₂ : limits.Budget) : Prop :=
  b₁ = { b₂ with cancel := b₁.cancel }

/-- Two engines agree on every field except `budget.cancel`. -/
def EngineEqModToken (en₁ en₂ : nbe.Engine) : Prop :=
  en₁ = { en₂ with budget := { en₂.budget with cancel := en₁.budget.cancel } }

/-- Two checkers agree on `gadgets` and on their engines modulo `budget.cancel`. -/
def CheckerEqModToken (ck₁ ck₂ : check.Checker) : Prop :=
  EngineEqModToken ck₁.en ck₂.en ∧ ck₁.gadgets = ck₂.gadgets

theorem EngineEqModToken.refl (en : nbe.Engine) : EngineEqModToken en en := rfl

theorem EngineEqModToken.symm {en₁ en₂ : nbe.Engine} (h : EngineEqModToken en₁ en₂) :
    EngineEqModToken en₂ en₁ := by
  unfold EngineEqModToken at h ⊢
  rw [h]

theorem EngineEqModToken.trans {en₁ en₂ en₃ : nbe.Engine}
    (h₁₂ : EngineEqModToken en₁ en₂) (h₂₃ : EngineEqModToken en₂ en₃) :
    EngineEqModToken en₁ en₃ := by
  unfold EngineEqModToken at h₁₂ h₂₃ ⊢
  rw [h₁₂, h₂₃]

theorem CheckerEqModToken.refl (ck : check.Checker) : CheckerEqModToken ck ck :=
  ⟨EngineEqModToken.refl ck.en, rfl⟩

theorem CheckerEqModToken.symm {ck₁ ck₂ : check.Checker} (h : CheckerEqModToken ck₁ ck₂) :
    CheckerEqModToken ck₂ ck₁ :=
  ⟨h.1.symm, h.2.symm⟩

theorem CheckerEqModToken.trans {ck₁ ck₂ ck₃ : check.Checker}
    (h₁₂ : CheckerEqModToken ck₁ ck₂) (h₂₃ : CheckerEqModToken ck₂ ck₃) :
    CheckerEqModToken ck₁ ck₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Structural typeclass lifting equality modulo `budget.cancel` across engines, budgets,
checkers, the three conversion closures (`conv_pis.closure`, `conv_lambdas.closure`,
`conv_structure_eta.closure`), products,
`Result`, `Option`, and tagwise `Sum`. -/
class EqModToken (α : Type) where
  rel : α → α → Prop
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z

instance (priority := low) eqModTokenDefault {α : Type} : EqModToken α where
  rel := Eq
  refl := fun _ => rfl
  symm := Eq.symm
  trans := Eq.trans

instance : EqModToken limits.Budget where
  rel := BudgetEqModToken
  refl := fun _ => rfl
  symm := fun h => by unfold BudgetEqModToken at h ⊢; rw [h]
  trans := fun h₁ h₂ => by unfold BudgetEqModToken at h₁ h₂ ⊢; rw [h₁, h₂]

instance : EqModToken nbe.Engine where
  rel := EngineEqModToken
  refl := EngineEqModToken.refl
  symm := EngineEqModToken.symm
  trans := EngineEqModToken.trans

instance : EqModToken check.Checker where
  rel := CheckerEqModToken
  refl := CheckerEqModToken.refl
  symm := CheckerEqModToken.symm
  trans := CheckerEqModToken.trans

/-- Explicit `EqModToken` on the `def` closure alias `nbe.Engine.conv_pis.closure`
(`nbe.V × nbe.V × nbe.Engine × U32`). -/
instance : EqModToken nbe.Engine.conv_pis.closure where
  rel := fun c₁ c₂ =>
    c₁.1 = c₂.1 ∧ c₁.2.1 = c₂.2.1 ∧ EngineEqModToken c₁.2.2.1 c₂.2.2.1 ∧ c₁.2.2.2 = c₂.2.2.2
  refl := fun _ => ⟨rfl, rfl, EngineEqModToken.refl _, rfl⟩
  symm := fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  trans := fun h₁ h₂ =>
    ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.trans h₂.2.2.2⟩

/-- Explicit `EqModToken` on the `def` closure alias `nbe.Engine.conv_lambdas.closure`
(`nbe.V × nbe.V × nbe.Engine × U32`). -/
instance : EqModToken nbe.Engine.conv_lambdas.closure where
  rel := fun c₁ c₂ =>
    c₁.1 = c₂.1 ∧ c₁.2.1 = c₂.2.1 ∧ EngineEqModToken c₁.2.2.1 c₂.2.2.1 ∧ c₁.2.2.2 = c₂.2.2.2
  refl := fun _ => ⟨rfl, rfl, EngineEqModToken.refl _, rfl⟩
  symm := fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  trans := fun h₁ h₂ =>
    ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.trans h₂.2.2.2⟩

/-- Explicit `EqModToken` on the `def` closure alias `nbe.Engine.conv_structure_eta.closure`
(`nbe.V × nbe.V × nbe.V × Usize × Usize × nbe.Engine × U32 × U32 × Usize × Usize`). -/
instance : EqModToken nbe.Engine.conv_structure_eta.closure where
  rel := fun c₁ c₂ =>
    c₁.1 = c₂.1 ∧ c₁.2.1 = c₂.2.1 ∧ c₁.2.2.1 = c₂.2.2.1 ∧ c₁.2.2.2.1 = c₂.2.2.2.1 ∧
      c₁.2.2.2.2.1 = c₂.2.2.2.2.1 ∧ EngineEqModToken c₁.2.2.2.2.2.1 c₂.2.2.2.2.2.1 ∧
      c₁.2.2.2.2.2.2 = c₂.2.2.2.2.2.2
  refl := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, EngineEqModToken.refl _, rfl⟩
  symm := fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm,
    h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.symm⟩
  trans := fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1, h₁.2.2.2.2.2.1.trans h₂.2.2.2.2.2.1,
    h₁.2.2.2.2.2.2.trans h₂.2.2.2.2.2.2⟩

instance {α β : Type} [EqModToken α] [EqModToken β] : EqModToken (α × β) where
  rel := fun a b => EqModToken.rel a.1 b.1 ∧ EqModToken.rel a.2 b.2
  refl := fun a => ⟨EqModToken.refl a.1, EqModToken.refl a.2⟩
  symm := fun h => ⟨EqModToken.symm h.1, EqModToken.symm h.2⟩
  trans := fun h₁ h₂ => ⟨EqModToken.trans h₁.1 h₂.1, EqModToken.trans h₁.2 h₂.2⟩

instance {α β : Type} [EqModToken α] [EqModToken β] : EqModToken (core.result.Result α β) where
  rel
    | .Ok a, .Ok b => EqModToken.rel a b
    | .Err a, .Err b => EqModToken.rel a b
    | _, _ => False
  refl := fun x => by cases x <;> exact EqModToken.refl _
  symm := fun {x y} h => by cases x <;> cases y <;> first | exact EqModToken.symm h | cases h
  trans := fun {x y z} h₁ h₂ => by
    cases x <;> cases y <;> cases z <;> first | exact EqModToken.trans h₁ h₂ | cases h₁ | cases h₂

instance {α : Type} [EqModToken α] : EqModToken (Option α) where
  rel
    | none, none => True
    | some a, some b => EqModToken.rel a b
    | _, _ => False
  refl := fun x => by cases x <;> first | trivial | exact EqModToken.refl _
  symm := fun {x y} h => by cases x <;> cases y <;> first | exact EqModToken.symm h | exact h
  trans := fun {x y z} h₁ h₂ => by
    cases x <;> cases y <;> cases z <;> first | exact EqModToken.trans h₁ h₂ | exact False.elim h₁ | exact False.elim h₂ | trivial

/-- Tagwise `Sum` lifting, covering all 20 `Sum`-returning members of `L014_0` (including
`probe_spines_loop`'s `.inl (decided, e)` and `.inr` tuple carrying a bare `limits.Budget`). -/
instance {α β : Type} [EqModToken α] [EqModToken β] : EqModToken (_root_.Sum α β) where
  rel
    | .inl a, .inl b => EqModToken.rel a b
    | .inr a, .inr b => EqModToken.rel a b
    | _, _ => False
  refl := fun x => by cases x <;> exact EqModToken.refl _
  symm := fun {x y} h => by cases x <;> cases y <;> first | exact EqModToken.symm h | cases h
  trans := fun {x y z} h₁ h₂ => by
    cases x <;> cases y <;> cases z <;> first | exact EqModToken.trans h₁ h₂ | cases h₁ | cases h₂

/-- The `conv_lambdas` closure's `call_mut` writeback compares the verdict and the four fields of
`back2 c`, using `EqModToken` for the closure's engine. -/
def ConvLambdasCallMutOutRel
    (w₁ w₂ : core.result.Result Bool nbe.Fail × nbe.Engine.conv_lambdas.closure ×
      (nbe.Engine.conv_lambdas.closure → nbe.Engine.conv_lambdas.closure) ×
      (nbe.Engine.conv_lambdas.closure → nbe.Engine.conv_lambdas.closure) ×
      (nbe.Engine.conv_lambdas.closure → nbe.Engine.conv_lambdas.closure)) : Prop :=
  let (r₁, c₁, _, _, back2₁) := w₁
  let (r₂, c₂, _, _, back2₂) := w₂
  r₁ = r₂ ∧ EqModToken.rel (back2₁ c₁) (back2₂ c₂)

/-- The `conv_pis` closure's `call_mut` writeback compares the verdict and the four fields of
`back2 c`, using `EqModToken` for the closure's engine. -/
def ConvPisCallMutOutRel
    (w₁ w₂ : core.result.Result Bool nbe.Fail × nbe.Engine.conv_pis.closure ×
      (nbe.Engine.conv_pis.closure → nbe.Engine.conv_pis.closure) ×
      (nbe.Engine.conv_pis.closure → nbe.Engine.conv_pis.closure) ×
      (nbe.Engine.conv_pis.closure → nbe.Engine.conv_pis.closure)) : Prop :=
  let (r₁, c₁, _, _, back2₁) := w₁
  let (r₂, c₂, _, _, back2₂) := w₂
  r₁ = r₂ ∧ EqModToken.rel (back2₁ c₁) (back2₂ c₂)

/-- The `conv_structure_eta` closure's `call_mut` writeback compares the verdict and the fields of
`back c`, using `EqModToken` for the closure's engine. -/
def ConvStructureEtaCallMutOutRel
    (w₁ w₂ : core.result.Result Bool nbe.Fail × nbe.Engine.conv_structure_eta.closure ×
      (nbe.Engine.conv_structure_eta.closure → nbe.Engine.conv_structure_eta.closure)) : Prop :=
  let (r₁, c₁, back₁) := w₁
  let (r₂, c₂, back₂) := w₂
  r₁ = r₂ ∧ EqModToken.rel (back₁ c₁) (back₂ c₂)

private abbrev EvaluatorIn := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev EvaluatorOut := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out

/-- Structural token equality on each concrete evaluator input type. -/
def InEqModToken (i : _) :
    EvaluatorIn i →
    EvaluatorIn i → Prop :=
  @EqModToken.rel _ ((key_carrier% EqModToken
    EvaluatorIn) i)

/-- Structural token equality on evaluator outputs, with the writeback relations
for the three conversion closures. -/
def OutEqModToken (i : _) :
    EvaluatorOut i →
    EvaluatorOut i → Prop :=
  if h : i = Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index then
    h.symm ▸ ConvLambdasCallMutOutRel
  else if h : i = Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index then
    h.symm ▸ ConvPisCallMutOutRel
  else if h : i = Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index then
    h.symm ▸ ConvStructureEtaCallMutOutRel
  else
    @EqModToken.rel _ ((key_carrier% EqModToken
      EvaluatorOut) i)

/-! Definitional sanity checks verifying that concrete-index synthesis picks the intended
non-`Eq` relations on `Sum` outputs, flattened `Budget`, and both conversion closures. -/

theorem inEqModToken_conv_lambdas_call_mut
    (c₁ c₂ : nbe.Engine.conv_lambdas.closure) (u₁ u₂ : Unit) :
    InEqModToken Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index (c₁, u₁) (c₂, u₂) =
      ((c₁.1 = c₂.1 ∧ c₁.2.1 = c₂.2.1 ∧ EngineEqModToken c₁.2.2.1 c₂.2.2.1 ∧ c₁.2.2.2 = c₂.2.2.2) ∧
        u₁ = u₂) := rfl

theorem inEqModToken_conv_pis_call_mut
    (c₁ c₂ : nbe.Engine.conv_pis.closure) (u₁ u₂ : Unit) :
    InEqModToken Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index (c₁, u₁) (c₂, u₂) =
      ((c₁.1 = c₂.1 ∧ c₁.2.1 = c₂.2.1 ∧ EngineEqModToken c₁.2.2.1 c₂.2.2.1 ∧ c₁.2.2.2 = c₂.2.2.2) ∧
        u₁ = u₂) := rfl

theorem outEqModToken_conv_lambdas_call_mut
    (w₁ w₂ : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    OutEqModToken Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index w₁ w₂ = ConvLambdasCallMutOutRel w₁ w₂ := rfl

theorem outEqModToken_conv_pis_call_mut
    (w₁ w₂ : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    OutEqModToken Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index w₁ w₂ = ConvPisCallMutOutRel w₁ w₂ := rfl

theorem inEqModToken_conv_structure_eta_call_mut
    (c₁ c₂ : nbe.Engine.conv_structure_eta.closure) (u₁ u₂ : Unit) :
    InEqModToken Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index
        (c₁, u₁) (c₂, u₂) =
      ((c₁.1 = c₂.1 ∧ c₁.2.1 = c₂.2.1 ∧ c₁.2.2.1 = c₂.2.2.1 ∧ c₁.2.2.2.1 = c₂.2.2.2.1 ∧
        c₁.2.2.2.2.1 = c₂.2.2.2.2.1 ∧ EngineEqModToken c₁.2.2.2.2.2.1 c₂.2.2.2.2.2.1 ∧
        c₁.2.2.2.2.2.2 = c₂.2.2.2.2.2.2) ∧ u₁ = u₂) := rfl

theorem outEqModToken_conv_structure_eta_call_mut
    (w₁ w₂ : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
      Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    OutEqModToken Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index
      w₁ w₂ = ConvStructureEtaCallMutOutRel w₁ w₂ := rfl

theorem outEqModToken_whnf_walk_inner_loop0_ok
    (e₁ e₂ : nbe.Engine) (v₁ v₂ : nbe.V) (owned₁ owned₂ : Bool)
    (sv₁ sv₂ : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V) :
    OutEqModToken Engine.whnf_walk_inner_loop0.index (.Ok v₁, e₁, owned₁, sv₁)
        (.Ok v₂, e₂, owned₂, sv₂) =
      (v₁ = v₂ ∧ EngineEqModToken e₁ e₂ ∧ owned₁ = owned₂ ∧ sv₁ = sv₂) := rfl

theorem outEqModToken_probe_spines_loop_inl (b₁ b₂ : Bool) (e₁ e₂ : nbe.Engine) :
    OutEqModToken Engine.probe_spines_loop.index (.inl (b₁, e₁)) (.inl (b₂, e₂)) =
      (b₁ = b₂ ∧ EngineEqModToken e₁ e₂) := rfl

theorem outEqModToken_probe_spines_loop_inr_budget
    {r₁ r₂ : core.result.Result Bool nbe.Fail} {t₁ t₂ : term.Terms}
    {pk₁ pk₂ : Slice scope_backend.PackedNode} {ex₁ ex₂ : Slice (Array U32 2#usize)}
    {dm₁ dm₂ : Slice env.DeclMeta} {ev₁ ev₂ : env.Environment}
    {cx₁ cx₂ : synthetic.Context} {st₁ st₂ : nbe.Store}
    {ps₁ ps₂ : alloc.vec.Vec U32} {lc₁ lc₂ : alloc.vec.Vec (U32 × Option U32)}
    {lb₁ lb₂ : alloc.vec.Vec (U32 × U32)} {li₁ li₂ le₁ le₂ : table.Table nbe.V}
    {lv₁ lv₂ : alloc.vec.Vec (Option nbe.V)} {sc₁ sc₂ : U32} {us₁ us₂ : Bool}
    {kn₁ kn₂ : nbe.Known} {cf₁ cf₂ : limits.Config} {se₁ se₂ : Option Bool} {eg₁ eg₂ : Bool}
    {nv₁ nv₂ : nbe.Native} {wn₁ wn₂ : Option U32} {d₁ d₂ dp₁ dp₂ dl₁ dl₂ : U32}
    {bg₁ bg₂ : limits.Budget} {ad₁ ad₂ : nbe.reduction.Admission} {iw₁ iw₂ : Bool}
    {ft₁ ft₂ : U32} {te₁ te₂ : alloc.vec.Vec nbe.reduction.Evaluation}
    {at₁ at₂ : Usize} {rg₁ rg₂ : Option nbe.region.RegionFrame}
    {fp₁ fp₂ : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {sk₁ sk₂ : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {bc₁ bc₂ : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {ab₁ ab₂ : Bool} {fl₁ fl₂ : Option nbe.Failure}
    {it₁ it₂ : core.ops.range.Range Usize}
    {bk₁ bk₂ : core.ops.range.Range Usize → core.ops.range.Range Usize}
    (h : OutEqModToken Engine.probe_spines_loop.index
      (.inr (r₁, t₁, pk₁, ex₁, dm₁, ev₁, cx₁, st₁, ps₁, lc₁, lb₁, li₁, le₁, lv₁, sc₁, us₁,
             kn₁, cf₁, se₁, eg₁, nv₁, wn₁, d₁, dp₁, dl₁, bg₁, ad₁, iw₁, ft₁, te₁, at₁, rg₁, fp₁, sk₁, bc₁, ab₁, fl₁, it₁, bk₁))
      (.inr (r₂, t₂, pk₂, ex₂, dm₂, ev₂, cx₂, st₂, ps₂, lc₂, lb₂, li₂, le₂, lv₂, sc₂, us₂,
             kn₂, cf₂, se₂, eg₂, nv₂, wn₂, d₂, dp₂, dl₂, bg₂, ad₂, iw₂, ft₂, te₂, at₂, rg₂, fp₂, sk₂, bc₂, ab₂, fl₂, it₂, bk₂))) :
    BudgetEqModToken bg₁ bg₂ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Chained recorded-mode invariant for M3 / non-`OnDemand` checker invocations:
established by `Checker.{with_safety, new, continuing}` (`nbe.rs:1941-1952`) and preserved
across consecutive calls so `aborted = false` holds at every step. Separate from `OnDemand`
worker retries. -/
def RecordedModeOK (en : nbe.Engine) : Prop :=
  en.aborted = false ∧ en.native = .Recorded ∧ en.wanted = none ∧ en.probe = none

/-- Basic step frame preserved on both acceptance and cancellation. Distinct from
`EnginePhysRunPost`, `CkStep`, `StoreInv`, re-entry names backing, and the outer stage
continuation's `IndFailCore`. -/
def EngineStepFrame (en en' : nbe.Engine) : Prop :=
  en'.env = en.env ∧ en'.context = en.context ∧ TermsPrefix en.t en'.t

/-- Both-exit run-form physical frame postcondition (separate from `EngineStepFrame`):
name-blind `EngineTermsPhysOK` + `TermsPrefix` + `env`/`context` preservation, plus the
name-bounded companion `EngineNamesOK rows` whenever held at entry. Supplies the physical
invariants (`TermsPhysOK`, `TermNamesIn`, `StoreTermsIn`, `LocalsIn`) needed to re-establish
`RepPhysFailed` / `IndFailCore` on a cancelled exit where no source equation exists. -/
def EnginePhysRunPost (rows : U32 → Option env.Decl) (en en' : nbe.Engine) : Prop :=
  EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
  en'.env = en.env ∧ en'.context = en.context ∧
  (EngineNamesOK rows en → EngineNamesOK rows en')

/-- Both-exit run-form physical frame postcondition for `Checker` methods, adding `ErrorPhysOK`
on `.Err` when `EngineNamesOK` is held at entry. -/
def CheckerPhysRunPost {α : Type} (rows : U32 → Option env.Decl) (ck ck' : check.Checker)
    (res : core.result.Result α (error_ast.Error error.Diagnostic)) : Prop :=
  EnginePhysRunPost rows ck.en ck'.en ∧
  (EngineNamesOK rows ck.en → ∀ err, res = .Err err → ErrorPhysOK err ck'.en.env.names)

/-! ### 3. Minimal physical transfer well-formedness (`EvalTransferWF`) -/

/-- Flat-base well-formedness of an environment's `name_map` when backed by a flat map
(needed by `Engine::new → Known::new → synthetic::known` only when `ctx.live = true`). -/
def NameMapFlatOK (ev : env.Environment) : Prop :=
  ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

/-- Exact physical arena and flat-base well-formedness needed to discharge every transfer site
(`pagesGet`, `arcGetMut`) across the evaluator mutual group and `check.Checker` wrappers.
Requires no view premise and no semantic `EnvOK` or model invariant; store-universe facts
(`storeLevelsWF`, `storeLevelMapFlat`) come from `PackageStoreSplit.storeInv` or a fresh
`nbe.Store.new` (not from `IndFailCore` alone). -/
structure EvalTransferWF (en : nbe.Engine) : Prop where
  storeWF : TermStoreWF en.t.scope
  termLevelsWF : ArenaWF en.t.u.levels
  termLevelMapFlat : Layered.Nbe.LevelMapFlatOK en.t.u
  namesWF : ArenaWF en.env.names
  declsFlat : ∀ fm, (alloc.sync.Arc.deref en.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameMapFlat : NameMapFlatOK en.env
  storeLevelsWF : ArenaWF en.s.u.levels
  storeLevelMapFlat : Layered.Nbe.LevelMapFlatOK en.s.u

/-- `EvalTransferWF` follows directly from `RepPhysFailed` on `s` plus store-universe WF on `en.s`
(supplied by `PackageStoreSplit.storeInv` or `nbe.Store.new`), with no view premise. -/
theorem EvalTransferWF.of_repPhysFailed {s : parse.Input} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} (ht : en.t = s.t) (henv : en.env = s.env)
    (hphys : RepPhysFailed s rows)
    (hstoreLevels : ArenaWF en.s.u.levels)
    (hstoreFlat : Layered.Nbe.LevelMapFlatOK en.s.u) :
    EvalTransferWF en where
  storeWF := ht ▸ hphys.terms.store.terms.store
  termLevelsWF := ht ▸ hphys.terms.levels.mem
  termLevelMapFlat := fun fm hfm => by
    rw [ht] at hfm
    have hnone := hphys.unpacked.2.2.2.2.2.2.2.2.1
    change (alloc.sync.Arc.deref s.t.u.map.base).flat = none at hnone
    rw [hnone] at hfm
    cases hfm
  namesWF := henv ▸ hphys.keys.tables.1
  declsFlat := fun fm hfm => by
    rw [henv] at hfm
    have hnone := hphys.unpacked.2.2.2.2.2.2.2.2.2.2.2.2.2
    change (alloc.sync.Arc.deref s.env.decls).flat = none at hnone
    rw [hnone] at hfm
    cases hfm
  nameMapFlat := fun fm hfm => by
    rw [henv] at hfm
    have hnone := hphys.unpacked.2.2.2.2.2.2.2.2.2.2.2.1
    change (alloc.sync.Arc.deref s.env.name_map).flat = none at hnone
    rw [hnone] at hfm
    cases hfm
  storeLevelsWF := hstoreLevels
  storeLevelMapFlat := hstoreFlat

/-- `EvalTransferWF` from `StoreInv` on `en.s` (`PackageStoreSplit.storeInv`) combined with
`RepPhysFailed` on `s`. -/
theorem EvalTransferWF.of_repPhysFailed_storeInv {s : parse.Input} {rows : U32 → Option env.Decl}
    {W : Layered.Nbe.World} {G : Layered.Nbe.Physical.Ghost} {en : nbe.Engine}
    (ht : en.t = s.t) (henv : en.env = s.env)
    (hphys : RepPhysFailed s rows) (hstore : StoreInv W G en.s s.env) :
    EvalTransferWF en :=
  EvalTransferWF.of_repPhysFailed ht henv hphys hstore.levels.mem hstore.clearable.uFlat

/-! ### 4. Generic raw-U32 name-predicate telescope (`EngineNamePred`) -/

/-- Every raw name handle mentioned in expression `e` satisfies `P`. -/
def TermNamesPred (t : term.Terms) (P : U32 → Prop) (e : U32) : Prop :=
  ∀ n, MentionsName t e n → P n

/-- Every row `raw` of `rows` whose own name satisfies `P` has all its evaluator-accessible
references satisfying `P` (`nbe.rs:4142-4157`). -/
def RowsNamesPred (t : term.Terms) (rows : U32 → Option env.Decl) (P : U32 → Prop) : Prop :=
  ∀ n raw, rows n = some raw → P n →
    TermNamesPred t P raw.ty ∧
    (∀ val h, raw.kind = .Definition val h → raw.unsafe_ = false → raw.«partial» = false →
      TermNamesPred t P val) ∧
    (∀ ps ix ctors rec refl nst all res idx,
      raw.kind = .Inductive ps ix ctors rec refl nst all res idx →
      (∀ c ∈ ctors.val, P c) ∧ (∀ a ∈ all.val, P a)) ∧
    (∀ parent ps flds, raw.kind = .Constructor parent ps flds → P parent) ∧
    (∀ ps ix mt mn rules rk ind, raw.kind = .Recursor ps ix mt mn rules rk ind →
      P ind ∧ ∀ rl ∈ rules.val, P rl.ctor ∧ TermNamesPred t P rl.rhs)

/-- Every value slot and local-info term in `st` mentions only names satisfying `P`. -/
def StoreNamesPred (t : term.Terms) (P : U32 → Prop) (st : nbe.Store) : Prop :=
  (∀ (i : Nat) (slot : nbe.Slot), st.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ => P n
    | .Lam dom _ body | .Pi dom _ body => TermNamesPred t P dom ∧ TermNamesPred t P body
    | .LamType _ _ body | .Str body => TermNamesPred t P body
    | _ => True) ∧
  (∀ loc ∈ st.locals.val, ∀ val, loc.value = some val → TermNamesPred t P val)

/-- The 11 `nbe.Known` slots that `nbe.rs` uses to introduce names (`self.known(...)` at
`nbe.rs:3884-3888, 3946, 3954, 3957, 4292, 4294, 4920, 5363`). -/
def KnownIntroSlots (k : nbe.Known) : List (Option U32) :=
  [k.nat, k.nat_zero, k.nat_succ, k.string, k.string_of_list,
   k.char_, k.char_of_nat, k.list_nil, k.list_cons, k.bool_true, k.bool_false]

/-- Positions in `synthetic::SPELLINGS` (`synthetic.rs:28-32`) for the 11 introducing names. -/
def introSpellingIndices : List Nat :=
  [2, 3, 4, 5, 9, 10, 11, 12, 13, 17, 18]

/-- Engine-side name-closure predicate for a non-live context (`en.context.live = false`), scoped
strictly to the 11 introducing `Known` slots and their 11 `context.names` fallback resolutions. -/
def EngineNamesPred (rows : U32 → Option env.Decl) (P : U32 → Prop) (en : nbe.Engine) : Prop :=
  en.context.live = false ∧
  (∀ loc ∈ en.locals.val, TermNamesPred en.t P loc.1 ∧
    ∀ val, loc.2 = some val → TermNamesPred en.t P val) ∧
  RowsNamesPred en.t rows P ∧
  (∀ opt ∈ KnownIntroSlots en.known, ∀ h, opt = some h → P h) ∧
  (∀ i ∈ introSpellingIndices, ∀ h, en.context.names.val[i]? = some (some h) → P h)

/-- Local physical backing required on the names half only (eliminating `en.packed` / `en.extra`
mismatch while keeping `EvalTransferWF` minimal on the false-poll/cancellation half). -/
def EngineNamesBacking (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop :=
  EvalTransferWF en ∧ EngineTermsPhysOK en ∧ EnvRows en.env rows ∧ EnvHandlesIn en.t rows

/-- Self-chaining postcondition for every `*NamesRunSpec`: preserves `EngineNamesBacking`,
`EngineNamesPred`, `StoreNamesPred`, `TermsPrefix`, `env`, and `context` on both exits so
consecutive calls re-enter without external frame suppliers. -/
def EngineNamesRunPost (rows : U32 → Option env.Decl) (P : U32 → Prop)
    (en en' : nbe.Engine) : Prop :=
  EngineNamesBacking rows en' ∧ EngineNamesPred rows P en' ∧
  StoreNamesPred en'.t P en'.s ∧ TermsPrefix en.t en'.t ∧
  en'.env = en.env ∧ en'.context = en.context

/-- Term-bound invariant on the captured fields of `inductive.check_ctor.closure`
(`inductive.rs:1547`: `params`, `ctor.d.ty`, `opened`, `inds` types, `rec_fields`, `shapes`). -/
def CheckCtorClosureTermsIn (t : term.Terms) (cl : inductive.check_ctor.closure) : Prop :=
  let (_, params, ctor, opened, _, _, inds, _, rec_fields, _, _, shapes) := cl
  (∀ p ∈ params.val, p.val < termLen t.scope) ∧
  ctor.d.ty.val < termLen t.scope ∧
  (∀ x ∈ opened.val, x.val < termLen t.scope) ∧
  (∀ ind ∈ inds.val, ind.d.ty.val < termLen t.scope) ∧
  (∀ x ∈ rec_fields.val, x.val < termLen t.scope) ∧
  (∀ sh ∈ shapes.val, ∀ a n, sh = some (a, n) → a.val < termLen t.scope)

/-- Name-closure invariant on the captured fields of `inductive.check_ctor.closure`
(`inductive.rs:1547`: `params`, `ctor.d.ty`, `opened`, `inds` types, `rec_fields`, `shapes`). -/
def CheckCtorClosureNamesPred (t : term.Terms) (P : U32 → Prop)
    (cl : inductive.check_ctor.closure) : Prop :=
  let (_, params, ctor, opened, _, _, inds, _, rec_fields, _, _, shapes) := cl
  (∀ p ∈ params.val, TermNamesPred t P p) ∧
  TermNamesPred t P ctor.d.ty ∧
  (∀ x ∈ opened.val, TermNamesPred t P x) ∧
  (∀ ind ∈ inds.val, TermNamesPred t P ind.d.ty) ∧
  (∀ x ∈ rec_fields.val, TermNamesPred t P x) ∧
  (∀ sh ∈ shapes.val, ∀ a n, sh = some (a, n) → TermNamesPred t P a)

/-! ### 5. Entry-producer & row-T transfer specifications -/

/-- Statement surface for `check.Checker.with_safety`: reads `cancelNever` (and `env1.name_map`
only when `ctx.live = true`), establishing `CheckerEqModToken`, `RecordedModeOK`, and `t`/`env`
identity. -/
def CheckerWithSafetySimSpec : Prop :=
  ∀ {cfg : limits.Config} {own : Option InputId} {used : Cursor pureSignature}
    {t : term.Terms} {env1 : env.Environment} {ctx : synthetic.Context}
    {store : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker},
    (ctx.live = true → NameMapFlatOK env1) →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.with_safety cfg t env1 ctx store params unsafe_).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.with_safety cfg t env1 ctx store params unsafe_).entry used =
      .ok (ck, []) →
    ∃ ck₀, check.Checker.with_safety cfg t env1 ctx store params unsafe_ = .ok ck₀ ∧
      CheckerEqModToken ck ck₀ ∧ RecordedModeOK ck.en ∧ ck.en.t = t ∧ ck.en.env = env1

/-- Statement surface for `check.Checker.new`. -/
def CheckerNewSimSpec : Prop :=
  ∀ {cfg : limits.Config} {own : Option InputId} {used : Cursor pureSignature}
    {t : term.Terms} {env1 : env.Environment} {ctx : synthetic.Context}
    {store : nbe.Store} {params : alloc.vec.Vec U32} {ck : check.Checker},
    (ctx.live = true → NameMapFlatOK env1) →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.new cfg t env1 ctx store params).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.new cfg t env1 ctx store params).entry used =
      .ok (ck, []) →
    ∃ ck₀, check.Checker.new cfg t env1 ctx store params = .ok ck₀ ∧
      CheckerEqModToken ck ck₀ ∧ RecordedModeOK ck.en ∧ ck.en.t = t ∧ ck.en.env = env1

/-- Statement surface for `check.Checker.continuing`. -/
def CheckerContinuingSimSpec : Prop :=
  ∀ {cfg : limits.Config} {own : Option InputId} {used : Cursor pureSignature}
    {t : term.Terms} {env1 : env.Environment} {ctx : synthetic.Context}
    {store : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    {locals : alloc.vec.Vec (U32 × Option U32)} {local_binders : alloc.vec.Vec (U32 × U32)}
    {ck : check.Checker},
    (ctx.live = true → NameMapFlatOK env1) →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.continuing cfg t env1 ctx store params unsafe_ locals local_binders).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.continuing cfg t env1 ctx store params unsafe_ locals local_binders).entry used =
      .ok (ck, []) →
    ∃ ck₀, check.Checker.continuing cfg t env1 ctx store params unsafe_ locals local_binders = .ok ck₀ ∧
      CheckerEqModToken ck ck₀ ∧ RecordedModeOK ck.en ∧ ck.en.t = t ∧ ck.en.env = env1

/-- Row-T transfer specification for `check.Checker.local` (calls
`nbe.Engine.push_local` + `term.Terms.node`; reaches no `cancelPoll`). Physical and name
preservation are supplied by pairing this transfer with `checker_local_terms_phys_frame`,
restated in run form by `CheckerLocalNamesRunSpec` below. -/
def CheckerLocalTransferSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {ty : U32} {val binder : Option U32} {out : U32},
    EvalTransferWF ck.en →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.local ck ty val binder).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.local ck ty val binder).entry used = .ok ((out, ck'), []) →
    check.Checker.local ck ty val binder = .ok (out, ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en

/-- Row-T transfer specification for `check.Checker.bind` (reaches no
`cancelPoll`). Physical and name preservation are supplied by pairing this transfer with
`checker_bind_frame` and `checker_bind_phys_frame`,
restated in run form by `CheckerBindNamesRunSpec` below. -/
def CheckerBindTransferSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {vars : Slice U32} {body : U32} {lam : Bool} {out : U32},
    EvalTransferWF ck.en →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.bind ck vars body lam).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.bind ck vars body lam).entry used = .ok ((out, ck'), []) →
    check.Checker.bind ck vars body lam = .ok (out, ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en

/-! ### 6. False-poll simulation and cancellation statement surfaces (core engine & `check.Checker`) -/

/-- Helper predicate for a false-poll simulation postcondition on `nbe.Engine`. -/
def EngineFalsePollPost {α : Type} (en en' : nbe.Engine) (res : α)
    (srcCall : Result (α × nbe.Engine)) : Prop :=
  (∃ en₀', srcCall = .ok (res, en₀') ∧ EngineEqModToken en' en₀') ∧
    EvalTransferWF en' ∧ EngineStepFrame en en' ∧
    (RecordedModeOK en → RecordedModeOK en')

/-- Helper predicate for a true-poll cancellation postcondition on an internal `nbe.Engine` member. -/
def EngineTruePollPost {α : Type} (en en' : nbe.Engine) (res : core.result.Result α nbe.Fail) : Prop :=
  res = .Err () ∧ en'.aborted = false ∧ en'.budget.reached = some .Cancelled ∧
    (RecordedModeOK en → RecordedModeOK en') ∧
    EvalTransferWF en' ∧ EngineStepFrame en en'

/-- Helper predicate for a false-poll simulation postcondition on `check.Checker`. -/
def CheckerFalsePollPost {α : Type} (ck ck' : check.Checker) (res : α)
    (srcCall : Result (α × check.Checker)) : Prop :=
  (∃ ck₀', srcCall = .ok (res, ck₀') ∧ CheckerEqModToken ck' ck₀') ∧
    EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
    (RecordedModeOK ck.en → RecordedModeOK ck'.en)

def EngineEvalFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en₀ en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → EngineEqModToken en en₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), []) →
    AllFalsePolls used →
    EngineFalsePollPost en en' res (nbe.Engine.eval en₀ env1 e)

def EngineEvalTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), []) →
    HasTruePoll used → EngineTruePollPost en en' res

def EngineWhnfFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en₀ en' : nbe.Engine} {v : nbe.V} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → EngineEqModToken en en₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), []) →
    AllFalsePolls used →
    EngineFalsePollPost en en' res (nbe.Engine.whnf en₀ v)

def EngineWhnfTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), []) →
    HasTruePoll used → EngineTruePollPost en en' res

def EngineQuoteFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en₀ en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail},
    EvalTransferWF en → EngineEqModToken en en₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), []) →
    AllFalsePolls used →
    EngineFalsePollPost en en' res (nbe.Engine.quote en₀ v)

def EngineQuoteTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail},
    EvalTransferWF en → en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), []) →
    HasTruePoll used → EngineTruePollPost en en' res

def CheckerWhnfFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.whnf ck₀ e)

def CheckerInferFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.infer ck₀ e check1)

def CheckerDefeqFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {a b : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.defeq ck₀ a b)

def CheckerIsPropFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.is_prop ck₀ e)

/-- `Checker.infer_sort` calls `Engine.infer_term` then `level_of_sort` (independent of `Checker.infer`). -/
def CheckerInferSortFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.infer_sort ck₀ e check1)

def CheckerEnsureSortFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.ensure_sort ck₀ e)

def CheckerPiFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.pi ck₀ e)

def CheckerCertifyFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e w : U32}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.certify ck₀ e w)

def CheckerCheckedLocalFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {ty : U32} {binder : Option U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.checked_local ck₀ ty binder)

/-! #### 6.3 All four polling `check.Checker.telescope` instantiations

The four polling `Checker.telescope` bodies in the Twin inventory are:
1. `telescope01check_ctorclosure` (`L027_0`, `inductive.rs:1547`, `inductive.check_ctor.closure`);
2. `telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L025_0` (`inductive.rs:672`,
   `inductive.ctor_fields.closure_1`);
3. `telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L025_0` (`inductive.rs:1373`,
   `inductive.check_ctor_param_domains.closure`);
4. `telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L025_0` (`inductive.rs:1801`,
   `inductive.minor_premise.closure`). -/

/-- Polling telescope 1 (`inductive.rs:1547`, `check_ctor`): false-poll simulation. -/
def CheckerTelescopeCheckCtorFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {cl cl1 cl2 cl3 cl4 : inductive.check_ctor.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).entry used =
      .ok ((res, ck', cl1, cl2, cl3, cl4), []) →
    AllFalsePolls used →
    (∃ ck₀', check.Checker.telescope01check_ctorclosure ck₀ e cl =
      .ok (res, ck₀', cl1, cl2, cl3, cl4) ∧ CheckerEqModToken ck' ck₀') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en)

/-- Polling telescope 2 (`inductive.rs:672`, `ctor_fields` `closure_1`): false-poll simulation. -/
def CheckerTelescopeCtorFieldsFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {cl : inductive.ctor_fields.closure_1}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L025_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L025_0 ck e cl).entry used =
      .ok ((res, ck'), []) →
    AllFalsePolls used →
    CheckerFalsePollPost ck ck' res
      (check.Checker.telescope
        inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        ck₀ e cl)

/-- Polling telescope 3 (`inductive.rs:1373`, `check_ctor_param_domains`): false-poll simulation. -/
def CheckerTelescopeParamDomainsFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {cl : inductive.check_ctor_param_domains.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L025_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L025_0 ck e cl).entry used =
      .ok ((res, ck'), []) →
    AllFalsePolls used →
    CheckerFalsePollPost ck ck' res
      (check.Checker.telescope
        inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        ck₀ e cl)

/-- Polling telescope 4 (`inductive.rs:1801`, `minor_premise`): false-poll simulation. -/
def CheckerTelescopeMinorPremiseFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {opened : inductive.minor_premise.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L025_0 ck e opened).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L025_0 ck e opened).entry used =
      .ok ((res, ck'), []) →
    AllFalsePolls used →
    CheckerFalsePollPost ck ck' res
      (check.Checker.telescope
        inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        ck₀ e opened)

/-! ### 6b. Both-exit run-form physical frame specifications

Separate from `EngineStepFrame` and from the false-poll simulation: these run contracts preserve
`EngineTermsPhysOK` (name-blind) and `EngineNamesOK` / `ErrorPhysOK` (where held at entry) on
every returning run (whether polls answered `false` or `true`), supplying the physical invariants
(`TermsPhysOK`, `TermNamesIn`, `StoreTermsIn`, `LocalsIn`) needed to re-establish `RepPhysFailed` /
`IndFailCore` on a cancelled exit where no source equation exists. -/

def EngineEvalPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → EngineTermsPhysOK en → e.val < termLen en.t.scope →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), []) →
    EnginePhysRunPost rows en en'

def EngineWhnfPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → EngineTermsPhysOK en →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), []) →
    EnginePhysRunPost rows en en'

def EngineQuotePhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result U32 nbe.Fail},
    EvalTransferWF en → EngineTermsPhysOK en →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), []) →
    EnginePhysRunPost rows en en' ∧ (∀ out, res = .Ok out → out.val < termLen en'.t.scope)

def CheckerWhnfPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en → e.val < termLen ck.en.t.scope →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).entry used = .ok ((res, ck'), []) →
    CheckerPhysRunPost rows ck ck' res ∧
      (∀ out, res = .Ok out → out.val < termLen ck'.en.t.scope)

def CheckerInferPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en → e.val < termLen ck.en.t.scope →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).entry used = .ok ((res, ck'), []) →
    CheckerPhysRunPost rows ck ck' res ∧
      (∀ out, res = .Ok out → out.val < termLen ck'.en.t.scope)

def CheckerInferSortPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry used = .ok ((res, ck'), []) →
    CheckerPhysRunPost rows ck ck' res

def CheckerDefeqPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {a b : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en →
    a.val < termLen ck.en.t.scope → b.val < termLen ck.en.t.scope →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).entry used = .ok ((res, ck'), []) →
    CheckerPhysRunPost rows ck ck' res

def CheckerIsPropPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en → e.val < termLen ck.en.t.scope →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).entry used = .ok ((res, ck'), []) →
    CheckerPhysRunPost rows ck ck' res

def CheckerEnsureSortPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en → e.val < termLen ck.en.t.scope →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).entry used = .ok ((res, ck'), []) →
    CheckerPhysRunPost rows ck ck' res

def CheckerPiPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en → e.val < termLen ck.en.t.scope →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).entry used = .ok ((res, ck'), []) →
    CheckerPhysRunPost rows ck ck' res ∧
      (∀ w a b, res = .Ok (w, a, b) →
        w.val < termLen ck'.en.t.scope ∧
        a.val < termLen ck'.en.t.scope ∧
        b.val < termLen ck'.en.t.scope)

def CheckerCertifyPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e w : U32}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en →
    e.val < termLen ck.en.t.scope → w.val < termLen ck.en.t.scope →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).entry used = .ok ((res, ck'), []) →
    CheckerPhysRunPost rows ck ck' res

def CheckerCheckedLocalPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {ty : U32} {binder : Option U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en → ty.val < termLen ck.en.t.scope →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).entry used = .ok ((res, ck'), []) →
    CheckerPhysRunPost rows ck ck' res ∧
      (∀ out, res = .Ok out → out.val < termLen ck'.en.t.scope)

def CheckerTelescopeCheckCtorPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl cl1 cl2 cl3 cl4 : inductive.check_ctor.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en →
    e.val < termLen ck.en.t.scope → CheckCtorClosureTermsIn ck.en.t cl →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).entry used =
      .ok ((res, ck', cl1, cl2, cl3, cl4), []) →
    CheckerPhysRunPost rows ck ck' res ∧
      CheckCtorClosureTermsIn ck'.en.t cl1 ∧ CheckCtorClosureTermsIn ck'.en.t cl2 ∧
      CheckCtorClosureTermsIn ck'.en.t cl4 ∧
      (∀ values rest, res = .Ok (values, rest) →
        (∀ v ∈ values.val, v.val < termLen ck'.en.t.scope) ∧
        rest.val < termLen ck'.en.t.scope)

def CheckerTelescopeCtorFieldsPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.ctor_fields.closure_1}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en → e.val < termLen ck.en.t.scope →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L025_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L025_0 ck e cl).entry used =
      .ok ((res, ck'), []) →
    CheckerPhysRunPost rows ck ck' res ∧
      (∀ values rest, res = .Ok (values, rest) →
        (∀ v ∈ values.val, v.val < termLen ck'.en.t.scope) ∧
        rest.val < termLen ck'.en.t.scope)

def CheckerTelescopeParamDomainsPhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.check_ctor_param_domains.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en →
    e.val < termLen ck.en.t.scope →
    (∀ p ∈ cl.2.1.val, p.val < termLen ck.en.t.scope) →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L025_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L025_0 ck e cl).entry used =
      .ok ((res, ck'), []) →
    CheckerPhysRunPost rows ck ck' res ∧
      (∀ values rest, res = .Ok (values, rest) →
        (∀ v ∈ values.val, v.val < termLen ck'.en.t.scope) ∧
        rest.val < termLen ck'.en.t.scope)

def CheckerTelescopeMinorPremisePhysRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {opened : inductive.minor_premise.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EngineTermsPhysOK ck.en →
    e.val < termLen ck.en.t.scope →
    (∀ x ∈ opened.val, x.val < termLen ck.en.t.scope) →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L025_0 ck e opened).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L025_0 ck e opened).entry used =
      .ok ((res, ck'), []) →
    CheckerPhysRunPost rows ck ck' res ∧
      (∀ values rest, res = .Ok (values, rest) →
        (∀ v ∈ values.val, v.val < termLen ck'.en.t.scope) ∧
        rest.val < termLen ck'.en.t.scope)

/-! ### 7. Self-chaining run-form `EngineNamePred` specifications

Every specification below concludes `EngineNamesRunPost` (`EngineNamesBacking`, `EngineNamesPred`,
`StoreNamesPred`, `TermsPrefix`, `env`, `context`) on both exits, plus returned-expression bounds
and `TermNamesPred` on `.Ok`, so consecutive calls and the internal mutual-group induction chain
directly. -/

def EngineEvalNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail},
    EngineNamesBacking rows en → e.val < termLen en.t.scope →
    EngineNamesPred rows P en → StoreNamesPred en.t P en.s → TermNamesPred en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), []) →
    EngineNamesRunPost rows P en en'

def EngineWhnfNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result nbe.V nbe.Fail},
    EngineNamesBacking rows en →
    EngineNamesPred rows P en → StoreNamesPred en.t P en.s →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), []) →
    EngineNamesRunPost rows P en en'

def EngineQuoteNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail},
    EngineNamesBacking rows en →
    EngineNamesPred rows P en → StoreNamesPred en.t P en.s →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), []) →
    EngineNamesRunPost rows P en en' ∧
      (∀ out, res = .Ok out → out.val < termLen en'.t.scope ∧ TermNamesPred en'.t P out)

def CheckerWhnfNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).entry used = .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en ∧
      (∀ out, res = .Ok out → out.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P out)

def CheckerInferNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).entry used = .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en ∧
      (∀ out, res = .Ok out → out.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P out)

def CheckerInferSortNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry used = .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en

def CheckerDefeqNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {a b : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → a.val < termLen ck.en.t.scope → b.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s →
    TermNamesPred ck.en.t P a → TermNamesPred ck.en.t P b →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).entry used = .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en

def CheckerIsPropNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).entry used = .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en

def CheckerEnsureSortNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).entry used = .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en

/-- `Checker.pi` returns `(w, a, b)` = `(whnf Pi, domain, body)` (`check.rs:368-371`);
on `.Ok (w, a, b)`, all three expressions are in bounds and closed under `P`. -/
def CheckerPiNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).entry used = .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en ∧
      (∀ w a b, res = .Ok (w, a, b) →
        w.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P w ∧
        a.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P a ∧
        b.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P b)

def CheckerCertifyNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e w : U32}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope → w.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s →
    TermNamesPred ck.en.t P e → TermNamesPred ck.en.t P w →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).entry used = .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en

def CheckerCheckedLocalNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {ty : U32} {binder : Option U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → ty.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P ty →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).entry used = .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en ∧
      (∀ out, res = .Ok out → out.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P out)

/-- Names specification for row-T `check.Checker.local` (supplied by pairing
`CheckerLocalTransferSpec` with `EngineFrame.checker_local_terms_phys_frame`, since `push_local`
and `Terms::node(Free)` allocate no `Node::Const`). -/
def CheckerLocalNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {ty res : U32} {val binder : Option U32},
    EngineNamesBacking rows ck.en →
    ty.val < termLen ck.en.t.scope →
    (∀ v, val = some v → v.val < termLen ck.en.t.scope ∧ TermNamesPred ck.en.t P v) →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P ty →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.local ck ty val binder).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.local ck ty val binder).entry used = .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en ∧
      res.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P res

/-- Names specification for row-T `check.Checker.bind` (supplied by pairing
`CheckerBindTransferSpec` with `EngineFrame.checker_bind_frame`, since `abstract_range` /
`abstract_free` / `Terms::node(Lam/Pi)` introduce no new constant names). -/
def CheckerBindNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {vars : Slice U32} {body res : U32} {lambda : Bool},
    EngineNamesBacking rows ck.en →
    (∀ v ∈ vars.val, v.val < termLen ck.en.t.scope ∧ TermNamesPred ck.en.t P v) →
    body.val < termLen ck.en.t.scope → TermNamesPred ck.en.t P body →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.bind ck vars body lambda).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.bind ck vars body lambda).entry used = .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en ∧
      res.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P res

/-- Polling telescope 1 (`inductive.rs:1547`, `check_ctor`): self-chaining names specification
over captured `params`, `ctor.d.ty`, `opened`, `inds`, `rec_fields`, `shapes`, and the returned
`values`, `rest`, surviving `ck'.en.locals`, and updated closure vectors (`cl1`, `cl2`, `cl4`). -/
def CheckerTelescopeCheckCtorNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl cl1 cl2 cl3 cl4 : inductive.check_ctor.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en →
    e.val < termLen ck.en.t.scope → TermNamesPred ck.en.t P e →
    CheckCtorClosureTermsIn ck.en.t cl → CheckCtorClosureNamesPred ck.en.t P cl →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).entry used =
      .ok ((res, ck', cl1, cl2, cl3, cl4), []) →
    EngineNamesRunPost rows P ck.en ck'.en ∧
      CheckCtorClosureTermsIn ck'.en.t cl1 ∧ CheckCtorClosureNamesPred ck'.en.t P cl1 ∧
      CheckCtorClosureTermsIn ck'.en.t cl2 ∧ CheckCtorClosureNamesPred ck'.en.t P cl2 ∧
      CheckCtorClosureTermsIn ck'.en.t cl4 ∧ CheckCtorClosureNamesPred ck'.en.t P cl4 ∧
      (∀ values rest, res = .Ok (values, rest) →
        (∀ v ∈ values.val, v.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P v) ∧
        rest.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P rest)

/-- Polling telescope 2 (`inductive.rs:672`, `ctor_fields` `closure_1`): self-chaining names
specification, exporting bounds and `P`-closure on `values`, `rest`, and surviving locals. -/
def CheckerTelescopeCtorFieldsNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.ctor_fields.closure_1}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en →
    e.val < termLen ck.en.t.scope → TermNamesPred ck.en.t P e →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L025_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L025_0 ck e cl).entry used =
      .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en ∧
      (∀ values rest, res = .Ok (values, rest) →
        (∀ v ∈ values.val, v.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P v) ∧
        rest.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P rest)

/-- Polling telescope 3 (`inductive.rs:1373`, `check_ctor_param_domains`): self-chaining names
specification over captured `params` (`cl.2.1`), exporting bounds and `P`-closure on `values`,
`rest`, and surviving locals. -/
def CheckerTelescopeParamDomainsNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.check_ctor_param_domains.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en →
    e.val < termLen ck.en.t.scope → TermNamesPred ck.en.t P e →
    (∀ p ∈ cl.2.1.val, p.val < termLen ck.en.t.scope ∧ TermNamesPred ck.en.t P p) →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L025_0 ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L025_0 ck e cl).entry used =
      .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en ∧
      (∀ values rest, res = .Ok (values, rest) →
        (∀ v ∈ values.val, v.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P v) ∧
        rest.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P rest)

/-- Polling telescope 4 (`inductive.rs:1801`, `minor_premise`): self-chaining names specification
over captured `opened`, exporting bounds and `P`-closure on `values`, `rest`, and surviving locals. -/
def CheckerTelescopeMinorPremiseNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {opened : inductive.minor_premise.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en →
    e.val < termLen ck.en.t.scope → TermNamesPred ck.en.t P e →
    (∀ x ∈ opened.val, x.val < termLen ck.en.t.scope ∧ TermNamesPred ck.en.t P x) →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L025_0 ck e opened).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L025_0 ck e opened).entry used =
      .ok ((res, ck'), []) →
    EngineNamesRunPost rows P ck.en ck'.en ∧
      (∀ values rest, res = .Ok (values, rest) →
        (∀ v ∈ values.val, v.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P v) ∧
        rest.val < termLen ck'.en.t.scope ∧ TermNamesPred ck'.en.t P rest)

end Layered.Stateful.EvalPollSim
