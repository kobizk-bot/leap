import Layered.Stateful.EvalPollSimSlice0
import Layered.Stateful.EvalPollSimSlice1
import Layered.Stateful.EvalPollSimSlice2
import Layered.Stateful.EvalPollSimSlice3

/-!
# `L014_0` Mutual False-Poll Simulation Assembly (`EvalPollSimMutual`)

Assembles all 150 named member proofs into `Body.mutual_spec`, proving the
false-poll simulation and `TEUCFrame` preservation for every member of the 150-function evaluator
mutual group, and specializes to the entry points consumed by `Checker` and `Engine` wrappers.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.Pure Layered.Stateful.EvalPollSim.WF
open Layered.Stateful.EvalPollSim.Mutual Layered.Stateful.EvalPollSim.L014

namespace Layered.Stateful.EvalPollSim.L014

theorem l014_knot_step (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (tok₀ : limits.CancelToken) (hst : StaticTransferWF t₀ env₀) :
    ∀ i x, MBodySpec (L014Spec own t₀ env₀ ctx₀ tok₀) (L014Spec own t₀ env₀ ctx₀ tok₀ i x) (members i x) := by
  l014_step_family Layered.Stateful.EvalPollSim.L014.Step [own, t₀, env₀, ctx₀, tok₀, hst]

/-- **Full 150-member `L014_0` false-poll simulation & `TEUCFrame` theorem**:
any returning run of any member `i : Fin 150` on a legal cursor whose consumed prefix has
all-false `cancelPoll` replies simulates the sealed source call modulo the cancellation token
and preserves `TEUCFrame`. -/
theorem l014_false_poll_sim (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (tok₀ : limits.CancelToken) (hst : StaticTransferWF t₀ env₀)
    (i : Fin 150) (x : In i) (q rest : Cursor pureSignature) (w : Out i)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (hteuc : L014InTEUC t₀ env₀ ctx₀ i x)
    (run : (Body.mutual members i x).eval (Body.mutual members i x).entry q = Result.ok (w, rest)) :
    L014OutPost t₀ env₀ ctx₀ tok₀ i x w :=
  (Body.mutual_spec (spec := L014Spec own t₀ env₀ ctx₀ tok₀) members
    (l014_knot_step own t₀ env₀ ctx₀ tok₀ hst) i x q w rest run).2 hleg hfalse hteuc

end Layered.Stateful.EvalPollSim.L014
