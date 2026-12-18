import Layered.Stateful.EvalPollSimArbSlice0
import Layered.Stateful.EvalPollSimArbSlice1
import Layered.Stateful.EvalPollSimArbSlice2
import Layered.Stateful.EvalPollSimArbSlice3

/-! M6 step 4(a): the `TEUCFrame` of the evaluator's mutual group in every native mode. The recorded-mode induction
`l014_rec_uncond` covers runs with `HasRecMode`; this file states the same frame without the mode clauses, for the
true-poll refusals (step 4(b)) and the physical runs of M4's arbitrary-mode checks. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.WF Layered.Stateful.EvalPollSim.L014
open Layered.Stateful.EvalPollSim.RecL014
open Lean Meta Elab Tactic

namespace Layered.Stateful.EvalPollSim.ArbL014

-- Assemble the dependent dispatch over the 150 generated member types.
private theorem l014_teuc_knot_step (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (hst : StaticTransferWF t₀ env₀) :
    ∀ i x, MBodySpec (L014TEUCSpec own t₀ env₀ ctx₀) (L014TEUCSpec own t₀ env₀ ctx₀ i x) (members i x) := by
  l014_step_family Layered.Stateful.EvalPollSim.ArbL014.Teuc [own, t₀, env₀, ctx₀, hst]

-- Elaborate the returning-run induction against the full member table.
/-- M6 step 4(a): every member of `L014_0` keeps its `TEUCFrame` on any legal cursor in every native mode, through
on-demand workers, the `Whnf`, `Infer` and `DefEq` queries and pending verdict requests. -/
theorem l014_teuc_uncond (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (hst : StaticTransferWF t₀ env₀)
    (i : Fin 150) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature)
    (run : (Body.mutual members i x).eval (Body.mutual members i x).entry q = Result.ok (w, rest)) :
    L014TEUCSpec own t₀ env₀ ctx₀ i x q w rest :=
  Body.mutual_spec (spec := L014TEUCSpec own t₀ env₀ ctx₀) members
    (l014_teuc_knot_step own t₀ env₀ ctx₀ hst) i x q w rest run

end Layered.Stateful.EvalPollSim.ArbL014
