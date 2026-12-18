import Layered.Stateful.EvalPollSimRecSlice0
import Layered.Stateful.EvalPollSimRecSlice1
import Layered.Stateful.EvalPollSimRecSlice2
import Layered.Stateful.EvalPollSimRecSlice3

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.WF Layered.Stateful.EvalPollSim.L014
open Layered.Stateful.EvalPollSim.Rec

namespace Layered.Stateful.EvalPollSim.RecL014

theorem l014_rec_knot_step (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (hst : StaticTransferWF t₀ env₀) :
    ∀ i x, MBodySpec (L014RecSpec own t₀ env₀ ctx₀) (L014RecSpec own t₀ env₀ ctx₀ i x) (members i x) := by
  l014_step_family Layered.Stateful.EvalPollSim.RecL014.Rec [own, t₀, env₀, ctx₀, hst]

/-- Unconditional TEUCFrame and HasRecMode for all 150 members of L014_0 on any legal cursor. -/
theorem l014_rec_uncond (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (hst : StaticTransferWF t₀ env₀)
    (i : Fin 150) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature)
    (run : (Body.mutual members i x).eval (Body.mutual members i x).entry q = Result.ok (w, rest)) :
    L014RecSpec own t₀ env₀ ctx₀ i x q w rest :=
  Body.mutual_spec (spec := L014RecSpec own t₀ env₀ ctx₀) members
    (l014_rec_knot_step own t₀ env₀ ctx₀ hst) i x q w rest run

end Layered.Stateful.EvalPollSim.RecL014
