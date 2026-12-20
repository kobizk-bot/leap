module

public import LeapRefinement.Transfer.Twin.NbeViewImpl

/-! Transfer of the packed-node view at the `nbe.View::view_node` closure. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

namespace Leap.Host.Transfer

/-- A returning twin run of `PackedNode::decode_view` at the `nbe.View::view_node` closure is the source's view of
the packed node at that closure: the eleven `NodeView` arms, with Let and Proj dispatching to the closure. -/
theorem scope_backend.PackedNode.decode_view.i3346519130_src {own : Option InputId} {self : nbe.View}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hw : ArenaWF self.t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i3346519130.LeapRefinement.Host.Twin.Bodies.L004_4
        p self).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i3346519130.LeapRefinement.Host.Twin.Bodies.L004_4
        p self).entry q = ok (r, rest)) :
    scope_backend.PackedNode.decode_view
      nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322 p self = ok r := by
  unfold scope_backend.PackedNode.decode_view
  obtain ⟨pa, pb, pu, kind, flags, rng⟩ := p
  simp only [Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i3346519130.LeapRefinement.Host.Twin.Bodies.L004_4]
    at h
  cases kind <;> dsimp only at h ⊢
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
    have hc' : nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once self pb = ok a :=
      Leap.Host.Transfer.nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hw hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  · obtain ⟨a, mid, hc, h⟩ := body_bind_ok h
    have hc' : nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once self pb = ok a :=
      Leap.Host.Transfer.nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
        (c := self) hw hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  · exact (body_lift_ok h).1
  · exact (body_lift_ok h).1

end Leap.Host.Transfer
