import Layered.Nbe.Physical.RegionBodies
import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.PureRun

/-! # Entry and return of the two walks in the pure host program -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

namespace Layered.Nbe.Physical

private noncomputable abbrev WalkOracle :=
  ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
    Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)

variable {W : World} {cl : PureClosures} {own : Option InputId} {cc : WalkOracle}

private noncomputable abbrev whnf_walk_innerMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_inner.member

theorem whnf_walk_inner_stepP
    (each : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
      atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_inner_loop0.index) q (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkInnerSpec W (fun a1 a2 a3 a4 a5 =>
      atCursor (fun x => (whnf_walk_innerMember x).evalWith cc (whnf_walk_innerMember x).entry) q (a1, a2, a3, a4, a5)) := by
  intro q legal G Δ en v scan trail slot hd sp a result inv hit neutral read below allows steps run
  obtain ⟨rest, call⟩ := of_atCursor run
  dsimp only [whnf_walk_innerMember] at call
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_inner.member.eq_body] at call
  dsimp only at call
  exact each q legal (owned := false) (start := en) (initial := G) (.refl inv : EnginePost W G Δ en en G)
    hit neutral read below allows (ReadsVal.isSome read) steps (atCursor_of (MBody.evalWith_call_ok call))

namespace PureTrial

private noncomputable abbrev conv_innerMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_inner.member

theorem conv_inner_stepP
    (each : ∀ q, AllReplies (LegalReply cl own) q →
      ConvLoop0Spec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
      atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_inner_loop0.index) q (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvInnerSpec W (fun a1 a2 a3 a4 a5 a6 =>
      atCursor (fun x => (conv_innerMember x).evalWith cc (conv_innerMember x).entry) q (a1, a2, a3, a4, a5, a6)) := by
  intro q legal G Δ en x y eager visited a b result inv left right lo hi useX useY seen run
  obtain ⟨rest, call⟩ := of_atCursor run
  dsimp only [conv_innerMember] at call
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_inner.member.eq_body] at call
  dsimp only at call
  exact each q legal (owned := false) (unfolded := false) (start := en) (initial := G) (.refl inv : EnginePost W G Δ en en G)
    left right lo hi useX useY seen (atCursor_of (MBody.evalWith_call_ok call))

private noncomputable abbrev convMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.member

theorem conv_fn_stepP
    (each : ∀ q, AllReplies (LegalReply cl own) q →
      ConvInnerSpec W (fun a1 a2 a3 a4 a5 a6 =>
      atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_inner.index) q (a1, a2, a3, a4, a5, a6))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun a1 a2 a3 =>
      atCursor (fun x => (convMember x).evalWith cc (convMember x).entry) q (a1, a2, a3)) := by
  intro q legal G Δ en out x y a b result inv left right lo hi useX useY run
  obtain ⟨rest, call⟩ := of_atCursor run
  dsimp only [convMember] at call
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.member.eq_body] at call
  obtain ⟨init, first, call⟩ := bind_lift_ok call
  obtain ⟨other, second, call⟩ := bind_lift_ok call
  obtain ⟨ans, mid, inner, call⟩ := bind_call_ok call
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok call
  apply Region.conv (inner := (fun a1 a2 a3 a4 a5 a6 =>
      atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_inner.index) q (a1, a2, a3, a4, a5, a6)))
    (each q legal) inv left right lo hi useX useY
  unfold nbe.Engine.conv_open
  rw [first, bind_ok, second, bind_ok]
  have eq : atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_inner.index) q
      (en, x, y, other, false, init) = ok ans := atCursor_of inner
  dsimp only
  erw [eq, bind_ok]
  exact finish

end PureTrial

private noncomputable abbrev whnf_walkMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk.member

theorem whnf_walk_stepP
    (each : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkInnerSpec W (fun a1 a2 a3 a4 a5 =>
      atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_inner.index) q (a1, a2, a3, a4, a5))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkSpec W (fun a1 a2 a3 =>
      atCursor (fun x => (whnf_walkMember x).evalWith cc (whnf_walkMember x).entry) q (a1, a2, a3)) := by
  intro q legal G Δ en out v scan slot hd sp a result inv hit neutral read below allows run
  obtain ⟨rest, call⟩ := of_atCursor run
  dsimp only [whnf_walkMember] at call
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk.member.eq_body] at call
  obtain ⟨init, first, call⟩ := bind_lift_ok call
  obtain ⟨other, second, call⟩ := bind_lift_ok call
  obtain ⟨ans, mid, inner, call⟩ := bind_call_ok call
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok call
  apply Region.whnf_walk (inner := (fun a1 a2 a3 a4 a5 =>
      atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_inner.index) q (a1, a2, a3, a4, a5)))
    (each q legal) inv hit neutral read below allows
  unfold nbe.Engine.whnf_walk_open
  rw [first, bind_ok, second, bind_ok]
  have eq : atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk_inner.index) q
      (en, v, scan, false, other) = ok ans := atCursor_of inner
  dsimp only
  erw [eq, bind_ok]
  exact finish

end Layered.Nbe.Physical
