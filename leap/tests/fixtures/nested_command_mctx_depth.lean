import Lean

open Lean Elab Command Meta Tactic

structure SvgFrame where
  xmin : Float
  ymin : Float
  width : Nat
  height : Nat
  deriving ToJson, FromJson

inductive SvgPoint (f : SvgFrame) where
  | px (i j : Int)
  | abs (x y : Float)
  deriving Inhabited, ToJson, FromJson

inductive SvgShape (f : SvgFrame) where
  | line (src trg : SvgPoint f)
  | circle (center : SvgPoint f) (radius : Nat)
  | polyline (points : Array (SvgPoint f))
  | path (d : String)
  | rect (corner : SvgPoint f) (w h : Nat)
  deriving ToJson, FromJson

elab "nested_cmd_at_depth" : tactic => do
  withNewMCtxDepth do
    let _ ← isDefEq (mkConst ``Nat) (mkConst ``Nat)
    let stx ← `(command| theorem nestedDepthHelper : True := trivial)
    liftCommandElabM <| elabCommand stx
  let ok ← isDefEq (mkConst ``Nat) (mkConst ``Nat)
  unless ok do throwError "expected Nat =?= Nat after nested command"
  let d := (← getMCtx).depth
  unless d == 0 do throwError "unexpected mctx depth {d} after withNewMCtxDepth"

set_option Elab.async false
theorem afterNestedCmdAtDepth : True := by
  nested_cmd_at_depth
  trivial
