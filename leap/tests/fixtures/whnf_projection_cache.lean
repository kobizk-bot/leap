import Lean.Meta.WHNF

open Lean Meta MonadRecDepth

def flags : Nat → Bool × Bool
  | 0 => (true, false)
  | n+1 => flags n

def wrapped (n : Nat) := flags n

-- Only the outer reduction and the projection target fit on the second call.
run_meta do
  let p := mkApp (mkConst ``flags) (mkNatLit 8)
  guard ((← whnf (.proj ``Prod 0 p)).isConstOf ``Bool.true)
  let b ← withRecDepth ((← getMaxRecDepth) - 2) <| whnf (.proj ``Prod 1 p)
  guard (b.isConstOf ``Bool.false)

-- A tail call reached by unfolding the wrapper can also be requested directly.
run_meta do
  let n := mkNatLit 7
  let a ← whnf (mkApp (mkConst ``wrapped) n)
  let b ← withRecDepth ((← getMaxRecDepth) - 1) <| whnf (mkApp (mkConst ``flags) n)
  guard (a == b)

-- A projection under a substitution shares its target with a direct projection.
run_meta do
  let pair (n : Expr) := mkApp (mkConst ``flags) n
  let f := mkLambda `n .default (mkConst ``Nat) (.proj ``Prod 0 (pair (.bvar 0)))
  guard ((← whnf (mkApp f (mkNatLit 10))).isConstOf ``Bool.true)
  let b ← withRecDepth ((← getMaxRecDepth) - 2) <| whnf (.proj ``Prod 1 (pair (mkNatLit 10)))
  guard (b.isConstOf ``Bool.false)

-- An assignment can change the value reached through a local definition.
run_meta do
  let n ← mkFreshExprMVar (mkConst ``Nat)
  let body := mkApp (mkConst ``flags) n
  withLetDecl `p (← inferType body) body fun p => do
    let e := mkProj ``Prod 0 p
    guard ((← whnf e) == e)
    n.mvarId!.assign (mkNatLit 4)
    guard ((← whnf e).isConstOf ``Bool.true)

-- A depth-limited attempt must not retain an incomplete result.
run_meta do
  let n := mkNatLit 12
  let call := mkApp (mkConst ``flags) n
  let fail ← tryCatchRuntimeEx (do
    discard <| withRecDepth ((← getMaxRecDepth) - 5) <| whnf (mkApp (mkConst ``wrapped) n)
    pure false) (fun ex => pure ex.isMaxRecDepth)
  guard fail
  guard ((← whnf (.proj ``Prod 0 call)).isConstOf ``Bool.true)

-- Even a constructor target needs its own recursion frame. A failure there
-- must not reduce the field or record a let unfolding.
run_meta do
  let nat := mkConst ``Nat
  withLetDecl `x nat (mkNatLit 0) fun x => withTrackingZetaDelta do
    let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat x x
    let field := mkProj ``Prod 0 pair
    let fail ← tryCatchRuntimeEx (do
      discard <| withRecDepth ((← getMaxRecDepth) - 1) <| whnf field
      pure false) (fun ex => pure ex.isMaxRecDepth)
    unless fail do throwError "expected the target to require a recursion frame"
    if (← getZetaDeltaFVarIds).contains x.fvarId! then throwError "reduced a field after hitting the recursion limit"
    discard <| whnf field
    unless (← getZetaDeltaFVarIds).contains x.fvarId! do throwError "retry did not reduce the field"

-- A hit at default transparency cannot authorize more restrictive reductions.
run_meta do
  let field := mkProj ``Prod 0 (mkApp (mkConst ``flags) (mkNatLit 6))
  guard ((← whnf field).isConstOf ``Bool.true)
  for proj in [ProjReductionKind.no, .yes, .yesWithDeltaI] do
    guard ((← withConfig (fun c => { c with proj }) (whnf field)) == field)
  guard ((← withReducible (whnf field)) == field)
  guard ((← withCanUnfoldPred (fun _ _ => pure false) (whnf field)) == field)
