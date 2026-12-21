import Lean.Meta.InferType

open Lean Meta MonadRecDepth

axiom select (α : Type) (a : α) : α
noncomputable def wrap (n : Nat) := select Nat n

def chain (seed : Nat) : Expr := Id.run do
  let mut e := mkNatLit seed
  for _ in [:400] do
    e := mkApp2 (mkConst ``select) (mkConst ``Nat) e
  return e

-- Only a cache hit fits in the remaining recursion frame.
def checkCached (e : Expr) : MetaM Unit := do
  let ty ← withRecDepth ((← getMaxRecDepth) - 1) <| inferType e
  guard (ty.isConstOf ``Nat)

-- Unfolding substitutes the original argument below a new application.
-- Both orders of inference must see the sharing in the budgeted cache.
run_meta do
  for first in [true, false] do
    let arg := chain (if first then 1 else 2)
    let e := mkApp2 (mkConst ``select) (mkConst ``Nat) arg
    let r ← whnf (mkApp (mkConst ``wrap) arg)
    guard (e.equal r)
    discard <| inferType (if first then e else r)
    checkCached (if first then r else e)

-- Recursive inference under binders and projections warms the same cache.
run_meta do
  let nat := mkConst ``Nat
  let a := chain 3
  discard <| inferType (mkLambda `x .default nat a)
  checkCached a
  let b := chain 4
  discard <| inferType (mkLet `x nat (mkNatLit 0) b)
  checkCached b
  let p := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat a b
  discard <| inferType (mkProj ``Prod 0 p)
  let ty ← withRecDepth ((← getMaxRecDepth) - 1) <| inferType p
  guard (ty.isAppOf ``Prod)

-- Disabling the cache bypasses a warm entry without discarding it.
run_meta do
  for e in [mkApp2 (mkConst ``select) (mkConst ``Nat) (mkNatLit 5), chain 6] do
    discard <| inferType e
    checkCached e
    let failed ← tryCatchRuntimeEx (do
      withReader (fun (c : Meta.Context) => { c with cacheInferType := false }) do
        checkCached e
      pure false) (fun ex => if ex.isMaxRecDepth then pure true else throw ex)
    guard failed
    checkCached e
