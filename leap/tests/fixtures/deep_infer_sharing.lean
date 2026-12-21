import Lean.Meta.Tactic.Grind.Main

open Lean Meta MonadRecDepth

axiom select (α : Type) (a : α) : α
noncomputable def wrap (n : Nat) := select Nat n
axiom proofA (n : Nat) : True
axiom proofB (n : Nat) : True

def chain (seed steps : Nat) : Expr := Id.run do
  let mut e := mkNatLit seed
  for _ in [:steps] do
    e := mkApp2 (mkConst ``select) (mkConst ``Nat) e
  return e

-- Only a cache hit fits in the remaining recursion frame.
def cached (e : Expr) : MetaM Bool := do
  tryCatchRuntimeEx (do
    discard <| withRecDepth ((← getMaxRecDepth) - 1) <| inferType e
    pure true) (fun ex => if ex.isMaxRecDepth then pure false else throw ex)

-- The wrapper can cross the depth boundary even when its argument has not.
run_meta do
  for steps in [250, 251, 400] do
    for first in [true, false] do
      let arg := chain (if first then 1 else 2) steps
      let e := mkApp2 (mkConst ``select) (mkConst ``Nat) arg
      let r ← whnf (mkApp (mkConst ``wrap) arg)
      guard ((← Expr.equalBudgeted e r 64) == .true)
      discard <| inferType (if first then e else r)
      guard (← cached (if first then r else e))

-- Recursive inference under binders and projections warms the same cache.
run_meta do
  let nat := mkConst ``Nat
  let a := chain 3 400
  discard <| inferType (mkLambda `x .default nat a)
  guard (← cached a)
  let b := chain 4 400
  discard <| inferType (mkLet `x nat (mkNatLit 0) b)
  guard (← cached b)
  let p := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat a b
  discard <| inferType (mkProj ``Prod 0 p)
  guard (← cached p)

-- Disabling the cache bypasses a warm entry without discarding it.
run_meta do
  for e in [chain 5 1, chain 6 400] do
    discard <| inferType e
    guard (← cached e)
    withReader (fun (c : Meta.Context) => { c with cacheInferType := false }) do
      guard !(← cached e)
    guard (← cached e)

-- Proof irrelevance and grind both infer the proof's type.
run_meta do
  let params ← Grind.mkOnlyParams {}
  for enabled in [true, false] do
    for steps in [1, 400] do
      let arg := chain (if enabled then 7 else 8) steps
      let p := mkApp (mkConst ``proofA) arg
      let q := mkApp (mkConst ``proofB) (chain (if enabled then 9 else 10) steps)
      withReader (fun (c : Meta.Context) => { c with cacheInferType := enabled }) do
        guard (← isDefEq p (mkApp (mkConst ``proofB) arg))
        discard <| Grind.GrindM.run (Grind.markNestedSubsingletons q) params
      guard ((← cached p) == enabled)
      guard ((← cached q) == enabled)
