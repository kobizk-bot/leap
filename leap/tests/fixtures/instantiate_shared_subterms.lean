import Lean.Elab.ElabRules

/-! `instantiateMVars` visits a shared subterm once wherever it occurs: `sᵢ₊₁ := sᵢ (fun x => sᵢ)`, Lean-made over a
metavariable Lean code assigned, has each `sᵢ` at every binder depth below it, which a traversal that visits a subterm
once per depth goes through quadratically often. -/

open Lean Meta Elab Term

elab "deepShared%" : term => do
  let n := 6000
  let m ← mkFreshExprMVar (some (mkConst ``Nat))
  m.mvarId!.assign (mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 1))
  let mut s := mkMVar m.mvarId!
  for _ in [0:n] do
    s := mkApp2 (mkConst ``Prod.fst [0, 0]) s (mkLambda `x .default (mkConst ``Nat) s)
  let start ← IO.monoMsNow
  let e ← instantiateMVars (mkApp2 (mkConst ``id [1]) (mkConst ``Nat) s)
  let elapsed := (← IO.monoMsNow) - start
  if elapsed > 2000 then throwError "instantiateMVars took {elapsed} ms"
  if e.hasMVar then throwError "metavariables left in the instantiation"
  return mkNatLit 0

def deepSharedValue : Nat := deepShared%
