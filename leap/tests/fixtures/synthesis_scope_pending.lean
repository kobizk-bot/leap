module
public meta import Lean.Elab.ElabRules
public section

open Lean Elab

/-! Lean's synthesis scope hides pending constraints made before it, including across native metavariable-context operations. -/

elab "synthesis_scope_pending" : term => do
  let α ← Meta.mkFreshTypeMVar
  let cls := mkApp2 (mkConst ``OfNat [Level.zero]) α (mkRawNatLit 0)
  let inst ← Meta.mkFreshExprMVar cls MetavarKind.synthetic
  Term.registerSyntheticMVarWithCurrRef inst.mvarId! (.typeClass none)
  let outer ← getMCtx
  let _ ← Term.withSynthesize do
    if !(← get).pendingMVars.isEmpty then
      throwError "outer pending work entered the synthesis scope"
    let _ ← Meta.mkFreshExprMVar (mkConst ``Nat)
    setMCtx outer
    let _ ← Meta.synthInstance (← Term.elabTerm (← `(Inhabited Nat)) none)
    let _ ← Term.elabTerm (← `((0 : Nat))) none
  unless (← Meta.isDefEq α (mkConst ``Int)) do
    throwError "the outer class goal was synthesized inside the scope"
  return ← Term.elabTerm (← `((0 : Int))) none

def scopedNumeral : Int := synthesis_scope_pending

class DefaultPick (α : Type) where
  value : α

@[default_instance] instance : DefaultPick Nat where
  value := 7

def pickDefault [DefaultPick α] : α := DefaultPick.value

elab "pickDefaultNow%" : term => do
  let e ← Term.elabTerm (← `(pickDefault)) none
  Term.synthesizeSyntheticMVarsUsingDefault
  unless (← instantiateMVars (← Meta.inferType e)).isConstOf ``Nat do
    throwError "default instance did not determine the result type"
  instantiateMVars e

elab "pickDefaultScoped%" : term => do
  let e ← Term.withSynthesize (postpone := .yes) <| Term.elabTerm (← `(pickDefault)) none
  unless (← instantiateMVars (← Meta.inferType e)).isConstOf ``Nat do
    throwError "default instance did not determine the result type within withSynthesize"
  instantiateMVars e

example : pickDefaultNow% = 7 := rfl
example : pickDefaultScoped% = 7 := rfl
