module
public meta import Lean.Elab.Command
open Lean Meta Elab Command

/-! Terms Lean code holds across a restore of the metavariable context mean what their metavariables name then: after
the restore retires the names and undoes their assignments, after the names are declared again with other types, for
universe metavariables and for native terms inside Lean's. -/

meta def heldExpressionMVars : MetaM Unit := do
  let stable := mkApp2 (mkConst ``Nat.add) (mkNatLit 2) (mkNatLit 3)
  guard (← isDefEq stable (mkNatLit 5))
  let ngen ← getNGen
  let s ← saveState
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let held := mkApp2 (mkConst ``Nat.add) m m
  guard (← isDefEq (← inferType held) (mkConst ``Nat))
  guard (← isDefEq (← inferType m) (mkConst ``Nat))
  guard (← isDefEq m (mkNatLit 1))
  guard ((← instantiateMVars held) == mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 1))
  s.restore
  guard ((← instantiateMVars held) == held)
  guard (← isDefEq stable (mkNatLit 5))
  setNGen ngen
  let m' ← mkFreshExprMVar (mkConst ``Bool)
  guard (m' == m)
  guard (← isDefEq (← inferType m) (mkConst ``Bool))
  guard (← isDefEq m (mkConst ``true))
  guard ((← instantiateMVars held) == mkApp2 (mkConst ``Nat.add) (mkConst ``true) (mkConst ``true))

meta def heldUniverseMVars : MetaM Unit := do
  let ngen ← getNGen
  let s ← saveState
  let u ← mkFreshLevelMVar
  let held := mkSort u
  guard (← isDefEq held (mkSort (.succ .zero)))
  guard ((← instantiateMVars held) == mkSort (.succ .zero))
  s.restore
  guard ((← instantiateMVars held) == held)
  setNGen ngen
  let u' ← mkFreshLevelMVar
  guard (u' == u)
  guard (← isDefEq held (mkSort .zero))
  guard ((← instantiateMVars held) == mkSort .zero)

meta def heldNativeTerms : MetaM Unit := do
  let list (α : Expr) := mkApp (mkConst ``List [.zero]) α
  let ngen ← getNGen
  let s ← saveState
  let α ← mkFreshTypeMVar
  let x ← mkFreshExprMVar α
  let held := list (← inferType x)
  guard (← isDefEq held (list (mkConst ``Nat)))
  s.restore
  setNGen ngen
  let α' ← mkFreshTypeMVar
  guard (α' == α)
  guard (← isDefEq held (list (mkConst ``Bool)))
  guard ((← instantiateMVars held) == list (mkConst ``Bool))

elab "held_terms_follow_restores" : command => liftTermElabM do
  heldExpressionMVars
  heldUniverseMVars
  heldNativeTerms

held_terms_follow_restores
