import Lean.Elab.Tactic.Simp
import Lean.Elab.Command

open Lean Meta Elab Tactic

namespace KeptAssignments

def tag {α : Type} (x : α) (_y : Nat) : α := x
theorem tag_eq {α : Type} (x : α) (y : Nat) (_h : y = 0) : tag x y = x := rfl

-- Assignments and declarations are independent maps. Updating only a declaration
-- cannot change which terms the metavariables denote.
def checkValue (x : Expr) (u : Level) : MetaM Unit := do
  let a ← instantiateMVars x
  let b ← instantiateLevelMVars u
  let eqX ← isDefEq x (mkNatLit 17)
  let eqU ← isLevelDefEq u .zero
  unless a == mkNatLit 2 && b == .succ .zero && !eqX && !eqU do
    throwError "bad value expr {a}, level {b}, expr reassign {eqX}, level reassign {eqU}"

def redeclare (x : Expr) (u : Level) (changeDepth : Bool) : MetaM Unit := do
  let m ← getMCtx
  let id := x.mvarId!
  let uid := u.mvarId!
  let some decl := m.decls.find? id | throwError "absent goal"
  let some ldecl := m.lDecls.find? uid | throwError "absent level"
  if changeDepth then
    setMCtx { m with lDecls := m.lDecls.insert uid { ldecl with depth := ldecl.depth + 1 } }
  else
    setMCtx { m with decls := m.decls.erase id, lDecls := m.lDecls.erase uid }
    let tmp ← mkFreshExprMVar (some (mkConst ``Nat))
    unless ← isDefEq tmp (mkNatLit 7) do throwError "cannot assign new variable"
    let current ← getMCtx
    setMCtx { current with decls := current.decls.insert id decl, lDecls := current.lDecls.insert uid ldecl }
  let tmp ← mkFreshExprMVar (some (mkConst ``Nat))
  unless ← isDefEq tmp (mkNatLit 9) do throwError "cannot assign new variable"
  checkValue x u

elab "check_redeclare " mode:str : tactic => withMainContext do
  let marker ← mkFreshExprMVar (some (mkConst ``Nat))
  let u ← mkFreshLevelMVar
  marker.mvarId!.assign (mkNatLit 2)
  assignLevelMVar u.mvarId! (.succ .zero)
  let _ ← isDefEq marker (mkNatLit 2)
  if mode.getString == "direct" then
    redeclare marker u false
  else
    let disch : Simp.Discharge := fun _ => do
      redeclare marker u (mode.getString == "depth")
      return some (← mkEqRefl (mkNatLit 0))
    let thms ← ({} : SimpTheorems).addConst ``tag_eq (post := false)
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (result?, _) ← simpGoal (← getMainGoal) ctx (discharge? := some disch)
    match result? with
    | none => replaceMainGoal []
    | some (_, g) => replaceMainGoal [g]
    checkValue marker u

theorem direct : True := by check_redeclare "direct"; trivial
theorem callback (a : Nat) : tag a 0 = a := by check_redeclare "callback"; rfl
theorem depth (a : Nat) : tag a 0 = a := by check_redeclare "depth"; rfl

-- A disjoint set of fresh names need not come from a detached MetaM run.
private def checkErased (intervene : MetaM Unit) : MetaM Unit := do
  let m ← mkFreshExprMVar (some (mkConst ``Nat))
  let u ← mkFreshLevelMVar
  let tmp ← mkFreshExprMVar (some (mkConst ``Nat))
  unless ← isDefEq tmp (mkNatLit 2) do throwError "cannot assign temporary"
  let ctx ← getMCtx
  intervene
  setMCtx { ctx with decls := {}, eAssignment := {}, dAssignment := {}, lDecls := {}, lAssignment := {} }
  let fresh ← mkFreshExprMVar (some (mkConst ``Nat))
  unless ← isDefEq fresh (mkNatLit 8) do throwError "cannot assign fresh"
  let exprErr ← try let _ ← isDefEq m (mkNatLit 11); pure false catch _ => pure true
  let lvlErr ← try let _ ← isLevelDefEq u (Level.succ Level.zero); pure false catch _ => pure true
  unless exprErr && lvlErr do throwError "erased declarations remained visible: {exprErr}, {lvlErr}"
  setMCtx ctx

run_meta checkErased (pure ())

run_meta checkErased do
  setMCtx {}
  unless ← isDefEq (mkNatLit 0) (mkConst ``Nat.zero) do throwError "cannot enter empty state"

run_meta checkErased do
  let other ← mkFreshExprMVar (some (mkConst ``Nat))
  unless ← isDefEq other (mkNatLit 1) do throwError "cannot enter newer state"

run_meta checkErased do
  setMCtx {}
  for i in [:5] do
    let detached ← mkFreshExprMVar (some (mkConst ``Nat))
    unless ← isDefEq detached (mkNatLit i) do throwError "cannot assign detached variable"

-- An assignment can arrive at the native boundary before either declaration.
-- Put a delayed assignment and its pending value in separate snapshots.
private def checkAssignmentMaps : MetaM Unit := withLocalDeclD `y (mkConst ``Nat) fun y => do
  let base ← getMCtx
  let d : MVarId := ⟨← mkFreshId⟩
  let p : MVarId := ⟨← mkFreshId⟩
  let x : MVarId := ⟨← mkFreshId⟩
  let u : LMVarId := ⟨← mkFreshId⟩
  let tmp ← mkFreshExprMVar (some (mkConst ``Nat))
  assignDelayedMVar d #[y] p
  let app := mkApp (mkMVar d) (mkNatLit 17)
  unless ← isDefEq tmp (mkNatLit 2) do throwError "could not assign unrelated variable"
  let held ← getMCtx
  x.assign (mkNatLit 23)
  p.assign (mkMVar x)
  assignLevelMVar u (.succ .zero)
  let marker ← mkFreshExprMVar (some (mkConst ``Nat))
  unless ← isDefEq marker (mkNatLit 4) do throwError "second marker failed"
  let result ← instantiateMVars app
  let level ← instantiateLevelMVars (.mvar u)
  unless result == mkNatLit 23 && level == .succ .zero do throwError "bad delayed value {result}, level {level}"
  let saved ← getMCtx
  setMCtx held
  unless (← instantiateMVars app) == app do throwError "escaped pending assignment"
  setMCtx saved
  unless (← instantiateMVars app) == mkNatLit 23 do throwError "lost pending assignment"
  setMCtx base

run_meta checkAssignmentMaps

example : True := by
  run_tac checkAssignmentMaps
  trivial

end KeptAssignments
