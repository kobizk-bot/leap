import Lean.Elab.Tactic.Simp
import Lean.Elab.Command

open Lean Meta Elab Tactic

namespace MctxFloorReconcile

def tag {α : Type} (x : α) (_y : Nat) : α := x
theorem tag_eq {α : Type} (x : α) (y : Nat) (_h : y = 0) : tag x y = x := rfl

def wrap (n : Nat) : Nat := n

-- 1. Flip repros: identity, replace, and erase inside a `simpGoal` callback
--    must never roll back native unprojected assignments created before the callback.
def makeFlipDisch (mode : String) (outer : Expr) : Simp.Discharge := fun _ => do
  let mvarId := outer.mvarId!
  let ctx ← getMCtx
  if mode == "replace_eq" then
    let some val := ctx.eAssignment.find? mvarId | throwError "absent marker"
    let replacement := mkApp val.appFn! val.appArg!
    setMCtx { ctx with eAssignment := (ctx.eAssignment.erase mvarId).insert mvarId replacement }
  else if mode == "replace" then
    setMCtx { ctx with eAssignment := ctx.eAssignment.insert mvarId (mkNatLit 99) }
  else if mode == "erase" then
    setMCtx { ctx with eAssignment := ctx.eAssignment.erase mvarId }
  else
    setMCtx ctx
  let tmp ← mkFreshExprMVar (some (mkConst ``Nat))
  unless ← isDefEq tmp (mkNatLit 7) do
    throwError "flip({mode}): inner isDefEq failed"
  let inside ← instantiateMVars outer
  if mode == "identity" || mode == "replace_eq" then
    unless inside == mkNatLit 42 do throwError "flip({mode}) inside: got {inside}"
  else if mode == "replace" then
    unless inside == mkNatLit 99 do throwError "flip({mode}) inside: got {inside}"
  else if mode == "erase" then
    unless inside == outer do throwError "flip({mode}) inside: got {inside}"
  return some (← mkEqRefl (mkNatLit 0))

elab "probe_flip " mode:str : tactic => withMainContext do
  let m := mode.getString
  let outer ← mkFreshExprMVar (some (mkConst ``Nat))
  outer.mvarId!.assign (mkNatLit 42)
  let _ ← isDefEq outer (mkNatLit 42)
  let thms ← ({} : SimpTheorems).addConst ``tag_eq (post := false)
  let sctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (result?, _) ← simpGoal (← getMainGoal) sctx (discharge? := some (makeFlipDisch m outer))
  match result? with
  | none => replaceMainGoal []
  | some (_, g) => replaceMainGoal [g]
  let after ← instantiateMVars outer
  unless after == mkNatLit 42 do throwError "flip({m}) after: got {after}"

theorem t_flip_identity (a : Nat) : tag a 0 = a := by probe_flip "identity"; rfl
theorem t_flip_replace_eq (a : Nat) : tag a 0 = a := by probe_flip "replace_eq"; rfl
theorem t_flip_replace (a : Nat) : tag a 0 = a := by probe_flip "replace"; rfl
theorem t_flip_erase (a : Nat) : tag a 0 = a := by probe_flip "erase"; rfl

-- 2. Pre-frame erase & replace outside `simp`
elab "probe_preframe_mut" : tactic => withMainContext do
  let m ← mkFreshExprMVar (some (mkConst ``Nat))
  let id := m.mvarId!
  unless ← isDefEq m (mkNatLit 10) do throwError "preframe: initial isDefEq failed"
  let ctx ← getMCtx
  setMCtx { ctx with eAssignment := ctx.eAssignment.insert id (mkNatLit 20) }
  let v1 ← instantiateMVars m
  unless v1 == mkNatLit 20 do throwError "preframe replace: got {v1}"
  let ctx2 ← getMCtx
  setMCtx { ctx2 with eAssignment := ctx2.eAssignment.erase id }
  let v2 ← instantiateMVars m
  unless v2 == m do throwError "preframe erase: got {v2}"
  unless ← isDefEq m (mkNatLit 30) do throwError "preframe reassign failed"
  let v3 ← instantiateMVars m
  unless v3 == mkNatLit 30 do throwError "preframe reassign: got {v3}"

theorem t_preframe_mut : True := by probe_preframe_mut; trivial

-- 3. Binder-only change must NOT be dropped as equal
elab "probe_binder_change" : tactic => withMainContext do
  let m ← mkFreshExprMVar (some (mkForall `a .default (mkConst ``Nat) (mkConst ``Nat)))
  let id := m.mvarId!
  let lamX := mkLambda `x .default (mkConst ``Nat) (mkBVar 0)
  let lamY := mkLambda `y .default (mkConst ``Nat) (mkBVar 0)
  id.assign lamX
  let _ ← isDefEq m lamX
  let ctx ← getMCtx
  setMCtx { ctx with eAssignment := (ctx.eAssignment.erase id).insert id lamY }
  let res ← instantiateMVars m
  match res with
  | .lam n _ _ _ =>
    unless n == `y do throwError "expected binder name `y, got {n}"
  | _ => throwError "expected lambda, got {res}"

theorem t_binder : True := by probe_binder_change; trivial

-- 4. Direct-over-delayed erase unshadows unchanged delayed assignment
--    AND replacement of delayed assignment while shadowed becomes active after direct erase
elab "probe_direct_over_delayed" : tactic => withMainContext do
  let natTy := mkConst ``Nat
  let m ← mkFreshExprMVar (some (mkForall `x .default natTy natTy))
  let id := m.mvarId!
  let (p1, p2, xFVar) ← withLocalDeclD `x natTy fun x => do
    let p1 ← mkFreshExprMVar (some natTy)
    let p2 ← mkFreshExprMVar (some natTy)
    p1.mvarId!.assign (mkNatLit 11)
    p2.mvarId!.assign (mkNatLit 22)
    return (p1.mvarId!, p2.mvarId!, x)
  let appM := mkApp m (mkNatLit 0)
  let const99 := mkLambda `x .default natTy (mkNatLit 99)
  let const88 := mkLambda `x .default natTy (mkNatLit 88)
  let ctx ← getMCtx
  setMCtx { ctx with
    eAssignment := ctx.eAssignment.insert id const99
    dAssignment := ctx.dAssignment.insert id { fvars := #[xFVar], mvarIdPending := p1 }
  }
  let v0 ← instantiateMVars appM
  unless v0 == mkNatLit 99 do throwError "expected shadowed direct 99, got {v0}"
  let ctx1 ← getMCtx
  setMCtx { ctx1 with eAssignment := ctx1.eAssignment.erase id }
  let v1 ← instantiateMVars appM
  unless v1 == mkNatLit 11 do throwError "expected unshadowed delayed 11, got {v1}"
  let ctx2 ← getMCtx
  setMCtx { ctx2 with
    eAssignment := ctx2.eAssignment.insert id const88
    dAssignment := ctx2.dAssignment.insert id { fvars := #[xFVar], mvarIdPending := p2 }
  }
  let v2 ← instantiateMVars appM
  unless v2 == mkNatLit 88 do throwError "expected direct 88, got {v2}"
  let ctx3 ← getMCtx
  setMCtx { ctx3 with eAssignment := ctx3.eAssignment.erase id }
  let v3 ← instantiateMVars appM
  unless v3 == mkNatLit 22 do throwError "expected replaced delayed 22, got {v3}"

theorem t_delayed : True := by probe_direct_over_delayed; trivial

-- 5. Depth drop to 0 as callback's LAST state inside depth-1 simpGoal rewrite
elab "probe_old_depth_callback" : tactic => withMainContext do
  let disch : Simp.Discharge := fun _ => do
    let ctx ← getMCtx
    setMCtx { ctx with depth := 0 }
    let _ ← isDefEq (mkNatLit 1) (mkNatLit 1)
    return some (← mkEqRefl (mkNatLit 0))
  let thms ← ({} : SimpTheorems).addConst ``tag_eq (post := false)
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (result?, _) ← simpGoal (← getMainGoal) ctx (discharge? := some disch)
  match result? with
  | none => replaceMainGoal []
  | some (_, g) => replaceMainGoal [g]

theorem t_old_depth (a : Nat) : tag a 0 = a := by probe_old_depth_callback; rfl

-- 6. Nested simpGoal callbacks with erasure at BOTH levels
elab "probe_nested_erase" : tactic => withMainContext do
  let m1 ← mkFreshExprMVar (some (mkConst ``Nat))
  let m2 ← mkFreshExprMVar (some (mkConst ``Nat))
  m1.mvarId!.assign (mkNatLit 10)
  m2.mvarId!.assign (mkNatLit 20)
  let thms ← ({} : SimpTheorems).addConst ``tag_eq (post := false)
  let sctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let innerDisch : Simp.Discharge := fun _ => do
    let ctx ← getMCtx
    setMCtx { ctx with eAssignment := ctx.eAssignment.erase m2.mvarId! }
    let f ← mkFreshExprMVar (some (mkConst ``Nat))
    unless ← isDefEq f (mkNatLit 7) do throwError "inner isDefEq failed"
    return some (← mkEqRefl (mkNatLit 0))
  let outerDisch : Simp.Discharge := fun _ => do
    let ctx ← getMCtx
    setMCtx { ctx with eAssignment := ctx.eAssignment.erase m1.mvarId! }
    let g ← mkFreshExprMVar (some (← mkEq (mkApp3 (mkConst ``tag) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 0)) (mkNatLit 1)))
    let (res?, _) ← simpGoal g.mvarId! sctx (discharge? := some innerDisch)
    match res? with
    | none => pure ()
    | some (_, g') => g'.assign (← mkEqRefl (mkNatLit 1))
    return some (← mkEqRefl (mkNatLit 0))
  let (result?, _) ← simpGoal (← getMainGoal) sctx (discharge? := some outerDisch)
  match result? with
  | none => replaceMainGoal []
  | some (_, g) => replaceMainGoal [g]

theorem t_nested (a : Nat) : tag a 0 = a := by probe_nested_erase; rfl

-- 7. Declaration removal (expr + level) throws on use and succeeds after re-declaration
elab "probe_decl_erase" : tactic => withMainContext do
  let m ← mkFreshExprMVar (some (mkConst ``Nat))
  let id := m.mvarId!
  let origDecl ← id.getDecl
  let u ← mkFreshLevelMVar
  let uid := u.mvarId!
  let _ ← isDefEq m m
  let _ ← isLevelDefEq u u
  let ctx ← getMCtx
  let origLDecl := ctx.lDecls.find? uid
  setMCtx { ctx with decls := ctx.decls.erase id, lDecls := ctx.lDecls.erase uid }
  let exprErr ← try let _ ← isDefEq m (mkNatLit 5); pure false catch _ => pure true
  let lvlLhsErr ← try let _ ← isLevelDefEq u (Level.succ Level.zero); pure false catch _ => pure true
  let u2 ← mkFreshLevelMVar
  let lvlRhsErr ← try let _ ← isLevelDefEq u2 u; pure false catch _ => pure true
  unless exprErr && lvlLhsErr && lvlRhsErr do
    throwError "decl_erase: expected errors, got expr={exprErr} lhs={lvlLhsErr} rhs={lvlRhsErr}"
  if ← isLevelMVarAssigned uid then throwError "decl_erase: uid should not be assigned"
  if ← isLevelMVarAssigned u2.mvarId! then throwError "decl_erase: u2 should not be assigned"
  -- Re-declare both
  let ctx2 ← getMCtx
  let lDecls2 := match origLDecl with | some d => ctx2.lDecls.insert uid d | none => ctx2.lDecls
  setMCtx { ctx2 with decls := ctx2.decls.insert id origDecl, lDecls := lDecls2 }
  unless ← isDefEq m (mkNatLit 5) do throwError "decl_redecl: expr isDefEq failed"
  unless ← isLevelDefEq u (Level.succ Level.zero) do throwError "decl_redecl: level isLevelDefEq failed"
  unless (← instantiateMVars m) == mkNatLit 5 do throwError "decl_redecl: bad m value"
  unless (← instantiateLevelMVars u) == Level.succ Level.zero do throwError "decl_redecl: bad u value"

theorem t_decl_erase : True := by probe_decl_erase; trivial

-- 8. Error exit from simpGoal callback preserves floor and native depth
elab "probe_error_exit" : tactic => withMainContext do
  let badDisch : Simp.Discharge := fun _ => do
    let ctx ← getMCtx
    setMCtx { ctx with depth := 0 }
    throwError "boom"
  let thms ← ({} : SimpTheorems).addConst ``tag_eq (post := false)
  let sctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let d0 := (← getMCtx).depth
  let threw ← try
    let _ ← simpGoal (← getMainGoal) sctx (discharge? := some badDisch)
    pure false
  catch _ =>
    pure true
  unless threw do throwError "expected badDisch error"
  let d1 := (← getMCtx).depth
  unless d0 == d1 do throwError "depth drifted after error: {d0} vs {d1}"
  let m ← mkFreshExprMVar (some (mkConst ``Nat))
  unless ← isDefEq m (mkNatLit 42) do throwError "isDefEq after error failed"
  unless (← instantiateMVars m) == mkNatLit 42 do throwError "expected 42"

theorem t_error_exit (a : Nat) : tag a 0 = a := by probe_error_exit; rfl

-- 9. Three compression orders (A: after instantiate, B: without instantiate, C: from saved pre-instantiate)
--    for Lean-assigned expr, native-assigned expr, universe, Sort ?u, and inside a simpGoal callback.
elab "probe_compression_fresh_nat" : tactic => withMainContext do
  -- Fresh theorem (lean_assigned_values = false)
  withoutModifyingState do
    let c ← mkFreshExprMVar (some (mkConst ``Nat))
    let p ← mkFreshExprMVar (some (mkConst ``Nat))
    let _ ← isDefEq p (mkApp (mkConst ``wrap) c)
    let _ ← isDefEq c (mkNatLit 2)
    let _ ← instantiateMVars p
    let ctx ← getMCtx
    setMCtx { ctx with eAssignment := ctx.eAssignment.erase c.mvarId! }
    let p2 ← instantiateMVars p
    unless p2 == mkApp (mkConst ``wrap) (mkNatLit 2) do throwError "fresh A_nat: got {p2}"
  withoutModifyingState do
    let c ← mkFreshExprMVar (some (mkConst ``Nat))
    let p ← mkFreshExprMVar (some (mkConst ``Nat))
    let _ ← isDefEq p (mkApp (mkConst ``wrap) c)
    let _ ← isDefEq c (mkNatLit 2)
    let saved ← getMCtx
    let _ ← instantiateMVars p
    setMCtx { saved with eAssignment := saved.eAssignment.erase c.mvarId! }
    let p2 ← instantiateMVars p
    unless p2 == mkApp (mkConst ``wrap) c do throwError "fresh C_nat: got {p2}"

theorem t_compression_fresh_nat : True := by probe_compression_fresh_nat; trivial

elab "probe_compression_all" : tactic => withMainContext do
  let w2 := mkApp (mkConst ``wrap) (mkNatLit 2)
  -- Lean-assigned expr A / B / C
  withoutModifyingState do
    let c ← mkFreshExprMVar (some (mkConst ``Nat))
    let p ← mkFreshExprMVar (some (mkConst ``Nat))
    p.mvarId!.assign (mkApp (mkConst ``wrap) c)
    c.mvarId!.assign (mkNatLit 2)
    let _ ← instantiateMVars p
    let ctx ← getMCtx
    setMCtx { ctx with eAssignment := ctx.eAssignment.erase c.mvarId! }
    unless (← instantiateMVars p) == w2 do throwError "A_expr failed"
  withoutModifyingState do
    let c ← mkFreshExprMVar (some (mkConst ``Nat))
    let p ← mkFreshExprMVar (some (mkConst ``Nat))
    p.mvarId!.assign (mkApp (mkConst ``wrap) c)
    c.mvarId!.assign (mkNatLit 2)
    let _ ← isDefEq (mkNatLit 0) (mkNatLit 0)
    let ctx ← getMCtx
    setMCtx { ctx with eAssignment := ctx.eAssignment.erase c.mvarId! }
    unless (← instantiateMVars p) == mkApp (mkConst ``wrap) c do throwError "B_expr failed"
  withoutModifyingState do
    let c ← mkFreshExprMVar (some (mkConst ``Nat))
    let p ← mkFreshExprMVar (some (mkConst ``Nat))
    p.mvarId!.assign (mkApp (mkConst ``wrap) c)
    c.mvarId!.assign (mkNatLit 2)
    let saved ← getMCtx
    let _ ← instantiateMVars p
    setMCtx { saved with eAssignment := saved.eAssignment.erase c.mvarId! }
    unless (← instantiateMVars p) == mkApp (mkConst ``wrap) c do throwError "C_expr failed"

  -- Universe A / B / C
  let lvl2 := Level.succ (Level.succ Level.zero)
  withoutModifyingState do
    let v ← mkFreshLevelMVar
    let u ← mkFreshLevelMVar
    assignLevelMVar u.mvarId! (Level.succ v)
    assignLevelMVar v.mvarId! (Level.succ Level.zero)
    let _ ← instantiateLevelMVars u
    let ctx ← getMCtx
    setMCtx { ctx with lAssignment := ctx.lAssignment.erase v.mvarId! }
    unless (← instantiateLevelMVars u) == lvl2 do throwError "A_lvl failed"
  withoutModifyingState do
    let v ← mkFreshLevelMVar
    let u ← mkFreshLevelMVar
    assignLevelMVar u.mvarId! (Level.succ v)
    assignLevelMVar v.mvarId! (Level.succ Level.zero)
    let _ ← isLevelDefEq Level.zero Level.zero
    let ctx ← getMCtx
    setMCtx { ctx with lAssignment := ctx.lAssignment.erase v.mvarId! }
    unless (← instantiateLevelMVars u) == Level.succ v do throwError "B_lvl failed"
  withoutModifyingState do
    let v ← mkFreshLevelMVar
    let u ← mkFreshLevelMVar
    assignLevelMVar u.mvarId! (Level.succ v)
    assignLevelMVar v.mvarId! (Level.succ Level.zero)
    let saved ← getMCtx
    let _ ← instantiateLevelMVars u
    setMCtx { saved with lAssignment := saved.lAssignment.erase v.mvarId! }
    unless (← instantiateLevelMVars u) == Level.succ v do throwError "C_lvl failed"

  -- Mixed Sort ?u A / B / C
  let sort1 := mkSort (Level.succ Level.zero)
  let sort2 := mkSort lvl2
  withoutModifyingState do
    let u ← mkFreshLevelMVar
    let p ← mkFreshExprMVar (some sort2)
    p.mvarId!.assign (mkSort u)
    assignLevelMVar u.mvarId! (Level.succ Level.zero)
    let _ ← instantiateMVars p
    let ctx ← getMCtx
    setMCtx { ctx with lAssignment := ctx.lAssignment.erase u.mvarId! }
    unless (← instantiateMVars p) == sort1 do throwError "A_sort failed"
  withoutModifyingState do
    let u ← mkFreshLevelMVar
    let p ← mkFreshExprMVar (some sort2)
    p.mvarId!.assign (mkSort u)
    assignLevelMVar u.mvarId! (Level.succ Level.zero)
    let _ ← isDefEq (mkNatLit 0) (mkNatLit 0)
    let ctx ← getMCtx
    setMCtx { ctx with lAssignment := ctx.lAssignment.erase u.mvarId! }
    unless (← instantiateMVars p) == mkSort u do throwError "B_sort failed"
  withoutModifyingState do
    let u ← mkFreshLevelMVar
    let p ← mkFreshExprMVar (some sort2)
    p.mvarId!.assign (mkSort u)
    assignLevelMVar u.mvarId! (Level.succ Level.zero)
    let saved ← getMCtx
    let _ ← instantiateMVars p
    setMCtx { saved with lAssignment := saved.lAssignment.erase u.mvarId! }
    unless (← instantiateMVars p) == mkSort u do throwError "C_sort failed"

  -- Callback-floor compression A / B / C
  let thms ← ({} : SimpTheorems).addConst ``tag_eq (post := false)
  let sctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  for mode in #["A", "B", "C"] do
    withoutModifyingState do
      let c ← mkFreshExprMVar (some (mkConst ``Nat))
      let p ← mkFreshExprMVar (some (mkConst ``Nat))
      let _ ← isDefEq p (mkApp (mkConst ``wrap) c)
      let _ ← isDefEq c (mkNatLit 2)
      let disch : Simp.Discharge := fun _ => do
        let saved ← getMCtx
        if mode == "A" then
          let _ ← instantiateMVars p
          let ctx ← getMCtx
          setMCtx { ctx with eAssignment := ctx.eAssignment.erase c.mvarId! }
        else if mode == "B" then
          let ctx ← getMCtx
          setMCtx { ctx with eAssignment := ctx.eAssignment.erase c.mvarId! }
        else
          let _ ← instantiateMVars p
          setMCtx { saved with eAssignment := saved.eAssignment.erase c.mvarId! }
        let p2 ← instantiateMVars p
        let expected := if mode == "A" then w2 else mkApp (mkConst ``wrap) c
        unless p2 == expected do throwError "cb_{mode}: got {p2}"
        return some (← mkEqRefl (mkNatLit 0))
      let g ← mkFreshExprMVar (some (← mkEq (mkApp3 (mkConst ``tag) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 0)) (mkNatLit 1)))
      let _ ← simpGoal g.mvarId! sctx (discharge? := some disch)

theorem t_compression_all : True := by probe_compression_all; trivial

end MctxFloorReconcile
