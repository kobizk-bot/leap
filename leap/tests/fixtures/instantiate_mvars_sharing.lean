import Lean.Elab.Command
open Lean Meta

unsafe def same (tag : String) (a b : Expr) : MetaM Unit :=
  logInfo m!"{tag}: {if ptrEq a b then "shared" else "COPY"}"

unsafe def run : MetaM Unit := do
  let c := (← getConstInfo ``List.map).type
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
    let v := mkApp2 (mkConst ``Nat.add) x (mkNatLit 3)
    let m ← mkFreshExprMVar nat
    m.mvarId!.assign v
    same "instantiateMVars of assigned mvar" (← instantiateMVars m) v
    let e := mkApp2 (mkConst ``Nat.add) m m
    let e' ← instantiateMVars e
    same "instantiateMVars assigned value in app" e'.appArg! v
    same "instantiateMVars both occurrences" e'.appArg! e'.appFn!.appArg!
    let m2 ← mkFreshExprMVar (mkSort levelOne)
    m2.mvarId!.assign c
    let e2 := mkApp2 (mkConst ``id [mkLevelSucc levelOne]) (mkSort levelOne) m2
    let e2' ← instantiateMVars e2
    same "instantiateMVars closed assigned value" e2'.appArg! c
    let ty ← inferType (mkConst ``Nat.add_comm)
    let (ms, _, b) ← forallMetaTelescope ty
    ms[0]!.mvarId!.assign v
    ms[1]!.mvarId!.assign x
    let b' ← instantiateMVars b
    -- `n + m = m + n` with n := v
    same "theorem body lhs arg" b'.appFn!.appArg!.appFn!.appArg! v
    same "theorem body rhs arg" b'.appArg!.appArg! v

/--
info: instantiateMVars of assigned mvar: shared
---
info: instantiateMVars assigned value in app: shared
---
info: instantiateMVars both occurrences: shared
---
info: instantiateMVars closed assigned value: shared
---
info: theorem body lhs arg: shared
---
info: theorem body rhs arg: shared
-/
#guard_msgs in #eval run

unsafe def runEngine : MetaM Unit := do
  let nat := mkConst ``Nat
  let m0 ← mkFreshExprMVar nat
  m0.mvarId!.assign (mkNatLit 1)
  let k ← mkFreshExprMVar nat
  let _ ← isDefEq k (mkApp2 (mkConst ``Nat.add) (mkNatLit 2) (mkNatLit 3))
  let some kv ← getExprMVarAssignment? k.mvarId! | throwError "unassigned"
  let a ← instantiateMVars (mkApp (mkConst ``Nat.succ) k)
  same "instantiateMVars unifier-assigned value" a.appArg! kv
  let f := mkApp (mkConst ``Nat.succ) (mkNatLit 7)
  let b ← instantiateMVars (mkApp2 (mkConst ``Nat.add) f k)
  same "instantiateMVars keeps the term's own subterm" b.appFn!.appArg! f
  same "instantiateMVars unifier-assigned value across calls" b.appArg! a.appArg!

/--
info: instantiateMVars unifier-assigned value: shared
---
info: instantiateMVars keeps the term's own subterm: shared
---
info: instantiateMVars unifier-assigned value across calls: shared
-/
#guard_msgs in #eval runEngine

unsafe def runBinder : MetaM Unit := do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
    let q ← mkFreshExprMVar nat
    let _ ← isDefEq q (mkApp (mkConst ``Nat.succ) (mkNatLit 4))
    let some qv ← getExprMVarAssignment? q.mvarId! | throwError "unassigned"
    let body := mkApp2 (mkConst ``Nat.add) q x
    let i ← instantiateMVars body
    same "instantiateMVars of a term with no value Lean code assigned" i.appFn!.appArg! qv
    let lam ← mkLambdaFVars #[x] body
    same "mkLambdaFVars body keeps the assigned value" lam.bindingBody!.appFn!.appArg! qv
    let c := mkApp (mkConst ``Nat.succ) (mkNatLit 5)
    let lam' ← mkLambdaFVars #[x] (mkApp2 (mkConst ``Nat.add) c x)
    same "mkLambdaFVars body keeps a closed subterm" lam'.bindingBody!.appFn!.appArg! c

/--
info: instantiateMVars of a term with no value Lean code assigned: shared
---
info: mkLambdaFVars body keeps the assigned value: shared
---
info: mkLambdaFVars body keeps a closed subterm: shared
-/
#guard_msgs in #eval runBinder

@[noinline] def mkFreshApp (a b : Expr) : MetaM Expr :=
  return mkApp a b

unsafe def runNativeAssignedSpine : MetaM Unit := do
  let nat := mkConst ``Nat
  let n7 := mkNatLit 7
  let f2 ← mkFreshApp (mkConst ``Nat.succ) n7
  let k ← mkFreshExprMVar nat
  let _ ← isDefEq (mkApp2 (mkConst ``id [Level.one]) nat k) (mkApp2 (mkConst ``Nat.add) (mkNatLit 20) (mkNatLit 22))
  -- No Lean-assigned mvars (`lean_assigned_values == false`), non-external unshared spine.
  let body ← mkFreshApp (← mkFreshApp (mkConst ``Nat.add) f2) k
  let outA ← instantiateMVars body
  same "unassigned-lean spine" outA.appFn! body.appFn!
  -- With Lean-assigned mvars, root converted via `inferType` (`hs.conv`).
  let m0 ← mkFreshExprMVar nat
  m0.mvarId!.assign (mkNatLit 1)
  let raw ← mkFreshApp (← mkFreshApp (mkConst ``Nat.add) f2) k
  let _ ← inferType raw
  let outB ← instantiateMVars raw
  same "converted-root spine" outB.appFn! raw.appFn!
  -- With Lean-assigned mvars, interior subterm converted via `inferType` (`pass1_direct`).
  let inner ← mkFreshApp (← mkFreshApp (mkConst ``Nat.add) f2) k
  let outer ← mkFreshApp (← mkFreshApp (mkConst ``Nat.add) (mkNatLit 9)) inner
  let _ ← inferType inner
  let outC ← instantiateMVars outer
  same "converted-interior spine" outC.appArg!.appFn! inner.appFn!

elab "#run_native_assigned_spine" : command =>
  Lean.Elab.Command.liftTermElabM (unsafe runNativeAssignedSpine)

/--
info: unassigned-lean spine: shared
---
info: converted-root spine: shared
---
info: converted-interior spine: shared
-/
#guard_msgs in #run_native_assigned_spine
