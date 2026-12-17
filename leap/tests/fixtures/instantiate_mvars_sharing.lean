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
