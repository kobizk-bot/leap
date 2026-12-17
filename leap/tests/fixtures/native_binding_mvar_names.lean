import Lean.Meta

open Lean Meta

def checkBindingNames : MetaM Unit := do
  withLocalDeclD `y (mkConst `Nat) fun y =>
    withLetDecl `x (mkConst `Nat) (mkNatLit 0) fun x => do
      let original ← mkFreshExprMVar (mkConst `Nat) .syntheticOpaque
      let expected := (← getNGen).curr
      let _ ← mkLambdaFVars #[y, x] original
      let decls := (← getMCtx).decls.toArray.qsort (fun a b => a.1.name.lt b.1.name)
      unless decls.size == 2 && decls[0]!.1 == original.mvarId! && decls[1]!.1.name == expected do
        throwError "binding's auxiliary metavariable has the wrong name"

#eval checkBindingNames

#eval show MetaM Unit from do
  let _ ← mkFreshId
  checkBindingNames
