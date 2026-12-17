import Lean
open Lean

set_option maxHeartbeats 20000 in
run_cmd do
  let before ← IO.getNumHeartbeats
  IO.addHeartbeats 20000001
  Elab.Command.liftTermElabM do
    let mut lctx ← getLCtx
    for i in [:512] do
      let n := Name.num `a i
      let ty := mkLet n (mkSort 1) (mkConst ``Nat) (mkBVar 0)
      lctx := lctx.mkLocalDecl (← mkFreshFVarId) n ty
    liftM (m := MetaM) <| withReader (fun ctx : Meta.Context => { ctx with lctx }) do
      for i in [:512] do
        let e := mkApp2 (mkConst ``Nat.add) (mkNatLit i) (mkNatLit 1)
        unless (← Meta.whnf e).rawNatLit? == some (i + 1) do
          throwError "expected a reduced numeral"
  unless (← IO.getNumHeartbeats) > before + 20000000 do
    throwError "the lift lost work"
