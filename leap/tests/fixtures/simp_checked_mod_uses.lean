module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Simp
import all Lean.ExtraModUses

open Lean Meta

run_meta do
  let thms ← ({} : SimpTheorems).addConst `Nat.add_zero
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
  let e ← mkAppM ``HAdd.hAdd #[mkNatLit 2, mkNatLit 0]
  let start ← getEnv
  let split ← start.promiseChecked
  setEnv split.mainEnv
  recordExtraModUse `Lean.Meta.Tactic.Simp.Rewrite false
  let (_, stats) ← simp e ctx
  let after ← getEnv
  setEnv split.asyncEnv
  recordExtraModUse `Lean.Meta.Tactic.Simp.Types false
  split.commitChecked (← getEnv)
  setEnv after
  let uses := fun mode env => (extraModUses.getEntries (asyncMode := mode) env).reverse.map (·.module)
  let localUses := [`Lean.Meta.Tactic.Simp.Rewrite, `Init.Core]
  unless uses .local after == localUses do
    throwError "incorrect local dependencies: {uses .local after}"
  unless uses .sync after == `Lean.Meta.Tactic.Simp.Types :: localUses do
    throwError "incorrect checked dependencies: {uses .sync after}"
  setEnv start
  discard <| simp (mkNatLit 2) ctx (stats := stats)
  unless uses .sync (← getEnv) == [`Init.Core] do
    throwError "missing dependency from the input simp statistics"
