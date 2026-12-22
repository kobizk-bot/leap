module
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Simp
import all Lean.ExtraModUses
open Lean Meta

run_meta do
  let thms ← ({} : SimpTheorems).addConst `Nat.add_zero
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
  let e ← mkAppM ``HAdd.hAdd #[mkNatLit 2, mkNatLit 0]
  recordExtraModUse `Lean.Elab.Tactic.Simp false
  recordExtraModUse `Lean.Meta.Tactic.Simp.Rewrite false
  discard <| simp e ctx
