module
public meta import Lean.Elab.Command
public meta import Lean.Environment
public import Lean.Meta.Tactic.SplitIf
import all Lean.ExtraModUses

/-! A public matcher's congruence equation (`congr_eq_i`) realized through `simp` invokes
`SplitIf.simpIfTarget` inside `realizeConst`; its `extraModUses` must not leak out of the
realization into either local or synchronized (`checked`) state, including when `env.checked`
starts pending (`promiseChecked`). -/

public theorem matchCongrSplitIf (j : Nat) (hj : j < 4) :
    (match j with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 4) =
    (match j with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 4) := by
  cases j with
  | zero => simp only []
  | succ j =>
    cases j with
    | zero => simp only []
    | succ j =>
      cases j with
      | zero => simp only []
      | succ j =>
        cases j with
        | zero => simp only []
        | succ _ => omega

public def pendingRealizeOwner : Nat := 0

open Lean Meta in
run_meta do
  let env ← getEnv
  for mode in #[EnvExtension.AsyncMode.local, EnvExtension.AsyncMode.sync] do
    let uses := extraModUses.getEntries (asyncMode := mode) env
    if uses.any (·.module == `Lean.Meta.Tactic.SplitIf) then
      throwError "SplitIf extraModUse leaked from realizeConst"
  -- Exercise `realizeConst` while `env.checked` is pending (`promiseChecked`), preserving both
  -- the realized constant and clean `extraModUses` in local and `checked` states.
  enableRealizationsForConst `pendingRealizeOwner
  let env ← getEnv
  let split ← env.promiseChecked
  setEnv split.mainEnv
  realizeConst `pendingRealizeOwner `pendingRealizeOwner.aux do
    recordExtraModUse `Lean.Meta.Tactic.SplitIf false
    addDecl <| .thmDecl {
      name := `pendingRealizeOwner.aux
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  let after ← getEnv
  split.commitChecked split.asyncEnv
  unless after.contains `pendingRealizeOwner.aux do
    throwError "realized constant missing after pending-checked realizeConst"
  for mode in #[EnvExtension.AsyncMode.local, EnvExtension.AsyncMode.sync] do
    let uses := extraModUses.getEntries (asyncMode := mode) after
    if uses.any (·.module == `Lean.Meta.Tactic.SplitIf) then
      throwError "SplitIf extraModUse leaked from pending-checked realizeConst"
  setEnv env
