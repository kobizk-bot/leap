module
public meta import Lean.Elab.Command
public section

open Lean Elab Command

/-! `#eval` of a command action that elaborates the commands it generates (Aeneas's `generateReadDiscriminant`):
the commands run in the environment `#eval` restored, which has no `_eval`, and each `#eval` adds its own. -/

meta def evalCodeCmds (n : Name) : CommandElabM Unit := do
  let f := mkIdent (`evalCode ++ n)
  let inst := mkIdent (`instEvalCode ++ n)
  let ty := mkIdent n
  let cmds : List Syntax ← liftTermElabM do
    let defStx ← `(@[expose] public def $f:ident (x : $ty) : Nat := match x with | _ => 7)
    let instStx ← `(@[expose] public instance $inst:ident : Inhabited (Option $ty) where default := none)
    pure [defStx.raw, instStx.raw]
  cmds.forM elabCommand

#eval evalCodeCmds ``Bool
#eval evalCodeCmds ``Ordering

example : evalCode.Bool true = 7 := rfl
example : evalCode.Ordering .lt = 7 := rfl

run_cmd do
  if (← getEnv).contains (mkPrivateName (← getEnv) `_eval) then throwError "`_eval` outlived its `#eval`"

/-! Lean code that elaborates `#eval` commands in a loop: each adds its own `_eval`, in the environment the one before
restored. -/

run_cmd do
  for i in [0:4] do
    elabCommand (← `(#eval $(Lean.quote i) + 1))

run_cmd do
  let start ← getEnv
  let value := mkIdent `branchValue
  let proof := mkIdent `branchProof
  let restored := mkIdent `restoredBranchProof
  elabCommand (← `(@[expose] def $value:ident : Nat := 1))
  elabCommand (← `(theorem $proof:ident : $value = 1 := rfl))
  let first ← getEnv
  unless backwardDefeqAttr.hasTag first proof.getId do
    throwError "the quoted `rfl` theorem did not get its attribute"
  setEnv start
  elabCommand (← `(def $value:ident : Bool := true))
  if backwardDefeqAttr.hasTag (← getEnv) proof.getId then
    throwError "the other branch inherited the theorem's attribute"
  unless backwardDefeqAttr.hasTag first proof.getId do
    throwError "the saved environment lost the theorem's attribute"
  setEnv first
  elabCommand (← `(theorem $restored:ident : $value = 1 := $proof))
  unless backwardDefeqAttr.hasTag (← getEnv) proof.getId do
    throwError "the resumed environment lost the theorem's attribute"

example : branchValue = 1 := restoredBranchProof

/-! Records added by forwarded commands leave with the environment that holds their declarations. -/

#eval show CommandElabM Unit from do
  let scope := mkIdent `ForwardedScopeRestore
  for _ in [0, 1] do
    withoutModifyingEnv do
      elabCommand (← `(namespace $scope:ident
        @[simp] theorem t : (1 : Nat) + 0 = 1 := rfl
        end $scope:ident))
      elabCommand (← `(section
        @[simp] theorem u : (2 : Nat) + 0 = 2 := rfl
        end))
