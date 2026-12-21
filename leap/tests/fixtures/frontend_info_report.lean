import Lean.Elab.BuiltinCommand
import Lean.Elab.ElabRules
import Lean.Elab.Declaration

open Lean Elab Command Meta

elab (name := reportCommand) "#report_tree" : command => do
  logInfo "command message"
  IO.println "captured output"

#eval (addLinter { name := `reportLinter, run := fun stx => do
  if stx.isOfKind ``reportCommand then
    liftTermElabM do
      withLocalDeclD `localIndex (mkConst ``Nat) fun n => do
        let t ← mkAppM ``Nat.succ #[n]
        Term.addTermInfo' stx t
    logInfo "linter message" } : IO Unit)

set_option Elab.async true
set_option trace.Elab.info true
#report_tree
set_option trace.Elab.info false

set_option Elab.async false
set_option trace.Elab.info true
#report_tree
set_option trace.Elab.info false
