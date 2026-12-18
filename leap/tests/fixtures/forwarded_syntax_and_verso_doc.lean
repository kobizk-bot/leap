import Lean

/-! 1) A forwarded `syntax` command run through `elabCommand` registers its parser extension
entries once (not duplicated by a second `forwarded_parser_entries` pass).
2) Verso doc comments elaborate in the pre-`addDecl` section-variable local context. -/

open Lean Elab Command in
elab "#decl_my_syn" : command => do
  elabCommand (← `(command| macro "my_forwarded_kw" : term => `(42)))

#decl_my_syn

example : my_forwarded_kw = 42 := rfl

section
set_option doc.verso true

variable (n : Nat)

/-- Returns {name}`n` unchanged. -/
def versoSectionVarDoc : Nat := n

end
