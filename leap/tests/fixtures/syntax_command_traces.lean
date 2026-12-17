import Lean
open Lean Elab Command

/-! The commands and definitions a syntax-extending command expands to, under `trace.Elab.command` (each expanded
command's node) and `trace.Elab.definition.body` (each definition's body). -/

set_option trace.Elab.command true in
syntax "fxfoo" ("*" <|> term,+) : term

set_option trace.Elab.command true in
syntax fxAbbrev := "x" <|> "y"

set_option trace.Elab.command true in
infixl:65 " +?+ " => Nat.add

set_option trace.Elab.command true in
macro_rules | `(fxfoo *) => `(0)

set_option trace.Elab.command true in
elab "fxe" : term => return mkNatLit 7

set_option trace.Elab.definition.body true in
notation:65 a " -!- " b => a - b

set_option trace.Elab.definition.body true in
macro "fxm" t:term : term => `($t + 2)

set_option trace.Elab.definition.body true in
elab "fxe2" : term => return mkNatLit 8

syntax "fxc" : command

set_option trace.Elab.definition.body true in
elab_rules : command | `(fxc) => logInfo "c"
