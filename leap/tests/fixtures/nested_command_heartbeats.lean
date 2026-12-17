import Lean.Elab.Command

open Lean Elab Command in
elab "gen_defs" : command => do
  for i in [0:300] do
    let n := mkIdent (Name.mkSimple s!"genDef{i}")
    elabCommand (← `(def $n : Nat := $(quote i) + 1))

set_option maxHeartbeats 200 in
gen_defs

example : genDef299 = 300 := rfl
