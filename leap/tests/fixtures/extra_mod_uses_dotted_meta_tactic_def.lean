module

public meta import Lean.Elab.Tactic.BuiltinTactic

public meta section

elab "dotted_tactic" ".." : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

end
