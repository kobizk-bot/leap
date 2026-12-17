module
public import CompPoly.Bivariate.Bytes
public meta import Lean.Meta.Tactic.Simp.Attr
public meta import Lean.Elab.Command
public section

example (n : Nat) : localSimpFn n = n := by
  fail_if_success solve | simp
  exact localSimpRule n

run_meta do
  if (← Lean.Meta.getSimpTheorems).isLemma (.decl ``localSimpRule) then
    throwError "imported a local simp rule"
