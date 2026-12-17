module
public meta import Lean.Elab.Tactic.BuiltinTactic
public section

/-! An `example` whose Lean code matches an `Option` with a fallback: the compiler makes a sparse `casesOn` for the
match, an auxiliary of the `example`'s own private name, which the code it compiles calls. -/

theorem sparseCasesInTheorem : True := by
  run_tac do
    let some g := (← Lean.Elab.Tactic.getGoals).head? | Lean.Elab.throwAbortTactic
    g.assign (Lean.mkConst ``True.intro)
    Lean.Elab.Tactic.replaceMainGoal []


example : True := by
  run_tac do
    let some g := (← Lean.Elab.Tactic.getGoals).head? | Lean.Elab.throwAbortTactic
    g.assign (Lean.mkConst ``True.intro)
    Lean.Elab.Tactic.replaceMainGoal []

