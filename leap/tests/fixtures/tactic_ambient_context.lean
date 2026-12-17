import Lean.Elab.Tactic.Simp

open Lean Meta Elab Tactic

elab "check_ambient_context " existing:ident introduced:ident : tactic => do
  let name := introduced.getId
  unless (← getLCtx).findFromUserName? existing.getId |>.isSome do
    throwError "the tactic's ambient context is missing {existing.getId}"
  if (← getLCtx).findFromUserName? name |>.isSome then
    throwError "the tactic's ambient context contains {name}"
  withMainContext do
    unless (← getLCtx).findFromUserName? name |>.isSome do
      throwError "the goal context is missing {name}"

elab "check_in_goal_context " existing:ident introduced:ident : tactic => withMainContext do
  evalTactic (← `(tactic| (intro $introduced:ident; check_ambient_context $existing $introduced)))

def tacticContext (n : Nat) : Nat → Nat := by
  intro introduced
  check_ambient_context n introduced
  exact introduced + n

def tacticReentryContext (n : Nat) : Nat → Nat → Nat := by
  intro outer
  check_in_goal_context outer inner
  exact inner + outer + n
