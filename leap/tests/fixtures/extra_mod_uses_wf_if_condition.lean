module

public section

/-! A recursive call under `if rest.any …` (Strata's `EliminateExceptions.lowerStmts`): the well-founded
preprocessing puts the condition in the termination goal's context, so `simp_all` rewrites it with
`List.any_eq_true` and `Bool.not_eq_eq_eq_not`, and the module records their modules' extra uses, as stock does. -/

private def wfIfLabels (n : Nat) : List Nat := if n == 0 then [] else [n]

private def wfIfLower (stmts : List Nat) : List Nat :=
  match stmts with
  | [] => []
  | s :: rest =>
      if rest.any (fun r => !(wfIfLabels r).isEmpty) then s :: wfIfLower rest
      else [s]
  termination_by sizeOf stmts
  decreasing_by
    all_goals simp_wf
    all_goals (try (simp_all; omega))

/-! The same call in `do` notation, a nested action under the `if` (as `lowerStmts` is written). -/
private def wfIfLowerM (stmts : List Nat) : StateM Nat (List Nat) := do
  match stmts with
  | [] => pure []
  | s :: rest =>
      if rest.any (fun r => !(wfIfLabels r).isEmpty) then pure (s :: (← wfIfLowerM rest))
      else pure [s]
  termination_by sizeOf stmts
  decreasing_by
    all_goals simp_wf
    all_goals (try (simp_all; omega))
