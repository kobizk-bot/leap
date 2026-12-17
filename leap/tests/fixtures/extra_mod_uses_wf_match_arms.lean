module

public section

private def wfIfLabels (n : Nat) : List Nat := if n == 0 then [] else [n]

/-! As `lowerStmts`: a `let` bound by a nested action before a `match` whose or-pattern arm holds the `if` and whose
default arm makes the same call. Lean's termination goals keep the `if` arm's condition: each arm's context is its own,
so the default arm's goal does not subsume the others (`assignSubsumed`). -/
private def wfIfStep (n : Nat) : StateM Nat (List Nat) := pure [n]

private def wfIfLowerArms (stmts : List Nat) : StateM Nat (List Nat) := do
  match stmts with
  | [] => pure []
  | s :: rest =>
      let s' := [s] ++ (← wfIfStep s)
      match wfIfLabels s with
      | [] | [0] | [1] =>
        if rest.any (fun r => !(wfIfLabels r).isEmpty) then pure (s' ++ (← wfIfLowerArms rest))
        else pure s'
      | _ => pure (s' ++ (← wfIfLowerArms rest))
  termination_by sizeOf stmts
  decreasing_by
    trace_state
    all_goals simp_wf
    all_goals (try (simp_all; omega))
    all_goals omega
