import Lean

open Lean Elab Command Meta Tactic

elab "child_cmd" : tactic => do
  let stx ← `(command| theorem nestedDecl (p : Prop) (hInner : p) : p := by exact hInner)
  liftCommandElabM <| elabCommand stx

elab "failed_child" : tactic => do
  let stx ← `(command| theorem nestedBad (p : Prop) (hInner : p) : p := by
    have haveInner : p := hInner
    exact 0)
  try
    liftCommandElabM <| elabCommand stx
  catch _ =>
    return
  throwError "expected the nested declaration to fail"

elab "inspect_outer " a:command : command => do
  let start := (← get).infoState.trees.size
  elabCommand a
  let mut found := false
  for tree in (← get).infoState.trees.toArray.extract start do
    let nodes := tree.deepestNodes fun _ i _ => if let .ofTacticInfo ti := i then some ti else none
    for ti in nodes do
      for goal in ti.goalsBefore do
        let some d := ti.mctxBefore.findDecl? goal | continue
        let some h := d.lctx.findFromUserName? `hOuter | continue
        if ti.goalsAfter.isEmpty then
          let some e := ti.mctxAfter.eAssignment.find? goal | throwError "missing outer solution"
          unless e.containsFVar h.fvarId do throwError "missing outer use"
          for (_, value) in ti.mctxAfter.eAssignment.toList do
            if value.find? (fun e => e.isFVar && !d.lctx.contains e.fvarId!) |>.isSome then
              throwError "child-only assignment"
          found := true
  unless found do throwError "missing resumed outer goal"

set_option Elab.async false
inspect_outer
theorem outerDecl (q : Prop) (hOuter : q) : q := by
  child_cmd
  exact hOuter

inspect_outer
theorem outerAfterFailure (q : Prop) (hOuter : q) : q := by
  failed_child
  exact hOuter
