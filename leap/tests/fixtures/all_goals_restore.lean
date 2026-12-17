module
public section

/-! `all_goals` that fails on a goal restores the metavariable context it started from: the assignment a goal's tactic
made in a nested `by` (`v`'s value, through `refine rfl`) is gone for the next goal's Lean code (`trace_state`). -/

set_option pp.mvars false in
/--
error: Case tag `true` not found.

Hint: The only available case tag is `refine_2.false`.
  t̵r̵u̵e̵r̲e̲f̲i̲n̲e̲_̲2̲.̲f̲a̲l̲s̲e̲
---
error: Case tag `true` not found.

Hint: The only available case tag is `refine_1`.
  t̵r̵u̵e̵r̲e̲f̲i̲n̲e̲_̲1̲
---
trace: case refine_2.false
v : Unit := ()
this : () = v
⊢ True
case refine_2.true
v : Unit := ?_ true
⊢ True
case refine_1
b : Bool
⊢ Unit
---
trace: in true
-/
#guard_msgs in
example (b : Bool) : True := by
  let v : Unit := ?_
  cases b
  all_goals
    try case' false => have : () = v := (by refine rfl)
    trace_state
    case true => trace "in true"; trivial
  trace "should not get here"
