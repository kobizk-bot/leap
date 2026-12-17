import Lean

open Lean Meta Simp

/-! A simproc that one `simp` run calls several times runs each time in the run's metavariable context as it is then,
with the metavariables its earlier calls made. A simproc that discharges through the run's methods has the run call
simprocs again inside its own call, and the discharge succeeds. The discharge simplifies in the run's state: what it
caches, the run finds (stock's `dischargeDefault?` is `simp` in the run's `SimpM`), so a term the discharge
simplified is not simplified again, and the metavariables the simprocs it calls made are in the context the
discharging simproc continues with, and the run's later calls. The same holds for a `simp` run that Lean code makes
(`simpGoal`, as Mathlib's `norm_num` does). A rewrite attempt runs in a deeper metavariable context depth and puts
back the context from before it (`withNewMCtxDepth`): a simproc that the attempt's discharge calls sees the
metavariables of the calls before the attempt, and the calls after it see none of the attempt's. -/

set_option linter.unusedSimpArgs false

def wrap (n : Nat) : Nat := n

/-- How many metavariables earlier calls made. -/
meta def earlier : MetaM Nat := do
  return (← getMCtx).decls.foldl (init := 0) fun n _ d => if d.userName == `made then n + 1 else n

dsimproc_decl showWrap (wrap _) := fun e => do
  let_expr wrap n ← e | return .continue
  let k ← earlier
  discard <| mkFreshExprMVar (mkConst ``Nat) (userName := `made)
  logInfo m!"{e} after {k} calls"
  return .done n

/--
info: wrap 1 after 0 calls
---
info: wrap 2 after 1 calls
---
info: wrap 3 after 2 calls
-/
#guard_msgs in
example : wrap 1 + wrap 2 + wrap 3 = 1 + 2 + 3 := by
  simp only [showWrap]

simproc_decl dischargeWrap (wrap (wrap _)) := fun e => do
  let_expr wrap inner ← e | return .continue
  let goal ← mkEq inner (inner.getArg! 0)
  let r ← (← getMethods).discharge? goal
  logInfo m!"discharged {goal}: {r.isSome}"
  return .continue

dsimproc_decl unwrap (wrap _) := fun e => do
  let_expr wrap n ← e | return .continue
  return .done n

/-- info: discharged wrap 4 = 4: true -/
#guard_msgs in
example : wrap (wrap 4) = 4 := by
  simp only [↓dischargeWrap, unwrap]

dsimproc_decl logWrap (wrap _) := fun e => do
  let_expr wrap n ← e | return .continue
  logInfo m!"simproc on {e}"
  return .done n

/--
info: simproc on wrap 5
---
info: discharged wrap 5 = 5: true
---
info: simproc on wrap 5
-/
#guard_msgs in
example : wrap (wrap 5) = 5 := by
  simp only [↓dischargeWrap, logWrap]

simproc_decl dischargeCount (wrap (wrap _)) := fun e => do
  let_expr wrap inner ← e | return .continue
  let goal ← mkEq inner (inner.getArg! 0)
  let r ← (← getMethods).discharge? goal
  logInfo m!"discharged {goal}: {r.isSome}, then {← earlier} made"
  return .continue

/--
info: wrap 6 after 0 calls
---
info: discharged wrap 6 = 6: true, then 1 made
---
info: wrap 6 after 1 calls
-/
#guard_msgs in
example : wrap (wrap 6) = 6 := by
  simp only [↓dischargeCount, showWrap]

/-- `simpGoal` from Lean code with the simprocs `names` alone (`dischargeCount` before, the others after). -/
meta def simpWith (names : List Name) : Elab.Tactic.TacticM Unit := do
  let ctx ← Simp.mkContext (simpTheorems := #[{}]) (congrTheorems := ← getSimpCongrTheorems)
  let mut s : Simprocs := {}
  for n in names do s ← s.add n (post := n != ``dischargeCount)
  let (r, _) ← simpGoal (← Elab.Tactic.getMainGoal) ctx #[s]
  Elab.Tactic.replaceMainGoal (r.map (·.2) |>.toList)

/--
info: wrap 7 after 0 calls
---
info: wrap 8 after 1 calls
-/
#guard_msgs in
example : wrap 7 + wrap 8 = 7 + 8 := by
  run_tac simpWith [``showWrap]
  rfl

/--
info: wrap 9 after 0 calls
---
info: discharged wrap 9 = 9: false, then 1 made
---
info: wrap 9 after 1 calls
-/
#guard_msgs in
example : wrap (wrap 9) = 9 := by
  run_tac simpWith [``dischargeCount, ``showWrap]
  rfl

theorem wrapHundred (n : Nat) (_ : wrap n = 100) : wrap n = n := rfl

/-- `simpGoal` from Lean code with `wrapHundred` and the simprocs `names`. -/
meta def simpWithHundred (names : List Name) : Elab.Tactic.TacticM Unit := do
  let thms ← ({} : SimpTheorems).addConst ``wrapHundred
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let mut s : Simprocs := {}
  for n in names do s ← s.add n (post := true)
  let (r, _) ← simpGoal (← Elab.Tactic.getMainGoal) ctx #[s]
  Elab.Tactic.replaceMainGoal (r.map (·.2) |>.toList)

/--
info: wrap 10 after 0 calls
---
info: wrap 10 after 0 calls
---
info: wrap 10 after 0 calls
---
info: wrap 11 after 1 calls
---
info: wrap 11 after 1 calls
---
info: wrap 11 after 1 calls
-/
#guard_msgs in
example : wrap 10 + wrap 11 = 10 + 11 := by
  simp only [wrapHundred, showWrap]

/--
info: wrap 12 after 0 calls
---
info: wrap 12 after 0 calls
---
info: wrap 12 after 0 calls
---
info: wrap 13 after 1 calls
---
info: wrap 13 after 1 calls
---
info: wrap 13 after 1 calls
-/
#guard_msgs in
example : wrap 12 + wrap 13 = 12 + 13 := by
  run_tac simpWithHundred [``showWrap]
  rfl

def twoPremises (p q : Prop) : Prop := p ∧ q

theorem twoPremises_true (p q : Prop) (hp : p) (hq : q) : twoPremises p q = True := by
  simp [twoPremises, hp, hq]

example (p q : Prop) (hp : p) (hq : q) : twoPremises p q := by
  simp (disch := simp only [*]) only [twoPremises_true]
