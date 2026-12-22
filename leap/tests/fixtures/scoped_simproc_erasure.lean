import Lean.Elab.Tactic.BuiltinTactic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin

section
open Lean Meta

section

attribute [-simp] Fin.reduceFinMk

example : True := by
  run_tac do
    if (← Simp.getSimprocs).simprocNames.contains `Fin.reduceFinMk then
      throwError "simproc still active after erasure"
  trivial

section

attribute [local simp] Fin.reduceFinMk

example : True := by
  run_tac do
    unless (← Simp.getSimprocs).simprocNames.contains `Fin.reduceFinMk do
      throwError "simproc inactive after local registration"
  trivial

end

example : True := by
  run_tac do
    if (← Simp.getSimprocs).simprocNames.contains `Fin.reduceFinMk then
      throwError "local registration escaped its scope"
  trivial

end

example : True := by
  run_tac do
    unless (← Simp.getSimprocs).simprocNames.contains `Fin.reduceFinMk do
      throwError "erasure escaped its scope"
  trivial

-- Per-table `Simprocs.erased` in `SimprocsArray` (`Simproc.lean:266-313`, `Elab/Tactic/Simp.lean:444-471`):
-- erasing a simproc from earlier tables must not suppress an unerased entry in a later table.
def perTableTag (_n : Nat) : Nat := 0

simproc_decl perTableLeanProc (perTableTag _) := fun e => do
  let .app _ arg := e | return .continue
  let some n := arg.nat? | return .continue
  if n == 1 then
    let rhs := mkApp (mkConst ``perTableTag) (mkNatLit 2)
    return .done { expr := rhs, proof? := none }
  return .continue

simproc perTableDefaultProc (perTableTag _) := fun e => do
  let .app _ arg := e | return .continue
  let some n := arg.nat? | return .continue
  if n == 6 then
    let rhs := mkApp (mkConst ``perTableTag) (mkNatLit 7)
    return .done { expr := rhs, proof? := none }
  return .continue

dsimproc perTableDProc (perTableTag _) := fun e => do
  let .app _ arg := e | return .continue
  let some n := arg.nat? | return .continue
  if n == 3 then
    return .done (mkApp (mkConst ``perTableTag) (mkNatLit 4))
  return .continue

-- Duplicate `Add` or erase-then-readd must replace in place (not execute a `.continue` simproc twice).
simproc dupLogProc (perTableTag _) := fun e => do
  let .app _ arg := e | return .continue
  let some n := arg.nat? | return .continue
  if n == 5 then
    logInfo "dupLogProc fired"
  return .continue

end

-- Tactic argument order (outside `open Lean Meta` so `simp` resolves to the `simp` attribute
-- extension rather than `Lean.Meta.simp`): `-reduceIte` before `simprocAttr` erases only table 0,
-- so the later `simprocAttr` table stays active; reversed order erases `simprocAttr` too;
-- re-adding restores table 0.
example (a b : Nat) : (if True then a else b) = a := by
  simp only [-reduceIte, simprocAttr]

example (a b : Nat) : (if True then a else b) = a := by
  fail_if_success simp only [simprocAttr, -reduceIte]
  simp only [simprocAttr, -reduceIte, reduceIte]

example : perTableTag 6 = perTableTag 7 := by
  simp [-perTableDefaultProc, perTableDefaultProc]

example : perTableTag 6 = perTableTag 7 := by
  fail_if_success simp [perTableDefaultProc, -perTableDefaultProc]
  simp

-- Native `dsimp` tactic argument order exercising `run_dsimproc_tables` per-table erasure
-- and `simp` -> `simprocAttr` extension aliasing directly.
example : perTableTag 3 = perTableTag 4 := by
  dsimp only [-perTableDProc, simprocAttr]

example : perTableTag 3 = perTableTag 4 := by
  dsimp only [-perTableDProc, simp]

example : perTableTag 3 = perTableTag 4 := by
  fail_if_success dsimp only [simp, -perTableDProc]
  dsimp only [simp, -perTableDProc, perTableDProc]

example : perTableTag 5 = 0 := by
  simp -failIfUnchanged only [dupLogProc, dupLogProc]
  rfl

example : perTableTag 5 = 0 := by
  simp -failIfUnchanged [-dupLogProc, dupLogProc]
  rfl

-- Explicit `reduceBEq` must preserve `listed_simprocs` for locally defined `@[method_specs]` BEq instances.
inductive PerTableBox where
  | mk : Nat → PerTableBox
  deriving BEq

example (x : Nat) : (PerTableBox.mk x == PerTableBox.mk x) = (x == x) := by
  simp only [reduceBEq]

example (x : Nat) : (PerTableBox.mk x == PerTableBox.mk x) = (x == x) := by
  simp only [-reduceBEq, reduceBEq]

example (x : Nat) : (PerTableBox.mk x == PerTableBox.mk x) = (x == x) := by
  fail_if_success simp only [reduceBEq, -reduceBEq]
  simp only [reduceBEq]

section
open Lean Meta

example : True := by
  run_tac do
    let ctx ← Simp.mkContext (simpTheorems := #[])
    -- 1. Lean simproc erased in table 0, unerased in table 1: must still fire.
    let mut s0 : Simp.Simprocs := {}
    s0 ← s0.add ``perTableLeanProc (post := true)
    s0 := s0.erase ``perTableLeanProc
    let mut s1 : Simp.Simprocs := {}
    s1 ← s1.add ``perTableLeanProc (post := true)
    let e1 := mkApp (mkConst ``perTableTag) (mkNatLit 1)
    let (r1, _) ← Simp.main e1 ctx (methods := Simp.mkDefaultMethodsCore #[s0, s1])
    unless r1.expr == mkApp (mkConst ``perTableTag) (mkNatLit 2) do
      throwError "expected unerased table 1 Lean simproc to fire, got {r1.expr}"
    let (r1Off, _) ← Simp.main e1 ctx (methods := Simp.mkDefaultMethodsCore #[s0])
    unless r1Off.expr == e1 do
      throwError "expected erased table 0 Lean simproc not to fire, got {r1Off.expr}"
    -- 2. Native `reduceIte` erased in table 0 (default), unerased in table 1: must still fire.
    let mut d0 ← Simp.getSimprocs
    d0 := d0.erase `reduceIte
    let mut d1 : Simp.Simprocs := {}
    d1 ← d1.add `reduceIte (post := false)
    let iteExpr ← Elab.Term.elabTerm (← `(if True then (7 : Nat) else 8)) none
    let (rIte, _) ← Simp.main iteExpr ctx (methods := Simp.mkDefaultMethodsCore #[d0, d1])
    unless rIte.expr.nat? == some 7 do
      throwError "expected unerased table 1 reduceIte to fire, got {rIte.expr}"
    let (rIteOff, _) ← Simp.main iteExpr ctx (methods := Simp.mkDefaultMethodsCore #[d0])
    unless rIteOff.expr.isAppOf ``ite do
      throwError "expected erased table 0 reduceIte not to fire, got {rIteOff.expr}"
    -- 3. `dsimproc` erased in table 0, unerased in table 1: must still fire in `dsimp`.
    let mut ds0 : Simp.Simprocs := {}
    ds0 ← ds0.add ``perTableDProc (post := true)
    ds0 := ds0.erase ``perTableDProc
    let mut ds1 : Simp.Simprocs := {}
    ds1 ← ds1.add ``perTableDProc (post := true)
    let e3 := mkApp (mkConst ``perTableTag) (mkNatLit 3)
    let (rd1, _) ← Simp.dsimpMain e3 ctx (methods := Simp.mkDefaultMethodsCore #[ds0, ds1])
    unless rd1 == mkApp (mkConst ``perTableTag) (mkNatLit 4) do
      throwError "expected unerased table 1 dsimproc to fire, got {rd1}"
    let (rdOff, _) ← Simp.dsimpMain e3 ctx (methods := Simp.mkDefaultMethodsCore #[ds0])
    unless rdOff == e3 do
      throwError "expected erased table 0 dsimproc not to fire, got {rdOff}"
  trivial

end
