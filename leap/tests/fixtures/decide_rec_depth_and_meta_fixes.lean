import Lean

/-! Regression coverage for:
1) `decide` reporting `maxRecDepth` directly rather than wrapping it in `[Error pretty printing: ...]`.
2) `instantiateMVars` preserving pointer identity of shared `Expr`s.
3) Mutual clique smart unfolding.
4) `mkAuxTheorem` observing caller message scope (suppressing `sorry` warning when an error was logged). -/

-- 1) `decide` hitting `maxRecDepth`
def loopNat : Nat → Nat
  | 0 => 0
  | n + 1 => loopNat n + 1

set_option maxRecDepth 15 in
/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : loopNat 100 = 100 := by decide

-- 2) `instantiateMVars` preserves pointer identity on unchanged and assigned-mvar shared Exprs
open Lean Meta in
unsafe def checkInstantiateMVarsPtrId : MetaM Unit := do
  let e := mkApp (mkConst ``Nat.succ) (mkConst ``Nat.zero)
  let e' ← instantiateMVars e
  unless ptrAddrUnsafe e == ptrAddrUnsafe e' do
    throwError "instantiateMVars lost pointer identity on mvar-free expr"
  let m ← mkFreshExprMVar (some (mkConst ``Nat))
  m.mvarId!.assign e
  let m' ← instantiateMVars m
  unless ptrAddrUnsafe e == ptrAddrUnsafe m' do
    throwError "instantiateMVars lost pointer identity through mvar assignment"

#eval checkInstantiateMVarsPtrId

-- 3) Mutual clique smart unfolding
mutual
  def mutEven : Nat → Bool
    | 0 => true
    | n + 1 => mutOdd n
  def mutOdd : Nat → Bool
    | 0 => false
    | n + 1 => mutEven n
end

example : mutEven 4 = true := by simp [mutEven, mutOdd]
example : mutOdd 3 = true := by simp [mutEven, mutOdd]

-- 4) `mkAuxTheorem` enters caller message scope so an already-logged error suppresses the `sorry` warning
open Lean Meta Elab Command in
/-- error: deliberate error -/
#guard_msgs in
run_cmd liftTermElabM do
  logError m!"deliberate error"
  let val ← mkSorry (mkConst ``True) (synthetic := false)
  let _ ← mkAuxTheorem (mkConst ``True) val (zetaDelta := false)
