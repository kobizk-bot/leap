module
public meta import Lean.Elab.Tactic.Basic
open Lean Meta Elab Tactic

/-! Native backtracking drops an alternative whose Lean code added a declaration; the Lean code around the native
work goes on in its own environment, which does not see the dropped declaration, and adds its own. -/

meta def natDecl (n : Name) (v : Nat) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit v, hints := .abbrev, safety := .safe }

/-- Lean code adding a declaration, run by the native `first` below. -/
elab "epoch_add " n:ident : tactic => do
  addDecl (natDecl n.getId 1)

/-- Lean code around native work that backtracks: what it sees and adds after the native `first`. -/
elab "epoch_around " n:ident t:tacticSeq : tactic => do
  evalTactic t
  let env ← getEnv
  for suffix in ["dropped", "droppedB", "droppedC"] do
    let dropped := Name.str n.getId.getPrefix suffix
    if env.contains dropped then throwError "sees a constant of the alternative `first` dropped"
  addDecl (natDecl n.getId 2)

-- The theorem body can add declarations under the theorem's prefix.
theorem epochDropping : True := by
  epoch_around epochDropping.kept (first | (epoch_add epochDropping.dropped; fail) | skip)
  trivial

theorem epochDroppingTwice : True := by
  epoch_around epochDroppingTwice.kept
    (first | (epoch_add epochDroppingTwice.dropped; fail) | (epoch_add epochDroppingTwice.droppedB; fail) | skip)
  epoch_around epochDroppingTwice.keptAgain (first | (epoch_add epochDroppingTwice.droppedC; fail) | skip)
  trivial
