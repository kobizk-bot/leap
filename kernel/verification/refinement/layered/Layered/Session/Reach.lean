import Layered.Session.Core
import SessionTheory.World
import Layered.Check.InputPrefix
import Layered.Check.StorePool
import Layered.Check.EntryPhysCore
import Layered.Check.VerdictProvenance
import Layered.Check.WorkerCalls
import Layered.Check.CheckSoundness
import Layered.Check.TermStep
import Layered.Check.DeclDerivesCert
import Layered.Check.NdjsonDeps
import Layered.Check.Transaction
import LeapRefinement.EndStatement.Statement

/-!
# Saved frames and dependency-undo invariant of a session input
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Terms
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms Leap.Refinement.Levels

namespace Layered.Session

structure SavedFrame where
  fr : FrameState
  /-- The input the `checkpoint` call returned. -/
  inpC : parse.Input
  /-- The checkpoint value that call returned. -/
  cp : parse.transaction.Checkpoint
  /-- The environment journal's snapshot. -/
  e0 : env.Environment
  rowsC : U32 → Option env.Decl

/-- Unmarking the nodes logged since the frame's checkpoint gives the dependency memo the frame saved. -/
def DepUndoOK (inp : parse.Input) (s : SavedFrame) : Prop :=
  s.cp.dependency_undo.val ≤ inp.dependency_undo.val.length ∧
  ∀ j : Nat, memoFlag s.inpC.dependencies j =
    (memoFlag inp.dependencies j && !(inp.dependency_undo.val.drop s.cp.dependency_undo.val).any (fun e => e.val == j))

end Layered.Session
