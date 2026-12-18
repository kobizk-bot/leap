import LeapRefinement.EndStatement.Calls
import ReleaseAudit.Check

namespace ReleaseAudit
open Aeneas Aeneas.Std Leap.EndStatement

/-- One inhabitant of each call constructor. Only its ABI entry is used. -/
private def representativeCalls : List Leap.Statement.Call :=
  [.newInput (.mkUsize ⟨1#usize, by decide⟩),
   .mkStrName 0 0#u32 "", .mkNumName 0 0#u32 ⟨0⟩, .level 0 .Zero, .node 0 (.Bound 0#u32),
   .declare 0 (.Axiom ⟨0#u32, Leap.Statement.listToVec [] (Nat.zero_le _), 0#u32⟩ false),
   .flush 0, .checkpoint 0, .commitCheckpoint 0 (0, 0), .rollbackCheckpoint 0 (0, 0),
   .whnfUnder 0 [] 0#u32 0#usize, .inferUnder 0 [] 0#u32 0#usize,
   .defEqUnder 0 [] 0#u32 0#u32 0#usize,
   .inspect 0 (.getDecl 0#u32), .inspect 0 (.nameKey 0#u32), .inspect 0 (.nameText 0#u32),
   .inspect 0 .nameCount, .inspect 0 (.getLevel 0#u32), .inspect 0 (.getNode 0#u32),
   .inspect 0 .termCounts, .inspect 0 (.visibleConstant 0#u32), .inspect 0 (.declared 0#u32),
   .inspect 0 (.repeated 0#u32), .inspect 0 .viewGeneration,
   .viewOp 0 (.declarationName 0#u32), .viewOp 0 (.displayName 0#u32),
   .releaseCheckingMemory 0, .takeRelease 0]

def modeledEntries : List Leap.Statement.AbiEntry := representativeCalls.map Leap.Statement.Call.entry

private theorem entry_mem (c : Leap.Statement.Call) : c.entry ∈ modeledEntries := by
  cases c with
  | inspect _ op => cases op <;> simp only [Leap.Statement.Call.entry] <;> decide
  | viewOp _ op => cases op <;> simp only [Leap.Statement.Call.entry] <;> decide
  | _ => simp only [Leap.Statement.Call.entry]; decide

/-- The check spans both complete inventories and uses actual call constructors as witnesses. -/
theorem inventoryModeled_iff (b : Leap.Statement.BuildIdentity) :
    Leap.Statement.ConsumerCallsCovered b ↔ (b.elaborator.inventory ++ b.cli.inventory).all (modeledEntries.contains ·) = true := by
  simp only [List.all_eq_true, List.mem_append, List.contains_iff_mem]
  constructor
  · intro h e he
    obtain ⟨c, rfl⟩ := h e he
    exact entry_mem c
  · intro h e he
    obtain ⟨c, _, hc⟩ := List.mem_map.mp (h e he)
    exact ⟨c, hc⟩

open Lean Elab Command in
run_cmd liftCoreM (checkTheoremAxioms `ReleaseAudit.inventoryModeled_iff)

end ReleaseAudit
