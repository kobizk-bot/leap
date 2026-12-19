import Layered.Check.MapJournal
import Layered.Check.ModuleOwnerTrace
import Layered.Session.Transactions

/-! # Restoring native owner lookups at a checkpoint -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_push_val)

namespace Layered.Check.ModuleCodec

private abbrev OwnerSlot := U32 × U32
private abbrev OwnerTable := U32 → Option OwnerSlot
private abbrev OwnerHash :=
  std.collections.hash.map.HashMap U32 OwnerSlot rustc_hash.FxBuildHasher alloc.alloc.Global

private def undoOwners (entries : List (U32 × Option OwnerSlot)) (table : OwnerTable) : OwnerTable :=
  entries.foldr (fun update table => Function.update table update.1 update.2) table

private theorem undoOwners_append (first last : List (U32 × Option OwnerSlot)) (table : OwnerTable) :
    undoOwners (first ++ last) table = undoOwners first (undoOwners last table) := List.foldr_append

private theorem owner_rollback_loop (mark : Usize) :
    ∀ (table : OwnerHash) (journal : storage.packed.OwnerUndo) out,
      storage.packed.OwnerMap.rollback_loop table journal mark = Result.ok out → mark.val ≤ journal.entries.val.length →
      fmLook out.1.contents = undoOwners (journal.entries.val.drop mark.val) (fmLook table.contents) ∧
      out.2.entries.val = journal.entries.val.take mark.val ∧ out.2.checkpoints = journal.checkpoints := by
  partial_induct storage.packed.OwnerMap.rollback_loop
  intro loop ih table journal out call bound
  dsimp only at call
  split at call
  · rename_i more
    have entryAt : mark.val < journal.entries.val.length := by simpa [alloc.vec.Vec.len] using more
    obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
    obtain ⟨restAt, last⟩ := vec_pop_last popped
    have nonempty : journal.entries.val ≠ [] := by intro empty; rw [empty] at entryAt; simp at entryAt
    obtain ⟨⟨key, previous⟩, recorded⟩ : ∃ record, journal.entries.val.getLast? = some record :=
      Option.isSome_iff_exists.mp (by simp [nonempty])
    rw [recorded] at last
    subst item
    have entries : journal.entries.val = rest.val ++ [(key, previous)] := by
      rw [restAt]; exact (List.dropLast_append_getLast? _ recorded).symm
    have restBound : mark.val ≤ rest.val.length := by
      rw [entries, List.length_append, List.length_singleton] at entryAt
      omega
    obtain ⟨pair, unwrapped, call⟩ := bind_eq_ok call
    cases Result.ok_injective unwrapped
    have rewind (next : OwnerHash)
        (write : fmLook next.contents = Function.update (fmLook table.contents) key previous)
        (remaining : loop next { journal with entries := rest } = Result.ok out) :
        fmLook out.1.contents = undoOwners (journal.entries.val.drop mark.val) (fmLook table.contents) ∧
        out.2.entries.val = journal.entries.val.take mark.val ∧ out.2.checkpoints = journal.checkpoints := by
      obtain ⟨restored, kept, marks⟩ := ih next { journal with entries := rest } out remaining restBound
      refine ⟨?_, ?_, marks⟩
      · rw [restored, write, entries, List.drop_append_of_le_length restBound, undoOwners_append]
        rfl
      · rw [kept, entries, List.take_append_of_le_length restBound]
    cases previous with
    | none =>
      obtain ⟨⟨_, next⟩, removed, call⟩ := bind_eq_ok call
      exact rewind next (hm_remove _ _ _ lawfulEq_u32 removed).1 call
    | some value =>
      obtain ⟨⟨_, next⟩, inserted, call⟩ := bind_eq_ok call
      exact rewind next (hm_insert _ _ _ lawfulEq_u32 inserted).1 call
  · rename_i done
    cases Result.ok_injective call
    have past : journal.entries.val.length ≤ mark.val := by simpa [alloc.vec.Vec.len] using done
    have atEnd := Nat.le_antisymm bound past
    rw [atEnd, List.drop_length, List.take_length]
    exact ⟨rfl, rfl, rfl⟩

/-- The state restored by an owner-map checkpoint, including the logical row count. -/
abbrev OwnerSnapshot := OwnerTable × Usize

def ownerSnapshot (owners : storage.packed.OwnerMap) : OwnerSnapshot := (fmLook owners.local.contents, owners.len)

/-- Each mark records its actual undo position and the owner table that position restores. -/
def OwnerJournaled (owners : storage.packed.OwnerMap) (snapshots : List OwnerSnapshot) : Prop :=
  match owners.undo with
  | none => snapshots = []
  | some undo =>
    undo.checkpoints.val.Pairwise (fun a b => a.1.val ≤ b.1.val) ∧
    List.Forall₂ (fun mark saved => mark.1.val ≤ undo.entries.val.length ∧
      (undoOwners (undo.entries.val.drop mark.1.val) (fmLook owners.local.contents), mark.2) = saved)
      undo.checkpoints.val snapshots

theorem owner_journal_begin {before after : storage.packed.OwnerMap} {snapshots : List OwnerSnapshot}
    (journaled : OwnerJournaled before snapshots) (call : before.begin = Result.ok after) :
    OwnerJournaled after (snapshots ++ [ownerSnapshot before]) ∧
      ownerSnapshot after = ownerSnapshot before ∧ after.base = before.base := by
  obtain ⟨frame, undo, marks, undoAt, marksAt, absent, present⟩ := Layered.Session.owner_begin_frame call
  have saved : ownerSnapshot after = ownerSnapshot before := by rw [frame]; rfl
  have base : after.base = before.base := by rw [frame]
  have table : fmLook after.local.contents = fmLook before.local.contents := congrArg Prod.fst saved
  refine ⟨?_, saved, base⟩
  have length : (alloc.vec.Vec.len undo.entries).val = undo.entries.val.length := by simp [alloc.vec.Vec.len]
  have restores : (undoOwners (undo.entries.val.drop (alloc.vec.Vec.len undo.entries).val)
      (fmLook before.local.contents), before.len) = ownerSnapshot before := by
    rw [length, List.drop_length]
    rfl
  simp only [OwnerJournaled, undoAt, marksAt, table]
  cases old : before.undo with
  | none =>
    have noSnapshots : snapshots = [] := by simpa only [OwnerJournaled, old] using journaled
    obtain ⟨_, noMarks⟩ := absent old
    rw [noSnapshots, noMarks]
    exact ⟨List.pairwise_singleton _ _, .cons ⟨by exact Nat.le_of_eq length, restores⟩ .nil⟩
  | some original =>
    obtain ⟨ordered, hs⟩ : _ ∧ _ := by simpa only [OwnerJournaled, old] using journaled
    have originalAt := present original old
    subst original
    have bounds := forall₂_left (fun _ _ proof => proof.1) hs
    refine ⟨List.pairwise_append.mpr ⟨ordered, List.pairwise_singleton _ _, ?_⟩,
      forall₂_snoc_intro ⟨by exact Nat.le_of_eq length, restores⟩ hs⟩
    intro a inPrefix b last
    rcases List.mem_singleton.mp last with rfl
    exact length.symm ▸ bounds a inPrefix

theorem owner_journal_commit {before after : storage.packed.OwnerMap}
    {snapshots : List OwnerSnapshot} {saved : OwnerSnapshot}
    (journaled : OwnerJournaled before (snapshots ++ [saved])) (call : before.commit = Result.ok after) :
    OwnerJournaled after snapshots ∧ ownerSnapshot after = ownerSnapshot before ∧ after.base = before.base := by
  obtain ⟨frame, undo, undoAt, closed⟩ := Layered.Session.owner_commit_frame call
  have saved : ownerSnapshot after = ownerSnapshot before := by rw [frame]; rfl
  have base : after.base = before.base := by rw [frame]
  have table : fmLook after.local.contents = fmLook before.local.contents := congrArg Prod.fst saved
  obtain ⟨ordered, hs⟩ : _ ∧ _ := by simpa only [OwnerJournaled, undoAt] using journaled
  obtain ⟨prior, last, marks, owners, _⟩ := forall₂_snoc hs
  refine ⟨?_, saved, base⟩
  have kept : undo.checkpoints.val.dropLast = prior := by rw [marks, List.dropLast_concat]
  rcases closed with ⟨empty, afterUndo⟩ | ⟨newMarks, _, newMarksAt, afterUndo⟩
  · have priorEmpty : prior = [] := kept.symm.trans empty
    have emptySnapshots : snapshots = [] := by
      rw [priorEmpty] at owners
      cases owners
      rfl
    simp only [OwnerJournaled, afterUndo, emptySnapshots]
  · rw [OwnerJournaled, afterUndo]
    simp only [newMarksAt, kept, table]
    exact ⟨(List.pairwise_append.mp (marks ▸ ordered)).1, owners⟩

private theorem owner_insert_frame {before after : storage.packed.OwnerMap} {key : U32} {slot : OwnerSlot}
    (call : before.insert key slot = Result.ok after) :
    after.base = before.base ∧
    match before.undo with
    | none => after.undo = none
    | some undo =>
      fmLook after.local.contents = Function.update (fmLook before.local.contents) key (some slot) ∧
      ∃ entries : alloc.vec.Vec (U32 × Option OwnerSlot),
        after.undo = some { undo with entries } ∧
        entries.val = undo.entries.val ++ [(key, fmLook before.local.contents key)] := by
  unfold storage.packed.OwnerMap.insert at call
  obtain ⟨route, routed, call⟩ := bind_eq_ok call
  cases route with
  | inr out =>
    cases Result.ok_injective call
    split at routed
    · dsimp only at routed
      split at routed
      · rename_i unmarked
        obtain ⟨⟨_, localMap⟩, _, routed⟩ := bind_eq_ok routed
        cases Result.ok_injective routed
        have absent : before.undo = none := by simpa [core.option.Option.is_none] using unmarked
        simp [absent]
      · cases Result.ok_injective routed
    · cases Result.ok_injective routed
  | inl proceed =>
    cases proceed
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨old, _⟩, inserted, call⟩ := bind_eq_ok call
    split at call
    · rename_i absent
      cases Result.ok_injective call
      simp [absent]
    · rename_i undo present
      obtain ⟨entries, pushed, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨update, original⟩ := hm_insert _ _ _ lawfulEq_u32 inserted
      simp only [present]
      exact ⟨trivial, update, entries, rfl, by rw [vec_push_val pushed, original]⟩

/-- Writing an owner appends the previous local binding to the active undo log. -/
theorem owner_journal_insert {before after : storage.packed.OwnerMap} {key : U32} {slot : OwnerSlot}
    {snapshots : List OwnerSnapshot} (journaled : OwnerJournaled before snapshots)
    (call : before.insert key slot = Result.ok after) : OwnerJournaled after snapshots ∧ after.base = before.base := by
  obtain ⟨base, updated⟩ := owner_insert_frame call
  cases prior : before.undo with
  | none =>
    simp only [prior] at updated
    simpa only [OwnerJournaled, prior, updated] using And.intro journaled base
  | some undo =>
    rw [prior] at updated
    obtain ⟨mapAt, entries, undoAt, entriesAt⟩ := updated
    obtain ⟨ordered, snapshotsAt⟩ : _ ∧ _ := by simpa only [OwnerJournaled, prior] using journaled
    rw [OwnerJournaled, undoAt]
    refine ⟨⟨ordered, snapshotsAt.imp fun mark saved restores => ?_⟩, base⟩
    refine ⟨?_, ?_⟩
    · change mark.1.val ≤ entries.val.length
      rw [entriesAt, List.length_append]
      omega
    · change (undoOwners (entries.val.drop mark.1.val) (fmLook after.local.contents), mark.2) = saved
      rw [entriesAt, List.drop_append_of_le_length restores.1, undoOwners_append, mapAt]
      simpa [undoOwners] using restores.2

/-- A registration writes at most one owner, so it keeps all open owner snapshots and the shared base. -/
private theorem register_owner_journal {before after : parse.views.ModuleViews} {key display : U32}
    {environment : env.Environment} {flag : Bool} {snapshots : List OwnerSnapshot}
    (call : before.register key display environment = Result.ok (flag, after))
    (prior : OwnerJournaled before.owners snapshots) :
    OwnerJournaled after.owners snapshots ∧ after.owners.base = before.owners.base := by
  unfold parse.views.ModuleViews.register at call
  unwind call
  all_goals cases Result.ok_injective call
  all_goals first
    | exact ⟨prior, rfl⟩
    | exact owner_journal_insert prior ‹storage.packed.OwnerMap.insert _ _ _ = _›

/-- A registration sequence inside a transaction keeps all open owner snapshots. -/
theorem OwnerRegistrations.journal {before after : parse.views.ModuleViews} {keys : List U32}
    {snapshots : List OwnerSnapshot} (run : OwnerRegistrations keys before after)
    (prior : OwnerJournaled before.owners snapshots) :
    OwnerJournaled after.owners snapshots ∧ after.owners.base = before.owners.base := by
  induction run with
  | nil => exact ⟨prior, rfl⟩
  | cons write _ ih =>
    obtain ⟨journaled, base⟩ := register_owner_journal write prior
    obtain ⟨journaled', base'⟩ := ih journaled
    exact ⟨journaled', base'.trans base⟩

/-- The owner rollback restores exactly the signed checkpoint's earlier map and count. -/
theorem owner_journal_rollback {before after : storage.packed.OwnerMap}
    {snapshots : List OwnerSnapshot} {saved : OwnerSnapshot}
    (journaled : OwnerJournaled before (snapshots ++ [saved]))
    (call : before.rollback = Result.ok after) :
    OwnerJournaled after snapshots ∧ ownerSnapshot after = saved ∧ after.base = before.base := by
  unfold storage.packed.OwnerMap.rollback at call
  cases undoAt : before.undo with
  | none => simp [OwnerJournaled, undoAt] at journaled
  | some undo =>
    obtain ⟨monotone, savedAt⟩ : _ ∧ _ := by simpa only [OwnerJournaled, undoAt] using journaled
    obtain ⟨prior, ⟨position, oldLen⟩, stack, earlier, restores⟩ := forall₂_snoc savedAt
    rw [undoAt] at call
    obtain ⟨⟨item, kept⟩, popped, call⟩ := bind_eq_ok call
    obtain ⟨prefixAt, itemAt⟩ := vec_pop_last popped
    rw [stack, List.dropLast_concat] at prefixAt
    rw [stack, List.getLast?_concat] at itemAt
    subst item
    simp only [core.option.Option.expect, ofOption, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
    obtain ⟨⟨table, finalUndo⟩, rollback, call⟩ := bind_eq_ok call
    obtain ⟨tableAt, entriesAt, marksAt⟩ :=
      owner_rollback_loop position _ _ _ rollback restores.1
    have remainingMarks : finalUndo.checkpoints.val = prior := by
      rw [marksAt]
      exact prefixAt
    have earlierOrder := List.pairwise_append.mp (stack ▸ monotone)
    have remaining : List.Forall₂ (fun p old => p.1.val ≤ finalUndo.entries.val.length ∧
        (undoOwners (finalUndo.entries.val.drop p.1.val) (fmLook table.contents), p.2) = old) prior snapshots := by
      refine earlier.imp_of_mem fun p inPrefix old _ related => ?_
      have beforeMark := earlierOrder.2.2 p inPrefix (position, oldLen) (by simp)
      refine ⟨?_, ?_⟩
      · rw [entriesAt, List.length_take]
        exact Nat.le_min.mpr ⟨beforeMark, beforeMark.trans restores.1⟩
      · rw [entriesAt, tableAt, ← undoOwners_append, drop_take_append _ beforeMark restores.1]
        exact related.2
    have restored : (fmLook table.contents, oldLen) = saved := by rw [tableAt]; exact restores.2
    obtain ⟨empty, tested, call⟩ := bind_eq_ok call
    have noMarks : empty = prior.isEmpty := by
      simp only [alloc.vec.Vec.is_empty, remainingMarks] at tested
      exact (Result.ok_injective tested).symm
    subst empty
    cases prior with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at call
      cases Result.ok_injective call
      cases earlier
      exact ⟨rfl, restored, rfl⟩
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at call
      cases Result.ok_injective call
      exact ⟨by simpa only [OwnerJournaled, remainingMarks] using And.intro earlierOrder.1 remaining, restored, rfl⟩

theorem owner_snapshot_lookup {saved returned : storage.packed.OwnerMap}
    (snapshot : ownerSnapshot returned = ownerSnapshot saved) (base : returned.base = saved.base) (key : U32) :
    storage.packed.OwnerMap.lookup_entry returned key = storage.packed.OwnerMap.lookup_entry saved key := by
  have table : fmLook returned.local.contents = fmLook saved.local.contents := congrArg Prod.fst snapshot
  have read (owners : storage.packed.OwnerMap) :
      std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 owners.local key =
        Result.ok (fmLook owners.local.contents key) := by
    exact hashmap_get _ _ _ (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl)
      _ lawfulEq_u32 owners.local key
  unfold storage.packed.OwnerMap.lookup_entry
  rw [read returned, read saved, table, base]

end Layered.Check.ModuleCodec
