module

public import LeapRefinement.Host.FineReplies
public import LeapRefinement.Host.RunReadsWithin

/-! (B) at `pagesGet` in a session run: by `Run.noSuperAlloc` (from `EntryReadsWithin`), no super `OnceLock` cell is
ever allocated, so none exists at any state, no fine `Pages::get` returns, and no realized cursor on any activation
prefix holds a `pagesGet` reply. -/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Result Kernel Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated

/-- No super `OnceLock` entry exists. -/
def SuperNone {p : Nat} (s : CellState p) : Prop :=
  ∀ k c, s.onceLocks.entries k .super c = none

theorem OnceLockState.set_page_super {p : Nat} (s : OnceLockState p) (k : PageRecordKind) (id : Nat)
    (v : Option (OnceLockCell p (OnceLockLevel.page.Value k))) (k' : PageRecordKind) (c : Nat) :
    (s.set k .page id v).entries k' .super c = s.entries k' .super c := by
  unfold OnceLockState.set
  by_cases hk : k' = k
  · subst hk; simp
  · simp [hk]

theorem OnceLockState.alloc_page_super {p : Nat} (s : OnceLockState p) (k : PageRecordKind) (k' : PageRecordKind)
    (c : Nat) : (s.alloc k .page).entries k' .super c = s.entries k' .super c := by
  unfold OnceLockState.alloc
  exact OnceLockState.set_page_super _ _ _ _ _ _

private theorem superNone_of_onceLocks_eq {p : Nat} {s t : CellState p}
    (h : t.onceLocks = s.onceLocks) (hs : SuperNone s) : SuperNone t := by
  intro k c
  rw [h]
  exact hs k c

private theorem siteEffect_superNone {p : Nat} {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {s t : CellState p} {r : ReplyAt Generated.signature} {preds : List Nat}
    (heff : SiteEffect owner tls pos s r t preds)
    (hnot : ∀ k a v tk, r ≠ ⟨.onceLockNew k .super, a, v, tk⟩)
    (hs : SuperNone s) : SuperNone t := by
  obtain ⟨site, arg, val, tk⟩ := r
  cases site with
  | onceLockNew k0 lv =>
    cases lv with
    | super => exact absurd rfl (hnot k0 arg val tk)
    | page =>
      have h := congrArg CellState.onceLocks heff.2.1
      intro k c
      rw [h, OnceLockState.alloc_page_super]
      exact hs k c
  | onceLockGetMut _ =>
    obtain ⟨h1, -⟩ := heff
    rw [hs] at h1
    cases h1
  | onceLockGetMutBack _ =>
    obtain ⟨-, ⟨_, h1⟩, -⟩ := heff
    rw [hs] at h1
    cases h1
  | onceLockTake _ =>
    have h := congrArg CellState.onceLocks heff.2.2.1
    intro k c
    rw [h, OnceLockState.set_page_super]
    exact hs k c
  | localKeyGet | atomicBoolLoad | exclusive _ | vecCapacity _ | hintTailCapacity | cacheCapacity
  | onceLockGetOrInit _ _ | channelNew _ =>
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks heff.2.1) hs
  | atomicUpdate | mappedAligned | storeSize | decodedBytes _
  | arcStrongCount _ | arcPtrEqImage
  | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
  | catchWorker_parse_Input_recheck_0 =>
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks heff.1) hs
  | mutexNew m =>
    cases m with
    | idle =>
      rcases heff.1 with ⟨_, ht⟩ | ⟨_, ht⟩ <;>
        exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
    | _ => exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks heff.2.1) hs
  | mutexLock _ =>
    obtain ⟨_, _, _, _, -, -, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | mutexUnlock _ =>
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | mutexIntoInner =>
    obtain ⟨_, -, -, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | send _ =>
    obtain ⟨_, _⟩ := arg
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | recv _ =>
    obtain ⟨_, _, -, -, ht⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | senderClone _ =>
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | spawn =>
    obtain ⟨_, _⟩ := arg
    cases val with
    | Ok _ => exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks heff.2.1) hs
    | Err _ => exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks heff.1) hs
  | processId | fileOpen | fileSyncAll | fsRename | removeFile
  | bufNew | bufWriteAll | bufFlush | bufSeek | bufStreamPosition | bufIntoInner =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs

/-- A cell effect that allocates no super cell keeps every super entry absent. -/
theorem cellEffect_superNone {A : ABI} {p pos : Nat} {s t : CellState p} {l : Label A p} {preds : List Nat}
    (heff : CellEffect s l pos t preds)
    (hnot : ∀ k a v tk, l.observation ≠ .returnSite ⟨.onceLockNew k .super, a, v, tk⟩)
    (hs : SuperNone s) : SuperNone t := by
  obtain ⟨act, obs⟩ := l
  cases obs with
  | envFile _ =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | returnSite _ =>
    obtain ⟨_, -, heff⟩ := heff
    exact siteEffect_superNone heff (fun k a v tk h => hnot k a v tk (congrArg Observation.returnSite h)) hs
  | onceLockInit _ _ lv _ _ =>
    obtain ⟨_, -, heff⟩ := heff
    cases lv with
    | super =>
      obtain ⟨h1, -⟩ := heff
      rw [hs] at h1
      cases h1
    | page =>
      have h := congrArg CellState.onceLocks heff.2.1
      intro k c
      rw [h, OnceLockState.set_page_super]
      exact hs k c
  | worker _ _ =>
    obtain ⟨_, -, _, -, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | pushScope _ _ _ _ =>
    obtain ⟨_, -, _, _, -, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | popScope _ | flagWrite _ _ =>
    obtain ⟨_, -, _, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | poll f _ _ =>
    obtain ⟨_, -, heff⟩ := heff
    cases f with
    | allocated _ => exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks heff.2.1) hs
    | never => exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks heff.1) hs
  | dropPublic _ | enterABI _ _ | leaveABI _ _ _ _ | beginSite _ _ _ | draw _ _ _ | leaveThread _
  | beginStagedDrop _ _ | endStagedDrop _ _ | leaveUnwoundSite _ _ _ | leaveUnwoundABI _ _ | leaveUnwoundThread _ =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | enterThread _ =>
    obtain ⟨_, -, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | dropBuffer _ _ =>
    obtain ⟨_, -, _, -, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs
  | unwindMutex _ _ _ =>
    obtain ⟨_, -, _, _, -, -, ht, -⟩ := heff
    exact superNone_of_onceLocks_eq (congrArg CellState.onceLocks ht) hs

/-- The reference row keeps every super entry absent at a label that allocates no super cell. -/
theorem refStep_superNone {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {l : Label A p} (h : RefStep atom pos s l t)
    (hnot : ∀ k a v tk, l.observation ≠ .returnSite ⟨.onceLockNew k .super, a, v, tk⟩) (hs : SuperNone s) :
    SuperNone t := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  split at heff
  · intro k c
    rw [heff.2.2.1]
    exact hs k c
  · exact cellEffect_superNone heff hnot hs

variable {b : BuildIdentity} {H : Host sessionABI}

/-- No label of the run returns a super `OnceLock` allocation. -/
def Run.NoSuperAlloc (r : Run b H) : Prop :=
  ∀ (j : Nat) (hj : j < r.log.length) (owner : Activation r.p) (k : PageRecordKind)
    (a : Generated.Arg (.onceLockNew k .super)) (v : Generated.Reply (.onceLockNew k .super)) (t : Nat),
    r.log[j] ≠ ⟨owner, .returnSite ⟨.onceLockNew k .super, a, v, t⟩⟩

/-- Unconditional certificate: no label of a session run returns a super `OnceLock` allocation. -/
theorem Run.noSuperAlloc (r : Run b H) : r.NoSuperAlloc := by
  intro j hj owner k a v t hl
  exact r.returnSite_readsWithin sessionEntry_noSuperAlloc threadEntry_noSuperAlloc
    siteEntry_noSuperAlloc stagedDropEntry_noSuperAlloc hj hl k rfl

/-- No super `OnceLock` entry exists at any state of a session run. -/
theorem Run.superEntries_none (hH : WellBehavedHost H) (r : Run b H) :
    ∀ m, m ≤ r.log.length → ∀ k c, (r.states m).cells.onceLocks.entries k .super c = none := by
  intro m
  induction m with
  | zero =>
    intro _ k c
    rw [r.start.onceLocks]
    rfl
  | succ m ih =>
    intro hm
    have hml : m < r.log.length := by omega
    refine refStep_superNone (hH.refStep (r.step m hml).cells) ?_ (ih (by omega))
    intro k a v tk heq
    apply r.noSuperAlloc m hml r.log[m].activation k a v tk
    rw [← heq]

/-- A fine `Pages::get` returning on replies none of which is a super `get_or_init` reply of its kind: impossible. Its
body reads the super `get_or_init` before any return. -/
theorem pagesGet_needs_super (k : PageRecordKind) {p : storage.page_cache.Pages k.Elem} {i : Usize}
    {q mid : Cursor Generated.signature} {v : k.Elem}
    (h : (Twin.fineOp (.pagesGet k) (p, i)).eval (Twin.fineOp (.pagesGet k) (p, i)).entry q = ok (v, mid))
    (hq : AllReplies (fun x : ReplyAt Generated.signature =>
      ∀ a w t, x ≠ ⟨.onceLockGetOrInit k .super, a, w, t⟩) q) : False := by
  cases k <;> (
    obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
    obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
    obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
    obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
    obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
    obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
    obtain ⟨a4, mid', hr, -⟩ := FinePages.gbind_ok h
    obtain ⟨t, rfl⟩ := gread_ok hr
    exact hq _ List.mem_cons_self _ _ _ rfl)

/-- No reply an activation consumed in a session run is a super `get_or_init` reply. -/
theorem Run.cursor_noSuperGet (hH : WellBehavedHost H) (r : Run b H) {j : Nat}
    (hj : j ≤ r.log.length) (owner : Activation r.p) :
    AllReplies (fun x : ReplyAt Generated.signature => ∀ k a w t, x ≠ ⟨.onceLockGetOrInit k .super, a, w, t⟩)
      (cursorFor owner (r.log.take j)) := by
  intro x hx k a w t hxe
  subst hxe
  obtain ⟨l, hl, hdr⟩ := List.mem_filterMap.1 hx
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl
  simp only [List.length_take] at hp
  have hpl : p < r.log.length := by omega
  rw [List.getElem_take] at hdr
  have hnone := r.superEntries_none hH p (Nat.le_of_lt hpl)
  have hcell := hH.refStep (r.step p hpl).cells
  generalize hlp : r.log[p] = l at hcell hdr
  obtain ⟨act, obs⟩ := l
  cases obs
  case returnSite rep =>
    simp only [directReply] at hdr
    split at hdr
    · cases hdr
      obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hcell
      split at heff
      · simp [Label.group, Site.group] at *
      · obtain ⟨tls, -, heff⟩ := heff
        obtain ⟨h1, -⟩ := heff
        rw [hnone] at h1
        cases h1
    · cases hdr
  all_goals simp [directReply] at hdr

/-- Unconditional `(B)` at `pagesGet`: no realized cursor on any activation prefix holds a `pagesGet` reply. -/
theorem Run.realized_noPagesGet (hH : WellBehavedHost H) (r : Run b H) {j : Nat}
    (hj : j ≤ r.log.length) (owner : Activation r.p) {cs : Cursor pureSignature} {rest : Cursor Generated.signature}
    (hreal : RealizedBy Twin.fineOp (cursorFor owner (r.log.take j)) cs rest) :
    AllReplies (fun x : ReplyAt pureSignature => ∀ k, x.site ≠ .pagesGet k) cs := by
  refine RealizedBy.allReplies (fun key a q v mid run hq t k' hk => ?_) hreal (r.cursor_noSuperGet hH hj owner)
  cases hk
  obtain ⟨p, i⟩ := a
  exact pagesGet_needs_super k' run (fun x hx => hq x hx k')

end Leap.EndStatement
