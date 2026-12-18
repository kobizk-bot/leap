module

public import LeapRefinement.Host.RunReadsWithin
public import LeapRefinement.Host.SessionDraws
public import LeapRefinement.Host.SessionPoolBody

/-!
# Unwinding, destructor ordering, and staging-lock witnesses

Structural invariants and concrete end-to-end replay witnesses for the fine-host unwinding and
staging-lock amendment:

1. **Structural invariants**:
   - `mutex_exclusive_by_activation` and `inner_child_cannot_release_outer_guard`: `Mutex.holder`
     is keyed by `(lane, ticket)`, so no other activation (including an inner caught child on the
     same lane) can acquire or release a guard owned by a surviving activation.
   - `staging_unlock_requires_clean_drops` and `staging_unwind_requires_clean_drops`: releasing the
     `.staging` guard (normally or on unwind) requires no `.staged` or `.bufWriter` drop token to
     remain in the frame.
   - `bufWriteAll_err_preserves_binding` and `bufIntoInner_err_preserves_binding`: returning error
     rows preserve the `(buffer → handle → inode)` identity, and `dropBuffer` preserves all paths
     and all other inodes.
   - `moved_handle_stays_consumed_after_unwind` and `unwound_handle_banned_by_caller`: moved handles
     remain non-live after `leaveUnwoundABI`, and `NoReuseAfterUnwind` excludes reusing or dropping
     any handle passed to an unwound call.
   - `Run.stagedDrop_in_parent_span`: every pinned `Staged::drop` child activation executes strictly
     inside its parent activation's unwinding span while `.staged path` sits in the parent's
     `drops`, so its parent cannot release the `.staging` guard or leave until `endStagedDrop`.

2. **Concrete end-to-end replay witnesses** (over `refHost`, hence `WellBehavedHost`, with
   `WellBehavedCaller` and `ProcessStart`):
   - `witness_encode_err`: `bufWriteAll` returns `Err` (preserving `(b, h, inode)` across partial
     write / cursor change) → `dropBuffer` → `removeFile` → `mutexUnlock .staging` → `leaveABI`.
   - `witness_intoInner_err`: `bufIntoInner` returns `Err` (`IntoInnerError` retains `.bufWriter`
     token and `(b, h, inode)`) → `dropBuffer` before `removeFile` → `mutexUnlock .staging` → `leaveABI`.
   - `witness_unwind_write_staged_then_resumed_call`: unwind inside `write_staged` runs
     `dropBuffer` → `beginStagedDrop` → extracted `Staged::drop` (`removeFile`) → `endStagedDrop`
     (resuming still-unwinding parent) → `unwindMutex .staging` → `leaveUnwoundABI`, followed on
     the **same lane** by a resumed call on a fresh handle that re-acquires the poisoned
     `.staging` mutex (`Err` / `PoisonError::into_inner`) and returns normally.
   - `witness_empty_drops_unwind_then_resumed_call_session`: on `sessionABI`, a caught panic with
     an **empty drop stack and no earlier unwind label** (`enterABI` → `leaveUnwoundABI`), followed
     immediately on the **same lane** by another call; `OpenCalls` and `OpenPublic` close cleanly
     and `projectLeaveReturns` omits the unwound call.
-/

@[expose] public section

namespace Leap.Host.UnwindWitnesses

open Aeneas Aeneas.Std Result Kernel Leap.Statement Leap.Host Leap.Host.Generated Leap.Host.Occurrence
open Leap.EndStatement Leap.Refinement.Fixpoint

/-! ### 1. Structural invariants -/

/-- A held mutex cannot be acquired or released by any distinct activation (including an inner
caught child activation on the same lane with a different invocation ticket). -/
theorem mutex_exclusive_by_activation {p : Nat} {α : Type} {cell : Mutex p α}
    {act act' : ResourceId p .lane × ResourceId p .invocation} {lp : Bool}
    (hheld : cell.holder = some (act, lp)) (hne : act' ≠ act)
    (panicking : Bool) (pos : Nat) (poison : Bool) (val : α) :
    cell.acquire act' panicking = none ∧ cell.release act' pos poison val = none := by
  simp [Mutex.acquire, Mutex.release, hheld, Ne.symm hne]

/-- Corollary: an inner child activation `(L, tChild)` on the same lane `L` as its surviving outer
caller `(L, tParent)` (`tChild ≠ tParent`) cannot release the outer caller's guard. -/
theorem inner_child_cannot_release_outer_guard {p : Nat} {α : Type} {cell : Mutex p α}
    {L : ResourceId p .lane} {tParent tChild : ResourceId p .invocation} {lp : Bool}
    (hheld : cell.holder = some ((L, tParent), lp)) (hne : tChild ≠ tParent)
    (pos : Nat) (poison : Bool) (val : α) :
    cell.release (L, tChild) pos poison val = none :=
  (mutex_exclusive_by_activation hheld (fun h => hne (congrArg Prod.snd h)) false pos poison val).2

/-- Releasing `.staging` via a normal `mutexUnlock` requires no `.staged` or `.bufWriter` token
to remain in the resuming frame's `drops`. -/
theorem staging_unlock_requires_clean_drops {drops drops' : List DropItem}
    {arg : Generated.Arg (.mutexUnlock .staging)} {tk : Nat}
    (hup : UpdateDrops drops ⟨.mutexUnlock .staging, arg, (), tk⟩ drops') :
    RemoveOne (.guard .staging arg.cell) drops drops' ∧
    ∀ d ∈ drops', d.isStagedOrBuf = false :=
  ⟨hup.1, hup.2 rfl⟩

/-- Releasing `.staging` via `unwindMutex` requires no `.staged` or `.bufWriter` token to remain
in the unwinding frame's `drops`. -/
theorem staging_unwind_requires_clean_drops {A p} {code : CodeTable A} {owner : Activation p}
    {n next : Nat} {stack after : List (Saved code p)} {cid : Nat}
    (step : BracketStep code owner n stack (some (.unwindMutex .staging cid)) next after) :
    ∃ ancestor e f u drops drops' rest,
      stack = ⟨owner, ancestor, e, f, u, drops⟩ :: rest ∧
      after = ⟨owner, ancestor, e, f, true, drops'⟩ :: rest ∧
      RemoveOne (.guard .staging cid) drops drops' ∧
      ∀ d ∈ drops', d.isStagedOrBuf = false := by
  generalize hop : (some (.unwindMutex .staging cid) : Option (Bracket A p)) = op at step
  cases step with
  | unwindMutex hrem hst =>
    cases hop
    exact ⟨_, _, _, _, _, _, _, rfl, rfl, hrem, hst rfl⟩
  | _ => cases hop

/-- A failing `bufWriteAll` preserves the `(buffer → handle)` and `(handle → inode)` bindings, and
a subsequent `dropBuffer` preserves all paths and every other inode. -/
theorem bufWriteAll_err_preserves_binding {fs fs₁ fs₂ : FileState}
    {w w' : alloc.io.buffered.bufwriter.BufWriter std.fs.File} {data : Slice U8} {err : core.io.error.Error}
    {fh : FileHandle} {pending : List U8}
    (hbuf : fs.buffers w.buffer = some (w.inner.handle, pending))
    (hh : fs.handles w.inner.handle = some fh)
    (herr : FileEffect .bufWriteAll (w, data) (.Err err, w') fs fs₁)
    (hdrop : FileState.dropBuffer fs₁ fs₂ w.buffer w.inner.handle) :
    (∃ p', fs₁.buffers w.buffer = some (w.inner.handle, p')) ∧
    (∃ fh₁, fs₁.handles w.inner.handle = some fh₁ ∧ fh₁.inode = fh.inode) ∧
    fs₂.paths = fs.paths ∧
    ∀ i, i ≠ fh.inode → fs₂.inodes i = fs.inodes i := by
  obtain ⟨hagr, hbind⟩ := herr
  obtain ⟨p', hp'⟩ := hbind.1 w.inner.handle pending hbuf
  obtain ⟨fh₁, hfh₁, hin₁⟩ := hbind.2 fh hh
  have hpaths₁ : fs₁.paths = fs.paths := funext fun q => hagr.1 q (by simp)
  have hpaths₂ : fs₂.paths = fs₁.paths := FileState.dropBuffer_preserves_paths hdrop
  refine ⟨⟨p', hp'⟩, ⟨fh₁, hfh₁, hin₁⟩, hpaths₂.trans hpaths₁, fun i hne => ?_⟩
  have h1 : fs₂.inodes i = fs₁.inodes i :=
    FileState.dropBuffer_preserves_other_inodes hfh₁ (hin₁ ▸ hne) hdrop
  have h2 : fs₁.inodes i = fs.inodes i :=
    hagr.2.1 i (by simp [FileState.inodeOf, hh, hne])
  exact h1.trans h2

/-- A failing `bufIntoInner` preserves `(buffer → handle → inode)` and keeps `.bufWriter` in
`drops` (via `UpdateDrops`), so a subsequent `dropBuffer` flushes only that inode and leaves all
paths and other inodes intact. -/
theorem bufIntoInner_err_preserves_binding {fs fs₁ fs₂ : FileState}
    {w : alloc.io.buffered.bufwriter.BufWriter std.fs.File}
    {err : alloc.io.buffered.IntoInnerError (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {fh : FileHandle} {pending : List U8} {drops drops' : List DropItem} {tk : Nat}
    (hbuf : fs.buffers w.buffer = some (w.inner.handle, pending))
    (hh : fs.handles w.inner.handle = some fh)
    (herr : FileEffect .bufIntoInner w (.Err err) fs fs₁)
    (hup : UpdateDrops drops ⟨.bufIntoInner, w, .Err err, tk⟩ drops')
    (hdrop : FileState.dropBuffer fs₁ fs₂ w.buffer w.inner.handle) :
    drops' = drops ∧
    (∃ p', fs₁.buffers w.buffer = some (w.inner.handle, p')) ∧
    (∃ fh₁, fs₁.handles w.inner.handle = some fh₁ ∧ fh₁.inode = fh.inode) ∧
    fs₂.paths = fs.paths ∧
    ∀ i, i ≠ fh.inode → fs₂.inodes i = fs.inodes i := by
  obtain ⟨hagr, hbind⟩ := herr
  obtain ⟨p', hp'⟩ := hbind.1 w.inner.handle pending hbuf
  obtain ⟨fh₁, hfh₁, hin₁⟩ := hbind.2 fh hh
  have hpaths₁ : fs₁.paths = fs.paths := funext fun q => hagr.1 q (by simp)
  have hpaths₂ : fs₂.paths = fs₁.paths := FileState.dropBuffer_preserves_paths hdrop
  refine ⟨hup, ⟨p', hp'⟩, ⟨fh₁, hfh₁, hin₁⟩, hpaths₂.trans hpaths₁, fun i hne => ?_⟩
  have h1 : fs₂.inodes i = fs₁.inodes i :=
    FileState.dropBuffer_preserves_other_inodes hfh₁ (hin₁ ▸ hne) hdrop
  have h2 : fs₁.inodes i = fs.inodes i :=
    hagr.2.1 i (by simp [FileState.inodeOf, hh, hne])
  exact h1.trans h2

/-- A handle moved into a call that leaves via `leaveUnwoundABI` (with no subsequent `leaveABI`
re-creating it) is not `Live`. -/
theorem moved_handle_stays_consumed_after_unwind {A : ABI} {p : Nat} (D : HandleDiscipline A)
    {pre mid post : List (Label A p)} {act : Activation p} {c : A.Call} {args : A.Args c} {h : A.Drop}
    (hmoved : (h, .moved) ∈ D.uses c)
    (hnoNew : ∀ l ∈ mid ++ post, ∀ c' args' ret' out',
      l.observation = .leaveABI c' args' ret' out' → h ∉ D.returned c' ret') :
    ¬ Live D (pre ++ ⟨act, .enterABI c args⟩ :: (mid ++ ⟨act, .leaveUnwoundABI c args⟩ :: post)) h := by
  intro ⟨p₁, l, p₂, heq, ⟨c', args', ret', out', hobs, hret⟩, hsurv⟩
  have hlen : p₁.length < pre.length ∨ p₁.length = pre.length ∨ pre.length < p₁.length := by omega
  rcases hlen with hlt | heql | hgt
  · have hmem : ⟨act, .enterABI c args⟩ ∈ p₂ := by
      have hget := congrArg (fun xs => xs[pre.length]?) heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hget
      simp only [Nat.sub_self, List.getElem?_cons_zero] at hget
      rw [List.getElem?_append_right (by omega)] at hget
      cases hd : pre.length - p₁.length with
      | zero => omega
      | succ k =>
        rw [hd, List.getElem?_cons_succ] at hget
        exact List.mem_of_getElem? hget.symm
    exact (hsurv _ hmem).2 c args rfl hmoved
  · have hget := congrArg (fun xs => xs[pre.length]?) heq
    rw [List.getElem?_append_right (Nat.le_refl _)] at hget
    simp only [Nat.sub_self, List.getElem?_cons_zero] at hget
    rw [← heql, List.getElem?_append_right (Nat.le_refl _)] at hget
    simp only [Nat.sub_self, List.getElem?_cons_zero] at hget
    have hl : l = ⟨act, .enterABI c args⟩ := Option.some.inj hget.symm
    rw [hl] at hobs; cases hobs
  · have hget := congrArg (fun xs => xs[p₁.length]?) heq
    rw [List.getElem?_append_right (by omega)] at hget
    cases hd : p₁.length - pre.length with
    | zero => omega
    | succ k =>
      rw [hd, List.getElem?_cons_succ] at hget
      rw [List.getElem?_append_right (Nat.le_refl _)] at hget
      simp only [Nat.sub_self, List.getElem?_cons_zero] at hget
      have hmem : l ∈ mid ++ ⟨act, .leaveUnwoundABI c args⟩ :: post := List.mem_of_getElem? hget
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hnoNew l (List.mem_append_left _ h1) c' args' ret' out' hobs hret
      · rcases List.mem_cons.mp h2 with rfl | h3
        · cases hobs
        · exact hnoNew l (List.mem_append_right _ h3) c' args' ret' out' hobs hret

/-- Under `WellBehavedCaller`, any handle in `D.retiredOnUnwind c` (the affected receiver `Input`)
of an activation that leaves via `leaveUnwoundABI` cannot be passed to any later `enterABI` call;
dropping live borrowed handles (such as a shared `Checkpoint` token or the retired `Input` itself)
remains admitted. -/
theorem unwound_handle_banned_by_caller {A : ABI} {p : Nat} {D : HandleDiscipline A}
    {pre post : List (Label A p)} {act : Activation p} {c : A.Call} {args : A.Args c}
    (hc : WellBehavedCaller D (pre ++ ⟨act, .leaveUnwoundABI c args⟩ :: post))
    {h : A.Drop} (hu : h ∈ D.retiredOnUnwind c) :
    ∀ l' ∈ post,
      ∀ c' args', l'.observation = .enterABI c' args' → ∀ u', (h, u') ∉ D.uses c' :=
  hc.2.2 pre ⟨act, .leaveUnwoundABI c args⟩ post rfl c args rfl h hu

/-- `stagedDrop`-in-parent-span invariant: along any `Run`, whenever a pinned `Staged::drop` child
activation finishes (`endStagedDrop t path`) at log position `e`, it was opened by its parent
`owner` via `beginStagedDrop t path` at some `b' < e`, and at state `e`, `owner` sits directly
beneath the `stagedDrop` child with `unwinding = true` and `.staged path ∈ owner.drops` (so `owner`
cannot release `.staging` or leave before `e`). -/
theorem Run.stagedDrop_in_parent_span {b : BuildIdentity} {H : Host sessionABI} (r : Run b H)
    {e : Nat} (he : e < r.log.length) {owner : Activation r.p}
    {t : ResourceId r.p .invocation} {path : std.path.PathBuf}
    (hl : r.log[e] = ⟨owner, .endStagedDrop t path⟩) :
    ∃ b' < e,
      r.log[b']? = some ⟨owner, .beginStagedDrop t path⟩ ∧
      ∃ child ancestor ent f pdrops rest,
        (r.states e).activations.stack owner.lane =
          ⟨⟨owner.lane, t⟩, some owner, .stagedDrop path, child, false, []⟩ ::
          ⟨owner, ancestor, ent, f, true, pdrops⟩ :: rest ∧
        DropItem.staged path ∈ pdrops := by
  have hstep := (r.step e he).stack.current
  rw [hl] at hstep
  change BracketStep r.code owner _ _ (some (.endStagedDrop t path)) _ _ at hstep
  generalize hst : (r.states e).activations.stack owner.lane = stack at hstep
  generalize (r.states e).activations.nextTicket = n at hstep
  generalize (r.states (e + 1)).activations.nextTicket = n' at hstep
  generalize (r.states (e + 1)).activations.stack owner.lane = after at hstep
  cases hstep with
  | endStagedDrop _ hrem =>
    obtain ⟨b', hb', hcase⟩ := r.siteFrame_begun e (Nat.le_of_lt he) owner.lane _
      (by rw [hst]; exact List.mem_cons_self) owner rfl
    rcases hcase with ⟨_, _, hent, -⟩ | ⟨path', hent, hlog⟩
    · cases hent
    · cases hent
      obtain ⟨preD, postD, rfl, -⟩ := hrem
      exact ⟨b', hb', hlog, _, _, _, _, _, _, rfl, List.mem_append_right _ List.mem_cons_self⟩

/-! ### 2. Reusable helpers for concrete `BodyPrefix` and `BoundaryReplay` witnesses -/

section ConcreteWitnesses

/-- Lift a `CursorState` along a frame map. -/
private def _root_.Leap.Host.Occurrence.CursorState.map {F G : Type} (φ : F → G) :
    CursorState F → CursorState G
  | .running f => .running (φ f)
  | .waiting f t => .waiting (φ f) t

/-- Any `BodyPrefix` of the continuation `cont v` lifts into the `.inr` branch of `b.bind cont`. -/
private theorem _root_.Leap.Host.Occurrence.BodyPrefix.mapInr {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β} {v : α}
    {s t : CursorState (cont v).Frame} {evs : List BindEvent}
    (h : BodyPrefix (cont v) s evs t) :
    BodyPrefix (b.bind cont) (s.map fun f => .inr ⟨v, f⟩) evs (t.map fun f => .inr ⟨v, f⟩) := by
  induction h with
  | stop => exact .stop _
  | reduce hnext _ ih =>
    exact .reduce (by dsimp [Body.bind]; rw [hnext]; rfl) ih
  | enter hnext _ ih =>
    exact .enter (by dsimp [Body.bind]; rw [hnext]; rfl) ih
  | leave hnext _ ih =>
    exact .leave (by dsimp [Body.bind]; rw [hnext]; rfl) (by simpa [CursorState.map] using ih)

/-- Any `FinishedFrom` of `cont v` lifts into the `.inr` branch of `b.bind cont`. -/
private theorem _root_.Leap.Host.Occurrence.FinishedFrom.mapInr {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β} {v : α} {s : CursorState (cont v).Frame} {out : β}
    (h : FinishedFrom (cont v) s [] out) :
    FinishedFrom (b.bind cont) (s.map fun f => .inr ⟨v, f⟩) [] out := by
  obtain ⟨f, hp, hd⟩ := h
  exact ⟨.inr ⟨v, f⟩, hp.mapInr, by dsimp [Body.bind]; rw [hd]; rfl⟩

private theorem _root_.Leap.Host.Occurrence.BodyPrefix.inr_enter {α β : Type}
    {b : Body Generated.signature α} {cont : α → Body Generated.signature β} {v : α}
    {f g : (cont v).Frame} {t : Nat} {evs : List BindEvent}
    (h : BodyPrefix (cont v) (.running f) evs (.waiting g t)) :
    BodyPrefix (b.bind cont) (.running (.inr ⟨v, f⟩)) evs (.waiting (.inr ⟨v, g⟩) t) :=
  h.mapInr

private theorem _root_.Leap.Host.Occurrence.BodyPrefix.inr_leave {α β : Type}
    {b : Body Generated.signature α} {cont : α → Body Generated.signature β} {v : α}
    {f g : (cont v).Frame} {t : Nat} {evs : List BindEvent}
    (h : BodyPrefix (cont v) (.waiting f t) evs (.running g)) :
    BodyPrefix (b.bind cont) (.waiting (.inr ⟨v, f⟩) t) evs (.running (.inr ⟨v, g⟩)) :=
  h.mapInr

private theorem _root_.Leap.Host.Occurrence.FinishedFrom.inr {α β : Type}
    {b : Body Generated.signature α} {cont : α → Body Generated.signature β} {v : α}
    {f : (cont v).Frame} {out : β}
    (h : FinishedFrom (cont v) (.running f) [] out) :
    FinishedFrom (b.bind cont) (.running (.inr ⟨v, f⟩)) [] out :=
  h.mapInr

private theorem stdMutex_set_staging_eq {p : Nat} (a b : Option (Mutex p Unit)) :
    ((StdMutexState.empty (p := p)).set .staging 0 a).set .staging 0 b =
    (StdMutexState.empty (p := p)).set .staging 0 b := by
  cases h : StdMutexState.empty (p := p)
  simp only [StdMutexState.set]
  congr 1
  funext m id
  by_cases hm : m = .staging
  · subst hm; by_cases hi : id = 0 <;> simp [hi]
  · simp [hm]

private theorem readBind_enter {k : Generated.Site} {a : Generated.Arg k} {β : Type}
    (cont : Generated.Reply k → Body Generated.signature β) (t : Nat) :
    BodyPrefix ((Body.read (σ := Generated.signature) k a).bind cont)
      (.running (.inl none)) [.enter t k a] (.waiting (.inl none) t) :=
  .enter rfl (.stop _)

private theorem readBind_leave {k : Generated.Site} {a : Generated.Arg k} {β : Type}
    (cont : Generated.Reply k → Body Generated.signature β) (v : Generated.Reply k) (t : Nat) :
    BodyPrefix ((Body.read (σ := Generated.signature) k a).bind cont)
      (.waiting (.inl none) t) [.leave ⟨k, a, v, t⟩]
      (.running (.inr ⟨v, (cont v).entry⟩)) :=
  .leave rfl (.reduce rfl (.stop _))

private theorem liftOk_finished {α : Type} (v : α) :
    FinishedFrom (Body.lift (σ := Generated.signature) (ok v)) (.running ()) [] v :=
  ⟨(), .stop _, rfl⟩

/-- The real extracted `stagedDropEntryCode path` (`Body.Kernel.snapshot.Staged.Insts.CoreOpsDropDrop.drop ⟨path, false⟩`)
executes in one `.removeFile path` read and finishes with `⟨path, false⟩`. -/
theorem stagedDropEntryCode_steps {A : ABI} (path : std.path.PathBuf) (t : Nat) :
    ∃ (f_r : (stagedDropEntryCode (A := A) path).body.Frame)
      (res : Generated.Reply .removeFile → (stagedDropEntryCode (A := A) path).body.Frame),
      BodyPrefix (stagedDropEntryCode (A := A) path).body
        (.running (stagedDropEntryCode (A := A) path).body.entry) [.enter t .removeFile path] (.waiting f_r t) ∧
      BodyPrefix (stagedDropEntryCode (A := A) path).body
        (.waiting f_r t) [.leave ⟨.removeFile, path, .Ok (), t⟩] (.running (res (.Ok ()))) ∧
      FinishedFrom (stagedDropEntryCode (A := A) path).body
        (.running (res (.Ok ()))) [] ((stagedDropEntryCode (A := A) path).pack ()) := by
  simp only [stagedDropEntryCode, Body.Kernel.snapshot.Staged.Insts.CoreOpsDropDrop.drop]
  refine ⟨.inl none, fun r => .inr ⟨r, ()⟩,
    readBind_enter (k := .removeFile) _ t,
    readBind_leave (k := .removeFile) _ (.Ok ()) t, ?_⟩
  exact FinishedFrom.mapInr (b := Body.read (σ := Generated.signature) .removeFile path)
    (cont := fun _ => Body.lift (σ := Generated.signature) (ok (⟨path, false⟩ : snapshot.Staged)))
    (v := (.Ok () : Generated.Reply .removeFile))
    (liftOk_finished (⟨path, false⟩ : snapshot.Staged))

/-- A minimal **protocol-level** witness ABI for the staging-lock and buffer-drop protocol
mechanics (distinct from the pinned `sessionEntryCode` / `stagedDropEntryCode` witnesses below and
from the direct production `m6EntryCode (.writeBootstrap ...)` witnesses in
`Layered/Stateful/UnwindWitnessesM6.lean`). -/
inductive WitnessCall where
  | newObj (id : Nat)
  | writeEncodeErr (iid : Nat) (src : std.path.PathBuf) (data : Slice U8)
  | writeIntoInnerErr (iid : Nat) (src : std.path.PathBuf)
  | writeUnwind (iid : Nat) (src : std.path.PathBuf)
  | resumedWrite (iid : Nat)

abbrev witnessABI : ABI where
  State := Nat
  Drop := Nat
  Call := WitnessCall
  Args _ := Unit
  Return
    | .newObj _ => Nat
    | .writeEncodeErr _ _ _ => core.result.Result Unit core.io.error.Error
    | .writeIntoInnerErr _ _ => core.result.Result Unit (alloc.io.buffered.IntoInnerError (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
    | .writeUnwind _ _ => Unit
    | .resumedWrite _ => Unit
  Writeback _ _ _ := Unit

def witnessDiscipline : HandleDiscipline witnessABI where
  uses
    | .newObj _ => []
    | .writeEncodeErr iid _ _ => [(iid, .shared)]
    | .writeIntoInnerErr iid _ => [(iid, .shared)]
    | .writeUnwind iid _ => [(iid, .shared)]
    | .resumedWrite iid => [(iid, .shared)]
  returned
    | .newObj _, iid => [iid]
    | _, _ => []
  retiredOnUnwind
    | .newObj _ => []
    | .writeEncodeErr iid _ _ => [iid]
    | .writeIntoInnerErr iid _ => [iid]
    | .writeUnwind iid _ => [iid]
    | .resumedWrite iid => [iid]

def witnessPublicOps (p : Nat) : PublicOps witnessABI p where
  enter _ _ _ c _ (st : Nat) :=
    match c with
    | .newObj id => if id = st then some st else none
    | .writeEncodeErr iid _ _ | .writeIntoInnerErr iid _ | .writeUnwind iid _ | .resumedWrite iid =>
        if iid < st then some st else none
  leave _ _ c _ ret _ (st : Nat) :=
    match c, ret with
    | .newObj id, (r : Nat) => if id = st ∧ r = st then some (st + 1) else none
    | _, _ => some st
  drop _ _ _ st := some st

def createNewOpts : std.fs.OpenOptions :=
  { readFlag := false, writeFlag := true, createFlag := false, createNewFlag := true,
    truncateFlag := false, appendFlag := false }

abbrev gRead (k : Generated.Site) (a : Generated.Arg k) :
    Body Generated.signature (Generated.Reply k) :=
  Body.read (σ := Generated.signature) k a

/-- Shared staging-lock prefix body for Witnesses 1–3: `mutexNew .staging` → `mutexLock .staging` →
`fileOpen create_new` → `bufNew` → `cont w`. -/
def stagingPrefixBody {α : Type} (src : std.path.PathBuf)
    (errBody : std.sync.poison.mutex.Mutex Unit → core.io.error.Error → Body Generated.signature α)
    (cont : alloc.io.buffered.bufwriter.BufWriter std.fs.File → Body Generated.signature α) :
    Body Generated.signature α :=
  (gRead (.mutexNew .staging) ()).bind fun m =>
  (gRead (.mutexLock .staging) m).bind fun _g =>
  (gRead .fileOpen (src, createNewOpts)).bind fun rf =>
    match rf with
    | .Err e => errBody m e
    | .Ok f => (gRead .bufNew (65536#usize, f)).bind cont

def writeEncodeErrCont (src : std.path.PathBuf) (data : Slice U8)
    (w : alloc.io.buffered.bufwriter.BufWriter std.fs.File) :
    Body Generated.signature (core.result.Result Unit core.io.error.Error × Unit) :=
  (gRead .bufWriteAll (w, data)).bind fun (rw, _w') =>
    match rw with
    | .Ok () => (gRead (.mutexUnlock .staging) ⟨0, ()⟩).bind fun _ => Body.lift (ok (.Ok (), ()))
    | .Err e =>
      (gRead .removeFile src).bind fun _ =>
      (gRead (.mutexUnlock .staging) ⟨0, ()⟩).bind fun _ =>
        Body.lift (ok (.Err e, ()))

def writeEncodeErrBody (src : std.path.PathBuf) (data : Slice U8) :
    Body Generated.signature (core.result.Result Unit core.io.error.Error × Unit) :=
  stagingPrefixBody src
    (fun _m e => (gRead (.mutexUnlock .staging) ⟨0, ()⟩).bind fun _ => Body.lift (ok (.Err e, ())))
    (writeEncodeErrCont src data)

def writeIntoInnerErrCont (src : std.path.PathBuf)
    (w : alloc.io.buffered.bufwriter.BufWriter std.fs.File) :
    Body Generated.signature (core.result.Result Unit (alloc.io.buffered.IntoInnerError (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) × Unit) :=
  (gRead .bufIntoInner w).bind fun ri =>
    match ri with
    | .Ok _ => (gRead (.mutexUnlock .staging) ⟨0, ()⟩).bind fun _ => Body.lift (ok (.Ok (), ()))
    | .Err e =>
      (gRead .removeFile src).bind fun _ =>
      (gRead (.mutexUnlock .staging) ⟨0, ()⟩).bind fun _ =>
        Body.lift (ok (.Err e, ()))

def writeIntoInnerErrBody (src : std.path.PathBuf) :
    Body Generated.signature (core.result.Result Unit (alloc.io.buffered.IntoInnerError (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) × Unit) :=
  stagingPrefixBody src
    (fun _m _ => (gRead (.mutexUnlock .staging) ⟨0, ()⟩).bind fun _ => Body.lift (ok (.Ok (), ())))
    (writeIntoInnerErrCont src)

def writeUnwindCont (_w : alloc.io.buffered.bufwriter.BufWriter std.fs.File) :
    Body Generated.signature (Unit × Unit) :=
  (gRead (.mutexUnlock .staging) ⟨0, ()⟩).bind fun _ => Body.lift (ok ((), ()))

def writeUnwindBody (src : std.path.PathBuf) : Body Generated.signature (Unit × Unit) :=
  stagingPrefixBody src
    (fun _m _ => (gRead (.mutexUnlock .staging) ⟨0, ()⟩).bind fun _ => Body.lift (ok ((), ())))
    writeUnwindCont

def resumedWriteBody : Body Generated.signature (Unit × Unit) :=
  (gRead (.mutexNew .staging) ()).bind fun m =>
  (gRead (.mutexLock .staging) m).bind fun _g =>
  (gRead (.mutexUnlock .staging) ⟨0, ()⟩).bind fun _ =>
    Body.lift (ok ((), ()))

def witnessEntryCode (c : WitnessCall) (_ : Unit) : EntryCode (Entry.abi (A := witnessABI) c ()) :=
  match c with
  | .newObj iid => ⟨_, Body.lift (ok (iid, ())), fun r => (r.1, r.2)⟩
  | .writeEncodeErr _ src data => ⟨_, writeEncodeErrBody src data, fun r => (r.1, r.2)⟩
  | .writeIntoInnerErr _ src => ⟨_, writeIntoInnerErrBody src, fun r => (r.1, r.2)⟩
  | .writeUnwind _ src => ⟨_, writeUnwindBody src, fun r => (r.1, r.2)⟩
  | .resumedWrite _ => ⟨_, resumedWriteBody, fun r => (r.1, r.2)⟩

noncomputable def witnessCode : CodeTable witnessABI
  | .abi c () => witnessEntryCode c ()
  | .site k a => siteEntryCode k a
  | .thread start => threadEntryCode start
  | .stagedDrop path => stagedDropEntryCode path

def wHeap : WorkerHeap 0 := (WorkerHeap.createLane Heap.empty).2
def wLane : ResourceId 0 .lane := (WorkerHeap.createLane Heap.empty).1
def wAct (tk : Nat) : Activation 0 := ⟨wLane, ⟨tk⟩⟩

theorem wHeap_start : HeapAtStart wHeap := HeapAtStart.empty.createLane

theorem wHeap_read : wHeap.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial 0) :=
  Heap.read_allocated _ _ _ _

theorem wHeap_declaring : wHeap.declaring wLane = some (ThreadLocal.initial 0).limits := by
  simp [WorkerHeap.declaring, wHeap_read]

def wBase {A : ABI} (code : CodeTable A) (pub0 : A.State) : Resources code 0 :=
  { «public» := pub0
    cells := { CellState.empty 0 with heap := wHeap }
    stack := fun _ => []
    nextTicket := 0 }

theorem wBase_start {A : ABI} (code : CodeTable A) (pub0 : A.State) :
    ProcessStart (wBase code pub0) pub0 :=
  ⟨rfl, rfl, wHeap_start, rfl, rfl, rfl, rfl, FileState.empty_fresh⟩

def witnessAtom {A : ABI} (log : List (Label A 0)) (preds : Nat → List Nat := fun _ => []) :
    AtomicExecution 0 where
  event pos := (log[pos]?).map fun l => ⟨l.activation.lane, preds pos, l.action⟩
  initial _ := none
  source _ := .initial
  modificationBefore _ _ _ := False

private theorem atom_event_of_all_other {A : ABI} (log : List (Label A 0))
    (preds : Nat → List Nat := fun _ => [])
    (h : ∀ l ∈ log, l.activation.lane = wLane ∧ l.action = .other)
    (i : Nat) (hi : i < log.length) :
    (witnessAtom log preds).event i = some ⟨wLane, preds i, .other⟩ := by
  have ⟨hlane, hact⟩ := h log[i] (List.getElem_mem hi)
  simp [witnessAtom, hi, hlane, hact]

private theorem mkStep {A : ABI} {code : CodeTable A} {ops : PublicOps A 0}
    {log hist : List (Label A 0)} {preds : Nat → List Nat} {s t : Resources code 0} {l : Label A 0}
    (hget : log[hist.length]? = some l)
    (hpub : PublicStep ops hist s l t)
    (hdraw : DrawAt s.cells.draws l t.cells.draws)
    (hcell : CellEffect s.cells l hist.length t.cells (preds hist.length))
    (hnoPoll : ∀ loc src bit, l.observation ≠ .poll loc src bit)
    (hcur : BracketStep code l.activation s.nextTicket (s.stack l.activation.lane)
      l.bracket t.nextTicket (t.stack l.activation.lane))
    (hother : ∀ lane, lane ≠ l.activation.lane → t.stack lane = s.stack lane) :
    BoundaryStep ops (witnessAtom log preds) hist s l t :=
  { publicEffect := hpub
    cells :=
      { draw := hdraw
        heapAndAtomic := ⟨preds hist.length, hcell, by simp [witnessAtom, hget]⟩
        readSource := fun loc src bit h => absurd h (hnoPoll loc src bit) }
    stack := ⟨hcur, hother⟩ }

private def fsAfterOpen (src : std.path.PathBuf) : FileState :=
  { paths := fun q => if q = src.bytes then some 0 else none
    inodes := fun i => if i = 0 then some [] else none
    handles := fun h => if h = 0 then some ⟨0, 0, false⟩ else none
    buffers := fun _ => none
    nextInode := 1, nextHandle := 1, nextBuffer := 0 }

private theorem fsAfterOpen_fresh (src : std.path.PathBuf) : (fsAfterOpen src).Fresh := by
  refine ⟨fun i hi => by dsimp [fsAfterOpen] at hi ⊢; split <;> [omega; rfl],
          fun h hh => by dsimp [fsAfterOpen] at hh ⊢; split <;> [omega; rfl],
          fun _ _ => rfl,
          fun q i h => by dsimp [fsAfterOpen] at h ⊢; split at h <;> cases h; omega,
          fun h fh hh => by dsimp [fsAfterOpen] at hh ⊢; split at hh <;> cases hh; dsimp; omega,
          fun _ _ _ h => by simp [fsAfterOpen] at h⟩

private def fsAfterBufNew (src : std.path.PathBuf) : FileState :=
  { fsAfterOpen src with
    buffers := fun c => if c = 0 then some (0, []) else none
    nextBuffer := 1 }

private theorem fsAfterBufNew_fresh (src : std.path.PathBuf) : (fsAfterBufNew src).Fresh := by
  have hf := fsAfterOpen_fresh src
  refine ⟨hf.1, hf.2.1, fun b hb => by dsimp [fsAfterBufNew] at hb ⊢; split <;> [omega; rfl],
          hf.2.2.2.1, hf.2.2.2.2.1,
          fun b h p hb => by dsimp [fsAfterBufNew, fsAfterOpen] at hb ⊢; split at hb <;> cases hb; omega⟩

private def fsAfterPartialErr (src : std.path.PathBuf) : FileState :=
  { paths := fun q => if q = src.bytes then some 0 else none
    inodes := fun i => if i = 0 then some [1#u8] else none
    handles := fun h => if h = 0 then some ⟨0, 1, false⟩ else none
    buffers := fun c => if c = 0 then some (0, [2#u8]) else none
    nextInode := 1, nextHandle := 1, nextBuffer := 1 }

private theorem fsAfterPartialErr_fresh (src : std.path.PathBuf) : (fsAfterPartialErr src).Fresh := by
  refine ⟨fun i hi => by dsimp [fsAfterPartialErr] at hi ⊢; split <;> [omega; rfl],
          fun h hh => by dsimp [fsAfterPartialErr] at hh ⊢; split <;> [omega; rfl],
          fun b hb => by dsimp [fsAfterPartialErr] at hb ⊢; split <;> [omega; rfl],
          fun q i h => by dsimp [fsAfterPartialErr] at h ⊢; split at h <;> cases h; omega,
          fun h fh hh => by dsimp [fsAfterPartialErr] at hh ⊢; split at hh <;> cases hh; dsimp; omega,
          fun b h p hb => by dsimp [fsAfterPartialErr] at hb ⊢; split at hb <;> cases hb; omega⟩

private theorem fsAfterPartialErr_effect (src : std.path.PathBuf) (data : Slice U8) (err : core.io.error.Error) :
    FileEffect .bufWriteAll (⟨⟨0⟩, 0⟩, data) (.Err err, ⟨⟨0⟩, 0⟩) (fsAfterBufNew src) (fsAfterPartialErr src) := by
  refine ⟨⟨fun p _ => rfl, fun i hi => ?_, fun h hh => ?_, fun b hb => ?_, rfl, rfl, rfl⟩,
          ⟨fun h' p hb => ?_, fun fh hh => ?_⟩⟩
  · have hne : i ≠ 0 := by simpa [fsAfterBufNew, fsAfterOpen, FileState.inodeOf] using hi
    simp [fsAfterPartialErr, fsAfterBufNew, fsAfterOpen, hne]
  · have hne : h ≠ 0 := by simpa using hh
    simp [fsAfterPartialErr, fsAfterBufNew, fsAfterOpen, hne]
  · have hne : b ≠ 0 := by simpa using hb
    simp [fsAfterPartialErr, fsAfterBufNew, hne]
  · simp [fsAfterBufNew] at hb; obtain ⟨rfl, rfl⟩ := hb; exact ⟨[2#u8], rfl⟩
  · simp [fsAfterBufNew, fsAfterOpen] at hh; subst hh; exact ⟨⟨0, 1, false⟩, rfl, rfl⟩

private theorem fsAfterIntoInnerErr_effect (src : std.path.PathBuf)
    (err : alloc.io.buffered.IntoInnerError (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) :
    FileEffect .bufIntoInner ⟨⟨0⟩, 0⟩ (.Err err) (fsAfterBufNew src) (fsAfterPartialErr src) := by
  refine ⟨⟨fun p _ => rfl, fun i hi => ?_, fun h hh => ?_, fun b hb => ?_, rfl, rfl, rfl⟩,
          ⟨fun h' p hb => ?_, fun fh hh => ?_⟩⟩
  · have hne : i ≠ 0 := by simpa [fsAfterBufNew, fsAfterOpen, FileState.inodeOf] using hi
    simp [fsAfterPartialErr, fsAfterBufNew, fsAfterOpen, hne]
  · have hne : h ≠ 0 := by simpa using hh
    simp [fsAfterPartialErr, fsAfterBufNew, fsAfterOpen, hne]
  · have hne : b ≠ 0 := by simpa using hb
    simp [fsAfterPartialErr, fsAfterBufNew, hne]
  · simp [fsAfterBufNew] at hb; obtain ⟨rfl, rfl⟩ := hb; exact ⟨[2#u8], rfl⟩
  · simp [fsAfterBufNew, fsAfterOpen] at hh; subst hh; exact ⟨⟨0, 1, false⟩, rfl, rfl⟩

private def fsAfterDropBufPartial (src : std.path.PathBuf) : FileState :=
  { paths := fun q => if q = src.bytes then some 0 else none
    inodes := fun i => if i = 0 then some [1#u8, 2#u8] else none
    handles := fun h => if h = 0 then some ⟨0, 2, false⟩ else none
    buffers := fun _ => none
    nextInode := 1, nextHandle := 1, nextBuffer := 1 }

private theorem fsAfterDropBufPartial_fresh (src : std.path.PathBuf) : (fsAfterDropBufPartial src).Fresh := by
  refine ⟨fun i hi => by dsimp [fsAfterDropBufPartial] at hi ⊢; split <;> [omega; rfl],
          fun h hh => by dsimp [fsAfterDropBufPartial] at hh ⊢; split <;> [omega; rfl],
          fun _ _ => rfl,
          fun q i h => by dsimp [fsAfterDropBufPartial] at h ⊢; split at h <;> cases h; omega,
          fun h fh hh => by dsimp [fsAfterDropBufPartial] at hh ⊢; split at hh <;> cases hh; dsimp; omega,
          fun _ _ _ h => by simp [fsAfterDropBufPartial] at h⟩

private theorem fsAfterDropBufPartial_drop (src : std.path.PathBuf) :
    FileState.dropBuffer (fsAfterPartialErr src) (fsAfterDropBufPartial src) 0 0 := by
  refine ⟨[2#u8], ⟨0, 1, false⟩,
    { fsAfterDropBufPartial src with buffers := fun c => if c = 0 then some (0, []) else none },
    rfl, rfl, .inr ⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun _ _ => rfl, fun i hi => ?_, fun h hh => ?_, fun b hb => ?_, rfl, rfl, rfl⟩
    · have hne : i ≠ 0 := by simpa using hi
      simp [fsAfterDropBufPartial, fsAfterPartialErr, hne]
    · have hne : h ≠ 0 := by simpa using hh
      simp [fsAfterDropBufPartial, fsAfterPartialErr, hne]
    · have hne : b ≠ 0 := by simpa using hb
      simp [fsAfterPartialErr, hne]
  · intro fh hh; simp [fsAfterPartialErr] at hh; subst hh; exact ⟨⟨0, 2, false⟩, rfl, rfl⟩
  · cases src; simp [fsAfterDropBufPartial]; funext c; by_cases hc : c = 0 <;> simp [hc]

private def fsAfterDropBufEmpty (src : std.path.PathBuf) : FileState :=
  { fsAfterOpen src with nextBuffer := 1 }

private theorem fsAfterDropBufEmpty_fresh (src : std.path.PathBuf) : (fsAfterDropBufEmpty src).Fresh := by
  have hf := fsAfterOpen_fresh src
  exact ⟨hf.1, hf.2.1, fun _ _ => rfl, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩

private theorem fsAfterDropBufEmpty_drop (src : std.path.PathBuf) :
    FileState.dropBuffer (fsAfterBufNew src) (fsAfterDropBufEmpty src) 0 0 := by
  refine ⟨[], ⟨0, 0, false⟩, fsAfterBufNew src, rfl, rfl, .inr ⟨?_, ?_⟩, ?_⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  · intro fh hh; exact ⟨fh, hh, rfl⟩
  · simp [fsAfterDropBufEmpty, fsAfterBufNew, fsAfterOpen]
    funext c; by_cases hc : c = 0 <;> simp [hc]

private def fsAfterRemove (fs : FileState) (src : std.path.PathBuf) : FileState :=
  { fs with paths := fun q => if q = src.bytes then none else fs.paths q }

private theorem fsAfterRemove_fresh {fs : FileState} (hf : fs.Fresh) (src : std.path.PathBuf) :
    (fsAfterRemove fs src).Fresh := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun q i h => ?_, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  dsimp [fsAfterRemove] at h
  split at h
  · cases h
  · exact hf.2.2.2.1 q i h

private noncomputable def smInit : StdMutexState 0 :=
  (StdMutexState.empty (p := 0)).set .staging 0 (some ⟨(), none, false, none⟩)

private noncomputable def smHeld (tk : Nat) (poisoned : Bool) (lastRel : Option Nat) : StdMutexState 0 :=
  (StdMutexState.empty (p := 0)).set .staging 0 (some ⟨(), some ((wLane, ⟨tk⟩), false), poisoned, lastRel⟩)

private noncomputable def smReleased (poisoned : Bool) (pos : Nat) : StdMutexState 0 :=
  (StdMutexState.empty (p := 0)).set .staging 0 (some ⟨(), none, poisoned, some pos⟩)

private def laneStack {A : ABI} {code : CodeTable A} (stk : List (Saved code 0)) :
    ResourceId 0 .lane → List (Saved code 0) :=
  fun l => if l = wLane then stk else []

private theorem laneStack_self {A : ABI} {code : CodeTable A} (stk : List (Saved code 0)) :
    laneStack stk wLane = stk := by simp [laneStack]

private theorem laneStack_other {A : ABI} {code : CodeTable A} (s₁ s₂ : List (Saved code 0))
    (l : ResourceId 0 .lane) (hne : l ≠ wLane) : laneStack s₁ l = laneStack s₂ l := by
  simp [laneStack, hne]

private theorem laneStack_nil {A : ABI} {code : CodeTable A} :
    laneStack (code := code) [] = fun _ => [] :=
  funext fun l => by simp [laneStack]

private theorem primSite_finished {A : ABI} {k : Generated.Site} {a : Generated.Arg k}
    (hk : siteEntryCode (A := A) k a = ⟨Unit, Body.lift (ok ()), fun _ => ()⟩)
    (v : Generated.Reply k) (t : Nat) (hri : returnInputs ⟨k, a, v, t⟩ = []) :
    FinishedFrom (siteEntryCode (A := A) k a).body
      (.running (siteEntryCode (A := A) k a).body.entry)
      (returnInputs ⟨k, a, v, t⟩) ((siteEntryCode (A := A) k a).pack v) := by
  rw [hri, hk]
  exact liftOk_finished ()

/-! #### Witness 4b (on `sessionABI`): empty-drops panic (`enterABI` → `leaveUnwoundABI`) followed
by another call on the **same lane** -/

theorem witness_empty_drops_unwind_then_resumed_call_session (threads : NonZeroUsize) :
    ∃ (code : CodeTable sessionABI) (log : List (Label sessionABI 0)) (now : Resources code 0),
      CodePinned code sessionEntryCode ∧
      ProcessStart (wBase code HostState.empty) HostState.empty ∧
      BoundaryReplay (sessionPublicOps 0) (witnessAtom log) [] (wBase code HostState.empty) log now ∧
      WellBehavedCaller sessionDiscipline log ∧
      OpenCalls (log.take 2) = [] ∧
      OpenPublic (log.take 2) = [] ∧
      projectLeaveReturns log = [] ∧
      log = [
        ⟨wAct 0, .enterABI (.newInput threads) ()⟩,
        ⟨wAct 0, .leaveUnwoundABI (.newInput threads) ()⟩,
        ⟨wAct 1, .enterABI (.newInput threads) ()⟩,
        ⟨wAct 1, .leaveUnwoundABI (.newInput threads) ()⟩
      ] := by
  let code : CodeTable sessionABI := fun e =>
    match e with
    | .abi c args => sessionEntryCode c args
    | .site k a => siteEntryCode k a
    | .thread start => threadEntryCode start
    | .stagedDrop path => stagedDropEntryCode path
  let l0 : Label sessionABI 0 := ⟨wAct 0, .enterABI (.newInput threads) ()⟩
  let l1 : Label sessionABI 0 := ⟨wAct 0, .leaveUnwoundABI (.newInput threads) ()⟩
  let l2 : Label sessionABI 0 := ⟨wAct 1, .enterABI (.newInput threads) ()⟩
  let l3 : Label sessionABI 0 := ⟨wAct 1, .leaveUnwoundABI (.newInput threads) ()⟩
  let log : List (Label sessionABI 0) := [l0, l1, l2, l3]
  let r0 : Resources code 0 := wBase code HostState.empty
  let r1 : Resources code 0 :=
    { r0 with
      stack := laneStack [Saved.start code (wAct 0) none (.abi (.newInput threads) ())]
      nextTicket := 1 }
  let r2 : Resources code 0 := { r0 with stack := laneStack [], nextTicket := 1 }
  let r3 : Resources code 0 :=
    { r0 with
      stack := laneStack [Saved.start code (wAct 1) none (.abi (.newInput threads) ())]
      nextTicket := 2 }
  let r4 : Resources code 0 := { r0 with stack := laneStack [], nextTicket := 2 }
  have s0 : BoundaryStep (sessionPublicOps 0) (witnessAtom log) [] r0 l0 r1 :=
    mkStep rfl ⟨_, wHeap_declaring, by dsimp [sessionPublicOps, sessionArgsAt, r0, r1]; exact ite_eq_left_of_eq_true _ _ (eq_true rfl)⟩ rfl
      ⟨_, wHeap_read, rfl, rfl⟩ (fun _ _ _ h => by cases h)
      (by dsimp only [r0, r1, wBase, l0, wAct, Label.bracket]; rw [laneStack_self]; exact .enter rfl)
      (fun l hl => by dsimp only [r0, r1, wBase, laneStack]; exact ite_eq_right (fun h => (hl h).elim))
  have s1 : BoundaryStep (sessionPublicOps 0) (witnessAtom log) [l0] r1 l1 r2 :=
    mkStep rfl rfl rfl ⟨_, wHeap_read, rfl, rfl⟩ (fun _ _ _ h => by cases h)
      (by dsimp only [r1, r2, l1, wAct, Label.bracket]; rw [laneStack_self, laneStack_self]; exact .leaveUnwoundABI)
      (fun l hl => laneStack_other _ _ l hl)
  have s2 : BoundaryStep (sessionPublicOps 0) (witnessAtom log) [l0, l1] r2 l2 r3 :=
    mkStep rfl ⟨_, wHeap_declaring, by dsimp [sessionPublicOps, sessionArgsAt, r2, r3]; exact ite_eq_left_of_eq_true _ _ (eq_true rfl)⟩ rfl
      ⟨_, wHeap_read, rfl, rfl⟩ (fun _ _ _ h => by cases h)
      (by dsimp only [r2, r3, l2, wAct, Label.bracket]; rw [laneStack_self, laneStack_self]; exact .enter rfl)
      (fun l hl => laneStack_other _ _ l hl)
  have s3 : BoundaryStep (sessionPublicOps 0) (witnessAtom log) [l0, l1, l2] r3 l3 r4 :=
    mkStep rfl rfl rfl ⟨_, wHeap_read, rfl, rfl⟩ (fun _ _ _ h => by cases h)
      (by dsimp only [r3, r4, l3, wAct, Label.bracket]; rw [laneStack_self, laneStack_self]; exact .leaveUnwoundABI)
      (fun l hl => laneStack_other _ _ l hl)
  have hrep : BoundaryReplay (sessionPublicOps 0) (witnessAtom log) [] r0 log r4 :=
    .cons s0 (.cons s1 (.cons s2 (.cons s3 (.nil _ _))))
  have hcaller : WellBehavedCaller sessionDiscipline log := by
    have hsplit : ∀ pre l, pre ++ [l] <+: log →
        (pre = [] ∧ l = l0) ∨ (pre = [l0] ∧ l = l1) ∨
        (pre = [l0, l1] ∧ l = l2) ∨ (pre = [l0, l1, l2] ∧ l = l3) := by
      intro pre l ⟨suf, hsuf⟩
      cases pre with
      | nil => simp [log] at hsuf; exact .inl ⟨rfl, hsuf.1⟩
      | cons a p1 =>
        simp [log] at hsuf; obtain ⟨rfl, hs1⟩ := hsuf
        cases p1 with
        | nil => simp at hs1; exact .inr (.inl ⟨rfl, hs1.1⟩)
        | cons b p2 =>
          simp at hs1; obtain ⟨rfl, hs2⟩ := hs1
          cases p2 with
          | nil => simp at hs2; exact .inr (.inr (.inl ⟨rfl, hs2.1⟩))
          | cons c p3 =>
            simp at hs2; obtain ⟨rfl, hs3⟩ := hs2
            cases p3 with
            | nil => simp at hs3; exact .inr (.inr (.inr ⟨rfl, hs3.1⟩))
            | cons _ _ => simp at hs3
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro pre l hp c args hobs
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hobs; exact ⟨fun _ _ h => by simp [OpenCalls] at h, fun _ _ hu => by cases hu⟩
      · cases hobs
      · cases hobs; exact ⟨fun _ _ h => by simp [OpenCalls, l0, l1] at h, fun _ _ hu => by cases hu⟩
      · cases hobs
    · intro pre l hp h hobs
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hobs
    · intro pre l hp c args ret out hobs
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hobs
    · intro pre l hp _ pre' l' hp' _
      have hsub : pre' ++ [l'] <+: log := List.IsPrefix.trans hp' (List.IsPrefix.trans ⟨[l], rfl⟩ hp)
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hsplit pre' l' hsub with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · intro pre l hp c args hobs
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hobs
      · cases hobs
        exact ⟨by simp [OpenCalls, l0, l1], [], [], rfl, fun _ h => nomatch h⟩
      · cases hobs
      · cases hobs
        exact ⟨by simp [OpenCalls, l0, l1, l2, l3], [l0, l1], [], rfl, fun _ h => nomatch h⟩
    · intro pre l post heq c args hobs h hu
      have hp : pre ++ [l] <+: log := ⟨post, by simpa [List.append_assoc] using heq.symm⟩
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hobs
      · cases hobs; cases hu
      · cases hobs
      · cases hobs; cases hu
  exact ⟨code, log, r4, ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩,
    wBase_start code HostState.empty, hrep, hcaller,
    by simp [log, l0, l1, OpenCalls], by simp [log, l0, l1, OpenPublic, openPublicStep],
    by simp [log, l0, l1, l2, l3, projectLeaveReturns], rfl⟩

/-! ### 3. Concrete `write_bootstrap` witnesses (Witnesses 1, 2, 3+4a, and 4c) -/

section WriteBootstrapWitnesses

private def InnerOnly {A : ABI} (xs : List (Label A 0)) : Prop :=
  ∀ l ∈ xs, l.activation.lane = wLane ∧ l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d

private theorem openCalls_append_inner {A : ABI} {pre xs : List (Label A 0)} (h : InnerOnly xs) :
    OpenCalls (pre ++ xs) = OpenCalls pre := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton ys y ih =>
    rw [← List.append_assoc]
    have hy : y.isABI = false := (h y (List.mem_append_right _ List.mem_cons_self)).2.1
    have hys : InnerOnly ys := fun x hx => h x (List.mem_append_left _ hx)
    have hstep : OpenCalls ((pre ++ ys) ++ [y]) = OpenCalls (pre ++ ys) := by
      unfold OpenCalls
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      cases y with | mk act obs => cases obs <;> simp [Label.isABI] at hy ⊢
    rw [hstep, ih hys]

private theorem openCalls_append_normal {A : ABI} {pre inner : List (Label A 0)} {act : Activation 0}
    {c : A.Call} {args : A.Args c} {ret : A.Return c} {out : A.Writeback c args ret}
    (hopen : OpenCalls pre = []) (hinner : InnerOnly inner) :
    OpenCalls (pre ++ (⟨act, .enterABI c args⟩ :: inner ++ [⟨act, .leaveABI c args ret out⟩])) = [] := by
  rw [show pre ++ (⟨act, .enterABI c args⟩ :: inner ++ [⟨act, .leaveABI c args ret out⟩]) =
      ((pre ++ [⟨act, .enterABI c args⟩]) ++ inner) ++ [⟨act, .leaveABI c args ret out⟩] by simp [List.append_assoc]]
  have h1 : OpenCalls ((pre ++ [⟨act, .enterABI c args⟩]) ++ inner) = [(act, c)] := by
    rw [openCalls_append_inner hinner]
    unfold OpenCalls
    rw [List.foldl_append, show pre.foldl _ [] = OpenCalls pre from rfl, hopen]
    rfl
  unfold OpenCalls
  rw [List.foldl_append]
  change List.foldl _ (OpenCalls ((pre ++ [⟨act, .enterABI c args⟩]) ++ inner))
    ([⟨act, .leaveABI c args ret out⟩] : List (Label A 0)) = []
  rw [h1]
  simp

private theorem openCalls_append_unwound {A : ABI} {pre inner : List (Label A 0)} {act : Activation 0}
    {c : A.Call} {args : A.Args c}
    (hopen : OpenCalls pre = []) (hinner : InnerOnly inner) :
    OpenCalls (pre ++ (⟨act, .enterABI c args⟩ :: inner ++ [⟨act, .leaveUnwoundABI c args⟩])) = [] := by
  rw [show pre ++ (⟨act, .enterABI c args⟩ :: inner ++ [⟨act, .leaveUnwoundABI c args⟩]) =
      ((pre ++ [⟨act, .enterABI c args⟩]) ++ inner) ++ [⟨act, .leaveUnwoundABI c args⟩] by simp [List.append_assoc]]
  have h1 : OpenCalls ((pre ++ [⟨act, .enterABI c args⟩]) ++ inner) = [(act, c)] := by
    rw [openCalls_append_inner hinner]
    unfold OpenCalls
    rw [List.foldl_append, show pre.foldl _ [] = OpenCalls pre from rfl, hopen]
    rfl
  unfold OpenCalls
  rw [List.foldl_append]
  change List.foldl _ (OpenCalls ((pre ++ [⟨act, .enterABI c args⟩]) ++ inner))
    ([⟨act, .leaveUnwoundABI c args⟩] : List (Label A 0)) = []
  rw [h1]
  simp

private theorem replayPrimSite {code : CodeTable witnessABI}
    {atom : AtomicExecution 0} {owner : Activation 0} {ancestor : Option (Activation 0)}
    {e : Entry witnessABI} {f : CursorState (code e).body.Frame} {g : (code e).body.Frame}
    {f' : CursorState (code e).body.Frame} {drops drops' : List DropItem}
    {rest : List (Saved code 0)} {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k}
    {pub : Nat} {cells cells' : CellState 0} {hist : List (Label witnessABI 0)} {tk : Nat}
    {preds : List Nat}
    (hsite : code (.site k a) = siteEntryCode k a)
    (hprim : siteEntryCode (A := witnessABI) k a = ⟨Unit, Body.lift (ok ()), fun _ => ()⟩)
    (hleaf : e.resourceLeaf = false)
    (hnotInit : isOnceLockGetOrInit k = false)
    (hnotCatch : isCatchErr ⟨k, a, v, tk⟩ = false)
    (hri : returnInputs ⟨k, a, v, tk⟩ = [])
    (hnd : (⟨owner, .returnSite ⟨k, a, v, tk⟩⟩ : Label witnessABI 0).drawEvent = none)
    (howner : owner.lane = wLane)
    (hreg : cells.heap.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial 0))
    (hatom0 : atom.event hist.length = some ⟨wLane, [], .other⟩)
    (hatom1 : atom.event (hist.length + 1) = some ⟨wLane, preds, (⟨owner, .returnSite ⟨k, a, v, tk⟩⟩ : Label witnessABI 0).action⟩)
    (heff : SiteEffect owner (ThreadLocal.initial 0) (hist.length + 1) cells ⟨k, a, v, tk⟩ cells' preds)
    (hdraw' : cells'.draws = cells.draws)
    (henter : BodyPrefix (code e).body f [.enter tk k a] (.waiting g tk))
    (hleave : BodyPrefix (code e).body (.waiting g tk) [.leave ⟨k, a, v, tk⟩] f')
    (hup : UpdateDrops drops ⟨k, a, v, tk⟩ drops') :
    BoundaryReplay (witnessPublicOps 0) atom hist
      ⟨pub, cells, laneStack (⟨owner, ancestor, e, f, false, drops⟩ :: rest), tk⟩
      [⟨owner, .beginSite ⟨tk⟩ k a⟩, ⟨owner, .returnSite ⟨k, a, v, tk⟩⟩]
      ⟨pub, cells', laneStack (⟨owner, ancestor, e, f', false, drops'⟩ :: rest), tk + 1⟩ := by
  let s0 : Resources code 0 := ⟨pub, cells, laneStack (⟨owner, ancestor, e, f, false, drops⟩ :: rest), tk⟩
  let s1 : Resources code 0 :=
    ⟨pub, cells, laneStack (Saved.start code ⟨wLane, ⟨tk⟩⟩ (some owner) (.site k a) ::
      ⟨owner, ancestor, e, .waiting g tk, false, drops⟩ :: rest), tk + 1⟩
  let s2 : Resources code 0 := ⟨pub, cells', laneStack (⟨owner, ancestor, e, f', false, drops'⟩ :: rest), tk + 1⟩
  have step0 : BoundaryStep (witnessPublicOps 0) atom hist s0 ⟨owner, .beginSite ⟨tk⟩ k a⟩ s1 :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, howner ▸ hreg, rfl, rfl⟩,
            by simpa [Label.action, howner] using hatom0⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            cases owner with | mk ln tko =>
            dsimp only at howner; subst howner
            simp only [Resources.activations, s0, s1, laneStack_self, Label.bracket]
            exact .beginSite hleaf rfl henter
          otherLanes := fun l hl => laneStack_other _ _ l (howner ▸ hl) } }
  have step1 : BoundaryStep (witnessPublicOps 0) atom (hist ++ [⟨owner, .beginSite ⟨tk⟩ k a⟩])
      s1 ⟨owner, .returnSite ⟨k, a, v, tk⟩⟩ s2 :=
    { publicEffect := rfl
      cells :=
        { draw := by simp [DrawAt, hnd, s1, s2, hdraw']
          heapAndAtomic := ⟨preds, ⟨ThreadLocal.initial 0, howner ▸ hreg, by
              simpa [List.length_append, List.length_singleton] using heff⟩,
            by simpa [List.length_append, List.length_singleton, howner] using hatom1⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            cases owner with | mk ln tko =>
            dsimp only at howner; subst howner
            have hfin : FinishedFrom (code (.site k a)).body (.running (code (.site k a)).body.entry)
                (returnInputs ⟨k, a, v, tk⟩) ((code (.site k a)).pack v) := by
              have hfin' := primSite_finished (A := witnessABI) hprim v tk hri
              generalize hec : code (.site k a) = ec at hsite ⊢
              subst hsite
              exact hfin'
            simp only [Resources.activations, s1, s2, laneStack_self, Label.bracket, Saved.start]
            exact .returnSite hnotInit hnotCatch hfin hleave hup
          otherLanes := fun l hl => laneStack_other _ _ l (howner ▸ hl) } }
  exact .cons step0 (.cons step1 (.nil _ _))

private theorem replayNewObj {atom : AtomicExecution 0} {cells : CellState 0}
    {hist : List (Label witnessABI 0)} {iid tk : Nat}
    (hreg : cells.heap.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial 0))
    (hatom0 : atom.event hist.length = some ⟨wLane, [], .other⟩)
    (hatom1 : atom.event (hist.length + 1) = some ⟨wLane, [], .other⟩) :
    BoundaryReplay (code := witnessCode) (witnessPublicOps 0) atom hist
      ⟨iid, cells, laneStack [], tk⟩
      [⟨wAct tk, .enterABI (.newObj iid) ()⟩, ⟨wAct tk, .leaveABI (.newObj iid) () iid ()⟩]
      ⟨iid + 1, cells, laneStack [], tk + 1⟩ := by
  let s0 : Resources witnessCode 0 := ⟨iid, cells, laneStack [], tk⟩
  let s1 : Resources witnessCode 0 :=
    ⟨iid, cells, laneStack [Saved.start witnessCode (wAct tk) none (.abi (.newObj iid) ())], tk + 1⟩
  let s2 : Resources witnessCode 0 := ⟨iid + 1, cells, laneStack [], tk + 1⟩
  have hdecl : cells.heap.declaring wLane = some (ThreadLocal.initial 0).limits := by
    simp [WorkerHeap.declaring, hreg]
  have step0 : BoundaryStep (witnessPublicOps 0) atom hist s0 ⟨wAct tk, .enterABI (.newObj iid) ()⟩ s1 :=
    { publicEffect := ⟨_, hdecl, by simp [witnessPublicOps, s0, s1]⟩
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, hreg, rfl, rfl⟩,
            by simpa [Label.action, wAct] using hatom0⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by simp only [Resources.activations, s0, s1, wAct, laneStack_self, Label.bracket]; exact .enter rfl
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have step1 : BoundaryStep (witnessPublicOps 0) atom (hist ++ [⟨wAct tk, .enterABI (.newObj iid) ()⟩])
      s1 ⟨wAct tk, .leaveABI (.newObj iid) () iid ()⟩ s2 :=
    { publicEffect := by simp [PublicStep, witnessPublicOps, s1, s2]
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, hreg, rfl, rfl⟩,
            by simpa [List.length_append, List.length_singleton, Label.action, wAct] using hatom1⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            simp only [Resources.activations, s1, s2, wAct, laneStack_self, Label.bracket, Saved.start]
            exact .leave (liftOk_finished (iid, ()))
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  exact .cons step0 (.cons step1 (.nil _ _))

private theorem caller_newObj0 (tk : Nat) :
    WellBehavedCaller witnessDiscipline
      [⟨wAct tk, .enterABI (.newObj 0) ()⟩, ⟨wAct tk, .leaveABI (.newObj 0) () (0 : Nat) ()⟩] := by
  let l0 : Label witnessABI 0 := ⟨wAct tk, .enterABI (.newObj 0) ()⟩
  let l1 : Label witnessABI 0 := ⟨wAct tk, .leaveABI (.newObj 0) () (0 : Nat) ()⟩
  have hsp : ∀ pre l, pre ++ [l] <+: [l0, l1] → (pre = [] ∧ l = l0) ∨ (pre = [l0] ∧ l = l1) := by
    intro pre l ⟨suf, h⟩
    cases pre with
    | nil => simp at h; exact .inl ⟨rfl, h.1⟩
    | cons a p1 =>
      simp at h; obtain ⟨rfl, h1⟩ := h
      cases p1 with
      | nil => simp at h1; exact .inr ⟨rfl, h1.1⟩
      | cons _ _ => simp at h1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro pre l hp c args hobs
    rcases hsp pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hobs; exact ⟨fun _ _ h => by simp [OpenCalls] at h, fun _ _ hu => by simp [witnessDiscipline] at hu⟩
    · cases hobs
  · intro pre l hp h hobs
    rcases hsp pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hobs
  · intro pre l hp c args ret out hobs
    rcases hsp pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hobs
    · cases hobs; exact ⟨by simp [OpenCalls, l0, l1], [], [], rfl, fun _ h => nomatch h⟩
  · intro pre l hp _ pre' l' hp' _
    have hsub : pre' ++ [l'] <+: [l0, l1] := List.IsPrefix.trans hp' (List.IsPrefix.trans ⟨[l], rfl⟩ hp)
    rcases hsp pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hsp pre' l' hsub with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · intro pre l hp c args hobs
    rcases hsp pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hobs
  · intro pre l post heq c args hobs
    have hp : pre ++ [l] <+: [l0, l1] := ⟨post, by simpa [List.append_assoc] using heq.symm⟩
    rcases hsp pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hobs

private theorem caller_append_normal {D : HandleDiscipline witnessABI}
    {pre inner : List (Label witnessABI 0)} {act : Activation 0} {c : WitnessCall} {ret : witnessABI.Return c}
    (hpre : WellBehavedCaller D pre)
    (hopen : OpenCalls pre = [])
    (hpreLane : ∀ l ∈ pre, l.activation.lane = wLane)
    (hact : act.lane = wLane)
    (hinner : InnerOnly inner)
    (huses : ∀ h u, (h, u) ∈ D.uses c → Live D pre h)
    (hnoUnw : ∀ pre₁ l₁ post₁, pre = pre₁ ++ l₁ :: post₁ → ∀ c₁ a₁, l₁.observation = .leaveUnwoundABI c₁ a₁ →
      ∀ h, h ∈ D.retiredOnUnwind c₁ → ∀ u', (h, u') ∉ D.uses c) :
    WellBehavedCaller D (pre ++ (⟨act, .enterABI c ()⟩ :: inner ++ [⟨act, .leaveABI c () ret ()⟩])) := by
  let seg := ⟨act, .enterABI c ()⟩ :: inner ++ [⟨act, .leaveABI c () ret ()⟩]
  have hprefix_split : ∀ p l, p ++ [l] <+: pre ++ seg →
      (p ++ [l] <+: pre) ∨
      (p = pre ∧ l = ⟨act, .enterABI c ()⟩) ∨
      (∃ i₁ i₂, inner = i₁ ++ l :: i₂ ∧ p = pre ++ ⟨act, .enterABI c ()⟩ :: i₁) ∨
      (p = pre ++ ⟨act, .enterABI c ()⟩ :: inner ∧ l = ⟨act, .leaveABI c () ret ()⟩) := by
    intro p l ⟨suf, hsuf⟩
    by_cases hlt : p.length < pre.length
    · left
      have h1 := congrArg (List.take (p ++ [l]).length) hsuf
      rw [List.take_left, List.take_append_of_le_length (by simp; omega)] at h1
      exact ⟨pre.drop (p ++ [l]).length, by
        conv_lhs => arg 1; rw [h1]
        exact List.take_append_drop _ _⟩
    · have hge : pre.length ≤ p.length := by omega
      rw [List.append_assoc] at hsuf
      have hdrop := congrArg (List.drop pre.length) hsuf
      rw [List.drop_append_of_le_length hge, List.drop_left] at hdrop
      have hp_eq : p = pre ++ p.drop pre.length := by
        have htk := congrArg (List.take pre.length) hsuf
        rw [List.take_append_of_le_length hge, List.take_left] at htk
        conv_lhs => rw [← List.take_append_drop pre.length p, htk]
      cases hd : p.drop pre.length with
      | nil =>
        rw [hd] at hdrop hp_eq
        simp [seg] at hdrop
        exact .inr (.inl ⟨by simpa using hp_eq, hdrop.1⟩)
      | cons x xs =>
        rw [hd] at hdrop hp_eq
        simp only [List.cons_append, seg] at hdrop
        obtain ⟨rfl, hdrop'⟩ := List.cons.inj hdrop
        by_cases hxs : xs.length < inner.length
        · right; right; left
          have h1 : xs ++ l :: suf = inner ++ ⟨act, .leaveABI c () ret ()⟩ :: [] := by simpa using hdrop'
          have h2 : inner = xs ++ l :: inner.drop (xs.length + 1) := by
            have htk := congrArg (List.take (xs.length + 1)) h1
            rw [show xs ++ l :: suf = (xs ++ [l]) ++ suf by simp,
                List.take_left' (by simp), List.take_append_of_le_length (by omega)] at htk
            conv_lhs => rw [← List.take_append_drop (xs.length + 1) inner, ← htk]
            simp [List.append_assoc]
          exact ⟨xs, inner.drop (xs.length + 1), h2, by simpa using hp_eq⟩
        · right; right; right
          have hge' : inner.length ≤ xs.length := by omega
          have h1 : xs ++ l :: suf = inner ++ [⟨act, .leaveABI c () ret ()⟩] := by simpa using hdrop'
          have hdr := congrArg (List.drop inner.length) h1
          rw [List.drop_append_of_le_length hge', List.drop_left] at hdr
          cases hxd : xs.drop inner.length with
          | nil =>
            rw [hxd] at hdr; simp at hdr
            have hxs_eq : xs = inner := by
              have htk := congrArg (List.take inner.length) h1
              rw [List.take_append_of_le_length hge', List.take_left] at htk
              rw [← List.take_append_drop inner.length xs, htk, hxd, List.append_nil]
            exact ⟨by simpa [hxs_eq] using hp_eq, hdr.1⟩
          | cons _ _ => rw [hxd] at hdr; simp at hdr
  have hallLane : ∀ l ∈ pre ++ seg, l.activation.lane = wLane := by
    intro l hl
    rcases List.mem_append.mp hl with h1 | h2
    · exact hpreLane l h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact hact
      · rcases List.mem_append.mp h3 with h4 | h5
        · exact (hinner l h4).1
        · rcases List.mem_singleton.mp h5 with rfl; exact hact
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p l hp c' args' hobs
    rcases hprefix_split p l hp with h1 | ⟨rfl, rfl⟩ | ⟨i₁, i₂, hi, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpre.1.1 p l h1 c' args' hobs
    · cases hobs
      exact ⟨fun _ _ h => (by rw [hopen] at h; cases h),
        fun h u hu => ⟨huses h u hu, fun _ _ ho _ _ => (by rw [hopen] at ho; cases ho)⟩⟩
    · have habi := (hinner l (hi ▸ List.mem_append_right _ List.mem_cons_self)).2.1
      rw [Label.isABI, hobs] at habi; cases habi
    · cases hobs
  · intro p l hp h hobs
    rcases hprefix_split p l hp with h1 | ⟨rfl, rfl⟩ | ⟨i₁, i₂, hi, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpre.1.2 p l h1 h hobs
    · cases hobs
    · exact absurd hobs ((hinner l (hi ▸ List.mem_append_right _ List.mem_cons_self)).2.2 h)
    · cases hobs
  · intro p l hp c' args' ret' out' hobs
    rcases hprefix_split p l hp with h1 | ⟨rfl, rfl⟩ | ⟨i₁, i₂, hi, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpre.2.1.1 p l h1 c' args' ret' out' hobs
    · cases hobs
    · have habi := (hinner l (hi ▸ List.mem_append_right _ List.mem_cons_self)).2.1
      rw [Label.isABI, hobs] at habi; cases habi
    · cases hobs
      refine ⟨?_, pre, inner, rfl, fun l' hl' _ => (hinner l' hl').2.1⟩
      rw [show pre ++ ⟨act, .enterABI c ()⟩ :: inner = (pre ++ [⟨act, .enterABI c ()⟩]) ++ inner by simp,
          openCalls_append_inner hinner]
      unfold OpenCalls; rw [List.foldl_append]; simp
  · intro p l hp _ p' l' hp' _
    have hm1 : l ∈ pre ++ seg := by obtain ⟨s, hs⟩ := hp; rw [← hs]; simp
    have hm2 : l' ∈ pre ++ seg := by
      have ht := List.IsPrefix.trans hp' (List.IsPrefix.trans ⟨[l], rfl⟩ hp)
      exact ht.subset (by simp)
    rw [hallLane l hm1, hallLane l' hm2]
  · intro p l hp c' args' hobs
    rcases hprefix_split p l hp with h1 | ⟨rfl, rfl⟩ | ⟨i₁, i₂, hi, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpre.2.1.2.2 p l h1 c' args' hobs
    · cases hobs
    · have habi := (hinner l (hi ▸ List.mem_append_right _ List.mem_cons_self)).2.1
      rw [Label.isABI, hobs] at habi; cases habi
    · cases hobs
  · intro p l post heq c' args' hobs h hu l' hl'
    have hp : p ++ [l] <+: pre ++ seg := ⟨post, by simpa [seg, List.append_assoc] using heq.symm⟩
    rcases hprefix_split p l hp with h1 | ⟨rfl, rfl⟩ | ⟨i₁, i₂, hi, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨postPre, hpp⟩ := h1
      have hpre_eq : pre = p ++ l :: postPre := by simpa [List.append_assoc] using hpp.symm
      have hpost_eq : post = postPre ++ seg := by
        have h2 : p ++ l :: post = p ++ l :: (postPre ++ seg) := by
          rw [← heq, hpre_eq]; simp [seg, List.append_assoc]
        exact List.cons.inj (List.append_cancel_left h2) |>.2
      rw [hpost_eq] at hl'
      rcases List.mem_append.mp hl' with hInPre | hInSeg
      · exact hpre.2.2 p l postPre hpre_eq c' args' hobs h hu l' hInPre
      · rcases List.mem_cons.mp hInSeg with rfl | hrest
        · intro c'' a'' ho u'; cases ho; exact hnoUnw p l postPre hpre_eq c' args' hobs h hu u'
        · rcases List.mem_append.mp hrest with hIn | hLast
          · intro c'' a'' ho; have habi := (hinner l' hIn).2.1; rw [Label.isABI, ho] at habi; cases habi
          · rcases List.mem_singleton.mp hLast with rfl
            intro _ _ ho; cases ho
    · cases hobs
    · have habi := (hinner l (hi ▸ List.mem_append_right _ List.mem_cons_self)).2.1
      rw [Label.isABI, hobs] at habi; cases habi
    · cases hobs

private theorem caller_append_unwound {D : HandleDiscipline witnessABI}
    {pre inner : List (Label witnessABI 0)} {act : Activation 0} {c : WitnessCall}
    (hpre : WellBehavedCaller D pre)
    (hopen : OpenCalls pre = [])
    (hpreLane : ∀ l ∈ pre, l.activation.lane = wLane)
    (hact : act.lane = wLane)
    (hinner : InnerOnly inner)
    (huses : ∀ h u, (h, u) ∈ D.uses c → Live D pre h)
    (hnoUnw : ∀ pre₁ l₁ post₁, pre = pre₁ ++ l₁ :: post₁ → ∀ c₁ a₁, l₁.observation = .leaveUnwoundABI c₁ a₁ →
      ∀ h, h ∈ D.retiredOnUnwind c₁ → ∀ u', (h, u') ∉ D.uses c) :
    WellBehavedCaller D (pre ++ (⟨act, .enterABI c ()⟩ :: inner ++ [⟨act, .leaveUnwoundABI c ()⟩])) := by
  let seg := ⟨act, .enterABI c ()⟩ :: inner ++ [⟨act, .leaveUnwoundABI c ()⟩]
  have hprefix_split : ∀ p l, p ++ [l] <+: pre ++ seg →
      (p ++ [l] <+: pre) ∨
      (p = pre ∧ l = ⟨act, .enterABI c ()⟩) ∨
      (∃ i₁ i₂, inner = i₁ ++ l :: i₂ ∧ p = pre ++ ⟨act, .enterABI c ()⟩ :: i₁) ∨
      (p = pre ++ ⟨act, .enterABI c ()⟩ :: inner ∧ l = ⟨act, .leaveUnwoundABI c ()⟩) := by
    intro p l ⟨suf, hsuf⟩
    by_cases hlt : p.length < pre.length
    · left
      have h1 := congrArg (List.take (p ++ [l]).length) hsuf
      rw [List.take_left, List.take_append_of_le_length (by simp; omega)] at h1
      exact ⟨pre.drop (p ++ [l]).length, by
        conv_lhs => arg 1; rw [h1]
        exact List.take_append_drop _ _⟩
    · have hge : pre.length ≤ p.length := by omega
      rw [List.append_assoc] at hsuf
      have hdrop := congrArg (List.drop pre.length) hsuf
      rw [List.drop_append_of_le_length hge, List.drop_left] at hdrop
      have hp_eq : p = pre ++ p.drop pre.length := by
        have htk := congrArg (List.take pre.length) hsuf
        rw [List.take_append_of_le_length hge, List.take_left] at htk
        conv_lhs => rw [← List.take_append_drop pre.length p, htk]
      cases hd : p.drop pre.length with
      | nil =>
        rw [hd] at hdrop hp_eq; simp [seg] at hdrop
        exact .inr (.inl ⟨by simpa using hp_eq, hdrop.1⟩)
      | cons x xs =>
        rw [hd] at hdrop hp_eq
        simp only [List.cons_append, seg] at hdrop
        obtain ⟨rfl, hdrop'⟩ := List.cons.inj hdrop
        by_cases hxs : xs.length < inner.length
        · right; right; left
          have h1 : xs ++ l :: suf = inner ++ ⟨act, .leaveUnwoundABI c ()⟩ :: [] := by simpa using hdrop'
          have h2 : inner = xs ++ l :: inner.drop (xs.length + 1) := by
            have htk := congrArg (List.take (xs.length + 1)) h1
            rw [show xs ++ l :: suf = (xs ++ [l]) ++ suf by simp,
                List.take_left' (by simp), List.take_append_of_le_length (by omega)] at htk
            conv_lhs => rw [← List.take_append_drop (xs.length + 1) inner, ← htk]
            simp [List.append_assoc]
          exact ⟨xs, inner.drop (xs.length + 1), h2, by simpa using hp_eq⟩
        · right; right; right
          have hge' : inner.length ≤ xs.length := by omega
          have h1 : xs ++ l :: suf = inner ++ [⟨act, .leaveUnwoundABI c ()⟩] := by simpa using hdrop'
          have hdr := congrArg (List.drop inner.length) h1
          rw [List.drop_append_of_le_length hge', List.drop_left] at hdr
          cases hxd : xs.drop inner.length with
          | nil =>
            rw [hxd] at hdr; simp at hdr
            have hxs_eq : xs = inner := by
              have htk := congrArg (List.take inner.length) h1
              rw [List.take_append_of_le_length hge', List.take_left] at htk
              rw [← List.take_append_drop inner.length xs, htk, hxd, List.append_nil]
            exact ⟨by simpa [hxs_eq] using hp_eq, hdr.1⟩
          | cons _ _ => rw [hxd] at hdr; simp at hdr
  have hallLane : ∀ l ∈ pre ++ seg, l.activation.lane = wLane := by
    intro l hl
    rcases List.mem_append.mp hl with h1 | h2
    · exact hpreLane l h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact hact
      · rcases List.mem_append.mp h3 with h4 | h5
        · exact (hinner l h4).1
        · rcases List.mem_singleton.mp h5 with rfl; exact hact
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p l hp c' args' hobs
    rcases hprefix_split p l hp with h1 | ⟨rfl, rfl⟩ | ⟨i₁, i₂, hi, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpre.1.1 p l h1 c' args' hobs
    · cases hobs
      exact ⟨fun _ _ h => (by rw [hopen] at h; cases h),
        fun h u hu => ⟨huses h u hu, fun _ _ ho _ _ => (by rw [hopen] at ho; cases ho)⟩⟩
    · have habi := (hinner l (hi ▸ List.mem_append_right _ List.mem_cons_self)).2.1
      rw [Label.isABI, hobs] at habi; cases habi
    · cases hobs
  · intro p l hp h hobs
    rcases hprefix_split p l hp with h1 | ⟨rfl, rfl⟩ | ⟨i₁, i₂, hi, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpre.1.2 p l h1 h hobs
    · cases hobs
    · exact absurd hobs ((hinner l (hi ▸ List.mem_append_right _ List.mem_cons_self)).2.2 h)
    · cases hobs
  · intro p l hp c' args' ret' out' hobs
    rcases hprefix_split p l hp with h1 | ⟨rfl, rfl⟩ | ⟨i₁, i₂, hi, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpre.2.1.1 p l h1 c' args' ret' out' hobs
    · cases hobs
    · have habi := (hinner l (hi ▸ List.mem_append_right _ List.mem_cons_self)).2.1
      rw [Label.isABI, hobs] at habi; cases habi
    · cases hobs
  · intro p l hp _ p' l' hp' _
    have hm1 : l ∈ pre ++ seg := by obtain ⟨s, hs⟩ := hp; rw [← hs]; simp
    have hm2 : l' ∈ pre ++ seg := by
      have ht := List.IsPrefix.trans hp' (List.IsPrefix.trans ⟨[l], rfl⟩ hp)
      exact ht.subset (by simp)
    rw [hallLane l hm1, hallLane l' hm2]
  · intro p l hp c' args' hobs
    rcases hprefix_split p l hp with h1 | ⟨rfl, rfl⟩ | ⟨i₁, i₂, hi, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpre.2.1.2.2 p l h1 c' args' hobs
    · cases hobs
    · have habi := (hinner l (hi ▸ List.mem_append_right _ List.mem_cons_self)).2.1
      rw [Label.isABI, hobs] at habi; cases habi
    · cases hobs
      refine ⟨?_, pre, inner, rfl, fun l' hl' _ => (hinner l' hl').2.1⟩
      rw [show pre ++ ⟨act, .enterABI c ()⟩ :: inner = (pre ++ [⟨act, .enterABI c ()⟩]) ++ inner by simp,
          openCalls_append_inner hinner]
      unfold OpenCalls; rw [List.foldl_append]; simp
  · intro p l post heq c' args' hobs h hu l' hl'
    have hp : p ++ [l] <+: pre ++ seg := ⟨post, by simpa [seg, List.append_assoc] using heq.symm⟩
    rcases hprefix_split p l hp with h1 | ⟨rfl, rfl⟩ | ⟨i₁, i₂, hi, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨postPre, hpp⟩ := h1
      have hpre_eq : pre = p ++ l :: postPre := by simpa [List.append_assoc] using hpp.symm
      have hpost_eq : post = postPre ++ seg := by
        have h2 : p ++ l :: post = p ++ l :: (postPre ++ seg) := by
          rw [← heq, hpre_eq]; simp [seg, List.append_assoc]
        exact List.cons.inj (List.append_cancel_left h2) |>.2
      rw [hpost_eq] at hl'
      rcases List.mem_append.mp hl' with hInPre | hInSeg
      · exact hpre.2.2 p l postPre hpre_eq c' args' hobs h hu l' hInPre
      · rcases List.mem_cons.mp hInSeg with rfl | hrest
        · intro c'' a'' ho u'; cases ho; exact hnoUnw p l postPre hpre_eq c' args' hobs h hu u'
        · rcases List.mem_append.mp hrest with hIn | hLast
          · intro c'' a'' ho; have habi := (hinner l' hIn).2.1; rw [Label.isABI, ho] at habi; cases habi
          · rcases List.mem_singleton.mp hLast with rfl
            intro _ _ ho; cases ho
    · cases hobs
    · have habi := (hinner l (hi ▸ List.mem_append_right _ List.mem_cons_self)).2.1
      rw [Label.isABI, hobs] at habi; cases habi
    · have hlen := congrArg List.length heq
      simp at hlen
      cases post with
      | nil => cases hl'
      | cons _ _ => simp at hlen

private def stagingPrefixLabels (c : WitnessCall) (src : std.path.PathBuf) (tk : Nat) :
    List (Label witnessABI 0) :=
  let m0 : std.sync.poison.mutex.Mutex Unit := ⟨0, ()⟩
  let g0 : core.result.Result (std.sync.poison.mutex.MutexGuard Unit)
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard Unit)) := .Ok ⟨0, ()⟩
  let f0 : std.fs.File := ⟨0⟩
  let w0 : alloc.io.buffered.bufwriter.BufWriter std.fs.File := ⟨f0, 0⟩
  [ ⟨wAct tk, .enterABI c ()⟩,
    ⟨wAct tk, .beginSite ⟨tk + 1⟩ (.mutexNew .staging) ()⟩,
    ⟨wAct tk, .returnSite ⟨.mutexNew .staging, (), m0, tk + 1⟩⟩,
    ⟨wAct tk, .beginSite ⟨tk + 2⟩ (.mutexLock .staging) m0⟩,
    ⟨wAct tk, .returnSite ⟨.mutexLock .staging, m0, g0, tk + 2⟩⟩,
    ⟨wAct tk, .beginSite ⟨tk + 3⟩ .fileOpen (src, createNewOpts)⟩,
    ⟨wAct tk, .returnSite ⟨.fileOpen, (src, createNewOpts), .Ok f0, tk + 3⟩⟩,
    ⟨wAct tk, .beginSite ⟨tk + 4⟩ .bufNew (65536#usize, f0)⟩,
    ⟨wAct tk, .returnSite ⟨.bufNew, (65536#usize, f0), w0, tk + 4⟩⟩ ]

private def stagingAfterBufFrame {α : Type} (src : std.path.PathBuf)
    (errBody : std.sync.poison.mutex.Mutex Unit → core.io.error.Error → Body Generated.signature α)
    (cont : alloc.io.buffered.bufwriter.BufWriter std.fs.File → Body Generated.signature α) :
    (stagingPrefixBody src errBody cont).Frame :=
  let m0 : std.sync.poison.mutex.Mutex Unit := ⟨0, ()⟩
  let g0 : core.result.Result (std.sync.poison.mutex.MutexGuard Unit)
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard Unit)) := .Ok ⟨0, ()⟩
  let f0 : std.fs.File := ⟨0⟩
  let w0 : alloc.io.buffered.bufwriter.BufWriter std.fs.File := ⟨f0, 0⟩
  .inr ⟨m0, .inr ⟨g0, .inr ⟨.Ok f0, .inr ⟨w0, (cont w0).entry⟩⟩⟩⟩

private theorem replayStagingPrefix {c : WitnessCall} {src : std.path.PathBuf}
    {errBody : std.sync.poison.mutex.Mutex Unit → core.io.error.Error →
      Body Generated.signature (witnessABI.Return c × Unit)}
    {cont : alloc.io.buffered.bufwriter.BufWriter std.fs.File →
      Body Generated.signature (witnessABI.Return c × Unit)}
    {atom : AtomicExecution 0} {pub tk : Nat} {hist : List (Label witnessABI 0)}
    (hpub : (witnessPublicOps 0).enter hist (wAct tk) (ThreadLocal.initial 0).limits c () pub = some pub)
    (hcode : witnessCode (.abi c ()) = ⟨_, stagingPrefixBody src errBody cont, fun r => (r.1, r.2)⟩)
    (hatom : ∀ i < 9, atom.event (hist.length + i) = some ⟨wLane, [], .other⟩) :
    BoundaryReplay (code := witnessCode) (witnessPublicOps 0) atom hist
      ⟨pub, { CellState.empty 0 with heap := wHeap }, laneStack [], tk⟩
      (stagingPrefixLabels c src tk)
      ⟨pub,
        { CellState.empty 0 with
          heap := wHeap
          stdMutexes := smHeld tk false none
          files := fsAfterBufNew src },
        laneStack [⟨wAct tk, none, .abi c (),
          .running (cast (congrArg (fun x => x.body.Frame) hcode.symm) (stagingAfterBufFrame src errBody cont)),
          false, [.bufWriter 0 0, .staged src, .guard .staging 0]⟩],
        tk + 5⟩ := by
  generalize hcd : witnessCode = code at hcode ⊢
  let m0 : std.sync.poison.mutex.Mutex Unit := ⟨0, ()⟩
  let g0 : core.result.Result (std.sync.poison.mutex.MutexGuard Unit)
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard Unit)) := .Ok ⟨0, ()⟩
  let f0 : std.fs.File := ⟨0⟩
  let w0 : alloc.io.buffered.bufwriter.BufWriter std.fs.File := ⟨f0, 0⟩
  have hsite : ∀ k a, code (.site k a) = siteEntryCode k a := fun k a => by rw [← hcd]; rfl
  let cells0 : CellState 0 := { CellState.empty 0 with heap := wHeap }
  let cells1 : CellState 0 := { cells0 with stdMutexes := smInit }
  let cells2 : CellState 0 := { cells0 with stdMutexes := smHeld tk false none }
  let cells3 : CellState 0 := { cells2 with files := fsAfterOpen src }
  let cells4 : CellState 0 := { cells2 with files := fsAfterBufNew src }
  have hcast : ∀ (code' : CodeTable witnessABI)
      (hca : code' (.abi c ()) = ⟨_, stagingPrefixBody src errBody cont, fun r => (r.1, r.2)⟩),
      (∀ k a, code' (.site k a) = siteEntryCode k a) →
      BoundaryReplay (code := code') (witnessPublicOps 0) atom hist
        ⟨pub, cells0, laneStack [], tk⟩
        (stagingPrefixLabels c src tk)
        ⟨pub, cells4,
          laneStack [⟨wAct tk, none, .abi c (),
            .running (cast (congrArg (fun x => x.body.Frame) hca.symm) (stagingAfterBufFrame src errBody cont)),
            false, [.bufWriter 0 0, .staged src, .guard .staging 0]⟩],
          tk + 5⟩ := by
    intro code' hca hcs
    have bpAux : ∀ (ec : EntryCode (Entry.abi (A := witnessABI) c ()))
        (heq : ec = ⟨_, stagingPrefixBody src errBody cont, fun r => (r.1, r.2)⟩)
        {s t : CursorState (stagingPrefixBody src errBody cont).Frame} {evs},
        BodyPrefix (stagingPrefixBody src errBody cont) s evs t →
        BodyPrefix ec.body
          (s.map (cast (congrArg (fun x => x.body.Frame) heq.symm))) evs
          (t.map (cast (congrArg (fun x => x.body.Frame) heq.symm))) := by
      rintro _ rfl s t evs h; cases s <;> cases t <;> simpa [CursorState.map] using h
    have bp : ∀ {s t : CursorState (stagingPrefixBody src errBody cont).Frame} {evs},
        BodyPrefix (stagingPrefixBody src errBody cont) s evs t →
        BodyPrefix (code' (.abi c ())).body
          (s.map (cast (congrArg (fun x => x.body.Frame) hca.symm))) evs
          (t.map (cast (congrArg (fun x => x.body.Frame) hca.symm))) :=
      fun h => bpAux (code' (.abi c ())) hca h
    let φ : (stagingPrefixBody src errBody cont).Frame → (code' (.abi c ())).body.Frame :=
      cast (congrArg (fun x => x.body.Frame) hca.symm)
    have hφ_entryAux : ∀ (ec : EntryCode (Entry.abi (A := witnessABI) c ()))
        (heq : ec = ⟨_, stagingPrefixBody src errBody cont, fun r => (r.1, r.2)⟩),
        cast (congrArg (fun x => x.body.Frame) heq.symm) (stagingPrefixBody src errBody cont).entry = ec.body.entry := by
      rintro _ rfl; rfl
    have hφ_entry : φ (stagingPrefixBody src errBody cont).entry = (code' (.abi c ())).body.entry :=
      hφ_entryAux (code' (.abi c ())) hca
    have hstep0 : BoundaryStep (witnessPublicOps 0) atom hist
        ⟨pub, cells0, laneStack [], tk⟩ ⟨wAct tk, .enterABI c ()⟩
        ⟨pub, cells0, laneStack [⟨wAct tk, none, .abi c (), .running (φ (.inl none)), false, []⟩], tk + 1⟩ :=
      { publicEffect := ⟨_, wHeap_declaring, hpub⟩
        cells :=
          { draw := rfl
            heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, rfl, rfl⟩,
              by simpa [Label.action, wAct] using hatom 0 (by omega)⟩
            readSource := fun _ _ _ h => by cases h }
        stack :=
          { current := by
              simp only [Resources.activations, Label.bracket]
              have hwl : (wAct tk).lane = wLane := rfl
              rw [hwl, laneStack_self, laneStack_self]
              rw [show (⟨wAct tk, none, .abi c (), .running (φ (.inl none)), false, []⟩ : Saved code' 0) =
                  Saved.start code' (wAct tk) none (.abi c ()) from by
                simp only [Saved.start]
                exact congrArg (fun x => Saved.mk (code := code') (wAct tk) none (.abi c ()) (.running x) false []) hφ_entry]
              exact .enter rfl
            otherLanes := fun l hl => laneStack_other _ _ l hl } }
    have hstep12 := replayPrimSite (code := code') (atom := atom)
      (owner := wAct tk) (ancestor := none) (e := .abi c ())
      (k := .mutexNew .staging) (a := ()) (v := m0)
      (cells := cells0) (cells' := cells1) (pub := pub) (drops := []) (rest := [])
      (hist := hist ++ [⟨wAct tk, .enterABI c ()⟩]) (tk := tk + 1) (preds := [])
      (hsite := hcs _ _) (hprim := rfl) (hleaf := rfl)
      (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl) (howner := rfl) (hreg := wHeap_read)
      (hatom0 := by simpa [List.length_append] using hatom 1 (by omega))
      (hatom1 := by simpa [List.length_append, Label.action, siteAction] using hatom 2 (by omega))
      (heff := by refine ⟨rfl, ?_, rfl⟩; simp [cells0, cells1, smInit, CellState.empty, StdMutexState.empty])
      (hdraw' := rfl)
      (henter := bp (readBind_enter (k := .mutexNew .staging) _ (tk + 1)))
      (hleave := bp (readBind_leave (k := .mutexNew .staging) _ m0 (tk + 1)))
      (hup := rfl)
    have henter34 : BodyPrefix (stagingPrefixBody src errBody cont)
        (.running (.inr ⟨m0, .inl none⟩)) [.enter (tk + 2) (.mutexLock .staging) m0]
        (.waiting (.inr ⟨m0, .inl none⟩) (tk + 2)) := by
      unfold stagingPrefixBody; apply BodyPrefix.inr_enter; exact readBind_enter _ _
    have hleave34 : BodyPrefix (stagingPrefixBody src errBody cont)
        (.waiting (.inr ⟨m0, .inl none⟩) (tk + 2)) [.leave ⟨.mutexLock .staging, m0, g0, tk + 2⟩]
        (.running (.inr ⟨m0, .inr ⟨g0, .inl none⟩⟩)) := by
      unfold stagingPrefixBody; apply BodyPrefix.inr_leave; exact readBind_leave _ _ _
    have hstep34 := replayPrimSite (code := code') (atom := atom)
      (owner := wAct tk) (ancestor := none) (e := .abi c ())
      (k := .mutexLock .staging) (a := m0) (v := g0)
      (cells := cells1) (cells' := cells2) (pub := pub) (drops := []) (drops' := [.guard .staging 0]) (rest := [])
      (hist := hist ++ [⟨wAct tk, .enterABI c ()⟩, ⟨wAct tk, .beginSite ⟨tk + 1⟩ (.mutexNew .staging) ()⟩,
        ⟨wAct tk, .returnSite ⟨.mutexNew .staging, (), m0, tk + 1⟩⟩]) (tk := tk + 2) (preds := [])
      (hsite := hcs _ _) (hprim := rfl) (hleaf := rfl)
      (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl) (howner := rfl) (hreg := wHeap_read)
      (hatom0 := by simpa [List.length_append] using hatom 3 (by omega))
      (hatom1 := by simpa [List.length_append, Label.action, siteAction] using hatom 4 (by omega))
      (heff := by
        refine ⟨⟨(), none, false, none⟩, false, (), ⟨(), some ((wLane, ⟨tk⟩), false), false, none⟩,
          by simp [cells1, smInit, StdMutexState.set, m0], rfl, rfl, ?_, rfl⟩
        simp [cells1, cells2, smInit, smHeld, m0, stdMutex_set_staging_eq])
      (hdraw' := rfl)
      (henter := bp henter34)
      (hleave := bp hleave34)
      (hup := rfl)
    have henter56 : BodyPrefix (stagingPrefixBody src errBody cont)
        (.running (.inr ⟨m0, .inr ⟨g0, .inl none⟩⟩)) [.enter (tk + 3) .fileOpen (src, createNewOpts)]
        (.waiting (.inr ⟨m0, .inr ⟨g0, .inl none⟩⟩) (tk + 3)) := by
      unfold stagingPrefixBody; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; exact readBind_enter _ _
    have hleave56 : BodyPrefix (stagingPrefixBody src errBody cont)
        (.waiting (.inr ⟨m0, .inr ⟨g0, .inl none⟩⟩) (tk + 3)) [.leave ⟨.fileOpen, (src, createNewOpts), .Ok f0, tk + 3⟩]
        (.running (.inr ⟨m0, .inr ⟨g0, .inr ⟨.Ok f0, .inl none⟩⟩⟩)) := by
      unfold stagingPrefixBody; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; exact readBind_leave _ _ _
    have hstep56 := replayPrimSite (code := code') (atom := atom)
      (owner := wAct tk) (ancestor := none) (e := .abi c ())
      (k := .fileOpen) (a := (src, createNewOpts)) (v := .Ok f0)
      (cells := cells2) (cells' := cells3) (pub := pub)
      (drops := [.guard .staging 0]) (drops' := [.staged src, .guard .staging 0]) (rest := [])
      (hist := hist ++ [⟨wAct tk, .enterABI c ()⟩,
        ⟨wAct tk, .beginSite ⟨tk + 1⟩ (.mutexNew .staging) ()⟩,
        ⟨wAct tk, .returnSite ⟨.mutexNew .staging, (), m0, tk + 1⟩⟩,
        ⟨wAct tk, .beginSite ⟨tk + 2⟩ (.mutexLock .staging) m0⟩,
        ⟨wAct tk, .returnSite ⟨.mutexLock .staging, m0, g0, tk + 2⟩⟩]) (tk := tk + 3) (preds := [])
      (hsite := hcs _ _) (hprim := rfl) (hleaf := rfl)
      (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl) (howner := rfl) (hreg := wHeap_read)
      (hatom0 := by simpa [List.length_append] using hatom 5 (by omega))
      (hatom1 := by simpa [List.length_append, Label.action, siteAction] using hatom 6 (by omega))
      (heff := by
        refine ⟨fsAfterOpen src, ⟨?_, fsAfterOpen_fresh src⟩, rfl, rfl⟩
        refine ⟨0, true, [], ?_, rfl, ?_⟩
        · simp [cells2, cells0, CellState.empty, FileState.empty, createNewOpts]
        · simp [cells2, cells0, CellState.empty, FileState.empty, fsAfterOpen, createNewOpts]
          funext h; by_cases hh : h = 0 <;> simp [hh])
      (hdraw' := rfl)
      (henter := bp henter56)
      (hleave := bp hleave56)
      (hup := by simp [UpdateDrops, createNewOpts])
    have henter78 : BodyPrefix (stagingPrefixBody src errBody cont)
        (.running (.inr ⟨m0, .inr ⟨g0, .inr ⟨.Ok f0, .inl none⟩⟩⟩)) [.enter (tk + 4) .bufNew (65536#usize, f0)]
        (.waiting (.inr ⟨m0, .inr ⟨g0, .inr ⟨.Ok f0, .inl none⟩⟩⟩) (tk + 4)) := by
      unfold stagingPrefixBody; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; exact readBind_enter _ _
    have hleave78 : BodyPrefix (stagingPrefixBody src errBody cont)
        (.waiting (.inr ⟨m0, .inr ⟨g0, .inr ⟨.Ok f0, .inl none⟩⟩⟩) (tk + 4)) [.leave ⟨.bufNew, (65536#usize, f0), w0, tk + 4⟩]
        (.running (.inr ⟨m0, .inr ⟨g0, .inr ⟨.Ok f0, .inr ⟨w0, (cont w0).entry⟩⟩⟩⟩)) := by
      unfold stagingPrefixBody; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; exact readBind_leave _ _ _
    have hstep78 := replayPrimSite (code := code') (atom := atom)
      (owner := wAct tk) (ancestor := none) (e := .abi c ())
      (k := .bufNew) (a := (65536#usize, f0)) (v := w0)
      (cells := cells3) (cells' := cells4) (pub := pub)
      (drops := [.staged src, .guard .staging 0]) (drops' := [.bufWriter 0 0, .staged src, .guard .staging 0]) (rest := [])
      (hist := hist ++ [⟨wAct tk, .enterABI c ()⟩,
        ⟨wAct tk, .beginSite ⟨tk + 1⟩ (.mutexNew .staging) ()⟩,
        ⟨wAct tk, .returnSite ⟨.mutexNew .staging, (), m0, tk + 1⟩⟩,
        ⟨wAct tk, .beginSite ⟨tk + 2⟩ (.mutexLock .staging) m0⟩,
        ⟨wAct tk, .returnSite ⟨.mutexLock .staging, m0, g0, tk + 2⟩⟩,
        ⟨wAct tk, .beginSite ⟨tk + 3⟩ .fileOpen (src, createNewOpts)⟩,
        ⟨wAct tk, .returnSite ⟨.fileOpen, (src, createNewOpts), .Ok f0, tk + 3⟩⟩]) (tk := tk + 4) (preds := [])
      (hsite := hcs _ _) (hprim := rfl) (hleaf := rfl)
      (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl) (howner := rfl) (hreg := wHeap_read)
      (hatom0 := by simpa [List.length_append] using hatom 7 (by omega))
      (hatom1 := by simpa [List.length_append, Label.action, siteAction] using hatom 8 (by omega))
      (heff := by
        refine ⟨fsAfterBufNew src, ⟨?_, fsAfterBufNew_fresh src⟩, rfl, rfl⟩
        refine ⟨rfl, by simp [cells3, fsAfterOpen, f0], ?_⟩
        simp [cells3, fsAfterOpen, fsAfterBufNew, f0]
        funext c; by_cases hc : c = 0 <;> simp [hc])
      (hdraw' := rfl)
      (henter := bp henter78)
      (hleave := bp hleave78)
      (hup := rfl)
    have hfull := ((BoundaryReplay.cons hstep0 (.nil _ _)).append hstep12).append hstep34 |>.append hstep56 |>.append hstep78
    simpa [stagingPrefixLabels, stagingAfterBufFrame, φ, CursorState.map, List.append_assoc] using hfull
  have hres := hcast code hcode hsite
  simpa [hcd] using hres


private def wLogNew (iid tk : Nat) : List (Label witnessABI 0) :=
  [⟨wAct tk, .enterABI (.newObj iid) ()⟩, ⟨wAct tk, .leaveABI (.newObj iid) () (iid : Nat) ()⟩]

private theorem caller_newObj01 :
    WellBehavedCaller witnessDiscipline (wLogNew 0 0 ++ wLogNew 1 1) := by
  have h1eq : wLogNew 0 0 ++ wLogNew 1 1 =
      wLogNew 0 0 ++ (⟨wAct 1, .enterABI (.newObj 1) ()⟩ :: [] ++ [⟨wAct 1, .leaveABI (.newObj 1) () (1 : Nat) ()⟩]) := rfl
  rw [h1eq]
  refine caller_append_normal (caller_newObj0 0) (by simp [wLogNew, OpenCalls])
    (fun l hl => by simp [wLogNew] at hl; rcases hl with rfl | rfl <;> rfl) rfl
    (fun _ h => nomatch h) (fun _ _ hu => by simp [witnessDiscipline] at hu)
    (fun p l post heq c₁ a₁ hobs => by
      have hm : l ∈ wLogNew 0 0 := heq ▸ List.mem_append_right _ List.mem_cons_self
      simp [wLogNew] at hm; rcases hm with rfl | rfl <;> cases hobs)

private theorem innerOnly_append {A : ABI} {xs ys : List (Label A 0)}
    (hx : InnerOnly xs) (hy : InnerOnly ys) : InnerOnly (xs ++ ys) := fun l hl =>
  (List.mem_append.mp hl).elim (hx l) (hy l)

private theorem innerOnly_stagingPrefixTail (c : WitnessCall) (src : std.path.PathBuf) (tk : Nat) :
    InnerOnly (stagingPrefixLabels c src tk).tail := by
  intro l hl
  simp only [stagingPrefixLabels, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, fun _ h => by cases h⟩

private def witnessEncodeErrTail (src : std.path.PathBuf) (data : Slice U8) (ioErr : core.io.error.Error) :
    List (Label witnessABI 0) :=
  let c : WitnessCall := .writeEncodeErr 0 src data
  let w0 : alloc.io.buffered.bufwriter.BufWriter std.fs.File := ⟨⟨0⟩, 0⟩
  [ ⟨wAct 1, .beginSite ⟨6⟩ .bufWriteAll (w0, data)⟩,
    ⟨wAct 1, .returnSite ⟨.bufWriteAll, (w0, data), (.Err ioErr, w0), 6⟩⟩,
    ⟨wAct 1, .dropBuffer 0 0⟩,
    ⟨wAct 1, .beginSite ⟨7⟩ .removeFile src⟩,
    ⟨wAct 1, .returnSite ⟨.removeFile, src, .Ok (), 7⟩⟩,
    ⟨wAct 1, .beginSite ⟨8⟩ (.mutexUnlock .staging) (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit)⟩,
    ⟨wAct 1, .returnSite ⟨.mutexUnlock .staging, (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit), (), 8⟩⟩,
    ⟨wAct 1, .leaveABI c () (.Err ioErr) ()⟩ ]

private def witnessEncodeErrLog (src : std.path.PathBuf) (data : Slice U8) (ioErr : core.io.error.Error) :
    List (Label witnessABI 0) :=
  wLogNew 0 0 ++ stagingPrefixLabels (.writeEncodeErr 0 src data) src 1 ++ witnessEncodeErrTail src data ioErr

private noncomputable def witnessEncodeErrCells (src : std.path.PathBuf) : CellState 0 :=
  { CellState.empty 0 with
    heap := wHeap,
    stdMutexes := smReleased false 17,
    files := fsAfterRemove (fsAfterDropBufPartial src) src }

private theorem witness_encode_err_replay (src : std.path.PathBuf) (data : Slice U8) (ioErr : core.io.error.Error) :
    BoundaryReplay (witnessPublicOps 0) (witnessAtom (witnessEncodeErrLog src data ioErr)) []
      (wBase witnessCode 0) (witnessEncodeErrLog src data ioErr)
      ⟨1, witnessEncodeErrCells src, laneStack [], 9⟩ := by
  let c : WitnessCall := .writeEncodeErr 0 src data
  let m0 : std.sync.poison.mutex.Mutex Unit := ⟨0, ()⟩
  let f0 : std.fs.File := ⟨0⟩
  let w0 : alloc.io.buffered.bufwriter.BufWriter std.fs.File := ⟨f0, 0⟩
  let lNew := wLogNew 0 0
  let lTail := witnessEncodeErrTail src data ioErr
  let log := witnessEncodeErrLog src data ioErr
  have hatom : ∀ i < 19, (witnessAtom log).event i = some ⟨wLane, [], .other⟩ := by
    intro i hi
    exact atom_event_of_all_other log (fun _ => [])
      (h := by simp [log, witnessEncodeErrLog, wLogNew, witnessEncodeErrTail, stagingPrefixLabels, wAct, Label.action, siteAction]) i hi
  have hnew := replayNewObj (atom := witnessAtom log) (cells := { CellState.empty 0 with heap := wHeap })
    (hist := []) (iid := 0) (tk := 0) wHeap_read (hatom 0 (by omega)) (hatom 1 (by omega))
  have hpref := replayStagingPrefix (c := c) (src := src)
    (errBody := fun m e => (gRead (.mutexUnlock .staging) ⟨0, ()⟩).bind fun _ => Body.lift (ok (.Err e, ())))
    (cont := writeEncodeErrCont src data) (atom := witnessAtom log) (pub := 1) (tk := 1) (hist := lNew)
    (by simp [witnessPublicOps, c]) rfl (fun i hi => by simpa [lNew, wLogNew] using hatom (2 + i) (by omega))
  let cellsB : CellState 0 :=
    { CellState.empty 0 with heap := wHeap, stdMutexes := smHeld 1 false none, files := fsAfterBufNew src }
  let cellsErr : CellState 0 := { cellsB with files := fsAfterPartialErr src }
  let cellsDrop : CellState 0 := { cellsB with files := fsAfterDropBufPartial src }
  let cellsRem : CellState 0 := { cellsB with files := fsAfterRemove (fsAfterDropBufPartial src) src }
  let cellsUnl : CellState 0 := { cellsRem with stdMutexes := smReleased false 17 }
  have hbw := replayPrimSite (code := witnessCode) (atom := witnessAtom log)
    (owner := wAct 1) (ancestor := none) (e := .abi c ())
    (k := .bufWriteAll) (a := (w0, data)) (v := (.Err ioErr, w0))
    (cells := cellsB) (cells' := cellsErr)
    (hist := lNew ++ stagingPrefixLabels c src 1) (tk := 6) (preds := [])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [lNew, wLogNew, stagingPrefixLabels] using hatom 11 (by omega)) (hatom1 := by simpa [lNew, wLogNew, stagingPrefixLabels, Label.action, siteAction] using hatom 12 (by omega))
    (heff := ⟨fsAfterPartialErr src, ⟨fsAfterPartialErr_effect src data ioErr, fsAfterPartialErr_fresh src⟩, rfl, rfl⟩)
    (hdraw' := rfl)
    (pub := 1) (drops := [.bufWriter 0 0, .staged src, .guard .staging 0])
    (drops' := [.bufWriter 0 0, .staged src, .guard .staging 0]) (rest := [])
    (f := .running (.inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inl none⟩⟩⟩⟩))
    (g := .inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inl none⟩⟩⟩⟩)
    (f' := .running (.inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inr ⟨(.Err ioErr, w0), .inl none⟩⟩⟩⟩⟩))
    (henter := by
      change BodyPrefix (writeEncodeErrBody src data) _ _ _
      unfold writeEncodeErrBody stagingPrefixBody writeEncodeErrCont
      apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter
      exact readBind_enter _ _)
    (hleave := by
      change BodyPrefix (writeEncodeErrBody src data) _ _ _
      unfold writeEncodeErrBody stagingPrefixBody writeEncodeErrCont
      apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave
      exact readBind_leave _ _ _)
    (hup := rfl)
  let fAfterBW : (witnessCode (.abi c ())).body.Frame :=
    .inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inr ⟨(.Err ioErr, w0), .inl none⟩⟩⟩⟩⟩
  have hdropStep : BoundaryStep (witnessPublicOps 0) (witnessAtom log)
      (lNew ++ stagingPrefixLabels c src 1 ++ [⟨wAct 1, .beginSite ⟨6⟩ .bufWriteAll (w0, data)⟩,
        ⟨wAct 1, .returnSite ⟨.bufWriteAll, (w0, data), (.Err ioErr, w0), 6⟩⟩])
      ⟨1, cellsErr, laneStack [⟨wAct 1, none, .abi c (), .running fAfterBW, false,
        [.bufWriter 0 0, .staged src, .guard .staging 0]⟩], 7⟩
      ⟨wAct 1, .dropBuffer 0 0⟩
      ⟨1, cellsDrop, laneStack [⟨wAct 1, none, .abi c (), .running fAfterBW, false,
        [.staged src, .guard .staging 0]⟩], 7⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read,
            ⟨fsAfterDropBufPartial src, fsAfterDropBufPartial_drop src, fsAfterDropBufPartial_fresh src, rfl, rfl⟩⟩,
            by simpa [lNew, wLogNew, stagingPrefixLabels, Label.action, wAct] using hatom 13 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            simp only [Resources.activations, wAct, laneStack_self, Label.bracket]
            exact .dropBuffer ⟨[], [.staged src, .guard .staging 0], rfl, rfl⟩
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  let fAfterRem : (witnessCode (.abi c ())).body.Frame :=
    .inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inr ⟨(.Err ioErr, w0), .inr ⟨.Ok (), .inl none⟩⟩⟩⟩⟩⟩
  let fDone : (witnessCode (.abi c ())).body.Frame :=
    .inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inr ⟨(.Err ioErr, w0), .inr ⟨.Ok (), .inr ⟨(), ()⟩⟩⟩⟩⟩⟩⟩
  have hrem := replayPrimSite (code := witnessCode) (atom := witnessAtom log)
    (owner := wAct 1) (ancestor := none) (e := .abi c ())
    (k := .removeFile) (a := src) (v := .Ok ())
    (cells := cellsDrop) (cells' := cellsRem) (pub := 1)
    (drops := [.staged src, .guard .staging 0]) (drops' := [.guard .staging 0]) (rest := [])
    (f := .running fAfterBW) (g := fAfterBW) (f' := .running fAfterRem)
    (hist := lNew ++ stagingPrefixLabels c src 1 ++
      [⟨wAct 1, .beginSite ⟨6⟩ .bufWriteAll (w0, data)⟩,
       ⟨wAct 1, .returnSite ⟨.bufWriteAll, (w0, data), (.Err ioErr, w0), 6⟩⟩,
       ⟨wAct 1, .dropBuffer 0 0⟩]) (tk := 7) (preds := [])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [lNew, wLogNew, stagingPrefixLabels] using hatom 14 (by omega))
    (hatom1 := by simpa [lNew, wLogNew, stagingPrefixLabels, Label.action, siteAction] using hatom 15 (by omega))
    (heff := ⟨fsAfterRemove (fsAfterDropBufPartial src) src,
      ⟨⟨by simp [cellsDrop, fsAfterDropBufPartial], rfl⟩,
       fsAfterRemove_fresh (fsAfterDropBufPartial_fresh src) src⟩, rfl, rfl⟩)
    (hdraw' := rfl)
    (henter := by
      change BodyPrefix (writeEncodeErrBody src data) _ _ _
      unfold writeEncodeErrBody stagingPrefixBody writeEncodeErrCont
      apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter
      apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; exact readBind_enter _ _)
    (hleave := by
      change BodyPrefix (writeEncodeErrBody src data) _ _ _
      unfold writeEncodeErrBody stagingPrefixBody writeEncodeErrCont
      apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave
      apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; exact readBind_leave _ _ _)
    (hup := ⟨fun _ d hd => (by simp at hd; rcases hd with rfl | rfl <;> rfl),
      .inr ⟨[], [.guard .staging 0], rfl, rfl⟩⟩)
  have hunl := replayPrimSite (code := witnessCode) (atom := witnessAtom log)
    (owner := wAct 1) (ancestor := none) (e := .abi c ())
    (k := .mutexUnlock .staging) (a := (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit)) (v := ())
    (cells := cellsRem) (cells' := cellsUnl) (pub := 1)
    (drops := [.guard .staging 0]) (drops' := []) (rest := [])
    (f := .running fAfterRem) (g := fAfterRem) (f' := .running fDone)
    (hist := lNew ++ stagingPrefixLabels c src 1 ++
      [⟨wAct 1, .beginSite ⟨6⟩ .bufWriteAll (w0, data)⟩,
       ⟨wAct 1, .returnSite ⟨.bufWriteAll, (w0, data), (.Err ioErr, w0), 6⟩⟩,
       ⟨wAct 1, .dropBuffer 0 0⟩,
       ⟨wAct 1, .beginSite ⟨7⟩ .removeFile src⟩,
       ⟨wAct 1, .returnSite ⟨.removeFile, src, .Ok (), 7⟩⟩]) (tk := 8) (preds := [])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [lNew, wLogNew, stagingPrefixLabels] using hatom 16 (by omega))
    (hatom1 := by simpa [lNew, wLogNew, stagingPrefixLabels, Label.action, siteAction] using hatom 17 (by omega))
    (heff := by
      refine ⟨⟨(), some ((wLane, ⟨1⟩), false), false, none⟩, ⟨(), none, false, some 17⟩,
        by simp [cellsRem, cellsB, smHeld, StdMutexState.set], rfl, ?_, rfl⟩
      simp [cellsRem, cellsUnl, cellsB, smHeld, smReleased, stdMutex_set_staging_eq])
    (hdraw' := rfl)
    (henter := by
      change BodyPrefix (writeEncodeErrBody src data) _ _ _
      unfold writeEncodeErrBody stagingPrefixBody writeEncodeErrCont
      apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter
      apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter
      exact readBind_enter _ _)
    (hleave := by
      change BodyPrefix (writeEncodeErrBody src data) _ _ _
      unfold writeEncodeErrBody stagingPrefixBody writeEncodeErrCont
      apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave
      apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave
      exact readBind_leave _ _ _)
    (hup := ⟨⟨[], [], rfl, rfl⟩, fun _ _ h => by cases h⟩)
  have hleaveStep : BoundaryStep (witnessPublicOps 0) (witnessAtom log)
      (lNew ++ stagingPrefixLabels c src 1 ++ lTail.take 7)
      ⟨1, cellsUnl, laneStack [⟨wAct 1, none, .abi c (), .running fDone, false, []⟩], 9⟩
      ⟨wAct 1, .leaveABI c () (.Err ioErr) ()⟩
      ⟨1, cellsUnl, laneStack [], 9⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, rfl, rfl⟩,
            by simpa [lNew, wLogNew, stagingPrefixLabels, lTail, witnessEncodeErrTail, Label.action, wAct, List.length_append] using hatom 18 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            simp only [Resources.activations, wAct, laneStack_self, Label.bracket]
            apply BracketStep.leave
            change FinishedFrom (writeEncodeErrBody src data) _ _ _
            unfold writeEncodeErrBody stagingPrefixBody writeEncodeErrCont
            apply FinishedFrom.inr; apply FinishedFrom.inr; apply FinishedFrom.inr
            apply FinishedFrom.inr; apply FinishedFrom.inr; apply FinishedFrom.inr
            apply FinishedFrom.inr; exact liftOk_finished (core.result.Result.Err ioErr, ())
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hrep : BoundaryReplay (witnessPublicOps 0) (witnessAtom log) [] (wBase witnessCode 0) log
      ⟨1, cellsUnl, laneStack [], 9⟩ := by
    have hbase : wBase witnessCode 0 = ⟨0, { CellState.empty 0 with heap := wHeap }, laneStack [], 0⟩ := by
      simp [wBase, laneStack_nil]
    rw [hbase]
    let fB : (witnessCode (.abi c ())).body.Frame :=
      .inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inl none⟩⟩⟩⟩
    have hpref' : BoundaryReplay (witnessPublicOps 0) (witnessAtom log) lNew
        ⟨1, { CellState.empty 0 with heap := wHeap }, laneStack [], 1⟩
        (stagingPrefixLabels c src 1)
        ⟨1, cellsB, laneStack [⟨wAct 1, none, .abi c (), .running fB,
          false, [.bufWriter 0 0, .staged src, .guard .staging 0]⟩], 6⟩ := hpref
    have h1 := (hnew.append (by simpa [lNew, wLogNew] using hpref')).append
      (by simpa [lNew, wLogNew, List.append_assoc] using hbw)
    have h2 := h1.append (by simpa [lNew, wLogNew, List.append_assoc] using BoundaryReplay.cons hdropStep (.nil _ _))
    have h3 := (h2.append (by simpa [lNew, wLogNew, List.append_assoc] using hrem)).append
      (by simpa [lNew, wLogNew, List.append_assoc] using hunl)
    have h4 := h3.append (by simpa [lNew, wLogNew, lTail, witnessEncodeErrTail, List.append_assoc] using BoundaryReplay.cons hleaveStep (.nil _ _))
    simpa [log, witnessEncodeErrLog, lNew, wLogNew, lTail, witnessEncodeErrTail, List.append_assoc] using h4
  exact hrep

private theorem witness_encode_err_caller (src : std.path.PathBuf) (data : Slice U8) (ioErr : core.io.error.Error) :
    WellBehavedCaller witnessDiscipline (witnessEncodeErrLog src data ioErr) ∧
    OpenCalls (witnessEncodeErrLog src data ioErr) = [] := by
  let c : WitnessCall := .writeEncodeErr 0 src data
  let lTail := witnessEncodeErrTail src data ioErr
  let inner1 : List (Label witnessABI 0) := (stagingPrefixLabels c src 1).tail ++ lTail.take 7
  have hlog_eq : witnessEncodeErrLog src data ioErr =
      wLogNew 0 0 ++ (⟨wAct 1, .enterABI c ()⟩ :: inner1 ++ [⟨wAct 1, .leaveABI c () (.Err ioErr) ()⟩]) := by
    simp [witnessEncodeErrLog, witnessEncodeErrTail, inner1, stagingPrefixLabels, lTail, c, List.append_assoc]
  have htailInner : InnerOnly (lTail.take 7) := by
    intro l hl
    simp only [lTail, witnessEncodeErrTail, List.take, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ h => by cases h⟩
  have hinner1 : InnerOnly inner1 := innerOnly_append (innerOnly_stagingPrefixTail c src 1) htailInner
  refine ⟨?_, ?_⟩
  · rw [hlog_eq]
    refine caller_append_normal (caller_newObj0 0) (by simp [wLogNew, OpenCalls])
      (fun l hl => by simp [wLogNew] at hl; rcases hl with rfl | rfl <;> rfl) rfl hinner1
      (fun h u hu => by
        simp [witnessDiscipline, c] at hu; obtain ⟨rfl, rfl⟩ := hu
        exact ⟨[⟨wAct 0, .enterABI (.newObj 0) ()⟩], ⟨wAct 0, .leaveABI (.newObj 0) () (0 : Nat) ()⟩, [], rfl,
          ⟨.newObj 0, (), 0, (), rfl, by simp [witnessDiscipline]⟩, fun _ h => nomatch h⟩)
      (fun p l post heq c₁ a₁ hobs => by
        have hmem : l ∈ wLogNew 0 0 := heq ▸ List.mem_append_right _ List.mem_cons_self
        simp [wLogNew] at hmem; rcases hmem with rfl | rfl <;> cases hobs)
  · rw [hlog_eq]; exact openCalls_append_normal (by simp [wLogNew, OpenCalls]) hinner1

/-- **Witness 1 (`encode` returns `Err`)**: full `BoundaryReplay` + `WellBehavedCaller` from
`ProcessStart`: `newObj 0` → `writeEncodeErr 0 src data` (`mutexNew .staging` → `mutexLock .staging` →
`fileOpen create_new` → `bufNew → w₀` → `bufWriteAll → Err` with partial write & cursor change
preserving `(b₀ → h₀ → inode 0)` → `dropBuffer 0 0` → `removeFile src` → `mutexUnlock .staging` →
normal `leaveABI (.Err ioErr)`). -/
theorem witness_encode_err (src : std.path.PathBuf) (data : Slice U8) (ioErr : core.io.error.Error) :
    ∃ (log : List (Label witnessABI 0)) (now : Resources witnessCode 0),
      ProcessStart (wBase witnessCode 0) 0 ∧
      BoundaryReplay (witnessPublicOps 0) (witnessAtom log) [] (wBase witnessCode 0) log now ∧
      WellBehavedCaller witnessDiscipline log ∧
      OpenCalls log = [] ∧
      now.cells.stdMutexes.entries .staging 0 = some ⟨(), none, false, some 17⟩ ∧
      now.cells.files.paths src.bytes = none ∧
      now.cells.files.buffers 0 = none := by
  obtain ⟨hcaller, hopen⟩ := witness_encode_err_caller src data ioErr
  refine ⟨witnessEncodeErrLog src data ioErr, ⟨1, witnessEncodeErrCells src, laneStack [], 9⟩,
    wBase_start witnessCode 0, witness_encode_err_replay src data ioErr, hcaller, hopen, ?_, ?_, ?_⟩
  · simp [witnessEncodeErrCells, smReleased, StdMutexState.set]
  · simp [witnessEncodeErrCells, fsAfterRemove]
  · simp [witnessEncodeErrCells, fsAfterRemove, fsAfterDropBufPartial]

private def witnessIntoInnerErrTail (src : std.path.PathBuf)
    (iiErr : alloc.io.buffered.IntoInnerError (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) :
    List (Label witnessABI 0) :=
  let c : WitnessCall := .writeIntoInnerErr 0 src
  let w0 : alloc.io.buffered.bufwriter.BufWriter std.fs.File := ⟨⟨0⟩, 0⟩
  [ ⟨wAct 1, .beginSite ⟨6⟩ .bufIntoInner w0⟩,
    ⟨wAct 1, .returnSite ⟨.bufIntoInner, w0, .Err iiErr, 6⟩⟩,
    ⟨wAct 1, .dropBuffer 0 0⟩,
    ⟨wAct 1, .beginSite ⟨7⟩ .removeFile src⟩,
    ⟨wAct 1, .returnSite ⟨.removeFile, src, .Ok (), 7⟩⟩,
    ⟨wAct 1, .beginSite ⟨8⟩ (.mutexUnlock .staging) (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit)⟩,
    ⟨wAct 1, .returnSite ⟨.mutexUnlock .staging, (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit), (), 8⟩⟩,
    ⟨wAct 1, .leaveABI c () (.Err iiErr) ()⟩ ]

private def witnessIntoInnerErrLog (src : std.path.PathBuf)
    (iiErr : alloc.io.buffered.IntoInnerError (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) :
    List (Label witnessABI 0) :=
  wLogNew 0 0 ++ stagingPrefixLabels (.writeIntoInnerErr 0 src) src 1 ++ witnessIntoInnerErrTail src iiErr

private theorem witness_intoInner_err_replay (src : std.path.PathBuf)
    (iiErr : alloc.io.buffered.IntoInnerError (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) :
    BoundaryReplay (witnessPublicOps 0) (witnessAtom (witnessIntoInnerErrLog src iiErr)) []
      (wBase witnessCode 0) (witnessIntoInnerErrLog src iiErr)
      ⟨1, witnessEncodeErrCells src, laneStack [], 9⟩ := by
  let c : WitnessCall := .writeIntoInnerErr 0 src
  let m0 : std.sync.poison.mutex.Mutex Unit := ⟨0, ()⟩
  let f0 : std.fs.File := ⟨0⟩
  let w0 : alloc.io.buffered.bufwriter.BufWriter std.fs.File := ⟨f0, 0⟩
  let lNew := wLogNew 0 0
  let lTail := witnessIntoInnerErrTail src iiErr
  let log := witnessIntoInnerErrLog src iiErr
  have hatom : ∀ i < 19, (witnessAtom log).event i = some ⟨wLane, [], .other⟩ := by
    intro i hi
    exact atom_event_of_all_other log (fun _ => [])
      (h := by simp [log, witnessIntoInnerErrLog, wLogNew, witnessIntoInnerErrTail, stagingPrefixLabels, wAct, Label.action, siteAction]) i hi
  have hnew := replayNewObj (atom := witnessAtom log) (cells := { CellState.empty 0 with heap := wHeap })
    (hist := []) (iid := 0) (tk := 0) wHeap_read (hatom 0 (by omega)) (hatom 1 (by omega))
  have hpref := replayStagingPrefix (c := c) (src := src)
    (errBody := fun m _ => (gRead (.mutexUnlock .staging) ⟨0, ()⟩).bind fun _ => Body.lift (ok (.Ok (), ())))
    (cont := writeIntoInnerErrCont src) (atom := witnessAtom log) (pub := 1) (tk := 1) (hist := lNew)
    (by simp [witnessPublicOps, c]) rfl (fun i hi => by simpa [lNew, wLogNew] using hatom (2 + i) (by omega))
  let cellsB : CellState 0 :=
    { CellState.empty 0 with heap := wHeap, stdMutexes := smHeld 1 false none, files := fsAfterBufNew src }
  let cellsErr : CellState 0 := { cellsB with files := fsAfterPartialErr src }
  let cellsDrop : CellState 0 := { cellsB with files := fsAfterDropBufPartial src }
  let cellsRem : CellState 0 := { cellsB with files := fsAfterRemove (fsAfterDropBufPartial src) src }
  let cellsUnl : CellState 0 := { cellsRem with stdMutexes := smReleased false 17 }
  have hbii := replayPrimSite (code := witnessCode) (atom := witnessAtom log)
    (owner := wAct 1) (ancestor := none) (e := .abi c ())
    (k := .bufIntoInner) (a := w0) (v := .Err iiErr)
    (cells := cellsB) (cells' := cellsErr)
    (hist := lNew ++ stagingPrefixLabels c src 1) (tk := 6) (preds := [])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [lNew, wLogNew, stagingPrefixLabels] using hatom 11 (by omega)) (hatom1 := by simpa [lNew, wLogNew, stagingPrefixLabels, Label.action, siteAction] using hatom 12 (by omega))
    (heff := ⟨fsAfterPartialErr src, ⟨fsAfterIntoInnerErr_effect src iiErr, fsAfterPartialErr_fresh src⟩, rfl, rfl⟩)
    (hdraw' := rfl)
    (pub := 1) (drops := [.bufWriter 0 0, .staged src, .guard .staging 0])
    (drops' := [.bufWriter 0 0, .staged src, .guard .staging 0]) (rest := [])
    (f := .running (.inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inl none⟩⟩⟩⟩))
    (g := .inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inl none⟩⟩⟩⟩)
    (f' := .running (.inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inr ⟨.Err iiErr, .inl none⟩⟩⟩⟩⟩))
    (henter := by
      change BodyPrefix (writeIntoInnerErrBody src) _ _ _
      unfold writeIntoInnerErrBody stagingPrefixBody writeIntoInnerErrCont
      apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter
      exact readBind_enter _ _)
    (hleave := by
      change BodyPrefix (writeIntoInnerErrBody src) _ _ _
      unfold writeIntoInnerErrBody stagingPrefixBody writeIntoInnerErrCont
      apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave
      exact readBind_leave _ _ _)
    (hup := rfl)
  let fAfterII : (witnessCode (.abi c ())).body.Frame :=
    .inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inr ⟨.Err iiErr, .inl none⟩⟩⟩⟩⟩
  have hdropStep : BoundaryStep (witnessPublicOps 0) (witnessAtom log)
      (lNew ++ stagingPrefixLabels c src 1 ++ [⟨wAct 1, .beginSite ⟨6⟩ .bufIntoInner w0⟩,
        ⟨wAct 1, .returnSite ⟨.bufIntoInner, w0, .Err iiErr, 6⟩⟩])
      ⟨1, cellsErr, laneStack [⟨wAct 1, none, .abi c (), .running fAfterII, false,
        [.bufWriter 0 0, .staged src, .guard .staging 0]⟩], 7⟩
      ⟨wAct 1, .dropBuffer 0 0⟩
      ⟨1, cellsDrop, laneStack [⟨wAct 1, none, .abi c (), .running fAfterII, false,
        [.staged src, .guard .staging 0]⟩], 7⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read,
            ⟨fsAfterDropBufPartial src, fsAfterDropBufPartial_drop src, fsAfterDropBufPartial_fresh src, rfl, rfl⟩⟩,
            by simpa [lNew, wLogNew, stagingPrefixLabels, Label.action, wAct] using hatom 13 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            simp only [Resources.activations, wAct, laneStack_self, Label.bracket]
            exact .dropBuffer ⟨[], [.staged src, .guard .staging 0], rfl, rfl⟩
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  let fAfterRem : (witnessCode (.abi c ())).body.Frame :=
    .inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inr ⟨.Err iiErr, .inr ⟨.Ok (), .inl none⟩⟩⟩⟩⟩⟩
  let fDone : (witnessCode (.abi c ())).body.Frame :=
    .inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inr ⟨.Err iiErr, .inr ⟨.Ok (), .inr ⟨(), ()⟩⟩⟩⟩⟩⟩⟩
  have hrem := replayPrimSite (code := witnessCode) (atom := witnessAtom log)
    (owner := wAct 1) (ancestor := none) (e := .abi c ())
    (k := .removeFile) (a := src) (v := .Ok ())
    (cells := cellsDrop) (cells' := cellsRem) (pub := 1)
    (drops := [.staged src, .guard .staging 0]) (drops' := [.guard .staging 0]) (rest := [])
    (f := .running fAfterII) (g := fAfterII) (f' := .running fAfterRem)
    (hist := lNew ++ stagingPrefixLabels c src 1 ++
      [⟨wAct 1, .beginSite ⟨6⟩ .bufIntoInner w0⟩,
       ⟨wAct 1, .returnSite ⟨.bufIntoInner, w0, .Err iiErr, 6⟩⟩,
       ⟨wAct 1, .dropBuffer 0 0⟩]) (tk := 7) (preds := [])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [lNew, wLogNew, stagingPrefixLabels] using hatom 14 (by omega))
    (hatom1 := by simpa [lNew, wLogNew, stagingPrefixLabels, Label.action, siteAction] using hatom 15 (by omega))
    (heff := ⟨fsAfterRemove (fsAfterDropBufPartial src) src,
      ⟨⟨by simp [cellsDrop, fsAfterDropBufPartial], rfl⟩,
       fsAfterRemove_fresh (fsAfterDropBufPartial_fresh src) src⟩, rfl, rfl⟩)
    (hdraw' := rfl)
    (henter := by
      change BodyPrefix (writeIntoInnerErrBody src) _ _ _
      unfold writeIntoInnerErrBody stagingPrefixBody writeIntoInnerErrCont
      apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter
      apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; exact readBind_enter _ _)
    (hleave := by
      change BodyPrefix (writeIntoInnerErrBody src) _ _ _
      unfold writeIntoInnerErrBody stagingPrefixBody writeIntoInnerErrCont
      apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave
      apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; exact readBind_leave _ _ _)
    (hup := ⟨fun _ d hd => (by simp at hd; rcases hd with rfl | rfl <;> rfl),
      .inr ⟨[], [.guard .staging 0], rfl, rfl⟩⟩)
  have hunl := replayPrimSite (code := witnessCode) (atom := witnessAtom log)
    (owner := wAct 1) (ancestor := none) (e := .abi c ())
    (k := .mutexUnlock .staging) (a := (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit)) (v := ())
    (cells := cellsRem) (cells' := cellsUnl) (pub := 1)
    (drops := [.guard .staging 0]) (drops' := []) (rest := [])
    (f := .running fAfterRem) (g := fAfterRem) (f' := .running fDone)
    (hist := lNew ++ stagingPrefixLabels c src 1 ++
      [⟨wAct 1, .beginSite ⟨6⟩ .bufIntoInner w0⟩,
       ⟨wAct 1, .returnSite ⟨.bufIntoInner, w0, .Err iiErr, 6⟩⟩,
       ⟨wAct 1, .dropBuffer 0 0⟩,
       ⟨wAct 1, .beginSite ⟨7⟩ .removeFile src⟩,
       ⟨wAct 1, .returnSite ⟨.removeFile, src, .Ok (), 7⟩⟩]) (tk := 8) (preds := [])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [lNew, wLogNew, stagingPrefixLabels] using hatom 16 (by omega))
    (hatom1 := by simpa [lNew, wLogNew, stagingPrefixLabels, Label.action, siteAction] using hatom 17 (by omega))
    (heff := by
      refine ⟨⟨(), some ((wLane, ⟨1⟩), false), false, none⟩, ⟨(), none, false, some 17⟩,
        by simp [cellsRem, cellsB, smHeld, StdMutexState.set], rfl, ?_, rfl⟩
      simp [cellsRem, cellsUnl, cellsB, smHeld, smReleased, stdMutex_set_staging_eq])
    (hdraw' := rfl)
    (henter := by
      change BodyPrefix (writeIntoInnerErrBody src) _ _ _
      unfold writeIntoInnerErrBody stagingPrefixBody writeIntoInnerErrCont
      apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter
      apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter
      exact readBind_enter _ _)
    (hleave := by
      change BodyPrefix (writeIntoInnerErrBody src) _ _ _
      unfold writeIntoInnerErrBody stagingPrefixBody writeIntoInnerErrCont
      apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave
      apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave
      exact readBind_leave _ _ _)
    (hup := ⟨⟨[], [], rfl, rfl⟩, fun _ _ h => by cases h⟩)
  have hleaveStep : BoundaryStep (witnessPublicOps 0) (witnessAtom log)
      (lNew ++ stagingPrefixLabels c src 1 ++ lTail.take 7)
      ⟨1, cellsUnl, laneStack [⟨wAct 1, none, .abi c (), .running fDone, false, []⟩], 9⟩
      ⟨wAct 1, .leaveABI c () (.Err iiErr) ()⟩
      ⟨1, cellsUnl, laneStack [], 9⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, rfl, rfl⟩,
            by simpa [lNew, wLogNew, stagingPrefixLabels, lTail, witnessIntoInnerErrTail, Label.action, wAct, List.length_append] using hatom 18 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            simp only [Resources.activations, wAct, laneStack_self, Label.bracket]
            apply BracketStep.leave
            change FinishedFrom (writeIntoInnerErrBody src) _ _ _
            unfold writeIntoInnerErrBody stagingPrefixBody writeIntoInnerErrCont
            apply FinishedFrom.inr; apply FinishedFrom.inr; apply FinishedFrom.inr
            apply FinishedFrom.inr; apply FinishedFrom.inr; apply FinishedFrom.inr
            apply FinishedFrom.inr; exact liftOk_finished (core.result.Result.Err iiErr, ())
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hrep : BoundaryReplay (witnessPublicOps 0) (witnessAtom log) [] (wBase witnessCode 0) log
      ⟨1, cellsUnl, laneStack [], 9⟩ := by
    have hbase : wBase witnessCode 0 = ⟨0, { CellState.empty 0 with heap := wHeap }, laneStack [], 0⟩ := by
      simp [wBase, laneStack_nil]
    rw [hbase]
    let fB : (witnessCode (.abi c ())).body.Frame :=
      .inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inl none⟩⟩⟩⟩
    have hpref' : BoundaryReplay (witnessPublicOps 0) (witnessAtom log) lNew
        ⟨1, { CellState.empty 0 with heap := wHeap }, laneStack [], 1⟩
        (stagingPrefixLabels c src 1)
        ⟨1, cellsB, laneStack [⟨wAct 1, none, .abi c (), .running fB,
          false, [.bufWriter 0 0, .staged src, .guard .staging 0]⟩], 6⟩ := hpref
    have h1 := (hnew.append (by simpa [lNew, wLogNew] using hpref')).append
      (by simpa [lNew, wLogNew, List.append_assoc] using hbii)
    have h2 := h1.append (by simpa [lNew, wLogNew, List.append_assoc] using BoundaryReplay.cons hdropStep (.nil _ _))
    have h3 := (h2.append (by simpa [lNew, wLogNew, List.append_assoc] using hrem)).append
      (by simpa [lNew, wLogNew, List.append_assoc] using hunl)
    have h4 := h3.append (by simpa [lNew, wLogNew, lTail, witnessIntoInnerErrTail, List.append_assoc] using BoundaryReplay.cons hleaveStep (.nil _ _))
    simpa [log, witnessIntoInnerErrLog, lNew, wLogNew, lTail, witnessIntoInnerErrTail, List.append_assoc] using h4
  exact hrep

private theorem witness_intoInner_err_caller (src : std.path.PathBuf)
    (iiErr : alloc.io.buffered.IntoInnerError (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) :
    WellBehavedCaller witnessDiscipline (witnessIntoInnerErrLog src iiErr) ∧
    OpenCalls (witnessIntoInnerErrLog src iiErr) = [] := by
  let c : WitnessCall := .writeIntoInnerErr 0 src
  let lTail := witnessIntoInnerErrTail src iiErr
  let inner2 : List (Label witnessABI 0) := (stagingPrefixLabels c src 1).tail ++ lTail.take 7
  have hlog_eq : witnessIntoInnerErrLog src iiErr =
      wLogNew 0 0 ++ (⟨wAct 1, .enterABI c ()⟩ :: inner2 ++ [⟨wAct 1, .leaveABI c () (.Err iiErr) ()⟩]) := by
    simp [witnessIntoInnerErrLog, witnessIntoInnerErrTail, inner2, stagingPrefixLabels, lTail, c, List.append_assoc]
  have htailInner : InnerOnly (lTail.take 7) := by
    intro l hl
    simp only [lTail, witnessIntoInnerErrTail, List.take, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ h => by cases h⟩
  have hinner2 : InnerOnly inner2 := innerOnly_append (innerOnly_stagingPrefixTail c src 1) htailInner
  refine ⟨?_, ?_⟩
  · rw [hlog_eq]
    refine caller_append_normal (caller_newObj0 0) (by simp [wLogNew, OpenCalls])
      (fun l hl => by simp [wLogNew] at hl; rcases hl with rfl | rfl <;> rfl) rfl hinner2
      (fun h u hu => by
        simp [witnessDiscipline, c] at hu; obtain ⟨rfl, rfl⟩ := hu
        exact ⟨[⟨wAct 0, .enterABI (.newObj 0) ()⟩], ⟨wAct 0, .leaveABI (.newObj 0) () (0 : Nat) ()⟩, [], rfl,
          ⟨.newObj 0, (), 0, (), rfl, by simp [witnessDiscipline]⟩, fun _ h => nomatch h⟩)
      (fun p l post heq c₁ a₁ hobs => by
        have hmem : l ∈ wLogNew 0 0 := heq ▸ List.mem_append_right _ List.mem_cons_self
        simp [wLogNew] at hmem; rcases hmem with rfl | rfl <;> cases hobs)
  · rw [hlog_eq]; exact openCalls_append_normal (by simp [wLogNew, OpenCalls]) hinner2

/-- **Witness 2 (`bufIntoInner` returns `Err`)**: full `BoundaryReplay` + `WellBehavedCaller` from
`ProcessStart`: `bufIntoInner` returns `Err` (retaining `.bufWriter 0 0` in `drops` for
`IntoInnerError` and preserving `(b₀ → h₀ → inode 0)`), followed by `dropBuffer 0 0` strictly
**before** `removeFile src` (`staged.discard`), `mutexUnlock .staging`, and normal `leaveABI`. -/
theorem witness_intoInner_err (src : std.path.PathBuf)
    (iiErr : alloc.io.buffered.IntoInnerError (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) :
    ∃ (log : List (Label witnessABI 0)) (now : Resources witnessCode 0),
      ProcessStart (wBase witnessCode 0) 0 ∧
      BoundaryReplay (witnessPublicOps 0) (witnessAtom log) [] (wBase witnessCode 0) log now ∧
      WellBehavedCaller witnessDiscipline log ∧
      OpenCalls log = [] ∧
      now.cells.stdMutexes.entries .staging 0 = some ⟨(), none, false, some 17⟩ ∧
      now.cells.files.paths src.bytes = none ∧
      now.cells.files.buffers 0 = none := by
  obtain ⟨hcaller, hopen⟩ := witness_intoInner_err_caller src iiErr
  refine ⟨witnessIntoInnerErrLog src iiErr, ⟨1, witnessEncodeErrCells src, laneStack [], 9⟩,
    wBase_start witnessCode 0, witness_intoInner_err_replay src iiErr, hcaller, hopen, ?_, ?_, ?_⟩
  · simp [witnessEncodeErrCells, smReleased, StdMutexState.set]
  · simp [witnessEncodeErrCells, fsAfterRemove]
  · simp [witnessEncodeErrCells, fsAfterRemove, fsAfterDropBufPartial]

private def witnessUnwindTail (src : std.path.PathBuf) : List (Label witnessABI 0) :=
  let cU : WitnessCall := .writeUnwind 0 src
  [ ⟨wAct 2, .dropBuffer 0 0⟩,
    ⟨wAct 2, .beginStagedDrop ⟨7⟩ src⟩,
    ⟨wAct 7, .beginSite ⟨8⟩ .removeFile src⟩,
    ⟨wAct 7, .returnSite ⟨.removeFile, src, .Ok (), 8⟩⟩,
    ⟨wAct 2, .endStagedDrop ⟨7⟩ src⟩,
    ⟨wAct 2, .unwindMutex .staging 0 ()⟩,
    ⟨wAct 2, .leaveUnwoundABI cU ()⟩ ]

private def witnessUnwindRes : List (Label witnessABI 0) :=
  let cR : WitnessCall := .resumedWrite 1
  let m0 : std.sync.poison.mutex.Mutex Unit := ⟨0, ()⟩
  let gErr : core.result.Result (std.sync.poison.mutex.MutexGuard Unit)
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard Unit)) := .Err ⟨⟨0, ()⟩⟩
  [ ⟨wAct 9, .enterABI cR ()⟩,
    ⟨wAct 9, .beginSite ⟨10⟩ (.mutexNew .staging) ()⟩,
    ⟨wAct 9, .returnSite ⟨.mutexNew .staging, (), m0, 10⟩⟩,
    ⟨wAct 9, .beginSite ⟨11⟩ (.mutexLock .staging) m0⟩,
    ⟨wAct 9, .returnSite ⟨.mutexLock .staging, m0, gErr, 11⟩⟩,
    ⟨wAct 9, .beginSite ⟨12⟩ (.mutexUnlock .staging) (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit)⟩,
    ⟨wAct 9, .returnSite ⟨.mutexUnlock .staging, (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit), (), 12⟩⟩,
    ⟨wAct 9, .leaveABI cR () () ()⟩ ]

private def witnessUnwindPre (src : std.path.PathBuf) : List (Label witnessABI 0) :=
  wLogNew 0 0 ++ wLogNew 1 1 ++ stagingPrefixLabels (.writeUnwind 0 src) src 2 ++ witnessUnwindTail src

private def witnessUnwindLog (src : std.path.PathBuf) : List (Label witnessABI 0) :=
  witnessUnwindPre src ++ witnessUnwindRes

private def witnessUnwindPreds : Nat → List Nat := fun pos => if pos = 24 then [18] else []

private noncomputable def witnessUnwindCellsMid (src : std.path.PathBuf) : CellState 0 :=
  { CellState.empty 0 with
    heap := wHeap,
    stdMutexes := smReleased true 18,
    files := fsAfterRemove (fsAfterDropBufEmpty src) src }

private noncomputable def witnessUnwindCellsEnd (src : std.path.PathBuf) : CellState 0 :=
  { witnessUnwindCellsMid src with stdMutexes := smReleased true 26 }

private theorem witness_unwind_atom (src : std.path.PathBuf) :
    ∀ i < 28, (witnessAtom (witnessUnwindLog src) witnessUnwindPreds).event i =
      some ⟨wLane, witnessUnwindPreds i, .other⟩ := by
  intro i hi
  exact atom_event_of_all_other (witnessUnwindLog src) witnessUnwindPreds
    (by simp [witnessUnwindLog, witnessUnwindPre, wLogNew, witnessUnwindTail, witnessUnwindRes,
              stagingPrefixLabels, wAct, Label.action, siteAction]) i hi

private theorem witness_unwind_replay_part1 (src : std.path.PathBuf) :
    BoundaryReplay (witnessPublicOps 0) (witnessAtom (witnessUnwindLog src) witnessUnwindPreds) []
      (wBase witnessCode 0) (witnessUnwindPre src)
      ⟨2, witnessUnwindCellsMid src, laneStack [], 9⟩ := by
  let cU : WitnessCall := .writeUnwind 0 src
  let m0 : std.sync.poison.mutex.Mutex Unit := ⟨0, ()⟩
  let f0 : std.fs.File := ⟨0⟩
  let w0 : alloc.io.buffered.bufwriter.BufWriter std.fs.File := ⟨f0, 0⟩
  let lNew0 := wLogNew 0 0
  let lNew1 := wLogNew 1 1
  let lUnwTail := witnessUnwindTail src
  let log := witnessUnwindLog src
  let preds := witnessUnwindPreds
  have hatom := witness_unwind_atom src
  let cells0 : CellState 0 := { CellState.empty 0 with heap := wHeap }
  let cellsB : CellState 0 :=
    { cells0 with stdMutexes := smHeld 2 false none, files := fsAfterBufNew src }
  let cellsDrop : CellState 0 := { cellsB with files := fsAfterDropBufEmpty src }
  let cellsRem : CellState 0 := { cellsB with files := fsAfterRemove (fsAfterDropBufEmpty src) src }
  let cellsUnw : CellState 0 := { cellsRem with stdMutexes := smReleased true 18 }
  have hnew0 := replayNewObj (atom := witnessAtom log preds) (cells := cells0)
    (hist := []) (iid := 0) (tk := 0) wHeap_read (by simpa [preds, witnessUnwindPreds] using hatom 0 (by omega))
    (by simpa [preds, witnessUnwindPreds] using hatom 1 (by omega))
  have hnew1 := replayNewObj (atom := witnessAtom log preds) (cells := cells0)
    (hist := lNew0) (iid := 1) (tk := 1) wHeap_read (by simpa [lNew0, wLogNew, preds, witnessUnwindPreds] using hatom 2 (by omega))
    (by simpa [lNew0, wLogNew, preds, witnessUnwindPreds] using hatom 3 (by omega))
  have hpref := replayStagingPrefix (c := cU) (src := src)
    (errBody := fun m _ => (gRead (.mutexUnlock .staging) ⟨0, ()⟩).bind fun _ => Body.lift (ok ((), ())))
    (cont := writeUnwindCont) (atom := witnessAtom log preds) (pub := 2) (tk := 2) (hist := lNew0 ++ lNew1)
    (by simp [witnessPublicOps, cU]) rfl (fun i hi => by
      have hne : 4 + i ≠ 24 := by omega
      simpa [lNew0, wLogNew, lNew1, preds, witnessUnwindPreds, hne] using hatom (4 + i) (by omega))
  let fU : (witnessCode (.abi cU ())).body.Frame :=
    .inr ⟨m0, .inr ⟨.Ok ⟨0, ()⟩, .inr ⟨.Ok f0, .inr ⟨w0, .inl none⟩⟩⟩⟩
  let h0 : List (Label witnessABI 0) := lNew0 ++ lNew1 ++ stagingPrefixLabels cU src 2
  have hdropStep : BoundaryStep (witnessPublicOps 0) (witnessAtom log preds) h0
      ⟨2, cellsB, laneStack [⟨wAct 2, none, .abi cU (), .running fU, false,
        [.bufWriter 0 0, .staged src, .guard .staging 0]⟩], 7⟩
      ⟨wAct 2, .dropBuffer 0 0⟩
      ⟨2, cellsDrop, laneStack [⟨wAct 2, none, .abi cU (), .running fU, false,
        [.staged src, .guard .staging 0]⟩], 7⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read,
            ⟨fsAfterDropBufEmpty src, fsAfterDropBufEmpty_drop src, fsAfterDropBufEmpty_fresh src, rfl, rfl⟩⟩,
            by simpa [h0, wLogNew, lNew0, lNew1, stagingPrefixLabels, preds, witnessUnwindPreds, Label.action, wAct] using hatom 13 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            simp only [Resources.activations, wAct, laneStack_self, Label.bracket]
            exact .dropBuffer ⟨[], [.staged src, .guard .staging 0], rfl, rfl⟩
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hbeginDrop : BoundaryStep (witnessPublicOps 0) (witnessAtom log preds)
      (h0 ++ [⟨wAct 2, .dropBuffer 0 0⟩])
      ⟨2, cellsDrop, laneStack [⟨wAct 2, none, .abi cU (), .running fU, false,
        [.staged src, .guard .staging 0]⟩], 7⟩
      ⟨wAct 2, .beginStagedDrop ⟨7⟩ src⟩
      ⟨2, cellsDrop, laneStack [Saved.start witnessCode (wAct 7) (some (wAct 2)) (.stagedDrop src),
        ⟨wAct 2, none, .abi cU (), .running fU, true, [.staged src, .guard .staging 0]⟩], 8⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, rfl, rfl⟩,
            by simpa [h0, wLogNew, lNew0, lNew1, stagingPrefixLabels, preds, witnessUnwindPreds, Label.action, wAct] using hatom 14 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            simp only [Resources.activations, wAct, laneStack_self, Label.bracket]
            exact .beginStagedDrop rfl rfl List.mem_cons_self
              (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> rfl)
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  obtain ⟨f_drop_r, res_drop, hdrop_enter, hdrop_leave, hdrop_fin⟩ :=
    stagedDropEntryCode_steps (A := witnessABI) src 8
  have hchildRem := replayPrimSite (code := witnessCode) (atom := witnessAtom log preds)
    (owner := wAct 7) (ancestor := some (wAct 2)) (e := .stagedDrop src)
    (k := .removeFile) (a := src) (v := .Ok ())
    (cells := cellsDrop) (cells' := cellsRem) (pub := 2) (drops := [])
    (rest := [⟨wAct 2, none, .abi cU (), .running fU, true, [.staged src, .guard .staging 0]⟩])
    (hist := h0 ++ [⟨wAct 2, .dropBuffer 0 0⟩, ⟨wAct 2, .beginStagedDrop ⟨7⟩ src⟩]) (tk := 8) (preds := [])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [h0, wLogNew, lNew0, lNew1, stagingPrefixLabels, preds, witnessUnwindPreds] using hatom 15 (by omega))
    (hatom1 := by simpa [h0, wLogNew, lNew0, lNew1, stagingPrefixLabels, preds, witnessUnwindPreds, Label.action, siteAction] using hatom 16 (by omega))
    (heff := ⟨fsAfterRemove (fsAfterDropBufEmpty src) src,
      ⟨⟨by simp [cellsDrop, fsAfterDropBufEmpty, fsAfterOpen], rfl⟩,
       fsAfterRemove_fresh (fsAfterDropBufEmpty_fresh src) src⟩, rfl, rfl⟩)
    (hdraw' := rfl)
    (henter := hdrop_enter) (hleave := hdrop_leave)
    (hup := ⟨fun h => (by cases h), .inl ⟨by simp, rfl⟩⟩)
  have hendDrop : BoundaryStep (witnessPublicOps 0) (witnessAtom log preds)
      (h0 ++ lUnwTail.take 4)
      ⟨2, cellsRem, laneStack [⟨wAct 7, some (wAct 2), .stagedDrop src, .running (res_drop (.Ok ())), false, []⟩,
        ⟨wAct 2, none, .abi cU (), .running fU, true, [.staged src, .guard .staging 0]⟩], 9⟩
      ⟨wAct 2, .endStagedDrop ⟨7⟩ src⟩
      ⟨2, cellsRem, laneStack [⟨wAct 2, none, .abi cU (), .running fU, true, [.guard .staging 0]⟩], 9⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, rfl, rfl⟩,
            by simpa [h0, wLogNew, lNew0, lNew1, stagingPrefixLabels, lUnwTail, witnessUnwindTail, preds, witnessUnwindPreds, Label.action, wAct] using hatom 17 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            simp only [Resources.activations, wAct, laneStack_self, Label.bracket]
            exact .endStagedDrop hdrop_fin ⟨[], [.guard .staging 0], rfl, rfl⟩
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hunwMut : BoundaryStep (witnessPublicOps 0) (witnessAtom log preds)
      (h0 ++ lUnwTail.take 5)
      ⟨2, cellsRem, laneStack [⟨wAct 2, none, .abi cU (), .running fU, true, [.guard .staging 0]⟩], 9⟩
      ⟨wAct 2, .unwindMutex .staging 0 ()⟩
      ⟨2, cellsUnw, laneStack [⟨wAct 2, none, .abi cU (), .running fU, true, []⟩], 9⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, by
            refine ⟨⟨(), some ((wLane, ⟨2⟩), false), false, none⟩, ⟨(), none, true, some 18⟩,
              by simp [cellsRem, cellsB, smHeld, StdMutexState.set], rfl, ?_, rfl⟩
            simp [cellsRem, cellsUnw, cellsB, smHeld, smReleased, stdMutex_set_staging_eq]⟩,
            by simpa [h0, wLogNew, lNew0, lNew1, stagingPrefixLabels, lUnwTail, witnessUnwindTail, preds, witnessUnwindPreds, Label.action, wAct] using hatom 18 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            simp only [Resources.activations, wAct, laneStack_self, Label.bracket]
            exact .unwindMutex ⟨[], [], rfl, rfl⟩ (fun _ _ h => by cases h)
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hleaveUnw : BoundaryStep (witnessPublicOps 0) (witnessAtom log preds)
      (h0 ++ lUnwTail.take 6)
      ⟨2, cellsUnw, laneStack [⟨wAct 2, none, .abi cU (), .running fU, true, []⟩], 9⟩
      ⟨wAct 2, .leaveUnwoundABI cU ()⟩
      ⟨2, cellsUnw, laneStack [], 9⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, rfl, rfl⟩,
            by simpa [h0, wLogNew, lNew0, lNew1, stagingPrefixLabels, lUnwTail, witnessUnwindTail, preds, witnessUnwindPreds, Label.action, wAct] using hatom 19 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by simp only [Resources.activations, wAct, laneStack_self, Label.bracket]; exact .leaveUnwoundABI
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hbase : wBase witnessCode 0 = ⟨0, cells0, laneStack [], 0⟩ := by simp [wBase, cells0, laneStack_nil]
  rw [hbase]
  have hpref' : BoundaryReplay (witnessPublicOps 0) (witnessAtom log preds) (lNew0 ++ lNew1)
      ⟨2, cells0, laneStack [], 2⟩
      (stagingPrefixLabels cU src 2)
      ⟨2, cellsB, laneStack [⟨wAct 2, none, .abi cU (), .running fU, false,
        [.bufWriter 0 0, .staged src, .guard .staging 0]⟩], 7⟩ := hpref
  have ht4 : lUnwTail.take 4 =
      [⟨wAct 2, .dropBuffer 0 0⟩, ⟨wAct 2, .beginStagedDrop ⟨7⟩ src⟩,
       ⟨wAct 7, .beginSite ⟨8⟩ .removeFile src⟩, ⟨wAct 7, .returnSite ⟨.removeFile, src, .Ok (), 8⟩⟩] := rfl
  have ht5 : lUnwTail.take 5 = lUnwTail.take 4 ++ [⟨wAct 2, .endStagedDrop ⟨7⟩ src⟩] := rfl
  have ht6 : lUnwTail.take 6 = lUnwTail.take 5 ++ [⟨wAct 2, .unwindMutex .staging 0 ()⟩] := rfl
  have rA := (hnew0.append (by simpa [lNew0, wLogNew] using hnew1)).append
    (by simpa [lNew0, wLogNew, lNew1, List.append_assoc] using hpref')
  have rB := (rA.append (by simpa [h0, wLogNew, lNew0, lNew1, List.append_assoc] using (BoundaryReplay.cons hdropStep (.nil _ _)))).append
    (by simpa [h0, wLogNew, lNew0, lNew1, List.append_assoc] using BoundaryReplay.cons hbeginDrop (.nil _ _))
  have hchildRem' : BoundaryReplay (witnessPublicOps 0) (witnessAtom log preds)
      (h0 ++ [⟨wAct 2, .dropBuffer 0 0⟩, ⟨wAct 2, .beginStagedDrop ⟨7⟩ src⟩])
      ⟨2, cellsDrop, laneStack [Saved.start witnessCode (wAct 7) (some (wAct 2)) (.stagedDrop src),
        ⟨wAct 2, none, .abi cU (), .running fU, true, [.staged src, .guard .staging 0]⟩], 8⟩
      [⟨wAct 7, .beginSite ⟨8⟩ .removeFile src⟩, ⟨wAct 7, .returnSite ⟨.removeFile, src, .Ok (), 8⟩⟩]
      ⟨2, cellsRem, laneStack [⟨wAct 7, some (wAct 2), .stagedDrop src, .running (res_drop (.Ok ())), false, []⟩,
        ⟨wAct 2, none, .abi cU (), .running fU, true, [.staged src, .guard .staging 0]⟩], 9⟩ := hchildRem
  have rC := (rB.append (by simpa [h0, wLogNew, lNew0, lNew1, List.append_assoc] using hchildRem')).append
    (by simpa [h0, wLogNew, lNew0, lNew1, ht4, List.append_assoc] using BoundaryReplay.cons hendDrop (.nil _ _))
  have rD := (rC.append (by simpa [h0, wLogNew, lNew0, lNew1, ht5, ht4, List.append_assoc] using (BoundaryReplay.cons hunwMut (.nil _ _)))).append
    (by simpa [h0, wLogNew, lNew0, lNew1, ht6, ht5, ht4, List.append_assoc] using BoundaryReplay.cons hleaveUnw (.nil _ _))
  simpa [witnessUnwindPre, witnessUnwindTail, witnessUnwindCellsMid, wLogNew, h0, lNew0, lNew1, lUnwTail, log, cellsUnw, cellsRem, cellsB, cells0, cU, List.append_assoc] using rD

private theorem witness_unwind_replay_part2 (src : std.path.PathBuf) :
    BoundaryReplay (witnessPublicOps 0) (witnessAtom (witnessUnwindLog src) witnessUnwindPreds)
      (witnessUnwindPre src)
      (⟨2, witnessUnwindCellsMid src, laneStack [], 9⟩ : Resources witnessCode 0) witnessUnwindRes
      ⟨2, witnessUnwindCellsEnd src, laneStack [], 13⟩ := by
  let cU : WitnessCall := .writeUnwind 0 src
  let cR : WitnessCall := .resumedWrite 1
  let m0 : std.sync.poison.mutex.Mutex Unit := ⟨0, ()⟩
  let gErr : core.result.Result (std.sync.poison.mutex.MutexGuard Unit)
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard Unit)) := .Err ⟨⟨0, ()⟩⟩
  let lNew0 := wLogNew 0 0
  let lNew1 := wLogNew 1 1
  let lUnwTail := witnessUnwindTail src
  let lRes := witnessUnwindRes
  let log := witnessUnwindLog src
  let preds := witnessUnwindPreds
  have hatom := witness_unwind_atom src
  let h0 : List (Label witnessABI 0) := lNew0 ++ lNew1 ++ stagingPrefixLabels cU src 2
  let cellsRem : CellState 0 := { CellState.empty 0 with heap := wHeap, stdMutexes := smHeld 2 false none, files := fsAfterRemove (fsAfterDropBufEmpty src) src }
  let cellsUnw : CellState 0 := { cellsRem with stdMutexes := smReleased true 18 }
  let cellsResHeld : CellState 0 := { cellsRem with stdMutexes := smHeld 9 true (some 18) }
  let cellsResUnl : CellState 0 := { cellsRem with stdMutexes := smReleased true 26 }
  let h1 : List (Label witnessABI 0) := h0 ++ lUnwTail
  have hresEnter : BoundaryStep (witnessPublicOps 0) (witnessAtom log preds) h1
      ⟨2, cellsUnw, laneStack [], 9⟩
      ⟨wAct 9, .enterABI cR ()⟩
      ⟨2, cellsUnw, laneStack [Saved.start witnessCode (wAct 9) none (.abi cR ())], 10⟩ :=
    { publicEffect := ⟨_, wHeap_declaring, by simp [witnessPublicOps, cR]⟩
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, rfl, rfl⟩,
            by simpa [h1, h0, lNew0, lNew1, lUnwTail, lRes, wLogNew, witnessUnwindTail, witnessUnwindRes, stagingPrefixLabels, preds, witnessUnwindPreds, Label.action, wAct] using hatom 20 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by simp only [Resources.activations, wAct, laneStack_self, Label.bracket]; exact .enter rfl
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  let fRes1 : (witnessCode (.abi cR ())).body.Frame := .inr ⟨m0, .inl none⟩
  let fRes2 : (witnessCode (.abi cR ())).body.Frame := .inr ⟨m0, .inr ⟨gErr, .inl none⟩⟩
  let fResDone : (witnessCode (.abi cR ())).body.Frame := .inr ⟨m0, .inr ⟨gErr, .inr ⟨(), ()⟩⟩⟩
  have hresNew := replayPrimSite (code := witnessCode) (atom := witnessAtom log preds)
    (owner := wAct 9) (ancestor := none) (e := .abi cR ())
    (k := .mutexNew .staging) (a := ()) (v := m0)
    (cells := cellsUnw) (cells' := cellsUnw) (pub := 2) (drops := []) (drops' := []) (rest := [])
    (f := .running (.inl none)) (g := .inl none) (f' := .running fRes1)
    (hist := h1 ++ [⟨wAct 9, .enterABI cR ()⟩]) (tk := 10) (preds := [])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [h1, h0, lNew0, lNew1, lUnwTail, lRes, wLogNew, witnessUnwindTail, witnessUnwindRes, stagingPrefixLabels, preds, witnessUnwindPreds] using hatom 21 (by omega))
    (hatom1 := by simpa [h1, h0, lNew0, lNew1, lUnwTail, lRes, wLogNew, witnessUnwindTail, witnessUnwindRes, stagingPrefixLabels, preds, witnessUnwindPreds, Label.action, siteAction] using hatom 22 (by omega))
    (heff := by refine ⟨rfl, ?_, rfl⟩; simp [cellsUnw, smReleased, StdMutexState.set])
    (hdraw' := rfl)
    (henter := readBind_enter (k := .mutexNew .staging) _ 10)
    (hleave := readBind_leave (k := .mutexNew .staging) _ m0 10) (hup := rfl)
  have hresLock := replayPrimSite (code := witnessCode) (atom := witnessAtom log preds)
    (owner := wAct 9) (ancestor := none) (e := .abi cR ())
    (k := .mutexLock .staging) (a := m0) (v := gErr)
    (cells := cellsUnw) (cells' := cellsResHeld) (pub := 2)
    (drops := []) (drops' := [.guard .staging 0]) (rest := [])
    (f := .running fRes1) (g := fRes1) (f' := .running fRes2)
    (hist := h1 ++ lRes.take 3) (tk := 11) (preds := [18])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [h1, h0, lNew0, lNew1, lUnwTail, lRes, wLogNew, witnessUnwindTail, witnessUnwindRes, stagingPrefixLabels, preds, witnessUnwindPreds] using hatom 23 (by omega))
    (hatom1 := by simpa [h1, h0, lNew0, lNew1, lUnwTail, lRes, wLogNew, witnessUnwindTail, witnessUnwindRes, stagingPrefixLabels, preds, witnessUnwindPreds, Label.action, siteAction] using hatom 24 (by omega))
    (heff := by
      refine ⟨⟨(), none, true, some 18⟩, true, (), ⟨(), some ((wLane, ⟨9⟩), false), true, some 18⟩,
        by simp [cellsUnw, smReleased, StdMutexState.set, m0], rfl, rfl, ?_, rfl⟩
      simp [cellsUnw, cellsResHeld, smReleased, smHeld, m0, stdMutex_set_staging_eq])
    (hdraw' := rfl)
    (henter := by
      change BodyPrefix resumedWriteBody _ _ _
      unfold resumedWriteBody; apply BodyPrefix.inr_enter; exact readBind_enter _ _)
    (hleave := by
      change BodyPrefix resumedWriteBody _ _ _
      unfold resumedWriteBody; apply BodyPrefix.inr_leave; exact readBind_leave _ _ _)
    (hup := rfl)
  have hresUnl := replayPrimSite (code := witnessCode) (atom := witnessAtom log preds)
    (owner := wAct 9) (ancestor := none) (e := .abi cR ())
    (k := .mutexUnlock .staging) (a := (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit)) (v := ())
    (cells := cellsResHeld) (cells' := cellsResUnl) (pub := 2)
    (drops := [.guard .staging 0]) (drops' := []) (rest := [])
    (f := .running fRes2) (g := fRes2) (f' := .running fResDone)
    (hist := h1 ++ lRes.take 5) (tk := 12) (preds := [])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [h1, h0, lNew0, lNew1, lUnwTail, lRes, wLogNew, witnessUnwindTail, witnessUnwindRes, stagingPrefixLabels, preds, witnessUnwindPreds] using hatom 25 (by omega))
    (hatom1 := by simpa [h1, h0, lNew0, lNew1, lUnwTail, lRes, wLogNew, witnessUnwindTail, witnessUnwindRes, stagingPrefixLabels, preds, witnessUnwindPreds, Label.action, siteAction] using hatom 26 (by omega))
    (heff := by
      refine ⟨⟨(), some ((wLane, ⟨9⟩), false), true, some 18⟩, ⟨(), none, true, some 26⟩,
        by simp [cellsResHeld, smHeld, StdMutexState.set], rfl, ?_, rfl⟩
      simp [cellsResHeld, cellsResUnl, smHeld, smReleased, stdMutex_set_staging_eq])
    (hdraw' := rfl)
    (henter := by
      change BodyPrefix resumedWriteBody _ _ _
      unfold resumedWriteBody; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; exact readBind_enter _ _)
    (hleave := by
      change BodyPrefix resumedWriteBody _ _ _
      unfold resumedWriteBody; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; exact readBind_leave _ _ _)
    (hup := ⟨⟨[], [], rfl, rfl⟩, fun _ _ h => by cases h⟩)
  have hresLeave : BoundaryStep (witnessPublicOps 0) (witnessAtom log preds)
      (h1 ++ lRes.take 7)
      ⟨2, cellsResUnl, laneStack [⟨wAct 9, none, .abi cR (), .running fResDone, false, []⟩], 13⟩
      ⟨wAct 9, .leaveABI cR () () ()⟩
      ⟨2, cellsResUnl, laneStack [], 13⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, rfl, rfl⟩,
            by simpa [h1, h0, lNew0, lNew1, lUnwTail, lRes, wLogNew, witnessUnwindTail, witnessUnwindRes, stagingPrefixLabels, preds, witnessUnwindPreds, Label.action, wAct] using hatom 27 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            simp only [Resources.activations, wAct, laneStack_self, Label.bracket]
            apply BracketStep.leave
            change FinishedFrom resumedWriteBody _ _ _
            unfold resumedWriteBody
            apply FinishedFrom.inr; apply FinishedFrom.inr; apply FinishedFrom.inr
            exact liftOk_finished ((), ())
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hr3 : lRes.take 3 = [⟨wAct 9, .enterABI cR ()⟩, ⟨wAct 9, .beginSite ⟨10⟩ (.mutexNew .staging) ()⟩,
      ⟨wAct 9, .returnSite ⟨.mutexNew .staging, (), m0, 10⟩⟩] := rfl
  have hr5 : lRes.take 5 = lRes.take 3 ++ [⟨wAct 9, .beginSite ⟨11⟩ (.mutexLock .staging) m0⟩,
      ⟨wAct 9, .returnSite ⟨.mutexLock .staging, m0, gErr, 11⟩⟩] := rfl
  have hr7 : lRes.take 7 = lRes.take 5 ++ [⟨wAct 9, .beginSite ⟨12⟩ (.mutexUnlock .staging) (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit)⟩,
      ⟨wAct 9, .returnSite ⟨.mutexUnlock .staging, (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit), (), 12⟩⟩] := rfl
  let fRes0 : (witnessCode (.abi cR ())).body.Frame := .inl none
  have hresEnter' : BoundaryStep (witnessPublicOps 0) (witnessAtom log preds) h1
      ⟨2, cellsUnw, laneStack [], 9⟩ ⟨wAct 9, .enterABI cR ()⟩
      ⟨2, cellsUnw, laneStack [⟨wAct 9, none, .abi cR (), .running fRes0, false, []⟩], 10⟩ := hresEnter
  have rE := (BoundaryReplay.cons hresEnter' (.nil _ _)).append (by simpa [h1, h0, lNew0, lNew1, lUnwTail, lRes, wLogNew, witnessUnwindTail, witnessUnwindRes, List.append_assoc] using hresNew)
  have rF := (rE.append (by simpa [h1, h0, lNew0, lNew1, lUnwTail, lRes, wLogNew, witnessUnwindTail, witnessUnwindRes, hr3, List.append_assoc] using hresLock)).append
    (by simpa [h1, h0, lNew0, lNew1, lUnwTail, lRes, wLogNew, witnessUnwindTail, witnessUnwindRes, hr5, hr3, List.append_assoc] using hresUnl)
  have rG := rF.append (by simpa [h1, h0, lNew0, lNew1, lUnwTail, lRes, wLogNew, witnessUnwindTail, witnessUnwindRes, hr7, hr5, hr3, List.append_assoc] using (BoundaryReplay.cons hresLeave (.nil _ _)))
  simpa [witnessUnwindPre, witnessUnwindTail, witnessUnwindRes, witnessUnwindCellsMid, witnessUnwindCellsEnd, witnessUnwindPreds, wLogNew, h1, h0, lNew0, lNew1, lUnwTail, lRes, log, cellsUnw, cellsResUnl, cellsRem, cU, cR, m0, gErr, preds, List.append_assoc] using rG

private theorem witness_unwind_caller (src : std.path.PathBuf) :
    WellBehavedCaller witnessDiscipline (witnessUnwindLog src) ∧
    OpenCalls (witnessUnwindLog src) = [] := by
  let cU : WitnessCall := .writeUnwind 0 src
  let cR : WitnessCall := .resumedWrite 1
  let lNew0 := wLogNew 0 0
  let lNew1 := wLogNew 1 1
  let lUnwTail := witnessUnwindTail src
  let lRes := witnessUnwindRes
  let innerU : List (Label witnessABI 0) := (stagingPrefixLabels cU src 2).tail ++ lUnwTail.take 6
  have htailU : InnerOnly (lUnwTail.take 6) := by
    intro l hl
    simp only [lUnwTail, witnessUnwindTail, List.take, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ h => by cases h⟩
  have hinnerU : InnerOnly innerU := innerOnly_append (innerOnly_stagingPrefixTail cU src 2) htailU
  have hpre_eq : witnessUnwindPre src =
      (lNew0 ++ lNew1) ++ (⟨wAct 2, .enterABI cU ()⟩ :: innerU ++ [⟨wAct 2, .leaveUnwoundABI cU ()⟩]) := by
    simp [witnessUnwindPre, lNew0, lNew1, innerU, stagingPrefixLabels, lUnwTail, witnessUnwindTail, cU, List.append_assoc]
  have hcal01U : WellBehavedCaller witnessDiscipline (witnessUnwindPre src) := by
    rw [hpre_eq]
    refine caller_append_unwound caller_newObj01 (by simp [lNew0, lNew1, wLogNew, OpenCalls])
      (fun l hl => by simp [lNew0, lNew1, wLogNew] at hl; rcases hl with rfl | rfl | rfl | rfl <;> rfl) rfl hinnerU
      (fun h u hu => by
        simp [witnessDiscipline, cU] at hu; obtain ⟨rfl, rfl⟩ := hu
        exact ⟨[⟨wAct 0, .enterABI (.newObj 0) ()⟩], ⟨wAct 0, .leaveABI (.newObj 0) () (0 : Nat) ()⟩, lNew1,
          by simp [lNew0, lNew1, wLogNew], ⟨.newObj 0, (), 0, (), rfl, by simp [witnessDiscipline]⟩,
          fun l' hl' => by simp [lNew1, wLogNew] at hl'; rcases hl' with rfl | rfl; exact ⟨by simp, fun _ _ ho => by cases ho; simp [witnessDiscipline]⟩; exact ⟨by simp, fun _ _ ho => by cases ho⟩⟩)
      (fun p l post heq c₁ a₁ hobs => by
        have hm : l ∈ lNew0 ++ lNew1 := heq ▸ List.mem_append_right _ List.mem_cons_self
        simp [lNew0, lNew1, wLogNew] at hm; rcases hm with rfl | rfl | rfl | rfl <;> cases hobs)
  let innerR : List (Label witnessABI 0) := lRes.tail.take 6
  have hinnerR : InnerOnly innerR := by
    intro l hl
    simp only [innerR, lRes, witnessUnwindRes, List.tail_cons, List.take, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ h => by cases h⟩
  have hpreOpen : OpenCalls (witnessUnwindPre src) = [] := by
    rw [hpre_eq]; exact openCalls_append_unwound (by simp [lNew0, lNew1, wLogNew, OpenCalls]) hinnerU
  have hlog_eq : witnessUnwindLog src = witnessUnwindPre src ++
      (⟨wAct 9, .enterABI cR ()⟩ :: innerR ++ [⟨wAct 9, .leaveABI cR () () ()⟩]) := by
    simp [witnessUnwindLog, innerR, lRes, witnessUnwindRes, cR]
  refine ⟨?_, ?_⟩
  · rw [hlog_eq]
    refine caller_append_normal hcal01U hpreOpen ?_ rfl hinnerR ?_ ?_
    · intro l hl
      rw [hpre_eq] at hl
      rcases List.mem_append.mp hl with hA | hB
      · simp [lNew0, lNew1, wLogNew] at hA; rcases hA with rfl | rfl | rfl | rfl <;> rfl
      · rcases List.mem_cons.mp hB with rfl | hC
        · rfl
        · rcases List.mem_append.mp hC with hD | hE
          · exact (hinnerU l hD).1
          · rcases List.mem_singleton.mp hE with rfl; rfl
    · intro h u hu
      simp [witnessDiscipline, cR] at hu; obtain ⟨rfl, rfl⟩ := hu
      refine ⟨lNew0 ++ [⟨wAct 1, .enterABI (.newObj 1) ()⟩], ⟨wAct 1, .leaveABI (.newObj 1) () (1 : Nat) ()⟩,
        stagingPrefixLabels cU src 2 ++ lUnwTail, by simp [witnessUnwindPre, lNew0, lUnwTail, wLogNew, cU],
        ⟨.newObj 1, (), 1, (), rfl, by simp [witnessDiscipline]⟩, fun l' hl' => ?_⟩
      have hsub : stagingPrefixLabels cU src 2 ++ lUnwTail =
          ⟨wAct 2, .enterABI cU ()⟩ :: innerU ++ [⟨wAct 2, .leaveUnwoundABI cU ()⟩] := by
        simp [innerU, stagingPrefixLabels, lUnwTail, witnessUnwindTail, cU]
      rw [hsub] at hl'
      rcases List.mem_cons.mp hl' with rfl | hrest
      · exact ⟨by simp, fun _ _ ho => by cases ho; simp [witnessDiscipline, cU]⟩
      · rcases List.mem_append.mp hrest with hIn | hLast
        · obtain ⟨-, habi, hnd⟩ := hinnerU l' hIn
          exact ⟨hnd 1, fun _ _ ho => by rw [Label.isABI, ho] at habi; cases habi⟩
        · rcases List.mem_singleton.mp hLast with rfl
          exact ⟨by simp, fun _ _ ho => by cases ho⟩
    · intro p l post heq c₁ a₁ hobs h hu u' hu'
      have hm : l ∈ (lNew0 ++ lNew1) ++ (⟨wAct 2, .enterABI cU ()⟩ :: innerU ++ [⟨wAct 2, .leaveUnwoundABI cU ()⟩]) := by
        rw [← hpre_eq, heq]; exact List.mem_append_right _ List.mem_cons_self
      rcases List.mem_append.mp hm with hA | hB
      · simp [lNew0, lNew1, wLogNew] at hA; rcases hA with rfl | rfl | rfl | rfl <;> cases hobs
      · rcases List.mem_cons.mp hB with rfl | hC
        · cases hobs
        · rcases List.mem_append.mp hC with hD | hE
          · have habi := (hinnerU l hD).2.1; rw [Label.isABI, hobs] at habi; cases habi
          · rcases List.mem_singleton.mp hE with rfl
            cases hobs
            simp [witnessDiscipline, cU, cR] at hu hu'
            omega
  · rw [hlog_eq]; exact openCalls_append_normal hpreOpen hinnerR

/-- **Witness 3 + 4a (Unwind inside `write_staged` + caught panic followed by a resumed call on the
same lane)**:
1. `newObj 0`, `newObj 1` create two handles.
2. `writeUnwind 0 src` acquires `STAGING_LOCK`, opens `src`, creates `BufWriter`, then unwinds:
   `dropBuffer 0 0` → `beginStagedDrop` → **real extracted** `stagedDropEntryCode src` (`removeFile`) →
   `endStagedDrop` (resuming still-unwinding parent) → `unwindMutex .staging 0 ()` (poisoning cell 0) →
   `leaveUnwoundABI` (closing `OpenCalls`).
3. Immediately on the **same lane** `wLane`, `resumedWrite 1` (distinct handle `1 ≠ 0`, satisfying
   `NoReuseAfterUnwind`) evaluates `STAGING_LOCK` (reusing cell 0 without resetting it), re-acquires
   the poisoned mutex via `.Err` (`PoisonError::into_inner`), unlocks it, and returns normally. -/
theorem witness_unwind_write_staged_then_resumed_call (src : std.path.PathBuf) :
    ∃ (log : List (Label witnessABI 0)) (preds : Nat → List Nat) (now : Resources witnessCode 0),
      ProcessStart (wBase witnessCode 0) 0 ∧
      BoundaryReplay (witnessPublicOps 0) (witnessAtom log preds) [] (wBase witnessCode 0) log now ∧
      WellBehavedCaller witnessDiscipline log ∧
      OpenCalls log = [] ∧
      now.cells.stdMutexes.entries .staging 0 = some ⟨(), none, true, some 26⟩ ∧
      now.cells.files.paths src.bytes = none ∧
      now.cells.files.buffers 0 = none := by
  have hrep : BoundaryReplay (witnessPublicOps 0) (witnessAtom (witnessUnwindLog src) witnessUnwindPreds) []
      (wBase witnessCode 0) (witnessUnwindLog src) ⟨2, witnessUnwindCellsEnd src, laneStack [], 13⟩ :=
    (witness_unwind_replay_part1 src).append (by simpa using witness_unwind_replay_part2 src)
  obtain ⟨hcaller, hopen⟩ := witness_unwind_caller src
  refine ⟨witnessUnwindLog src, witnessUnwindPreds, ⟨2, witnessUnwindCellsEnd src, laneStack [], 13⟩,
    wBase_start witnessCode 0, hrep, hcaller, hopen, ?_, ?_, ?_⟩
  · simp [witnessUnwindCellsEnd, smReleased, StdMutexState.set]
  · simp [witnessUnwindCellsEnd, witnessUnwindCellsMid, fsAfterRemove]
  · simp [witnessUnwindCellsEnd, witnessUnwindCellsMid, fsAfterRemove, fsAfterDropBufEmpty, fsAfterOpen]

private def witnessEmptyUnwindPre (src : std.path.PathBuf) : List (Label witnessABI 0) :=
  let cU : WitnessCall := .writeUnwind 0 src
  wLogNew 0 0 ++ wLogNew 1 1 ++ [⟨wAct 2, .enterABI cU ()⟩, ⟨wAct 2, .leaveUnwoundABI cU ()⟩]

private def witnessEmptyUnwindRes : List (Label witnessABI 0) :=
  let cR : WitnessCall := .resumedWrite 1
  let m0 : std.sync.poison.mutex.Mutex Unit := ⟨0, ()⟩
  let gOk : core.result.Result (std.sync.poison.mutex.MutexGuard Unit)
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard Unit)) := .Ok ⟨0, ()⟩
  [ ⟨wAct 3, .enterABI cR ()⟩,
    ⟨wAct 3, .beginSite ⟨4⟩ (.mutexNew .staging) ()⟩,
    ⟨wAct 3, .returnSite ⟨.mutexNew .staging, (), m0, 4⟩⟩,
    ⟨wAct 3, .beginSite ⟨5⟩ (.mutexLock .staging) m0⟩,
    ⟨wAct 3, .returnSite ⟨.mutexLock .staging, m0, gOk, 5⟩⟩,
    ⟨wAct 3, .beginSite ⟨6⟩ (.mutexUnlock .staging) (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit)⟩,
    ⟨wAct 3, .returnSite ⟨.mutexUnlock .staging, (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit), (), 6⟩⟩,
    ⟨wAct 3, .leaveABI cR () () ()⟩ ]

private def witnessEmptyUnwindLog (src : std.path.PathBuf) : List (Label witnessABI 0) :=
  witnessEmptyUnwindPre src ++ witnessEmptyUnwindRes

private noncomputable def witnessEmptyUnwindCells : CellState 0 :=
  { CellState.empty 0 with heap := wHeap, stdMutexes := smReleased false 12 }

private theorem witness_empty_unwind_replay (src : std.path.PathBuf) :
    BoundaryReplay (witnessPublicOps 0) (witnessAtom (witnessEmptyUnwindLog src)) []
      (wBase witnessCode 0) (witnessEmptyUnwindLog src)
      ⟨2, witnessEmptyUnwindCells, laneStack [], 7⟩ := by
  let cU : WitnessCall := .writeUnwind 0 src
  let cR : WitnessCall := .resumedWrite 1
  let m0 : std.sync.poison.mutex.Mutex Unit := ⟨0, ()⟩
  let gOk : core.result.Result (std.sync.poison.mutex.MutexGuard Unit)
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard Unit)) := .Ok ⟨0, ()⟩
  let lNew0 := wLogNew 0 0
  let lNew1 := wLogNew 1 1
  let lUnw : List (Label witnessABI 0) :=
    [⟨wAct 2, .enterABI cU ()⟩, ⟨wAct 2, .leaveUnwoundABI cU ()⟩]
  let lRes := witnessEmptyUnwindRes
  let log := witnessEmptyUnwindLog src
  have hatom : ∀ i < 14, (witnessAtom log).event i = some ⟨wLane, [], .other⟩ := by
    intro i hi
    exact atom_event_of_all_other log (fun _ => [])
      (h := by simp [log, witnessEmptyUnwindLog, witnessEmptyUnwindPre, wLogNew, witnessEmptyUnwindRes, wAct, Label.action, siteAction]) i hi
  let cells0 : CellState 0 := { CellState.empty 0 with heap := wHeap }
  let cells1 : CellState 0 := { cells0 with stdMutexes := smInit }
  let cells2 : CellState 0 := { cells0 with stdMutexes := smHeld 3 false none }
  let cells3 : CellState 0 := { cells0 with stdMutexes := smReleased false 12 }
  have hnew0 := replayNewObj (atom := witnessAtom log) (cells := cells0)
    (hist := []) (iid := 0) (tk := 0) wHeap_read (hatom 0 (by omega)) (hatom 1 (by omega))
  have hnew1 := replayNewObj (atom := witnessAtom log) (cells := cells0)
    (hist := lNew0) (iid := 1) (tk := 1) wHeap_read (by simpa [lNew0, wLogNew] using hatom 2 (by omega)) (by simpa [lNew0, wLogNew] using hatom 3 (by omega))
  have hEnterU : BoundaryStep (witnessPublicOps 0) (witnessAtom log) (lNew0 ++ lNew1)
      ⟨2, cells0, laneStack [], 2⟩ ⟨wAct 2, .enterABI cU ()⟩
      ⟨2, cells0, laneStack [Saved.start witnessCode (wAct 2) none (.abi cU ())], 3⟩ :=
    { publicEffect := ⟨_, wHeap_declaring, by simp [witnessPublicOps, cU]⟩
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, rfl, rfl⟩,
            by simpa [lNew0, wLogNew, lNew1, Label.action, wAct] using hatom 4 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by simp only [Resources.activations, wAct, laneStack_self, Label.bracket]; exact .enter rfl
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hLeaveU : BoundaryStep (witnessPublicOps 0) (witnessAtom log)
      (lNew0 ++ lNew1 ++ [⟨wAct 2, .enterABI cU ()⟩])
      ⟨2, cells0, laneStack [Saved.start witnessCode (wAct 2) none (.abi cU ())], 3⟩
      ⟨wAct 2, .leaveUnwoundABI cU ()⟩
      ⟨2, cells0, laneStack [], 3⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, rfl, rfl⟩,
            by simpa [lNew0, wLogNew, lNew1, Label.action, wAct] using hatom 5 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by simp only [Resources.activations, wAct, laneStack_self, Label.bracket, Saved.start]; exact .leaveUnwoundABI
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  let hPreR := lNew0 ++ lNew1 ++ lUnw
  have hEnterR : BoundaryStep (witnessPublicOps 0) (witnessAtom log) hPreR
      ⟨2, cells0, laneStack [], 3⟩ ⟨wAct 3, .enterABI cR ()⟩
      ⟨2, cells0, laneStack [Saved.start witnessCode (wAct 3) none (.abi cR ())], 4⟩ :=
    { publicEffect := ⟨_, wHeap_declaring, by simp [witnessPublicOps, cR]⟩
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, rfl, rfl⟩,
            by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw, Label.action, wAct] using hatom 6 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by simp only [Resources.activations, wAct, laneStack_self, Label.bracket]; exact .enter rfl
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  let fRes1 : (witnessCode (.abi cR ())).body.Frame := .inr ⟨m0, .inl none⟩
  let fRes2 : (witnessCode (.abi cR ())).body.Frame := .inr ⟨m0, .inr ⟨gOk, .inl none⟩⟩
  let fResDone : (witnessCode (.abi cR ())).body.Frame := .inr ⟨m0, .inr ⟨gOk, .inr ⟨(), ()⟩⟩⟩
  have hNewM := replayPrimSite (code := witnessCode) (atom := witnessAtom log)
    (owner := wAct 3) (ancestor := none) (e := .abi cR ())
    (k := .mutexNew .staging) (a := ()) (v := m0)
    (cells := cells0) (cells' := cells1) (pub := 2) (drops := []) (drops' := []) (rest := [])
    (f := .running (.inl none)) (g := .inl none) (f' := .running fRes1)
    (hist := hPreR ++ [⟨wAct 3, .enterABI cR ()⟩]) (tk := 4) (preds := [])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw] using hatom 7 (by omega))
    (hatom1 := by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw, Label.action, siteAction] using hatom 8 (by omega))
    (heff := by refine ⟨rfl, ?_, rfl⟩; simp [cells0, cells1, smInit, CellState.empty, StdMutexState.empty])
    (hdraw' := rfl)
    (henter := readBind_enter (k := .mutexNew .staging) _ 4)
    (hleave := readBind_leave (k := .mutexNew .staging) _ m0 4) (hup := rfl)
  have hLockM := replayPrimSite (code := witnessCode) (atom := witnessAtom log)
    (owner := wAct 3) (ancestor := none) (e := .abi cR ())
    (k := .mutexLock .staging) (a := m0) (v := gOk)
    (cells := cells1) (cells' := cells2) (pub := 2)
    (drops := []) (drops' := [.guard .staging 0]) (rest := [])
    (f := .running fRes1) (g := fRes1) (f' := .running fRes2)
    (hist := hPreR ++ lRes.take 3) (tk := 5) (preds := [])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw, lRes, witnessEmptyUnwindRes] using hatom 9 (by omega))
    (hatom1 := by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw, lRes, witnessEmptyUnwindRes, Label.action, siteAction] using hatom 10 (by omega))
    (heff := by
      refine ⟨⟨(), none, false, none⟩, false, (), ⟨(), some ((wLane, ⟨3⟩), false), false, none⟩,
        by simp [cells1, smInit, StdMutexState.set, m0], rfl, rfl, ?_, rfl⟩
      simp [cells1, cells2, smInit, smHeld, m0, stdMutex_set_staging_eq])
    (hdraw' := rfl)
    (henter := by
      change BodyPrefix resumedWriteBody _ _ _
      unfold resumedWriteBody; apply BodyPrefix.inr_enter; exact readBind_enter _ _)
    (hleave := by
      change BodyPrefix resumedWriteBody _ _ _
      unfold resumedWriteBody; apply BodyPrefix.inr_leave; exact readBind_leave _ _ _)
    (hup := rfl)
  have hUnlM := replayPrimSite (code := witnessCode) (atom := witnessAtom log)
    (owner := wAct 3) (ancestor := none) (e := .abi cR ())
    (k := .mutexUnlock .staging) (a := (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit)) (v := ())
    (cells := cells2) (cells' := cells3) (pub := 2)
    (drops := [.guard .staging 0]) (drops' := []) (rest := [])
    (f := .running fRes2) (g := fRes2) (f' := .running fResDone)
    (hist := hPreR ++ lRes.take 5) (tk := 6) (preds := [])
    (hsite := rfl) (hprim := rfl) (hleaf := rfl) (hnotInit := rfl) (hnotCatch := rfl) (hri := rfl) (hnd := rfl)
    (howner := rfl) (hreg := wHeap_read)
    (hatom0 := by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw, lRes, witnessEmptyUnwindRes] using hatom 11 (by omega))
    (hatom1 := by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw, lRes, witnessEmptyUnwindRes, Label.action, siteAction] using hatom 12 (by omega))
    (heff := by
      refine ⟨⟨(), some ((wLane, ⟨3⟩), false), false, none⟩, ⟨(), none, false, some 12⟩,
        by simp [cells2, smHeld, StdMutexState.set], rfl, ?_, rfl⟩
      simp [cells2, cells3, smHeld, smReleased, stdMutex_set_staging_eq])
    (hdraw' := rfl)
    (henter := by
      change BodyPrefix resumedWriteBody _ _ _
      unfold resumedWriteBody; apply BodyPrefix.inr_enter; apply BodyPrefix.inr_enter; exact readBind_enter _ _)
    (hleave := by
      change BodyPrefix resumedWriteBody _ _ _
      unfold resumedWriteBody; apply BodyPrefix.inr_leave; apply BodyPrefix.inr_leave; exact readBind_leave _ _ _)
    (hup := ⟨⟨[], [], rfl, rfl⟩, fun _ _ h => by cases h⟩)
  have hLeaveR : BoundaryStep (witnessPublicOps 0) (witnessAtom log)
      (hPreR ++ lRes.take 7)
      ⟨2, cells3, laneStack [⟨wAct 3, none, .abi cR (), .running fResDone, false, []⟩], 7⟩
      ⟨wAct 3, .leaveABI cR () () ()⟩
      ⟨2, cells3, laneStack [], 7⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨[], ⟨ThreadLocal.initial 0, wHeap_read, rfl, rfl⟩,
            by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw, lRes, witnessEmptyUnwindRes, Label.action, wAct] using hatom 13 (by omega)⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            simp only [Resources.activations, wAct, laneStack_self, Label.bracket]
            apply BracketStep.leave
            change FinishedFrom resumedWriteBody _ _ _
            unfold resumedWriteBody
            apply FinishedFrom.inr; apply FinishedFrom.inr; apply FinishedFrom.inr
            exact liftOk_finished ((), ())
          otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hrep : BoundaryReplay (witnessPublicOps 0) (witnessAtom log) [] (wBase witnessCode 0) log
      ⟨2, cells3, laneStack [], 7⟩ := by
    have hbase : wBase witnessCode 0 = ⟨0, cells0, laneStack [], 0⟩ := by simp [wBase, cells0, laneStack_nil]
    rw [hbase]
    have r1 := ((hnew0.append (by simpa [lNew0, wLogNew] using hnew1)).append
      (by simpa [lNew0, wLogNew, lNew1, List.append_assoc] using BoundaryReplay.cons hEnterU (.nil _ _))).append
      (by simpa [lNew0, wLogNew, lNew1, List.append_assoc] using BoundaryReplay.cons hLeaveU (.nil _ _))
    let fRes0 : (witnessCode (.abi cR ())).body.Frame := .inl none
    have hEnterR' : BoundaryStep (witnessPublicOps 0) (witnessAtom log) hPreR
        ⟨2, cells0, laneStack [], 3⟩ ⟨wAct 3, .enterABI cR ()⟩
        ⟨2, cells0, laneStack [⟨wAct 3, none, .abi cR (), .running fRes0, false, []⟩], 4⟩ := hEnterR
    have hr3 : lRes.take 3 = [⟨wAct 3, .enterABI cR ()⟩, ⟨wAct 3, .beginSite ⟨4⟩ (.mutexNew .staging) ()⟩,
        ⟨wAct 3, .returnSite ⟨.mutexNew .staging, (), m0, 4⟩⟩] := rfl
    have hr5 : lRes.take 5 = lRes.take 3 ++ [⟨wAct 3, .beginSite ⟨5⟩ (.mutexLock .staging) m0⟩,
        ⟨wAct 3, .returnSite ⟨.mutexLock .staging, m0, gOk, 5⟩⟩] := rfl
    have hr7 : lRes.take 7 = lRes.take 5 ++ [⟨wAct 3, .beginSite ⟨6⟩ (.mutexUnlock .staging) (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit)⟩,
        ⟨wAct 3, .returnSite ⟨.mutexUnlock .staging, (⟨0, ()⟩ : std.sync.poison.mutex.MutexGuard Unit), (), 6⟩⟩] := rfl
    have r2 := (r1.append (by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw, List.append_assoc] using (BoundaryReplay.cons hEnterR' (.nil _ _)))).append
      (by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw, List.append_assoc] using hNewM)
    have r3 := (r2.append (by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw, hr3, List.append_assoc] using hLockM)).append
      (by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw, hr5, hr3, List.append_assoc] using hUnlM)
    have r4 := r3.append (by simpa [hPreR, lNew0, lNew1, wLogNew, lUnw, hr7, hr5, hr3, List.append_assoc] using (BoundaryReplay.cons hLeaveR (.nil _ _)))
    simpa [log, witnessEmptyUnwindLog, witnessEmptyUnwindPre, hPreR, lNew0, lNew1, wLogNew, lUnw, lRes, witnessEmptyUnwindRes, List.append_assoc] using r4
  exact hrep

private theorem witness_empty_unwind_caller (src : std.path.PathBuf) :
    WellBehavedCaller witnessDiscipline (witnessEmptyUnwindLog src) ∧
    OpenCalls (witnessEmptyUnwindLog src) = [] := by
  let cU : WitnessCall := .writeUnwind 0 src
  let cR : WitnessCall := .resumedWrite 1
  let lNew0 := wLogNew 0 0
  let lNew1 := wLogNew 1 1
  let lUnw : List (Label witnessABI 0) := [⟨wAct 2, .enterABI cU ()⟩, ⟨wAct 2, .leaveUnwoundABI cU ()⟩]
  let hPreR := witnessEmptyUnwindPre src
  let lRes := witnessEmptyUnwindRes
  have hcalU : WellBehavedCaller witnessDiscipline hPreR := by
    have heq : hPreR = (lNew0 ++ lNew1) ++ (⟨wAct 2, .enterABI cU ()⟩ :: [] ++ [⟨wAct 2, .leaveUnwoundABI cU ()⟩]) := rfl
    rw [heq]
    refine caller_append_unwound caller_newObj01 (by simp [lNew0, lNew1, wLogNew, OpenCalls])
      (fun l hl => by simp [lNew0, lNew1, wLogNew] at hl; rcases hl with rfl | rfl | rfl | rfl <;> rfl) rfl
      (fun _ h => nomatch h)
      (fun h u hu => by
        simp [witnessDiscipline, cU] at hu; obtain ⟨rfl, rfl⟩ := hu
        exact ⟨[⟨wAct 0, .enterABI (.newObj 0) ()⟩], ⟨wAct 0, .leaveABI (.newObj 0) () (0 : Nat) ()⟩, lNew1,
          by simp [lNew0, lNew1, wLogNew], ⟨.newObj 0, (), 0, (), rfl, by simp [witnessDiscipline]⟩,
          fun l' hl' => by simp [lNew1, wLogNew] at hl'; rcases hl' with rfl | rfl; exact ⟨by simp, fun _ _ ho => by cases ho; simp [witnessDiscipline]⟩; exact ⟨by simp, fun _ _ ho => by cases ho⟩⟩)
      (fun p l post heq c₁ a₁ hobs => by
        have hm : l ∈ lNew0 ++ lNew1 := heq ▸ List.mem_append_right _ List.mem_cons_self
        simp [lNew0, lNew1, wLogNew] at hm; rcases hm with rfl | rfl | rfl | rfl <;> cases hobs)
  let innerR : List (Label witnessABI 0) := lRes.tail.take 6
  have hinnerR : InnerOnly innerR := by
    intro l hl
    simp only [innerR, lRes, witnessEmptyUnwindRes, List.tail_cons, List.take, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ h => by cases h⟩
  have hpreOpen : OpenCalls hPreR = [] := by simp [hPreR, witnessEmptyUnwindPre, wLogNew, OpenCalls]
  have hlog_eq : witnessEmptyUnwindLog src = hPreR ++ (⟨wAct 3, .enterABI cR ()⟩ :: innerR ++ [⟨wAct 3, .leaveABI cR () () ()⟩]) := by
    simp [witnessEmptyUnwindLog, hPreR, innerR, lRes, witnessEmptyUnwindRes, cR]
  refine ⟨?_, ?_⟩
  · rw [hlog_eq]
    refine caller_append_normal hcalU hpreOpen
      (fun l hl => by simp [hPreR, witnessEmptyUnwindPre, wLogNew] at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      rfl hinnerR
      (fun h u hu => by
        simp [witnessDiscipline, cR] at hu; obtain ⟨rfl, rfl⟩ := hu
        exact ⟨lNew0 ++ [⟨wAct 1, .enterABI (.newObj 1) ()⟩], ⟨wAct 1, .leaveABI (.newObj 1) () (1 : Nat) ()⟩, lUnw,
          by simp [hPreR, witnessEmptyUnwindPre, lNew0, lUnw, wLogNew, cU],
          ⟨.newObj 1, (), 1, (), rfl, by simp [witnessDiscipline]⟩,
          fun l' hl' => by simp [lUnw] at hl'; rcases hl' with rfl | rfl; exact ⟨by simp, fun _ _ ho => by cases ho; simp [witnessDiscipline, cU]⟩; exact ⟨by simp, fun _ _ ho => by cases ho⟩⟩)
      (fun p l post heq c₁ a₁ hobs h hu u' hu' => by
        have hm : l ∈ hPreR := heq ▸ List.mem_append_right _ List.mem_cons_self
        simp [hPreR, witnessEmptyUnwindPre, wLogNew] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hobs
        simp [witnessDiscipline, cR] at hu hu'; omega)
  · rw [hlog_eq]; exact openCalls_append_normal hpreOpen hinnerR

/-- **Witness 4c (Caught `write_bootstrap` panic with EMPTY drop stack and NO earlier unwind label,
followed by a resumed call returning normally on the SAME lane)**. -/
theorem witness_empty_drops_unwind_write_bootstrap (src : std.path.PathBuf) :
    ∃ (log : List (Label witnessABI 0)) (now : Resources witnessCode 0),
      ProcessStart (wBase witnessCode 0) 0 ∧
      BoundaryReplay (witnessPublicOps 0) (witnessAtom log) [] (wBase witnessCode 0) log now ∧
      WellBehavedCaller witnessDiscipline log ∧
      OpenCalls log = [] ∧
      now.cells.stdMutexes.entries .staging 0 = some ⟨(), none, false, some 12⟩ := by
  obtain ⟨hcaller, hopen⟩ := witness_empty_unwind_caller src
  refine ⟨witnessEmptyUnwindLog src, ⟨2, witnessEmptyUnwindCells, laneStack [], 7⟩,
    wBase_start witnessCode 0, witness_empty_unwind_replay src, hcaller, hopen, ?_⟩
  simp [witnessEmptyUnwindCells, smReleased, StdMutexState.set]

end WriteBootstrapWitnesses


/-! ### Witness A: Refined `NoReuseAfterUnwind` on `sessionDiscipline`

After an unwound `commitCp 0 (0, 0)`:
1. Dropping the live shared `Checkpoint` token (`dropPublic (.token (0, 0))`) — and dropping the
   retired `Input` (`dropPublic (.input 0)`) — is **admitted** by `WellBehavedCaller sessionDiscipline`.
2. Passing `.input 0` to any later `enterABI` call is **forbidden** by `NoReuseAfterUnwind sessionDiscipline`.
3. After an unwound `rollbackCp 0 (0, 0)` (which **moves** `.token (0, 0)`), `.token (0, 0)` is no
   longer `Live`, so both `dropPublic (.token (0, 0))` and any later use remain **forbidden** by
   `Borrowing`. -/

section SessionDisciplineCallerWitnesses

/-- Concrete `sessionABI` witness showing that after `commitCp 0 (0, 0)` leaves via
`leaveUnwoundABI`, dropping the live shared `Checkpoint` token (and the retired `Input`) is
admitted by `WellBehavedCaller sessionDiscipline`, whereas any later `enterABI` on `.input 0`
violates `NoReuseAfterUnwind sessionDiscipline`. -/
theorem commitCp_unwind_admits_token_drop_and_bans_input_reuse
    (threads : NonZeroUsize) (inp0 inp1 : parse.Input) (cp : parse.transaction.Checkpoint) :
    let l0 : Label sessionABI 0 := ⟨wAct 0, .enterABI (.newInput threads) ()⟩
    let l1 : Label sessionABI 0 := ⟨wAct 0, .leaveABI (.newInput threads) () (0 : InputId) inp0⟩
    let l2 : Label sessionABI 0 := ⟨wAct 1, .enterABI (.checkpoint 0) inp0⟩
    let l3 : Label sessionABI 0 := ⟨wAct 1, .leaveABI (.checkpoint 0) inp0 (.Ok (0, 0)) (inp1, .Ok cp)⟩
    let l4 : Label sessionABI 0 := ⟨wAct 2, .enterABI (.commitCheckpoint 0 (0, 0)) (inp1, cp)⟩
    let l5 : Label sessionABI 0 := ⟨wAct 2, .leaveUnwoundABI (.commitCheckpoint 0 (0, 0)) (inp1, cp)⟩
    let l6 : Label sessionABI 0 := ⟨wAct 3, .dropPublic (.token (0, 0))⟩
    let l7 : Label sessionABI 0 := ⟨wAct 4, .dropPublic (.input 0)⟩
    WellBehavedCaller sessionDiscipline [l0, l1, l2, l3, l4, l5, l6, l7] ∧
    ¬ NoReuseAfterUnwind sessionDiscipline
        [l0, l1, l2, l3, l4, l5, l6, ⟨wAct 5, .enterABI (.flush 0) inp1⟩] := by
  intro l0 l1 l2 l3 l4 l5 l6 l7
  let log := [l0, l1, l2, l3, l4, l5, l6, l7]
  have hsplit : ∀ p l, p ++ [l] <+: log →
      (p = [] ∧ l = l0) ∨
      (p = [l0] ∧ l = l1) ∨
      (p = [l0, l1] ∧ l = l2) ∨
      (p = [l0, l1, l2] ∧ l = l3) ∨
      (p = [l0, l1, l2, l3] ∧ l = l4) ∨
      (p = [l0, l1, l2, l3, l4] ∧ l = l5) ∨
      (p = [l0, l1, l2, l3, l4, l5] ∧ l = l6) ∨
      (p = [l0, l1, l2, l3, l4, l5, l6] ∧ l = l7) := by
    intro p l ⟨suf, hs⟩
    match p with
    | [] => simp [log] at hs; exact .inl ⟨rfl, hs.1⟩
    | [_] => simp [log] at hs; rcases hs with ⟨rfl, rfl, _⟩; exact .inr (.inl ⟨rfl, rfl⟩)
    | [_, _] => simp [log] at hs; rcases hs with ⟨rfl, rfl, rfl, _⟩; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    | [_, _, _] => simp [log] at hs; rcases hs with ⟨rfl, rfl, rfl, rfl, _⟩; exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    | [_, _, _, _] => simp [log] at hs; rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, _⟩; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    | [_, _, _, _, _] => simp [log] at hs; rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl, _⟩; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    | [_, _, _, _, _, _] => simp [log] at hs; rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
    | [_, _, _, _, _, _, _] => simp [log] at hs; rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))))
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [log] at hs
  have hopen01 : OpenCalls [l0, l1] = [] := by simp [OpenCalls, l0, l1]
  have hopen03 : OpenCalls [l0, l1, l2, l3] = [] := by simp [OpenCalls, l0, l1, l2, l3]
  have hopen05 : OpenCalls [l0, l1, l2, l3, l4, l5] = [] := by simp [OpenCalls, l0, l1, l2, l3, l4, l5]
  have hopen06 : OpenCalls [l0, l1, l2, l3, l4, l5, l6] = [] := by simp [OpenCalls, l0, l1, l2, l3, l4, l5, l6]
  constructor
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p l hp c args hobs
      rcases hsplit p l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hobs
        exact ⟨fun _ _ h => by simp [OpenCalls] at h, fun _ _ hu => nomatch hu⟩
      · cases hobs
      · cases hobs
        refine ⟨fun _ _ h => (by rw [hopen01] at h; cases h), fun h u hu => ?_⟩
        change (h, u) ∈ [(.input 0, .exclusive)] at hu
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hu)
        refine ⟨⟨[l0], l1, [], rfl, ⟨.newInput threads, (), (0 : InputId), inp0, rfl, List.mem_singleton.mpr rfl⟩,
            fun _ h => nomatch h⟩,
          fun _ _ ho _ _ => by rw [hopen01] at ho; cases ho⟩
      · cases hobs
      · cases hobs
        refine ⟨fun _ _ h => (by rw [hopen03] at h; cases h), fun h u hu => ?_⟩
        change (h, u) ∈ [(.input 0, .exclusive), (.token (0, 0), .shared)] at hu
        rcases List.mem_cons.mp hu with h1 | h2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          refine ⟨⟨[l0], l1, [l2, l3], rfl,
              ⟨.newInput threads, (), (0 : InputId), inp0, rfl, List.mem_singleton.mpr rfl⟩,
              fun l' hl' => by
                rcases List.mem_cons.mp hl' with rfl | hl'
                · exact ⟨by simp [l2], fun _ _ ho => by cases ho; intro hm; dsimp only [sessionDiscipline, sessionUses] at hm; cases List.mem_singleton.mp hm⟩
                · rcases List.mem_singleton.mp hl' with rfl
                  exact ⟨by simp [l3], fun _ _ ho => by cases ho⟩⟩,
            fun _ _ ho _ _ => by rw [hopen03] at ho; cases ho⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h2)
          refine ⟨⟨[l0, l1, l2], l3, [], rfl,
              ⟨.checkpoint 0, inp0, .Ok (0, 0), (inp1, .Ok cp), rfl, List.mem_singleton.mpr rfl⟩,
              fun _ h => nomatch h⟩,
            fun _ _ ho _ _ => by rw [hopen03] at ho; cases ho⟩
      · cases hobs
      · cases hobs
      · cases hobs
    · intro p l hp h hobs
      rcases hsplit p l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        cases hobs
      · -- dropPublic (.token (0, 0)) after unwound commitCp: Live and not open!
        refine ⟨⟨[l0, l1, l2], l3, [l4, l5], rfl,
            ⟨.checkpoint 0, inp0, .Ok (0, 0), (inp1, .Ok cp), rfl, List.mem_singleton.mpr rfl⟩,
            fun l' hl' => by
              rcases List.mem_cons.mp hl' with rfl | hl'
              · exact ⟨by simp [l4], fun _ _ ho => by cases ho; intro hm; dsimp only [sessionDiscipline, sessionUses] at hm; exact (List.mem_cons.mp hm).elim (fun h => by cases h) (fun h => by cases List.mem_singleton.mp h)⟩
              · rcases List.mem_singleton.mp hl' with rfl
                exact ⟨by simp [l5], fun _ _ ho => by cases ho⟩⟩,
          fun _ _ ho _ _ => by rw [hopen05] at ho; cases ho⟩
      · -- dropPublic (.input 0) after unwound commitCp and token drop: Live and not open!
        refine ⟨⟨[l0], l1, [l2, l3, l4, l5, l6], rfl,
            ⟨.newInput threads, (), (0 : InputId), inp0, rfl, List.mem_singleton.mpr rfl⟩,
            fun l' hl' => by
              rcases List.mem_cons.mp hl' with rfl | hl'
              · exact ⟨by simp [l2], fun _ _ ho => by cases ho; intro hm; dsimp only [sessionDiscipline, sessionUses] at hm; cases List.mem_singleton.mp hm⟩
              · rcases List.mem_cons.mp hl' with rfl | hl'
                · exact ⟨by simp [l3], fun _ _ ho => by cases ho⟩
                · rcases List.mem_cons.mp hl' with rfl | hl'
                  · exact ⟨by simp [l4], fun _ _ ho => by cases ho; intro hm; dsimp only [sessionDiscipline, sessionUses] at hm; exact (List.mem_cons.mp hm).elim (fun h => by cases h) (fun h => by cases List.mem_singleton.mp h)⟩
                  · rcases List.mem_cons.mp hl' with rfl | hl'
                    · exact ⟨by simp [l5], fun _ _ ho => by cases ho⟩
                    · rcases List.mem_singleton.mp hl' with rfl
                      exact ⟨(by intro heq; simp only [l6] at heq; cases heq), fun _ _ ho => by cases ho⟩⟩,
          fun _ _ ho _ _ => by rw [hopen06] at ho; cases ho⟩
    · intro p l hp c args ret out hobs
      rcases hsplit p l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        cases hobs
      · exact ⟨by simp [OpenCalls, l0, l1], [], [], rfl, fun _ h => nomatch h⟩
      · exact ⟨by simp [OpenCalls, l0, l1, l2, l3], [l0, l1], [], rfl, fun _ h => nomatch h⟩
    · intro p l hp _ p' l' hp' _
      have hm1 : l ∈ log := hp.subset (by simp)
      have hm2 : l' ∈ log := by
        have ht := List.IsPrefix.trans hp' (List.IsPrefix.trans ⟨[l], rfl⟩ hp)
        exact ht.subset (by simp)
      have hln : ∀ x ∈ log, x.activation.lane = wLane := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx; · rfl
        rcases List.mem_cons.mp hx with rfl | hx; · rfl
        rcases List.mem_cons.mp hx with rfl | hx; · rfl
        rcases List.mem_cons.mp hx with rfl | hx; · rfl
        rcases List.mem_cons.mp hx with rfl | hx; · rfl
        rcases List.mem_cons.mp hx with rfl | hx; · rfl
        rcases List.mem_cons.mp hx with rfl | hx; · rfl
        rcases List.mem_singleton.mp hx with rfl; rfl
      rw [hln l hm1, hln l' hm2]
    · intro p l hp c args hobs
      rcases hsplit p l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        cases hobs
      exact ⟨by simp [OpenCalls, l0, l1, l2, l3, l4, l5], [l0, l1, l2, l3], [], rfl, fun _ h => nomatch h⟩
    · intro p l post heq c args hobs h hu l' hl'
      have hp : p ++ [l] <+: log := ⟨post, by simpa [List.append_assoc] using heq.symm⟩
      rcases hsplit p l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        cases hobs
      have hpost : post = [l6, l7] := by
        have h1 : [l0, l1, l2, l3, l4] ++ l5 :: post = [l0, l1, l2, l3, l4] ++ l5 :: [l6, l7] := heq.symm
        exact (List.cons.inj (List.append_cancel_left h1)).2
      rw [hpost] at hl'
      rcases List.mem_cons.mp hl' with rfl | hl'
      · intro _ _ ho; cases ho
      · rcases List.mem_singleton.mp hl' with rfl; intro _ _ ho; cases ho
  · intro hno
    have hforbid := hno [l0, l1, l2, l3, l4] l5 [l6, ⟨wAct 5, .enterABI (.flush 0) inp1⟩] rfl
      (.commitCheckpoint 0 (0, 0)) (inp1, cp) rfl (.input 0)
      (List.mem_singleton.mpr rfl)
      ⟨wAct 5, .enterABI (.flush 0) inp1⟩ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      (.flush 0) inp1 rfl .exclusive
    exact hforbid (List.mem_singleton.mpr rfl)

/-- Move discipline is retained after an escaping unwind: after `rollbackCp 0 (0, 0)` (which moves
`.token (0, 0)`) leaves via `leaveUnwoundABI`, dropping `.token (0, 0)` violates `Borrowing`. -/
theorem rollbackCp_unwind_keeps_moved_token_unusable
    (threads : NonZeroUsize) (inp0 inp1 : parse.Input) (cp : parse.transaction.Checkpoint) :
    let l0 : Label sessionABI 0 := ⟨wAct 0, .enterABI (.newInput threads) ()⟩
    let l1 : Label sessionABI 0 := ⟨wAct 0, .leaveABI (.newInput threads) () (0 : InputId) inp0⟩
    let l2 : Label sessionABI 0 := ⟨wAct 1, .enterABI (.checkpoint 0) inp0⟩
    let l3 : Label sessionABI 0 := ⟨wAct 1, .leaveABI (.checkpoint 0) inp0 (.Ok (0, 0)) (inp1, .Ok cp)⟩
    let l4 : Label sessionABI 0 := ⟨wAct 2, .enterABI (.rollbackCheckpoint 0 (0, 0)) (inp1, cp)⟩
    let l5 : Label sessionABI 0 := ⟨wAct 2, .leaveUnwoundABI (.rollbackCheckpoint 0 (0, 0)) (inp1, cp)⟩
    let l6 : Label sessionABI 0 := ⟨wAct 3, .dropPublic (.token (0, 0))⟩
    ¬ CallerBorrowing sessionDiscipline [l0, l1, l2, l3, l4, l5, l6] := by
  intro l0 l1 l2 l3 l4 l5 l6 hbor
  have hlive : Live sessionDiscipline [l0, l1, l2, l3, l4, l5] (.token (0, 0)) :=
    (hbor.2 [l0, l1, l2, l3, l4, l5] l6 ⟨[], rfl⟩ (.token (0, 0)) rfl).1
  exact moved_handle_stays_consumed_after_unwind sessionDiscipline
    (pre := [l0, l1, l2, l3]) (mid := []) (post := []) (act := wAct 2)
    (c := .rollbackCheckpoint 0 (0, 0)) (args := (inp1, cp))
    (h := .token (0, 0)) (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => nomatch h) hlive

end SessionDisciplineCallerWitnesses

/-! ### Witness B: Nested `.onceLockGetOrInit` unwind via `leaveUnwoundSite`

1. `nested_site_unwind_after_guard_pop`: inside a nested `.site (.onceLockGetOrInit ...)` frame
   holding a mutex guard, `unwindMutex` sets `uChild = true` and pops the guard, and then
   `leaveUnwoundSite` pops the `.site` frame (`uChild = true`, `drops = []`) and sets the waiting
   parent `unwinding := true` — chaining cleanly into either `returnCatchErr` (parent is a
   `catchWorker` frame) or `leaveUnwoundABI` (parent is an `.abi` root).
2. `witness_nested_onceLock_unwind_caught_by_catchWorker`: end-to-end `BoundaryReplay` from
   `ProcessStart` where an outer ABI call enters a `catchWorker` frame, which enters a nested
   `.onceLockGetOrInit .U32 .page` initializer; the initializer unwinds via `leaveUnwoundSite`
   (leaving the `OnceLock` uninitialized = `none`), the `catchWorker` frame catches it via
   `returnCatchErr`, and the outer ABI call completes normally (`leaveABI`).
3. `witness_nested_onceLock_unwind_escapes_to_abi`: end-to-end `BoundaryReplay` from
   `ProcessStart` where an ABI root enters `.onceLockGetOrInit .U32 .page`, unwinds via
   `leaveUnwoundSite` (leaving the `OnceLock` uninitialized = `none`), and unwinds out of the ABI
   root via `leaveUnwoundABI` with `OpenCalls log = []`. -/

section NestedOnceLockUnwindWitnesses

/-- Inside a nested `.onceLockGetOrInit` frame holding a `.claimQueue` mutex guard, `unwindMutex`
pops the guard and sets `uChild = true`, after which `leaveUnwoundSite` pops the `.site` frame and
marks its waiting parent `unwinding := true` (ready for `returnCatchErr` or `leaveUnwoundABI`). -/
theorem nested_site_unwind_after_guard_pop {A : ABI} {p : Nat} {code : CodeTable A}
    {owner : Activation p} {ancestor : Option (Activation p)} {e : Entry A}
    {f : (code e).body.Frame} {t : ResourceId p .invocation}
    {k : Generated.PageRecordKind} {lv : Generated.OnceLockLevel}
    {cell : std.sync.once_lock.OnceLock (lv.Value k)} {fn : lv.Closure k}
    {child : CursorState (code (.site (.onceLockGetOrInit k lv) (cell, fn))).body.Frame}
    {pdrops : List DropItem} {rest : List (Saved code p)} {n cellId : Nat} :
    let initFrame0 : Saved code p :=
      ⟨⟨owner.lane, t⟩, some owner, .site (.onceLockGetOrInit k lv) (cell, fn), child, false, [.guard .claimQueue cellId]⟩
    let initFrame1 : Saved code p :=
      ⟨⟨owner.lane, t⟩, some owner, .site (.onceLockGetOrInit k lv) (cell, fn), child, true, []⟩
    let parent0 : Saved code p := ⟨owner, ancestor, e, .waiting f t.serial, false, pdrops⟩
    let parent1 : Saved code p := ⟨owner, ancestor, e, .waiting f t.serial, true, pdrops⟩
    BracketStep code ⟨owner.lane, t⟩ n (initFrame0 :: parent0 :: rest)
      (some (.unwindMutex .claimQueue cellId)) n (initFrame1 :: parent0 :: rest) ∧
    BracketStep code owner n (initFrame1 :: parent0 :: rest)
      (some (.leaveUnwoundSite t (.onceLockGetOrInit k lv) (cell, fn))) n (parent1 :: rest) := by
  refine ⟨?_, ?_⟩
  · exact .unwindMutex ⟨[], [], rfl, rfl⟩ (fun h => by cases h)
  · exact .leaveUnwoundSite rfl

inductive NestedABI_Call where
  | caughtInit (ws : parse.WorkerState parse.Cursor) (prog : parse.Progress) (fn : Generated.OnceLockLevel.Closure .U32 .page)
  | escapingInit (fn : Generated.OnceLockLevel.Closure .U32 .page)

abbrev nestedABI : ABI where
  State := Unit
  Drop := Unit
  Call := NestedABI_Call
  Args _ := Unit
  Return _ := Unit
  Writeback _ _ _ := Unit

def nestedPublicOps (p : Nat) : PublicOps nestedABI p where
  enter _ _ _ _ _ st := some st
  leave _ _ _ _ _ _ st := some st
  drop _ _ _ st := some st

def caughtOuterBody (ws : parse.WorkerState parse.Cursor) (prog : parse.Progress) :
    Body Generated.signature (Unit × Unit) :=
  Body.bind (gRead (.onceLockNew .U32 .page) ()) fun _ =>
    Body.bind (gRead .catchWorker_parse_worker_entry_0 (ws, prog, ())) fun _ =>
      Body.lift (ok ((), ()))

def escapingOuterBody (fn : Generated.OnceLockLevel.Closure .U32 .page) :
    Body Generated.signature (Unit × Unit) :=
  Body.bind (gRead (.onceLockNew .U32 .page) ()) fun cell =>
    Body.bind (gRead (.onceLockGetOrInit .U32 .page) (cell, fn)) fun _ =>
      Body.lift (ok ((), ()))

def catchInnerBody (fn : Generated.OnceLockLevel.Closure .U32 .page) :
    Body Generated.signature (Generated.Reply .catchWorker_parse_worker_entry_0) :=
  Body.bind (gRead (.onceLockGetOrInit .U32 .page) (⟨0⟩, fn)) fun _ =>
    Body.lift (Aeneas.Std.Result.fail .panic)

/-- End-to-end witness of a nested `.onceLockGetOrInit` unwind inside a `catchWorker` frame:
`onceLockNew` allocates cell 0 (`none`), `catchWorker` enters `.onceLockGetOrInit .U32 .page`,
the initializer unwinds via `leaveUnwoundSite` (leaving cell 0 `none` and marking `catchWorker`
`unwinding = true`), `catchWorker` catches it via `returnCatchErr`, and the enclosing ABI call
returns normally (`leaveABI`). -/
theorem witness_nested_onceLock_unwind_caught_by_catchWorker
    (ws : parse.WorkerState parse.Cursor) (prog : parse.Progress)
    (fn : Generated.OnceLockLevel.Closure .U32 .page) :
    let code : CodeTable nestedABI := fun
      | .abi (.caughtInit w pr _) _ => ⟨Unit × Unit, caughtOuterBody w pr, fun p => (p.1, p.2)⟩
      | .abi (.escapingInit f) _ => ⟨Unit × Unit, escapingOuterBody f, fun p => (p.1, p.2)⟩
      | .site .catchWorker_parse_worker_entry_0 _ => ⟨_, catchInnerBody fn, id⟩
      | .site k a => siteEntryCode k a
      | .thread s => threadEntryCode s
      | .stagedDrop path => stagedDropEntryCode path
    ∃ (log : List (Label nestedABI 0)) (now : Resources code 0),
      ProcessStart (wBase code ()) () ∧
      BoundaryReplay (nestedPublicOps 0) (witnessAtom log) [] (wBase code ()) log now ∧
      OpenCalls log = [] ∧
      now.cells.onceLocks.entries .U32 .page 0 = some ⟨none, none⟩ := by
  intro code
  let c : NestedABI_Call := .caughtInit ws prog fn
  let aCatch : Generated.Arg .catchWorker_parse_worker_entry_0 := (ws, prog, ())
  let aInit : Generated.Arg (.onceLockGetOrInit .U32 .page) := (⟨0⟩, fn)
  let rCatchErr : Generated.Reply .catchWorker_parse_worker_entry_0 := (.Err (), prog)
  let l0 : Label nestedABI 0 := ⟨wAct 0, .enterABI c ()⟩
  let l1 : Label nestedABI 0 := ⟨wAct 0, .beginSite ⟨1⟩ (.onceLockNew .U32 .page) ()⟩
  let l2 : Label nestedABI 0 := ⟨wAct 0, .returnSite ⟨.onceLockNew .U32 .page, (), ⟨0⟩, 1⟩⟩
  let l3 : Label nestedABI 0 := ⟨wAct 0, .beginSite ⟨2⟩ .catchWorker_parse_worker_entry_0 aCatch⟩
  let l4 : Label nestedABI 0 := ⟨wAct 2, .beginSite ⟨3⟩ (.onceLockGetOrInit .U32 .page) aInit⟩
  let l5 : Label nestedABI 0 := ⟨wAct 2, .leaveUnwoundSite ⟨3⟩ (.onceLockGetOrInit .U32 .page) aInit⟩
  let l6 : Label nestedABI 0 := ⟨wAct 0, .returnSite ⟨.catchWorker_parse_worker_entry_0, aCatch, rCatchErr, 2⟩⟩
  let l7 : Label nestedABI 0 := ⟨wAct 0, .leaveABI c () () ()⟩
  let log : List (Label nestedABI 0) := [l0, l1, l2, l3, l4, l5, l6, l7]
  let atom := witnessAtom log
  have hatom : ∀ i (hi : i < log.length), atom.event i = some ⟨wLane, [], (log[i]'hi).action⟩ := by
    intro i hi
    simp only [atom, witnessAtom, List.getElem?_eq_getElem hi, Option.map_some]
    have hln : (log[i]'hi).activation.lane = wLane := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by simp [log] at hi; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    congr 2
  let cells0 : CellState 0 := { CellState.empty 0 with heap := wHeap }
  let cells1 : CellState 0 := { cells0 with onceLocks := cells0.onceLocks.alloc .U32 .page }
  have hreg0 : cells0.heap.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial 0) := wHeap_read
  have hreg1 : cells1.heap.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial 0) := wHeap_read
  let f1 : CursorState (caughtOuterBody ws prog).Frame :=
    .running (Sum.inr ⟨⟨0⟩, (Body.bind (gRead .catchWorker_parse_worker_entry_0 aCatch) (fun _ => Body.lift (ok ((), ())))).entry⟩)
  let f2 : CursorState (caughtOuterBody ws prog).Frame :=
    .running (Sum.inr ⟨⟨0⟩, Sum.inr ⟨rCatchErr, ()⟩⟩)
  let s0 : Resources code 0 := wBase code ()
  let s1 : Resources code 0 := ⟨(), cells0, laneStack [Saved.start code (wAct 0) none (.abi c ())], 1⟩
  let s2 : Resources code 0 := ⟨(), cells0, laneStack [
    Saved.start code (wAct 1) (some (wAct 0)) (.site (.onceLockNew .U32 .page) ()),
    ⟨wAct 0, none, .abi c (), .waiting (Sum.inl none) 1, false, []⟩], 2⟩
  let s3 : Resources code 0 := ⟨(), cells1, laneStack [⟨wAct 0, none, .abi c (), f1, false, []⟩], 2⟩
  let s4 : Resources code 0 := ⟨(), cells1, laneStack [
    Saved.start code (wAct 2) (some (wAct 0)) (.site .catchWorker_parse_worker_entry_0 aCatch),
    ⟨wAct 0, none, .abi c (), .waiting (Sum.inr ⟨⟨0⟩, Sum.inl none⟩) 2, false, []⟩], 3⟩
  let s5 : Resources code 0 := ⟨(), cells1, laneStack [
    Saved.start code (wAct 3) (some (wAct 2)) (.site (.onceLockGetOrInit .U32 .page) aInit),
    ⟨wAct 2, some (wAct 0), .site .catchWorker_parse_worker_entry_0 aCatch, .waiting (Sum.inl none) 3, false, []⟩,
    ⟨wAct 0, none, .abi c (), .waiting (Sum.inr ⟨⟨0⟩, Sum.inl none⟩) 2, false, []⟩], 4⟩
  let s6 : Resources code 0 := ⟨(), cells1, laneStack [
    ⟨wAct 2, some (wAct 0), .site .catchWorker_parse_worker_entry_0 aCatch, .waiting (Sum.inl none) 3, true, []⟩,
    ⟨wAct 0, none, .abi c (), .waiting (Sum.inr ⟨⟨0⟩, Sum.inl none⟩) 2, false, []⟩], 4⟩
  let s7 : Resources code 0 := ⟨(), cells1, laneStack [⟨wAct 0, none, .abi c (), f2, false, []⟩], 4⟩
  let s8 : Resources code 0 := ⟨(), cells1, laneStack [], 4⟩
  have hst0 : BoundaryStep (nestedPublicOps 0) atom [] s0 l0 s1 :=
    { publicEffect := ⟨_, wHeap_declaring, rfl⟩
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg0, rfl, rfl⟩, hatom 0 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by simp only [Resources.activations, s0, s1, wBase, wAct, l0, laneStack_self, Label.bracket]; exact .enter rfl
                 otherLanes := fun l hl => by simp only [Resources.activations, s0, s1, wBase, laneStack, wAct, l0] at *; simp [hl] } }
  have hst1 : BoundaryStep (nestedPublicOps 0) atom [l0] s1 l1 s2 :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg0, rfl, rfl⟩, hatom 1 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, s1, s2, wAct, l1, laneStack_self, Label.bracket, Saved.start]
                   exact .beginSite rfl rfl (readBind_enter _ 1)
                 otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hst2 : BoundaryStep (nestedPublicOps 0) atom [l0, l1] s2 l2 s3 :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg0, ⟨rfl, rfl, rfl⟩⟩, hatom 2 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, s2, s3, wAct, l2, laneStack_self, Label.bracket, Saved.start]
                   exact .returnSite rfl rfl ⟨(), .stop _, rfl⟩ (readBind_leave (k := .onceLockNew .U32 .page) _ ⟨0⟩ 1) rfl
                 otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hst3 : BoundaryStep (nestedPublicOps 0) atom [l0, l1, l2] s3 l3 s4 :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg1, rfl, rfl⟩, hatom 3 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, s3, s4, wAct, l3, laneStack_self, Label.bracket]
                   exact .beginSite rfl rfl (BodyPrefix.inr_enter (readBind_enter _ 2))
                 otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hst4 : BoundaryStep (nestedPublicOps 0) atom [l0, l1, l2, l3] s4 l4 s5 :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg1, rfl, rfl⟩, hatom 4 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, s4, s5, wAct, l4, laneStack_self, Label.bracket, Saved.start]
                   exact .beginSite rfl rfl (readBind_enter _ 3)
                 otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hst5 : BoundaryStep (nestedPublicOps 0) atom [l0, l1, l2, l3, l4] s5 l5 s6 :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg1, rfl, rfl⟩, hatom 5 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, s5, s6, wAct, l5, laneStack_self, Label.bracket, Saved.start]
                   exact .leaveUnwoundSite rfl
                 otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hst6 : BoundaryStep (nestedPublicOps 0) atom [l0, l1, l2, l3, l4, l5] s6 l6 s7 :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg1, ⟨rfl, rfl⟩⟩, hatom 6 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, s6, s7, wAct, l6, laneStack_self, Label.bracket]
                   exact .returnCatchErr rfl (BodyPrefix.inr_leave (readBind_leave _ rCatchErr 2))
                 otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hst7 : BoundaryStep (nestedPublicOps 0) atom [l0, l1, l2, l3, l4, l5, l6] s7 l7 s8 :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg1, rfl, rfl⟩, hatom 7 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, s7, s8, wAct, l7, laneStack_self, Label.bracket]
                   exact .leave (FinishedFrom.inr (FinishedFrom.inr (liftOk_finished ((), ()))))
                 otherLanes := fun l hl => laneStack_other _ _ l hl } }
  refine ⟨log, s8, wBase_start code (),
    .cons hst0 (.cons hst1 (.cons hst2 (.cons hst3 (.cons hst4 (.cons hst5 (.cons hst6 (.cons hst7 (.nil _ _)))))))),
    by simp [log, l0, l1, l2, l3, l4, l5, l6, l7, OpenCalls], ?_⟩
  simp [s8, cells1, cells0, OnceLockState.alloc, OnceLockState.set, OnceLockState.empty, CellState.empty]

/-- End-to-end witness of a nested `.onceLockGetOrInit` unwind escaping out of an ABI root:
`onceLockNew` allocates cell 0 (`none`), the ABI root enters `.onceLockGetOrInit .U32 .page`,
the initializer unwinds via `leaveUnwoundSite` (leaving cell 0 `none` and marking the ABI root
`unwinding = true`), and the ABI root leaves via `leaveUnwoundABI` with `OpenCalls log = []`. -/
theorem witness_nested_onceLock_unwind_escapes_to_abi
    (fn : Generated.OnceLockLevel.Closure .U32 .page) :
    let code : CodeTable nestedABI := fun
      | .abi (.caughtInit w pr _) _ => ⟨Unit × Unit, caughtOuterBody w pr, fun p => (p.1, p.2)⟩
      | .abi (.escapingInit f) _ => ⟨Unit × Unit, escapingOuterBody f, fun p => (p.1, p.2)⟩
      | .site k a => siteEntryCode k a
      | .thread s => threadEntryCode s
      | .stagedDrop path => stagedDropEntryCode path
    ∃ (log : List (Label nestedABI 0)) (now : Resources code 0),
      ProcessStart (wBase code ()) () ∧
      BoundaryReplay (nestedPublicOps 0) (witnessAtom log) [] (wBase code ()) log now ∧
      OpenCalls log = [] ∧
      now.cells.onceLocks.entries .U32 .page 0 = some ⟨none, none⟩ := by
  intro code
  let c : NestedABI_Call := .escapingInit fn
  let aInit : Generated.Arg (.onceLockGetOrInit .U32 .page) := (⟨0⟩, fn)
  let l0 : Label nestedABI 0 := ⟨wAct 0, .enterABI c ()⟩
  let l1 : Label nestedABI 0 := ⟨wAct 0, .beginSite ⟨1⟩ (.onceLockNew .U32 .page) ()⟩
  let l2 : Label nestedABI 0 := ⟨wAct 0, .returnSite ⟨.onceLockNew .U32 .page, (), ⟨0⟩, 1⟩⟩
  let l3 : Label nestedABI 0 := ⟨wAct 0, .beginSite ⟨2⟩ (.onceLockGetOrInit .U32 .page) aInit⟩
  let l4 : Label nestedABI 0 := ⟨wAct 0, .leaveUnwoundSite ⟨2⟩ (.onceLockGetOrInit .U32 .page) aInit⟩
  let l5 : Label nestedABI 0 := ⟨wAct 0, .leaveUnwoundABI c ()⟩
  let log : List (Label nestedABI 0) := [l0, l1, l2, l3, l4, l5]
  let atom := witnessAtom log
  have hatom : ∀ i (hi : i < log.length), atom.event i = some ⟨wLane, [], (log[i]'hi).action⟩ := by
    intro i hi
    simp only [atom, witnessAtom, List.getElem?_eq_getElem hi, Option.map_some]
    have hln : (log[i]'hi).activation.lane = wLane := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp [log] at hi; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    congr 2
  let cells0 : CellState 0 := { CellState.empty 0 with heap := wHeap }
  let cells1 : CellState 0 := { cells0 with onceLocks := cells0.onceLocks.alloc .U32 .page }
  have hreg0 : cells0.heap.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial 0) := wHeap_read
  have hreg1 : cells1.heap.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial 0) := wHeap_read
  let f1 : CursorState (escapingOuterBody fn).Frame :=
    .running (Sum.inr ⟨⟨0⟩, (Body.bind (gRead (.onceLockGetOrInit .U32 .page) aInit) (fun _ => Body.lift (ok ((), ())))).entry⟩)
  let s0 : Resources code 0 := wBase code ()
  let s1 : Resources code 0 := ⟨(), cells0, laneStack [Saved.start code (wAct 0) none (.abi c ())], 1⟩
  let s2 : Resources code 0 := ⟨(), cells0, laneStack [
    Saved.start code (wAct 1) (some (wAct 0)) (.site (.onceLockNew .U32 .page) ()),
    ⟨wAct 0, none, .abi c (), .waiting (Sum.inl none) 1, false, []⟩], 2⟩
  let s3 : Resources code 0 := ⟨(), cells1, laneStack [⟨wAct 0, none, .abi c (), f1, false, []⟩], 2⟩
  let s4 : Resources code 0 := ⟨(), cells1, laneStack [
    Saved.start code (wAct 2) (some (wAct 0)) (.site (.onceLockGetOrInit .U32 .page) aInit),
    ⟨wAct 0, none, .abi c (), .waiting (Sum.inr ⟨⟨0⟩, Sum.inl none⟩) 2, false, []⟩], 3⟩
  let s5 : Resources code 0 := ⟨(), cells1, laneStack [
    ⟨wAct 0, none, .abi c (), .waiting (Sum.inr ⟨⟨0⟩, Sum.inl none⟩) 2, true, []⟩], 3⟩
  let s6 : Resources code 0 := ⟨(), cells1, laneStack [], 3⟩
  have hst0 : BoundaryStep (nestedPublicOps 0) atom [] s0 l0 s1 :=
    { publicEffect := ⟨_, wHeap_declaring, rfl⟩
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg0, rfl, rfl⟩, hatom 0 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by simp only [Resources.activations, s0, s1, wBase, wAct, l0, laneStack_self, Label.bracket]; exact .enter rfl
                 otherLanes := fun l hl => by simp only [Resources.activations, s0, s1, wBase, laneStack, wAct, l0] at *; simp [hl] } }
  have hst1 : BoundaryStep (nestedPublicOps 0) atom [l0] s1 l1 s2 :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg0, rfl, rfl⟩, hatom 1 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, s1, s2, wAct, l1, laneStack_self, Label.bracket, Saved.start]
                   exact .beginSite rfl rfl (readBind_enter _ 1)
                 otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hst2 : BoundaryStep (nestedPublicOps 0) atom [l0, l1] s2 l2 s3 :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg0, ⟨rfl, rfl, rfl⟩⟩, hatom 2 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, s2, s3, wAct, l2, laneStack_self, Label.bracket, Saved.start]
                   exact .returnSite rfl rfl ⟨(), .stop _, rfl⟩ (readBind_leave (k := .onceLockNew .U32 .page) _ ⟨0⟩ 1) rfl
                 otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hst3 : BoundaryStep (nestedPublicOps 0) atom [l0, l1, l2] s3 l3 s4 :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg1, rfl, rfl⟩, hatom 3 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, s3, s4, wAct, l3, laneStack_self, Label.bracket]
                   exact .beginSite rfl rfl (BodyPrefix.inr_enter (readBind_enter _ 2))
                 otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hst4 : BoundaryStep (nestedPublicOps 0) atom [l0, l1, l2, l3] s4 l4 s5 :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg1, rfl, rfl⟩, hatom 4 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, s4, s5, wAct, l4, laneStack_self, Label.bracket, Saved.start]
                   exact .leaveUnwoundSite rfl
                 otherLanes := fun l hl => laneStack_other _ _ l hl } }
  have hst5 : BoundaryStep (nestedPublicOps 0) atom [l0, l1, l2, l3, l4] s5 l5 s6 :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨[], ⟨_, hreg1, rfl, rfl⟩, hatom 5 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, s5, s6, wAct, l5, laneStack_self, Label.bracket]
                   exact .leaveUnwoundABI
                 otherLanes := fun l hl => laneStack_other _ _ l hl } }
  refine ⟨log, s6, wBase_start code (),
    .cons hst0 (.cons hst1 (.cons hst2 (.cons hst3 (.cons hst4 (.cons hst5 (.nil _ _)))))),
    by simp [log, l0, l1, l2, l3, l4, l5, OpenCalls], ?_⟩
  simp [s6, cells1, cells0, OnceLockState.alloc, OnceLockState.set, OnceLockState.empty, CellState.empty]

end NestedOnceLockUnwindWitnesses

end ConcreteWitnesses

end Leap.Host.UnwindWitnesses
