module

public import LeapRefinement.Host.RunDraws

/-!
# Mutex cells along a run

The `std::sync::Mutex` cell counter never decreases along a run on a well-behaved host, so every `Mutex::new`
that allocates from the monotonic counter names a cell no earlier such `Mutex::new` returned (while the static
cell-`0` alternative of `.mutexNew .idle` leaves the counter and positive cells unchanged). In particular the
result receivers of two checking-pool handles (`Handle(Mutex::new(receiver))`) are distinct cells.
-/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

private theorem siteEffect_mutexNext_le {p : Nat} {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {s t : CellState p} {r : ReplyAt Generated.signature} {preds : List Nat}
    (heff : SiteEffect owner tls pos s r t preds) : s.stdMutexes.nextId ≤ t.stdMutexes.nextId := by
  obtain ⟨site, arg, val, tk⟩ := r
  cases site with
  | localKeyGet | atomicBoolLoad | exclusive _ | vecCapacity _ | hintTailCapacity | cacheCapacity
  | onceLockNew _ _ | onceLockGetOrInit _ _ | channelNew _ =>
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1).symm
  | atomicUpdate | mappedAligned | storeSize | decodedBytes _
  | arcStrongCount _ | arcPtrEqImage
  | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
  | catchWorker_parse_Input_recheck_0 =>
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.1).symm
  | onceLockGetMut _ | onceLockGetMutBack _ | onceLockTake _ =>
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.2.1).symm
  | mutexNew m =>
    cases m with
    | idle =>
      rcases heff.1 with ⟨_, ht⟩ | ⟨_, ht⟩
      · have hnext := congrArg (fun c : CellState p => c.stdMutexes.nextId) ht
        dsimp only at hnext
        split at hnext
        · exact Nat.le_of_eq hnext.symm
        · exact Nat.le_of_eq hnext.symm
      · have hnext := congrArg (fun c : CellState p => c.stdMutexes.nextId) ht
        dsimp only [StdMutexState.allocPrivateIdle, StdMutexState.set] at hnext
        omega
    | staging =>
      have ht := congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1
      dsimp only at ht
      split at ht
      · exact Nat.le_of_eq ht.symm
      · exact Nat.le_of_eq ht.symm
    | residents _ | claimQueue | handle =>
      have ht := congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1
      dsimp only [StdMutexState.alloc, StdMutexState.set] at ht
      omega
  | mutexLock _ =>
    obtain ⟨_, _, _, _, -, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | mutexUnlock _ =>
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | mutexIntoInner =>
    obtain ⟨_, -, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | send _ =>
    obtain ⟨tx, v⟩ := arg
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | recv _ =>
    obtain ⟨_, _, -, -, ht⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | senderClone _ =>
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | spawn =>
    obtain ⟨_, _⟩ := arg
    cases val with
    | Ok _ => exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1).symm
    | Err _ => exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.1).symm
  | processId | fileOpen | fileSyncAll | fsRename | removeFile
  | bufNew | bufWriteAll | bufFlush | bufSeek | bufStreamPosition | bufIntoInner =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm

/-- No row lowers the mutex cell counter. -/
theorem cellEffect_mutexNext_le {A : ABI} {p : Nat} {pos : Nat} {s t : CellState p} {l : Label A p}
    {preds : List Nat} (heff : CellEffect s l pos t preds) : s.stdMutexes.nextId ≤ t.stdMutexes.nextId := by
  obtain ⟨act, obs⟩ := l
  cases obs with
  | envFile _ =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | returnSite _ =>
    obtain ⟨_, -, heff⟩ := heff
    exact siteEffect_mutexNext_le heff
  | worker _ _ =>
    obtain ⟨_, -, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | pushScope _ _ _ _ =>
    obtain ⟨_, -, _, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | popScope _ | flagWrite _ _ =>
    obtain ⟨_, -, _, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | poll f _ _ =>
    obtain ⟨_, -, heff⟩ := heff
    cases f with
    | allocated _ => exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1).symm
    | never => exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.1).symm
  | dropPublic _ | enterABI _ _ | leaveABI _ _ _ _ | beginSite _ _ _ | draw _ _ _ | leaveThread _
  | beginStagedDrop _ _ | endStagedDrop _ _ | leaveUnwoundSite _ _ _ | leaveUnwoundABI _ _ | leaveUnwoundThread _ =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | enterThread _ | onceLockInit _ _ _ _ _ =>
    obtain ⟨_, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | dropBuffer _ _ =>
    obtain ⟨_, -, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | unwindMutex _ _ _ =>
    obtain ⟨_, -, _, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm

/-- No reference row lowers the mutex cell counter. -/
theorem RefStep.mutexNext_le {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {l : Label A p} (h : RefStep atom pos s l t) : s.stdMutexes.nextId ≤ t.stdMutexes.nextId := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  split at heff
  · rw [heff.2.2.2.1]
  · exact cellEffect_mutexNext_le heff

/-- A pool handle's `Mutex::new` takes the counter's cell and advances the counter. -/
theorem RefStep.mutexNew_handle {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {act : Activation p} {a : Arg (.mutexNew .handle)} {m : Reply (.mutexNew .handle)} {tk : Nat}
    (h : RefStep atom pos s (⟨act, .returnSite ⟨.mutexNew .handle, a, m, tk⟩⟩ : Label A p) t) :
    m.cell = s.stdMutexes.nextId ∧ t.stdMutexes.nextId = s.stdMutexes.nextId + 1 := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
  obtain ⟨tls, -, heff⟩ := heff
  unfold SiteEffect at heff
  obtain ⟨hm, ht, -⟩ := heff
  refine ⟨by rw [hm], ?_⟩
  have := congrArg (fun c : CellState p => c.stdMutexes.nextId) ht
  simpa [StdMutexState.alloc, StdMutexState.set] using this

variable {b : Leap.Statement.BuildIdentity} {H : Host sessionABI}

/-- The mutex cell counter never decreases along a run on a well-behaved host. -/
theorem Run.mutexNext_mono (hH : WellBehavedHost H) (r : Run b H) {i j : Nat} (hij : i ≤ j) (hj : j ≤ r.log.length) :
    (r.states i).cells.stdMutexes.nextId ≤ (r.states j).cells.stdMutexes.nextId := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    exact Nat.le_trans (ih (by omega)) (hH.refStep (r.step j (by omega)).cells).mutexNext_le

/-- Two pool handles a run creates at different positions hold different mutex cells. -/
theorem Run.handle_cells_ne (hH : WellBehavedHost H) (r : Run b H) {i j : Nat} (hij : i < j)
    {act₁ act₂ : Activation r.p} {a₁ a₂ : Arg (.mutexNew .handle)} {m₁ m₂ : Reply (.mutexNew .handle)}
    {tk₁ tk₂ : Nat}
    (h₁ : r.log[i]? = some ⟨act₁, .returnSite ⟨.mutexNew .handle, a₁, m₁, tk₁⟩⟩)
    (h₂ : r.log[j]? = some ⟨act₂, .returnSite ⟨.mutexNew .handle, a₂, m₂, tk₂⟩⟩) : m₁.cell ≠ m₂.cell := by
  obtain ⟨hi, hl₁⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨hjl, hl₂⟩ := List.getElem?_eq_some_iff.mp h₂
  have s₁ := hH.refStep (r.step i hi).cells
  rw [hl₁] at s₁
  have s₂ := hH.refStep (r.step j hjl).cells
  rw [hl₂] at s₂
  obtain ⟨c₁, n₁⟩ := s₁.mutexNew_handle
  obtain ⟨c₂, -⟩ := s₂.mutexNew_handle
  have mono := r.mutexNext_mono hH (show i + 1 ≤ j by omega) (by omega)
  omega

/-! ### Idle-mutex allocation facts (arm-conditional, standalone) -/

/-- On the static arm (`m.cell = 0`) of `Site.mutexNew .idle`, the step returns `⟨0, arg⟩`, preserves
`nextId` and `draws`, leaves cell `0` unchanged if already initialized (including across intervening
mutations), initializes it once if empty, and leaves every other cell untouched. -/
theorem RefStep.mutexNew_idle_static_preserves {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat}
    {s t : CellState p} {act : Activation p} {arg : Arg (.mutexNew .idle)}
    {m : Reply (.mutexNew .idle)} {tk : Nat}
    (h : RefStep atom pos s (⟨act, .returnSite ⟨.mutexNew .idle, arg, m, tk⟩⟩ : Label A p) t)
    (hstatic : m.cell = 0) :
    m = ⟨0, arg⟩ ∧
    t.stdMutexes.nextId = s.stdMutexes.nextId ∧
    t.draws = s.draws ∧
    (∀ cell, s.stdMutexes.entries .idle 0 = some cell → t.stdMutexes = s.stdMutexes) ∧
    (s.stdMutexes.entries .idle 0 = none →
      t.stdMutexes = s.stdMutexes.set .idle 0 (some ⟨arg, none, false, none⟩)) ∧
    (∀ k id, (k ≠ .idle ∨ id ≠ 0) → t.stdMutexes.entries k id = s.stdMutexes.entries k id) := by
  obtain ⟨hdraw, ⟨preds, heff, -⟩, -⟩ := h
  rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
  obtain ⟨tls, -, heff⟩ := heff
  unfold SiteEffect at heff
  rcases heff.1 with ⟨hm, ht⟩ | ⟨hm, _⟩
  · have hstd : t.stdMutexes =
        if (s.stdMutexes.entries .idle 0).isSome then s.stdMutexes
        else s.stdMutexes.set .idle 0 (some ⟨arg, none, false, none⟩) := by rw [ht]
    have hdraws : t.draws = s.draws := hdraw
    refine ⟨hm, ?_, hdraws, ?_, ?_, ?_⟩
    · rw [hstd]; split <;> rfl
    · intro cell hcell; rw [hstd, hcell]; rfl
    · intro hnone; rw [hstd, hnone]; rfl
    · intro k id hne
      rw [hstd]; split
      · rfl
      · simp only [StdMutexState.set]
        split
        · next hk =>
          subst hk
          split
          · next hi => exact (hne.elim (fun h => h rfl) (fun h => h hi)).elim
          · rfl
        · rfl
  · subst hm; simp at hstatic

/-- On the fresh arm (`m.cell ≠ 0`) of `Site.mutexNew .idle`, the step allocates positive cell
`max s.stdMutexes.nextId 1` holding `arg`, advances `nextId` to `m.cell + 1`, leaves cell `0` and
all other cells untouched, and preserves `draws`. -/
theorem RefStep.mutexNew_idle_fresh {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat}
    {s t : CellState p} {act : Activation p} {arg : Arg (.mutexNew .idle)}
    {m : Reply (.mutexNew .idle)} {tk : Nat}
    (h : RefStep atom pos s (⟨act, .returnSite ⟨.mutexNew .idle, arg, m, tk⟩⟩ : Label A p) t)
    (hfresh : m.cell ≠ 0) :
    1 ≤ m.cell ∧
    m = ⟨max s.stdMutexes.nextId 1, arg⟩ ∧
    t.stdMutexes = s.stdMutexes.allocPrivateIdle arg ∧
    t.stdMutexes.nextId = m.cell + 1 ∧
    t.stdMutexes.entries .idle m.cell = some ⟨arg, none, false, none⟩ ∧
    t.stdMutexes.entries .idle 0 = s.stdMutexes.entries .idle 0 ∧
    (∀ k id, (k ≠ .idle ∨ id ≠ m.cell) → t.stdMutexes.entries k id = s.stdMutexes.entries k id) ∧
    t.draws = s.draws := by
  obtain ⟨hdraw, ⟨preds, heff, -⟩, -⟩ := h
  rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
  obtain ⟨tls, -, heff⟩ := heff
  unfold SiteEffect at heff
  rcases heff.1 with ⟨hm, _⟩ | ⟨hm, ht⟩
  · subst hm; exact absurd rfl hfresh
  · have hstd : t.stdMutexes = s.stdMutexes.allocPrivateIdle arg := by rw [ht]
    have hid : m.cell = max s.stdMutexes.nextId 1 := by rw [hm]
    have hpos : 1 ≤ m.cell := by rw [hid]; exact Nat.le_max_right _ _
    have hent : t.stdMutexes.entries .idle m.cell = some ⟨arg, none, false, none⟩ := by
      rw [hstd, hid]; simp [StdMutexState.allocPrivateIdle, StdMutexState.set]
    have hzero : t.stdMutexes.entries .idle 0 = s.stdMutexes.entries .idle 0 := by
      rw [hstd]; dsimp only [StdMutexState.allocPrivateIdle]
      simp only [StdMutexState.set]
      split
      · split
        · omega
        · rfl
      · rfl
    have hother : ∀ k id, (k ≠ .idle ∨ id ≠ m.cell) →
        t.stdMutexes.entries k id = s.stdMutexes.entries k id := by
      intro k id hne
      rw [hstd]; dsimp only [StdMutexState.allocPrivateIdle]
      simp only [StdMutexState.set]
      split
      · next hk =>
        subst hk
        split
        · next hi => exact (hne.elim (fun h => h rfl) (fun h => h (hi.trans hid.symm))).elim
        · rfl
      · rfl
    exact ⟨hpos, hm, hstd, by rw [hstd, hid]; rfl, hent, hzero, hother, hdraw⟩

/-- Fresh-arm creation followed by static-arm access from any state with cell `0` unallocated:
the fresh allocation takes positive cell `max s₀.stdMutexes.nextId 1`, leaving cell `0` empty,
and the static arm initializes cell `0` without colliding with or altering the fresh cell. -/
theorem RefStep.mutexNew_idle_privateFirst {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {pos₁ pos₂ : Nat} {s₀ s₁ s₂ : CellState p} {act₁ act₂ : Activation p}
    {arg₁ arg₀ : Arg (.mutexNew .idle)} {m₁ m₀ : Reply (.mutexNew .idle)} {tk₁ tk₂ : Nat}
    (h0 : s₀.stdMutexes.entries .idle 0 = none)
    (h1 : RefStep atom pos₁ s₀ (⟨act₁, .returnSite ⟨.mutexNew .idle, arg₁, m₁, tk₁⟩⟩ : Label A p) s₁)
    (h1f : m₁.cell ≠ 0)
    (h2 : RefStep atom pos₂ s₁ (⟨act₂, .returnSite ⟨.mutexNew .idle, arg₀, m₀, tk₂⟩⟩ : Label A p) s₂)
    (h2s : m₀.cell = 0) :
    1 ≤ m₁.cell ∧ m₀.cell = 0 ∧
    s₁.stdMutexes.entries .idle 0 = none ∧
    s₂.stdMutexes.entries .idle 0 = some ⟨arg₀, none, false, none⟩ ∧
    s₂.stdMutexes.entries .idle m₁.cell = some ⟨arg₁, none, false, none⟩ := by
  have hp1 := h1.mutexNew_idle_fresh h1f
  have hp2 := h2.mutexNew_idle_static_preserves h2s
  have hz1 : s₁.stdMutexes.entries .idle 0 = none := hp1.2.2.2.2.2.1.trans h0
  have hsm2 := hp2.2.2.2.2.1 hz1
  refine ⟨hp1.1, h2s, hz1, ?_, ?_⟩
  · rw [hsm2]; simp [StdMutexState.set]
  · rw [hp2.2.2.2.2.2 .idle m₁.cell (.inr h1f)]; exact hp1.2.2.2.2.1

/-- Static-arm access followed by fresh-arm creation from any state: cell `0` is preserved
across the fresh allocation, which takes positive cell `max s₀.stdMutexes.nextId 1 ≥ 1`. -/
theorem RefStep.mutexNew_idle_staticFirst {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {pos₁ pos₂ : Nat} {s₀ s₁ s₂ : CellState p} {act₁ act₂ : Activation p}
    {arg₀ arg₁ : Arg (.mutexNew .idle)} {m₀ m₁ : Reply (.mutexNew .idle)} {tk₁ tk₂ : Nat}
    (h1 : RefStep atom pos₁ s₀ (⟨act₁, .returnSite ⟨.mutexNew .idle, arg₀, m₀, tk₁⟩⟩ : Label A p) s₁)
    (h1s : m₀.cell = 0)
    (h2 : RefStep atom pos₂ s₁ (⟨act₂, .returnSite ⟨.mutexNew .idle, arg₁, m₁, tk₂⟩⟩ : Label A p) s₂)
    (h2f : m₁.cell ≠ 0) :
    m₀.cell = 0 ∧ 1 ≤ m₁.cell ∧
    s₂.stdMutexes.entries .idle 0 = s₁.stdMutexes.entries .idle 0 ∧
    s₂.stdMutexes.entries .idle m₁.cell = some ⟨arg₁, none, false, none⟩ := by
  have hp1 := h1.mutexNew_idle_static_preserves h1s
  have hp2 := h2.mutexNew_idle_fresh h2f
  exact ⟨h1s, hp2.1, hp2.2.2.2.2.2.1, hp2.2.2.2.2.1⟩

/-- Any step sequence governed by `RefStep` never lowers `stdMutexes.nextId`. -/
theorem refSteps_mutexNext_mono {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {states : Nat → CellState p} {log : List (Label A p)}
    (hstep : ∀ k (hk : k < log.length), RefStep atom k (states k) log[k] (states (k + 1)))
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ log.length) :
    (states i).stdMutexes.nextId ≤ (states j).stdMutexes.nextId := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    exact Nat.le_trans (ih (by omega)) (hstep j (by omega)).mutexNext_le

/-- Two fresh-arm `Site.mutexNew .idle` steps at arbitrary positions `i < j` produce strictly
ordered positive idle-mutex cell IDs (`1 ≤ m₁.cell < m₂.cell`), across arbitrary intervening steps. -/
theorem mutexNew_idle_fresh_cells_lt {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {states : Nat → CellState p} {log : List (Label A p)}
    (hstep : ∀ k (hk : k < log.length), RefStep atom k (states k) log[k] (states (k + 1)))
    {i j : Nat} (hij : i < j) {act₁ act₂ : Activation p}
    {arg₁ arg₂ : Arg (.mutexNew .idle)} {m₁ m₂ : Reply (.mutexNew .idle)} {tk₁ tk₂ : Nat}
    (h₁ : log[i]? = some ⟨act₁, .returnSite ⟨.mutexNew .idle, arg₁, m₁, tk₁⟩⟩)
    (hf₁ : m₁.cell ≠ 0)
    (h₂ : log[j]? = some ⟨act₂, .returnSite ⟨.mutexNew .idle, arg₂, m₂, tk₂⟩⟩)
    (hf₂ : m₂.cell ≠ 0) :
    1 ≤ m₁.cell ∧ m₁.cell < m₂.cell := by
  obtain ⟨hi, hl₁⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨hjl, hl₂⟩ := List.getElem?_eq_some_iff.mp h₂
  have s₁ := hstep i hi; rw [hl₁] at s₁
  have s₂ := hstep j hjl; rw [hl₂] at s₂
  have hp₁ := s₁.mutexNew_idle_fresh hf₁
  have hp₂ := s₂.mutexNew_idle_fresh hf₂
  have hmono := refSteps_mutexNext_mono hstep (show i + 1 ≤ j by omega) (by omega)
  have h1next : (states (i + 1)).stdMutexes.nextId = m₁.cell + 1 := hp₁.2.2.2.1
  have h2cell : m₂.cell = max (states j).stdMutexes.nextId 1 := by rw [hp₂.2.1]
  refine ⟨hp₁.1, ?_⟩
  omega

/-- Evaluating the lowered extracted body `parse.checkers.pool nm` on a `Site.mutexNew .idle` reply
`m` derives the named `Checkers.Own` wrapper directly from the extracted kernel body. -/
theorem lowered_checkers_pool_eval (nm : String)
    (m : Reply (.mutexNew .idle)) (tk : Nat) (rest : Cursor Generated.signature) :
    (Leap.Host.Generated.Body.Kernel.parse.checkers.pool nm).eval
      (Leap.Host.Generated.Body.Kernel.parse.checkers.pool nm).entry
      (⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, m, tk⟩ :: rest) =
      .ok (parse.checkers.Checkers.Own { idle := m, «name» := some nm }, rest) := by
  unfold Leap.Host.Generated.Body.Kernel.parse.checkers.pool
  refine (Body.bind_eval_ok_iff _ _).mpr ?_
  let init : Generated.signature.Arg (.mutexNew .idle) := alloc.vec.Vec.new parse.checkers.Thread
  change bindCore ((Body.read (σ := Generated.signature) (.mutexNew .idle) init).eval none)
    (fun a => (Body.lift (σ := Generated.signature) (do
      let a_1 ← lift (alloc.sync.Arc.new ({ idle := a, «name» := some nm } : parse.checkers.Pool))
      Result.ok (parse.checkers.Checkers.Own a_1))).eval ())
    (⟨.mutexNew .idle, init, m, tk⟩ :: rest) = _
  rw [Body.read_eval (σ := Generated.signature) (.mutexNew .idle) init]
  have ht : takeReply (σ := Generated.signature) (.mutexNew .idle) init
      (⟨.mutexNew .idle, init, m, tk⟩ :: rest) = Result.ok (m, rest) :=
    (takeReply_ok_iff _ _ _ _ _).mpr ⟨tk, rfl⟩
  simp only [bindCore, ht, bind_ok]
  change (Body.lift (σ := Generated.signature) _).eval () rest = _
  rw [Body.lift_eval]
  simp only [liftCore, alloc.sync.Arc.new, lift, bind_ok]

/-- Cloning a `Checkers.Own` handle preserves the exact underlying `Pool` and idle-mutex cell ID. -/
theorem checkers_clone_preserves (c : parse.checkers.Checkers) :
    parse.checkers.Checkers.Insts.CoreCloneClone.clone c = .ok c := by
  cases c with
  | Process => rfl
  | Own a => simp [parse.checkers.Checkers.Insts.CoreCloneClone.clone, alloc.sync.Arc.clone, lift]

/-- Binding a checker pool onto an input replaces only `inp.checkers`, preserving the exact pool cell. -/
theorem input_bind_checkers_eq (inp : parse.Input) (c : parse.checkers.Checkers) :
    parse.Input.bind_checkers inp c = .ok { inp with checkers := c } := rfl

end Leap.EndStatement
