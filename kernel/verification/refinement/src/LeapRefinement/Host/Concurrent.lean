module

public import LeapRefinement.Host.SessionProgram
public import LeapRefinement.Host.ProcessStart
public import LeapRefinement.Statement.Host

/-!
# Concurrent host layer over `Leap.Host.Occurrence`

Extends the serial session host graph to overlapping public spans on distinct receivers under
the caller's discipline (`Leap.Statement.WellBehavedCaller sessionDiscipline`), instantiating
`PublicOps sessionABI`, `ConcurrentRuntime`, `ExecToConcurrent`, `ExecPinnedConcurrent`, and
proving the concurrent adequacy / projection bridges (`ExecToConcurrent.to_bodyEq`,
`ExecToSerial`, `ExecToSerial.toConcurrent`, and serial replay helpers for `NonVacuous`).
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

attribute [local instance] Classical.propDecidable

/-! ### Receiver aliasing classification -/

/-- Rust aliasing access mode of a public kernel call on its receiver `InputId`. -/
inductive ReceiverAccess where
  | none
  | shared (id : Leap.Statement.InputId)
  | exclusive (id : Leap.Statement.InputId)
  deriving DecidableEq

/-- Access mode determined by the Rust parameter signature of `c` (`&Input` for all read-only
inspections, `&mut Input` for mutating calls, `.none` for `newInput`). -/
def receiverAccess : Leap.Statement.Call → ReceiverAccess
  | .newInput _ => .none
  | .inspect iid _ => .shared iid
  | .mkStrName iid _ _ | .mkNumName iid _ _ | .level iid _ | .node iid _
  | .declare iid _ | .flush iid
  | .checkpoint iid | .commitCheckpoint iid _ | .rollbackCheckpoint iid _
  | .whnfUnder iid _ _ _ | .inferUnder iid _ _ _ | .defEqUnder iid _ _ _ _
  | .viewOp iid _ | .releaseCheckingMemory iid | .takeRelease iid => .exclusive iid

/-! ### The session caller's handles -/

/-- The handles a session call uses: its receiver input (`&Input` for inspections, `&mut Input` otherwise), and the
checkpoint token that `commit_checkpoint` borrows (`&Checkpoint`) and `rollback` consumes. -/
def sessionUses : Leap.Statement.Call → List (SessionDrop × Leap.Statement.Use)
  | .newInput _ => []
  | .inspect iid _ => [(.input iid, .shared)]
  | .commitCheckpoint iid tid => [(.input iid, .exclusive), (.token tid, .shared)]
  | .rollbackCheckpoint iid tid => [(.input iid, .exclusive), (.token tid, .moved)]
  | .mkStrName iid _ _ | .mkNumName iid _ _ | .level iid _ | .node iid _
  | .declare iid _ | .flush iid | .checkpoint iid
  | .whnfUnder iid _ _ _ | .inferUnder iid _ _ _ | .defEqUnder iid _ _ _ _
  | .viewOp iid _ | .releaseCheckingMemory iid | .takeRelease iid => [(.input iid, .exclusive)]

/-- The handles a session return makes live: `newInput`'s input and an `Ok` checkpoint's token. -/
def sessionReturned : (c : Leap.Statement.Call) → Leap.Statement.CallReturn c → List SessionDrop
  | .newInput _, iid => [.input iid]
  | .checkpoint _, .Ok tid => [.token tid]
  | _, _ => []

/-- The receiver handle invalidated for later public calls if a session call leaves unwound:
the call's receiver `Input` (never a borrowed `Checkpoint` token, and empty for `newInput`). -/
def sessionRetiredOnUnwind : Leap.Statement.Call → List SessionDrop
  | .newInput _ => []
  | .inspect iid _ | .commitCheckpoint iid _ | .rollbackCheckpoint iid _
  | .mkStrName iid _ _ | .mkNumName iid _ _ | .level iid _ | .node iid _
  | .declare iid _ | .flush iid | .checkpoint iid
  | .whnfUnder iid _ _ _ | .inferUnder iid _ _ _ | .defEqUnder iid _ _ _ _
  | .viewOp iid _ | .releaseCheckingMemory iid | .takeRelease iid => [.input iid]

def sessionDiscipline : Leap.Statement.HandleDiscipline sessionABI :=
  ⟨sessionUses, sessionReturned, sessionRetiredOnUnwind⟩

/-- Update the list of open public activations on one log label. -/
def openPublicStep {p : Nat} (openActs : List (Activation p × ReceiverAccess))
    (l : Label sessionABI p) : List (Activation p × ReceiverAccess) :=
  match l.observation with
  | .enterABI c _ => (l.activation, receiverAccess c) :: openActs
  | .leaveABI _ _ _ _ | .leaveUnwoundABI _ _ => openActs.filter fun x => decide (x.1 ≠ l.activation)
  | _ => openActs

/-- Unmatched `(activation, receiverAccess)` pairs whose `enterABI` has no subsequent matching
`leaveABI` in `log`. -/
def OpenPublic {p : Nat} (log : List (Label sessionABI p)) :
    List (Activation p × ReceiverAccess) :=
  log.foldl openPublicStep []

/-- The input part of the caller's discipline, which the replay proofs use:
- at most one live public activation per caller lane;
- on each `InputId`, either at most one exclusive activation or any number of shared activations,
  never both;
- no caller drop of an `InputId` while any public activation holds a shared or exclusive borrow of
  that `InputId`. -/
def DisjointLivePublic {p : Nat} (log : List (Label sessionABI p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args, l.observation = .enterABI c args →
      (∀ t' a', (⟨l.activation.lane, t'⟩, a') ∉ OpenPublic pre) ∧
      match receiverAccess c with
      | .none => True
      | .shared id => ∀ act', (act', .exclusive id) ∉ OpenPublic pre
      | .exclusive id =>
          ∀ act', (act', .exclusive id) ∉ OpenPublic pre ∧ (act', .shared id) ∉ OpenPublic pre) ∧
  (∀ pre l, pre ++ [l] <+: log →
    ∀ id, l.observation = .dropPublic (.input id) →
      ∀ act', (act', .exclusive id) ∉ OpenPublic pre ∧ (act', .shared id) ∉ OpenPublic pre)

/-- Bracketed entry/leave pairing and per-invocation lane affinity. -/
def PublicWellBracketed {p : Nat} (log : List (Label sessionABI p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args ret out, l.observation = .leaveABI c args ret out →
      (l.activation, receiverAccess c) ∈ OpenPublic pre ∧
      ∃ prior inner, pre = prior ++ ⟨l.activation, .enterABI c args⟩ :: inner ∧
        ∀ l' ∈ inner, l'.activation = l.activation → l'.isABI = false) ∧
  (∀ pre l, pre ++ [l] <+: log → l.isABI = true →
    ∀ pre' l', pre' ++ [l'] <+: pre → l'.activation.ticket = l.activation.ticket →
      l'.activation.lane = l.activation.lane) ∧
  (∀ pre l, pre ++ [l] <+: log →
    ∀ c args, l.observation = .leaveUnwoundABI c args →
      (l.activation, receiverAccess c) ∈ OpenPublic pre ∧
      ∃ prior inner, pre = prior ++ ⟨l.activation, .enterABI c args⟩ :: inner ∧
        ∀ l' ∈ inner, l'.activation = l.activation → l'.isABI = false)

/-! ### Public handle-table operations (`sessionPublicOps`) -/

/-- Set one entry of a functional map. -/
def setKey {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

/-- Post-state update of `HostState` on a returning `leaveABI` (matching `RetainedFrame` in
`Host/Boundary.lean`). -/
noncomputable def sessionLeaveState (st : Leap.Statement.HostState) (c : Leap.Statement.Call) (args : SessionArgs c)
    (ret : Leap.Statement.CallReturn c) (out : SessionWriteback c args ret) : Option Leap.Statement.HostState :=
  match c, args, ret, out with
  | .newInput _, _, retId, inp' =>
      if retId = st.nextInputId then
        some { st with
          inputs := setKey st.inputs st.nextInputId (some inp')
          nextInputId := st.nextInputId + 1 }
      else none
  | .inspect _ _, _, _, _ => some st
  | .checkpoint iid, _, .Ok tid, (inp', .Ok cp) =>
      if tid = (st.nextTokenEvent, 0) then
        some { st with
          inputs := setKey st.inputs iid (some inp')
          tokens := setKey st.tokens tid (some cp)
          nextTokenEvent := st.nextTokenEvent + 1
          activeOwnerIds := setKey st.activeOwnerIds iid (st.nextTokenEvent :: st.activeOwnerIds iid)
          tokenOwnerIds := setKey st.tokenOwnerIds tid (some st.nextTokenEvent) }
      else none
  | .checkpoint iid, _, .Err e₁, (inp', .Err e₂) =>
      if e₁ = e₂ then
        some { st with inputs := setKey st.inputs iid (some inp') }
      else none
  | .checkpoint _, _, _, _ => none
  | .commitCheckpoint iid tid, _, .Ok (), inp' =>
      match st.activeOwnerIds iid, st.tokenOwnerIds tid with
      | top :: rest, some owner =>
          if top = owner then
            some { st with
              inputs := setKey st.inputs iid (some inp')
              activeOwnerIds := setKey st.activeOwnerIds iid rest }
          else none
      | _, _ => none
  | .commitCheckpoint iid _, _, .Err _, inp' =>
      some { st with inputs := setKey st.inputs iid (some inp') }
  | .rollbackCheckpoint iid tid, _, .Ok (), inp' =>
      match st.activeOwnerIds iid, st.tokenOwnerIds tid with
      | top :: rest, some owner =>
          if top = owner then
            some { st with
              inputs := setKey st.inputs iid (some inp')
              tokens := setKey st.tokens tid none
              activeOwnerIds := setKey st.activeOwnerIds iid rest
              tokenOwnerIds := setKey st.tokenOwnerIds tid none }
          else none
      | _, _ => none
  | .rollbackCheckpoint iid tid, _, .Err _, inp' =>
      some { st with
        inputs := setKey st.inputs iid (some inp')
        tokens := setKey st.tokens tid none
        tokenOwnerIds := setKey st.tokenOwnerIds tid none }
  | .mkStrName iid _ _, _, _, inp'
  | .mkNumName iid _ _, _, _, inp'
  | .level iid _, _, _, inp'
  | .node iid _, _, _, inp'
  | .declare iid _, _, _, inp'
  | .flush iid, _, _, inp'
  | .whnfUnder iid _ _ _, _, _, inp'
  | .inferUnder iid _ _ _, _, _, inp'
  | .defEqUnder iid _ _ _ _, _, _, inp'
  | .viewOp iid _, _, _, inp'
  | .releaseCheckingMemory iid, _, _, inp'
  | .takeRelease iid, _, _, inp' =>
      some { st with inputs := setKey st.inputs iid (some inp') }

/-- Update `HostState` on a caller drop of an input or checkpoint token. -/
def sessionDropState (st : Leap.Statement.HostState) : SessionDrop → Option Leap.Statement.HostState
  | .input iid =>
      some { st with
        inputs := setKey st.inputs iid none
        activeOwnerIds := setKey st.activeOwnerIds iid [] }
  | .token tid =>
      some { st with
        tokens := setKey st.tokens tid none
        tokenOwnerIds := setKey st.tokenOwnerIds tid none }

/-- Concrete `PublicOps` for the session ABI over `Leap.Host.Occurrence`. -/
noncomputable def sessionPublicOps (p : Nat) : PublicOps sessionABI p where
  enter _ _ _ c args st :=
    if sessionArgsAt st c = some args then some st else none
  leave _ _ c args ret out st :=
    sessionLeaveState st c args ret out
  drop _ _ d st :=
    sessionDropState st d

/-! ### Concurrent runtime, log projection, and `ExecToConcurrent` -/

/-- A replayed concurrent process log over `Leap.Host.Occurrence` for `sessionABI`, allowing
overlapping public spans whose caller is well behaved (`Leap.Statement.WellBehavedCaller sessionDiscipline`). -/
structure ConcurrentRuntime where
  p : Nat
  code : CodeTable sessionABI
  atom : AtomicExecution p
  base : Resources code p
  now : Resources code p
  log : List (Label sessionABI p)
  replay : BoundaryReplay (sessionPublicOps p) atom [] base log now
  start : ProcessStart base Leap.Statement.HostState.empty
  pinned : CodePinned code sessionEntryCode
  caller : Leap.Statement.WellBehavedCaller sessionDiscipline log

/-- One step of `Leap.Statement.OpenCalls`, matching its `foldl` body. -/
private def ocStep {p : Nat} (acc : List (Activation p × Leap.Statement.Call)) (l : Label sessionABI p) :
    List (Activation p × Leap.Statement.Call) :=
  match l.observation with
  | .enterABI c _ => (l.activation, c) :: acc
  | .leaveABI .. | .leaveUnwoundABI .. => acc.filter fun x => decide (x.1 ≠ l.activation)
  | _ => acc

private theorem openCalls_eq {p : Nat} (l : List (Label sessionABI p)) :
    Leap.Statement.OpenCalls l = l.foldl ocStep [] := by
  unfold Leap.Statement.OpenCalls
  congr 1
  funext acc lbl
  cases lbl with | mk _ obs => cases obs <;> rfl

private theorem openPublicStep_map {p : Nat} (acc : List (Activation p × Leap.Statement.Call))
    (l : Label sessionABI p) :
    openPublicStep (acc.map (fun x => (x.1, receiverAccess x.2))) l
      = (ocStep acc l).map (fun x => (x.1, receiverAccess x.2)) := by
  cases l with
  | mk act obs =>
    cases obs <;> simp only [openPublicStep, ocStep] <;> try rfl
    all_goals (simp only [List.filter_map]; congr 2)

private theorem foldl_openPublic_map {p : Nat} (l : List (Label sessionABI p))
    (acc : List (Activation p × Leap.Statement.Call)) :
    l.foldl (fun a l => openPublicStep a l) (acc.map (fun x => (x.1, receiverAccess x.2)))
      = (l.foldl ocStep acc).map (fun x => (x.1, receiverAccess x.2)) := by
  induction l generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldl_cons, List.foldl_cons]
    rw [openPublicStep_map, ih]

theorem openPublic_eq_map {p : Nat} (log : List (Label sessionABI p)) :
    OpenPublic log = (Leap.Statement.OpenCalls log).map (fun x => (x.1, receiverAccess x.2)) := by
  rw [openCalls_eq]
  exact foldl_openPublic_map log []

theorem mem_openPublic {p : Nat} {log : List (Label sessionABI p)} {a : Activation p}
    {r : ReceiverAccess} :
    (a, r) ∈ OpenPublic log ↔ ∃ c, (a, c) ∈ Leap.Statement.OpenCalls log ∧ receiverAccess c = r := by
  rw [openPublic_eq_map, List.mem_map]
  constructor
  · rintro ⟨x, hx, hf⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hf
    subst h1
    exact ⟨x.2, by simpa using hx, h2⟩
  · rintro ⟨c, hc, hr⟩
    exact ⟨(a, c), hc, by simp [hr]⟩

theorem uses_input_exclusive_of {c : Leap.Statement.Call} {i : Leap.Statement.InputId}
    (h : receiverAccess c = .exclusive i) :
    (SessionDrop.input i, Leap.Statement.Use.exclusive) ∈ sessionUses c := by
  cases c <;> simp_all [sessionUses, receiverAccess]

theorem uses_input_shared_of {c : Leap.Statement.Call} {i : Leap.Statement.InputId}
    (h : receiverAccess c = .shared i) :
    (SessionDrop.input i, Leap.Statement.Use.shared) ∈ sessionUses c := by
  cases c <;> simp_all [sessionUses, receiverAccess]

/-- A well-behaved session caller respects the input discipline and the entry/return pairing the replay proofs use.

Route: by induction on `log` (`List.foldl`), `OpenPublic pre = (OpenCalls pre).map fun x => (x.1, receiverAccess x.2)`.
`sessionUses c` contains `(.input i, .exclusive)` iff `receiverAccess c = .exclusive i`, and `(.input i, .shared)` iff
`receiverAccess c = .shared i` (`cases c`). Then `Borrowing`'s lane clause and per-handle clause give
`DisjointLivePublic`'s entry clause, its drop clause gives the drop clause for `.input id`, and `ReturnPairing` is
`PublicWellBracketed` through the map. -/
theorem wellBehavedCaller_session {p : Nat} {log : List (Label sessionABI p)}
    (h : Leap.Statement.WellBehavedCaller sessionDiscipline log) :
    DisjointLivePublic log ∧ PublicWellBracketed log := by
  obtain ⟨⟨hbor1, hbor2⟩, ⟨hret1, hret2, hretUnw⟩, _⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, hret2, ?_⟩
  · intro pre l hpre c args hobs
    obtain ⟨hlane, huses⟩ := hbor1 pre l hpre c args hobs
    refine ⟨?_, ?_⟩
    · intro t' a' hmem
      obtain ⟨c', hc', -⟩ := mem_openPublic.1 hmem
      exact hlane ⟨l.activation.lane, t'⟩ c' hc' rfl
    · cases hra : receiverAccess c with
      | none => trivial
      | shared id =>
        change ∀ act', (act', ReceiverAccess.exclusive id) ∉ OpenPublic pre
        intro act' hmem
        obtain ⟨c', hc', hr⟩ := mem_openPublic.1 hmem
        obtain ⟨-, hall⟩ := huses (SessionDrop.input id) Leap.Statement.Use.shared
          (uses_input_shared_of hra)
        exact absurd (hall act' c' hc' Leap.Statement.Use.exclusive
          (uses_input_exclusive_of hr)).2 (by simp)
      | exclusive id =>
        change ∀ act', (act', ReceiverAccess.exclusive id) ∉ OpenPublic pre ∧
          (act', ReceiverAccess.shared id) ∉ OpenPublic pre
        intro act'
        constructor
        · intro hmem
          obtain ⟨c', hc', hr⟩ := mem_openPublic.1 hmem
          obtain ⟨-, hall⟩ := huses (SessionDrop.input id) Leap.Statement.Use.exclusive
            (uses_input_exclusive_of hra)
          exact absurd (hall act' c' hc' Leap.Statement.Use.exclusive
            (uses_input_exclusive_of hr)).1 (by simp)
        · intro hmem
          obtain ⟨c', hc', hr⟩ := mem_openPublic.1 hmem
          obtain ⟨-, hall⟩ := huses (SessionDrop.input id) Leap.Statement.Use.exclusive
            (uses_input_exclusive_of hra)
          exact absurd (hall act' c' hc' Leap.Statement.Use.shared
            (uses_input_shared_of hr)).1 (by simp)
  · intro pre l hpre id hobs act'
    obtain ⟨-, hall⟩ := hbor2 pre l hpre (SessionDrop.input id) hobs
    constructor
    · intro hmem
      obtain ⟨c', hc', hr⟩ := mem_openPublic.1 hmem
      exact hall act' c' hc' Leap.Statement.Use.exclusive (uses_input_exclusive_of hr)
    · intro hmem
      obtain ⟨c', hc', hr⟩ := mem_openPublic.1 hmem
      exact hall act' c' hc' Leap.Statement.Use.shared (uses_input_shared_of hr)
  · intro pre l hpre c args ret out hobs
    obtain ⟨hmem, hpair⟩ := hret1 pre l hpre c args ret out hobs
    exact ⟨mem_openPublic.2 ⟨c, hmem, rfl⟩, hpair⟩
  · intro pre l hpre c args hobs
    obtain ⟨hmem, hpair⟩ := hretUnw pre l hpre c args hobs
    exact ⟨mem_openPublic.2 ⟨c, hmem, rfl⟩, hpair⟩




theorem ConcurrentRuntime.disjoint (σ : ConcurrentRuntime) : DisjointLivePublic σ.log :=
  (wellBehavedCaller_session σ.caller).1

theorem ConcurrentRuntime.bracketed (σ : ConcurrentRuntime) : PublicWellBracketed σ.log :=
  (wellBehavedCaller_session σ.caller).2

/-- A one-label prefix `pre ++ [l]` of a singleton log forces `pre = []` and `l` to be that label. -/
private theorem prefix_singleton {p : Nat} {pre : List (Label sessionABI p)} {l x : Label sessionABI p}
    (h : pre ++ [l] <+: [x]) : pre = [] ∧ l = x := by
  have hlen : (pre ++ [l]).length ≤ ([x] : List (Label sessionABI p)).length := List.IsPrefix.length_le h
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have h2 : pre.length = 0 := by omega
  have h3 : pre = [] := List.eq_nil_of_length_eq_zero h2
  subst h3
  have hl : [l] = [x] := by simpa using h
  exact ⟨rfl, by simpa using hl⟩

/-- Returned `(call, ret)` pairs extracted from `log` in chronological `leaveABI` order. -/
def projectLeaveReturns {p : Nat} (log : List (Label sessionABI p)) :
    List ((c : Leap.Statement.Call) × Leap.Statement.CallReturn c) :=
  log.filterMap fun l =>
    match l.observation with
    | .leaveABI c _ ret _ => some ⟨c, ret⟩
    | _ => none

/-- A `RustPrefix` `pref` corresponds to the chronological `leaveABI` returns of `σ.log` when
each entry `pref[k]` records the call, return, pre/post host states, and boundary frame of the
`k`-th `leaveABI` in `σ.log`. -/
def ExecToConcurrent (b : Leap.Statement.BuildIdentity) (pref : RustPrefix) (σ : ConcurrentRuntime) : Prop :=
  b.kernel = Leap.Statement.extractedImage ∧
  pref.map (fun ev => (⟨ev.call, ev.ret⟩ : (c : Leap.Statement.Call) × Leap.Statement.CallReturn c)) =
    projectLeaveReturns σ.log ∧
  ∀ (k : Nat) (hk : k < pref.length),
    let ev := pref[k]'hk
    HostFrameBetween (endState (pref.take k)) ev.hostObs ev.pre ∧
    ∃ (owner : Activation σ.p) (prior inner later : List (Label sessionABI σ.p))
      (args : SessionArgs ev.call) (out : SessionWriteback ev.call args ev.ret),
      σ.log = prior ++ ⟨owner, .enterABI ev.call args⟩ ::
        (inner ++ ⟨owner, .leaveABI ev.call args ev.ret out⟩ :: later) ∧
      (projectLeaveReturns (prior ++ ⟨owner, .enterABI ev.call args⟩ :: inner)).length = k ∧
      RetainedFrame ev (sessionArmWitness ev.call args ev.ret out)

/-- Concurrent pinned execution predicate. -/
def ExecPinnedConcurrent (b : Leap.Statement.BuildIdentity) (pref : RustPrefix) : Prop :=
  ∃ σ : ConcurrentRuntime, ExecToConcurrent b pref σ

/-! ### Concurrent host lemmas and adequacy bridges (ready for wave 2b) -/

theorem OpenPublic_append {p : Nat} (xs ys : List (Label sessionABI p)) :
    OpenPublic (xs ++ ys) = ys.foldl openPublicStep (OpenPublic xs) := by
  simp [OpenPublic, List.foldl_append]

private theorem setKey_ne {α β : Type} [DecidableEq α] {f : α → β} {k x : α} {v : β}
    (h : x ≠ k) : setKey f k v x = f x := by
  simp [setKey, h]

private theorem sessionLeaveState_nextInputId_le {st st' : Leap.Statement.HostState} {c : Leap.Statement.Call}
    {args : SessionArgs c} {ret : Leap.Statement.CallReturn c} {out : SessionWriteback c args ret}
    (h : sessionLeaveState st c args ret out = some st') :
    st.nextInputId ≤ st'.nextInputId := by
  cases c with
  | newInput _ =>
    simp only [sessionLeaveState] at h
    split at h
    · cases h; exact Nat.le_succ _
    · cases h
  | inspect _ _ =>
    cases h; exact Nat.le_refl _
  | checkpoint iid =>
    rcases out with ⟨inp', rawRet⟩
    cases ret <;> cases rawRet <;> simp only [sessionLeaveState] at h
    · split at h <;> cases h; exact Nat.le_refl _
    · cases h
    · cases h
    · split at h <;> cases h; exact Nat.le_refl _
  | commitCheckpoint iid tid =>
    cases ret <;> simp only [sessionLeaveState] at h
    · split at h
      · split at h <;> cases h; exact Nat.le_refl _
      · cases h
    · cases h; exact Nat.le_refl _
  | rollbackCheckpoint iid tid =>
    cases ret <;> simp only [sessionLeaveState] at h
    · split at h
      · split at h <;> cases h; exact Nat.le_refl _
      · cases h
    · cases h; exact Nat.le_refl _
  | mkStrName _ _ _ | mkNumName _ _ _ | level _ _ | node _ _ | declare _ _ | flush _
  | whnfUnder _ _ _ _ | inferUnder _ _ _ _ | defEqUnder _ _ _ _ _ | viewOp _ _
  | releaseCheckingMemory _ | takeRelease _ =>
    cases h; exact Nat.le_refl _

private theorem sessionLeaveState_none_ge {st st' : Leap.Statement.HostState} {c : Leap.Statement.Call}
    {args : SessionArgs c} {ret : Leap.Statement.CallReturn c} {out : SessionWriteback c args ret}
    (h : sessionLeaveState st c args ret out = some st')
    (hge : ∀ id, st.nextInputId ≤ id → st.inputs id = none)
    (hacc : ∀ iid, receiverAccess c = .exclusive iid → iid < st.nextInputId) :
    ∀ id, st'.nextInputId ≤ id → st'.inputs id = none := by
  cases c with
  | newInput _ =>
    simp only [sessionLeaveState] at h
    split at h
    · cases h
      intro id hid
      dsimp only at hid ⊢
      rw [setKey_ne (Nat.ne_of_gt (Nat.lt_of_succ_le hid))]
      exact hge id (Nat.le_of_succ_le hid)
    · cases h
  | inspect _ _ =>
    cases h; exact hge
  | checkpoint iid =>
    have hlt : iid < st.nextInputId := hacc iid rfl
    rcases out with ⟨inp', rawRet⟩
    cases ret <;> cases rawRet <;> simp only [sessionLeaveState] at h
    · split at h
      · cases h; intro id hid; dsimp only at hid ⊢
        rw [setKey_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hid))]; exact hge id hid
      · cases h
    · cases h
    · cases h
    · split at h
      · cases h; intro id hid; dsimp only at hid ⊢
        rw [setKey_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hid))]; exact hge id hid
      · cases h
  | commitCheckpoint iid tid =>
    have hlt : iid < st.nextInputId := hacc iid rfl
    cases ret <;> simp only [sessionLeaveState] at h
    · split at h
      · split at h
        · cases h; intro id hid; dsimp only at hid ⊢
          rw [setKey_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hid))]; exact hge id hid
        · cases h
      · cases h
    · cases h; intro id hid; dsimp only at hid ⊢
      rw [setKey_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hid))]; exact hge id hid
  | rollbackCheckpoint iid tid =>
    have hlt : iid < st.nextInputId := hacc iid rfl
    cases ret <;> simp only [sessionLeaveState] at h
    · split at h
      · split at h
        · cases h; intro id hid; dsimp only at hid ⊢
          rw [setKey_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hid))]; exact hge id hid
        · cases h
      · cases h
    · cases h; intro id hid; dsimp only at hid ⊢
      rw [setKey_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hid))]; exact hge id hid
  | mkStrName iid _ _ | mkNumName iid _ _ | level iid _ | node iid _ | declare iid _ | flush iid
  | whnfUnder iid _ _ _ | inferUnder iid _ _ _ | defEqUnder iid _ _ _ _ | viewOp iid _
  | releaseCheckingMemory iid | takeRelease iid =>
    have hlt : iid < st.nextInputId := hacc iid rfl
    cases h; intro id hid; dsimp only at hid ⊢
    rw [setKey_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hid))]; exact hge id hid

private theorem sessionArgsAt_input_some {st : Leap.Statement.HostState} {c : Leap.Statement.Call} {args : SessionArgs c}
    {iid : Leap.Statement.InputId}
    (hargs : sessionArgsAt st c = some args)
    (hacc : receiverAccess c = .exclusive iid ∨ receiverAccess c = .shared iid) :
    (st.inputs iid).isSome := by
  cases c <;> simp only [receiverAccess, reduceCtorEq, or_self] at hacc
  all_goals rcases hacc with h | h <;> cases h
  all_goals simp only [sessionArgsAt] at hargs
  all_goals try (rw [hargs]; rfl)
  all_goals
    cases hget : st.inputs iid with
    | none => simp [hget] at hargs
    | some _ => rfl

private theorem sessionLeaveState_preserves_input {st st' : Leap.Statement.HostState} {c : Leap.Statement.Call}
    {args : SessionArgs c} {ret : Leap.Statement.CallReturn c} {out : SessionWriteback c args ret}
    {iid : Leap.Statement.InputId}
    (h : sessionLeaveState st c args ret out = some st')
    (hne : receiverAccess c ≠ .exclusive iid)
    (hlt : iid < st.nextInputId) :
    st'.inputs iid = st.inputs iid := by
  cases c with
  | newInput _ =>
    simp only [sessionLeaveState] at h
    split at h
    · cases h; dsimp only; exact setKey_ne (Nat.ne_of_lt hlt)
    · cases h
  | inspect _ _ =>
    cases h; rfl
  | checkpoint j =>
    have hji : iid ≠ j := fun heq => hne (by simp [receiverAccess, heq])
    rcases out with ⟨inp', rawRet⟩
    cases ret <;> cases rawRet <;> simp only [sessionLeaveState] at h
    · split at h <;> cases h; dsimp only; exact setKey_ne hji
    · cases h
    · cases h
    · split at h <;> cases h; dsimp only; exact setKey_ne hji
  | commitCheckpoint j tid =>
    have hji : iid ≠ j := fun heq => hne (by simp [receiverAccess, heq])
    cases ret <;> simp only [sessionLeaveState] at h
    · split at h
      · split at h <;> cases h; dsimp only; exact setKey_ne hji
      · cases h
    · cases h; dsimp only; exact setKey_ne hji
  | rollbackCheckpoint j tid =>
    have hji : iid ≠ j := fun heq => hne (by simp [receiverAccess, heq])
    cases ret <;> simp only [sessionLeaveState] at h
    · split at h
      · split at h <;> cases h; dsimp only; exact setKey_ne hji
      · cases h
    · cases h; dsimp only; exact setKey_ne hji
  | mkStrName j _ _ | mkNumName j _ _ | level j _ | node j _ | declare j _ | flush j
  | whnfUnder j _ _ _ | inferUnder j _ _ _ | defEqUnder j _ _ _ _ | viewOp j _
  | releaseCheckingMemory j | takeRelease j =>
    have hji : iid ≠ j := fun heq => hne (by simp [receiverAccess, heq])
    cases h; dsimp only; exact setKey_ne hji

private theorem sessionDropState_preserves_input {st st' : Leap.Statement.HostState} {d : SessionDrop}
    {iid : Leap.Statement.InputId} (h : sessionDropState st d = some st') (hne : d ≠ .input iid) :
    st'.inputs iid = st.inputs iid := by
  cases d with
  | input j =>
    cases h; dsimp only
    exact setKey_ne (fun heq => hne (congrArg SessionDrop.input heq.symm))
  | token _ =>
    cases h; rfl

theorem openPublic_mem_of_enter {p : Nat} {pre : List (Label sessionABI p)}
    {owner : Activation p} {c : Leap.Statement.Call} {args : SessionArgs c} :
    (owner, receiverAccess c) ∈ OpenPublic (pre ++ [⟨owner, .enterABI c args⟩]) := by
  rw [OpenPublic_append]
  simp [openPublicStep]

theorem openPublic_mem_preserved {p : Nat} {xs : List (Label sessionABI p)}
    {acc : List (Activation p × ReceiverAccess)} {owner : Activation p} {a : ReceiverAccess}
    (hmem : (owner, a) ∈ acc)
    (hno : ∀ l ∈ xs, l.activation = owner → l.isABI = false) :
    (owner, a) ∈ xs.foldl openPublicStep acc := by
  induction xs generalizing acc with
  | nil => exact hmem
  | cons l ls ih =>
    apply ih _ (fun l' hl' => hno l' (List.mem_cons_of_mem _ hl'))
    have hl : l.activation = owner → l.isABI = false := hno l (List.mem_cons_self ..)
    cases hobs : l.observation with
    | enterABI c args =>
      simp only [openPublicStep, hobs]
      exact List.mem_cons_of_mem _ hmem
    | leaveABI c args ret out =>
      simp only [openPublicStep, hobs, List.mem_filter, decide_eq_true_eq]
      refine ⟨hmem, fun heq => ?_⟩
      have hfalse := hl heq.symm
      simp [Label.isABI, hobs] at hfalse
    | leaveUnwoundABI c args =>
      simp only [openPublicStep, hobs, List.mem_filter, decide_eq_true_eq]
      refine ⟨hmem, fun heq => ?_⟩
      have hfalse := hl heq.symm
      simp [Label.isABI, hobs] at hfalse
    | _ =>
      simp only [openPublicStep, hobs]
      exact hmem

theorem activationReplay_nextTicket_le {A p} {code : CodeTable A}
    {s t : Activations code p} {ls : List (Label A p)}
    (h : ActivationReplay s ls t) : s.nextTicket ≤ t.nextTicket := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hstep _ ih => exact Nat.le_trans hstep.current.monotone ih

theorem activationReplay_split {A p} {code : CodeTable A}
    {s u : Activations code p} {xs ys : List (Label A p)}
    (h : ActivationReplay s (xs ++ ys) u) :
    ∃ t, ActivationReplay s xs t ∧ ActivationReplay t ys u := by
  induction xs generalizing s with
  | nil => exact ⟨s, .nil _, h⟩
  | cons l ls ih =>
    cases h with
    | cons hstep htail =>
      obtain ⟨t, h1, h2⟩ := ih htail
      exact ⟨t, .cons hstep h1, h2⟩

theorem no_enter_same_owner_after {A p} {code : CodeTable A}
    {s u : Activations code p} {prior rest : List (Label A p)}
    {owner : Activation p} {c : A.Call} {args : A.Args c}
    (h : ActivationReplay s (prior ++ ⟨owner, .enterABI c args⟩ :: rest) u) :
    ∀ l ∈ rest, ∀ c' args', l ≠ ⟨owner, .enterABI c' args'⟩ := by
  obtain ⟨t₁, _, htail⟩ := activationReplay_split h
  cases htail with
  | @cons _ _ tMid _ _ hEnter hRest =>
    have hcur := hEnter.current
    simp only [Label.bracket] at hcur
    have hfresh : owner.ticket.serial = t₁.nextTicket ∧ tMid.nextTicket = t₁.nextTicket + 1 := by
      generalize t₁.stack owner.lane = stk₁ at hcur
      generalize tMid.stack owner.lane = stk₂ at hcur
      generalize hn : tMid.nextTicket = n₂ at hcur
      cases hcur with
      | enter hf => exact ⟨hf, rfl⟩
    intro l hl c' args' heq
    subst heq
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hl
    obtain ⟨t₂, hPre, hTail₂⟩ := activationReplay_split hRest
    cases hTail₂ with
    | @cons _ _ tMid₂ _ _ hEnter₂ _ =>
      have hcur₂ := hEnter₂.current
      simp only [Label.bracket] at hcur₂
      have hfresh₂ : owner.ticket.serial = t₂.nextTicket := by
        generalize t₂.stack owner.lane = stk₁ at hcur₂
        generalize tMid₂.stack owner.lane = stk₂ at hcur₂
        generalize tMid₂.nextTicket = n₂ at hcur₂
        cases hcur₂ with
        | enter hf => exact hf
      have hle := activationReplay_nextTicket_le hPre
      omega

/-- Between a public call's entry and its return, its activation logs no other public entry or return. -/
theorem inner_no_owner_abi {p : Nat} {code : CodeTable sessionABI} {s u : Activations code p}
    {log : List (Label sessionABI p)} (hbr : PublicWellBracketed log) (hreplay : ActivationReplay s log u)
    {owner : Activation p} {prior inner later : List (Label sessionABI p)}
    {c : Leap.Statement.Call} {args : SessionArgs c} {ret : Leap.Statement.CallReturn c} {out : SessionWriteback c args ret}
    (hlog : log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later)) :
    ∀ l' ∈ inner, l'.activation = owner → l'.isABI = false := by
  have hLeavePref :
      (prior ++ ⟨owner, .enterABI c args⟩ :: inner) ++ [⟨owner, .leaveABI c args ret out⟩] <+: log := by
    rw [hlog]; refine ⟨later, ?_⟩; simp [List.append_assoc]
  obtain ⟨_, prior', inner', heq, hno'⟩ := hbr.1 _ _ hLeavePref c args ret out rfl
  have hact := hlog ▸ hreplay
  by_cases hlen : prior'.length ≤ prior.length
  · intro l' hl' hown
    have hmem : l' ∈ inner' := by
      have hdrop := congrArg (List.drop (prior'.length + 1)) heq
      have h1 : (prior' ++ ⟨owner, .enterABI c args⟩ :: inner').drop (prior'.length + 1) = inner' := by
        rw [show prior' ++ ⟨owner, .enterABI c args⟩ :: inner' =
          (prior' ++ [⟨owner, .enterABI c args⟩]) ++ inner' by simp,
          List.drop_append_of_le_length (by simp)]
        simp
      rw [h1] at hdrop
      rw [← hdrop]
      have h2 : inner = (prior ++ ⟨owner, .enterABI c args⟩ :: inner).drop (prior.length + 1) := by
        rw [show prior ++ ⟨owner, .enterABI c args⟩ :: inner =
          (prior ++ [⟨owner, .enterABI c args⟩]) ++ inner by simp,
          List.drop_append_of_le_length (by simp)]
        simp
      have hsub : List.drop (prior.length + 1) (prior ++ ⟨owner, .enterABI c args⟩ :: inner) <:+
          List.drop (prior'.length + 1) (prior ++ ⟨owner, .enterABI c args⟩ :: inner) := by
        have : prior.length + 1 = (prior'.length + 1) + (prior.length - prior'.length) := by omega
        rw [this, ← List.drop_drop]
        exact List.drop_suffix ..
      rw [h2] at hl'
      exact hsub.subset hl'
    exact hno' l' hmem hown
  · exfalso
    have hgt : prior.length < prior'.length := Nat.lt_of_not_ge hlen
    have hidx : (prior ++ ⟨owner, .enterABI c args⟩ :: inner)[prior'.length]? =
        some ⟨owner, .enterABI c args⟩ := by
      rw [heq, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hmemIn : ⟨owner, .enterABI c args⟩ ∈ inner := by
      rw [List.getElem?_append_right (by omega)] at hidx
      cases hd : prior'.length - prior.length with
      | zero => omega
      | succ k =>
        rw [hd, List.getElem?_cons_succ] at hidx
        exact List.mem_of_getElem? hidx
    exact no_enter_same_owner_after hact ⟨owner, .enterABI c args⟩
      (List.mem_append_left _ hmemIn) c args rfl

/-- While a call holds input `iid`, the only exclusive holder of `iid` among the open public calls is that call. -/
theorem openPublic_no_exclusive_while_held {p : Nat} {code : CodeTable sessionABI} {s u : Activations code p}
    {log : List (Label sessionABI p)} (hbr : PublicWellBracketed log) (hdisj : DisjointLivePublic log)
    (hreplay : ActivationReplay s log u)
    {owner : Activation p} {prior inner later : List (Label sessionABI p)}
    {c : Leap.Statement.Call} {args : SessionArgs c} {ret : Leap.Statement.CallReturn c} {out : SessionWriteback c args ret}
    {iid : Leap.Statement.InputId}
    (hlog : log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    (hacc : receiverAccess c = .exclusive iid ∨ receiverAccess c = .shared iid) :
    ∀ innerPre, innerPre <+: inner →
      ∀ act', (act', .exclusive iid) ∈ OpenPublic (prior ++ ⟨owner, .enterABI c args⟩ :: innerPre) →
        act' = owner := by
  have hnoInner := inner_no_owner_abi hbr hreplay hlog
  intro innerPre
  induction innerPre using List.reverseRecOn with
  | nil =>
    intro hpref act' hmem
    rcases hpref with ⟨innerRest, rfl⟩
    have hEnterPref : prior ++ [⟨owner, .enterABI c args⟩] <+: log := by
      rw [hlog]
      refine ⟨innerRest ++ ⟨owner, .leaveABI c args ret out⟩ :: later, ?_⟩
      simp [List.append_assoc]
    have hdisjEnter := hdisj.1 prior ⟨owner, .enterABI c args⟩ hEnterPref c args rfl
    have hmem' : (act', .exclusive iid) ∈
        (owner, receiverAccess c) :: OpenPublic prior := by
      simpa [OpenPublic, List.foldl_append, openPublicStep] using hmem
    rcases List.mem_cons.mp hmem' with heq | hprior
    · exact congrArg Prod.fst heq
    · rcases hacc with he | hs
      · rw [he] at hdisjEnter
        exact False.elim ((hdisjEnter.2 act').1 hprior)
      · rw [hs] at hdisjEnter
        exact False.elim (hdisjEnter.2 act' hprior)
  | append_singleton xs l ih =>
    intro hpref act' hmem
    rcases hpref with ⟨innerRest, hinnerEq⟩
    have hxsPref : xs <+: inner := ⟨l :: innerRest, by simpa [List.append_assoc] using hinnerEq⟩
    have hPrefL : (prior ++ ⟨owner, .enterABI c args⟩ :: xs) ++ [l] <+: log := by
      rw [hlog, ← hinnerEq]
      refine ⟨innerRest ++ ⟨owner, .leaveABI c args ret out⟩ :: later, ?_⟩
      simp [List.append_assoc]
    have hxsNo : ∀ l' ∈ xs, l'.activation = owner → l'.isABI = false :=
      fun l' hl' => hnoInner l' (hxsPref.subset hl')
    have hOwnerIn : (owner, receiverAccess c) ∈ OpenPublic (prior ++ ⟨owner, .enterABI c args⟩ :: xs) := by
      rw [show prior ++ ⟨owner, .enterABI c args⟩ :: xs =
        (prior ++ [⟨owner, .enterABI c args⟩]) ++ xs by simp [List.append_assoc]]
      rw [OpenPublic_append]
      exact openPublic_mem_preserved openPublic_mem_of_enter hxsNo
    rw [show prior ++ ⟨owner, .enterABI c args⟩ :: (xs ++ [l]) =
      (prior ++ ⟨owner, .enterABI c args⟩ :: xs) ++ [l] by simp [List.append_assoc],
      OpenPublic_append] at hmem
    simp only [List.foldl_cons, List.foldl_nil] at hmem
    cases hobs : l.observation with
    | enterABI c' args' =>
      simp only [openPublicStep, hobs, List.mem_cons] at hmem
      rcases hmem with heq | hprev
      · have hacc' : receiverAccess c' = .exclusive iid := (congrArg Prod.snd heq).symm
        have hd := hdisj.1 _ l hPrefL c' args' hobs
        rw [hacc'] at hd
        rcases hacc with he | hs
        · rw [he] at hOwnerIn
          exact False.elim ((hd.2 owner).1 hOwnerIn)
        · rw [hs] at hOwnerIn
          exact False.elim ((hd.2 owner).2 hOwnerIn)
      · exact ih hxsPref act' hprev
    | leaveABI c' args' ret' out' =>
      simp only [openPublicStep, hobs, List.mem_filter] at hmem
      exact ih hxsPref act' hmem.1
    | leaveUnwoundABI c' args' =>
      simp only [openPublicStep, hobs, List.mem_filter] at hmem
      exact ih hxsPref act' hmem.1
    | _ =>
      simp only [openPublicStep, hobs] at hmem
      exact ih hxsPref act' hmem

private theorem boundaryReplay_nextInputId_le {p : Nat} {code : CodeTable sessionABI}
    {atom : AtomicExecution p} {history ls : List (Label sessionABI p)}
    {s t : Resources code p}
    (h : BoundaryReplay (sessionPublicOps p) atom history s ls t) :
    s.public.nextInputId ≤ t.public.nextInputId := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons _ _ l _ _ _ head _ ih =>
    have hpub := head.publicEffect
    cases hobs : l.observation with
    | enterABI c args =>
      simp only [PublicStep, sessionPublicOps, hobs] at hpub
      rcases hpub with ⟨_, _, hif⟩
      split at hif
      · rw [← Option.some.inj hif] at ih; exact ih
      · cases hif
    | leaveABI c args ret out =>
      simp only [PublicStep, sessionPublicOps, hobs] at hpub
      exact Nat.le_trans (sessionLeaveState_nextInputId_le hpub) ih
    | dropPublic d =>
      simp only [PublicStep, sessionPublicOps, hobs] at hpub
      cases d with
      | input _ => rw [← Option.some.inj hpub] at ih; exact ih
      | token _ => rw [← Option.some.inj hpub] at ih; exact ih
    | _ =>
      simp only [PublicStep, hobs] at hpub
      rw [hpub] at ih; exact ih

private theorem boundaryReplay_open_input_lt {σ : ConcurrentRuntime}
    {pre : List (Label sessionABI σ.p)} {s : Resources σ.code σ.p}
    (hpref : pre <+: σ.log)
    (hrep : BoundaryReplay (sessionPublicOps σ.p) σ.atom [] σ.base pre s) :
    (∀ id, s.public.nextInputId ≤ id → s.public.inputs id = none) ∧
    (∀ act iid, (act, .exclusive iid) ∈ OpenPublic pre → iid < s.public.nextInputId) := by
  induction pre using List.reverseRecOn generalizing s with
  | nil =>
    cases hrep
    refine ⟨?_, by simp [OpenPublic]⟩
    rw [σ.start.public]
    intro id _; rfl
  | append_singleton xs l ih =>
    obtain ⟨mid, hxs, hl⟩ := hrep.split
    cases hl with
    | cons hstep hnil =>
      cases hnil
      have hxsPref : xs <+: σ.log := List.IsPrefix.trans ⟨[l], rfl⟩ hpref
      obtain ⟨hge, hopen⟩ := ih hxsPref hxs
      have hpub := hstep.publicEffect
      cases hobs : l.observation with
      | enterABI c args =>
        simp only [PublicStep, sessionPublicOps, hobs] at hpub
        rcases hpub with ⟨_, _, hif⟩
        split at hif
        · rename_i hargs
          have hEq := Option.some.inj hif
          rw [← hEq]
          refine ⟨hge, ?_⟩
          intro act iid hmem
          rw [OpenPublic_append] at hmem
          simp only [List.foldl_cons, List.foldl_nil, openPublicStep, hobs, List.mem_cons] at hmem
          rcases hmem with heq | hprev
          · have hacc : receiverAccess c = .exclusive iid := (congrArg Prod.snd heq).symm
            have hsome := sessionArgsAt_input_some hargs (Or.inl hacc)
            by_contra hnot
            have hnone := hge iid (Nat.le_of_not_lt hnot)
            simp [hnone] at hsome
          · exact hopen act iid hprev
        · cases hif
      | leaveABI c args ret out =>
        simp only [PublicStep, sessionPublicOps, hobs] at hpub
        have hle := sessionLeaveState_nextInputId_le hpub
        have hbr := σ.bracketed.1 xs l hpref c args ret out hobs
        have haccLt : ∀ iid, receiverAccess c = .exclusive iid → iid < mid.public.nextInputId := by
          intro iid he
          have hmem := hbr.1
          rw [he] at hmem
          exact hopen l.activation iid hmem
        refine ⟨sessionLeaveState_none_ge hpub hge haccLt, ?_⟩
        intro act iid hmem
        rw [OpenPublic_append] at hmem
        simp only [List.foldl_cons, List.foldl_nil, openPublicStep, hobs, List.mem_filter] at hmem
        exact Nat.lt_of_lt_of_le (hopen act iid hmem.1) hle
      | dropPublic d =>
        simp only [PublicStep, sessionPublicOps, hobs] at hpub
        cases d with
        | input j =>
          have hEq := Option.some.inj hpub
          rw [← hEq]
          refine ⟨?_, ?_⟩
          · intro id hid
            dsimp only at hid ⊢
            by_cases hji : id = j
            · simp [setKey, hji]
            · rw [setKey_ne hji]; exact hge id hid
          · intro act iid hmem
            rw [OpenPublic_append] at hmem
            simp only [List.foldl_cons, List.foldl_nil, openPublicStep, hobs] at hmem
            exact hopen act iid hmem
        | token _ =>
          have hEq := Option.some.inj hpub
          rw [← hEq]
          refine ⟨hge, ?_⟩
          intro act iid hmem
          rw [OpenPublic_append] at hmem
          simp only [List.foldl_cons, List.foldl_nil, openPublicStep, hobs] at hmem
          exact hopen act iid hmem
      | leaveUnwoundABI _ _ =>
        simp only [PublicStep, hobs] at hpub
        rw [hpub]
        refine ⟨hge, ?_⟩
        intro act iid hmem
        rw [OpenPublic_append] at hmem
        simp only [List.foldl_cons, List.foldl_nil, openPublicStep, hobs, List.mem_filter] at hmem
        exact hopen act iid hmem.1
      | _ =>
        simp only [PublicStep, hobs] at hpub
        rw [hpub]
        refine ⟨hge, ?_⟩
        intro act iid hmem
        rw [OpenPublic_append] at hmem
        simp only [List.foldl_cons, List.foldl_nil, openPublicStep, hobs] at hmem
        exact hopen act iid hmem

private theorem boundaryReplay_public_det {p : Nat} {code : CodeTable sessionABI}
    {atom : AtomicExecution p} {hist ls : List (Label sessionABI p)}
    {a₁ a₂ b₁ b₂ : Resources code p}
    (ha : a₁.public = a₂.public)
    (hr₁ : BoundaryReplay (sessionPublicOps p) atom hist a₁ ls b₁)
    (hr₂ : BoundaryReplay (sessionPublicOps p) atom hist a₂ ls b₂) :
    b₁.public = b₂.public := by
  induction hr₁ generalizing a₂ b₂ with
  | nil => cases hr₂; exact ha
  | @cons history s l m₁ ls f₁ hs₁ _ ih =>
    cases hr₂ with
    | @cons _ _ _ m₂ _ _ hs₂ ht₂ =>
      have hm : m₁.public = m₂.public := by
        have hp₁ := hs₁.publicEffect
        have hp₂ := hs₂.publicEffect
        cases hobs : l.observation with
        | enterABI c args =>
          simp only [PublicStep, sessionPublicOps, hobs] at hp₁ hp₂
          rcases hp₁ with ⟨_, _, h1⟩; rcases hp₂ with ⟨_, _, h2⟩
          rw [ha] at h1
          split at h1
          · rename_i hcond
            simp [hcond] at h2
            exact (Option.some.inj h1).symm.trans h2.2
          · cases h1
        | leaveABI c args ret out =>
          simp only [PublicStep, sessionPublicOps, hobs] at hp₁ hp₂
          rw [ha] at hp₁
          exact Option.some.inj (hp₁.symm.trans hp₂)
        | dropPublic d =>
          simp only [PublicStep, sessionPublicOps, hobs] at hp₁ hp₂
          rw [ha] at hp₁
          exact Option.some.inj (hp₁.symm.trans hp₂)
        | _ =>
          simp only [PublicStep, hobs] at hp₁ hp₂
          exact hp₁.trans (ha.trans hp₂.symm)
      exact ih hm ht₂

private theorem input_preserved_during_span {σ : ConcurrentRuntime}
    {owner : Activation σ.p} {prior inner later : List (Label sessionABI σ.p)}
    {c : Leap.Statement.Call} {args : SessionArgs c} {ret : Leap.Statement.CallReturn c} {out : SessionWriteback c args ret}
    {iid : Leap.Statement.InputId}
    (hlog : σ.log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    (hacc : receiverAccess c = .exclusive iid ∨ receiverAccess c = .shared iid) :
    ∀ s₁ s₂,
      BoundaryReplay (sessionPublicOps σ.p) σ.atom [] σ.base prior s₁ →
      BoundaryReplay (sessionPublicOps σ.p) σ.atom
        (prior ++ [⟨owner, .enterABI c args⟩]) s₁ inner s₂ →
      s₂.public.inputs iid = s₁.public.inputs iid := by
  have hnoInner := inner_no_owner_abi σ.bracketed σ.replay.activations hlog
  have hnoExcl := openPublic_no_exclusive_while_held σ.bracketed σ.disjoint σ.replay.activations hlog hacc
  intro s₁ s₂ hprior hinner
  obtain ⟨sBefore, sAfter, hRepBefore, hEnterStep, _⟩ := (hlog ▸ σ.replay).stepAt
  have hEnterPub := hEnterStep.publicEffect
  simp only [PublicStep, sessionPublicOps] at hEnterPub
  rcases hEnterPub with ⟨_, _, hif⟩
  split at hif
  swap
  · cases hif
  rename_i hargs
  have hpubEq : s₁.public = sBefore.public :=
    boundaryReplay_public_det rfl hprior hRepBefore
  have hsome : (s₁.public.inputs iid).isSome := by
    rw [hpubEq]
    exact sessionArgsAt_input_some hargs hacc
  have hpriorPref : prior <+: σ.log := by
    rw [hlog]; exact ⟨_, rfl⟩
  obtain ⟨hge₁, _⟩ := boundaryReplay_open_input_lt hpriorPref hprior
  have hiidLt : iid < s₁.public.nextInputId := by
    by_contra hnot
    have hnone := hge₁ iid (Nat.le_of_not_lt hnot)
    simp [hnone] at hsome
  suffices hstep : ∀ (preIn rem : List (Label sessionABI σ.p)) (m : Resources σ.code σ.p),
      inner = preIn ++ rem →
      iid < m.public.nextInputId →
      BoundaryReplay (sessionPublicOps σ.p) σ.atom
        (prior ++ [⟨owner, .enterABI c args⟩] ++ preIn) m rem s₂ →
      s₂.public.inputs iid = m.public.inputs iid by
    exact hstep [] inner s₁ rfl hiidLt (by simpa using hinner)
  intro preIn rem
  induction rem generalizing preIn with
  | nil =>
    intro m _ _ hrem
    cases hrem; rfl
  | cons l ls ih =>
    intro m hEq hlt hrem
    cases hrem with
    | @cons _ _ _ mid _ _ hl htail =>
      have hpreInPref : preIn <+: inner := ⟨l :: ls, hEq.symm⟩
      have hPrefL : (prior ++ ⟨owner, .enterABI c args⟩ :: preIn) ++ [l] <+: σ.log := by
        rw [hlog, hEq]
        refine ⟨ls ++ ⟨owner, .leaveABI c args ret out⟩ :: later, ?_⟩
        simp [List.append_assoc]
      have hpreNo : ∀ l' ∈ preIn, l'.activation = owner → l'.isABI = false :=
        fun l' hl' => hnoInner l' (hEq ▸ List.mem_append_left _ hl')
      have hOwnerIn : (owner, receiverAccess c) ∈ OpenPublic (prior ++ ⟨owner, .enterABI c args⟩ :: preIn) := by
        rw [show prior ++ ⟨owner, .enterABI c args⟩ :: preIn =
          (prior ++ [⟨owner, .enterABI c args⟩]) ++ preIn by simp [List.append_assoc],
          OpenPublic_append]
        exact openPublic_mem_preserved openPublic_mem_of_enter hpreNo
      have hpub := hl.publicEffect
      have hmidLt : iid < mid.public.nextInputId :=
        Nat.lt_of_lt_of_le hlt (boundaryReplay_nextInputId_le (.cons hl (.nil _ _)))
      have hmidEq : mid.public.inputs iid = m.public.inputs iid := by
        cases hobs : l.observation with
        | enterABI c' args' =>
          simp only [PublicStep, sessionPublicOps, hobs] at hpub
          rcases hpub with ⟨_, _, h1⟩
          split at h1
          · rw [← Option.some.inj h1]
          · cases h1
        | leaveABI c' args' ret' out' =>
          simp only [PublicStep, sessionPublicOps, hobs] at hpub
          have hbr := σ.bracketed.1 _ l hPrefL c' args' ret' out' hobs
          have hne : receiverAccess c' ≠ .exclusive iid := by
            intro heq
            have hmem := hbr.1
            rw [heq] at hmem
            have hactEq : l.activation = owner := hnoExcl preIn hpreInPref l.activation hmem
            have hfalse := hnoInner l (hEq ▸ List.mem_append_right _ (List.mem_cons_self ..)) hactEq
            simp [Label.isABI, hobs] at hfalse
          exact sessionLeaveState_preserves_input hpub hne hlt
        | dropPublic d =>
          simp only [PublicStep, sessionPublicOps, hobs] at hpub
          have hne : d ≠ .input iid := by
            intro heq
            subst heq
            have hd := σ.disjoint.2 _ l hPrefL iid hobs owner
            rcases hacc with he | hs
            · rw [he] at hOwnerIn; exact hd.1 hOwnerIn
            · rw [hs] at hOwnerIn; exact hd.2 hOwnerIn
          exact sessionDropState_preserves_input hpub hne
        | _ =>
          simp only [PublicStep, hobs] at hpub
          rw [hpub]
      rw [ih (preIn ++ [l]) mid (by simp [hEq, List.append_assoc]) hmidLt (by simpa [List.append_assoc] using htail)]
      exact hmidEq

theorem DisjointLivePublic.exclusive_input_preserved {σ : ConcurrentRuntime}
    {owner : Activation σ.p} {prior inner later : List (Label sessionABI σ.p)}
    {c : Leap.Statement.Call} {args : SessionArgs c} {ret : Leap.Statement.CallReturn c} {out : SessionWriteback c args ret}
    {iid : Leap.Statement.InputId}
    (hlog : σ.log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    (hacc : receiverAccess c = .exclusive iid) :
    ∀ s₁ s₂,
      BoundaryReplay (sessionPublicOps σ.p) σ.atom [] σ.base prior s₁ →
      BoundaryReplay (sessionPublicOps σ.p) σ.atom
        (prior ++ [⟨owner, .enterABI c args⟩]) s₁ inner s₂ →
      s₂.public.inputs iid = s₁.public.inputs iid :=
  input_preserved_during_span hlog (Or.inl hacc)

theorem DisjointLivePublic.shared_input_preserved {σ : ConcurrentRuntime}
    {owner : Activation σ.p} {prior inner later : List (Label sessionABI σ.p)}
    {c : Leap.Statement.Call} {args : SessionArgs c} {ret : Leap.Statement.CallReturn c} {out : SessionWriteback c args ret}
    {iid : Leap.Statement.InputId}
    (hlog : σ.log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    (hacc : receiverAccess c = .shared iid) :
    ∀ s₁ s₂,
      BoundaryReplay (sessionPublicOps σ.p) σ.atom [] σ.base prior s₁ →
      BoundaryReplay (sessionPublicOps σ.p) σ.atom
        (prior ++ [⟨owner, .enterABI c args⟩]) s₁ inner s₂ →
      s₂.public.inputs iid = s₁.public.inputs iid :=
  input_preserved_during_span hlog (Or.inr hacc)

/-- Every returning call at index `k < pref.length` of an `ExecToConcurrent` runtime satisfies
its pre-state host frame, `RetainedFrame`, and `BodyEq` on the cursor replayed in `σ.log`. -/
theorem ExecToConcurrent.to_bodyEq {b : Leap.Statement.BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (h : ExecToConcurrent b pref σ) {k : Nat} (hk : k < pref.length) :
    ∃ (w : ArmWitness (pref[k]'hk).call) (q : Cursor signature),
      HostFrameBetween (endState (pref.take k)) (pref[k]'hk).hostObs (pref[k]'hk).pre ∧
      RetainedFrame (pref[k]'hk) w ∧ BodyEq (pref[k]'hk) w q := by
  obtain ⟨_, _, hstep⟩ := h
  obtain ⟨hframe, owner, prior, inner, later, args, out, hlog, _, hret⟩ := hstep k hk
  exact ⟨sessionArmWitness (pref[k]'hk).call args (pref[k]'hk).ret out,
    cursorFor owner inner, hframe, hret,
    sessionEntry_replay_bodyEq (pref[k]'hk) args out (σ.pinned.abi _ _) (hlog ▸ σ.replay)
      σ.start.act⟩

/-! ### Serial execution embedding and `NonVacuous` replay helpers -/

/-- A process log is serial when no other public invocation is open at any `enterABI`. -/
def SerialLog {p : Nat} (log : List (Label sessionABI p)) : Prop :=
  ∀ pre l, pre ++ [l] <+: log →
    ∀ c args, l.observation = .enterABI c args → OpenPublic pre = []

/-- Serial pinned runtime execution: a `ConcurrentRuntime` whose
process log has no overlapping public spans. -/
def ExecToSerial (b : Leap.Statement.BuildIdentity) (pref : RustPrefix) (σ : ConcurrentRuntime) : Prop :=
  ExecToConcurrent b pref σ ∧ SerialLog σ.log

/-- Serial `ExecToSerial` embeds directly into `ExecToConcurrent`. -/
theorem ExecToSerial.toConcurrent {b : Leap.Statement.BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (h : ExecToSerial b pref σ) : ExecToConcurrent b pref σ :=
  h.1

/-- Empty serial execution exists for any pinned build (`b.kernel = extractedImage`), starting from
initial `Resources` with empty log, empty `OpenPublic`, and `HostState.empty`.
Proof idea: construct `σ` with `log = []`, `now = base`, `BoundaryReplay.nil`, `initPub = rfl`;
`DisjointLivePublic`, `PublicWellBracketed`, and `SerialLog` hold vacuously. -/
theorem ExecToSerial.nil {b : Leap.Statement.BuildIdentity} (hb : b.kernel = Leap.Statement.extractedImage) :
    ∃ σ : ConcurrentRuntime,
      ExecToSerial b [] σ ∧ OpenPublic σ.log = [] ∧ σ.now.public = Leap.Statement.HostState.empty := by
  let code : CodeTable sessionABI := fun e =>
    match e with
    | .abi c args => sessionEntryCode c args
    | .site k a => siteEntryCode k a
    | .thread start => threadEntryCode start
    | .stagedDrop path => stagedDropEntryCode path
  let atom : AtomicExecution 0 :=
    { event := fun _ => none, initial := fun _ => none, source := fun _ => .initial,
      modificationBefore := fun _ _ _ => False }
  let r : Resources code 0 :=
    { «public» := Leap.Statement.HostState.empty, cells := CellState.empty 0,
      stack := fun _ => [], nextTicket := 0 }
  have hnil : ∀ {α : Type} (pre : List α) (l : α), ¬ (pre ++ [l] <+: []) := by
    intro α pre l h
    have := h.length_le
    simp at this
  let σ : ConcurrentRuntime :=
    { p := 0, code := code, atom := atom, base := r, now := r, log := [],
      replay := .nil _ _,
      start := ⟨rfl, rfl, HeapAtStart.empty, rfl, rfl, rfl, rfl, FileState.empty_fresh⟩,
      pinned := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩,
      caller := ⟨⟨fun pre l h => absurd h (hnil pre l), fun pre l h => absurd h (hnil pre l)⟩,
        ⟨fun pre l h => absurd h (hnil pre l), fun pre l h => absurd h (hnil pre l),
          fun pre l h => absurd h (hnil pre l)⟩,
        fun pre l post h => by simp at h⟩ }
  exact ⟨σ, ⟨⟨hb, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩,
    fun pre l h => absurd h (hnil pre l)⟩, rfl, rfl⟩

end Leap.EndStatement
