import Layered.Stateful.DagTypes
import LeapRefinement.Statement.MultiProcessHost
import LeapRefinement.Host.ProcessStart
import LeapRefinement.Host.SessionProgram
import LeapRefinement.Host.Concurrent

/-!
# The concurrent host for the multi-process call surface (`Layered.Stateful.DagHost`)

The M6 calls as an ABI of the common process log: their entry arguments, returned writebacks and entry code, the
public handle-table operations, Rust's aliasing discipline at the public boundary, the concurrent runtime of one
process, and the execution predicate `ExecToConcurrentM6` that ties a list of call events to its log.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Host Leap.Host.Occurrence

attribute [local instance] Classical.propDecidable

/-! ### Receiver and pool access framing -/

/-- The handles an M6 call resolves at entry depend only on its receiver's input, plus the non-input handles. -/
theorem receiverAccessM6_argsAt (st : Leap.Statement.MultiProcess.HostState) (c : Leap.Statement.MultiProcess.Call) (args : Leap.Statement.MultiProcess.Args c) :
    Leap.Statement.MultiProcess.argsAt st c args ↔
      Leap.Statement.MultiProcess.argsAt { st with inputs := fun j =>
        match Leap.Statement.MultiProcess.receiverAccess c with
        | .none => none
        | .shared i | .exclusive i => if j = i then st.inputs i else none } c args := by
  cases c with
  | session sc => cases sc <;> simp [Leap.Statement.MultiProcess.argsAt, Leap.Statement.MultiProcess.sessionArgsAt, Leap.Statement.MultiProcess.receiverAccess, receiverAccess]
  | _ => simp [Leap.Statement.MultiProcess.argsAt, Leap.Statement.MultiProcess.receiverAccess]

/-- The handles an M6 call resolves at entry depend on `st.pools` only at `poolAccessM6 c`. -/
theorem poolAccessM6_argsAt (st : Leap.Statement.MultiProcess.HostState) (c : Leap.Statement.MultiProcess.Call) (args : Leap.Statement.MultiProcess.Args c) :
    Leap.Statement.MultiProcess.argsAt st c args ↔
      Leap.Statement.MultiProcess.argsAt { st with pools := fun j =>
        match Leap.Statement.MultiProcess.poolAccess c with
        | .none => none
        | .shared pid | .exclusive pid => if j = pid then st.pools pid else none } c args := by
  cases c with
  | session sc => cases sc <;> simp [Leap.Statement.MultiProcess.argsAt, Leap.Statement.MultiProcess.sessionArgsAt]
  | _ => simp [Leap.Statement.MultiProcess.argsAt, Leap.Statement.MultiProcess.poolAccess]

/-! ### Pool-handle lifetime & `BoundaryReplay` lookup survival -/

private theorem m6SessionLeaveState_pools {st post : Leap.Statement.MultiProcess.HostState} {c : Leap.Statement.Call} {args : SessionArgs c}
    {ret : Leap.Statement.CallReturn c} {out : SessionWriteback c args ret}
    (h : Leap.Statement.MultiProcess.sessionLeaveState st c args ret out = some post) :
    post.pools = st.pools ∧ post.nextPoolId = st.nextPoolId := by
  cases c with
  | newInput _ =>
    simp only [Leap.Statement.MultiProcess.sessionLeaveState] at h
    split at h <;> cases h; exact ⟨rfl, rfl⟩
  | inspect _ _ =>
    simp only [Leap.Statement.MultiProcess.sessionLeaveState, Option.some.injEq] at h; cases h; exact ⟨rfl, rfl⟩
  | checkpoint _ =>
    cases ret <;> rcases out with ⟨inp', raw⟩ <;> cases raw <;>
      simp only [Leap.Statement.MultiProcess.sessionLeaveState] at h <;> try cases h
    all_goals (split at h <;> cases h; exact ⟨rfl, rfl⟩)
  | commitCheckpoint _ _ | rollbackCheckpoint _ _ | mkStrName _ _ _ | mkNumName _ _ _ | level _ _ | node _ _
  | declare _ _ | flush _ | whnfUnder _ _ _ _ | inferUnder _ _ _ _ | defEqUnder _ _ _ _ _
  | viewOp _ _ | releaseCheckingMemory _ | takeRelease _ =>
    simp only [Leap.Statement.MultiProcess.sessionLeaveState, Option.some.injEq] at h; cases h; exact ⟨rfl, rfl⟩

private theorem loadLeaveState_pools {st post : Leap.Statement.MultiProcess.HostState}
    {ret : core.result.Result Leap.Statement.InputId Leap.Statement.MultiProcess.IoError} {raw : core.result.Result parse.Input Leap.Statement.MultiProcess.IoError}
    (h : Leap.Statement.MultiProcess.loadLeaveState st ret raw = some post) :
    post.pools = st.pools ∧ post.nextPoolId = st.nextPoolId := by
  cases ret <;> cases raw <;> simp only [Leap.Statement.MultiProcess.loadLeaveState] at h <;> try cases h
  all_goals (split at h <;> cases h; exact ⟨rfl, rfl⟩)

/-- Every `m6LeaveState` transition advances `nextPoolId` monotonically, preserves `pools` below
`nextPoolId` except at the `pid` moved by `bindCheckers`, and keeps all live pool IDs below
`nextPoolId`. -/
theorem m6LeaveState_pool_props {st post : Leap.Statement.MultiProcess.HostState} {c : Leap.Statement.MultiProcess.Call} {args : Leap.Statement.MultiProcess.Args c}
    {ret : Leap.Statement.MultiProcess.CallReturn c} {out : Leap.Statement.MultiProcess.Writeback c args ret}
    (h : Leap.Statement.MultiProcess.leaveState st c args ret out = some post) :
    st.nextPoolId ≤ post.nextPoolId ∧
    ((∀ pid ch, st.pools pid = some ch → pid < st.nextPoolId) →
      ∀ pid ch, post.pools pid = some ch → pid < post.nextPoolId) ∧
    (∀ pid, pid < st.nextPoolId → (∀ iid, c ≠ .bindCheckers iid pid) →
      post.pools pid = st.pools pid) := by
  cases c with
  | session sc =>
    obtain ⟨hp, hn⟩ := m6SessionLeaveState_pools h
    exact ⟨hn ▸ Nat.le_refl _, fun hlt pid ch hch => hn ▸ hlt pid ch (hp ▸ hch),
      fun _ _ _ => congrFun hp _⟩
  | newRoot _ | thaw _ _ =>
    simp only [Leap.Statement.MultiProcess.leaveState] at h; split at h <;> cases h
    exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩
  | nameNativeModule _ _ _ | registerUnexposedDefs _ _ _ | enterRootView _ _ _ _ _ _ _ | rollbackModuleArtifact _ _ =>
    simp only [Leap.Statement.MultiProcess.leaveState, Option.some.injEq] at h; cases h
    exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩
  | beginModuleArtifact _ _ =>
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp only [Leap.Statement.MultiProcess.leaveState] at h <;> try cases h
    all_goals (split at h <;> cases h; exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩)
  | commitModuleArtifact _ _ _ _ =>
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp only [Leap.Statement.MultiProcess.leaveState] at h <;> try cases h
    all_goals (split at h <;> cases h; exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩)
  | importModuleArtifact _ _ _ _ =>
    rcases out with ⟨inp', raw⟩
    cases ret <;> cases raw <;> simp only [Leap.Statement.MultiProcess.leaveState] at h <;> try cases h
    all_goals (split at h <;> cases h; exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩)
  | writeBootstrap _ _ _ _ =>
    cases ret <;> cases out <;> simp only [Leap.Statement.MultiProcess.leaveState] at h <;> try cases h
    · exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩
    · split at h <;> cases h; exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩
  | loadBootstrapMapped _ _ _ _ | loadBootstrapMappedRoot _ _ _ _ =>
    obtain ⟨hp, hn⟩ := loadLeaveState_pools h
    exact ⟨hn ▸ Nat.le_refl _, fun hlt pid ch hch => hn ▸ hlt pid ch (hp ▸ hch),
      fun _ _ _ => congrFun hp _⟩
  | freeze _ =>
    cases ret <;> cases out <;> simp only [Leap.Statement.MultiProcess.leaveState] at h <;> try cases h
    all_goals (split at h <;> cases h; exact ⟨Nat.le_refl _, fun hlt => hlt, fun _ _ _ => rfl⟩)
  | checkerPool _ | cloneCheckers _ =>
    simp only [Leap.Statement.MultiProcess.leaveState] at h; split at h <;> cases h
    refine ⟨Nat.le_succ _, fun hlt pid ch hch => ?_, fun pid hlt _ => ?_⟩
    · simp only [Leap.Statement.MultiProcess.HostState.allocPool, Leap.Statement.MultiProcess.setFn] at hch ⊢
      by_cases heq : pid = st.nextPoolId
      · subst heq; exact Nat.lt_succ_self _
      · simp only [heq, ↓reduceIte] at hch
        exact Nat.lt_succ_of_lt (hlt pid ch hch)
    · have hne : pid ≠ st.nextPoolId := Nat.ne_of_lt hlt
      simp only [Leap.Statement.MultiProcess.HostState.allocPool, Leap.Statement.MultiProcess.setFn, hne, ↓reduceIte]
  | bindCheckers iid pid0 =>
    cases ret
    simp only [Leap.Statement.MultiProcess.leaveState, Option.some.injEq] at h; cases h
    refine ⟨Nat.le_refl _, fun hlt pid ch hch => ?_, fun pid _ hne => ?_⟩
    · simp only [Leap.Statement.MultiProcess.HostState.dropPool, Leap.Statement.MultiProcess.HostState.updateInput, Leap.Statement.MultiProcess.setFn] at hch
      by_cases heq : pid = pid0
      · simp only [heq, ↓reduceIte] at hch; cases hch
      · simp only [heq, ↓reduceIte] at hch; exact hlt pid ch hch
    · have hne' : pid ≠ pid0 := fun heq => hne iid (heq ▸ rfl)
      simp only [Leap.Statement.MultiProcess.HostState.dropPool, Leap.Statement.MultiProcess.HostState.updateInput, Leap.Statement.MultiProcess.setFn, hne', ↓reduceIte]

/-- Along any `BoundaryStep` of `m6PublicOps`, `nextPoolId` is monotonic and all live pool IDs stay
strictly below `nextPoolId`. -/
theorem boundaryStep_pools_lt_nextPoolId {code : CodeTable Leap.Statement.MultiProcess.abi} {p : Nat}
    {atom : AtomicExecution p} {history : List (Label Leap.Statement.MultiProcess.abi p)}
    {s t : Resources code p} {l : Label Leap.Statement.MultiProcess.abi p}
    (step : BoundaryStep (Leap.Statement.MultiProcess.publicOps p) atom history s l t) :
    s.public.nextPoolId ≤ t.public.nextPoolId ∧
    ((∀ pid ch, s.public.pools pid = some ch → pid < s.public.nextPoolId) →
      ∀ pid ch, t.public.pools pid = some ch → pid < t.public.nextPoolId) := by
  have hp := step.publicEffect
  unfold PublicStep at hp
  cases hobs : l.observation with
  | enterABI c args =>
    rw [hobs] at hp
    obtain ⟨_, _, he⟩ := hp
    simp only [Leap.Statement.MultiProcess.publicOps] at he
    split at he
    · rw [← Option.some.inj he]; exact ⟨Nat.le_refl _, fun hlt => hlt⟩
    · cases he
  | leaveABI c args ret out =>
    rw [hobs] at hp
    have hprops := m6LeaveState_pool_props hp
    exact ⟨hprops.1, hprops.2.1⟩
  | dropPublic d =>
    rw [hobs] at hp
    simp only [Leap.Statement.MultiProcess.publicOps] at hp
    cases d with
    | pool pid0 =>
      simp only at hp
      split at hp
      · rw [← Option.some.inj hp]
        refine ⟨Nat.le_refl _, fun hlt pid ch hch => ?_⟩
        simp only [Leap.Statement.MultiProcess.HostState.dropPool, Leap.Statement.MultiProcess.setFn] at hch
        by_cases heq : pid = pid0
        · simp only [heq, ↓reduceIte] at hch; cases hch
        · simp only [heq, ↓reduceIte] at hch; exact hlt pid ch hch
      · cases hp
    | input _ | token _ | modToken _ | frozen _ =>
      rw [← Option.some.inj hp]; exact ⟨Nat.le_refl _, fun hlt => hlt⟩
  | _ =>
    rw [hobs] at hp; rw [hp]
    exact ⟨Nat.le_refl _, fun hlt => hlt⟩

/-- Along any `BoundaryReplay` segment, `nextPoolId` is monotonic and live pool IDs stay `< nextPoolId`. -/
theorem boundaryReplay_pools_lt_nextPoolId {code : CodeTable Leap.Statement.MultiProcess.abi} {p : Nat}
    {atom : AtomicExecution p} {history steps : List (Label Leap.Statement.MultiProcess.abi p)} {s t : Resources code p}
    (run : BoundaryReplay (Leap.Statement.MultiProcess.publicOps p) atom history s steps t) :
    s.public.nextPoolId ≤ t.public.nextPoolId ∧
    ((∀ pid ch, s.public.pools pid = some ch → pid < s.public.nextPoolId) →
      ∀ pid ch, t.public.pools pid = some ch → pid < t.public.nextPoolId) := by
  induction run with
  | nil => exact ⟨Nat.le_refl _, fun hlt => hlt⟩
  | cons head _ ih =>
    have h1 := boundaryStep_pools_lt_nextPoolId head
    exact ⟨Nat.le_trans h1.1 ih.1, fun hlt => ih.2 (h1.2 hlt)⟩

/-- From `ProcessStart base HostStateM6.empty`, every reachable `BoundaryReplay` state has every live
pool ID strictly below `nextPoolId`. -/
theorem boundaryReplay_start_pools_lt_nextPoolId {code : CodeTable Leap.Statement.MultiProcess.abi} {p : Nat}
    {atom : AtomicExecution p} {base r : Resources code p} {steps : List (Label Leap.Statement.MultiProcess.abi p)}
    (hstart : ProcessStart base Leap.Statement.MultiProcess.HostState.empty)
    (run : BoundaryReplay (Leap.Statement.MultiProcess.publicOps p) atom ([] : List _) base steps r) :
    ∀ pid ch, r.public.pools pid = some ch → pid < r.public.nextPoolId := by
  refine (boundaryReplay_pools_lt_nextPoolId run).2 fun pid ch hch => ?_
  rw [hstart.public] at hch; cases hch

private theorem openPublicPool_foldl_mem {p : Nat}
    (init : List (Activation p × Leap.Statement.MultiProcess.PoolAccess)) (seg : List (Label Leap.Statement.MultiProcess.abi p))
    (act : Activation p) (pa : Leap.Statement.MultiProcess.PoolAccess)
    (hinit : (act, pa) ∈ init)
    (hseg : ∀ l' ∈ seg, l'.activation = act → l'.isABI = false) :
    (act, pa) ∈ seg.foldl Leap.Statement.MultiProcess.openPublicPoolStep init := by
  induction seg generalizing init with
  | nil => exact hinit
  | cons l rest ih =>
    apply ih
    · simp only [Leap.Statement.MultiProcess.openPublicPoolStep]
      cases hobs : l.observation with
      | enterABI c args => exact List.mem_cons_of_mem _ hinit
      | leaveABI c args ret out =>
        have hne : act ≠ l.activation := by
          intro heq
          have hf := hseg l (List.mem_cons_self) heq.symm
          rw [Label.isABI, hobs] at hf; cases hf
        exact List.mem_filter.mpr ⟨hinit, decide_eq_true hne⟩
      | leaveUnwoundABI c args =>
        have hne : act ≠ l.activation := by
          intro heq
          have hf := hseg l (List.mem_cons_self) heq.symm
          rw [Label.isABI, hobs] at hf; cases hf
        exact List.mem_filter.mpr ⟨hinit, decide_eq_true hne⟩
      | _ => exact hinit
    · intro l' hl' hact
      exact hseg l' (List.mem_cons_of_mem _ hl') hact

/-- After `⟨act, .enterABI c args⟩`, `(act, poolAccessM6 c)` remains in `OpenPublicPoolM6` across any
suffix `seg` containing no ABI label of `act`. -/
theorem openPublicPool_mem_after_enter {p : Nat}
    (prior seg : List (Label Leap.Statement.MultiProcess.abi p)) (act : Activation p) (c : Leap.Statement.MultiProcess.Call) (args : Leap.Statement.MultiProcess.Args c)
    (hseg : ∀ l' ∈ seg, l'.activation = act → l'.isABI = false) :
    (act, Leap.Statement.MultiProcess.poolAccess c) ∈ Leap.Statement.MultiProcess.OpenPublicPool (prior ++ ⟨act, .enterABI c args⟩ :: seg) := by
  simp only [Leap.Statement.MultiProcess.OpenPublicPool, List.foldl_append, List.foldl_cons, Leap.Statement.MultiProcess.openPublicPoolStep]
  exact openPublicPool_foldl_mem _ seg act (Leap.Statement.MultiProcess.poolAccess c) List.mem_cons_self hseg

/-- Pool-lookup survival along `BoundaryReplay` directly from `σ.replay`, `σ.start`, `σ.disjoint`,
and `σ.bracketed` (independently of `ExecToConcurrentM6`'s `RetainedFrameM6` conjunct): for any
bracketed `cloneCheckers pid` or `bindCheckers iid pid` span whose entry resolves `pools pid = some ch`,
the exact same `pools pid = some ch` (and `pid < nextPoolId`) holds at the pre-leave state. -/
theorem concurrentRuntimeM6_pool_lookup_survives (σ : Leap.Statement.MultiProcess.ConcurrentRuntime)
    {owner : Activation σ.p} {c : Leap.Statement.MultiProcess.Call} {args : Leap.Statement.MultiProcess.Args c} {ret : Leap.Statement.MultiProcess.CallReturn c}
    {out : Leap.Statement.MultiProcess.Writeback c args ret}
    {prior inner later : List (Label Leap.Statement.MultiProcess.abi σ.p)}
    (hlog : σ.log = prior ++ ⟨owner, .enterABI c args⟩ ::
      (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    (hinner : ∀ l' ∈ inner, l'.activation = owner → l'.isABI = false)
    {rEnter rLeave : Resources σ.code σ.p}
    (hFront : BoundaryReplay (Leap.Statement.MultiProcess.publicOps σ.p) σ.atom ([] : List _) σ.base prior rEnter)
    (hMid : BoundaryReplay (Leap.Statement.MultiProcess.publicOps σ.p) σ.atom (prior ++ [⟨owner, .enterABI c args⟩])
      rEnter inner rLeave)
    {pid : Leap.Statement.MultiProcess.PoolId} {ch : parse.checkers.Checkers}
    (hacc : Leap.Statement.MultiProcess.poolAccess c = .shared pid ∨ Leap.Statement.MultiProcess.poolAccess c = .exclusive pid)
    (hlookup : rEnter.public.pools pid = some ch) :
    rLeave.public.pools pid = some ch ∧ pid < rLeave.public.nextPoolId := by
  have hltEnter : pid < rEnter.public.nextPoolId :=
    boundaryReplay_start_pools_lt_nextPoolId σ.start hFront pid ch hlookup
  -- Walk `hMid` maintaining `pid < s.public.nextPoolId` and `s.public.pools pid = some ch`.
  suffices hwalk : ∀ (hist v : List (Label Leap.Statement.MultiProcess.abi σ.p)) (rCur : Resources σ.code σ.p),
      BoundaryReplay (Leap.Statement.MultiProcess.publicOps σ.p) σ.atom hist rCur v rLeave →
      ∀ u, hist = prior ++ ⟨owner, .enterABI c args⟩ :: u →
      inner = u ++ v →
      rCur.public.pools pid = some ch →
      pid < rCur.public.nextPoolId →
      rLeave.public.pools pid = some ch ∧ pid < rLeave.public.nextPoolId by
    exact hwalk _ inner rEnter (by simpa using hMid) ([] : List _) rfl rfl hlookup hltEnter
  intro hist v rCur hrem
  clear hMid
  induction hrem with
  | nil => intro u _ _ hcur hltCur; exact ⟨hcur, hltCur⟩
  | @cons hist r0 l r1 rest _ step _ ih =>
    intro u hhist hsplit hcur hltCur
    -- Here `hist = prior ++ ⟨owner, .enterABI c args⟩ :: u`, `inner = u ++ l :: rest`.
    have hprefL : hist ++ [l] <+: σ.log := by
      refine ⟨rest ++ ⟨owner, .leaveABI c args ret out⟩ :: later, ?_⟩
      simp [hlog, hhist, hsplit, List.append_assoc]
    have hownerOpen : (owner, Leap.Statement.MultiProcess.poolAccess c) ∈ Leap.Statement.MultiProcess.OpenPublicPool hist := by
      rw [hhist]
      apply openPublicPool_mem_after_enter prior u owner c args
      intro l' hl' hact
      exact hinner l' (hsplit ▸ List.mem_append_left _ hl') hact
    have hstepNext := (boundaryStep_pools_lt_nextPoolId step).1
    have hlt1 : pid < r1.public.nextPoolId := Nat.lt_of_lt_of_le hltCur hstepNext
    have hpres : r1.public.pools pid = some ch := by
      have hp := step.publicEffect
      unfold PublicStep at hp
      cases hobs : l.observation with
      | enterABI c' args' =>
        rw [hobs] at hp; obtain ⟨_, _, he⟩ := hp
        simp only [Leap.Statement.MultiProcess.publicOps] at he
        split at he
        · rw [← Option.some.inj he]; exact hcur
        · cases he
      | dropPublic d =>
        rw [hobs] at hp; simp only [Leap.Statement.MultiProcess.publicOps] at hp
        cases d with
        | pool pid' =>
          by_cases heq : pid' = pid
          · subst heq
            have hdisj := σ.disjoint.2.2 hist l hprefL pid' hobs owner
            rcases hacc with hs | he
            · rw [hs] at hownerOpen; exact absurd hownerOpen hdisj.2
            · rw [he] at hownerOpen; exact absurd hownerOpen hdisj.1
          · simp only at hp
            split at hp
            · rw [← Option.some.inj hp]
              simp only [Leap.Statement.MultiProcess.HostState.dropPool, Leap.Statement.MultiProcess.setFn, Ne.symm heq, ↓reduceIte]
              exact hcur
            · cases hp
        | input _ | token _ | modToken _ | frozen _ =>
          rw [← Option.some.inj hp]; exact hcur
      | leaveABI c' args' ret' out' =>
        rw [hobs] at hp
        have hprops := m6LeaveState_pool_props hp
        by_cases hbind : ∃ iid', c' = .bindCheckers iid' pid
        · exfalso
          obtain ⟨iid', rfl⟩ := hbind
          have hneOwner : l.activation ≠ owner := by
            intro heq
            have hf := hinner l (hsplit ▸ List.mem_append_right _ List.mem_cons_self) heq
            rw [Label.isABI, hobs] at hf; cases hf
          obtain ⟨_, prior', inner', hhistEq, hinner'⟩ := σ.bracketed.1 hist l hprefL _ args' ret' out' hobs
          rw [hhist] at hhistEq
          -- Compare the position of `l`'s `enterABI` in `hist = prior ++ ⟨owner, .enterABI c args⟩ :: u`.
          rcases List.append_eq_append_iff.mp hhistEq with ⟨mid, hprior'Eq, hmid⟩ | ⟨mid, hpriorEq, hmid⟩
          · -- `prior' = prior ++ mid` and `⟨owner, .enterABI c args⟩ :: u = mid ++ ⟨l.activation, ...⟩ :: inner'`
            cases mid with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hmid
              exact absurd (congrArg Label.activation hmid.1.symm) hneOwner
            | cons x mid' =>
              simp only [List.cons_append, List.cons.injEq] at hmid
              obtain ⟨rfl, huSplit⟩ := hmid
              have hownerOpenAtAct : (owner, Leap.Statement.MultiProcess.poolAccess c) ∈ Leap.Statement.MultiProcess.OpenPublicPool prior' := by
                rw [hprior'Eq]
                exact openPublicPool_mem_after_enter prior mid' owner c args
                  fun l'' hl'' hact'' => hinner l''
                    (hsplit ▸ List.mem_append_left _ (huSplit ▸ List.mem_append_left _ hl'')) hact''
              have hprefAct : prior' ++ [⟨l.activation, .enterABI (.bindCheckers iid' pid) args'⟩] <+: σ.log := by
                refine ⟨inner' ++ l :: (rest ++ ⟨owner, .leaveABI c args ret out⟩ :: later), ?_⟩
                have h1 : hist ++ l :: (rest ++ ⟨owner, .leaveABI c args ret out⟩ :: later) = σ.log := by
                  simp [hlog, hhist, hsplit, List.append_assoc]
                rw [← h1, hhist, hhistEq]; simp [List.append_assoc]
              have hdisjAct := (σ.disjoint.1 prior' ⟨l.activation, .enterABI (.bindCheckers iid' pid) args'⟩
                hprefAct (.bindCheckers iid' pid) args' rfl).2.2
              simp only [Leap.Statement.MultiProcess.poolAccess] at hdisjAct
              rcases hacc with hs | he
              · rw [hs] at hownerOpenAtAct; exact (hdisjAct owner).2 hownerOpenAtAct
              · rw [he] at hownerOpenAtAct; exact (hdisjAct owner).1 hownerOpenAtAct
          · -- `prior = prior' ++ mid` and `⟨l.activation, ...⟩ :: inner' = mid ++ ⟨owner, .enterABI c args⟩ :: u`
            cases mid with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hmid
              exact absurd (congrArg Label.activation hmid.1) hneOwner
            | cons x mid' =>
              simp only [List.cons_append, List.cons.injEq] at hmid
              obtain ⟨rfl, hinner'Eq⟩ := hmid
              have hactOpenAtOwner : (l.activation, .exclusive pid) ∈ Leap.Statement.MultiProcess.OpenPublicPool prior := by
                rw [hpriorEq]
                exact openPublicPool_mem_after_enter prior' mid' l.activation (.bindCheckers iid' pid) args'
                  fun l'' hl'' hact'' => hinner' l'' (hinner'Eq ▸ List.mem_append_left _ hl'') hact''
              have hprefOwner : prior ++ [⟨owner, .enterABI c args⟩] <+: σ.log := by
                refine ⟨inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later, ?_⟩
                simp [hlog, List.append_assoc]
              have hdisjOwner := (σ.disjoint.1 prior ⟨owner, .enterABI c args⟩ hprefOwner c args rfl).2.2
              rcases hacc with hs | he
              · rw [hs] at hdisjOwner; exact hdisjOwner l.activation hactOpenAtOwner
              · rw [he] at hdisjOwner; exact (hdisjOwner l.activation).1 hactOpenAtOwner
        · rw [hprops.2.2 pid hltCur fun iid' heq => hbind ⟨iid', heq⟩, hcur]
      | _ =>
        rw [hobs] at hp; rw [hp]; exact hcur
    have hsplit' : inner = (u ++ [l]) ++ rest := by simpa [List.append_assoc] using hsplit
    exact ih (u ++ [l]) (by simp [hhist, List.append_assoc]) hsplit' hpres hlt1

end Layered.Stateful
