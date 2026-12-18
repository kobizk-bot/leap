module

public import LeapRefinement.EndStatement.ToSimple
public import LeapRefinement.Host.WellBehaved
public import LeapRefinement.Host.RunDraws
public import LeapRefinement.Host.Twin.Program
public import LeapRefinement.Host.Twin.Ops
public import LeapRefinement.Host.SameHistories

/-! (B), the public-state rows: a fine run's public state seen by the simple host. A call's leave updates the simple
view as `simpleLeaveState` does, and the caller's drops between two leaves are simple-host drops. -/

@[expose] public section

namespace Leap.EndStatement

open Leap.Statement

/-- A session call's resolved arguments as the simple host's (the two types have the same cases). -/
def SessionArgs.toSimple : (c : Call) → SessionArgs c → SimpleArgs c := by
  intro c a
  cases c <;> exact a

/-- A session call's writeback as the simple host's. -/
def SessionWriteback.toSimple : (c : Call) → (a : SessionArgs c) → (ret : CallReturn c) →
    SessionWriteback c a ret → SimpleWriteback c (SessionArgs.toSimple c a) ret := by
  intro c a ret w
  cases c <;> exact w

/-- Obligation 5: a leave that the fine model accepts updates the simple view as the simple host's leave does. -/
theorem sessionLeaveState_toSimple {st st' : HostState} {c : Call} {a : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c a ret} (h : sessionLeaveState st c a ret out = some st') :
    simpleLeaveState st.toSimple c (SessionArgs.toSimple c a) ret (SessionWriteback.toSimple c a ret out) =
      some st'.toSimple := by
  cases c with
  | newInput _ =>
    simp only [sessionLeaveState] at h
    split at h
    · cases Option.some.inj h; rename_i hEq
      simp only [simpleLeaveState, SessionWriteback.toSimple,
        HostState.toSimple, SimpleState.allocInput, hEq, ↓reduceIte]
      rfl
    · cases h
  | inspect _ _ =>
    cases Option.some.inj h; rfl
  | checkpoint _ =>
    simp only [sessionLeaveState] at h
    rcases ret with tid | e₁ <;> rcases out with ⟨inp', cp | e₂⟩
    · simp only at h
      split at h
      · cases Option.some.inj h; rename_i hEq
        simp only [simpleLeaveState, SessionWriteback.toSimple,
          HostState.toSimple, SimpleState.updateInput, SimpleState.allocToken, hEq, ↓reduceIte]
        rfl
      · cases h
    · cases h
    · cases h
    · simp only at h
      split at h
      · cases Option.some.inj h; rename_i hEq
        simp only [simpleLeaveState, SessionWriteback.toSimple,
          HostState.toSimple, SimpleState.updateInput, hEq, ↓reduceIte]
        rfl
      · cases h
  | commitCheckpoint _ _ =>
    simp only [sessionLeaveState] at h
    rcases ret with ⟨⟩ | e
    · simp only at h
      split at h
      · split at h
        · cases Option.some.inj h; rfl
        · cases h
      · cases h
    · cases Option.some.inj h; rfl
  | rollbackCheckpoint _ _ =>
    simp only [sessionLeaveState] at h
    rcases ret with ⟨⟩ | e
    · simp only at h
      split at h
      · split at h
        · cases Option.some.inj h; rfl
        · cases h
      · cases h
    · cases Option.some.inj h; rfl
  | _ =>
    cases Option.some.inj h; rfl

/-- The caller's drop keeps the simple view's counters and removes handles only. -/
theorem sessionDropState_afterDrops {st st' : HostState} {d : SessionDrop} (h : sessionDropState st d = some st') :
    SimpleState.AfterDrops st.toSimple st'.toSimple := by
  cases d with
  | input iid =>
    cases Option.some.inj h.symm
    refine ⟨rfl, rfl, fun i inp hi => ?_, fun t cp ht => ht⟩
    simp only [HostState.toSimple, setKey] at hi ⊢
    split at hi
    · cases hi
    · exact hi
  | token tid =>
    cases Option.some.inj h.symm
    refine ⟨rfl, rfl, fun i inp hi => hi, fun t cp ht => ?_⟩
    simp only [HostState.toSimple, setKey] at ht ⊢
    split at ht
    · cases ht
    · exact ht

theorem SimpleState.AfterDrops.refl (st : SimpleState) : SimpleState.AfterDrops st st :=
  ⟨rfl, rfl, fun _ _ h => h, fun _ _ h => h⟩

theorem SimpleState.AfterDrops.trans {a b c : SimpleState} (hab : SimpleState.AfterDrops a b)
    (hbc : SimpleState.AfterDrops b c) : SimpleState.AfterDrops a c :=
  ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, fun i inp h => hab.2.2.1 i inp (hbc.2.2.1 i inp h),
    fun t cp h => hab.2.2.2 t cp (hbc.2.2.2 t cp h)⟩


/-! ### Positions of a run's calls -/

variable {b : BuildIdentity} {H : Host sessionABI}

open Aeneas Aeneas.Std Leap.Host Leap.Host.Occurrence

/-- The label at position `j` is a `leaveABI`. -/
def isLeave {p : Nat} : Option (Label sessionABI p) → Bool
  | some ⟨_, .leaveABI ..⟩ => true
  | _ => false

/-- Position in `r.log` of the `k`-th `leaveABI` label (the one `r.transcript[k]` projects). -/
def Run.leavePos (r : Run b H) (k : Nat) : Nat :=
  ((List.range r.log.length).filter fun j => isLeave r.log[j]?).getD k 0

/-- The position of the matching `enterABI` of the call that leaves at `j`: the last enter of the same activation
before `j`. -/
def Run.enterPos (r : Run b H) (j : Nat) : Nat :=
  ((List.range j).filter fun e =>
    match r.log[e]?, r.log[j]? with
    | some l, some l' =>
      match l.observation, l'.observation with
      | .enterABI .., .leaveABI .. => decide (l.activation = l'.activation)
      | _, _ => false
    | _, _ => false).getLastD 0

/-- The successful draws of the public call that leaves at position `j`: the `returned` draw events at positions
strictly between its enter and its leave whose draw call runs on the call's own lane, with answer `some o`, in log
order, each paired with the call's target input. Failed draws (`none`) are skipped, and only labels of the finite
log are read. A call without a target input contributes nothing (it reaches no draw site). -/
def Run.callDraws (r : Run b H) (j : Nat) : Draws :=
  match r.log[j]? with
  | some ⟨owner, .leaveABI c _ _ _⟩ =>
    match Call.targetInput c with
    | some iid =>
      ((r.log.take j).drop (r.enterPos j + 1)).filterMap fun l =>
        match l.drawEvent with
        | some (.returned rec) =>
            if rec.call.lane = owner.lane then rec.answer.map fun o => (iid, (⟨o.toBitVec⟩ : U64)) else none
        | _ => none
    | none => []
  | _ => []

/-- The draws of the calls that returned before the `k`-th, newest first, consed as `ReplyOK.drawSome` conses. Open
calls contribute nothing. -/
def Run.drawsBefore (r : Run b H) : Nat → Draws
  | 0 => []
  | k + 1 => (r.callDraws (r.leavePos k)).reverse ++ r.drawsBefore k


/-- A label that is not a leave changes the public state only by a caller drop. -/
theorem Run.step_afterDrops (r : Run b H) {j : Nat} (hj : j < r.log.length) (hnl : isLeave r.log[j]? = false) :
    SimpleState.AfterDrops (r.states j).public.toSimple (r.states (j + 1)).public.toSimple := by
  have hpub := (r.step j hj).publicEffect
  have hget : r.log[j]? = some r.log[j] := List.getElem?_eq_getElem hj
  rw [hget] at hnl
  unfold PublicStep at hpub
  generalize hl : r.log[j] = l at hpub hnl
  obtain ⟨act, obs⟩ := l
  cases obs with
  | enterABI c a =>
    obtain ⟨lim, -, he⟩ := hpub
    simp only [sessionPublicOps] at he
    split at he
    · rw [← Option.some.inj he]
      exact SimpleState.AfterDrops.refl _
    · cases he
  | leaveABI c a ret out => simp [isLeave] at hnl
  | dropPublic d => exact sessionDropState_afterDrops hpub
  | _ =>
    dsimp only at hpub
    rw [hpub]
    exact SimpleState.AfterDrops.refl _

/-- Over a stretch of labels with no leave, the public state changes only by caller drops. -/
theorem Run.afterDrops_of_noLeave (r : Run b H) {i : Nat} :
    ∀ n, i + n ≤ r.log.length → (∀ j, i ≤ j → j < i + n → isLeave r.log[j]? = false) →
      SimpleState.AfterDrops (r.states i).public.toSimple (r.states (i + n)).public.toSimple := by
  intro n
  induction n with
  | zero => intro _ _; exact SimpleState.AfterDrops.refl _
  | succ n ih =>
    intro hle hnl
    have h1 := ih (by omega) (fun j h1 h2 => hnl j h1 (by omega))
    have h2 := r.step_afterDrops (j := i + n) (by omega) (hnl _ (by omega) (by omega))
    exact SimpleState.AfterDrops.trans h1 h2


/-! ### The leave positions -/

/-- The positions of a run's leaves, in order. -/
def Run.leaves (r : Run b H) : List Nat :=
  (List.range r.log.length).filter fun j => isLeave r.log[j]?

theorem Run.leavePos_eq (r : Run b H) (k : Nat) : r.leavePos k = r.leaves.getD k 0 := rfl

theorem Run.leaves_sorted (r : Run b H) : r.leaves.Pairwise (· < ·) :=
  (List.pairwise_lt_range (n := r.log.length)).filter _

theorem Run.mem_leaves (r : Run b H) {j : Nat} : j ∈ r.leaves ↔ j < r.log.length ∧ isLeave r.log[j]? = true := by
  simp [Run.leaves]

/-- In a strictly increasing list, the order of values is the order of indices. -/
theorem idx_lt_of_lt {l : List Nat} (hs : l.Pairwise (· < ·)) {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (h : l[i] < l[j]) : i < j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact h1
  · subst h1; omega
  · have := List.pairwise_iff_getElem.mp hs j i hj hi h1
    omega

/-- A position before the `k`-th leave, and after the `(k-1)`-th, is no leave. -/
theorem Run.leaves_between (r : Run b H) {k : Nat} (hk : k < r.leaves.length) {j : Nat}
    (hj : j < r.leaves[k]) (hlo : ∀ hk' : k - 1 < r.leaves.length, 0 < k → r.leaves[k - 1] < j) :
    isLeave r.log[j]? = false := by
  by_contra hne
  have hlv : isLeave r.log[j]? = true := by simpa using hne
  have hlen : j < r.log.length := by
    have := (r.mem_leaves.mp (List.getElem_mem hk)).1
    omega
  obtain ⟨m, hm, hmj⟩ := List.getElem_of_mem (r.mem_leaves.mpr ⟨hlen, hlv⟩)
  have hmk : m < k := idx_lt_of_lt r.leaves_sorted hm hk (by rw [hmj]; exact hj)
  cases k with
  | zero => omega
  | succ k =>
    have hlt := hlo (by omega) (by omega)
    have := idx_lt_of_lt r.leaves_sorted (i := k) (j := m) (by omega) hm (by simpa [hmj] using hlt)
    omega


/-- A log's returned calls are as many as its leave labels. -/
theorem projectLeaveReturns_length {p : Nat} (log : List (Label sessionABI p)) :
    (projectLeaveReturns log).length = ((List.range log.length).filter fun j => isLeave log[j]?).length := by
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
    have hcongr : ((List.range l.length).filter fun j => isLeave (l ++ [x])[j]?) =
        ((List.range l.length).filter fun j => isLeave l[j]?) := by
      apply List.filter_congr
      intro j hj
      rw [List.getElem?_append_left (List.mem_range.mp hj)]
    rw [hcongr, List.length_append, ← ih]
    unfold projectLeaveReturns
    rw [List.filterMap_append, List.length_append]
    congr 1
    obtain ⟨act, obs⟩ := x
    simp only [List.filter_cons, List.filter_nil, List.getElem?_concat_length]
    cases obs <;> rfl

theorem Run.transcript_length (r : Run b H) : r.transcript.length = r.leaves.length := by
  unfold Run.transcript Run.leaves
  rw [List.length_map, projectLeaveReturns_length]

/-- Between two leaves only caller drops change the public state. -/
theorem Run.afterDrops (r : Run b H) {k : Nat} (hk : k < r.transcript.length) :
    SimpleState.AfterDrops (r.states (if k = 0 then 0 else r.leavePos (k - 1) + 1)).public.toSimple
      (r.states (r.leavePos k)).public.toSimple := by
  rw [r.transcript_length] at hk
  have hpos : ∀ m (hm : m < r.leaves.length), r.leavePos m = r.leaves[m] := fun m hm => by
    rw [Run.leavePos_eq, List.getD_eq_getElem]
  have hlenk : r.leaves[k] < r.log.length := (r.mem_leaves.mp (List.getElem_mem hk)).1
  rw [hpos k hk]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte]
    have := r.afterDrops_of_noLeave (i := 0) r.leaves[0] (by omega)
      (fun j _ h2 => r.leaves_between hk (by omega) (fun _ h => absurd h (by omega)))
    simpa using this
  · simp only [hk0, ↓reduceIte]
    have hk1 : k - 1 < r.leaves.length := by omega
    rw [hpos (k - 1) hk1]
    have hlt : r.leaves[k - 1] < r.leaves[k] :=
      List.pairwise_iff_getElem.mp r.leaves_sorted (k - 1) k hk1 hk (by omega)
    have := r.afterDrops_of_noLeave (i := r.leaves[k - 1] + 1) (r.leaves[k] - (r.leaves[k - 1] + 1)) (by omega)
      (fun j h1 h2 => r.leaves_between hk (by omega) (fun _ _ => by omega))
    rwa [show r.leaves[k - 1] + 1 + (r.leaves[k] - (r.leaves[k - 1] + 1)) = r.leaves[k] by omega] at this


/-- The simple view where the `k`-th call's drops start: the run's start, or just after the previous leave. -/
def Run.dropStart (r : Run b H) (k : Nat) : Nat := if k = 0 then 0 else r.leavePos (k - 1) + 1

/-- (B)'s fold: per-call simple steps at the leaves, with the caller's drops between them, make the run's transcript a
simple-host run. `kernel_refines_simple` is this with `Run.simpleStep`. -/
theorem Run.runsOf_of_steps (r : Run b H)
    (hstep : ∀ k (hk : k < r.transcript.length),
      SimpleStep pureSessionProgram (r.drawsBefore k) (r.states (r.leavePos k)).public.toSimple r.transcript[k]
        (r.states (r.leavePos k + 1)).public.toSimple (r.drawsBefore (k + 1))) :
    SimpleHost.RunsOf pureSessionProgram r.transcript := by
  have suffix : ∀ m k, k + m = r.transcript.length →
      SimpleSteps pureSessionProgram (r.states (r.dropStart k)).public.toSimple (r.drawsBefore k)
        (r.transcript.drop k) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [List.drop_of_length_le (by omega)]
      exact .nil
    | succ m ih =>
      intro k hk
      have hlt : k < r.transcript.length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      refine .cons (r.afterDrops hlt) (hstep k hlt) ?_
      have := ih (k + 1) (by omega)
      simpa [Run.dropStart] using this
  have h0 := suffix r.transcript.length 0 (by omega)
  simp only [Run.dropStart, ↓reduceIte, List.drop_zero, Run.drawsBefore] at h0
  unfold SimpleHost.RunsOf
  rw [r.start.public, HostState.empty_toSimple] at h0
  exact h0


/-! ### Obligation 0: the matching enter -/

/-- The last element of a strictly increasing list is above each of its elements. -/
theorem le_getLastD_of_mem {l : List Nat} (hs : l.Pairwise (· < ·)) {x : Nat} (hx : x ∈ l) (d : Nat) :
    x ≤ l.getLastD d := by
  induction l using List.reverseRecOn with
  | nil => cases hx
  | append_singleton l z _ =>
    rw [List.getLastD_eq_getLast?, List.getLast?_concat, Option.getD_some]
    rcases List.mem_append.mp hx with hx | hx
    · exact Nat.le_of_lt ((List.pairwise_append.mp hs).2.2 x hx z (List.mem_singleton_self z))
    · rw [List.mem_singleton.mp hx]

theorem getLastD_mem {l : List Nat} (hne : l ≠ []) (d : Nat) : l.getLastD d ∈ l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  exact List.getLast_mem hne

/-- The enter position of a returned call is its matching entry: the same activation, call and operands, with no
public entry or return of that activation in between (the caller's pairing). -/
theorem Run.enterPos_matches (r : Run b H) (hc : r.WellBehavedCaller) {j : Nat} (hj : j < r.log.length)
    {act : Activation r.p} {c : Call} {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨act, .leaveABI c a ret out⟩) :
    r.enterPos j < j ∧ r.log[r.enterPos j]? = some ⟨act, .enterABI c a⟩ ∧
      ∀ e, r.enterPos j < e → e < j → ∀ l, r.log[e]? = some l → l.activation = act → l.isABI = false := by
  have hpre : r.log.take j ++ [r.log[j]] <+: r.log := by
    rw [← List.take_succ_eq_append_getElem hj]; exact List.take_prefix _ _
  obtain ⟨-, prior, inner, hsplit, hinner⟩ := hc.2.1.1 _ _ hpre c a ret out (by rw [hl])
  rw [hl] at hsplit
  dsimp only at hsplit hinner
  have hlen : prior.length < j := by
    have := congrArg List.length hsplit
    simp at this
    have hj' : (r.log.take j).length = j := by simp; omega
    omega
  have hat : ∀ e, e < j → r.log[e]? = (r.log.take j)[e]? := fun e he => by
    rw [List.getElem?_take]; simp [he]
  have henter : r.log[prior.length]? = some ⟨act, .enterABI c a⟩ := by
    rw [hat _ hlen, hsplit]; simp
  have hbetween : ∀ e, prior.length < e → e < j → ∀ l, r.log[e]? = some l → l.activation = act → l.isABI = false := by
    intro e h1 h2 l hle hact
    rw [hat _ h2, hsplit, List.getElem?_append_right (by omega)] at hle
    have hidx : e - prior.length = (e - prior.length - 1) + 1 := by omega
    rw [hidx, List.getElem?_cons_succ] at hle
    exact hinner l (List.mem_of_getElem? hle) (by rw [hl]; exact hact)
  -- the filtered positions are exactly the matching enter
  set q : Nat → Bool := fun e =>
    match r.log[e]?, r.log[j]? with
    | some l, some l' =>
      match l.observation, l'.observation with
      | .enterABI .., .leaveABI .. => decide (l.activation = l'.activation)
      | _, _ => false
    | _, _ => false
  have hq0 : q prior.length = true := by
    simp only [q, henter, List.getElem?_eq_getElem hj, hl]; simp
  have hqgt : ∀ e, prior.length < e → e < j → q e = false := by
    intro e h1 h2
    simp only [q]
    cases hle : r.log[e]? with
    | none => rfl
    | some l =>
      simp only [List.getElem?_eq_getElem hj, hl]
      obtain ⟨act', obs⟩ := l
      cases obs <;> try rfl
      case enterABI c' a' =>
        simp only [decide_eq_false_iff_not]
        intro hact
        have := hbetween e h1 h2 _ hle hact
        simp [Label.isABI] at this
  have hmem : prior.length ∈ (List.range j).filter q := by simp [hlen, hq0]
  have hsorted : ((List.range j).filter q).Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  have hle1 := le_getLastD_of_mem hsorted hmem 0
  have hlast := getLastD_mem (List.ne_nil_of_mem hmem) 0
  have hlast' := List.mem_filter.mp hlast
  have heq : r.enterPos j = prior.length := by
    change ((List.range j).filter q).getLastD 0 = prior.length
    by_contra hne
    have hgt : prior.length < ((List.range j).filter q).getLastD 0 := by omega
    have := hqgt _ hgt (List.mem_range.mp hlast'.1)
    rw [hlast'.2] at this
    cases this
  rw [heq]
  exact ⟨hlen, henter, hbetween⟩


/-! ### Obligation 0: the public handle counters -/

/-- No handle at or above its counter: every live input and token was issued before the counters' current values. -/
def PubFresh (st : HostState) : Prop :=
  (∀ i, st.inputs i ≠ none → i < st.nextInputId) ∧ (∀ x y, st.tokens (x, y) ≠ none → x < st.nextTokenEvent)

/-- A call's receiver. -/
def receiverOf (c : Call) : Option InputId :=
  match receiverAccess c with
  | .none => none
  | .shared i | .exclusive i => some i

theorem sessionLeaveState_counters {st st' : HostState} {c : Call} {a : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c a ret} (h : sessionLeaveState st c a ret out = some st') :
    st.nextInputId ≤ st'.nextInputId ∧ st.nextTokenEvent ≤ st'.nextTokenEvent := by
  cases c <;> simp only [sessionLeaveState] at h <;> (repeat' split at h) <;> simp_all
  all_goals subst_vars
  all_goals simp

private theorem pubFresh_updateInput {st : HostState} (hf : PubFresh st) {iid : InputId}
    (hiid : iid < st.nextInputId) (inp : Kernel.parse.Input)
    {a : InputId → List Nat} {t : TokenId → Option Nat} :
    PubFresh { st with inputs := setKey st.inputs iid (some inp), activeOwnerIds := a, tokenOwnerIds := t } := by
  refine ⟨fun i hne => ?_, hf.2⟩
  simp only [setKey] at hne
  split at hne
  · subst i; exact hiid
  · exact hf.1 i hne

private theorem pubFresh_allocInput {st : HostState} (hf : PubFresh st) (inp : Kernel.parse.Input) :
    PubFresh { st with inputs := setKey st.inputs st.nextInputId (some inp),
                       nextInputId := st.nextInputId + 1 } := by
  refine ⟨fun i hne => ?_, fun t cp ht => hf.2 t cp ht⟩
  simp only [setKey] at hne
  split at hne
  · subst i; exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (hf.1 i hne)

private theorem pubFresh_checkpoint {st : HostState} (hf : PubFresh st) {iid : InputId}
    (hiid : iid < st.nextInputId) (inp : Kernel.parse.Input) (cp : Kernel.parse.transaction.Checkpoint)
    {a : InputId → List Nat} {t : TokenId → Option Nat} :
    PubFresh { st with
      inputs := setKey st.inputs iid (some inp)
      tokens := setKey st.tokens (st.nextTokenEvent, 0) (some cp)
      nextTokenEvent := st.nextTokenEvent + 1
      activeOwnerIds := a
      tokenOwnerIds := t } := by
  refine ⟨fun i hne => ?_, fun x y hne => ?_⟩
  · simp only [setKey] at hne
    split at hne
    · subst i; exact hiid
    · exact hf.1 i hne
  · simp only [setKey] at hne
    split at hne
    · rename_i heq; rw [(Prod.mk.inj heq).1]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hf.2 x y hne)

private theorem pubFresh_rollback {st : HostState} (hf : PubFresh st) {iid : InputId}
    (hiid : iid < st.nextInputId) (inp : Kernel.parse.Input) (tid : TokenId)
    {a : InputId → List Nat} {t : TokenId → Option Nat} :
    PubFresh { st with
      inputs := setKey st.inputs iid (some inp)
      tokens := setKey st.tokens tid none
      activeOwnerIds := a
      tokenOwnerIds := t } := by
  refine ⟨fun i hne => ?_, fun x y hne => ?_⟩
  · simp only [setKey] at hne
    split at hne
    · subst i; exact hiid
    · exact hf.1 i hne
  · simp only [setKey] at hne
    split at hne
    · exact absurd rfl hne
    · exact hf.2 x y hne

theorem sessionLeaveState_fresh {st st' : HostState} {c : Call} {a : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c a ret} (hf : PubFresh st)
    (hrcv : ∀ i, receiverOf c = some i → i < st.nextInputId)
    (h : sessionLeaveState st c a ret out = some st') : PubFresh st' := by
  cases c with
  | newInput _ =>
    simp only [sessionLeaveState] at h
    split at h
    · cases Option.some.inj h; exact pubFresh_allocInput hf _
    · cases h
  | inspect _ _ =>
    cases Option.some.inj h; exact hf
  | checkpoint iid =>
    have hiid : iid < st.nextInputId := hrcv iid rfl
    simp only [sessionLeaveState] at h
    rcases ret with tid | e₁ <;> rcases out with ⟨inp', cp | e₂⟩
    · simp only at h
      split at h
      · cases Option.some.inj h; rename_i htid; subst htid
        exact pubFresh_checkpoint hf hiid _ _
      · cases h
    · cases h
    · cases h
    · simp only at h
      split at h
      · cases Option.some.inj h; exact pubFresh_updateInput hf hiid _
      · cases h
  | commitCheckpoint iid _ =>
    have hiid : iid < st.nextInputId := hrcv iid rfl
    simp only [sessionLeaveState] at h
    rcases ret with ⟨⟩ | e
    · simp only at h
      split at h
      · split at h
        · cases Option.some.inj h; exact pubFresh_updateInput hf hiid _
        · cases h
      · cases h
    · cases Option.some.inj h; exact pubFresh_updateInput hf hiid _
  | rollbackCheckpoint iid tid =>
    have hiid : iid < st.nextInputId := hrcv iid rfl
    simp only [sessionLeaveState] at h
    rcases ret with ⟨⟩ | e
    · simp only at h
      split at h
      · split at h
        · cases Option.some.inj h; exact pubFresh_rollback hf hiid _ tid
        · cases h
      · cases h
    · cases Option.some.inj h; exact pubFresh_rollback hf hiid _ tid
  | _ =>
    cases Option.some.inj h; exact pubFresh_updateInput hf (hrcv _ rfl) _

theorem sessionDropState_fresh {st st' : HostState} {d : SessionDrop} (hf : PubFresh st)
    (h : sessionDropState st d = some st') : PubFresh st' := by
  obtain ⟨hi, ht⟩ := hf
  cases d <;> simp only [sessionDropState, Option.some.injEq] at h <;> subst h <;>
    refine ⟨fun i hne => ?_, fun x y hne => ?_⟩ <;> simp only [setKey] at hne ⊢ <;>
    (try split_ifs at hne) <;> first | exact hi _ hne | exact ht _ _ hne | simp at hne


/-- A label moves the public counters only up. -/
theorem Run.step_counters (r : Run b H) {j : Nat} (hj : j < r.log.length) :
    (r.states j).public.nextInputId ≤ (r.states (j + 1)).public.nextInputId ∧
      (r.states j).public.nextTokenEvent ≤ (r.states (j + 1)).public.nextTokenEvent := by
  have hpub := (r.step j hj).publicEffect
  unfold PublicStep at hpub
  generalize r.log[j] = l at hpub
  obtain ⟨act, obs⟩ := l
  cases obs with
  | enterABI c a =>
    obtain ⟨lim, -, he⟩ := hpub
    simp only [sessionPublicOps] at he
    split at he
    · rw [← Option.some.inj he]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · cases he
  | leaveABI c a ret out => exact sessionLeaveState_counters hpub
  | dropPublic d =>
    cases d <;> simp only [sessionPublicOps, sessionDropState] at hpub <;> rw [← Option.some.inj hpub] <;>
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | _ => dsimp only at hpub; rw [hpub]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Run.counters_mono (r : Run b H) {m : Nat} : ∀ d, m + d ≤ r.log.length →
    (r.states m).public.nextInputId ≤ (r.states (m + d)).public.nextInputId ∧
      (r.states m).public.nextTokenEvent ≤ (r.states (m + d)).public.nextTokenEvent := by
  intro d
  induction d with
  | zero => intro _; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ d ih =>
    intro hle
    have h1 := ih (by omega)
    have h2 := r.step_counters (j := m + d) (by omega)
    exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩

/-- A resolved call's receiver is a live input. -/
theorem sessionArgsAt_receiver {st : HostState} {c : Call} {a : SessionArgs c} (h : sessionArgsAt st c = some a)
    {i : InputId} (hi : receiverOf c = some i) : st.inputs i ≠ none := by
  cases c <;> simp only [receiverOf, receiverAccess, Option.some.injEq, reduceCtorEq] at hi <;> subst hi <;>
    simp only [sessionArgsAt] at h <;> intro hn <;> simp [hn] at h

/-- The enter check: a label entering a call resolves its arguments in the state it is taken in. -/
theorem Run.enter_resolves (r : Run b H) {e : Nat} (he : e < r.log.length) {act : Activation r.p} {c : Call}
    {a : SessionArgs c} (hl : r.log[e]? = some ⟨act, .enterABI c a⟩) :
    sessionArgsAt (r.states e).public c = some a := by
  have hpub := (r.step e he).publicEffect
  rw [List.getElem?_eq_getElem he] at hl
  have hl' : r.log[e] = ⟨act, .enterABI c a⟩ := Option.some.inj hl
  unfold PublicStep at hpub
  rw [hl'] at hpub
  obtain ⟨lim, -, hen⟩ := hpub
  simp only [sessionPublicOps] at hen
  split at hen
  · assumption
  · cases hen

/-- Every public state of a run with a well-behaved caller has its handles below its counters. -/
theorem Run.pubFresh (r : Run b H) (hc : r.WellBehavedCaller) :
    ∀ m, m ≤ r.log.length → PubFresh (r.states m).public := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    cases m with
    | zero =>
      rw [r.start.public]
      exact ⟨fun i h => absurd rfl h, fun x y h => absurd rfl h⟩
    | succ m =>
      have hfm := ih m (by omega) (by omega)
      have hml : m < r.log.length := by omega
      have hpub := (r.step m hml).publicEffect
      unfold PublicStep at hpub
      generalize hl : r.log[m] = l at hpub
      obtain ⟨act, obs⟩ := l
      cases obs with
      | enterABI c a =>
        obtain ⟨lim, -, he⟩ := hpub
        simp only [sessionPublicOps] at he
        split at he
        · rw [← Option.some.inj he]; exact hfm
        · cases he
      | leaveABI c a ret out =>
        refine sessionLeaveState_fresh hfm (fun i hi => ?_) hpub
        obtain ⟨hlt, hen, -⟩ := r.enterPos_matches hc hml hl
        have hres := r.enter_resolves (by omega) hen
        have hfe := ih (r.enterPos m) (by omega) (by omega)
        have hlive := sessionArgsAt_receiver hres hi
        have hmono := r.counters_mono (m := r.enterPos m) (m - r.enterPos m) (by omega)
        rw [show r.enterPos m + (m - r.enterPos m) = m by omega] at hmono
        exact Nat.lt_of_lt_of_le (hfe.1 i hlive) hmono.1
      | dropPublic d => exact sessionDropState_fresh hfm hpub
      | _ => dsimp only at hpub; rw [hpub]; exact hfm


/-! ### Obligation 0: open calls -/

theorem openCalls_snoc_mem {p : Nat} {pre : List (Label sessionABI p)} {l : Label sessionABI p}
    {owner : Activation p} {c : Call} (hmem : (owner, c) ∈ Leap.Statement.OpenCalls (A := sessionABI) pre)
    (hl : l.activation = owner → l.isABI = false) : (owner, c) ∈ Leap.Statement.OpenCalls (A := sessionABI) (pre ++ [l]) := by
  unfold Leap.Statement.OpenCalls at hmem ⊢
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  obtain ⟨act, obs⟩ := l
  cases obs with
  | enterABI c' a' => exact List.mem_cons_of_mem _ hmem
  | leaveABI c' a' r' o' =>
    refine List.mem_filter.mpr ⟨hmem, ?_⟩
    simp only [ne_eq, decide_eq_true_eq]
    intro heq
    have := hl heq.symm
    simp [Label.isABI] at this
  | leaveUnwoundABI c' a' =>
    refine List.mem_filter.mpr ⟨hmem, ?_⟩
    simp only [ne_eq, decide_eq_true_eq]
    intro heq
    have := hl heq.symm
    simp [Label.isABI] at this
  | _ => exact hmem

theorem openCalls_mem_of_enter {p : Nat} {pre : List (Label sessionABI p)} {owner : Activation p} {c : Call}
    {a : SessionArgs c} : (owner, c) ∈ Leap.Statement.OpenCalls (A := sessionABI) (pre ++ [⟨owner, .enterABI c a⟩]) := by
  unfold Leap.Statement.OpenCalls
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact List.mem_cons_self ..

/-- An open call stays open over labels with no public entry or return of its own activation. -/
theorem openCalls_mem_append {p : Nat} {pre : List (Label sessionABI p)} {owner : Activation p} {c : Call} :
    ∀ {xs : List (Label sessionABI p)}, (owner, c) ∈ Leap.Statement.OpenCalls (A := sessionABI) pre →
      (∀ l ∈ xs, l.activation = owner → l.isABI = false) → (owner, c) ∈ Leap.Statement.OpenCalls (A := sessionABI) (pre ++ xs) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro h _; simpa using h
  | append_singleton xs l ih =>
    intro hmem hno
    rw [← List.append_assoc]
    exact openCalls_snoc_mem (ih hmem (fun l' hl' => hno l' (List.mem_append_left _ hl')))
      (hno l (List.mem_append_right _ (List.mem_singleton_self l)))


/-! ### Obligation 0: the arguments at the leave -/

/-- The token a call uses, if any. -/
def tokenOf : Call → Option TokenId
  | .commitCheckpoint _ t | .rollbackCheckpoint _ t => some t
  | _ => none

theorem sessionArgsAt_congr {st st' : HostState} {c : Call}
    (hi : ∀ i, receiverOf c = some i → st'.inputs i = st.inputs i)
    (ht : ∀ t, tokenOf c = some t → st'.tokens t = st.tokens t) :
    sessionArgsAt st' c = sessionArgsAt st c := by
  cases c <;> simp only [sessionArgsAt, receiverOf, receiverAccess, tokenOf, Option.some.injEq, forall_eq'] at hi ht ⊢
  all_goals first | (rw [hi, ht]) | (rw [hi])

theorem sessionArgsAt_token {st : HostState} {c : Call} {a : SessionArgs c} (h : sessionArgsAt st c = some a)
    {t : TokenId} (ht : tokenOf c = some t) : st.tokens t ≠ none := by
  cases c <;> simp only [tokenOf, Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;>
    simp only [sessionArgsAt] at h <;> intro hn <;> simp [hn] at h

theorem setKey_ne' {α β : Type} [DecidableEq α] {f : α → β} {k x : α} {v : β} (h : x ≠ k) :
    setKey f k v x = f x := by
  simp [setKey, h]

/-- A leave keeps an input it does not hold exclusively, below the counter. -/
theorem leave_preserves_input {st st' : HostState} {c : Call} {args : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c args ret} {iid : InputId} (h : sessionLeaveState st c args ret out = some st')
    (hne : receiverAccess c ≠ .exclusive iid) (hlt : iid < st.nextInputId) : st'.inputs iid = st.inputs iid := by
  cases c with
  | newInput _ =>
    simp only [sessionLeaveState] at h
    split at h
    · cases h; dsimp only; exact setKey_ne' (Nat.ne_of_lt hlt)
    · cases h
  | inspect _ _ =>
    cases h; rfl
  | checkpoint j =>
    have hji : iid ≠ j := fun heq => hne (by simp [receiverAccess, heq])
    rcases out with ⟨inp', rawRet⟩
    cases ret <;> cases rawRet <;> simp only [sessionLeaveState] at h
    · split at h <;> cases h; dsimp only; exact setKey_ne' hji
    · cases h
    · cases h
    · split at h <;> cases h; dsimp only; exact setKey_ne' hji
  | commitCheckpoint j tid =>
    have hji : iid ≠ j := fun heq => hne (by simp [receiverAccess, heq])
    cases ret <;> simp only [sessionLeaveState] at h
    · split at h
      · split at h <;> cases h; dsimp only; exact setKey_ne' hji
      · cases h
    · cases h; dsimp only; exact setKey_ne' hji
  | rollbackCheckpoint j tid =>
    have hji : iid ≠ j := fun heq => hne (by simp [receiverAccess, heq])
    cases ret <;> simp only [sessionLeaveState] at h
    · split at h
      · split at h <;> cases h; dsimp only; exact setKey_ne' hji
      · cases h
    · cases h; dsimp only; exact setKey_ne' hji
  | mkStrName j _ _ | mkNumName j _ _ | level j _ | node j _ | declare j _ | flush j
  | whnfUnder j _ _ _ | inferUnder j _ _ _ | defEqUnder j _ _ _ _ | viewOp j _
  | releaseCheckingMemory j | takeRelease j =>
    have hji : iid ≠ j := fun heq => hne (by simp [receiverAccess, heq])
    cases h; dsimp only; exact setKey_ne' hji

/-- A leave keeps a token below the counter that it does not consume. -/
theorem leave_preserves_token {st st' : HostState} {c : Call} {args : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c args ret} {t : TokenId} (h : sessionLeaveState st c args ret out = some st')
    (hne : ∀ i, c ≠ .rollbackCheckpoint i t) (hlt : t.1 < st.nextTokenEvent) : st'.tokens t = st.tokens t := by
  have hfresh : t ≠ (st.nextTokenEvent, 0) := fun he => by rw [he] at hlt; exact Nat.lt_irrefl _ hlt
  cases c with
  | newInput _ =>
    simp only [sessionLeaveState] at h
    split at h
    · cases h; rfl
    · cases h
  | inspect _ _ => cases h; rfl
  | checkpoint j =>
    rcases out with ⟨inp', rawRet⟩
    cases ret <;> cases rawRet <;> simp only [sessionLeaveState] at h
    · split at h
      · rename_i htid
        cases h; dsimp only; rw [htid]; exact setKey_ne' hfresh
      · cases h
    · cases h
    · cases h
    · split at h <;> cases h; rfl
  | commitCheckpoint j tid =>
    cases ret <;> simp only [sessionLeaveState] at h
    · split at h
      · split at h <;> cases h; rfl
      · cases h
    · cases h; rfl
  | rollbackCheckpoint j tid =>
    have htt : t ≠ tid := fun he => hne j (by rw [he])
    cases ret <;> simp only [sessionLeaveState] at h
    · split at h
      · split at h <;> cases h; dsimp only; exact setKey_ne' htt
      · cases h
    · cases h; dsimp only; exact setKey_ne' htt
  | mkStrName j _ _ | mkNumName j _ _ | level j _ | node j _ | declare j _ | flush j
  | whnfUnder j _ _ _ | inferUnder j _ _ _ | defEqUnder j _ _ _ _ | viewOp j _
  | releaseCheckingMemory j | takeRelease j =>
    cases h; rfl

/-- A call entered at `e` is open after every later prefix up to `m` that has no public entry or return of its
activation. -/
theorem Run.open_between (r : Run b H) {e m : Nat} {act : Activation r.p} {c : Call} {a : SessionArgs c}
    (he : r.log[e]? = some ⟨act, .enterABI c a⟩) (hem : e < m) (hm : m ≤ r.log.length)
    (hno : ∀ x, e < x → x < m → ∀ l, r.log[x]? = some l → l.activation = act → l.isABI = false) :
    (act, c) ∈ Leap.Statement.OpenCalls (A := sessionABI) (r.log.take m) := by
  have hel : e < r.log.length := by omega
  have hsplit : r.log.take m = (r.log.take e ++ [⟨act, .enterABI c a⟩]) ++ (r.log.take m).drop (e + 1) := by
    rw [List.getElem?_eq_getElem hel] at he
    have h1 : r.log.take (e + 1) = r.log.take e ++ [⟨act, .enterABI c a⟩] := by
      rw [List.take_succ_eq_append_getElem hel, Option.some.inj he]
    have h2 : (r.log.take m).take (e + 1) = r.log.take (e + 1) := by
      rw [List.take_take]; congr 1; omega
    calc r.log.take m = (r.log.take m).take (e + 1) ++ (r.log.take m).drop (e + 1) :=
          (List.take_append_drop _ _).symm
      _ = _ := by rw [h2, h1]
  rw [hsplit]
  refine openCalls_mem_append openCalls_mem_of_enter (fun l hl hact => ?_)
  obtain ⟨x, hx, hxl⟩ := List.getElem_of_mem hl
  simp only [List.getElem_drop, List.getElem_take] at hxl
  simp only [List.length_drop, List.length_take] at hx
  exact hno (e + 1 + x) (by omega) (by omega) l (by rw [List.getElem?_eq_getElem (by omega), hxl]) hact


theorem uses_token_commit {i : InputId} {t : TokenId} :
    (SessionDrop.token t, Leap.Statement.Use.shared) ∈ sessionUses (.commitCheckpoint i t) := by simp [sessionUses]

theorem uses_token_rollback {i : InputId} {t : TokenId} :
    (SessionDrop.token t, Leap.Statement.Use.moved) ∈ sessionUses (.rollbackCheckpoint i t) := by simp [sessionUses]

theorem uses_token_of {c : Call} {t : TokenId} (h : tokenOf c = some t) :
    ∃ u, (SessionDrop.token t, u) ∈ sessionUses c := by
  cases c <;> simp only [tokenOf, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact ⟨_, uses_token_commit⟩
  · exact ⟨_, uses_token_rollback⟩

theorem receiverOf_access {c : Call} {i : InputId} (h : receiverOf c = some i) :
    receiverAccess c = .exclusive i ∨ receiverAccess c = .shared i := by
  cases hr : receiverAccess c with
  | none => simp [receiverOf, hr] at h
  | shared i' => simp only [receiverOf, hr, Option.some.injEq] at h; subst h; exact .inr rfl
  | exclusive i' => simp only [receiverOf, hr, Option.some.injEq] at h; subst h; exact .inl rfl

theorem Run.prefix_take_succ (r : Run b H) {m : Nat} (hm : m < r.log.length) :
    r.log.take m ++ [r.log[m]] <+: r.log := by
  rw [← List.take_succ_eq_append_getElem hm]; exact List.take_prefix _ _

/-- Obligation 0: a returned call's arguments resolve at its leave as they did at its entry. Between the two, no
other call holds its receiver exclusively, the caller drops none of its handles, no other leave writes them (a new
input or token takes a fresh slot), and no other call consumes its token. -/
theorem Run.argsAtLeave (r : Run b H) (hc : r.WellBehavedCaller) {j : Nat} (hj : j < r.log.length)
    {act : Activation r.p} {c : Call} {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨act, .leaveABI c a ret out⟩) :
    sessionArgsAt (r.states j).public c = some a := by
  obtain ⟨hej, hen, hbet⟩ := r.enterPos_matches hc hj hl
  set e := r.enterPos j
  obtain ⟨hdisj, hbr⟩ := wellBehavedCaller_session hc
  have hel : e < r.log.length := by omega
  -- the log around the call, as `openPublic_no_exclusive_while_held` takes it
  have henter : r.log[e] = ⟨act, .enterABI c a⟩ := by
    rw [List.getElem?_eq_getElem hel] at hen; exact Option.some.inj hen
  have hj' : r.log.take j = r.log.take e ++ ⟨act, .enterABI c a⟩ :: (r.log.take j).drop (e + 1) := by
    conv_lhs => rw [← List.take_append_drop (e + 1) (r.log.take j)]
    rw [List.take_take, show min (e + 1) j = e + 1 by omega, List.take_succ_eq_append_getElem hel, henter]
    simp [List.append_assoc]
  have hlog : r.log = r.log.take e ++ ⟨act, .enterABI c a⟩ ::
      ((r.log.take j).drop (e + 1) ++ ⟨act, .leaveABI c a ret out⟩ :: r.log.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j r.log, List.drop_eq_getElem_cons hj, hl, hj']
    simp [List.append_assoc]
  have htakeM : ∀ k, e + 1 + k ≤ j →
      r.log.take (e + 1 + k) = r.log.take e ++ ⟨act, .enterABI c a⟩ :: ((r.log.take j).drop (e + 1)).take k := by
    intro k hk
    have h1 : r.log.take (e + 1 + k) = (r.log.take j).take (e + 1 + k) := by
      rw [List.take_take, show min (e + 1 + k) j = e + 1 + k by omega]
    have hlen : (r.log.take e).length = e := by simp; omega
    rw [h1]
    conv_lhs => rw [hj']
    rw [List.take_append, List.take_of_length_le (by rw [hlen]; omega),
      show e + 1 + k - (r.log.take e).length = k + 1 by rw [hlen]; omega, List.take_succ_cons]
  have hacc_of : ∀ i, receiverOf c = some i → receiverAccess c = .exclusive i ∨ receiverAccess c = .shared i :=
    fun i hi => receiverOf_access hi
  suffices key : ∀ d, e + 1 + d ≤ j → sessionArgsAt (r.states (e + 1 + d)).public c = some a by
    have := key (j - (e + 1)) (by omega)
    rwa [show e + 1 + (j - (e + 1)) = j by omega] at this
  intro d
  induction d with
  | zero =>
    intro _
    have hres := r.enter_resolves hel hen
    have hpub := (r.step e hel).publicEffect
    unfold PublicStep at hpub
    rw [henter] at hpub
    obtain ⟨lim, -, hen'⟩ := hpub
    simp only [sessionPublicOps] at hen'
    split at hen'
    · rw [Nat.add_zero, ← Option.some.inj hen']; exact hres
    · cases hen'
  | succ d ih =>
    intro hdj
    set m := e + 1 + d with hmdef
    have hm : m < r.log.length := by omega
    have hres := ih (by omega)
    have hfresh := r.pubFresh hc m (by omega)
    have hpre := r.prefix_take_succ hm
    have hnoAct : ∀ l ∈ ((r.log.take j).drop (e + 1)).take d, l.activation = act → l.isABI = false := by
      intro l hl' hact
      obtain ⟨x, hx, hxl⟩ := List.getElem_of_mem hl'
      simp only [List.length_take, List.length_drop] at hx
      exact hbet (e + 1 + x) (by omega) (by omega) l
        (by rw [List.getElem?_eq_getElem (by omega)]; rw [← hxl]; simp [List.getElem_take, List.getElem_drop]) hact
    have hOpenCalls : (act, c) ∈ Leap.Statement.OpenCalls (A := sessionABI) (r.log.take m) := by
      rw [htakeM d (by omega)]
      rw [show r.log.take e ++ ⟨act, .enterABI c a⟩ :: ((r.log.take j).drop (e + 1)).take d =
        (r.log.take e ++ [⟨act, .enterABI c a⟩]) ++ ((r.log.take j).drop (e + 1)).take d by simp]
      exact openCalls_mem_append openCalls_mem_of_enter hnoAct
    have hOwnerIn : (act, receiverAccess c) ∈ OpenPublic (r.log.take m) :=
      mem_openPublic.2 ⟨c, hOpenCalls, rfl⟩
    rw [show e + 1 + (d + 1) = m + 1 by omega]
    rw [← hres]
    apply sessionArgsAt_congr
    · -- the receiver
      intro i hi
      have hlive := sessionArgsAt_receiver hres hi
      have hilt := hfresh.1 i hlive
      have hpub := (r.step m hm).publicEffect
      unfold PublicStep at hpub
      generalize hlm : r.log[m] = l at hpub hpre
      obtain ⟨act', obs⟩ := l
      cases obs with
      | enterABI c' a' =>
        obtain ⟨lim, -, he'⟩ := hpub
        simp only [sessionPublicOps] at he'
        split at he'
        · rw [← Option.some.inj he']
        · cases he'
      | leaveABI c' a' ret' out' =>
        refine leave_preserves_input hpub (fun hex => ?_) hilt
        obtain ⟨hopen', -⟩ := hc.2.1.1 _ _ hpre c' a' ret' out' rfl
        have hmem : (act', ReceiverAccess.exclusive i) ∈ OpenPublic (r.log.take m) :=
          mem_openPublic.2 ⟨c', hopen', hex⟩
        rw [htakeM d (by omega)] at hmem
        have hact' := openPublic_no_exclusive_while_held hbr hdisj r.activations hlog (hacc_of i hi)
          (((r.log.take j).drop (e + 1)).take d) (List.take_prefix _ _) act' hmem
        subst hact'
        have := hbet m (by omega) (by omega) _ (by rw [List.getElem?_eq_getElem hm, hlm]) rfl
        simp [Label.isABI] at this
      | dropPublic dr =>
        cases dr with
        | input id =>
          have hd := hdisj.2 _ _ hpre id rfl act
          have hne : i ≠ id := by
            intro heq; subst heq
            rcases hacc_of i hi with hx | hx
            · rw [hx] at hOwnerIn; exact hd.1 hOwnerIn
            · rw [hx] at hOwnerIn; exact hd.2 hOwnerIn
          simp only [sessionPublicOps, sessionDropState] at hpub
          rw [← Option.some.inj hpub]
          exact setKey_ne' hne
        | token tid =>
          simp only [sessionPublicOps, sessionDropState] at hpub
          rw [← Option.some.inj hpub]
      | _ => dsimp only at hpub; rw [hpub]
    · -- the token
      intro t ht
      have hlive := sessionArgsAt_token hres ht
      have htlt : t.1 < (r.states m).public.nextTokenEvent := hfresh.2 t.1 t.2 hlive
      obtain ⟨u, hu⟩ := uses_token_of ht
      have hpub := (r.step m hm).publicEffect
      unfold PublicStep at hpub
      generalize hlm : r.log[m] = l at hpub hpre
      obtain ⟨act', obs⟩ := l
      cases obs with
      | enterABI c' a' =>
        obtain ⟨lim, -, he'⟩ := hpub
        simp only [sessionPublicOps] at he'
        split at he'
        · rw [← Option.some.inj he']
        · cases he'
      | leaveABI c' a' ret' out' =>
        refine leave_preserves_token hpub (fun i' hcr => ?_) htlt
        subst hcr
        -- the other call consumes `t`: its entry and ours cannot both be open with `t` used
        have hlm' : r.log[m] = ⟨act', .leaveABI (.rollbackCheckpoint i' t) a' ret' out'⟩ := hlm
        obtain ⟨he'm, hen', hbet'⟩ := r.enterPos_matches hc hm hlm'
        set e' := r.enterPos m
        have hactne : act' ≠ act := by
          intro heq; subst heq
          have := hbet m (by omega) (by omega) _ (by rw [List.getElem?_eq_getElem hm, hlm]) rfl
          simp [Label.isABI] at this
        have hee' : e ≠ e' := by
          intro heq
          rw [← heq, hen] at hen'
          cases Option.some.inj hen'
          exact hactne rfl
        rcases Nat.lt_or_gt_of_ne hee' with hlt | hgt
        · -- ours entered first: at the other call's entry ours is open
          have hopen := r.open_between hen hlt (by omega)
            (fun x h1 h2 l hxl hact => hbet x h1 (by omega) l hxl hact)
          have he'l : e' < r.log.length := by omega
          have hpre' := r.prefix_take_succ he'l
          have henter' : r.log[e'] = ⟨act', .enterABI (.rollbackCheckpoint i' t) a'⟩ := by
            rw [List.getElem?_eq_getElem he'l] at hen'; exact Option.some.inj hen'
          rw [henter'] at hpre'
          obtain ⟨-, hall⟩ := hc.1.1 _ _ hpre' _ a' rfl
          have := ((hall _ _ uses_token_rollback).2 act c hopen u hu).1
          cases this
        · -- the other entered first: at our entry it is open
          have hopen := r.open_between hen' hgt (by omega)
            (fun x h1 h2 l hxl hact => hbet' x h1 (by omega) l hxl hact)
          have hpre' := r.prefix_take_succ hel
          rw [henter] at hpre'
          obtain ⟨-, hall⟩ := hc.1.1 _ _ hpre' _ a rfl
          have := ((hall _ _ hu).2 act' _ hopen _ uses_token_rollback).2
          cases this
      | dropPublic dr =>
        cases dr with
        | input id =>
          simp only [sessionPublicOps, sessionDropState] at hpub
          rw [← Option.some.inj hpub]
        | token tid =>
          obtain ⟨-, hall⟩ := hc.1.2 _ _ hpre (.token tid) rfl
          have hne : t ≠ tid := by
            intro heq; subst heq
            exact hall act c hOpenCalls u hu
          simp only [sessionPublicOps, sessionDropState] at hpub
          rw [← Option.some.inj hpub]
          exact setKey_ne' hne
      | _ => dsimp only at hpub; rw [hpub]

/-! ### Obligation 2: the split -/

/-- The activation stacks before position `j` replay the log's first `j` labels. -/
theorem Run.history (r : Run b H) : ∀ j, j ≤ r.log.length →
    ActivationHistory (r.log.take j) (r.states j).activations := by
  intro j
  induction j with
  | zero => intro _; rw [List.take_zero, r.start.act]; exact ActivationHistory.empty r.code
  | succ j ih =>
    intro hj
    rw [List.take_succ_eq_append_getElem (by omega)]
    exact (ih (by omega)).step (r.step j (by omega)).stack

/-- A public return: the pinned entry code finished on its activation's binds before the leave. -/
theorem Run.finishedAtLeave (r : Run b H) {j : Nat} (hj : j < r.log.length) {owner : Activation r.p} {c : Call}
    {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    (sessionEntryCode c a).body.finished (bindEvents owner (r.log.take j))
      ((sessionEntryCode c a).pack ⟨ret, out⟩) := by
  have step := (r.step j hj).stack
  rw [hl] at step
  have h := step.finished_abi (r.history j (Nat.le_of_lt hj))
  unfold FinishedAt at h
  rw [r.pinned.abi c a] at h
  simpa [Entry.events, Entry.resourceLeaf] using h

/-- Obligation 2, the split: a public return's fine run, carried to the expanded coarse body by obligation 1, is a
returning run of the coarse body over a cursor realized by the cut keys' fine runs on the activation's replies. -/
theorem Run.coarseCursor (r : Run b H) {j : Nat} (hj : j < r.log.length) {owner : Activation r.p} {c : Call}
    {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩)
    (coarse : Body pureSignature (sessionEntryCode c a).Output)
    (same : Body.SameHistories (sessionEntryCode c a).body (coarse.expand Twin.fineOp)) :
    ∃ cs, coarse.eval coarse.entry cs = .ok ((sessionEntryCode c a).pack ⟨ret, out⟩, []) ∧
      RealizedBy Twin.fineOp (cursorFor owner (r.log.take j)) cs [] := by
  have hfin := same.finished_iff.1 (r.finishedAtLeave hj hl)
  have hev := Body.finished_eval hfin []
  rw [List.append_nil] at hev
  rw [← bindEvents_replies]
  exact Body.expand_split hev

/-- The coarse entry of a session call: the cut-key body whose expansion obligation 1 compares with the pinned entry
code, and whose returning runs are the pure program's entry runs on the simple arguments. -/
structure CoarseEntry (c : Call) (a : SessionArgs c) where
  body : Body pureSignature (sessionEntryCode c a).Output
  pure : ∀ (cs : Cursor pureSignature) (ret : CallReturn c) (out : SessionWriteback c a ret),
    body.eval body.entry cs = .ok ((sessionEntryCode c a).pack ⟨ret, out⟩, []) →
    pureSessionProgram.entry c (SessionArgs.toSimple c a) cs =
      .ok (simplePack c (SessionArgs.toSimple c a) ret (SessionWriteback.toSimple c a ret out), [])

/-! ### The `k`-th step's arguments and leave state -/

/-- The simple host resolves a call's handles in the simple view as the fine model resolves them. -/
theorem simpleArgsAt_toSimple {st : HostState} {c : Call} {a : SessionArgs c} (h : sessionArgsAt st c = some a) :
    simpleArgsAt st.toSimple c = some (SessionArgs.toSimple c a) := by
  cases c <;> simp only [sessionArgsAt, simpleArgsAt, HostState.toSimple, SessionArgs.toSimple] at h ⊢ <;> exact h

/-- The `k`-th step's arguments: a returned call's handles resolve in the simple view at its leave. -/
theorem Run.simpleArgsAtLeave (r : Run b H) (hc : r.WellBehavedCaller) {j : Nat} (hj : j < r.log.length)
    {owner : Activation r.p} {c : Call} {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    simpleArgsAt (r.states j).public.toSimple c = some (SessionArgs.toSimple c a) :=
  simpleArgsAt_toSimple (r.argsAtLeave hc hj hl)

/-- The `k`-th step's leave state: the leave updates the simple view as the simple host's leave does. -/
theorem Run.simpleLeave (r : Run b H) {j : Nat} (hj : j < r.log.length) {owner : Activation r.p} {c : Call}
    {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    simpleLeaveState (r.states j).public.toSimple c (SessionArgs.toSimple c a) ret
      (SessionWriteback.toSimple c a ret out) = some (r.states (j + 1)).public.toSimple := by
  have hpub := (r.step j hj).publicEffect
  unfold PublicStep at hpub
  rw [hl] at hpub
  exact sessionLeaveState_toSimple hpub


end Leap.EndStatement
