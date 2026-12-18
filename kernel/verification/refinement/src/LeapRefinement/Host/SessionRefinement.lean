module

public import LeapRefinement.Host.SimpleBridge
public import LeapRefinement.Host.EntrySameHistories
public import LeapRefinement.Host.EntryReadsWithin
public import LeapRefinement.Host.FineReplies
public import LeapRefinement.Host.SessionPages
public import LeapRefinement.Host.SessionDraws
public import LeapRefinement.Host.SessionCatch
public import LeapRefinement.Host.SessionPoolBody
public import LeapRefinement.Host.SessionPoolHandles

/-! Single-process host refinement (`(B)`): every run `r : Run b H` on a `WellBehavedHost H` with a
`WellBehavedCaller r` produces a transcript accepted by the simple host (`SimpleHost.RunsOf pureSessionProgram
r.transcript`).

Assembles `Run.simpleStep` and `kernel_refines_simple` from:
- `Run.coarseCursor` (`SimpleBridge`) and `sessionEntry_sameHistories` (`EntrySameHistories`),
- `coarseEntry_sessionSites` (`EntryReadsWithin`),
- `Run.realized_noPagesGet` (`SessionPages`),
- `Run.callDraws_fresh`, `Run.fineDraws_cursorFor`, `Run.noDraws_of_noTarget`, and `fineOp_preserves_fineDraws`
  (`SessionDraws`),
- `Run.catchWorker_replyOK` (`SessionCatch`),
- `Run.checkersRun_replyOK` and `Run.handleWait_replyOK` (`SessionPoolBody`),
- `coarseEntry_handlesBalanced` (`SessionPoolHandles`),
- `fineOp_replyOK_stateless` (`FineReplies`),
- `Run.simpleArgsAtLeave`, `Run.simpleLeave`, and `Run.runsOf_of_steps` (`SimpleBridge`). -/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Occurrence Leap.Statement
open Aeneas.Std.Result (ok)
open Leap.Refinement.Fixpoint (bind_eq_ok)

variable {b : BuildIdentity} {H : Host sessionABI}

/-! ### 1. Transcript projection at `leavePos` and ABI stack membership at leave -/

private theorem projectLeaveReturns_getElem {p : Nat} (log : List (Label sessionABI p)) :
    ∀ (k : Nat) (hk : k < (projectLeaveReturns log).length)
      {owner : Activation p} {c : Call} {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret},
      log[((List.range log.length).filter fun j => isLeave log[j]?).getD k 0]? =
        some ⟨owner, .leaveABI c a ret out⟩ →
      (projectLeaveReturns log)[k] = ⟨c, ret⟩ := by
  induction log using List.reverseRecOn with
  | nil => intro k hk; cases hk
  | append_singleton l x ih =>
    intro k hk owner c a ret out hl
    have hcongr : ((List.range l.length).filter fun j => isLeave (l ++ [x])[j]?) =
        ((List.range l.length).filter fun j => isLeave l[j]?) := by
      apply List.filter_congr
      intro j hj
      rw [List.getElem?_append_left (List.mem_range.mp hj)]
    have hfilt : ((List.range (l ++ [x]).length).filter fun j => isLeave (l ++ [x])[j]?) =
        ((List.range l.length).filter fun j => isLeave l[j]?) ++
        (if isLeave (some x) then [l.length] else []) := by
      rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, hcongr]
      simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
    have hplr : projectLeaveReturns (l ++ [x]) = projectLeaveReturns l ++ projectLeaveReturns [x] := by
      unfold projectLeaveReturns
      rw [List.filterMap_append]
    by_cases hkl : k < (projectLeaveReturns l).length
    · have hkl_f : k < ((List.range l.length).filter fun j => isLeave l[j]?).length := by
        rw [← projectLeaveReturns_length]; exact hkl
      have hj_eq : ((List.range (l ++ [x]).length).filter fun j => isLeave (l ++ [x])[j]?).getD k 0 =
          ((List.range l.length).filter fun j => isLeave l[j]?).getD k 0 := by
        rw [hfilt, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hkl_f,
          List.getD_eq_getElem _ _ hkl_f]
      have hj_lt : ((List.range l.length).filter fun j => isLeave l[j]?).getD k 0 < l.length := by
        rw [List.getD_eq_getElem _ _ hkl_f]
        have hmem := List.getElem_mem hkl_f
        exact List.mem_range.mp (List.mem_filter.mp hmem).1
      rw [hj_eq, List.getElem?_append_left hj_lt] at hl
      have hres := ih k hkl hl
      simp only [hplr]
      rw [List.getElem_append_left hkl]
      exact hres
    · by_cases hlv : isLeave (some x) = true
      · obtain ⟨act, obs⟩ := x
        cases obs <;> simp only [isLeave, Bool.false_eq_true] at hlv
        case leaveABI c' a' ret' out' =>
          have hk_eq : k = (projectLeaveReturns l).length := by
            rw [hplr, List.length_append] at hk
            have hlen1 : (projectLeaveReturns [({ activation := act, observation := .leaveABI c' a' ret' out' } : Label sessionABI p)]).length = 1 := rfl
            omega
          subst hk_eq
          have hj_eq : ((List.range (l ++ [({ activation := act, observation := .leaveABI c' a' ret' out' } : Label sessionABI p)]).length).filter fun j =>
              isLeave (l ++ [({ activation := act, observation := .leaveABI c' a' ret' out' } : Label sessionABI p)])[j]?).getD (projectLeaveReturns l).length 0 =
              l.length := by
            rw [hfilt]
            have his : isLeave (some ({ activation := act, observation := .leaveABI c' a' ret' out' } : Label sessionABI p)) = true := rfl
            simp only [his, ↓reduceIte]
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton, projectLeaveReturns_length]; omega)]
            rw [List.getElem_append_right (by rw [projectLeaveReturns_length])]
            simp [projectLeaveReturns_length]
          rw [hj_eq, List.getElem?_append_right (Nat.le_refl _)] at hl
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hl
          cases hl
          simp only [hplr]
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp [projectLeaveReturns]
      · have hnil : projectLeaveReturns [x] = [] := by
          obtain ⟨act, obs⟩ := x
          cases obs <;> first | exact absurd rfl hlv | rfl
        rw [hplr, hnil, List.append_nil] at hk
        exact absurd hk hkl

/-- The `k`-th transcript event is `⟨c, ret⟩` when `r.log[r.leavePos k]` is `leaveABI c a ret out`. -/
theorem Run.transcript_getElem_eq (r : Run b H) {k : Nat} (hk : k < r.transcript.length)
    {owner : Activation r.p} {c : Call} {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[r.leavePos k]'(r.leavePos_lt hk) = ⟨owner, .leaveABI c a ret out⟩) :
    r.transcript[k] = ⟨c, ret⟩ := by
  have hk_p : k < (projectLeaveReturns r.log).length := by
    simpa [Run.transcript] using hk
  have h1 := projectLeaveReturns_getElem r.log k hk_p (by
    change r.log[r.leavePos k]? = _
    rw [List.getElem?_eq_getElem (r.leavePos_lt hk), hl])
  have h2 : ((projectLeaveReturns r.log).map fun x => (⟨x.1, x.2⟩ : Event))[k]'(by simpa using hk_p) = ⟨c, ret⟩ := by
    rw [List.getElem_map]
    exact congrArg (fun x : (c : Call) × CallReturn c => (⟨x.1, x.2⟩ : Event)) h1
  exact h2

/-- At any `leaveABI c a ret out` position `j`, the returning activation's `.abi c a` frame is on its lane stack. -/
private theorem Run.abi_mem_at_leave (r : Run b H) {j : Nat} (hj : j < r.log.length)
    {owner : Activation r.p} {c : Call} {a : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c a ret}
    (hl : r.log[j] = ⟨owner, .leaveABI c a ret out⟩) :
    ∃ anc f u drops, ⟨owner, anc, .abi c a, f, u, drops⟩ ∈ (r.states j).activations.stack owner.lane := by
  have hstep := (r.step j hj).stack
  rw [hl] at hstep
  have hcur := hstep.current
  change BracketStep r.code owner _ _ (some (.leave c a ret out)) _ _ at hcur
  generalize hst : (r.states j).activations.stack owner.lane = st at hcur
  generalize (r.states (j + 1)).activations.stack owner.lane = af at hcur
  generalize (r.states (j + 1)).activations.nextTicket = nx at hcur
  generalize hop : (some (.leave c a ret out) : Option (Bracket sessionABI r.p)) = op at hcur
  cases hcur with
  | leave _ =>
    cases hop
    exact ⟨none, _, _, _, List.mem_singleton_self _⟩
  | _ => cases hop

/-! ### 2. Stepping a coarse `Body` and its `Body.expand Twin.fineOp` lockstep across one reply -/

private theorem StepsTo.split_head_read {σ : Signature} {α : Type} {b : Body σ α}
    {f f_end : b.Frame} {rep : ReplyAt σ} {rest : Cursor σ}
    (h : StepsTo b.step f (rep :: rest) f_end []) :
    ∃ (f_r : b.Frame) (res : σ.Reply rep.site → b.Frame),
      StepsTo b.step f [] f_r [] ∧
      b.next f_r = .read rep.site rep.arg res ∧
      StepsTo b.step (res rep.val) rest f_end [] := by
  generalize hq : rep :: rest = q at h
  generalize hsuf : ([] : Cursor σ) = suf at h
  induction h with
  | refl _ _ => rw [← hsuf] at hq; cases hq
  | @step f g f_end q q' suf hst htail ih =>
    unfold Body.step at hst
    cases hnf : b.next f with
    | reduce next =>
      simp only [hnf, pureCore] at hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hst)
      cases Sum.inr.inj hg; subst hqq'
      obtain ⟨f_r, res, hpre, hread, hrem⟩ := ih hq hsuf
      subst hsuf
      have h1 : StepsTo b.step f [] g [] := by
        refine .step ?_ (.refl _ _)
        unfold Body.step; simp [hnf, pureCore]
      exact ⟨f_r, res, h1.trans hpre, hread, hrem⟩
    | read k a res =>
      simp only [hnf, bindCore] at hst
      obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hpc)
      cases Sum.inr.inj hg; subst hqq'
      obtain ⟨t, hq_eq⟩ := (takeReply_ok_iff ..).1 htr
      rw [← hq] at hq_eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj hq_eq
      subst hsuf
      exact ⟨f, res, .refl _ _, hnf, htail⟩
    | done _ =>
      simp only [hnf, pureCore] at hst
      cases (Prod.mk.inj (Result.ok_injective hst)).1
    | fail _ | diverge | unwind _ | abort _ => simp [hnf] at hst

private theorem StepsTo.lift_expand_pure {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)} {f f' : b.Frame}
    (h : StepsTo b.step f [] f' []) :
    StepsTo (b.expand op).step (.caller f) [] (.caller f') [] := by
  have aux : ∀ {f f' : b.Frame} {q suf : Cursor σ},
      StepsTo b.step f q f' suf → q = [] → suf = [] →
      StepsTo (b.expand op).step (.caller f) [] (.caller f') [] := by
    intro f f' q suf h
    induction h with
    | refl _ _ => intro _ _; exact .refl _ _
    | @step f g f' q q' suf hst htail ih =>
      intro hq hsuf
      subst hq
      unfold Body.step at hst
      cases hnf : b.next f with
      | reduce next =>
        simp only [hnf, pureCore] at hst
        obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hst)
        cases Sum.inr.inj hg; subst hqq'
        refine .step ?_ (ih rfl hsuf)
        unfold Body.step
        simp [Body.expand, hnf, pureCore]
      | read k a res =>
        simp only [hnf, bindCore] at hst
        obtain ⟨⟨v, r'⟩, htr, _⟩ := bind_eq_ok hst
        obtain ⟨_, hcontra⟩ := (takeReply_ok_iff ..).1 htr
        cases hcontra
      | done _ =>
        simp only [hnf, pureCore] at hst
        cases (Prod.mk.inj (Result.ok_injective hst)).1
      | fail _ | diverge | unwind _ | abort _ => simp [hnf] at hst
  exact aux h rfl rfl

private theorem StepsTo.lift_expand_inOp {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {k : σ.Site} {arg : σ.Arg k} {res : σ.Reply k → b.Frame}
    {g₁ g₂ : (op k arg).Frame} {q suf : Cursor τ}
    (h : StepsTo (op k arg).step g₁ q g₂ suf) :
    StepsTo (b.expand op).step (.inOp k arg res g₁) q (.inOp k arg res g₂) suf := by
  induction h with
  | refl _ _ => exact .refl _ _
  | @step g₁ g_mid g₂ q q' suf hst htail ih =>
    unfold Body.step at hst
    cases hnf : (op k arg).next g₁ with
    | reduce next =>
      simp only [hnf, pureCore] at hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hst)
      cases Sum.inr.inj hg; subst hqq'
      refine .step ?_ ih
      unfold Body.step; simp [Body.expand, hnf, pureCore]
    | read k' a' res' =>
      simp only [hnf, bindCore] at hst
      obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hst
      obtain ⟨hg, hqq'⟩ := Prod.mk.inj (Result.ok_injective hpc)
      cases Sum.inr.inj hg; subst hqq'
      refine .step ?_ ih
      unfold Body.step
      simp only [Body.expand, hnf, bindCore]
      rw [htr]; simp [pureCore]
    | done _ =>
      simp only [hnf, pureCore] at hst
      cases (Prod.mk.inj (Result.ok_injective hst)).1
    | fail _ | diverge | unwind _ | abort _ => simp [hnf] at hst

private theorem StepsTo.expand_op_done {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {k : σ.Site} {arg : σ.Arg k} {res : σ.Reply k → b.Frame}
    {pre : Cursor τ} {val : σ.Reply k}
    (hev : (op k arg).eval (op k arg).entry pre = ok (val, [])) :
    StepsTo (b.expand op).step (.inOp k arg res (op k arg).entry) pre (.caller (res val)) [] := by
  obtain ⟨g_done, hst, hdone⟩ := Body.eval_to_stepsTo (op k arg) _ _ _ _ hev
  have h1 := StepsTo.lift_expand_inOp (b := b) (op := op) (k := k) (arg := arg) (res := res) hst
  refine h1.trans (.step ?_ (.refl _ _))
  unfold Body.step
  simp [Body.expand, hdone, pureCore]

/-! ### 3. Unified per-reply discharge for all non-draw session keys -/

private theorem sessionCoarseSite_cases {s : PureSite}
    (hs : sessionCoarseSite s = true) (hnpg : ∀ k, s ≠ .pagesGet k) :
    keepsReplyState s = true ∨ s = .nextCheckpoint ∨ s = .checkersRun ∨ s = .handleWait ∨
    ∃ ck, s = .catchWorker ck := by
  cases s with
  | pagesGet k => exact absurd rfl (hnpg k)
  | nextCheckpoint => exact .inr (.inl rfl)
  | checkersRun => exact .inr (.inr (.inl rfl))
  | handleWait => exact .inr (.inr (.inr (.inl rfl)))
  | catchWorker ck => exact .inr (.inr (.inr (.inr ⟨ck, rfl⟩)))
  | _ => exact .inl (by simp [sessionCoarseSite, keepsReplyState] at hs ⊢)

/-- Discharge one non-draw coarse reply `⟨key, arg, val, tk⟩` in a session call, advancing `p_cur` and preserving
`hlives`, for every key reachable by a session entry (`keepsReplyState`, `catchWorker`, `checkersRun`, `handleWait`). -/
private theorem Run.nonDraw_step (hH : WellBehavedHost H) (r : Run b H)
    {j p_cur : Nat} (hpj : p_cur ≤ j) (hj : j ≤ r.log.length)
    {owner : Activation r.p} {c0 : Call} {a0 : SessionArgs c0}
    (habi_owner : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (r.states j).activations.stack owner.lane)
    {key : PureSite} {arg : PureSite.Arg key} {val : PureSite.Reply key} {tk : Nat}
    (hkey_nd : key ≠ .nextCheckpoint)
    (hkey_sess : sessionCoarseSite key = true)
    (hkey_npg : ∀ k, key ≠ .pagesGet k)
    {res : PureSite.Reply key → (coarseEntry c0 a0).body.Frame}
    (hexp_inOp : StepsTo ((coarseEntry c0 a0).body.expand Twin.fineOp).step
      (.caller (coarseEntry c0 a0).body.entry)
      (cursorFor owner (r.log.take p_cur))
      (.inOp key arg res (Twin.fineOp key arg).entry) [])
    {q mid : Cursor Generated.signature}
    (hrun : (Twin.fineOp key arg).eval (Twin.fineOp key arg).entry q = ok (val, mid))
    (hcur : cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_cur) ++ q)
    {hs hs' : List (WorkHandle × parse.Work)}
    (hpool : PoolStep hs ⟨key, arg, val, tk⟩ hs')
    (hlives : ∀ hw ∈ hs, ∃ lh : LiveHandle r owner c0 a0 hw.1 hw.2, lh.mutexPos < p_cur)
    (ownerInput : Option InputId) :
    ∃ p_next, p_cur ≤ p_next ∧ p_next ≤ j ∧
      cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_next) ++ mid ∧
      (∀ hw ∈ hs', ∃ lh : LiveHandle r owner c0 a0 hw.1 hw.2, lh.mutexPos < p_next) ∧
      (∀ d : Draws, ReplyOK pureSessionProgram.closures ownerInput
        ⟨d, hs, none, none⟩ ⟨key, arg, val, tk⟩ ⟨d, hs', none, none⟩) := by
  have hq_suf : q <:+ cursorFor owner (r.log.take j) := ⟨cursorFor owner (r.log.take p_cur), hcur.symm⟩
  obtain ⟨pre_op, hq_eq, -⟩ := Body.eval_truncate _ hrun
  obtain ⟨p_adv, hpadv_ge, hpadv_le, -, hrem_adv⟩ :=
    cursorFor_advance owner r.log pre_op hpj hj (hq_eq ▸ hcur)
  rcases sessionCoarseSite_cases hkey_sess hkey_npg with hkeep | rfl | rfl | rfl | ⟨ck, rfl⟩
  · -- Case 1: `keepsReplyState key = true`
    have hhs_eq : hs' = hs := by
      cases hpool with
      | other _ => rfl
      | runOk | runErr | wait _ => simp [keepsReplyState] at hkeep
    subst hs'
    have hrow : AllReplies FineRowOK q := by
      have hall := r.cursor_fineRowOK hH hj owner
      intro x hx; obtain ⟨u, hu⟩ := hq_suf; exact hall x (hu ▸ List.mem_append_right u hx)
    refine ⟨p_adv, hpadv_ge, hpadv_le, hrem_adv, ?_, fun d =>
      fineOp_replyOK_stateless pureSessionProgram.closures ownerInput hkeep hrun hrow ⟨d, hs, none, none⟩ tk⟩
    intro hw hhw
    obtain ⟨lh, hlt⟩ := hlives hw hhw
    exact ⟨lh, by omega⟩
  · -- Case 2: `.nextCheckpoint` (contradicts `hkey_nd`)
    exact absurd rfl hkey_nd
  · -- Case 3: `.checkersRun`
    obtain ⟨c_ch, work⟩ := arg
    have hcr := r.checkersRun_replyOK hH hpj hj hexp_inOp hrun hcur ownerInput ⟨[], hs, none, none⟩ hlives tk
    cases val with
    | Ok h =>
      obtain ⟨p_next, lh, h1, h2, hpmx_lt, hrem, hrok⟩ := hcr
      have hhs_eq : hs' = (h, work) :: hs := by
        cases hpool with
        | runOk => rfl
        | other hnp => simp [noPoolSite] at hnp
      subst hhs_eq
      have hfresh : ∀ p ∈ hs, p.1 ≠ h := by
        cases hrok with
        | runOk hf => exact hf
      refine ⟨p_next, h1, h2, hrem, ?_, fun d => .runOk hfresh⟩
      intro hw hhw
      rcases List.mem_cons.mp hhw with rfl | htail
      · exact ⟨lh, hpmx_lt⟩
      · obtain ⟨lh', hlt'⟩ := hlives hw htail
        exact ⟨lh', by omega⟩
    | Err e =>
      obtain ⟨p_next, h1, h2, hrem, -⟩ := hcr
      have hhs_eq : hs' = hs := by
        cases hpool with
        | runErr => rfl
        | other hnp => simp [noPoolSite] at hnp
      subst hhs_eq
      refine ⟨p_next, h1, h2, hrem, ?_, fun d => .runErr⟩
      intro hw hhw
      obtain ⟨lh', hlt'⟩ := hlives hw hhw
      exact ⟨lh', by omega⟩
  · -- Case 4: `.handleWait`
    cases hpool with
    | other hnp => simp [noPoolSite] at hnp
    | wait hperm =>
      obtain ⟨lh, hlh_lt⟩ := hlives _ (hperm.symm.subset List.mem_cons_self)
      refine ⟨p_adv, hpadv_ge, hpadv_le, hrem_adv, ?_, fun d =>
        r.handleWait_replyOK hH hpj hj habi_owner lh hlh_lt hrun hcur ownerInput hperm tk⟩
      intro hw hhw
      obtain ⟨lh', hlt'⟩ := hlives hw (hperm.symm.subset (List.mem_cons_of_mem _ hhw))
      exact ⟨lh', by omega⟩
  · -- Case 5: `.catchWorker ck`
    have hhs_eq : hs' = hs := by
      cases hpool with
      | other _ => rfl
    subst hs'
    refine ⟨p_adv, hpadv_ge, hpadv_le, hrem_adv, ?_, fun d =>
      r.catchWorker_replyOK hH hj owner hrun hq_suf ownerInput ⟨d, hs, none, none⟩ tk⟩
    intro hw hhw
    obtain ⟨lh, hlt⟩ := hlives hw hhw
    exact ⟨lh, by omega⟩

/-! ### 4. Lockstep induction assembling `SimpleReplies`, `Run.simpleStep`, and `kernel_refines_simple` -/

private theorem Run.simpleReplies_of_noTarget (hH : WellBehavedHost H) (r : Run b H)
    {j : Nat} (hj : j ≤ r.log.length)
    {owner : Activation r.p} {c0 : Call} {a0 : SessionArgs c0}
    (habi_owner : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (r.states j).activations.stack owner.lane)
    {q : Cursor Generated.signature} {cs : Cursor pureSignature}
    (hreal : RealizedBy Twin.fineOp q cs [])
    (hnodraw : ∀ x ∈ q, ∀ arg ans t, x = ⟨.atomicUpdate, arg, ans, t⟩ → replyDraw ans = none)
    (hsites : AllReplies (fun x => sessionCoarseSite x.site = true) cs)
    (hnpg : AllReplies (fun (x : ReplyAt pureSignature) => ∀ k, x.site ≠ .pagesGet k) cs) :
    ∀ {p_cur : Nat} {f f_end : (coarseEntry c0 a0).body.Frame} {hs : List (WorkHandle × parse.Work)} (base : Draws),
      p_cur ≤ j →
      cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_cur) ++ q →
      StepsTo (coarseEntry c0 a0).body.step f cs f_end [] →
      StepsTo ((coarseEntry c0 a0).body.expand Twin.fineOp).step
        (.caller (coarseEntry c0 a0).body.entry) (cursorFor owner (r.log.take p_cur)) (.caller f) [] →
      PoolSteps hs cs [] →
      (∀ hw ∈ hs, ∃ lh : LiveHandle r owner c0 a0 hw.1 hw.2, lh.mutexPos < p_cur) →
      SimpleReplies pureSessionProgram.closures none ⟨base, hs, none, none⟩ cs ⟨base, [], none, none⟩ := by
  generalize hrest : ([] : Cursor Generated.signature) = rest at hreal
  induction hreal with
  | nil q =>
    intro p_cur f f_end hs base _ _ _ _ hpool _
    cases hpool
    exact .nil
  | @cons key arg val tk q mid rest cs' run tail ih =>
    intro p_cur f f_end hs base hpj hcur hcoarse hexp hpool hlives
    subst hrest
    have hmid_suf : mid <:+ q := Body.eval_suffix _ _ _ _ _ run
    have hnodraw_mid : ∀ x ∈ mid, ∀ a' ans t', x = ⟨.atomicUpdate, a', ans, t'⟩ → replyDraw ans = none := by
      intro x hx; obtain ⟨u, hu⟩ := hmid_suf; exact hnodraw x (hu ▸ List.mem_append_right u hx)
    obtain ⟨f_r, res_f, hpre_pure, hread_f, hcoarse_next⟩ := StepsTo.split_head_read hcoarse
    have hexp_inOp : StepsTo ((coarseEntry c0 a0).body.expand Twin.fineOp).step
        (.caller (coarseEntry c0 a0).body.entry) (cursorFor owner (r.log.take p_cur))
        (.inOp key arg res_f (Twin.fineOp key arg).entry) [] := by
      have h1 := hexp.trans (StepsTo.lift_expand_pure hpre_pure)
      refine h1.trans (.step ?_ (.refl _ _))
      unfold Body.step; simp [Body.expand, hread_f, pureCore]
    obtain ⟨pre_op, hq_eq, hrun_pre⟩ := Body.eval_truncate _ run
    have hexp_step : ∀ {p_next : Nat},
        cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_next) ++ mid →
        StepsTo ((coarseEntry c0 a0).body.expand Twin.fineOp).step
          (.caller (coarseEntry c0 a0).body.entry) (cursorFor owner (r.log.take p_next)) (.caller (res_f val)) [] := by
      intro p_next hrem
      have hcur_next : cursorFor owner (r.log.take p_next) = cursorFor owner (r.log.take p_cur) ++ pre_op := by
        have h1 : cursorFor owner (r.log.take p_next) ++ mid = (cursorFor owner (r.log.take p_cur) ++ pre_op) ++ mid := by
          rw [← hrem, hcur, hq_eq, List.append_assoc]
        exact List.append_cancel_right h1
      rw [hcur_next]
      have h2 := hexp_inOp.append_right pre_op
      simpa using h2.trans (StepsTo.expand_op_done hrun_pre)
    cases hpool with
    | @cons _ hs₁ _ _ _ hps hpool_tail =>
      by_cases hk : key = .nextCheckpoint
      · subst hk
        have hhs_eq : hs₁ = hs := by
          cases hps with
          | other _ => rfl
        subst hs₁
        obtain ⟨ans, t', rfl, rfl⟩ := nextCheckpoint_fine run
        have hans := hnodraw _ List.mem_cons_self _ _ _ rfl
        obtain ⟨p_next, h1, h2, -, hrem⟩ := cursorFor_advance owner r.log pre_op hpj hj (hq_eq ▸ hcur)
        refine .cons (by simpa [hans] using ReplyOK.drawNone)
          (ih hnodraw_mid (fun y hy => hsites y (List.mem_cons_of_mem _ hy))
            (fun y hy => hnpg y (List.mem_cons_of_mem _ hy)) rfl base h2 hrem hcoarse_next (hexp_step hrem) hpool_tail ?_)
        intro hw hhw; obtain ⟨lh, hlt⟩ := hlives hw hhw; exact ⟨lh, by omega⟩
      · obtain ⟨p_next, h1, h2, hrem, hlives', hrok⟩ :=
          r.nonDraw_step hH hpj hj habi_owner hk (hsites _ List.mem_cons_self) (hnpg _ List.mem_cons_self)
            hexp_inOp run hcur hps hlives none
        exact .cons (hrok base)
          (ih hnodraw_mid (fun y hy => hsites y (List.mem_cons_of_mem _ hy))
            (fun y hy => hnpg y (List.mem_cons_of_mem _ hy)) rfl base h2 hrem hcoarse_next (hexp_step hrem) hpool_tail hlives')

private theorem Run.simpleReplies_of_draws (hH : WellBehavedHost H) (r : Run b H)
    {j : Nat} (hj : j ≤ r.log.length)
    {owner : Activation r.p} {c0 : Call} {a0 : SessionArgs c0}
    (habi_owner : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (r.states j).activations.stack owner.lane)
    {iid : InputId} {q : Cursor Generated.signature} {cs : Cursor pureSignature}
    (hreal : RealizedBy Twin.fineOp q cs [])
    (hsites : AllReplies (fun x => sessionCoarseSite x.site = true) cs)
    (hnpg : AllReplies (fun (x : ReplyAt pureSignature) => ∀ k, x.site ≠ .pagesGet k) cs) :
    ∀ {p_cur : Nat} {f f_end : (coarseEntry c0 a0).body.Frame} {hs : List (WorkHandle × parse.Work)}
      {draws : Draws} (base : Draws),
      fineDraws iid q = draws →
      (∀ m o, draws[m]? = some (iid, o) → FreshDraw ((draws.take m).reverse ++ base) iid o) →
      p_cur ≤ j →
      cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_cur) ++ q →
      StepsTo (coarseEntry c0 a0).body.step f cs f_end [] →
      StepsTo ((coarseEntry c0 a0).body.expand Twin.fineOp).step
        (.caller (coarseEntry c0 a0).body.entry) (cursorFor owner (r.log.take p_cur)) (.caller f) [] →
      PoolSteps hs cs [] →
      (∀ hw ∈ hs, ∃ lh : LiveHandle r owner c0 a0 hw.1 hw.2, lh.mutexPos < p_cur) →
      SimpleReplies pureSessionProgram.closures (some iid) ⟨base, hs, none, none⟩ cs
        ⟨draws.reverse ++ base, [], none, none⟩ := by
  generalize hrest : ([] : Cursor Generated.signature) = rest at hreal
  induction hreal with
  | nil q =>
    intro p_cur f f_end hs draws base hfd _ _ _ _ _ hpool _
    subst hrest
    cases hpool
    have hnil : draws = [] := by rw [← hfd]; rfl
    subst hnil
    exact .nil
  | @cons key arg val tk q mid rest cs' run tail ih =>
    intro p_cur f f_end hs draws base hfd hfresh hpj hcur hcoarse hexp hpool hlives
    subst hrest
    obtain ⟨f_r, res_f, hpre_pure, hread_f, hcoarse_next⟩ := StepsTo.split_head_read hcoarse
    have hexp_inOp : StepsTo ((coarseEntry c0 a0).body.expand Twin.fineOp).step
        (.caller (coarseEntry c0 a0).body.entry) (cursorFor owner (r.log.take p_cur))
        (.inOp key arg res_f (Twin.fineOp key arg).entry) [] := by
      have h1 := hexp.trans (StepsTo.lift_expand_pure hpre_pure)
      refine h1.trans (.step ?_ (.refl _ _))
      unfold Body.step; simp [Body.expand, hread_f, pureCore]
    obtain ⟨pre_op, hq_eq, hrun_pre⟩ := Body.eval_truncate _ run
    have hexp_step : ∀ {p_next : Nat},
        cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_next) ++ mid →
        StepsTo ((coarseEntry c0 a0).body.expand Twin.fineOp).step
          (.caller (coarseEntry c0 a0).body.entry) (cursorFor owner (r.log.take p_next)) (.caller (res_f val)) [] := by
      intro p_next hrem
      have hcur_next : cursorFor owner (r.log.take p_next) = cursorFor owner (r.log.take p_cur) ++ pre_op := by
        have h1 : cursorFor owner (r.log.take p_next) ++ mid = (cursorFor owner (r.log.take p_cur) ++ pre_op) ++ mid := by
          rw [← hrem, hcur, hq_eq, List.append_assoc]
        exact List.append_cancel_right h1
      rw [hcur_next]
      have h2 := hexp_inOp.append_right pre_op
      simpa using h2.trans (StepsTo.expand_op_done hrun_pre)
    cases hpool with
    | @cons _ hs₁ _ _ _ hps hpool_tail =>
      by_cases hk : key = .nextCheckpoint
      · subst hk
        have hhs_eq : hs₁ = hs := by
          cases hps with
          | other _ => rfl
        subst hs₁
        obtain ⟨ans, t', rfl, rfl⟩ := nextCheckpoint_fine run
        obtain ⟨p_next, h1, h2, -, hrem⟩ := cursorFor_advance owner r.log pre_op hpj hj (hq_eq ▸ hcur)
        have hlives' : ∀ hw ∈ hs, ∃ lh : LiveHandle r owner c0 a0 hw.1 hw.2, lh.mutexPos < p_next := fun hw hhw => by
          obtain ⟨lh, hlt⟩ := hlives hw hhw; exact ⟨lh, by omega⟩
        cases hans : replyDraw ans with
        | none =>
          have hfd' : fineDraws iid mid = draws := by
            simpa [fineDraws, hans] using hfd
          refine .cons (by simpa [hans] using ReplyOK.drawNone)
            (ih (fun y hy => hsites y (List.mem_cons_of_mem _ hy))
              (fun y hy => hnpg y (List.mem_cons_of_mem _ hy))
              rfl base hfd' hfresh h2 hrem hcoarse_next (hexp_step hrem) hpool_tail hlives')
        | some o' =>
          have hfd_cons : (iid, (⟨o'.toBitVec⟩ : U64)) :: fineDraws iid mid = draws := by
            simpa [fineDraws, hans] using hfd
          have h0 : FreshDraw base iid ⟨o'.toBitVec⟩ := by
            have := hfresh 0 ⟨o'.toBitVec⟩ (by rw [← hfd_cons]; rfl)
            simpa using this
          have hfresh_tail : ∀ m o, (fineDraws iid mid)[m]? = some (iid, o) →
              FreshDraw (((fineDraws iid mid).take m).reverse ++ ((iid, (⟨o'.toBitVec⟩ : U64)) :: base)) iid o := by
            intro m o hm
            have hsucc := hfresh (m + 1) o (by rw [← hfd_cons]; simpa using hm)
            rw [← hfd_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at hsucc
            exact hsucc
          have hstep : ReplyOK pureSessionProgram.closures (some iid) ⟨base, hs, none, none⟩
              ⟨.nextCheckpoint, arg, some (⟨o'.toBitVec⟩ : U64), tk⟩
              ⟨(iid, (⟨o'.toBitVec⟩ : U64)) :: base, hs, none, none⟩ :=
            ReplyOK.drawSome rfl h0
          have htail := ih (fun y hy => hsites y (List.mem_cons_of_mem _ hy))
            (fun y hy => hnpg y (List.mem_cons_of_mem _ hy))
            rfl ((iid, (⟨o'.toBitVec⟩ : U64)) :: base) rfl hfresh_tail h2 hrem hcoarse_next (hexp_step hrem) hpool_tail hlives'
          rw [← hfd_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact .cons (by simpa [hans] using hstep) htail
      · have hfd' : fineDraws iid mid = draws := (fineOp_preserves_fineDraws hk run iid).symm.trans hfd
        obtain ⟨p_next, h1, h2, hrem, hlives', hrok⟩ :=
          r.nonDraw_step hH hpj hj habi_owner hk (hsites _ List.mem_cons_self) (hnpg _ List.mem_cons_self)
            hexp_inOp run hcur hps hlives (some iid)
        exact .cons (hrok base)
          (ih (fun y hy => hsites y (List.mem_cons_of_mem _ hy))
            (fun y hy => hnpg y (List.mem_cons_of_mem _ hy))
            rfl base hfd' hfresh h2 hrem hcoarse_next (hexp_step hrem) hpool_tail hlives')

/-- Each returned public call `k` in a `WellBehavedHost` run with a `WellBehavedCaller` is a `SimpleStep` of
`pureSessionProgram`. -/
theorem Run.simpleStep (hH : WellBehavedHost H) (r : Run b H) (hc : r.WellBehavedCaller)
    {k : Nat} (hk : k < r.transcript.length) :
    SimpleStep pureSessionProgram (r.drawsBefore k)
      (r.states (r.leavePos k)).public.toSimple r.transcript[k]
      (r.states (r.leavePos k + 1)).public.toSimple (r.drawsBefore (k + 1)) := by
  set j := r.leavePos k
  have hj : j < r.log.length := r.leavePos_lt hk
  obtain ⟨owner, c, a, ret, out, hl⟩ := r.leavePos_isLeave hk
  have htr_eq : r.transcript[k] = ⟨c, ret⟩ := r.transcript_getElem_eq hk hl
  rw [htr_eq]
  obtain ⟨cs, hcs, hreal⟩ := r.coarseCursor hj hl (coarseEntry c a).body (sessionEntry_sameHistories c a)
  have hpure := (coarseEntry c a).pure cs ret out hcs
  have hargs := r.simpleArgsAtLeave hc hj hl
  have hleave := r.simpleLeave hj hl
  have habi := r.abi_mem_at_leave hj hl
  have hsites : AllReplies (fun x => sessionCoarseSite x.site = true) cs := by
    obtain ⟨pre, hpre_eq, hpre⟩ := (coarseEntry_sessionSites c a).eval_consumed hcs
    rw [List.append_nil] at hpre_eq; subst hpre_eq; exact hpre
  have hnpg : AllReplies (fun (x : ReplyAt pureSignature) => ∀ k', x.site ≠ .pagesGet k') cs :=
    r.realized_noPagesGet hH (Nat.le_of_lt hj) owner hreal
  obtain ⟨pre_bal, hbal_eq, hpool⟩ := coarseEntry_handlesBalanced c a cs _ [] hcs
  rw [List.append_nil] at hbal_eq; subst hbal_eq
  obtain ⟨f_end, hcoarse, -⟩ := Body.eval_to_stepsTo (coarseEntry c a).body _ _ _ _ hcs
  have hcur0 : cursorFor owner (r.log.take j) = cursorFor owner (r.log.take 0) ++ cursorFor owner (r.log.take j) := by
    simp [cursorFor]
  have hexp0 : StepsTo ((coarseEntry c a).body.expand Twin.fineOp).step
      (.caller (coarseEntry c a).body.entry) (cursorFor owner (r.log.take 0))
      (.caller (coarseEntry c a).body.entry) [] := by
    simp only [List.take_zero, cursorFor, List.filterMap_nil]
    exact .refl _ _
  have hlives0 : ∀ hw ∈ ([] : List (WorkHandle × parse.Work)),
      ∃ lh : LiveHandle r owner c a hw.1 hw.2, lh.mutexPos < 0 := fun _ h => by cases h
  refine SimpleStep.intro (SessionArgs.toSimple c a) cs (SessionWriteback.toSimple c a ret out) none hargs hpure ?_ hleave
  change SimpleReplies pureSessionProgram.closures (Call.targetInput c)
    ⟨r.drawsBefore k, [], none, none⟩ cs
    ⟨(r.callDraws j).reverse ++ r.drawsBefore k, [], none, none⟩
  cases hti : Call.targetInput c with
  | none =>
    have hcd_nil : r.callDraws j = [] := by
      unfold Run.callDraws
      rw [List.getElem?_eq_getElem hj, hl]
      simp [hti]
    rw [hcd_nil, List.reverse_nil, List.nil_append]
    exact r.simpleReplies_of_noTarget hH (Nat.le_of_lt hj) habi hreal
      (r.noDraws_of_noTarget hc hj hl hti) hsites hnpg (r.drawsBefore k)
      (Nat.zero_le j) hcur0 hcoarse hexp0 hpool hlives0
  | some iid =>
    have hfd := r.fineDraws_cursorFor hc hj hl hti
    refine r.simpleReplies_of_draws hH (Nat.le_of_lt hj) habi hreal hsites hnpg
      (r.drawsBefore k) hfd ?_ (Nat.zero_le j) hcur0 hcoarse hexp0 hpool hlives0
    intro m o hm
    exact r.callDraws_fresh hH hc hk hl hti hm

/-- Single-process host refinement `(B)`: every run of a pinned kernel on any `WellBehavedHost` under a
`WellBehavedCaller` produces a transcript accepted by the simple host (`SimpleHost.RunsOf pureSessionProgram`). -/
theorem kernel_refines_simple {b : BuildIdentity} {H : Host sessionABI}
    (hH : WellBehavedHost H) (r : Run b H) (hc : r.WellBehavedCaller) :
    SimpleHost.RunsOf pureSessionProgram r.transcript :=
  r.runsOf_of_steps (fun _ hk => r.simpleStep hH hc hk)

end Leap.EndStatement
