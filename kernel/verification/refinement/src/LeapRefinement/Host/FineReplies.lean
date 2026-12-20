module

public import LeapRefinement.Host.SimpleBridge
public import LeapRefinement.Host.FinePages

/-! (B), obligation 3 for the keys whose simple-host rule keeps the reply state: a returning fine run of the key's
interpretation (`Twin.fineOp`) on replies that obey their fine rows gives a reply the simple host's rule allows in
every reply state. The fine rows used are the reply-value clauses of `SiteEffect`, which a well-behaved host's
transitions satisfy at every site return outside the limits group. -/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated
open Leap.Host.Transfer (ArcReplyOK)

/-! ### A body's run consumes a prefix of its cursor -/

section Consumption

variable {σ : Signature} {α : Type}

theorem Body.step_suffix (b : Body σ α) (f : b.Frame) {q mid : Cursor σ} {x : Sum α b.Frame}
    (h : b.step f q = ok (x, mid)) : mid <:+ q := by
  unfold Body.step at h
  cases hn : b.next f with
  | reduce next =>
    simp only [hn, pureCore] at h
    rw [← (Prod.mk.inj (Result.ok_injective h)).2]
  | read site arg resume =>
    simp only [hn, bindCore] at h
    obtain ⟨⟨v, r1⟩, h1, h2⟩ := bind_eq_ok h
    unfold pureCore at h2
    rw [← (Prod.mk.inj (Result.ok_injective h2)).2]
    obtain ⟨t, rfl⟩ := (takeReply_ok_iff _ _ _ _ _).1 h1
    exact List.suffix_cons _ _
  | done v =>
    simp only [hn, pureCore] at h
    rw [← (Prod.mk.inj (Result.ok_injective h)).2]
  | fail e => simp [hn] at h
  | diverge => simp [hn] at h
  | unwind e => simp [hn] at h
  | abort e => simp [hn] at h

/-- A returning run of a body leaves a suffix of its cursor. -/
theorem Body.eval_suffix (b : Body σ α) : ∀ (f : b.Frame) (q : Cursor σ) (a : α) (rest : Cursor σ),
    b.eval f q = ok (a, rest) → rest <:+ q := by
  unfold Body.eval
  partial_induct repeatCore
  intro loop ih f q a rest run
  obtain ⟨⟨op, mid⟩, h, run⟩ := bind_eq_ok run
  have hstep := Body.step_suffix b f h
  cases op with
  | inl out =>
    cases Result.ok_injective run
    exact hstep
  | inr g => exact (ih g mid a rest run).trans hstep

end Consumption

/-- A realized coarse cursor obeys `P` when every operation's returning run on fine replies obeying `Q` gives a reply
obeying `P`. -/
theorem RealizedBy.allReplies {σ τ : Signature} {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {P : ReplyAt σ → Prop} {Q : ReplyAt τ → Prop}
    (hop : ∀ k a (q : Cursor τ) v mid, (op k a).eval (op k a).entry q = ok (v, mid) → AllReplies Q q →
      ∀ t, P ⟨k, a, v, t⟩)
    {q rest : Cursor τ} {cs : Cursor σ} (h : RealizedBy op q cs rest) (hq : AllReplies Q q) : AllReplies P cs := by
  induction h with
  | nil q => intro r hr; cases hr
  | @cons k a v t q mid rest cs run tail ih =>
    have hmid : AllReplies Q mid := by
      obtain ⟨u, hu⟩ := Body.eval_suffix _ _ _ _ _ run
      intro r hr
      exact hq r (hu ▸ List.mem_append_right u hr)
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop k a q v mid run hq t
    · exact ih hmid r hr

/-! ### The fine rows' reply-value clauses -/

/-- The reply-value clauses of a fine site's row (`SiteEffect`): the exclusive borrow, the capacity bounds and the
payload of a new `Mutex`. -/
def FineRowOK : ReplyAt Generated.signature → Prop
  | ⟨.exclusive _, arg, reply, _⟩ => ArcReplyOK arg reply
  | ⟨.vecCapacity _, arg, reply, _⟩ => arg.val.length ≤ reply.val
  | ⟨.hintTailCapacity, arg, reply, _⟩ => arg.contents.entries.length ≤ reply.val
  | ⟨.cacheCapacity, arg, reply, _⟩ => arg.contents.entries.length ≤ reply.val
  | ⟨.mutexNew _, arg, reply, _⟩ => reply.init = arg
  | _ => True

theorem siteEffect_fineRowOK {p : Nat} {owner : Activation p} {tls : ThreadLocal p} {pos : Nat} {s t : CellState p}
    {r : ReplyAt Generated.signature} {preds : List Nat} (h : SiteEffect owner tls pos s r t preds) : FineRowOK r := by
  obtain ⟨site, arg, reply, ticket⟩ := r
  cases site
  case exclusive k => exact h.1
  case vecCapacity k => exact h.1
  case hintTailCapacity => exact h.1
  case cacheCapacity => exact h.1
  case mutexNew m =>
    cases m with
    | idle => rcases h.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    | _ => obtain ⟨rfl, -⟩ := h; rfl
  all_goals trivial

theorem FineRowOK.exclusiveOK {r : ReplyAt Generated.signature} (h : FineRowOK r) : FinePages.ExclusiveOK r := by
  obtain ⟨site, arg, reply, ticket⟩ := r
  cases site <;> first | exact h | trivial

theorem FineRowOK.mutexNewOK {r : ReplyAt Generated.signature} (h : FineRowOK r) : FinePages.MutexNewOK r := by
  obtain ⟨site, arg, reply, ticket⟩ := r
  cases site <;> first | exact h | trivial

variable {b : BuildIdentity} {H : Host sessionABI}

/-- On a well-behaved host, every reply an activation consumed before position `j` obeys its fine row. -/
theorem Run.cursor_fineRowOK (hH : WellBehavedHost H) (r : Run b H) {j : Nat} (hj : j ≤ r.log.length)
    (owner : Activation r.p) : AllReplies FineRowOK (cursorFor owner (r.log.take j)) := by
  intro x hx
  obtain ⟨l, hl, hdr⟩ := List.mem_filterMap.1 hx
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl
  simp only [List.length_take] at hp
  have hpl : p < r.log.length := by omega
  rw [List.getElem_take] at hdr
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
      · -- limits group: its sites carry no reply-value clause
        obtain ⟨site, arg, reply, ticket⟩ := x
        cases site <;> trivial
      · obtain ⟨tls, -, heff⟩ := heff
        exact siteEffect_fineRowOK heff
    · cases hdr
  all_goals simp [directReply] at hdr

/-! ### The keys that keep the reply state -/

theorem gread_ok {σ : Signature} {k : σ.Site} {arg : σ.Arg k} {v : σ.Reply k} {q rest : Cursor σ}
    (h : (Body.read k arg).eval (Body.read k arg).entry q = ok (v, rest)) : ∃ t, q = ⟨k, arg, v, t⟩ :: rest := by
  have h' : takeReply (σ := σ) k arg q = ok (v, rest) := by rw [← Body.read_eval]; exact h
  exact (takeReply_ok_iff k arg v q rest).1 h'

/-- A proof-side classification: the cut keys whose simple-host rule keeps the reply state, and constrains the reply at most through the fine
rows: memory, the claim queue, `BufWriter::new`, the mapped image, Arc operations, the page cache except `pagesGet`,
and limits. -/
def keepsReplyState : PureSite → Bool
  | .vecCapacity _ | .mapCapacity _ | .storeSize | .claimRange | .claimQueueNew | .bufNew | .mappedAligned
  | .stagingLockNew | .stagingLock | .stagingUnlock
  | .arcGetMut _ | .arcStrongCount _ | .arcPtrEqImage | .idleMutexNew
  | .pagesNew _ | .pagesTrim _ | .pagesShare _ | .pagesRenewed _ | .pagesBytes _ | .pagesIsShared _
  | .limitsDeclaring | .cancelNever | .cancelPoll => true
  | .nextCheckpoint | .checkersRun | .handleWait | .catchWorker _ | .stagedCreate | .bufWriteAll
  | .bufStreamPosition | .bufSeek | .bufFlush | .bufIntoInner | .fileSyncAll | .fsRename | .fsRemoveFile
  | .pagesGet _ => false

/-- Obligation 3 at the keys that keep the reply state: a returning fine run on replies obeying their rows replies
what the simple host's rule allows, in every reply state. -/
theorem fineOp_replyOK_stateless (closures : PureClosures) (owner : Option InputId) {k : PureSite}
    (hk : keepsReplyState k = true) {a : PureSite.Arg k} {q mid : Cursor Generated.signature} {v : PureSite.Reply k}
    (h : (Twin.fineOp k a).eval (Twin.fineOp k a).entry q = ok (v, mid)) (hq : AllReplies FineRowOK q)
    (σ : ReplyState) (t : Nat) : ReplyOK closures owner σ ⟨k, a, v, t⟩ σ := by
  cases k <;> simp only [keepsReplyState, reduceCtorEq] at hk
  case vecCapacity kind =>
    refine .vecCapacity ?_
    cases kind <;> (obtain ⟨t', rfl⟩ := gread_ok h) <;> exact hq _ List.mem_cons_self
  case mapCapacity kind =>
    refine .mapCapacity ?_
    cases kind <;> (obtain ⟨t', rfl⟩ := gread_ok h) <;> exact hq _ List.mem_cons_self
  case arcGetMut kind =>
    cases kind <;> (obtain ⟨t', rfl⟩ := gread_ok h) <;>
      exact .arcGetMut (hq _ List.mem_cons_self).1 (hq _ List.mem_cons_self).2
  case pagesNew kind =>
    obtain ⟨image, len⟩ := a
    exact .pagesNew (FinePages.pagesNew_rule kind h (fun r hr => (hq r hr).mutexNewOK))
  case pagesTrim kind =>
    obtain ⟨p, limit⟩ := a
    exact .pagesTrim (FinePages.pagesTrim_rule kind h (fun r hr => (hq r hr).exclusiveOK))
  case pagesShare kind => exact .pagesShare (FinePages.pagesShare_rule kind h)
  case pagesRenewed kind =>
    exact .pagesRenewed (FinePages.pagesRenewed_rule kind h (fun r hr => (hq r hr).mutexNewOK))
  case storeSize => exact .storeSize
  case claimRange => exact .claimRange
  case claimQueueNew => exact .claimQueueNew
  case bufNew => exact .bufNew
  case stagingLockNew => exact .stagingLockNew
  case stagingLock => exact .stagingLock
  case stagingUnlock => exact .stagingUnlock
  case mappedAligned => exact .mappedAligned
  case arcStrongCount => exact .arcStrongCount
  case arcPtrEqImage => exact .arcPtrEqImage
  case idleMutexNew => exact .idleMutexNew
  case pagesBytes => exact .pagesBytes
  case pagesIsShared => exact .pagesIsShared
  case limitsDeclaring => exact .limitsDeclaring
  case cancelNever => exact .cancelNever
  case cancelPoll => exact .cancelPoll

/-! ### Composition over keys that keep the reply state -/

/-- Obligation 4 where every coarse reply keeps the reply state. -/
theorem simpleReplies_of_stateless {closures : PureClosures} {owner : Option InputId} {cs : Cursor pureSignature}
    (h : AllReplies (fun r => ∀ σ, ReplyOK closures owner σ r σ) cs) (σ : ReplyState) :
    SimpleReplies closures owner σ cs σ := by
  induction cs with
  | nil => exact .nil
  | cons r cs ih =>
    exact .cons (h r List.mem_cons_self σ) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))


end Leap.EndStatement
