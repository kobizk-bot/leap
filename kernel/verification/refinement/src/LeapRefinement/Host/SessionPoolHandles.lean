module

public import LeapRefinement.Fixpoint
public import LeapRefinement.Host.Twin.CoarseEntry
public import LeapRefinement.Host.Twin.Reads
public import LeapRefinement.Host.ReadsWithin
meta import LeapRefinement.Host.ReadsCores

/-! Coarse worker-pool handle balance for every session entry body (`coarseEntry c a`):
any returning coarse run starts with `[]` live handles, pushes `(h, work)` on each `.checkersRun`
returning `.Ok h`, leaves live handles unchanged on `.checkersRun` returning `.Err _`, removes a
matching `(h, work)` (up to `List.Perm`) on each `.handleWait h`, and finishes with `[]` live handles.

Every pool read of a session entry lies inside `Kernel.parse.Input.check_queued_with_order`
(`dispatch_batch` → `dispatch` ×2 → `dispatch_loop` ×2 + `join_abandoned`, then `settle_batch` →
`settle_batch_loop`). The six session calls that reach it (`flush`, `checkpoint`, `commitCp`,
`whnfUnder`, `inferUnder`, `defEqUnder`) are closed compositionally; the remaining twenty-two
session calls read neither `.checkersRun` nor `.handleWait` (`reads_within`). -/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Occurrence Leap.Statement
open Aeneas.Std.Result (ok)
open Leap.Refinement.Fixpoint (bind_eq_ok)

/-! ### 1. Coarse pool-handle state machine and `HandlesBalanced` combinators -/

/-- Pure sites outside the worker-pool handle lifecycle. -/
def noPoolSite : PureSite → Bool
  | .checkersRun | .handleWait => false
  | _ => true

theorem noPoolSite_ne_checkersRun {s : PureSite} (h : noPoolSite s = true) : s ≠ .checkersRun := by
  intro rfl; cases h

theorem noPoolSite_ne_handleWait {s : PureSite} (h : noPoolSite s = true) : s ≠ .handleWait := by
  intro rfl; cases h

/-- Single coarse reply transition on the multiset of live `(WorkHandle, parse.Work)` pairs. -/
inductive PoolStep : List (WorkHandle × parse.Work) → ReplyAt pureSignature → List (WorkHandle × parse.Work) → Prop where
  | runOk {hs c work h t} :
      PoolStep hs ⟨.checkersRun, (c, work), .Ok h, t⟩ ((h, work) :: hs)
  | runErr {hs c work e t} :
      PoolStep hs ⟨.checkersRun, (c, work), .Err e, t⟩ hs
  | wait {hs hs' h work ret t} :
      List.Perm hs ((h, work) :: hs') →
      PoolStep hs ⟨.handleWait, h, ret, t⟩ hs'
  | other {hs rep} :
      noPoolSite rep.site = true →
      PoolStep hs rep hs

/-- Multi-step coarse reply transition on the multiset of live worker handles. -/
inductive PoolSteps : List (WorkHandle × parse.Work) → Cursor pureSignature → List (WorkHandle × parse.Work) → Prop where
  | nil {hs} : PoolSteps hs [] hs
  | cons {hs hs₁ hs₂ rep rest} :
      PoolStep hs rep hs₁ → PoolSteps hs₁ rest hs₂ → PoolSteps hs (rep :: rest) hs₂

theorem PoolSteps.append {hs₁ hs₂ hs₃ : List (WorkHandle × parse.Work)} {p₁ p₂ : Cursor pureSignature}
    (h₁ : PoolSteps hs₁ p₁ hs₂) (h₂ : PoolSteps hs₂ p₂ hs₃) : PoolSteps hs₁ (p₁ ++ p₂) hs₃ := by
  induction h₁ with
  | nil => exact h₂
  | cons s _ ih => exact .cons s (ih h₂)

theorem PoolSteps.of_noPool {hs : List (WorkHandle × parse.Work)} {pre : Cursor pureSignature}
    (h : ∀ x ∈ pre, noPoolSite x.site = true) : PoolSteps hs pre hs := by
  induction pre with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (.other (h x List.mem_cons_self)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem body_bind_eval_ok {σ : Signature} {α β : Type}
    (b : Body σ α) (g : α → Body σ β) {q rest : Cursor σ} {y : β}
    (hev : (b.bind g).eval (b.bind g).entry q = ok (y, rest)) :
    ∃ a mid, b.eval b.entry q = ok (a, mid) ∧ (g a).eval (g a).entry mid = ok (y, rest) := by
  have hbc := (Body.bind_eval_ok_iff b g).1 hev
  obtain ⟨⟨a, mid⟩, h1, h2⟩ := bind_eq_ok hbc
  exact ⟨a, mid, h1, h2⟩

/-- A coarse body is handle-balanced when every returning execution consumes a prefix taking `[]` live handles
back to `[]` live handles. -/
def HandlesBalanced {α : Type} (b : Body pureSignature α) : Prop :=
  ∀ q v mid, b.eval b.entry q = ok (v, mid) →
    ∃ pre, q = pre ++ mid ∧ PoolSteps [] pre []

theorem HandlesBalanced.of_readsWithin {α : Type} {b : Body pureSignature α}
    (h : b.ReadsWithin (fun s => noPoolSite s = true)) : HandlesBalanced b := by
  intro q v mid hev
  obtain ⟨pre, hq, hpre⟩ := h.eval_consumed hev
  exact ⟨pre, hq, PoolSteps.of_noPool hpre⟩

theorem HandlesBalanced.lift {α : Type} (v : Result α) : HandlesBalanced (Body.lift (σ := pureSignature) v) :=
  HandlesBalanced.of_readsWithin (Body.ReadsWithin.lift v)

theorem HandlesBalanced.read (k : PureSite) (arg : PureSite.Arg k) (hk : noPoolSite k = true) :
    HandlesBalanced (Body.read (σ := pureSignature) k arg) := by
  intro q v mid hev
  rw [Body.read_eval] at hev
  obtain ⟨t, rfl⟩ := (takeReply_ok_iff k arg v q mid).1 hev
  exact ⟨[⟨k, arg, v, t⟩], rfl, .cons (.other hk) .nil⟩

theorem HandlesBalanced.bind {α β : Type} {b : Body pureSignature α} {g : α → Body pureSignature β}
    (hb : HandlesBalanced b) (hg : ∀ a, HandlesBalanced (g a)) : HandlesBalanced (b.bind g) := by
  intro q y rest hev
  obtain ⟨a, mid, h1, h2⟩ := body_bind_eval_ok b g hev
  obtain ⟨p₁, hq1, hs1⟩ := hb q a mid h1
  obtain ⟨p₂, hq2, hs2⟩ := hg a mid y rest h2
  refine ⟨p₁ ++ p₂, ?_, hs1.append hs2⟩
  rw [hq1, hq2, List.append_assoc]

theorem HandlesBalanced.dite {α : Type} {p : Prop} [Decidable p]
    {t : p → Body pureSignature α} {e : ¬ p → Body pureSignature α}
    (ht : ∀ h, HandlesBalanced (t h)) (he : ∀ h, HandlesBalanced (e h)) :
    HandlesBalanced (if h : p then t h else e h) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem HandlesBalanced.result_cases {α β γ : Type} {r : core.result.Result α β}
    {f : α → Body pureSignature γ} {g : β → Body pureSignature γ}
    (hf : ∀ a, HandlesBalanced (f a)) (hg : ∀ b, HandlesBalanced (g b)) :
    HandlesBalanced (core.result.Result.casesOn (motive := fun _ => Body pureSignature γ) r f g) := by
  cases r with
  | Ok a => exact hf a
  | Err b => exact hg b

theorem HandlesBalanced.option_cases {α γ : Type} {o : Option α}
    {n : Body pureSignature γ} {s : α → Body pureSignature γ}
    (hn : HandlesBalanced n) (hs : ∀ a, HandlesBalanced (s a)) :
    HandlesBalanced (Option.casesOn (motive := fun _ => Body pureSignature γ) o n s) := by
  cases o with
  | none => exact hn
  | some a => exact hs a

theorem HandlesBalanced.sum_cases {α β γ : Type} {x : α ⊕ β}
    {f : α → Body pureSignature γ} {g : β → Body pureSignature γ}
    (hf : ∀ a, HandlesBalanced (f a)) (hg : ∀ b, HandlesBalanced (g b)) :
    HandlesBalanced (Sum.casesOn (motive := fun _ => Body pureSignature γ) x f g) := by
  cases x with
  | inl a => exact hf a
  | inr b => exact hg b

private abbrev balSpec (I : Type) (In Out : I → Type) :
    ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop :=
  fun _ _ q _ mid => ∃ pre, q = pre ++ mid ∧ PoolSteps [] pre []

private abbrev MBalanced {I : Type} {In Out : I → Type} {α : Type} (m : MBody pureSignature I In Out α) : Prop :=
  MBodySpec (balSpec I In Out) (fun q _ mid => ∃ pre, q = pre ++ mid ∧ PoolSteps [] pre []) m

private theorem MBalanced.ofBody {I : Type} {In Out : I → Type} {α : Type} {b : Body pureSignature α}
    (hb : HandlesBalanced b) : MBalanced (I := I) (In := In) (Out := Out) (MBody.ofBody b) :=
  MBodySpec.ofBody hb

private theorem MBalanced.lift {I : Type} {In Out : I → Type} {α : Type} (v : Result α) :
    MBalanced (I := I) (In := In) (Out := Out) (MBody.lift v) :=
  (MBodySpec.lift v).mono fun _ _ _ ⟨_, h⟩ => ⟨[], by simpa using h.symm, .nil⟩

private theorem MBalanced.call {I : Type} {In Out : I → Type} (j : I) (arg : In j) :
    MBalanced (I := I) (In := In) (Out := Out) (MBody.call j arg) :=
  MBodySpec.call j arg

private theorem MBalanced.bind {I : Type} {In Out : I → Type} {α β : Type}
    {m : MBody pureSignature I In Out α} {g : α → MBody pureSignature I In Out β}
    (hm : MBalanced m) (hg : ∀ a, MBalanced (g a)) : MBalanced (m.bind g) :=
  (MBodySpec.bind hm hg).mono fun _ _ _ ⟨_, _, ⟨p₁, hq1, hs1⟩, ⟨p₂, hq2, hs2⟩⟩ =>
    ⟨p₁ ++ p₂, by rw [hq1, hq2, List.append_assoc], hs1.append hs2⟩

private theorem MBalanced.dite {I : Type} {In Out : I → Type} {α : Type} {p : Prop} [Decidable p]
    {t : p → MBody pureSignature I In Out α} {e : ¬ p → MBody pureSignature I In Out α}
    (ht : ∀ h, MBalanced (t h)) (he : ∀ h, MBalanced (e h)) :
    MBalanced (if h : p then t h else e h) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

private theorem MBalanced.option_cases {I : Type} {In Out : I → Type} {α γ : Type} {o : Option α}
    {n : MBody pureSignature I In Out γ} {s : α → MBody pureSignature I In Out γ}
    (hn : MBalanced n) (hs : ∀ a, MBalanced (s a)) :
    MBalanced (Option.casesOn (motive := fun _ => MBody pureSignature I In Out γ) o n s) := by
  cases o with
  | none => exact hn
  | some a => exact hs a

private theorem MBalanced.result_cases {I : Type} {In Out : I → Type} {α β γ : Type} {r : core.result.Result α β}
    {f : α → MBody pureSignature I In Out γ} {g : β → MBody pureSignature I In Out γ}
    (hf : ∀ a, MBalanced (f a)) (hg : ∀ b, MBalanced (g b)) :
    MBalanced (core.result.Result.casesOn (motive := fun _ => MBody pureSignature I In Out γ) r f g) := by
  cases r with
  | Ok a => exact hf a
  | Err b => exact hg b

private theorem MBalanced.sum_cases {I : Type} {In Out : I → Type} {α β γ : Type} {x : α ⊕ β}
    {f : α → MBody pureSignature I In Out γ} {g : β → MBody pureSignature I In Out γ}
    (hf : ∀ a, MBalanced (f a)) (hg : ∀ b, MBalanced (g b)) :
    MBalanced (Sum.casesOn (motive := fun _ => MBody pureSignature I In Out γ) x f g) := by
  cases x with
  | inl a => exact hf a
  | inr b => exact hg b

private theorem MBalanced.query_cases {I : Type} {In Out : I → Type} {γ : Type} {x : parse.query.Query}
    {f₁ f₂ : U32 → MBody pureSignature I In Out γ} {f₃ : U32 → U32 → MBody pureSignature I In Out γ}
    (h₁ : ∀ a, MBalanced (f₁ a)) (h₂ : ∀ a, MBalanced (f₂ a)) (h₃ : ∀ a b, MBalanced (f₃ a b)) :
    MBalanced (parse.query.Query.casesOn (motive := fun _ => MBody pureSignature I In Out γ) x f₁ f₂ f₃) := by
  cases x with
  | Whnf a => exact h₁ a
  | Infer a => exact h₂ a
  | DefEq a b => exact h₃ a b

private theorem HandlesBalanced.mutual {I : Type} {In Out : I → Type}
    (bodies : ∀ i, In i → MBody pureSignature I In Out (Out i))
    (hrec : ∀ i x, MBalanced (bodies i x)) (i₀ : I) (x₀ : In i₀) :
    HandlesBalanced (Body.mutual bodies i₀ x₀) :=
  Body.mutual_spec bodies hrec i₀ x₀

/-! ### 2. `List.Perm` helpers for handle lists -/

private theorem perm_extract_handle {hs : List (WorkHandle × parse.Work)}
    {d : parse.Dispatched} {ds : List parse.Dispatched}
    (h : List.Perm (hs.map Prod.fst) ((d :: ds).map parse.Dispatched.handle)) :
    ∃ work hs', List.Perm hs ((d.handle, work) :: hs') ∧
      List.Perm (hs'.map Prod.fst) (ds.map parse.Dispatched.handle) := by
  have hmem : d.handle ∈ hs.map Prod.fst := h.symm.subset List.mem_cons_self
  obtain ⟨⟨h0, work⟩, hmem_hs, hh0⟩ := List.mem_map.mp hmem
  dsimp only at hh0
  subst hh0
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem_hs
  refine ⟨work, l₁ ++ l₂, List.perm_middle, ?_⟩
  have h1 : List.Perm ((d.handle, work) :: (l₁ ++ l₂)) (l₁ ++ (d.handle, work) :: l₂) := List.perm_middle.symm
  have h2 := (h1.map Prod.fst).trans h
  exact (List.perm_cons d.handle).mp h2

private theorem perm_nil_of_map {hs : List (WorkHandle × parse.Work)}
    (h : List.Perm (hs.map Prod.fst) []) : hs = [] := by
  cases hs with
  | nil => rfl
  | cons _ _ => simp at h

private theorem perm_push_handle {hs : List (WorkHandle × parse.Work)}
    {ds : List parse.Dispatched} {d : parse.Dispatched} {w : parse.Work}
    (hp : List.Perm (hs.map Prod.fst) (ds.map parse.Dispatched.handle)) :
    List.Perm (((d.handle, w) :: hs).map Prod.fst) ((ds.concat d).map parse.Dispatched.handle) := by
  simp only [List.map_cons, List.concat_eq_append, List.map_append]
  exact (hp.cons d.handle).trans (List.perm_append_singleton d.handle _).symm

/-! ### 3. Worker-pool core functions (`join_abandoned`, `settle_batch`, `dispatch`, `check_queued_with_order`) -/

private theorem MBodySpec.noPool_bind {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β : Type} {S : Cursor pureSignature → β → Cursor pureSignature → Prop}
    {b : Body pureSignature α} {g : α → MBody pureSignature I In Out β}
    (hb : b.ReadsWithin (fun s => noPoolSite s = true))
    (hS : ∀ pre q y rest, (∀ x ∈ pre, noPoolSite x.site = true) → S q y rest → S (pre ++ q) y rest)
    (hg : ∀ a, MBodySpec spec S (g a)) :
    MBodySpec spec S ((MBody.ofBody b).bind g) := by
  refine (MBodySpec.bind (S₁ := fun q _ mid => ∃ pre, q = pre ++ mid ∧ ∀ x ∈ pre, noPoolSite x.site = true)
    (S₂ := fun _ => S) (MBodySpec.ofBody fun q a mid hev => hb.eval_consumed hev) hg).mono ?_
  rintro q y rest ⟨_, mid, ⟨pre, rfl, hpre⟩, hy⟩
  exact hS pre mid y rest hpre hy

private theorem MBodySpec.result_cases {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β γ : Type} {S : Cursor pureSignature → γ → Cursor pureSignature → Prop}
    {r : core.result.Result α β}
    {f : α → MBody pureSignature I In Out γ} {g : β → MBody pureSignature I In Out γ}
    (hf : ∀ a, MBodySpec spec S (f a)) (hg : ∀ b, MBodySpec spec S (g b)) :
    MBodySpec spec S (core.result.Result.casesOn (motive := fun _ => MBody pureSignature I In Out γ) r f g) := by
  cases r with
  | Ok a => exact hf a
  | Err b => exact hg b

private theorem CoreSpec.noPool_bind {α β : Type} {S : Cursor pureSignature → β → Cursor pureSignature → Prop}
    {b : Body pureSignature α} {g : α → Body pureSignature β}
    (hb : b.ReadsWithin (fun s => noPoolSite s = true))
    (hS : ∀ pre q y rest, (∀ x ∈ pre, noPoolSite x.site = true) → S q y rest → S (pre ++ q) y rest)
    (hg : ∀ a, CoreSpec S ((g a).eval (g a).entry)) :
    CoreSpec S ((b.bind g).eval (b.bind g).entry) := by
  intro q y rest hev
  obtain ⟨a, mid, h1, h2⟩ := body_bind_eval_ok b g hev
  obtain ⟨pre, rfl, hpre⟩ := hb.eval_consumed h1
  exact hS pre mid y rest hpre (hg a mid y rest h2)

private theorem CoreSpec.lift_bind {α β : Type} {S : Cursor pureSignature → β → Cursor pureSignature → Prop}
    {v : Result α} {g : α → Body pureSignature β}
    (hg : ∀ a, v = ok a → CoreSpec S ((g a).eval (g a).entry)) :
    CoreSpec S (((Body.lift (σ := pureSignature) v).bind g).eval ((Body.lift v).bind g).entry) := by
  intro q y rest hev
  obtain ⟨a, mid, h1, h2⟩ := body_bind_eval_ok (Body.lift v) g hev
  rw [Body.lift_eval] at h1
  unfold liftCore at h1
  obtain ⟨a', hv, hok⟩ := bind_eq_ok h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
  exact hg a' hv q y rest h2

private theorem join_abandoned_loop_spec (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (self : parse.Input) :
    CoreSpec (fun q _ mid => ∀ hs, List.Perm (hs.map Prod.fst) (iter.val.map parse.Dispatched.handle) →
        ∃ pre, q = pre ++ mid ∧ PoolSteps hs pre [])
      ((Twin.Body.Kernel.parse.Input.join_abandoned_loop iter self).eval
        (Twin.Body.Kernel.parse.Input.join_abandoned_loop iter self).entry) := by
  unfold Twin.Body.Kernel.parse.Input.join_abandoned_loop
  let spec : Unit → (alloc.vec.into_iter.IntoIter parse.Dispatched × parse.Input) →
      Cursor pureSignature → parse.Input → Cursor pureSignature → Prop :=
    fun _ p q _ mid => ∀ hs, List.Perm (hs.map Prod.fst) (p.1.val.map parse.Dispatched.handle) →
      ∃ pre, q = pre ++ mid ∧ PoolSteps hs pre []
  change CoreSpec (spec () (iter, self)) _
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, self)
  intro _ ⟨it, s⟩
  refine MBodySpec.lift_bind fun a hnext => ?_
  unfold alloc.vec.into_iter.IteratorIntoIter.next at hnext
  split at hnext
  · rename_i hval
    obtain ⟨rfl⟩ := Result.ok_injective hnext
    exact (MBodySpec.lift _).mono fun q _ mid ⟨_, hmid⟩ hs hp => by
      dsimp only [spec] at hp ⊢
      rw [hval] at hp
      exact ⟨[], by simpa using hmid.symm, perm_nil_of_map hp ▸ .nil⟩
  · rename_i d tl hval
    obtain ⟨rfl⟩ := Result.ok_injective hnext
    refine MBodySpec.read_bind fun ret t =>
      MBodySpec.lift_bind fun _ _ => MBodySpec.lift_bind fun _ _ => MBodySpec.lift_bind fun _ _ =>
      MBodySpec.option_cases ?_ fun _ => MBodySpec.lift_bind fun _ _ => ?_
    · exact (MBodySpec.call () _).mono fun q _ mid h hs hp => by
        dsimp only [spec] at h hp ⊢
        rw [hval] at hp
        obtain ⟨work, hs', hperm, hp'⟩ := perm_extract_handle hp
        obtain ⟨pre, rfl, hsteps⟩ := h hs' (by simpa using hp')
        exact ⟨⟨.handleWait, d.handle, ret, t⟩ :: pre, rfl, .cons (.wait hperm) hsteps⟩
    · exact (MBodySpec.call () _).mono fun q _ mid h hs hp => by
        dsimp only [spec] at h hp ⊢
        rw [hval] at hp
        obtain ⟨work, hs', hperm, hp'⟩ := perm_extract_handle hp
        obtain ⟨pre, rfl, hsteps⟩ := h hs' (by simpa using hp')
        exact ⟨⟨.handleWait, d.handle, ret, t⟩ :: pre, rfl, .cons (.wait hperm) hsteps⟩

private theorem join_abandoned_spec (self : parse.Input) (dispatched : alloc.vec.Vec parse.Dispatched) :
    CoreSpec (fun q _ mid => ∀ hs, List.Perm (hs.map Prod.fst) (dispatched.val.map parse.Dispatched.handle) →
        ∃ pre, q = pre ++ mid ∧ PoolSteps hs pre [])
      ((Twin.Body.Kernel.parse.Input.join_abandoned self dispatched).eval
        (Twin.Body.Kernel.parse.Input.join_abandoned self dispatched).entry) := by
  unfold Twin.Body.Kernel.parse.Input.join_abandoned
  refine CoreSpec.lift_bind fun a h => ?_
  unfold alloc.vec.IntoIteratorVec.into_iter at h
  obtain ⟨rfl⟩ := Result.ok_injective h
  exact join_abandoned_loop_spec dispatched self

private theorem settle_batch_loop_spec
    (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (self : parse.Input) (b : parse.Batch)
    (seen : alloc.vec.Vec Bool) (covered_count : Usize) (coverage_ok : Bool)
    (earliest panic1 : Option (Usize × error_ast.Error error.Diagnostic)) :
    CoreSpec (fun q _ mid => ∀ hs, List.Perm (hs.map Prod.fst) (iter.val.map parse.Dispatched.handle) →
        ∃ pre, q = pre ++ mid ∧ PoolSteps hs pre [])
      ((Twin.Body.Kernel.parse.Input.settle_batch_loop iter self b seen covered_count coverage_ok earliest panic1).eval
        (Twin.Body.Kernel.parse.Input.settle_batch_loop iter self b seen covered_count coverage_ok earliest panic1).entry) := by
  unfold Twin.Body.Kernel.parse.Input.settle_batch_loop
  let spec : Unit → (alloc.vec.into_iter.IntoIter parse.Dispatched × parse.Input × parse.Batch ×
      alloc.vec.Vec Bool × Usize × Bool ×
      Option (Usize × error_ast.Error error.Diagnostic) ×
      Option (Usize × error_ast.Error error.Diagnostic)) →
      Cursor pureSignature →
      (parse.Input × alloc.vec.Vec Bool × Usize × Bool ×
        Option (Usize × error_ast.Error error.Diagnostic) ×
        Option (Usize × error_ast.Error error.Diagnostic)) →
      Cursor pureSignature → Prop :=
    fun _ p q _ mid => ∀ hs, List.Perm (hs.map Prod.fst) (p.1.val.map parse.Dispatched.handle) →
      ∃ pre, q = pre ++ mid ∧ PoolSteps hs pre []
  change CoreSpec (spec () (iter, self, b, seen, covered_count, coverage_ok, earliest, panic1)) _
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (iter, self, b, seen, covered_count, coverage_ok, earliest, panic1)
  intro _ ⟨it, s, b', seen', cc, cok, ear, pan⟩
  refine MBodySpec.lift_bind fun a hnext => ?_
  unfold alloc.vec.into_iter.IteratorIntoIter.next at hnext
  split at hnext
  · rename_i hval
    obtain ⟨rfl⟩ := Result.ok_injective hnext
    exact (MBodySpec.lift _).mono fun q _ mid ⟨_, hmid⟩ hs hp => by
      dsimp only [spec] at hp ⊢
      rw [hval] at hp
      exact ⟨[], by simpa using hmid.symm, perm_nil_of_map hp ▸ .nil⟩
  · rename_i d tl hval
    obtain ⟨rfl⟩ := Result.ok_injective hnext
    refine MBodySpec.read_bind fun ret t =>
      MBodySpec.lift_bind fun _ _ => MBodySpec.lift_bind fun _ _ => MBodySpec.lift_bind fun _ _ =>
      MBodySpec.lift_bind fun _ _ => MBodySpec.lift_bind fun _ _ => MBodySpec.lift_bind fun _ _ =>
      MBodySpec.lift_bind fun _ _ => MBodySpec.lift_bind fun _ _ =>
      MBodySpec.option_cases ?_ fun _ => MBodySpec.lift_bind fun _ _ => ?_
    · exact (MBodySpec.call () _).mono fun q _ mid h hs hp => by
        dsimp only [spec] at h hp ⊢
        rw [hval] at hp
        obtain ⟨work, hs', hperm, hp'⟩ := perm_extract_handle hp
        obtain ⟨pre, rfl, hsteps⟩ := h hs' (by simpa using hp')
        exact ⟨⟨.handleWait, d.handle, ret, t⟩ :: pre, rfl, .cons (.wait hperm) hsteps⟩
    · exact (MBodySpec.call () _).mono fun q _ mid h hs hp => by
        dsimp only [spec] at h hp ⊢
        rw [hval] at hp
        obtain ⟨work, hs', hperm, hp'⟩ := perm_extract_handle hp
        obtain ⟨pre, rfl, hsteps⟩ := h hs' (by simpa using hp')
        exact ⟨⟨.handleWait, d.handle, ret, t⟩ :: pre, rfl, .cons (.wait hperm) hsteps⟩

private theorem CoreSpec.dite {α : Type} {S : Cursor pureSignature → α → Cursor pureSignature → Prop}
    {p : Prop} [d : Decidable p] {t : p → Body pureSignature α} {e : ¬ p → Body pureSignature α}
    (ht : ∀ h, CoreSpec S ((t h).eval (t h).entry)) (he : ∀ h, CoreSpec S ((e h).eval (e h).entry)) :
    CoreSpec S ((if h : p then t h else e h).eval (if h : p then t h else e h).entry) := by
  cases d with
  | isTrue hp => exact ht hp
  | isFalse hp => exact he hp

private theorem CoreSpec.bind_post_noPool {α β : Type} {S : Cursor pureSignature → α → Cursor pureSignature → Prop}
    {S' : Cursor pureSignature → β → Cursor pureSignature → Prop}
    {b : Body pureSignature α} {g : α → Body pureSignature β}
    (hb : CoreSpec S (b.eval b.entry))
    (hg : ∀ a, (g a).ReadsWithin (fun s => noPoolSite s = true))
    (hpost : ∀ a q mid rest y p₂, S q a mid → mid = p₂ ++ rest → (∀ x ∈ p₂, noPoolSite x.site = true) →
      S' q y rest) :
    CoreSpec S' ((b.bind g).eval (b.bind g).entry) := by
  intro q y rest hev
  obtain ⟨a, mid, h1, h2⟩ := body_bind_eval_ok b g hev
  obtain ⟨p₂, hmid, hp₂⟩ := (hg a).eval_consumed h2
  exact hpost a q mid rest y p₂ (hb q a mid h1) hmid hp₂

private theorem settle_batch_spec (self : parse.Input) (dispatched : alloc.vec.Vec parse.Dispatched) (batch : parse.Batch) :
    CoreSpec (fun q _ mid => ∀ hs, List.Perm (hs.map Prod.fst) (dispatched.val.map parse.Dispatched.handle) →
        ∃ pre, q = pre ++ mid ∧ PoolSteps hs pre [])
      ((Twin.Body.Kernel.parse.Input.settle_batch self dispatched batch).eval
        (Twin.Body.Kernel.parse.Input.settle_batch self dispatched batch).entry) := by
  unfold Twin.Body.Kernel.parse.Input.settle_batch
  refine CoreSpec.lift_bind fun _ _ => CoreSpec.lift_bind fun _ _ => CoreSpec.lift_bind fun it hit => ?_
  unfold alloc.vec.IntoIteratorVec.into_iter at hit
  obtain ⟨rfl⟩ := Result.ok_injective hit
  refine CoreSpec.bind_post_noPool (settle_batch_loop_spec dispatched self batch _ _ _ _ _) ?_ ?_
  · intro a
    cases a.2.2.2.2.2 <;> [cases a.2.2.2.2.1; skip] <;>
      repeat first
        | exact Body.ReadsWithin.lift _
        | (refine Body.ReadsWithin.bind ?_ fun _ => ?_)
        | split
        | reads_within
  · intro _ q mid rest _ p₂ h1 hmid hp₂ hs hp
    obtain ⟨p₁, hq1, hs1⟩ := h1 hs hp
    exact ⟨p₁ ++ p₂, by rw [hq1, hmid, List.append_assoc], hs1.append (PoolSteps.of_noPool hp₂)⟩

private abbrev DispatchPost
    (out : core.result.Result (alloc.vec.Vec parse.Dispatched) String × parse.Input)
    (hs_out : List (WorkHandle × parse.Work)) : Prop :=
  match out.1 with
  | .Ok dispatched' => List.Perm (hs_out.map Prod.fst) (dispatched'.val.map parse.Dispatched.handle)
  | .Err _ => hs_out = []

private abbrev DispatchSpec (dispatched : alloc.vec.Vec parse.Dispatched)
    (q : Cursor pureSignature) (out : core.result.Result (alloc.vec.Vec parse.Dispatched) String × parse.Input)
    (mid : Cursor pureSignature) : Prop :=
  ∀ hs, List.Perm (hs.map Prod.fst) (dispatched.val.map parse.Dispatched.handle) →
    ∃ pre hs_out, q = pre ++ mid ∧ PoolSteps hs pre hs_out ∧ DispatchPost out hs_out

private theorem dispatch_spec_prepend_noPool {dispatched : alloc.vec.Vec parse.Dispatched}
    {pre q mid : Cursor pureSignature} {out}
    (hpre : ∀ x ∈ pre, noPoolSite x.site = true) (h : DispatchSpec dispatched q out mid) :
    DispatchSpec dispatched (pre ++ q) out mid := by
  intro hs hp
  obtain ⟨p', hs_out, rfl, hsteps, hpost⟩ := h hs hp
  exact ⟨pre ++ p', hs_out, (List.append_assoc ..).symm, (PoolSteps.of_noPool hpre).append hsteps, hpost⟩

private theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val.concat x := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · obtain ⟨rfl⟩ := Result.ok_injective h
    simp
  · simp at h

private theorem dispatch_loop1_spec (iter : core.ops.range.Range Usize) (self : parse.Input)
    (work : parse.Input.dispatch_batch.closure_1) (dispatched : alloc.vec.Vec parse.Dispatched) :
    CoreSpec (DispatchSpec dispatched)
      ((Twin.Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Twin.Bodies.L009_1 iter self work dispatched).eval
        (Twin.Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Twin.Bodies.L009_1 iter self work dispatched).entry) := by
  unfold Twin.Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Twin.Bodies.L009_1
  apply Body.mutual_spec (spec := fun (_ : Unit)
      (p : core.ops.range.Range Usize × parse.Input × parse.Input.dispatch_batch.closure_1 × alloc.vec.Vec parse.Dispatched) =>
      DispatchSpec p.2.2.2)
  intro _ ⟨it, s, w, disp⟩
  refine MBodySpec.lift_bind fun a _ => MBodySpec.option_cases ?_ fun _ => ?_
  · exact (MBodySpec.lift _).mono fun q out mid ⟨hok, hmid⟩ hs hp => by
      obtain ⟨rfl⟩ := Result.ok_injective hok
      exact ⟨[], hs, by simpa using hmid.symm, .nil, hp⟩
  · refine MBodySpec.lift_bind fun a1 _ =>
      MBodySpec.noPool_bind (by reads_within) (fun pre q y rest hpre h => dispatch_spec_prepend_noPool hpre h) fun a2 =>
      MBodySpec.lift_bind fun a3 _ =>
      MBodySpec.read_bind fun ret t => ?_
    cases ret with
    | Ok h =>
      refine MBodySpec.lift_bind fun disp1 hpush => ?_
      exact (MBodySpec.call () _).mono fun q out mid hcall hs hp => by
        have hval := vec_push_val hpush
        have hp1 : List.Perm (((h, a3.1) :: hs).map Prod.fst) (disp1.val.map parse.Dispatched.handle) := by
          rw [hval]; exact perm_push_handle (d := { handle := h, lease := a1.1.2 }) hp
        obtain ⟨pre, hs_out, rfl, hsteps, hpost⟩ := hcall ((h, a3.1) :: hs) hp1
        exact ⟨⟨.checkersRun, (a2.2.checkers, a3.1), .Ok h, t⟩ :: pre, hs_out, rfl,
          .cons .runOk hsteps, hpost⟩
    | Err e =>
      refine MBodySpec.lift_bind fun _ _ => ?_
      refine (MBodySpec.bind
        (S₂ := fun _ q (out : core.result.Result (alloc.vec.Vec parse.Dispatched) String × parse.Input) mid =>
          (∃ s, out.1 = .Err s) ∧ mid = q)
        (MBodySpec.ofBody (join_abandoned_spec _ disp))
        (fun s2 => (MBodySpec.lift _).mono fun q out mid h => by
          obtain ⟨str, _, hok⟩ := bind_eq_ok h.1
          exact ⟨⟨str, (congrArg Prod.fst (Result.ok_injective hok)).symm⟩, h.2⟩)).mono ?_
      rintro q out mid ⟨_, mid1, hja, ⟨⟨str, h1⟩, rfl⟩⟩ hs hp
      obtain ⟨pre, rfl, hsteps⟩ := hja hs hp
      exact ⟨⟨.checkersRun, (a2.2.checkers, a3.1), .Err e, t⟩ :: pre, [], rfl,
        .cons .runErr hsteps, by simp [DispatchPost, h1]⟩

private theorem dispatch_loop3_spec (iter : core.ops.range.Range Usize) (self : parse.Input)
    (work : parse.Input.dispatch_batch.closure_3) (dispatched : alloc.vec.Vec parse.Dispatched) :
    CoreSpec (DispatchSpec dispatched)
      ((Twin.Body.Kernel.parse.Input.dispatch_loop.i777748072.LeapRefinement.Host.Twin.Bodies.L009_1 iter self work dispatched).eval
        (Twin.Body.Kernel.parse.Input.dispatch_loop.i777748072.LeapRefinement.Host.Twin.Bodies.L009_1 iter self work dispatched).entry) := by
  unfold Twin.Body.Kernel.parse.Input.dispatch_loop.i777748072.LeapRefinement.Host.Twin.Bodies.L009_1
  apply Body.mutual_spec (spec := fun (_ : Unit)
      (p : core.ops.range.Range Usize × parse.Input × parse.Input.dispatch_batch.closure_3 × alloc.vec.Vec parse.Dispatched) =>
      DispatchSpec p.2.2.2)
  intro _ ⟨it, s, w, disp⟩
  refine MBodySpec.lift_bind fun a _ => MBodySpec.option_cases ?_ fun _ => ?_
  · exact (MBodySpec.lift _).mono fun q out mid ⟨hok, hmid⟩ hs hp => by
      obtain ⟨rfl⟩ := Result.ok_injective hok
      exact ⟨[], hs, by simpa using hmid.symm, .nil, hp⟩
  · refine MBodySpec.lift_bind fun a1 _ =>
      MBodySpec.noPool_bind (by reads_within) (fun pre q y rest hpre h => dispatch_spec_prepend_noPool hpre h) fun a2 =>
      MBodySpec.lift_bind fun a3 _ =>
      MBodySpec.read_bind fun ret t => ?_
    cases ret with
    | Ok h =>
      refine MBodySpec.lift_bind fun disp1 hpush => ?_
      exact (MBodySpec.call () _).mono fun q out mid hcall hs hp => by
        have hval := vec_push_val hpush
        have hp1 : List.Perm (((h, a3.1) :: hs).map Prod.fst) (disp1.val.map parse.Dispatched.handle) := by
          rw [hval]; exact perm_push_handle (d := { handle := h, lease := a1.1.2 }) hp
        obtain ⟨pre, hs_out, rfl, hsteps, hpost⟩ := hcall ((h, a3.1) :: hs) hp1
        exact ⟨⟨.checkersRun, (a2.2.checkers, a3.1), .Ok h, t⟩ :: pre, hs_out, rfl,
          .cons .runOk hsteps, hpost⟩
    | Err e =>
      refine MBodySpec.lift_bind fun _ _ => ?_
      refine (MBodySpec.bind
        (S₂ := fun _ q (out : core.result.Result (alloc.vec.Vec parse.Dispatched) String × parse.Input) mid =>
          (∃ s, out.1 = .Err s) ∧ mid = q)
        (MBodySpec.ofBody (join_abandoned_spec _ disp))
        (fun s2 => (MBodySpec.lift _).mono fun q out mid h => by
          obtain ⟨str, _, hok⟩ := bind_eq_ok h.1
          exact ⟨⟨str, (congrArg Prod.fst (Result.ok_injective hok)).symm⟩, h.2⟩)).mono ?_
      rintro q out mid ⟨_, mid1, hja, ⟨⟨str, h1⟩, rfl⟩⟩ hs hp
      obtain ⟨pre, rfl, hsteps⟩ := hja hs hp
      exact ⟨⟨.checkersRun, (a2.2.checkers, a3.1), .Err e, t⟩ :: pre, [], rfl,
        .cons .runErr hsteps, by simp [DispatchPost, h1]⟩

private abbrev DispatchBatchSpec (q : Cursor pureSignature)
    (out : core.result.Result (alloc.vec.Vec parse.Dispatched × parse.Batch) (error_ast.Error error.Diagnostic) × parse.Input)
    (mid : Cursor pureSignature) : Prop :=
  ∃ pre hs_out, q = pre ++ mid ∧ PoolSteps [] pre hs_out ∧
    match out.1 with
    | .Ok val => List.Perm (hs_out.map Prod.fst) (val.1.val.map parse.Dispatched.handle)
    | .Err _ => hs_out = []

private theorem dispatchBatchSpec_prepend_noPool {pre q mid : Cursor pureSignature} {out}
    (hpre : ∀ x ∈ pre, noPoolSite x.site = true) (h : DispatchBatchSpec q out mid) :
    DispatchBatchSpec (pre ++ q) out mid := by
  obtain ⟨p', hs_out, rfl, hsteps, hpost⟩ := h
  exact ⟨pre ++ p', hs_out, (List.append_assoc ..).symm, (PoolSteps.of_noPool hpre).append hsteps, hpost⟩

private theorem CoreSpec.bind {α β : Type} {S₁ : Cursor pureSignature → α → Cursor pureSignature → Prop}
    {S₂ : α → Cursor pureSignature → β → Cursor pureSignature → Prop}
    {S : Cursor pureSignature → β → Cursor pureSignature → Prop}
    {b : Body pureSignature α} {g : α → Body pureSignature β}
    (hb : CoreSpec S₁ (b.eval b.entry)) (hg : ∀ a, CoreSpec (S₂ a) ((g a).eval (g a).entry))
    (h : ∀ a q mid y rest, S₁ q a mid → S₂ a mid y rest → S q y rest) :
    CoreSpec S ((b.bind g).eval (b.bind g).entry) := by
  intro q y rest hev
  obtain ⟨a, mid, h1, h2⟩ := body_bind_eval_ok b g hev
  exact h a q mid y rest (hb q a mid h1) (hg a mid y rest h2)

private theorem dispatch_batch_spec (self : parse.Input) (p : Usize × Usize) (use_ns_lex : Bool) :
    CoreSpec DispatchBatchSpec
      ((Twin.Body.Kernel.parse.Input.dispatch_batch self p use_ns_lex).eval
        (Twin.Body.Kernel.parse.Input.dispatch_batch self p use_ns_lex).entry) := by
  unfold Twin.Body.Kernel.parse.Input.dispatch_batch
  refine CoreSpec.noPool_bind (by reads_within) (fun _ _ _ _ => dispatchBatchSpec_prepend_noPool) fun _ =>
    CoreSpec.lift_bind fun _ _ => CoreSpec.lift_bind fun _ _ => CoreSpec.lift_bind fun _ _ =>
    CoreSpec.lift_bind fun _ _ =>
    CoreSpec.noPool_bind ?_ (fun _ _ _ _ => dispatchBatchSpec_prepend_noPool) fun _ =>
    CoreSpec.lift_bind fun _ _ =>
    CoreSpec.noPool_bind (by reads_within) (fun _ _ _ _ => dispatchBatchSpec_prepend_noPool) fun _ =>
    CoreSpec.lift_bind fun _ _ => CoreSpec.lift_bind fun _ _ => CoreSpec.lift_bind fun _ _ =>
    CoreSpec.lift_bind fun _ _ => CoreSpec.lift_bind fun a12 _ => CoreSpec.lift_bind fun _ _ => ?_
  · split
    · refine Body.ReadsWithin.bind ?_ fun _ => Body.ReadsWithin.lift _
      split
      · exact Body.ReadsWithin.bind (Body.ReadsWithin.lift _) fun _ => by reads_within
      · exact Body.ReadsWithin.bind (Body.ReadsWithin.lift _) fun _ =>
          Body.ReadsWithin.bind (by reads_within) fun _ => Body.ReadsWithin.lift _
    · exact Body.ReadsWithin.lift _
  · refine CoreSpec.bind
      (S₁ := fun q (a14 : parse.Input × core.result.Result (alloc.vec.Vec parse.Dispatched) String) mid1 =>
        ∃ pre1 hs_out, q = pre1 ++ mid1 ∧ PoolSteps [] pre1 hs_out ∧
          match a14.2 with
          | .Ok d1 => List.Perm (hs_out.map Prod.fst) (d1.val.map parse.Dispatched.handle)
          | .Err _ => hs_out = [])
      (S₂ := fun a14 mid1 out rest =>
        mid1 = rest ∧
          match a14.2 with
          | .Ok d1 => ∃ b', out.1 = .Ok (d1, b')
          | .Err _ => ∃ e', out.1 = .Err e') ?_ ?_ ?_
    · refine CoreSpec.dite (fun _ => ?_) (fun _ => ?_)
      · intro q a14 mid1 h1
        obtain ⟨a_d, mid_d, hd1, hd2⟩ := body_bind_eval_ok _ _ h1
        rw [Body.lift_eval] at hd2; unfold liftCore at hd2
        obtain ⟨_, hok, hpr⟩ := bind_eq_ok hd2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpr)
        obtain ⟨rfl⟩ := Result.ok_injective hok
        unfold Twin.Body.Kernel.parse.Input.dispatch.i957972759.LeapRefinement.Host.Twin.Bodies.L009_1 at hd1
        exact dispatch_loop1_spec _ _ _ _ q a_d mid_d hd1 [] .nil
      · refine CoreSpec.lift_bind fun _ _ =>
          CoreSpec.noPool_bind (by reads_within)
            (fun pre q y rest hpre ⟨p1, hs_out, hq, hst, hpost⟩ =>
              ⟨pre ++ p1, hs_out, by rw [hq, List.append_assoc], (PoolSteps.of_noPool hpre).append hst, hpost⟩)
            fun _ => CoreSpec.lift_bind fun _ _ => ?_
        intro q a14 mid1 h1
        obtain ⟨a_d, mid_d, hd1, hd2⟩ := body_bind_eval_ok _ _ h1
        rw [Body.lift_eval] at hd2; unfold liftCore at hd2
        obtain ⟨_, hok, hpr⟩ := bind_eq_ok hd2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpr)
        obtain ⟨rfl⟩ := Result.ok_injective hok
        unfold Twin.Body.Kernel.parse.Input.dispatch.i3750508433.LeapRefinement.Host.Twin.Bodies.L009_1 at hd1
        exact dispatch_loop3_spec _ _ _ _ q a_d mid_d hd1 [] .nil
    · intro ⟨self1, dispatched⟩ mid1 out rest h2
      cases dispatched with
      | Ok d1 =>
        dsimp only at h2
        rw [Body.lift_eval] at h2; unfold liftCore at h2
        obtain ⟨_, hok, hpr⟩ := bind_eq_ok h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpr)
        obtain ⟨rfl⟩ := Result.ok_injective hok
        exact ⟨rfl, ⟨_, rfl⟩⟩
      | Err e1 =>
        dsimp only at h2
        rw [Body.lift_eval] at h2; unfold liftCore at h2
        obtain ⟨_, hdo, hpr⟩ := bind_eq_ok h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpr)
        obtain ⟨_, _, hdo2⟩ := bind_eq_ok hdo
        obtain ⟨_, _, hdo3⟩ := bind_eq_ok hdo2
        obtain ⟨_, _, hdo4⟩ := bind_eq_ok hdo3
        obtain ⟨_, _, hdo5⟩ := bind_eq_ok hdo4
        obtain ⟨_, _, hdo6⟩ := bind_eq_ok hdo5
        obtain ⟨d, _, hok⟩ := bind_eq_ok hdo6
        obtain ⟨rfl⟩ := Result.ok_injective hok
        exact ⟨rfl, ⟨.Internal d, rfl⟩⟩
    · intro ⟨self1, dispatched⟩ q mid1 out rest ⟨pre1, hs_out, hq1, hst1, hpost1⟩ ⟨hmid, hout⟩
      subst hmid
      cases dispatched with
      | Ok d1 =>
        obtain ⟨b', hb'⟩ := hout
        exact ⟨pre1, hs_out, hq1, hst1, by rw [hb']; exact hpost1⟩
      | Err e1 =>
        obtain ⟨e', he'⟩ := hout
        exact ⟨pre1, hs_out, hq1, hst1, by rw [he']; exact hpost1⟩

private theorem check_queued_closure_balanced (c : parse.Input.check_queued_with_order.closure) (self : parse.Input) :
    HandlesBalanced
      (Twin.Body.Kernel.parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once c self) := by
  unfold Twin.Body.Kernel.parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once
  intro q out rest hev
  obtain ⟨a, mid, h1, h2⟩ := body_bind_eval_ok _ _ hev
  obtain ⟨p₁, hs_out, hq1, hst1, hpost1⟩ := dispatch_batch_spec self c.1 c.2 q a mid h1
  cases ha : a.1 with
  | Ok val =>
    rw [ha] at h2 hpost1
    obtain ⟨p₂, hq2, hst2⟩ := settle_batch_spec a.2 val.1 val.2 mid out rest h2 hs_out hpost1
    exact ⟨p₁ ++ p₂, by rw [hq1, hq2, List.append_assoc], hst1.append hst2⟩
  | Err e =>
    rw [ha] at h2 hpost1
    subst hpost1
    rw [Body.lift_eval] at h2; unfold liftCore at h2
    obtain ⟨_, _, hpr⟩ := bind_eq_ok h2
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hpr)
    exact ⟨p₁, hq1, hst1⟩

private theorem guarded_check_queued_balanced (self : parse.Input) (f : parse.Input.check_queued_with_order.closure) :
    HandlesBalanced (Twin.Body.Kernel.parse.Input.guarded.i1379490956.LeapRefinement.Host.Twin.Bodies.L042_0 self f) := by
  unfold Twin.Body.Kernel.parse.Input.guarded.i1379490956.LeapRefinement.Host.Twin.Bodies.L042_0
  exact HandlesBalanced.bind (check_queued_closure_balanced f _) fun _ => HandlesBalanced.lift _

theorem check_queued_with_order_balanced (self : parse.Input) (store_budget : Usize × Usize) (use_ns_lex : Bool) :
    HandlesBalanced (Twin.Body.Kernel.parse.Input.check_queued_with_order self store_budget use_ns_lex) := by
  unfold Twin.Body.Kernel.parse.Input.check_queued_with_order
  refine HandlesBalanced.bind (HandlesBalanced.lift _) fun _ => HandlesBalanced.dite
    (fun _ => HandlesBalanced.lift _) (fun _ => guarded_check_queued_balanced self _)

/-! ### 4. Callers above `check_queued_with_order` and `coarseEntry_handlesBalanced` -/

theorem flush_with_order_balanced (self : parse.Input) (use_ns_lex : Bool) :
    HandlesBalanced (Twin.Body.Kernel.parse.Input.flush_with_order self use_ns_lex) := by
  unfold Twin.Body.Kernel.parse.Input.flush_with_order
  refine HandlesBalanced.bind (HandlesBalanced.lift _) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (HandlesBalanced.lift _) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.lift _) fun _ =>
    HandlesBalanced.bind (check_queued_with_order_balanced self _ use_ns_lex) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.lift _

theorem flush_balanced (self : parse.Input) :
    HandlesBalanced (Twin.Body.Kernel.parse.Input.flush self) :=
  flush_with_order_balanced self false

theorem checkpoint_balanced (self : parse.Input) :
    HandlesBalanced (Twin.Body.Kernel.parse.transaction.Input.checkpoint self) := by
  unfold Twin.Body.Kernel.parse.transaction.Input.checkpoint
  refine HandlesBalanced.bind (flush_balanced self) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (HandlesBalanced.lift _) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.read .nextCheckpoint _ rfl) fun _ =>
    HandlesBalanced.of_readsWithin (by reads_within)

theorem commit_checkpoint_balanced (self : parse.Input) (cp : parse.transaction.Checkpoint) :
    HandlesBalanced (Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint self cp) := by
  unfold Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint
  refine HandlesBalanced.bind (HandlesBalanced.lift _) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (HandlesBalanced.lift _) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.lift _) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.dite
      (fun _ => HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ => HandlesBalanced.lift _)
      (fun _ => HandlesBalanced.lift _)) fun _ =>
    HandlesBalanced.sum_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (flush_balanced _) fun _ =>
    HandlesBalanced.result_cases (fun _ => ?_) (fun _ => HandlesBalanced.lift _)
  refine HandlesBalanced.bind (HandlesBalanced.dite
      (fun _ => HandlesBalanced.of_readsWithin (by reads_within))
      (fun _ => HandlesBalanced.lift _)) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.of_readsWithin (by reads_within)) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.lift _) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.lift _) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.lift _) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.lift _) fun _ =>
    HandlesBalanced.bind (HandlesBalanced.dite
      (fun _ => HandlesBalanced.bind (HandlesBalanced.lift _) fun _ => HandlesBalanced.of_readsWithin (by reads_within))
      (fun _ => HandlesBalanced.lift _)) fun _ =>
    HandlesBalanced.lift _

theorem query_loop0_balanced
    (iter : core.slice.iter.Iter U32) (self : parse.Input) (params : alloc.vec.Vec U32)
    (q : parse.query.Query) (n : Usize) :
    HandlesBalanced (Twin.Body.Kernel.parse.query.Input.query_loop0 iter self params q n) := by
  unfold Twin.Body.Kernel.parse.query.Input.query_loop0
  apply HandlesBalanced.mutual
  intro _ ⟨it, s, ps, qr, nn⟩
  refine MBalanced.bind (MBalanced.lift _) fun _ => MBalanced.option_cases ?_ fun _ => ?_
  · refine MBalanced.bind ?_ fun _ =>
      MBalanced.bind (MBalanced.sum_cases
        (fun _ => MBalanced.bind (MBalanced.ofBody (HandlesBalanced.of_readsWithin (by reads_within))) fun _ => MBalanced.lift _)
        (fun _ => MBalanced.lift _)) fun _ =>
      MBalanced.sum_cases (fun _ => ?_) (fun _ => MBalanced.lift _)
    · cases qr with
      | Whnf _ | Infer _ => exact MBalanced.lift _
      | DefEq _ _ =>
        refine MBalanced.bind (MBalanced.ofBody (HandlesBalanced.of_readsWithin (by reads_within))) fun _ =>
          MBalanced.result_cases
            (fun _ => MBalanced.bind (MBalanced.ofBody (HandlesBalanced.of_readsWithin (by reads_within))) fun _ => MBalanced.lift _)
            (fun _ => MBalanced.lift _)
    · refine MBalanced.bind (MBalanced.ofBody (flush_balanced _)) fun _ =>
        MBalanced.result_cases (fun _ => ?_) (fun _ => MBalanced.lift _)
      refine MBalanced.bind ?_ fun _ =>
        MBalanced.sum_cases (fun _ => ?_) (fun _ => MBalanced.lift _)
      · refine MBalanced.dite
          (fun _ => MBalanced.bind (MBalanced.lift _) fun _ => MBalanced.dite
            (fun _ => MBalanced.bind (MBalanced.ofBody (HandlesBalanced.of_readsWithin (by reads_within))) fun _ => MBalanced.lift _)
            (fun _ => MBalanced.lift _))
          (fun _ => MBalanced.lift _)
      · refine MBalanced.bind (MBalanced.query_cases
            (fun _ => MBalanced.lift _)
            (fun _ => MBalanced.lift _)
            (fun _ _ =>
              MBalanced.bind (MBalanced.lift _) fun _ =>
              MBalanced.bind ?_ fun _ =>
              MBalanced.dite (fun _ => MBalanced.lift _) fun _ =>
              MBalanced.bind (MBalanced.lift _) fun _ =>
              MBalanced.bind ?_ fun _ =>
              MBalanced.dite (fun _ => MBalanced.lift _) fun _ =>
              MBalanced.bind ?_ fun _ =>
              MBalanced.result_cases
                (fun _ => MBalanced.bind ?_ fun _ => MBalanced.lift _)
                (fun _ => MBalanced.lift _))) fun _ =>
          MBalanced.bind (MBalanced.sum_cases
            (fun _ =>
              MBalanced.bind (MBalanced.lift _) fun _ =>
              MBalanced.bind ?_ fun _ =>
              MBalanced.dite (fun _ => MBalanced.lift _) fun _ =>
              MBalanced.bind ?_ fun _ =>
              MBalanced.lift _)
            (fun _ => MBalanced.lift _)) fun _ =>
          MBalanced.sum_cases
            (fun _ =>
              MBalanced.bind ?_ fun _ =>
              MBalanced.bind (MBalanced.lift _) fun _ =>
              MBalanced.bind ?_ fun _ => MBalanced.bind ?_ fun _ =>
              MBalanced.bind (MBalanced.lift _) fun _ => ?_)
            (fun _ => MBalanced.lift _)
        all_goals (refine MBalanced.ofBody (HandlesBalanced.of_readsWithin ?_); reads_within)
  · refine MBalanced.bind (MBalanced.ofBody (HandlesBalanced.of_readsWithin (by reads_within))) fun _ =>
      MBalanced.result_cases (fun _ => MBalanced.call () _) (fun _ => MBalanced.lift _)

theorem query_balanced (self : parse.Input) (params : alloc.vec.Vec U32) (q : parse.query.Query) (n : Usize) :
    HandlesBalanced (Twin.Body.Kernel.parse.query.Input.query' self params q n) := by
  unfold Twin.Body.Kernel.parse.query.Input.query'
  exact HandlesBalanced.bind (HandlesBalanced.lift _) fun _ => query_loop0_balanced _ self params q n

theorem whnf_under_balanced (self : parse.Input) (params : alloc.vec.Vec U32) (e : U32) (n : Usize) :
    HandlesBalanced (Twin.Body.Kernel.parse.query.Input.whnf_under self params e n) := by
  unfold Twin.Body.Kernel.parse.query.Input.whnf_under
  exact HandlesBalanced.bind (query_balanced self params _ n) fun _ => HandlesBalanced.lift _

theorem infer_under_balanced (self : parse.Input) (params : alloc.vec.Vec U32) (e : U32) (n : Usize) :
    HandlesBalanced (Twin.Body.Kernel.parse.query.Input.infer_under self params e n) := by
  unfold Twin.Body.Kernel.parse.query.Input.infer_under
  exact HandlesBalanced.bind (query_balanced self params _ n) fun _ => HandlesBalanced.lift _

theorem is_def_eq_under_balanced (self : parse.Input) (params : alloc.vec.Vec U32) (a b : U32) (n : Usize) :
    HandlesBalanced (Twin.Body.Kernel.parse.query.Input.is_def_eq_under self params a b n) := by
  unfold Twin.Body.Kernel.parse.query.Input.is_def_eq_under
  exact HandlesBalanced.bind (query_balanced self params _ n) fun _ => HandlesBalanced.lift _

/-- Every session call's coarse entry body balances its worker-pool handles (`[] → []`). -/
theorem coarseEntry_handlesBalanced (c : Call) (a : SessionArgs c) :
    HandlesBalanced (coarseEntry c a).body := by
  cases c with
  | flush _ => exact flush_balanced a
  | checkpoint _ => exact checkpoint_balanced a
  | commitCheckpoint _ _ => exact commit_checkpoint_balanced a.1 a.2
  | whnfUnder _ params e n => exact whnf_under_balanced a.val (listToVec params a.property) e n
  | inferUnder _ params e n => exact infer_under_balanced a.val (listToVec params a.property) e n
  | defEqUnder _ params x y n => exact is_def_eq_under_balanced a.val (listToVec params a.property) x y n
  | newInput _ | mkStrName _ _ _ | mkNumName _ _ _ | level _ _ | node _ _ | declare _ _ | rollbackCheckpoint _ _ | releaseCheckingMemory _ =>
    exact HandlesBalanced.of_readsWithin (by dsimp [coarseEntry]; reads_within)
  | inspect _ op =>
    cases op <;> exact HandlesBalanced.of_readsWithin (by dsimp [coarseEntry]; reads_within)
  | viewOp _ op =>
    cases op <;> exact HandlesBalanced.of_readsWithin (by dsimp [coarseEntry]; reads_within)
  | takeRelease _ =>
    exact HandlesBalanced.lift _

end Leap.EndStatement
