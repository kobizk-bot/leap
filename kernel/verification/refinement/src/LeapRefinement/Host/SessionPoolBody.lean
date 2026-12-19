module

public import LeapRefinement.Host.SessionPoolCells
public import LeapRefinement.Host.WorkerProgram
meta import LeapRefinement.Host.ReadsCores

/-! Body-level prefix and delivery lemmas for `(B)` at the worker pool (`checkersRun` / `handleWait`):
* Generic `StepsTo`, `Body.expand`, and tail-recursive `Body.mutual` (`MSteps`) decomposition lemmas.
* Per-key fine facts `handleWait_fine` and `checkersRun_fine`.
* `checkersRun_stepsTo_sendTask`: any `.send .task` read inside `Twin.fineOp .checkersRun (c, work)` sends
  `.Check work tx` for the `tx` returned by its initial `.channelNew .result`.
* `serveLoop_stepsTo_sendResult`: any `.send .result (tx, res)` read inside `threadEntryCode start` was preceded by
  `.recv .task queue → .Ok (.Check work tx)` and a returning evaluation of `Work.run work` on a contiguous slice of
  the worker's cursor. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated

namespace Leap.Host.Occurrence

/-! ### 1. Generic `StepsTo` and `Body.expand` decomposition lemmas -/

theorem StepsTo.of_lift {σ : Signature} {α : Type} {v : Result α} {q mid : Cursor σ} {f : Unit}
    (h : StepsTo (Body.lift (σ := σ) v).step () q f mid) : f = () ∧ mid = q := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step h1 _ =>
    cases v using Result.cases with
    | ret a => simp [Body.step, Body.lift, pureCore] at h1
    | div => simp [Body.step, Body.lift] at h1
    | vis ev _ => cases ev; simp [Body.step, Body.lift] at h1

theorem StepsTo.of_read {σ : Signature} {k : σ.Site} {a : σ.Arg k} {q mid : Cursor σ} {f : Option (σ.Reply k)}
    (h : StepsTo (Body.read (σ := σ) k a).step none q f mid) :
    (f = none ∧ mid = q) ∨ ∃ v t, f = some v ∧ q = ⟨k, a, v, t⟩ :: mid := by
  cases h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | @step _ g _ _ q₁ _ h1 htail =>
    simp only [Body.step, Body.read, bindCore] at h1
    obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok h1
    obtain ⟨hg, rfl⟩ := Prod.mk.inj (Result.ok_injective hpc)
    cases Sum.inr.inj hg
    obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 htr
    cases htail with
    | refl => exact .inr ⟨v, t, rfl, rfl⟩
    | step h2 _ => simp [Body.step, Body.read, pureCore] at h2

private theorem repeatCore_of_stepsTo_done {σ : Signature} {α : Type} {b : Body σ α}
    {f g : b.Frame} {q mid : Cursor σ} {x : α}
    (h : StepsTo b.step f q g mid) (hd : b.next g = .done x) : b.eval f q = ok (x, mid) := by
  induction h with
  | refl =>
    unfold Body.eval
    rw [repeatCore]
    simp [Body.step, hd, pureCore]
  | step h1 _ ih =>
    unfold Body.eval at ih ⊢
    rw [repeatCore]
    rw [h1, bind_ok]
    exact ih hd

theorem StepsTo.trans {σ : Signature} {α : Type} {b : Body σ α} {f₁ f₂ f₃ : b.Frame} {q₁ q₂ q₃ : Cursor σ}
    (h₁ : StepsTo b.step f₁ q₁ f₂ q₂) (h₂ : StepsTo b.step f₂ q₂ f₃ q₃) : StepsTo b.step f₁ q₁ f₃ q₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem StepsTo.suffix {σ : Signature} {α : Type} {b : Body σ α} {f g : b.Frame} {q mid : Cursor σ}
    (h : StepsTo b.step f q g mid) : mid <:+ q := by
  induction h with
  | refl => exact List.suffix_refl _
  | @step f f₁ g q q₁ mid hs _ ih =>
    unfold Body.step at hs
    cases hn : b.next f with
    | reduce f' =>
      simp only [hn, pureCore] at hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
      exact ih
    | read k a res =>
      simp only [hn, bindCore] at hs
      obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hpc)
      obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 htr
      exact ih.trans ⟨[⟨k, a, v, t⟩], rfl⟩
    | done v => simp [hn, pureCore] at hs
    | fail e => simp [hn] at hs
    | diverge => simp [hn] at hs
    | unwind e => simp [hn] at hs
    | abort e => simp [hn] at hs

theorem StepsTo.truncate {σ : Signature} {α : Type} {b : Body σ α} {f g : b.Frame} {q mid : Cursor σ}
    (h : StepsTo b.step f q g mid) : ∃ pre, q = pre ++ mid ∧ StepsTo b.step f pre g [] := by
  induction h with
  | refl => exact ⟨[], rfl, .refl _ _⟩
  | @step f f₁ g q q₁ mid hs _ ih =>
    obtain ⟨pre, rfl, hpre⟩ := ih
    unfold Body.step at hs
    cases hn : b.next f with
    | reduce f' =>
      simp only [hn, pureCore] at hs
      obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
      cases Sum.inr.inj hfr
      exact ⟨pre, rfl, .step (by simp [Body.step, hn, pureCore]) hpre⟩
    | read k a res =>
      simp only [hn, bindCore] at hs
      obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hs
      obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hpc)
      cases Sum.inr.inj hfr
      obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 htr
      refine ⟨⟨k, a, v, t⟩ :: pre, rfl, .step ?_ hpre⟩
      simp [Body.step, hn, bindCore, (takeReply_ok_iff ..).2 ⟨t, rfl⟩, pureCore]
    | done v => simp [hn, pureCore] at hs
    | fail e => simp [hn] at hs
    | diverge => simp [hn] at hs
    | unwind e => simp [hn] at hs
    | abort e => simp [hn] at hs

theorem StepsTo.append_right {σ : Signature} {α : Type} {b : Body σ α} {f g : b.Frame} {q mid : Cursor σ}
    (h : StepsTo b.step f q g mid) (suf : Cursor σ) : StepsTo b.step f (q ++ suf) g (mid ++ suf) := by
  induction h with
  | refl => exact .refl _ _
  | @step f f₁ g q q₁ mid hs _ ih =>
    unfold Body.step at hs
    cases hn : b.next f with
    | reduce f' =>
      simp only [hn, pureCore] at hs
      obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
      cases Sum.inr.inj hfr
      exact .step (by simp [Body.step, hn, pureCore]) ih
    | read k a res =>
      simp only [hn, bindCore] at hs
      obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hs
      obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hpc)
      cases Sum.inr.inj hfr
      obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 htr
      refine .step ?_ ih
      simp [Body.step, hn, bindCore, (takeReply_ok_iff ..).2 ⟨t, rfl⟩, pureCore]
    | done v => simp [hn, pureCore] at hs
    | fail e => simp [hn] at hs
    | diverge => simp [hn] at hs
    | unwind e => simp [hn] at hs
    | abort e => simp [hn] at hs

theorem StepsTo.reaches {σ : Signature} {α : Type} {b : Body σ α} {f g : b.Frame} {q mid : Cursor σ}
    (h : StepsTo b.step f q g mid) (hf : b.Reaches f) : b.Reaches g := by
  induction h with
  | refl => exact hf
  | @step f f₁ g q q₁ mid hs _ ih =>
    unfold Body.step at hs
    cases hn : b.next f with
    | reduce f' =>
      simp only [hn, pureCore] at hs
      obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
      cases Sum.inr.inj hfr
      exact ih (Body.Reaches.reduce hf hn)
    | read k a res =>
      simp only [hn, bindCore] at hs
      obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hs
      obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hpc)
      cases Sum.inr.inj hfr
      exact ih (Body.Reaches.read v hf hn)
    | done v => simp [hn, pureCore] at hs
    | fail e => simp [hn] at hs
    | diverge => simp [hn] at hs
    | unwind e => simp [hn] at hs
    | abort e => simp [hn] at hs

theorem StepsTo.readsWithin {σ : Signature} {α : Type} {P : σ.Site → Prop} {b : Body σ α}
    (hb : b.ReadsWithin P) {f : b.Frame} {q mid : Cursor σ}
    (h : StepsTo b.step b.entry q f mid) {k : σ.Site} {a : σ.Arg k} {res : σ.Reply k → b.Frame}
    (hn : b.next f = .read k a res) : P k :=
  hb f k a res (h.reaches .entry) hn

/-- Decomposition of `StepsTo` on `Body.bind`: either still in the first body, or the first body returned `x`
leaving `q₁` and the remaining steps run in `g x`. -/
theorem StepsTo.of_bind_from {σ : Signature} {α β : Type} {b : Body σ α} {g : α → Body σ β}
    {fr₀ fr : (b.bind g).Frame} {q mid : Cursor σ}
    (h : StepsTo (b.bind g).step fr₀ q fr mid) :
    match fr₀ with
    | .inl bf₀ =>
        (∃ bf, fr = .inl bf ∧ StepsTo b.step bf₀ q bf mid) ∨
        (∃ x q₁ gf, fr = .inr ⟨x, gf⟩ ∧ b.eval bf₀ q = ok (x, q₁) ∧ StepsTo (g x).step (g x).entry q₁ gf mid)
    | .inr ⟨x, gf₀⟩ =>
        ∃ gf, fr = .inr ⟨x, gf⟩ ∧ StepsTo (g x).step gf₀ q gf mid := by
  induction h with
  | refl fr₀ q =>
    cases fr₀ with
    | inl bf₀ => exact .inl ⟨bf₀, rfl, .refl _ _⟩
    | inr p => obtain ⟨x, gf₀⟩ := p; exact ⟨gf₀, rfl, .refl _ _⟩
  | @step fr₀ fr₁ fr q q₁ mid h1 htail ih =>
    cases fr₀ with
    | inl bf₀ =>
      unfold Body.step at h1
      dsimp only [Body.bind] at h1
      cases hn : b.next bf₀ with
      | reduce bf₁ =>
        simp only [hn, Next.translate, pureCore] at h1
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
        cases Sum.inr.inj hfr
        have hbstep : b.step bf₀ q = ok (.inr bf₁, q) := by simp [Body.step, hn, pureCore]
        rcases ih with ⟨bf, rfl, hs⟩ | ⟨x, q₂, gf, rfl, hev, hs⟩
        · exact .inl ⟨bf, rfl, .step hbstep hs⟩
        · exact .inr ⟨x, q₂, gf, rfl, by unfold Body.eval at hev ⊢; rw [repeatCore, hbstep, bind_ok]; exact hev, hs⟩
      | read k a resume =>
        simp only [hn, Next.translate, bindCore] at h1
        obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok h1
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hpc)
        cases Sum.inr.inj hfr
        have hbstep : b.step bf₀ q = ok (.inr (resume v), r') := by
          simp [Body.step, hn, bindCore, htr, pureCore]
        rcases ih with ⟨bf, rfl, hs⟩ | ⟨x, q₂, gf, rfl, hev, hs⟩
        · exact .inl ⟨bf, rfl, .step hbstep hs⟩
        · exact .inr ⟨x, q₂, gf, rfl, by unfold Body.eval at hev ⊢; rw [repeatCore, hbstep, bind_ok]; exact hev, hs⟩
      | done x =>
        simp only [hn, Next.translate, pureCore] at h1
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
        cases Sum.inr.inj hfr
        obtain ⟨gf, rfl, hs⟩ := ih
        exact .inr ⟨x, q, gf, rfl, repeatCore_of_stepsTo_done (.refl _ _) hn, hs⟩
      | fail e => simp [hn, Next.translate] at h1
      | diverge => simp [hn, Next.translate] at h1
      | unwind e => simp [hn, Next.translate] at h1
      | abort e => simp [hn, Next.translate] at h1
    | inr p =>
      obtain ⟨x, gf₀⟩ := p
      unfold Body.step at h1
      dsimp only [Body.bind] at h1
      cases hn : (g x).next gf₀ with
      | reduce gf₁ =>
        simp only [hn, Next.translate, pureCore] at h1
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
        cases Sum.inr.inj hfr
        obtain ⟨gf, rfl, hs⟩ := ih
        exact ⟨gf, rfl, .step (by simp [Body.step, hn, pureCore]) hs⟩
      | read k a resume =>
        simp only [hn, Next.translate, bindCore] at h1
        obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok h1
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hpc)
        cases Sum.inr.inj hfr
        obtain ⟨gf, rfl, hs⟩ := ih
        exact ⟨gf, rfl, .step (by simp [Body.step, hn, bindCore, htr, pureCore]) hs⟩
      | done y =>
        simp only [hn, Next.translate, pureCore] at h1
        cases (Prod.mk.inj (Result.ok_injective h1)).1
      | fail e => simp [hn, Next.translate] at h1
      | diverge => simp [hn, Next.translate] at h1
      | unwind e => simp [hn, Next.translate] at h1
      | abort e => simp [hn, Next.translate] at h1

theorem StepsTo.of_bind {σ : Signature} {α β : Type} {b : Body σ α} {g : α → Body σ β}
    {fr : (b.bind g).Frame} {q mid : Cursor σ}
    (h : StepsTo (b.bind g).step (b.bind g).entry q fr mid) :
    (∃ bf, fr = .inl bf ∧ StepsTo b.step b.entry q bf mid) ∨
    (∃ x q₁ gf, fr = .inr ⟨x, gf⟩ ∧ b.eval b.entry q = ok (x, q₁) ∧ StepsTo (g x).step (g x).entry q₁ gf mid) :=
  StepsTo.of_bind_from h

/-- Truncating a returning `Body.eval` on `q` leaving `mid` to the exact consumed prefix `pre`, and extracting
a `StepsTo` witness ending at `.done a`. -/
theorem Body.eval_to_stepsTo {σ : Signature} {α : Type} (b : Body σ α) :
    ∀ (f : b.Frame) (q mid : Cursor σ) (a : α),
      b.eval f q = ok (a, mid) →
      ∃ g, StepsTo b.step f q g mid ∧ b.next g = .done a := by
  have key : ∀ (f : b.Frame) (q mid : Cursor σ) (a : α),
      repeatCore b.step f q = ok (a, mid) →
      ∃ g, StepsTo b.step f q g mid ∧ b.next g = .done a := by
    partial_induct repeatCore
    intro loop ih f q mid a run
    obtain ⟨⟨op, q₁⟩, hstep, rest⟩ := bind_eq_ok run
    cases op with
    | inl v =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
      unfold Body.step at hstep
      cases hn : b.next f <;> simp [hn, pureCore, bindCore] at hstep
      case done w =>
        obtain ⟨rfl, rfl⟩ := hstep
        exact ⟨f, .refl _ _, hn⟩
      case read k arg res =>
        obtain ⟨⟨w, r'⟩, _, hpc⟩ := bind_eq_ok hstep
        simp at hpc
    | inr f₁ =>
      obtain ⟨g, hst, hdn⟩ := ih f₁ q₁ mid a rest
      exact ⟨g, .step hstep hst, hdn⟩
  exact key

theorem Body.eval_truncate {σ : Signature} {α : Type} (b : Body σ α) {f : b.Frame} {q mid : Cursor σ} {a : α}
    (run : b.eval f q = ok (a, mid)) : ∃ pre, q = pre ++ mid ∧ b.eval f pre = ok (a, []) := by
  obtain ⟨g, hst, hdn⟩ := b.eval_to_stepsTo f q mid a run
  obtain ⟨pre, hq, hpre⟩ := hst.truncate
  exact ⟨pre, hq, repeatCore_of_stepsTo_done hpre hdn⟩

/-- Decomposition of `StepsTo` on `Body.expand`: when an expanded body reaches an `.inOp k a res g` frame, it
earlier entered `.inOp k a res (op k a).entry` leaving `q_op`, and stepped inside `op k a` from `q_op` to `mid`. -/
theorem StepsTo.of_expand {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)} {q_orig : Cursor τ} :
    ∀ {fr₀ fr : (b.expand op).Frame} {q mid : Cursor τ},
      StepsTo (b.expand op).step fr₀ q fr mid →
      (match fr₀ with
       | .caller _ => StepsTo (b.expand op).step (.caller b.entry) q_orig fr₀ q
       | .inOp k a res g₀ =>
           ∃ q_op, StepsTo (b.expand op).step (.caller b.entry) q_orig (.inOp k a res (op k a).entry) q_op ∧
             StepsTo (op k a).step (op k a).entry q_op g₀ q) →
      match fr with
      | .caller _ => True
      | .inOp k a res g =>
          ∃ q_op, StepsTo (b.expand op).step (.caller b.entry) q_orig (.inOp k a res (op k a).entry) q_op ∧
            StepsTo (op k a).step (op k a).entry q_op g mid := by
  intro fr₀ fr q mid h
  induction h with
  | refl fr₀ q =>
    intro hinv
    cases fr₀ with
    | caller _ => trivial
    | inOp k a res g₀ => exact hinv
  | @step fr₀ fr₁ fr q q₁ mid hs htail ih =>
    intro hinv
    cases fr₀ with
    | caller f₀ =>
      have hreach1 : StepsTo (b.expand op).step (.caller b.entry) q_orig fr₁ q₁ :=
        hinv.trans (.step hs (.refl _ _))
      unfold Body.step at hs
      simp only [Body.expand] at hs
      cases hn : b.next f₀ with
      | reduce f' =>
        simp only [hn, pureCore] at hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
        cases Sum.inr.inj hfr
        exact ih hreach1
      | read k a res =>
        simp only [hn, pureCore] at hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
        cases Sum.inr.inj hfr
        exact ih ⟨q, hreach1, .refl _ _⟩
      | done v => simp [hn, pureCore] at hs
      | fail e => simp [hn] at hs
      | diverge => simp [hn] at hs
      | unwind e => simp [hn] at hs
      | abort e => simp [hn] at hs
    | inOp k a res g₀ =>
      obtain ⟨q_op, hpre, hop⟩ := hinv
      unfold Body.step at hs
      simp only [Body.expand] at hs
      cases hn : (op k a).next g₀ with
      | reduce g' =>
        simp only [hn, pureCore] at hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
        cases Sum.inr.inj hfr
        exact ih ⟨q_op, hpre, hop.trans (.step (by simp [Body.step, hn, pureCore]) (.refl _ _))⟩
      | read k' a' res' =>
        simp only [hn, bindCore] at hs
        obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hpc)
        cases Sum.inr.inj hfr
        exact ih ⟨q_op, hpre, hop.trans (.step (by simp [Body.step, hn, bindCore, htr, pureCore]) (.refl _ _))⟩
      | done v =>
        simp only [hn, pureCore] at hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
        cases Sum.inr.inj hfr
        have hstep_full : StepsTo (b.expand op).step (.caller b.entry) q_orig (.caller (res v)) q := by
          have hop_exp : ∀ {g₁ g₂ : (op k a).Frame} {qa qb : Cursor τ},
              StepsTo (op k a).step g₁ qa g₂ qb →
              StepsTo (b.expand op).step (.inOp k a res g₁) qa (.inOp k a res g₂) qb := by
            intro g₁ g₂ qa qb hst
            induction hst with
            | refl => exact .refl _ _
            | @step gx gy gz qx qy qz h1 _ ih2 =>
              unfold Body.step at h1
              cases hnx : (op k a).next gx with
              | reduce gx' =>
                simp only [hnx, pureCore] at h1
                obtain ⟨hfx, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
                cases Sum.inr.inj hfx
                exact .step (by simp [Body.step, Body.expand, hnx, pureCore]) ih2
              | read ks argx rs =>
                simp only [hnx, bindCore] at h1
                obtain ⟨⟨vx, rx'⟩, htx, hpx⟩ := bind_eq_ok h1
                obtain ⟨hfx, rfl⟩ := Prod.mk.inj (Result.ok_injective hpx)
                cases Sum.inr.inj hfx
                exact .step (by simp [Body.step, Body.expand, hnx, bindCore, htx, pureCore]) ih2
              | done vx => simp [hnx, pureCore] at h1
              | fail ex => simp [hnx] at h1
              | diverge => simp [hnx] at h1
              | unwind ex => simp [hnx] at h1
              | abort ex => simp [hnx] at h1
          exact (hpre.trans (hop_exp hop)).trans (.step (by simp [Body.step, Body.expand, hn, pureCore]) (.refl _ _))
        exact ih hstep_full
      | fail e => simp [hn] at hs
      | diverge => simp [hn] at hs
      | unwind e => simp [hn] at hs
      | abort e => simp [hn] at hs

theorem StepsTo.of_expand_inOp {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)} {q mid : Cursor τ}
    {k : σ.Site} {a : σ.Arg k} {res : σ.Reply k → b.Frame} {g : (op k a).Frame}
    (h : StepsTo (b.expand op).step (.caller b.entry) q (.inOp k a res g) mid) :
    ∃ q_op, StepsTo (b.expand op).step (.caller b.entry) q (.inOp k a res (op k a).entry) q_op ∧
      StepsTo (op k a).step (op k a).entry q_op g mid :=
  StepsTo.of_expand h (.refl _ _)

/-! ### 2. Single-iteration `MSteps` and tail-recursive `Body.mutual` decomposition -/

/-- Steps strictly within one `MBody` invocation (reductions and reads, stopping before `.call` or `.done`). -/
inductive MSteps {σ : Signature} {I : Type} {In Out : I → Type} {α : Type} (m : MBody σ I In Out α) :
    m.Frame → Cursor σ → m.Frame → Cursor σ → Prop where
  | refl (f : m.Frame) (q : Cursor σ) : MSteps m f q f q
  | reduce {f f' g : m.Frame} {q mid : Cursor σ} :
      m.next f = .reduce f' → MSteps m f' q g mid → MSteps m f q g mid
  | read {f : m.Frame} {k : σ.Site} {a : σ.Arg k} {res : σ.Reply k → m.Frame} {v : σ.Reply k} {t : Nat}
      {g : m.Frame} {q mid : Cursor σ} :
      m.next f = .read k a res → MSteps m (res v) q g mid → MSteps m f (⟨k, a, v, t⟩ :: q) g mid

theorem MSteps.trans {σ : Signature} {I : Type} {In Out : I → Type} {α : Type} {m : MBody σ I In Out α}
    {f₁ f₂ f₃ : m.Frame} {q₁ q₂ q₃ : Cursor σ}
    (h₁ : MSteps m f₁ q₁ f₂ q₂) (h₂ : MSteps m f₂ q₂ f₃ q₃) : MSteps m f₁ q₁ f₃ q₃ := by
  induction h₁ with
  | refl => exact h₂
  | reduce hr _ ih => exact .reduce hr (ih h₂)
  | read hr _ ih => exact .read hr (ih h₂)

theorem MSteps.suffix {σ : Signature} {I : Type} {In Out : I → Type} {α : Type} {m : MBody σ I In Out α}
    {f g : m.Frame} {q mid : Cursor σ} (h : MSteps m f q g mid) : mid <:+ q := by
  induction h with
  | refl => exact List.suffix_refl _
  | reduce _ _ ih => exact ih
  | read _ _ ih => exact ih.trans ⟨[_], rfl⟩

theorem MSteps.of_ofBody {σ : Signature} {I : Type} {In Out : I → Type} {α : Type} {b : Body σ α}
    {f g : (MBody.ofBody (I := I) (In := In) (Out := Out) b).Frame} {q mid : Cursor σ}
    (h : MSteps (MBody.ofBody (I := I) (In := In) (Out := Out) b) f q g mid) :
    StepsTo b.step f q g mid := by
  induction h with
  | refl => exact .refl _ _
  | @reduce f f' g q mid hr _ ih =>
    change (b.next f).toMNext = .reduce f' at hr
    cases hn : b.next f with
    | reduce f'' =>
      rw [hn] at hr; cases hr
      exact .step (by simp [Body.step, hn, pureCore]) ih
    | _ => rw [hn] at hr; cases hr
  | @read f k a res v t g q mid hr _ ih =>
    change (b.next f).toMNext = .read k a res at hr
    cases hn : b.next f with
    | read k' a' res' =>
      rw [hn] at hr; cases hr
      exact .step (by simp [Body.step, hn, bindCore, (takeReply_ok_iff ..).2 ⟨t, rfl⟩, pureCore]) ih
    | _ => rw [hn] at hr; cases hr

theorem MSteps.of_lift {σ : Signature} {I : Type} {In Out : I → Type} {α : Type} {v : Result α}
    {q mid : Cursor σ} {g : Unit}
    (h : MSteps (MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) v) () q g mid) :
    g = () ∧ mid = q :=
  StepsTo.of_lift (MSteps.of_ofBody h)

theorem MSteps.of_call {σ : Signature} {I : Type} {In Out : I → Type} {j : I} {a : In j}
    {q mid : Cursor σ} {g : (MBody.call (σ := σ) (Out := Out) j a).Frame}
    (h : MSteps (MBody.call (σ := σ) (Out := Out) j a) (MBody.call (σ := σ) (Out := Out) j a).entry q g mid) :
    g = none ∧ mid = q := by
  generalize he : (MBody.call (σ := σ) (Out := Out) j a).entry = e at h
  cases h with
  | refl => exact ⟨he.symm, rfl⟩
  | reduce hr _ => rw [← he] at hr; simp [MBody.call] at hr
  | read hr _ => rw [← he] at hr; simp [MBody.call] at hr

theorem MSteps.of_bind_from {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β}
    {fr₀ fr : (m₁.bind m₂).Frame} {q mid : Cursor σ}
    (h : MSteps (m₁.bind m₂) fr₀ q fr mid) :
    match fr₀ with
    | .inl f₁ =>
        (∃ f₁', fr = .inl f₁' ∧ MSteps m₁ f₁ q f₁' mid) ∨
        (∃ x f₁' q₁ f₂, fr = .inr ⟨x, f₂⟩ ∧ MSteps m₁ f₁ q f₁' q₁ ∧ m₁.next f₁' = .done x ∧
          MSteps (m₂ x) (m₂ x).entry q₁ f₂ mid)
    | .inr ⟨x, f₂⟩ =>
        ∃ f₂', fr = .inr ⟨x, f₂'⟩ ∧ MSteps (m₂ x) f₂ q f₂' mid := by
  induction h with
  | refl fr₀ q =>
    cases fr₀ with
    | inl f₁ => exact .inl ⟨f₁, rfl, .refl _ _⟩
    | inr p => obtain ⟨x, f₂⟩ := p; exact ⟨f₂, rfl, .refl _ _⟩
  | @reduce fr₀ fr₁ fr q mid hr _ ih =>
    cases fr₀ with
    | inl f₁ =>
      change (m₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (m₂ v).entry⟩)) = .reduce fr₁ at hr
      cases hn : m₁.next f₁ with
      | reduce f₁' =>
        rw [hn] at hr; cases hr
        rcases ih with ⟨f', rfl, hs⟩ | ⟨x, f', q₁, f₂, rfl, hs1, hd, hs2⟩
        · exact .inl ⟨f', rfl, .reduce hn hs⟩
        · exact .inr ⟨x, f', q₁, f₂, rfl, .reduce hn hs1, hd, hs2⟩
      | done x =>
        rw [hn] at hr; cases hr
        obtain ⟨f₂, rfl, hs2⟩ := ih
        exact .inr ⟨x, f₁, q, f₂, rfl, .refl _ _, hn, hs2⟩
      | _ => rw [hn] at hr; cases hr
    | inr p =>
      obtain ⟨x, f₂⟩ := p
      change ((m₂ x).next f₂).translate (fun s => .inr ⟨x, s⟩) .done = .reduce fr₁ at hr
      cases hn : (m₂ x).next f₂ with
      | reduce f₂' =>
        rw [hn] at hr; cases hr
        obtain ⟨f₂'', rfl, hs⟩ := ih
        exact ⟨f₂'', rfl, .reduce hn hs⟩
      | _ => rw [hn] at hr; cases hr
  | @read fr₀ k a res v t fr q mid hr _ ih =>
    cases fr₀ with
    | inl f₁ =>
      change (m₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (m₂ v).entry⟩)) = .read k a res at hr
      cases hn : m₁.next f₁ with
      | read k' a' res' =>
        rw [hn] at hr; cases hr
        rcases ih with ⟨f', rfl, hs⟩ | ⟨x, f', q₁, f₂, rfl, hs1, hd, hs2⟩
        · exact .inl ⟨f', rfl, .read hn hs⟩
        · exact .inr ⟨x, f', q₁, f₂, rfl, .read hn hs1, hd, hs2⟩
      | _ => rw [hn] at hr; cases hr
    | inr p =>
      obtain ⟨x, f₂⟩ := p
      change ((m₂ x).next f₂).translate (fun s => .inr ⟨x, s⟩) .done = .read k a res at hr
      cases hn : (m₂ x).next f₂ with
      | read k' a' res' =>
        rw [hn] at hr; cases hr
        obtain ⟨f₂'', rfl, hs⟩ := ih
        exact ⟨f₂'', rfl, .read hn hs⟩
      | _ => rw [hn] at hr; cases hr

theorem MSteps.of_bind {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β}
    {fr : (m₁.bind m₂).Frame} {q mid : Cursor σ}
    (h : MSteps (m₁.bind m₂) (m₁.bind m₂).entry q fr mid) :
    (∃ f₁', fr = .inl f₁' ∧ MSteps m₁ m₁.entry q f₁' mid) ∨
    (∃ x f₁' q₁ f₂, fr = .inr ⟨x, f₂⟩ ∧ MSteps m₁ m₁.entry q f₁' q₁ ∧ m₁.next f₁' = .done x ∧
      MSteps (m₂ x) (m₂ x).entry q₁ f₂ mid) :=
  MSteps.of_bind_from h

/-- Every continuation in a tail-recursive `Body.mutual` immediately returns its argument. -/
def TailCont {σ : Signature} {In Out : Unit → Type} {M : ∀ i : Unit, In i → MBody σ Unit In Out (Out i)} :
    ∀ {c : Unit}, Cont M () c → Prop
  | _, .nil => True
  | _, .cons (caller := caller) (arg := arg) res tail =>
      (∀ v, (M caller arg).next (res v) = .done v) ∧ TailCont tail

/-- Tail-recursive `Body.mutual` invariant: preserves `Inv` across tail iterations and `InvOut` across returning
continuations. -/
theorem StepsTo.of_mutual_tail {σ : Signature} {In Out : Unit → Type}
    {M : ∀ i : Unit, In i → MBody σ Unit In Out (Out i)}
    (htail : ∀ (x : In ()) (f : (M () x).Frame) (j : Unit) (a : In j) (res : Out j → (M () x).Frame),
      (M () x).next f = .call j a res → ∀ v, (M () x).next (res v) = .done v)
    (Inv : In () → Cursor σ → Prop) (InvOut : Out () → Prop)
    (hcall : ∀ x q mf q' x' res, Inv x q → MSteps (M () x) (M () x).entry q mf q' →
      (M () x).next mf = .call () x' res → Inv x' q')
    (hdone : ∀ x q mf q' v, Inv x q → MSteps (M () x) (M () x).entry q mf q' →
      (M () x).next mf = .done v → InvOut v)
    {x₀ : In ()} {q_orig : Cursor σ} (hinv₀ : Inv x₀ q_orig)
    {fr : (Body.mutual M () x₀).Frame} {mid : Cursor σ}
    (h : StepsTo (Body.mutual M () x₀).step (Body.mutual M () x₀).entry q_orig fr mid) :
    TailCont fr.cont ∧
      ((∃ q_cur, q_cur <:+ q_orig ∧ Inv fr.arg q_cur ∧ MSteps (M () fr.arg) (M () fr.arg).entry q_cur fr.frame mid) ∨
       (∃ v, (M () fr.arg).next fr.frame = .done v ∧ InvOut v)) := by
  have gen : ∀ {fr₀ fr : (Body.mutual M () x₀).Frame} {q mid : Cursor σ},
      StepsTo (Body.mutual M () x₀).step fr₀ q fr mid →
      q <:+ q_orig →
      (TailCont fr₀.cont ∧
        ((∃ q_cur, q_cur <:+ q_orig ∧ Inv fr₀.arg q_cur ∧ MSteps (M () fr₀.arg) (M () fr₀.arg).entry q_cur fr₀.frame q) ∨
         (∃ v, (M () fr₀.arg).next fr₀.frame = .done v ∧ InvOut v))) →
      TailCont fr.cont ∧
        ((∃ q_cur, q_cur <:+ q_orig ∧ Inv fr.arg q_cur ∧ MSteps (M () fr.arg) (M () fr.arg).entry q_cur fr.frame mid) ∨
         (∃ v, (M () fr.arg).next fr.frame = .done v ∧ InvOut v)) := by
    intro fr₀ fr q mid hst
    induction hst with
    | refl _ _ => intro _ hi; exact hi
    | @step fr₀ fr₁ fr q q₁ mid hs _ ih =>
      intro hqs ⟨htc, hbody⟩
      obtain ⟨cur, arg, f0, cont⟩ := fr₀
      cases cur
      unfold Body.step at hs
      dsimp only [Body.mutual] at hs
      cases hn : (M () arg).next f0 with
      | reduce f' =>
        simp only [hn, pureCore] at hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
        cases Sum.inr.inj hfr
        rcases hbody with ⟨q_cur, hqc, hinv, hms⟩ | ⟨v, hd, _⟩
        · exact ih hqs ⟨htc, .inl ⟨q_cur, hqc, hinv, hms.trans (.reduce hn (.refl _ _))⟩⟩
        · rw [hn] at hd; cases hd
      | read k a res =>
        simp only [hn, bindCore] at hs
        obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hpc)
        cases Sum.inr.inj hfr
        obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 htr
        have hq1s : r' <:+ q_orig := List.IsSuffix.trans ⟨[_], rfl⟩ hqs
        rcases hbody with ⟨q_cur, hqc, hinv, hms⟩ | ⟨w, hd, _⟩
        · exact ih hq1s ⟨htc, .inl ⟨q_cur, hqc, hinv, hms.trans (.read hn (.refl _ _))⟩⟩
        · rw [hn] at hd; cases hd
      | call j a' res =>
        cases j
        simp only [hn, pureCore] at hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
        cases Sum.inr.inj hfr
        rcases hbody with ⟨q_cur, hqc, hinv, hms⟩ | ⟨w, hd, _⟩
        · exact ih hqs ⟨⟨htail arg f0 () a' res hn, htc⟩, .inl ⟨q, hqs, hcall arg q_cur f0 q a' res hinv hms hn, .refl _ _⟩⟩
        · rw [hn] at hd; cases hd
      | done v =>
        simp only [hn] at hs
        cases cont with
        | nil => simp [pureCore] at hs
        | cons res tail =>
          simp only [pureCore] at hs
          obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
          cases Sum.inr.inj hfr
          have hv : InvOut v := by
            rcases hbody with ⟨q_cur, _, hinv, hms⟩ | ⟨w, hd, hw⟩
            · exact hdone arg q_cur f0 q v hinv hms hn
            · rw [hn] at hd; cases hd; exact hw
          exact ih hqs ⟨htc.2, .inr ⟨v, htc.1 v, hv⟩⟩
      | fail e => simp [hn] at hs
      | diverge => simp [hn] at hs
      | unwind e => simp [hn] at hs
      | abort e => simp [hn] at hs
  exact gen h (List.suffix_refl q_orig) ⟨trivial, .inl ⟨q_orig, List.suffix_refl q_orig, hinv₀, .refl _ _⟩⟩

/-- Every recursive call inside `m` is in tail position (its continuation immediately returns `.done v`). -/
def MBody.TailRec {σ : Signature} {In Out : Unit → Type} (m : MBody σ Unit In Out (Out ())) : Prop :=
  ∀ (f : m.Frame) (j : Unit) (a : In j) (res : Out j → m.Frame), m.next f = .call j a res → ∀ v, m.next (res v) = .done v

theorem MBody.noCall_ofBody {σ : Signature} {I : Type} {In Out : I → Type} {α : Type} (b : Body σ α) :
    ∀ f j a res, (MBody.ofBody (I := I) (In := In) (Out := Out) b).next f ≠ .call j a res := by
  intro f j a res h
  change (b.next f).toMNext = .call j a res at h
  cases hn : b.next f <;> rw [hn] at h <;> cases h

theorem MBody.TailRec.ofBody {σ : Signature} {In Out : Unit → Type} (b : Body σ (Out ())) :
    (MBody.ofBody (I := Unit) (In := In) (Out := Out) b).TailRec :=
  fun f j a res h => absurd h (MBody.noCall_ofBody b f j a res)

theorem MBody.TailRec.lift {σ : Signature} {In Out : Unit → Type} (v : Result (Out ())) :
    (MBody.lift (σ := σ) (I := Unit) (In := In) (Out := Out) v).TailRec :=
  MBody.TailRec.ofBody _

theorem MBody.TailRec.call {σ : Signature} {In Out : Unit → Type} (a : In ()) :
    (MBody.call (σ := σ) (I := Unit) (In := In) (Out := Out) () a).TailRec := by
  intro f j a' res h v
  cases j
  cases f with
  | none =>
    simp only [MBody.call] at h
    cases h
    rfl
  | some _ => simp [MBody.call] at h

theorem MBody.TailRec.bind {σ : Signature} {In Out : Unit → Type} {α : Type}
    {m₁ : MBody σ Unit In Out α} {m₂ : α → MBody σ Unit In Out (Out ())}
    (h₁ : ∀ f j a res, m₁.next f ≠ .call j a res) (h₂ : ∀ x, (m₂ x).TailRec) :
    (m₁.bind m₂).TailRec := by
  intro f j a res h v
  cases j
  cases f with
  | inl f₁ =>
    change (m₁.next f₁).translate .inl (fun x => .reduce (.inr ⟨x, (m₂ x).entry⟩)) = .call () a res at h
    cases hn : m₁.next f₁ with
    | call j' a' res' => exact absurd hn (h₁ f₁ j' a' res')
    | _ => rw [hn] at h; cases h
  | inr p =>
    obtain ⟨x, f₂⟩ := p
    change ((m₂ x).next f₂).translate (fun s => .inr ⟨x, s⟩) .done = .call () a res at h
    cases hn : (m₂ x).next f₂ with
    | call j' a' res' =>
      cases j'
      rw [hn] at h
      simp only [MNext.translate, MNext.call.injEq] at h
      obtain ⟨_, ha, hres⟩ := h
      cases eq_of_heq ha
      cases eq_of_heq hres
      simp only [MBody.bind, Function.comp, h₂ x f₂ () a res' hn v, MNext.translate]
    | _ => rw [hn] at h; cases h

theorem MBody.noCall_bind {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β}
    (h₁ : ∀ f j a res, m₁.next f ≠ .call j a res) (h₂ : ∀ x f j a res, (m₂ x).next f ≠ .call j a res) :
    ∀ f j a res, (m₁.bind m₂).next f ≠ .call j a res := by
  intro f j a res h
  cases f with
  | inl f₁ =>
    change (m₁.next f₁).translate .inl (fun x => .reduce (.inr ⟨x, (m₂ x).entry⟩)) = .call j a res at h
    cases hn : m₁.next f₁ with
    | call j' a' res' => exact absurd hn (h₁ f₁ j' a' res')
    | _ => rw [hn] at h; cases h
  | inr p =>
    obtain ⟨x, f₂⟩ := p
    change ((m₂ x).next f₂).translate (fun s => .inr ⟨x, s⟩) .done = .call j a res at h
    cases hn : (m₂ x).next f₂ with
    | call j' a' res' => exact absurd hn (h₂ x f₂ j' a' res')
    | _ => rw [hn] at h; cases h

end Leap.Host.Occurrence

namespace Leap.EndStatement

/-! ### 3. One-line `ReadsWithin` pool corollaries -/

/-- No cut key other than `.checkersRun` reads `.send .task`. -/
theorem fineOp_noSendTask (key : PureSite) (arg : PureSite.Arg key) (hk : key ≠ .checkersRun) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .send .task) := by
  cases key with
  | checkersRun => exact absurd rfl hk
  | vecCapacity k => cases k <;> reads_within
  | mapCapacity k => cases k <;> reads_within
  | catchWorker k => cases k <;> reads_within
  | arcGetMut k => cases k <;> reads_within
  | arcStrongCount k => cases k <;> reads_within
  | pagesNew k => cases k <;> reads_within
  | pagesGet k => cases k <;> reads_within
  | pagesTrim k => cases k <;> reads_within
  | pagesShare k => cases k <;> reads_within
  | pagesRenewed k => cases k <;> reads_within
  | pagesBytes k => cases k <;> reads_within
  | pagesIsShared k => cases k <;> reads_within
  | _ => reads_within

theorem checkersPool_noSendResult (c : parse.checkers.Checkers) :
    (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.pool c).ReadsWithin
      (fun (s : Generated.Site) => s ≠ .send .result) := by
  reads_within

theorem checkersPool_noSendTask (c : parse.checkers.Checkers) :
    (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.pool c).ReadsWithin
      (fun (s : Generated.Site) => s ≠ .send .task) := by
  reads_within

theorem checkersSpawn_noSendTask (c : parse.checkers.Checkers) (body : parse.checkers.Checkers.start.closure) :
    (Leap.Host.Generated.Body.Kernel.parse.checkers.spawn.i1102482382.LeapRefinement.Host.Generated.Bodies.L043_0 c body).ReadsWithin
      (fun (s : Generated.Site) => s ≠ .send .task) := by
  reads_within

/-! ### 4. Per-key fine facts: `handleWait` and `checkersRun` -/

/-- Per-key fine fact for `handleWait`: consumes `.mutexIntoInner h` followed by `.recv .result rx'`, where `rx'` is
the unwrapped receiver from the mutex reply. -/
theorem handleWait_fine {h : PureSite.Arg .handleWait} {q mid : Cursor Generated.signature}
    {ret : PureSite.Reply .handleWait}
    (hrun : (Twin.fineOp .handleWait h).eval (Twin.fineOp .handleWait h).entry q = ok (ret, mid)) :
    ∃ (mxR : Generated.Reply .mutexIntoInner) (rx' : std.sync.mpsc.Receiver WorkerValue) (t₁ t₂ : Nat),
      q = ⟨.mutexIntoInner, h, mxR, t₁⟩ :: ⟨.recv .result, rx', ret, t₂⟩ :: mid ∧
      (mxR = .Ok rx' ∨ mxR = .Err ⟨rx'⟩) := by
  change (Leap.Host.Generated.Body.Kernel.parse.checkers.Handle.wait.i969590990.LeapRefinement.Host.Generated.Bodies.TwinLower h).eval _ q = ok (ret, mid) at hrun
  unfold Leap.Host.Generated.Body.Kernel.parse.checkers.Handle.wait.i969590990.LeapRefinement.Host.Generated.Bodies.TwinLower at hrun
  obtain ⟨⟨mxR, q₁⟩, h1, hrun1⟩ := bind_eq_ok ((Body.bind_eval_ok_iff ..).1 hrun)
  obtain ⟨t₁, rfl⟩ := gread_ok h1
  dsimp only at hrun1
  obtain ⟨⟨rx', q₂⟩, h2, hrun2⟩ := bind_eq_ok ((Body.bind_eval_ok_iff ..).1 hrun1)
  rw [Body.lift_eval] at h2
  dsimp only [liftCore] at h2
  obtain ⟨hunwrap, rfl⟩ : core.result.Result.unwrap_or_else
      (Kernel.std.sync.poison.PoisonError.into_inner.Insts.CoreOpsFunctionFnOnceTuplePoisonErrorT
        (std.sync.mpsc.Receiver Leap.Statement.WorkOutcome)) mxR () = ok rx' ∧ q₁ = q₂ := by
    obtain ⟨v, hv, hret⟩ := bind_eq_ok h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨hv, rfl⟩
  dsimp only at hrun2
  obtain ⟨t₂, rfl⟩ := gread_ok hrun2
  refine ⟨mxR, rx', t₁, t₂, rfl, ?_⟩
  cases mxR with
  | Ok r =>
    simp [core.result.Result.unwrap_or_else] at hunwrap
    exact .inl (congrArg core.result.Result.Ok hunwrap)
  | Err e =>
    cases e with
    | mk r =>
      simp [core.result.Result.unwrap_or_else,
        std.sync.poison.PoisonError.into_inner.Insts.CoreOpsFunctionFnOnceTuplePoisonErrorT.call_once] at hunwrap
      exact .inr (by rw [hunwrap])

/-- Per-key fine fact for `checkersRun`: starts with `.channelNew .result ()` returning `(tx, rx)`, runs
`Checkers.start c (Task.Check work tx)`, and on `Ok ()` reads `.mutexNew .handle rx` returning `h`. -/
theorem checkersRun_fine {c : parse.checkers.Checkers} {work : parse.Work} {q mid : Cursor Generated.signature}
    {ret : PureSite.Reply .checkersRun}
    (hrun : (Twin.fineOp .checkersRun (c, work)).eval (Twin.fineOp .checkersRun (c, work)).entry q = ok (ret, mid)) :
    ∃ (tx : std.sync.mpsc.Sender WorkerValue) (rx : std.sync.mpsc.Receiver WorkerValue) (t_ch : Nat)
      (q₁ : Cursor Generated.signature) (startRes : core.result.Result Unit core.io.error.Error)
      (q₂ : Cursor Generated.signature),
      q = ⟨.channelNew .result, (), (tx, rx), t_ch⟩ :: q₁ ∧
      (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start c (.Check work tx)).eval
        (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start c (.Check work tx)).entry q₁ =
        ok (startRes, q₂) ∧
      ((∃ e, startRes = .Err e ∧ ret = .Err e ∧ mid = q₂) ∨
       (startRes = .Ok () ∧ ∃ h t_mx, q₂ = ⟨.mutexNew .handle, rx, h, t_mx⟩ :: mid ∧ ret = .Ok h)) := by
  change (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.run c work).eval
    (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.run c work).entry q = ok (ret, mid) at hrun
  unfold Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.run at hrun
  obtain ⟨⟨⟨tx, rx⟩, q₁⟩, h1, hrun1⟩ := bind_eq_ok ((Body.bind_eval_ok_iff ..).1 hrun)
  obtain ⟨t_ch, rfl⟩ := gread_ok h1
  dsimp only at hrun1
  obtain ⟨⟨startRes, q₂⟩, h2, hrun2⟩ := bind_eq_ok ((Body.bind_eval_ok_iff ..).1 hrun1)
  dsimp only at hrun2
  refine ⟨tx, rx, t_ch, q₁, startRes, q₂, rfl, h2, ?_⟩
  cases startRes with
  | Err e =>
    have hrun2' : (Body.lift (σ := Generated.signature) (ok (core.result.Result.Err e : core.result.Result WorkHandle core.io.error.Error))).eval () q₂ = ok (ret, mid) := hrun2
    rw [Body.lift_eval] at hrun2'
    simp only [liftCore, bind_ok] at hrun2'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun2')
    exact .inl ⟨e, rfl, rfl, rfl⟩
  | Ok u =>
    cases u
    have hrun2' : ((Body.read (σ := Generated.signature) (.mutexNew .handle) rx).bind fun a =>
        Body.lift (ok (core.result.Result.Ok a : core.result.Result WorkHandle core.io.error.Error))).eval
        ((Body.read (σ := Generated.signature) (.mutexNew .handle) rx).bind fun a =>
        Body.lift (ok (core.result.Result.Ok a : core.result.Result WorkHandle core.io.error.Error))).entry q₂ = ok (ret, mid) := hrun2
    obtain ⟨⟨h, q₃⟩, h3, hrun3⟩ := bind_eq_ok ((Body.bind_eval_ok_iff ..).1 hrun2')
    obtain ⟨t_mx, rfl⟩ := gread_ok h3
    have hrun3' : (Body.lift (σ := Generated.signature) (ok (core.result.Result.Ok h : core.result.Result WorkHandle core.io.error.Error))).eval () q₃ = ok (ret, mid) := hrun3
    rw [Body.lift_eval] at hrun3'
    simp only [liftCore, bind_ok] at hrun3'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun3')
    exact .inr ⟨rfl, h, t_mx, rfl, rfl⟩

/-! ### 5. `SendTaskReplyOK`, `Checkers.start`, and `Checkers.run` prefix lemmas -/

/-- On a well-behaved host, a failed `.send .task` returns the exact task it was given. -/
def SendTaskReplyOK (q : Cursor Generated.signature) : Prop :=
  ∀ th task back t, ⟨.send .task, (th, task), .Err back, t⟩ ∈ q → back = task

theorem SendTaskReplyOK.of_suffix {q₁ q₂ : Cursor Generated.signature} (h : q₁ <:+ q₂)
    (hok : SendTaskReplyOK q₂) : SendTaskReplyOK q₁ := by
  intro th task back t hm
  obtain ⟨u, hu⟩ := h
  exact hok th task back t (hu ▸ List.mem_append_right u hm)

variable {b : BuildIdentity} {H : Host sessionABI}

/-- Every `.send .task` error reply in any activation's cursor returns the sent task (`SiteEffect`). -/
theorem Run.sendTaskReplyOK (hH : WellBehavedHost H) (r : Run b H) {j : Nat} (hj : j ≤ r.log.length)
    (owner : Activation r.p) : SendTaskReplyOK (cursorFor owner (r.log.take j)) := by
  intro th task back tk hmem
  obtain ⟨l, hl_mem, hdr⟩ := List.mem_filterMap.mp hmem
  obtain ⟨i, hi_take, rfl⟩ := List.getElem_of_mem hl_mem
  have hi_lt : i < r.log.length := by simp only [List.length_take] at hi_take; omega
  rw [List.getElem_take] at hdr
  have hstep := hH.refStep (r.step i hi_lt).cells
  generalize hli : r.log[i] = lab at hdr hstep
  obtain ⟨act, obs⟩ := lab
  cases obs <;> simp only [directReply, reduceCtorEq] at hdr
  case returnSite rep =>
    split at hdr
    · cases Option.some.inj hdr
      obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hstep
      rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
      obtain ⟨tls, -, sent, h', hsend, hmatch, -⟩ := heff
      cases sent with
      | ok => cases hmatch
      | error returned =>
        cases hmatch
        unfold WorkerHeap.send at hsend
        obtain ⟨ch, -, hsend⟩ := Option.bind_eq_some_iff.mp hsend
        obtain ⟨c, -, hsend⟩ := Option.bind_eq_some_iff.mp hsend
        obtain ⟨⟨rep, c'⟩, hcs, hsend⟩ := Option.bind_eq_some_iff.mp hsend
        obtain ⟨upd, -, hsend⟩ := Option.bind_eq_some_iff.mp hsend
        obtain ⟨hrep, -⟩ := Prod.mk.inj (Option.some.inj hsend)
        subst hrep
        unfold Channel.send at hcs
        split at hcs
        · simp [Option.bind_eq_some_iff] at hcs
        · simp [Option.bind_eq_some_iff] at hcs
          exact (Except.error.inj (Prod.mk.inj hcs.2).1).symm
    · cases hdr

/-- Helper unpacking one iteration of `Checkers.start_loop`. -/
private noncomputable def startLoopM : ∀ _ : Unit, parse.checkers.Checkers × parse.checkers.Task →
    MBody Generated.signature Unit (fun _ => parse.checkers.Checkers × parse.checkers.Task)
      (fun _ => parse.checkers.Task ⊕ Unit) (parse.checkers.Task ⊕ Unit) :=
  fun _ p =>
    (MBody.ofBody (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.pool p.1)).bind fun a =>
    (MBody.ofBody (Body.read (σ := Generated.signature) (.mutexLock .idle) a.idle)).bind fun a =>
    (MBody.lift (core.result.Result.unwrap_or_else
      (Kernel.std.sync.poison.PoisonError.into_inner.Insts.CoreOpsFunctionFnOnceTuplePoisonErrorT
        (std.sync.poison.mutex.MutexGuard (alloc.vec.Vec parse.checkers.Thread))) a ())).bind fun a =>
    (MBody.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut a)).bind fun a =>
    (MBody.lift (alloc.vec.Vec.pop alloc.alloc.Global a.1)).bind fun a_1 =>
    (MBody.ofBody (Body.read (σ := Generated.signature) (.mutexUnlock .idle) (a.2 a_1.2))).bind fun _ =>
    Option.casesOn a_1.1 (MBody.lift (ok (Sum.inl p.2))) fun val =>
      (MBody.ofBody (Body.read (σ := Generated.signature) (.send .task) (val, p.2))).bind fun a =>
      core.result.Result.casesOn a
        (fun _ => MBody.lift (ok (Sum.inr ())))
        (fun back => MBody.call () (p.1, back))

private theorem startLoopM_tailRec (p : parse.checkers.Checkers × parse.checkers.Task) :
    (startLoopM () p).TailRec := by
  unfold startLoopM
  refine .bind (MBody.noCall_ofBody _) fun _ =>
    .bind (MBody.noCall_ofBody _) fun _ =>
    .bind (MBody.noCall_ofBody _) fun _ =>
    .bind (MBody.noCall_ofBody _) fun _ =>
    .bind (MBody.noCall_ofBody _) fun a_1 =>
    .bind (MBody.noCall_ofBody _) fun _ => ?_
  cases a_1.1 with
  | none => exact .lift _
  | some val =>
    refine .bind (MBody.noCall_ofBody _) fun r => ?_
    cases r with
    | Ok _ => exact .lift _
    | Err _ => exact .call _

private theorem body_next_bind_inl_read {σ : Signature} {α β : Type} {b₁ : Body σ α} {b₂ : α → Body σ β}
    {f : b₁.Frame} {k : σ.Site} {a : σ.Arg k} {res : σ.Reply k → (b₁.bind b₂).Frame}
    (h : (b₁.bind b₂).next (.inl f) = .read k a res) : ∃ res', b₁.next f = .read k a res' := by
  change (b₁.next f).translate _ _ = .read k a res at h
  cases hn : b₁.next f <;> rw [hn] at h <;> cases h
  exact ⟨_, rfl⟩

private theorem body_next_bind_inr_read {σ : Signature} {α β : Type} {b₁ : Body σ α} {b₂ : α → Body σ β}
    {x : α} {f : (b₂ x).Frame} {k : σ.Site} {a : σ.Arg k} {res : σ.Reply k → (b₁.bind b₂).Frame}
    (h : (b₁.bind b₂).next (.inr ⟨x, f⟩) = .read k a res) : ∃ res', (b₂ x).next f = .read k a res' := by
  change ((b₂ x).next f).translate _ _ = .read k a res at h
  cases hn : (b₂ x).next f <;> rw [hn] at h <;> cases h
  exact ⟨_, rfl⟩

private theorem mbody_next_bind_inr_read {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β}
    {x : α} {f : (m₂ x).Frame} {k : σ.Site} {a : σ.Arg k} {res : σ.Reply k → (m₁.bind m₂).Frame}
    (h : (m₁.bind m₂).next (.inr ⟨x, f⟩) = .read k a res) : ∃ res', (m₂ x).next f = .read k a res' := by
  change ((m₂ x).next f).translate _ _ = .read k a res at h
  cases hn : (m₂ x).next f <;> rw [hn] at h <;> cases h
  exact ⟨_, rfl⟩

private theorem mbody_next_bind_inr_call {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β}
    {x : α} {f : (m₂ x).Frame} {j : I} {a : In j} {res : Out j → (m₁.bind m₂).Frame}
    (h : (m₁.bind m₂).next (.inr ⟨x, f⟩) = .call j a res) : ∃ res', (m₂ x).next f = .call j a res' := by
  change ((m₂ x).next f).translate _ _ = .call j a res at h
  cases hn : (m₂ x).next f <;> rw [hn] at h <;> cases h
  exact ⟨_, rfl⟩

private theorem mbody_next_bind_inr_done {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β}
    {x : α} {f : (m₂ x).Frame} {out : β}
    (h : (m₁.bind m₂).next (.inr ⟨x, f⟩) = .done out) : (m₂ x).next f = .done out := by
  change ((m₂ x).next f).translate _ _ = .done out at h
  cases hn : (m₂ x).next f <;> rw [hn] at h <;> cases h
  rfl

private theorem mbody_bind_inl_lift_ne {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    (v : Result α) (m₂ : α → MBody σ I In Out β) (f : Unit) :
    (∀ k a res, ((MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) v).bind m₂).next (.inl f) ≠ .read k a res) ∧
    (∀ j a res, ((MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) v).bind m₂).next (.inl f) ≠ .call j a res) ∧
    (∀ out, ((MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) v).bind m₂).next (.inl f) ≠ .done out) := by
  cases v using Result.cases with
  | ret x => exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | div => exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | vis e _ =>
    cases e
    exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩

private theorem body_bind_inl_lift_ne {σ : Signature} {α β : Type}
    (v : Result α) (b₂ : α → Body σ β) (f : Unit) :
    ∀ k a res, ((Body.lift (σ := σ) v).bind b₂).next (.inl f) ≠ .read k a res := by
  cases v using Result.cases with
  | ret x => intro _ _ _ h; cases h
  | div => intro _ _ _ h; cases h
  | vis e _ => cases e; intro _ _ _ h; cases h

private theorem mbody_bind_inl_read_ne {σ : Signature} {I : Type} {In Out : I → Type} {k : σ.Site}
    (k' : σ.Site) (hne : k ≠ k') (a : σ.Arg k) {β : Type} (m₂ : σ.Reply k → MBody σ I In Out β) (f : Option (σ.Reply k)) :
    (∀ a' res, ((MBody.ofBody (I := I) (In := In) (Out := Out) (Body.read k a)).bind m₂).next (.inl f) ≠ .read k' a' res) ∧
    (∀ j x res, ((MBody.ofBody (I := I) (In := In) (Out := Out) (Body.read k a)).bind m₂).next (.inl f) ≠ .call j x res) ∧
    (∀ out, ((MBody.ofBody (I := I) (In := In) (Out := Out) (Body.read k a)).bind m₂).next (.inl f) ≠ .done out) := by
  cases f with
  | none =>
    refine ⟨fun _ _ h => ?_, fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
    cases h
    exact hne rfl
  | some _ => exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩

private theorem mbody_bind_inl_read_same {σ : Signature} {I : Type} {In Out : I → Type} {k : σ.Site}
    (a : σ.Arg k) {β : Type} (m₂ : σ.Reply k → MBody σ I In Out β) (f : Option (σ.Reply k)) :
    (∀ a' res, ((MBody.ofBody (I := I) (In := In) (Out := Out) (Body.read k a)).bind m₂).next (.inl f) = .read k a' res → a' = a) ∧
    (∀ j x res, ((MBody.ofBody (I := I) (In := In) (Out := Out) (Body.read k a)).bind m₂).next (.inl f) ≠ .call j x res) ∧
    (∀ out, ((MBody.ofBody (I := I) (In := In) (Out := Out) (Body.read k a)).bind m₂).next (.inl f) ≠ .done out) := by
  cases f with
  | none => exact ⟨fun _ _ h => (by cases h; rfl), fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | some _ => exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩

private theorem startLoopM_iter {p : parse.checkers.Checkers × parse.checkers.Task} {q mid : Cursor Generated.signature}
    (hok : SendTaskReplyOK q) {mf : (startLoopM () p).Frame} (hms : MSteps (startLoopM () p) (startLoopM () p).entry q mf mid) :
    (∀ th task' res, (startLoopM () p).next mf = .read (.send .task) (th, task') res → task' = p.2) ∧
    (∀ x' res, (startLoopM () p).next mf = .call () x' res → x'.2 = p.2) ∧
    (∀ out, (startLoopM () p).next mf = .done out → ∀ task', out = .inl task' → task' = p.2) := by
  unfold startLoopM at hms ⊢
  rcases MSteps.of_bind hms with ⟨f1, rfl, h1⟩ | ⟨_, _, q1, f2, rfl, hs1, _, h2⟩
  · refine ⟨fun th task' res hr => ?_, fun x' res hc => ?_, fun out hd => ?_⟩
    · simp only [MBody.bind, MBody.ofBody] at hr
      cases hn : (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.pool p.1).next f1 <;>
        rw [hn] at hr <;> simp [Next.toMNext, MNext.translate] at hr
      obtain ⟨rfl, -⟩ := hr
      exact absurd rfl ((MSteps.of_ofBody h1).readsWithin (checkersPool_noSendTask p.1) hn)
    · simp only [MBody.bind, MBody.ofBody] at hc
      cases hn : (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.pool p.1).next f1 <;>
        rw [hn] at hc <;> simp [Next.toMNext, MNext.translate] at hc
    · simp only [MBody.bind, MBody.ofBody] at hd
      cases hn : (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.pool p.1).next f1 <;>
        rw [hn] at hd <;> simp [Next.toMNext, MNext.translate] at hd
  rcases MSteps.of_bind h2 with ⟨f1, rfl, _⟩ | ⟨_, _, q2, f3, rfl, hs2, _, h3⟩
  · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
    · obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      exact absurd h ((mbody_bind_inl_read_ne (σ := Generated.signature) (Generated.Site.send .task) (fun h => by cases h) _ _ f1).1 _ _)
    · obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      exact absurd h ((mbody_bind_inl_read_ne (σ := Generated.signature) (Generated.Site.send .task) (fun h => by cases h) _ _ f1).2.1 _ _ _)
    · have h := mbody_next_bind_inr_done h
      exact absurd h ((mbody_bind_inl_read_ne (σ := Generated.signature) (Generated.Site.send .task) (fun h => by cases h) _ _ f1).2.2 _)
  rcases MSteps.of_bind h3 with ⟨f1, rfl, _⟩ | ⟨_, _, q3, f4, rfl, hs3, _, h4⟩
  · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
    · obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      exact absurd h ((mbody_bind_inl_lift_ne _ _ f1).1 _ _ _)
    · obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      exact absurd h ((mbody_bind_inl_lift_ne _ _ f1).2.1 _ _ _)
    · have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      exact absurd h ((mbody_bind_inl_lift_ne _ _ f1).2.2 _)
  rcases MSteps.of_bind h4 with ⟨f1, rfl, _⟩ | ⟨_, _, q4, f5, rfl, hs4, _, h5⟩
  · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
    · obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      exact absurd h ((mbody_bind_inl_lift_ne _ _ f1).1 _ _ _)
    · obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      exact absurd h ((mbody_bind_inl_lift_ne _ _ f1).2.1 _ _ _)
    · have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      exact absurd h ((mbody_bind_inl_lift_ne _ _ f1).2.2 _)
  rcases MSteps.of_bind h5 with ⟨f1, rfl, _⟩ | ⟨⟨opt, vec⟩, _, q5, f6, rfl, hs5, _, h6⟩
  · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
    · obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      exact absurd h ((mbody_bind_inl_lift_ne _ _ f1).1 _ _ _)
    · obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      exact absurd h ((mbody_bind_inl_lift_ne _ _ f1).2.1 _ _ _)
    · have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      exact absurd h ((mbody_bind_inl_lift_ne _ _ f1).2.2 _)
  rcases MSteps.of_bind h6 with ⟨f1, rfl, _⟩ | ⟨_, _, q6, f7, rfl, hs6, _, h7⟩
  · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
    · obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      exact absurd h ((mbody_bind_inl_read_ne (σ := Generated.signature) (Generated.Site.send .task) (fun h => by cases h) _ _ f1).1 _ _)
    · obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      exact absurd h ((mbody_bind_inl_read_ne (σ := Generated.signature) (Generated.Site.send .task) (fun h => by cases h) _ _ f1).2.1 _ _ _)
    · have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      exact absurd h ((mbody_bind_inl_read_ne (σ := Generated.signature) (Generated.Site.send .task) (fun h => by cases h) _ _ f1).2.2 _)
  have hq6_suf : q6 <:+ q :=
    hs6.suffix.trans (hs5.suffix.trans (hs4.suffix.trans (hs3.suffix.trans (hs2.suffix.trans hs1.suffix))))
  dsimp only at f7 h7 ⊢
  cases opt with
  | none =>
    obtain ⟨rfl, _⟩ := MSteps.of_lift h7
    refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun out h task' hta => ?_⟩
    · obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
      cases h
    · obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
      cases h
    · have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      have h := mbody_next_bind_inr_done h
      cases h; cases hta; rfl
  | some val =>
    rcases MSteps.of_bind h7 with ⟨f1, rfl, _⟩ | ⟨ans, f1', q7, f8, rfl, hs_send, hd_send, h8⟩
    · refine ⟨fun th task' res h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
      · obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
        obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
        obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
        obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
        obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
        obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
        exact congrArg Prod.snd ((mbody_bind_inl_read_same _ _ f1).1 _ _ h)
      · obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
        obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
        obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
        obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
        obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
        obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
        exact absurd h ((mbody_bind_inl_read_same _ _ f1).2.1 _ _ _)
      · have h := mbody_next_bind_inr_done h
        have h := mbody_next_bind_inr_done h
        have h := mbody_next_bind_inr_done h
        have h := mbody_next_bind_inr_done h
        have h := mbody_next_bind_inr_done h
        have h := mbody_next_bind_inr_done h
        exact absurd h ((mbody_bind_inl_read_same _ _ f1).2.2 _)
    · rcases StepsTo.of_read (MSteps.of_ofBody hs_send) with ⟨rfl, _⟩ | ⟨v, tk, rfl, hq6⟩
      · cases hd_send
      · cases hd_send
        cases ans with
        | Ok u =>
          obtain ⟨rfl, _⟩ := MSteps.of_lift h8
          refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun out h task' hta => ?_⟩
          · obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            cases h
          · obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            cases h
          · have h := mbody_next_bind_inr_done h
            have h := mbody_next_bind_inr_done h
            have h := mbody_next_bind_inr_done h
            have h := mbody_next_bind_inr_done h
            have h := mbody_next_bind_inr_done h
            have h := mbody_next_bind_inr_done h
            have h := mbody_next_bind_inr_done h
            cases h; cases hta
        | Err back =>
          obtain ⟨rfl, _⟩ := MSteps.of_call h8
          refine ⟨fun _ _ _ h => ?_, fun x' res h => ?_, fun _ h => ?_⟩
          · obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_read h
            cases h
          · obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            obtain ⟨_, h⟩ := mbody_next_bind_inr_call h
            cases h
            exact hok val p.2 back tk (by obtain ⟨u, hu⟩ := hq6_suf; rw [← hu, hq6]; exact List.mem_append_right u List.mem_cons_self)
          · have h := mbody_next_bind_inr_done h
            have h := mbody_next_bind_inr_done h
            have h := mbody_next_bind_inr_done h
            have h := mbody_next_bind_inr_done h
            have h := mbody_next_bind_inr_done h
            have h := mbody_next_bind_inr_done h
            have h := mbody_next_bind_inr_done h
            cases h

theorem checkersStartLoop_stepsTo {c : parse.checkers.Checkers} {task : parse.checkers.Task}
    {q mid : Cursor Generated.signature} (hok : SendTaskReplyOK q)
    {fr : (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start_loop c task).Frame}
    (h : StepsTo (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start_loop c task).step
      (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start_loop c task).entry q fr mid) :
    (∀ th task' res, (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start_loop c task).next fr =
      .read (.send .task) (th, task') res → task' = task) ∧
    (∀ task', (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start_loop c task).next fr =
      .done (.inl task') → task' = task) := by
  have hmut := StepsTo.of_mutual_tail (M := startLoopM) startLoopM_tailRec
    (fun p qc => p.2 = task ∧ SendTaskReplyOK qc)
    (fun out => ∀ task', out = .inl task' → task' = task)
    (fun p qc mf q' x' res ⟨ht, hokc⟩ hms hc =>
      ⟨((startLoopM_iter hokc hms).2.1 x' res hc).trans ht, hokc.of_suffix hms.suffix⟩)
    (fun p qc mf q' v ⟨ht, hokc⟩ hms hd task' hv =>
      ((startLoopM_iter hokc hms).2.2 v hd task' hv).trans ht)
    ⟨rfl, hok⟩ h
  obtain ⟨_, hcases⟩ := hmut
  obtain ⟨cur, arg, frame, cont⟩ := fr
  cases cur
  refine ⟨fun th task' res hr => ?_, fun task' hd => ?_⟩
  · rcases hcases with ⟨qc, _, ⟨ht, hokc⟩, hms⟩ | ⟨v, hdv, _⟩
    · change (Body.mutual startLoopM () (c, task)).next ⟨(), arg, frame, cont⟩ = _ at hr
      dsimp only [Body.mutual] at hr
      cases hn : (startLoopM () arg).next frame with
      | read k a r =>
        rw [hn] at hr
        cases hr
        exact ((startLoopM_iter hokc hms).1 th task' r hn).trans ht
      | done v =>
        rw [hn] at hr
        cases cont <;> simp at hr
      | _ => rw [hn] at hr; cases hr
    · change (Body.mutual startLoopM () (c, task)).next ⟨(), arg, frame, cont⟩ = _ at hr
      dsimp only [Body.mutual] at hr
      rw [hdv] at hr
      cases cont <;> simp at hr
  · change (Body.mutual startLoopM () (c, task)).next ⟨(), arg, frame, cont⟩ = _ at hd
    dsimp only [Body.mutual] at hd
    cases hn : (startLoopM () arg).next frame with
    | done v =>
      rw [hn] at hd
      cases cont with
      | nil =>
        cases hd
        rcases hcases with ⟨qc, _, ⟨ht, hokc⟩, hms⟩ | ⟨w, hdw, hwo⟩
        · exact ((startLoopM_iter hokc hms).2.2 _ hn task' rfl).trans ht
        · rw [hn] at hdw; cases hdw; exact hwo task' rfl
      | cons _ _ => cases hd
    | _ => rw [hn] at hd; cases hd

theorem checkersStartLoop_eval_inl {c : parse.checkers.Checkers} {task : parse.checkers.Task}
    {q mid : Cursor Generated.signature} (hok : SendTaskReplyOK q) {task' : parse.checkers.Task}
    (hev : (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start_loop c task).eval
      (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start_loop c task).entry q =
      ok (.inl task', mid)) :
    task' = task := by
  obtain ⟨g, hst, hdn⟩ := Body.eval_to_stepsTo _ _ q mid _ hev
  exact (checkersStartLoop_stepsTo hok hst).2 task' hdn

theorem checkersStart_stepsTo_sendTask {c : parse.checkers.Checkers} {task : parse.checkers.Task}
    {q mid : Cursor Generated.signature} (hok : SendTaskReplyOK q)
    {fr : (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start c task).Frame}
    (h : StepsTo (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start c task).step
      (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start c task).entry q fr mid)
    {th task' res}
    (hr : (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start c task).next fr =
      .read (.send .task) (th, task') res) :
    task' = task := by
  unfold Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start at h hr
  rcases StepsTo.of_bind h with ⟨bf, rfl, h1⟩ | ⟨s, q1, gf, rfl, hev1, h2⟩
  · obtain ⟨_, hn⟩ := body_next_bind_inl_read hr
    exact (checkersStartLoop_stepsTo hok h1).1 th task' _ hn
  · cases s with
    | inr u =>
      obtain ⟨rfl, _⟩ := StepsTo.of_lift h2
      simp [Body.bind, Body.lift, Next.translate] at hr
    | inl task0 =>
      have ht0 : task0 = task := checkersStartLoop_eval_inl hok hev1
      subst ht0
      rcases StepsTo.of_bind h2 with ⟨bf, rfl, _⟩ | ⟨ch, q2, gf2, rfl, _, h3⟩
      · cases bf <;> simp [Body.bind, Body.read, Next.translate] at hr
        cases hr
      rcases StepsTo.of_bind h3 with ⟨bf, rfl, _⟩ | ⟨_, q3, gf3, rfl, _, h4⟩
      · cases bf <;> simp [Body.bind, Body.read, Next.translate] at hr
        cases hr; rfl
      rcases StepsTo.of_bind h4 with ⟨bf, rfl, _⟩ | ⟨c2, q4, gf4, rfl, _, h5⟩
      · obtain ⟨_, hr⟩ := body_next_bind_inr_read hr
        obtain ⟨_, hr⟩ := body_next_bind_inr_read hr
        obtain ⟨_, hr⟩ := body_next_bind_inr_read hr
        exact absurd hr (body_bind_inl_lift_ne _ _ bf _ _ _)
      · obtain ⟨_, hr⟩ := body_next_bind_inr_read hr
        obtain ⟨_, hr⟩ := body_next_bind_inr_read hr
        obtain ⟨_, hr⟩ := body_next_bind_inr_read hr
        obtain ⟨_, hr⟩ := body_next_bind_inr_read hr
        exact absurd rfl (h5.readsWithin (checkersSpawn_noSendTask c2 _) hr)

/-- Any `.send .task` read inside `Twin.fineOp .checkersRun (c, work)` sends `.Check work tx` where `(tx, rx)` was
returned by its initial `.channelNew .result ()` read. -/
theorem checkersRun_stepsTo_sendTask {c : parse.checkers.Checkers} {work : parse.Work}
    {q mid : Cursor Generated.signature} (hok : SendTaskReplyOK q)
    {fr : (Twin.fineOp .checkersRun (c, work)).Frame}
    (h : StepsTo (Twin.fineOp .checkersRun (c, work)).step (Twin.fineOp .checkersRun (c, work)).entry q fr mid)
    {th task' res}
    (hr : (Twin.fineOp .checkersRun (c, work)).next fr = .read (.send .task) (th, task') res) :
    ∃ tx rx t_ch q₁, q = ⟨.channelNew .result, (), (tx, rx), t_ch⟩ :: q₁ ∧ task' = .Check work tx := by
  change StepsTo (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.run c work).step _ q fr mid at h
  change (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.run c work).next fr = _ at hr
  unfold Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.run at h hr
  rcases StepsTo.of_bind h with ⟨bf, rfl, _⟩ | ⟨⟨tx, rx⟩, q1, gf, rfl, hev1, h2⟩
  · cases bf <;> simp [Body.bind, Body.read, Next.translate] at hr
    cases hr
  obtain ⟨t_ch, rfl⟩ := gread_ok hev1
  have hok1 : SendTaskReplyOK q1 := hok.of_suffix ⟨[_], rfl⟩
  rcases StepsTo.of_bind h2 with ⟨bf, rfl, hst⟩ | ⟨startRes, q2, gf2, rfl, _, h3⟩
  · simp only [Body.bind] at hr
    cases hn : (Leap.Host.Generated.Body.Kernel.parse.checkers.Checkers.start c (.Check work tx)).next bf <;>
      rw [hn] at hr <;> simp [Next.translate] at hr
    cases hr
    exact ⟨tx, rx, t_ch, q1, rfl, checkersStart_stepsTo_sendTask hok1 hst hn⟩
  · cases startRes with
    | Err e =>
      obtain ⟨rfl, _⟩ := StepsTo.of_lift h3
      simp [Body.bind, Body.lift, Next.translate] at hr
    | Ok u =>
      cases u
      rcases StepsTo.of_bind h3 with ⟨bf, rfl, _⟩ | ⟨_, q3, gf3, rfl, _, h4⟩
      · cases bf <;> simp [Body.bind, Body.read, Next.translate] at hr
        cases hr
      · obtain ⟨rfl, _⟩ := StepsTo.of_lift h4
        simp [Body.bind, Body.lift, Next.translate] at hr

/-! ### 6. Worker thread (`deliver` and `serve_loop`) prefix lemmas -/

theorem deliver_stepsTo_sendResult {task : parse.checkers.Task} {c : parse.checkers.Checkers}
    {th : parse.checkers.Thread} {q mid : Cursor Generated.signature}
    {fr : (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).Frame}
    (h : StepsTo (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).step
      (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).entry q fr mid)
    {tx res resFn}
    (hr : (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).next fr =
      .read (.send .result) (tx, res) resFn) :
    tx = task.2 ∧ ∃ (reusable : Bool) (pre_work v : Cursor Generated.signature),
      q = pre_work ++ v ++ mid ∧
      (Leap.Host.Generated.Body.Kernel.parse.Work.run task.1).eval
        (Leap.Host.Generated.Body.Kernel.parse.Work.run task.1).entry pre_work = ok ((res, reusable), []) := by
  unfold Leap.Host.Generated.Body.Kernel.parse.checkers.deliver at h hr
  rcases StepsTo.of_bind h with ⟨bf, rfl, h1⟩ | ⟨⟨res0, reusable⟩, q1, gf1, rfl, hev_work, h2⟩
  · obtain ⟨_, hn⟩ := body_next_bind_inl_read hr
    exact absurd rfl (h1.readsWithin (workRun_noSendResult task.1) hn)
  obtain ⟨pre_work, hq_split, hpre_eval⟩ := Body.eval_truncate _ hev_work
  rcases StepsTo.of_bind h2 with ⟨bf, rfl, hpool⟩ | ⟨pool, q2, gf2, rfl, hev_pool, h3⟩
  · obtain ⟨_, hr1⟩ := body_next_bind_inr_read hr
    obtain ⟨_, hn⟩ := body_next_bind_inl_read hr1
    exact absurd rfl (hpool.readsWithin (checkersPool_noSendResult c) hn)
  obtain ⟨v_pool, hq1_split⟩ := Body.eval_suffix _ _ _ _ _ hev_pool
  obtain ⟨_, hr1⟩ := body_next_bind_inr_read hr
  obtain ⟨_, hr2⟩ := body_next_bind_inr_read hr1
  unfold Leap.Host.Generated.Body.Kernel.parse.checkers.send.i462282238.LeapRefinement.Host.Generated.Bodies.L039_0 at h3 hr2
  cases reusable with
  | true =>
    dsimp only [↓reduceDIte] at h3 hr2
    rcases StepsTo.of_bind h3 with ⟨bf, rfl, hidle⟩ | ⟨_, q3, gf3, rfl, hev_idle, h4⟩
    · obtain ⟨_, hn⟩ := body_next_bind_inl_read hr2
      exact absurd rfl (hidle.readsWithin (poolIdle_noSendResult pool th) hn)
    obtain ⟨v_idle, hq2_split⟩ := Body.eval_suffix _ _ _ _ _ hev_idle
    obtain ⟨_, hr3⟩ := body_next_bind_inr_read hr2
    rcases StepsTo.of_bind h4 with ⟨bf, rfl, hs_send⟩ | ⟨_, q4, gf4, rfl, _, h5⟩
    · rcases StepsTo.of_read hs_send with ⟨rfl, hq3_mid⟩ | ⟨_, _, rfl, _⟩
      · simp [Body.bind, Body.read, Next.translate] at hr3
        obtain ⟨rfl, rfl⟩ := hr3
        refine ⟨rfl, true, pre_work, v_pool ++ v_idle, ?_, hpre_eval⟩
        simp [hq_split, ← hq1_split, ← hq2_split, hq3_mid, List.append_assoc]
      · simp [Body.bind, Body.read, Next.translate] at hr3
    · obtain ⟨rfl, _⟩ := StepsTo.of_lift h5
      simp [Body.bind, Body.lift, Next.translate] at hr3
  | false =>
    dsimp only [Bool.false_eq_true, ↓reduceDIte] at h3 hr2
    rcases StepsTo.of_bind h3 with ⟨bf, rfl, hs_send⟩ | ⟨_, q4, gf4, rfl, _, h5⟩
    · rcases StepsTo.of_read hs_send with ⟨rfl, hq2_mid⟩ | ⟨_, _, rfl, _⟩
      · simp [Body.bind, Body.read, Next.translate] at hr2
        obtain ⟨rfl, rfl⟩ := hr2
        refine ⟨rfl, false, pre_work, v_pool, ?_, hpre_eval⟩
        rw [hq_split, ← hq1_split, hq2_mid, List.append_assoc]
      · simp [Body.bind, Body.read, Next.translate] at hr2
    · obtain ⟨rfl, _⟩ := StepsTo.of_lift h5
      simp [Body.bind, Body.lift, Next.translate] at hr2

private noncomputable def serveLoopM : ∀ _ : Unit,
    std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread →
    MBody Generated.signature Unit
      (fun _ => std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread)
      (fun _ => Unit) Unit :=
  fun _ p =>
    (MBody.ofBody (Body.read (σ := Generated.signature) (.recv .task) p.1)).bind fun a =>
    ((core.result.Result.casesOn a
      (fun a =>
        (MBody.ofBody (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver a p.2.1 p.2.2)).bind fun a =>
        MBody.lift (if a = true then ok (Sum.inr (p.1, p.2.1, p.2.2)) else ok (Sum.inl ())))
      (fun _ => MBody.lift (ok (Sum.inl ()))) :
      MBody Generated.signature Unit
        (fun _ => std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread)
        (fun _ => Unit)
        (Unit ⊕ (std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread)))).bind fun a =>
    Sum.casesOn a (fun _ => MBody.lift (ok ())) (fun val => MBody.call () (val.1, val.2.1, val.2.2))

private theorem serveLoopM_tailRec
    (p : std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread) :
    (serveLoopM () p).TailRec := by
  unfold serveLoopM
  refine .bind (MBody.noCall_ofBody _) fun ra => .bind ?_ fun s => ?_
  · cases ra with
    | Err _ => exact MBody.noCall_ofBody _
    | Ok _ => exact MBody.noCall_bind (MBody.noCall_ofBody _) fun _ => MBody.noCall_ofBody _
  · cases s with
    | inl _ => exact .lift _
    | inr _ => exact .call _

/-- Any `.send .result (tx, res)` read inside `threadEntryCode start` was preceded by a `.recv .task` returning
`.Ok (.Check work tx)` in `q` and a returning evaluation of `Work.run work` on a contiguous slice `pre_work` of `q`. -/
theorem serveLoop_stepsTo_sendResult {start : ThreadStart} {q mid : Cursor Generated.signature}
    {fr : (threadEntryCode (A := sessionABI) start).body.Frame}
    (h : StepsTo (threadEntryCode (A := sessionABI) start).body.step
      (threadEntryCode (A := sessionABI) start).body.entry q fr mid)
    {tx res resFn}
    (hr : (threadEntryCode (A := sessionABI) start).body.next fr = .read (.send .result) (tx, res) resFn) :
    ∃ (queue : std.sync.mpsc.Receiver parse.checkers.Task) (work : parse.Work) (t_rv : Nat)
      (reusable : Bool) (u pre_work v : Cursor Generated.signature),
      ⟨.recv .task, queue, .Ok (.Check work tx), t_rv⟩ ∈ q ∧
      q = u ++ pre_work ++ v ++ mid ∧
      (Leap.Host.Generated.Body.Kernel.parse.Work.run work).eval
        (Leap.Host.Generated.Body.Kernel.parse.Work.run work).entry pre_work = ok ((res, reusable), []) := by
  have hmut := StepsTo.of_mutual_tail (M := serveLoopM) serveLoopM_tailRec
    (fun _ _ => True) (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) trivial h
  obtain ⟨_, hcases⟩ := hmut
  obtain ⟨cur, arg, frame, cont⟩ := fr
  cases cur
  rcases hcases with ⟨qc, hqc_suf, _, hms⟩ | ⟨v, hdv, _⟩
  · change (Body.mutual serveLoopM () (start.1.1, start.2, start.1.2)).next ⟨(), arg, frame, cont⟩ = _ at hr
    dsimp only [Body.mutual] at hr
    cases hn : (serveLoopM () arg).next frame with
    | read k a r =>
      rw [hn] at hr
      cases hr
      unfold serveLoopM at hms hn
      dsimp only at hms
      rcases MSteps.of_bind hms with ⟨f1, rfl, _⟩ | ⟨ra, f1', q1, f2, rfl, hs_rv, hd_rv, h2⟩
      · cases f1 <;> simp [MBody.bind, MBody.ofBody, Body.read, Next.toMNext, MNext.translate] at hn
        cases hn
      rcases StepsTo.of_read (MSteps.of_ofBody hs_rv) with ⟨rfl, _⟩ | ⟨v_rv, t_rv, rfl, hqc_eq⟩
      · simp [MBody.ofBody, Body.read, Next.toMNext] at hd_rv
      simp [MBody.ofBody, Body.read, Next.toMNext] at hd_rv
      subst hd_rv
      rcases MSteps.of_bind h2 with ⟨f2', rfl, h2'⟩ | ⟨s, _, q2, f3, rfl, _, _, h3⟩
      · cases v_rv with
        | Err e =>
          obtain ⟨rfl, _⟩ := MSteps.of_lift h2'
          simp [MBody.bind, MBody.lift, MBody.ofBody, Body.lift, Next.toMNext, MNext.translate] at hn
        | Ok task =>
          rcases MSteps.of_bind h2' with ⟨bf, rfl, hdel⟩ | ⟨b_del, _, q_del, f_del, rfl, _, _, h_del⟩
          · simp only [MBody.bind, MBody.ofBody] at hn
            cases hdn : (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task arg.2.1 arg.2.2).next bf <;>
              rw [hdn] at hn <;> simp [Next.toMNext, MNext.translate] at hn
            cases hn
            obtain ⟨htx, reusable, pre_work, v_suf, hq1_split, hpre_eval⟩ :=
              deliver_stepsTo_sendResult (MSteps.of_ofBody hdel) hdn
            obtain ⟨work, tx0⟩ := task
            dsimp only at htx hpre_eval
            subst htx
            obtain ⟨u0, hu0⟩ := hqc_suf
            refine ⟨arg.1, work, t_rv, reusable, u0 ++ [⟨.recv .task, arg.1, .Ok (.Check work tx), t_rv⟩],
              pre_work, v_suf, ?_, ?_, hpre_eval⟩
            · rw [← hu0, hqc_eq]
              exact List.mem_append_right u0 List.mem_cons_self
            · rw [← hu0, hqc_eq, hq1_split]
              simp [List.append_assoc]
          · obtain ⟨rfl, _⟩ := MSteps.of_lift h_del
            cases b_del <;> simp [MBody.bind, MBody.lift, MBody.ofBody, Body.lift, Next.toMNext, MNext.translate] at hn
      · cases s with
        | inl u =>
          obtain ⟨rfl, _⟩ := MSteps.of_lift h3
          simp [MBody.bind, MBody.lift, MBody.ofBody, Body.lift, Next.toMNext, MNext.translate] at hn
        | inr val =>
          obtain ⟨rfl, _⟩ := MSteps.of_call h3
          simp [MBody.bind, MBody.call, MNext.translate] at hn
    | done v =>
      rw [hn] at hr
      cases cont <;> simp at hr
    | _ => rw [hn] at hr; cases hr
  · change (Body.mutual serveLoopM () (start.1.1, start.2, start.1.2)).next ⟨(), arg, frame, cont⟩ = _ at hr
    dsimp only [Body.mutual] at hr
    rw [hdv] at hr
    cases cont <;> simp at hr

/-! ### 7. Log-position cursor splitting, ABI entry uniqueness, and end-to-end pool `ReplyOK` -/

/-- Splitting the first reply of a cursor suffix `rep :: rest` at its exact log position `p`: all labels in
`[p_cur, p)` emit no direct reply for `owner`, so `cursorFor owner (log.take p) = cursorFor owner (log.take p_cur)`,
and advancing to `p + 1` consumes `rep`. -/
theorem cursorFor_split_head {A : ABI} {p : Nat} (owner : Activation p) (log : List (Label A p)) :
    ∀ {j p_cur : Nat} {rep : ReplyAt Generated.signature} {rest : Cursor Generated.signature},
      p_cur ≤ j → (hj : j ≤ log.length) →
      cursorFor owner (log.take j) = cursorFor owner (log.take p_cur) ++ (rep :: rest) →
      ∃ (pos : Nat) (_ : p_cur ≤ pos) (hlt : pos < j),
        log[pos]'(Nat.lt_of_lt_of_le hlt hj) = ⟨owner, .returnSite rep⟩ ∧
        cursorFor owner (log.take pos) = cursorFor owner (log.take p_cur) ∧
        cursorFor owner (log.take j) = cursorFor owner (log.take (pos + 1)) ++ rest := by
  intro j p_cur rep rest hpj hj hEq
  have hsplit : log.take j = log.take p_cur ++ (log.take j).drop p_cur := by
    calc log.take j = (log.take j).take p_cur ++ (log.take j).drop p_cur := (List.take_append_drop p_cur _).symm
      _ = log.take p_cur ++ (log.take j).drop p_cur := by rw [List.take_take, Nat.min_eq_left hpj]
  have hdrop : cursorFor owner ((log.take j).drop p_cur) = rep :: rest := by
    have h1 := hEq
    rw [hsplit] at h1
    unfold cursorFor at h1 ⊢
    rw [List.filterMap_append] at h1
    exact List.append_cancel_left h1
  have aux : ∀ (k : Nat), k ≤ j - p_cur →
      cursorFor owner ((log.take j).drop (j - k)) = rep :: rest →
      ∃ (pos : Nat) (_ : j - k ≤ pos) (hlt : pos < j),
        log[pos]'(Nat.lt_of_lt_of_le hlt hj) = ⟨owner, .returnSite rep⟩ ∧
        cursorFor owner (log.take pos) = cursorFor owner (log.take (j - k)) ∧
        cursorFor owner (log.take j) = cursorFor owner (log.take (pos + 1)) ++ rest := by
    intro k
    induction k with
    | zero =>
      intro _ h
      have hnil : (log.take j).drop (j - 0) = [] := List.drop_eq_nil_of_le (by simp)
      rw [hnil] at h
      cases h
    | succ k ih =>
      intro hk h
      have hlt : j - (k + 1) < (log.take j).length := by simp; omega
      have hcons : (log.take j).drop (j - (k + 1)) =
          log[j - (k + 1)]'(by omega) :: (log.take j).drop (j - k) := by
        rw [List.drop_eq_getElem_cons hlt, List.getElem_take]
        congr 2; omega
      rw [hcons] at h
      unfold cursorFor at h
      rw [List.filterMap_cons] at h
      cases hdr : directReply owner (log[j - (k + 1)]'(by omega)) with
      | none =>
        rw [hdr] at h
        obtain ⟨pos, h1, h2, hlog, hcur, hrem⟩ := ih (by omega) h
        have hstep_take : cursorFor owner (log.take (j - k)) = cursorFor owner (log.take (j - (k + 1))) := by
          have : j - k = (j - (k + 1)) + 1 := by omega
          rw [this, List.take_succ_eq_append_getElem (by omega)]
          unfold cursorFor
          rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hdr, List.append_nil]
        exact ⟨pos, by omega, h2, hlog, hcur.trans hstep_take, hrem⟩
      | some r =>
        rw [hdr] at h
        obtain ⟨rfl, hrest⟩ := List.cons.inj h
        have hlog : log[j - (k + 1)]'(by omega) = ⟨owner, .returnSite r⟩ := by
          generalize hlb : log[j - (k + 1)]'(by omega) = lab at hdr
          obtain ⟨act, obs⟩ := lab
          cases obs <;> simp only [directReply, reduceCtorEq] at hdr
          case returnSite rep' =>
            split at hdr
            · rename_i hact; cases Option.some.inj hdr; subst hact; rfl
            · cases hdr
        refine ⟨j - (k + 1), Nat.le_refl _, by omega, hlog, rfl, ?_⟩
        have hsp2 : log.take j = log.take (j - (k + 1) + 1) ++ (log.take j).drop (j - k) := by
          rw [show j - (k + 1) + 1 = j - k by omega]
          calc log.take j = (log.take j).take (j - k) ++ (log.take j).drop (j - k) :=
                (List.take_append_drop (j - k) _).symm
            _ = log.take (j - k) ++ (log.take j).drop (j - k) := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [hsp2]
        unfold cursorFor
        rw [List.filterMap_append, hrest]
  obtain ⟨pos, h1, h2, hlog, hcur, hrem⟩ := aux (j - p_cur) (Nat.le_refl _) (by simpa [show j - (j - p_cur) = p_cur by omega] using hdrop)
  rw [show j - (j - p_cur) = p_cur by omega] at h1 hcur
  exact ⟨pos, h1, h2, hlog, hcur, hrem⟩

/-- Advancing `p_cur` across an arbitrary prefix `pre` of a cursor suffix `pre ++ mid`. -/
theorem cursorFor_advance {A : ABI} {p : Nat} (owner : Activation p) (log : List (Label A p)) :
    ∀ (pre : Cursor Generated.signature) {j p_cur : Nat} {mid : Cursor Generated.signature},
      p_cur ≤ j → j ≤ log.length →
      cursorFor owner (log.take j) = cursorFor owner (log.take p_cur) ++ (pre ++ mid) →
      ∃ p_next, p_cur ≤ p_next ∧ p_next ≤ j ∧
        cursorFor owner (log.take p_next) = cursorFor owner (log.take p_cur) ++ pre ∧
        cursorFor owner (log.take j) = cursorFor owner (log.take p_next) ++ mid := by
  intro pre
  induction pre with
  | nil =>
    intro j p_cur mid hpj hj hEq
    exact ⟨p_cur, Nat.le_refl _, hpj, by simp, hEq⟩
  | cons rep pre ih =>
    intro j p_cur mid hpj hj hEq
    obtain ⟨pos, h1, h2, hlog, hcur, hrem⟩ := cursorFor_split_head owner log hpj hj hEq
    obtain ⟨p_next, hn1, hn2, hncur, hnrem⟩ := ih (by omega) hj hrem
    refine ⟨p_next, by omega, hn2, ?_, hnrem⟩
    rw [hncur, List.take_succ_eq_append_getElem (by omega)]
    unfold cursorFor at hcur ⊢
    rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hlog]
    simp only [directReply, ↓reduceIte, hcur, List.append_assoc, List.cons_append, List.nil_append]

theorem bracketStep_abi_mem {A : ABI} {code : CodeTable A} {p : Nat} {act : Activation p}
    {n next : Nat} {stack after : List (Saved code p)} {op : Option (Bracket A p)}
    (step : BracketStep code act n stack op next after)
    {owner : Activation p} {anc : Option (Activation p)} {c : A.Call} {a : A.Args c}
    {f : CursorState (code (.abi c a)).body.Frame} {u : Bool} {drops : List DropItem}
    (hmem : ⟨owner, anc, .abi c a, f, u, drops⟩ ∈ after) :
    (owner = act ∧ op = some (.enter c a)) ∨
    ∃ anc' f' u' drops', ⟨owner, anc', .abi c a, f', u', drops'⟩ ∈ stack := by
  cases step with
  | other | pushScope | onceLockInit _ => exact .inr ⟨anc, f, u, drops, hmem⟩
  | callerDrop | leave _ | leaveUnwoundABI | leaveThread _ | leaveUnwoundThread => cases hmem
  | enter _ =>
    rcases List.mem_singleton.mp hmem with h
    have hact : owner = act := congrArg Saved.activation h
    have hent := congrArg Saved.entry h
    cases hent
    exact .inl ⟨hact, rfl⟩
  | enterThread _ =>
    rcases List.mem_singleton.mp hmem with h
    have hent := congrArg Saved.entry h
    cases hent
  | dropBuffer _ | unwindMutex _ _ =>
    rcases List.mem_cons.mp hmem with h | hmem
    · have hact : owner = act := congrArg Saved.activation h
      have hent := congrArg Saved.entry h
      cases hact; cases hent
      exact .inr ⟨_, _, _, _, List.mem_cons_self⟩
    · exact .inr ⟨anc, f, u, drops, List.mem_cons_of_mem _ hmem⟩
  | beginSite _ _ _ | beginStagedDrop _ _ _ _ =>
    rcases List.mem_cons.mp hmem with h | hmem
    · have hent := congrArg Saved.entry h; cases hent
    · rcases List.mem_cons.mp hmem with h | hmem
      · have hact : owner = act := congrArg Saved.activation h
        have hent := congrArg Saved.entry h
        cases hact; cases hent
        exact .inr ⟨_, _, _, _, List.mem_cons_self⟩
      · exact .inr ⟨anc, f, u, drops, List.mem_cons_of_mem _ hmem⟩
  | returnSite _ _ _ _ _ | returnCatchErr _ _ | returnOnceLockGetOrInit _ _ | endStagedDrop _ | leaveUnwoundSite _ =>
    rcases List.mem_cons.mp hmem with h | hmem
    · have hact : owner = act := congrArg Saved.activation h
      have hent := congrArg Saved.entry h
      cases hact; cases hent
      exact .inr ⟨_, _, _, _, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact .inr ⟨anc, f, u, drops, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)⟩
  | draw _ =>
    rcases List.mem_cons.mp hmem with h | hmem
    · have hent := congrArg Saved.entry h; cases hent
    · exact .inr ⟨anc, f, u, drops, List.mem_cons_of_mem _ hmem⟩

/-- Any `.abi c a` frame on `owner.lane`'s stack at state `i` was pushed by an earlier `enterABI c a` label for
`owner`. -/
theorem Run.abi_entry_at_enter (r : Run b H) :
    ∀ (i : Nat) (hi : i ≤ r.log.length),
      ∀ {owner : Activation r.p} {anc : Option (Activation r.p)} {c : Call} {a : SessionArgs c}
        {f : CursorState (r.code (.abi c a)).body.Frame} {u : Bool} {drops : List DropItem},
        ⟨owner, anc, .abi c a, f, u, drops⟩ ∈ (r.states i).activations.stack owner.lane →
        ∃ (e : Nat) (he : e < i), r.log[e]'(Nat.lt_of_lt_of_le he hi) = ⟨owner, .enterABI c a⟩ := by
  intro i
  induction i with
  | zero =>
    intro _ owner anc c a f u drops hmem
    rw [r.start.act] at hmem
    cases hmem
  | succ i ih =>
    intro hi owner anc c a f u drops hmem
    have hstep := (r.step i (by omega)).stack
    by_cases hlane : owner.lane = r.log[i].activation.lane
    · have hmem' : ⟨owner, anc, .abi c a, f, u, drops⟩ ∈ (r.states (i + 1)).activations.stack r.log[i].activation.lane :=
        hlane ▸ hmem
      rcases bracketStep_abi_mem hstep.current hmem' with ⟨hact, hbr⟩ | ⟨anc', f', u', drops', hprev⟩
      · refine ⟨i, Nat.lt_succ_self i, ?_⟩
        generalize hli : r.log[i] = lab at hact hbr
        obtain ⟨act', obs'⟩ := lab
        cases obs' <;> simp only [Label.bracket, Option.some.injEq, reduceCtorEq] at hbr
        case enterABI c' a' =>
          cases hbr
          subst hact
          rfl
      · obtain ⟨e, he, hle⟩ := ih (by omega) (hlane.symm ▸ hprev)
        exact ⟨e, Nat.lt_succ_of_lt he, hle⟩
    · rw [hstep.otherLanes owner.lane hlane] at hmem
      obtain ⟨e, he, hle⟩ := ih (by omega) hmem
      exact ⟨e, Nat.lt_succ_of_lt he, hle⟩

private theorem Run.enterABI_nextTicket (r : Run b H) {e : Nat} (he : e < r.log.length)
    {owner : Activation r.p} {c : Call} {a : SessionArgs c}
    (hl : r.log[e] = ⟨owner, .enterABI c a⟩) :
    owner.ticket.serial = (r.states e).activations.nextTicket ∧
    (r.states (e + 1)).activations.nextTicket = (r.states e).activations.nextTicket + 1 := by
  have hstep := (r.step e he).stack
  rw [hl] at hstep
  have hcur := hstep.current
  change BracketStep r.code owner _ _ (some (.enter c a)) _ _ at hcur
  generalize (r.states e).activations.stack owner.lane = st at hcur
  generalize (r.states (e + 1)).activations.stack owner.lane = af at hcur
  generalize hnx : (r.states (e + 1)).activations.nextTicket = next at hcur
  generalize hop : (some (.enter c a) : Option (Bracket sessionABI r.p)) = op at hcur
  cases hcur with
  | enter hfr => cases hop; exact ⟨hfr, rfl⟩
  | _ => cases hop

/-- An activation `owner` can only ever be entered once with a single public call `(c, a)`. -/
theorem Run.abi_entry_unique (r : Run b H) {i₁ i₂ : Nat} (hi₁ : i₁ ≤ r.log.length) (hi₂ : i₂ ≤ r.log.length)
    {owner : Activation r.p} {anc₁ anc₂ : Option (Activation r.p)} {c₁ c₂ : Call}
    {a₁ : SessionArgs c₁} {a₂ : SessionArgs c₂}
    {f₁ : CursorState (r.code (.abi c₁ a₁)).body.Frame} {f₂ : CursorState (r.code (.abi c₂ a₂)).body.Frame}
    {u₁ u₂ : Bool} {d₁ d₂ : List DropItem}
    (hm₁ : ⟨owner, anc₁, .abi c₁ a₁, f₁, u₁, d₁⟩ ∈ (r.states i₁).activations.stack owner.lane)
    (hm₂ : ⟨owner, anc₂, .abi c₂ a₂, f₂, u₂, d₂⟩ ∈ (r.states i₂).activations.stack owner.lane) :
    c₁ = c₂ ∧ HEq a₁ a₂ := by
  obtain ⟨e₁, he₁, hle₁⟩ := r.abi_entry_at_enter i₁ hi₁ hm₁
  obtain ⟨e₂, he₂, hle₂⟩ := r.abi_entry_at_enter i₂ hi₂ hm₂
  obtain ⟨hfr₁, hnx₁⟩ := r.enterABI_nextTicket (by omega) hle₁
  obtain ⟨hfr₂, hnx₂⟩ := r.enterABI_nextTicket (by omega) hle₂
  have heq : e₁ = e₂ := by
    rcases Nat.lt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · have := r.nextTicket_mono (show e₁ + 1 ≤ e₂ by omega) (by omega); omega
    · rfl
    · have := r.nextTicket_mono (show e₂ + 1 ≤ e₁ by omega) (by omega); omega
  subst heq
  rw [hle₁] at hle₂
  cases hle₂
  exact ⟨rfl, .rfl⟩

/-- At any `returnSite` label, the activation's preceding `BodyPrefix` up to the waiting frame gives a `StepsTo`
derivation reaching `.read rep.site rep.arg res` on `e.events owner (r.log.take j)`'s replies. -/
private theorem Run.returnSite_shows_read (r : Run b H) {j : Nat} (hj : j < r.log.length)
    {owner : Activation r.p} {rep : ReplyAt Generated.signature}
    (hl : r.log[j] = ⟨owner, .returnSite rep⟩) :
    ∃ (ancestor : Option (Activation r.p)) (e : Entry sessionABI) (evs0 : List BindEvent)
      (f : (r.code e).body.Frame) (res : Generated.Reply rep.site → (r.code e).body.Frame)
      (u : Bool) (drops : List DropItem),
      e.resourceLeaf = false ∧
      ⟨owner, ancestor, e, .waiting f rep.ticket, u, drops⟩ ∈ (r.states j).activations.stack owner.lane ∧
      evs0.filterMap BindEvent.reply = cursorFor owner (r.log.take j) ∧
      BodyPrefix (r.code e).body (.running (r.code e).body.entry) evs0 (.running f) ∧
      (r.code e).body.next f = .read rep.site rep.arg res := by
  have hstep := (r.step j hj).stack
  rw [hl] at hstep
  have hcur := hstep.current
  have hhist := (r.history j (Nat.le_of_lt hj)).frames owner.lane
  have htail := r.stack_tail_not_resourceLeaf j (Nat.le_of_lt hj) owner.lane
  obtain ⟨k, a, v, t⟩ := rep
  change BracketStep r.code owner _ _ (some (.returnSite ⟨k, a, v, t⟩)) _ _ at hcur
  generalize hst : (r.states j).activations.stack owner.lane = stack at hcur hhist htail
  generalize (r.states (j + 1)).activations.nextTicket = next at hcur
  generalize (r.states (j + 1)).activations.stack owner.lane = after at hcur
  have unpack : ∀ {ancestor e f g u drops} (hleaf : e.resourceLeaf = false)
      (hmem : ⟨owner, ancestor, e, .waiting f t, u, drops⟩ ∈ stack)
      (hsusp : SuspendedAt (Saved.mk (code := r.code) owner ancestor e (.waiting f t) u drops) (r.log.take j))
      (resume : BodyPrefix (r.code e).body (.waiting f t) [.leave ⟨k, a, v, t⟩] g),
      ∃ evs0 res,
        evs0.filterMap BindEvent.reply = cursorFor owner (r.log.take j) ∧
        BodyPrefix (r.code e).body (.running (r.code e).body.entry) evs0 (.running f) ∧
        (r.code e).body.next f = .read k a res := by
    intro ancestor e f g u drops hleaf hmem hsusp resume
    have hev_eq : e.events owner (r.log.take j) = bindEvents owner (r.log.take j) := by
      simp [Entry.events, hleaf]
    unfold SuspendedAt at hsusp
    rw [hev_eq] at hsusp
    rcases BodyPrefix.waiting_split hsusp f t rfl with ⟨hc, -⟩ | ⟨evs0, k', a', res', hevs, hpref, hread⟩
    · cases hc
    have hka : k' = k ∧ HEq a' a := by
      cases resume with
      | leave atBind _ =>
        rw [hread] at atBind
        cases atBind
        exact ⟨rfl, .rfl⟩
    obtain ⟨rfl, ha'⟩ := hka
    cases eq_of_heq ha'
    have hrep : evs0.filterMap BindEvent.reply = cursorFor owner (r.log.take j) := by
      have := congrArg (List.filterMap BindEvent.reply) hevs
      rw [bindEvents_replies, List.filterMap_append, List.filterMap_cons, List.filterMap_nil] at this
      simpa [BindEvent.reply] using this.symm
    exact ⟨evs0, res', hrep, hpref, hread⟩
  cases hcur with
  | returnSite _ _ _ resume _ =>
    cases hhist with | cons _ _ _ parents => cases parents with | cons _ _ hsusp _ =>
    obtain ⟨evs0, res, hrep, hpref, hread⟩ := unpack (htail _ _ rfl _ List.mem_cons_self)
      (List.mem_cons_of_mem _ List.mem_cons_self) hsusp resume
    exact ⟨_, _, evs0, _, res, _, _, htail _ _ rfl _ List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      hrep, hpref, hread⟩
  | returnCatchErr _ resume =>
    cases hhist with | cons _ _ _ parents => cases parents with | cons _ _ hsusp _ =>
    obtain ⟨evs0, res, hrep, hpref, hread⟩ := unpack (htail _ _ rfl _ List.mem_cons_self)
      (List.mem_cons_of_mem _ List.mem_cons_self) hsusp resume
    exact ⟨_, _, evs0, _, res, _, _, htail _ _ rfl _ List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      hrep, hpref, hread⟩
  | returnOnceLockGetOrInit _ resume =>
    cases hhist with | cons _ _ _ parents => cases parents with | cons _ _ hsusp _ =>
    obtain ⟨evs0, res, hrep, hpref, hread⟩ := unpack (htail _ _ rfl _ List.mem_cons_self)
      (List.mem_cons_of_mem _ List.mem_cons_self) hsusp resume
    exact ⟨_, _, evs0, _, res, _, _, htail _ _ rfl _ List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      hrep, hpref, hread⟩

/-- Provenance witness for a live worker handle `(h, work)` created by `owner`'s `.checkersRun` inside
`(coarseEntry c0 a0).body.expand Twin.fineOp`. -/
structure LiveHandle (r : Run b H) (owner : Activation r.p) (c0 : Call) (a0 : SessionArgs c0)
    (h : WorkHandle) (work : parse.Work) where
  channelPos : Nat
  mutexPos : Nat
  channelPos_lt_mutexPos : channelPos < mutexPos
  mutexPos_lt_log : mutexPos < r.log.length
  resultTx : std.sync.mpsc.Sender WorkerValue
  resultRx : std.sync.mpsc.Receiver WorkerValue
  channelTicket : Nat
  mutexTicket : Nat
  log_channelNew :
    r.log[channelPos]'(by omega) = ⟨owner, .returnSite ⟨.channelNew .result, (), (resultTx, resultRx), channelTicket⟩⟩
  log_mutexNew :
    r.log[mutexPos]'mutexPos_lt_log = ⟨owner, .returnSite ⟨.mutexNew .handle, resultRx, h, mutexTicket⟩⟩
  checkers : parse.checkers.Checkers
  cont : PureSite.Reply .checkersRun → (coarseEntry c0 a0).body.Frame
  stepsTo_checkersRun : StepsTo ((coarseEntry c0 a0).body.expand Twin.fineOp).step
    (.caller (coarseEntry c0 a0).body.entry)
    (cursorFor owner (r.log.take channelPos))
    (.inOp .checkersRun (checkers, work) cont (Twin.fineOp .checkersRun (checkers, work)).entry) []

private theorem workRunCoarseSite_cases {s : PureSite} (h : workRunCoarseSite s = true)
    (hnpg : ∀ k, s ≠ .pagesGet k) :
    keepsReplyState s = true ∨ ∃ k, s = .catchWorker k := by
  cases s with
  | pagesGet k => exact absurd rfl (hnpg k)
  | catchWorker k => exact .inr ⟨k, rfl⟩
  | _ => exact .inl (by simp [workRunCoarseSite, keepsReplyState] at h ⊢)

theorem stepsTo_of_eq_entry {A : ABI} {e : Entry A} {c₁ c₂ : EntryCode e}
    {evs0 : List BindEvent} {f : c₁.body.Frame} {k : Generated.Site} {a : Generated.Arg k}
    {res : Generated.Reply k → c₁.body.Frame}
    (heq : c₁ = c₂) (hpref : BodyPrefix c₁.body (.running c₁.body.entry) evs0 (.running f))
    (hread : c₁.body.next f = .read k a res) :
    ∃ (f' : c₂.body.Frame) (res' : Generated.Reply k → c₂.body.Frame),
      BodyPrefix c₂.body (.running c₂.body.entry) evs0 (.running f') ∧
      c₂.body.next f' = .read k a res' := by
  subst heq
  exact ⟨f, res, hpref, hread⟩

private theorem abi_sendTask_origin (hH : WellBehavedHost H) (r : Run b H)
    {p_tsend : Nat} (hp : p_tsend < r.log.length)
    {act : Activation r.p} {th : std.sync.mpsc.Sender parse.checkers.Task}
    {work' : parse.Work} {tx : std.sync.mpsc.Sender WorkerValue} {tk_s : Nat}
    (hl : r.log[p_tsend] = ⟨act, .returnSite ⟨.send .task, (th, .Check work' tx), .Ok (), tk_s⟩⟩) :
    ∃ (c1 : Call) (a1 : SessionArgs c1) (anc1 : Option (Activation r.p))
      (f1 : CursorState (r.code (.abi c1 a1)).body.Frame)
      (p_ch' : Nat) (_ : p_ch' < p_tsend)
      (rx' : std.sync.mpsc.Receiver WorkerValue) (t_ch' : Nat)
      (c' : parse.checkers.Checkers) (res' : PureSite.Reply .checkersRun → (coarseEntry c1 a1).body.Frame),
      ∃ u1 drops1, ⟨act, anc1, .abi c1 a1, f1, u1, drops1⟩ ∈ (r.states p_tsend).activations.stack act.lane ∧
      r.log[p_ch']'(by omega) = ⟨act, .returnSite ⟨.channelNew .result, (), (tx, rx'), t_ch'⟩⟩ ∧
      StepsTo ((coarseEntry c1 a1).body.expand Twin.fineOp).step
        (.caller (coarseEntry c1 a1).body.entry)
        (cursorFor act (r.log.take p_ch'))
        (.inOp .checkersRun (c', work') res' (Twin.fineOp .checkersRun (c', work')).entry) [] := by
  obtain ⟨anc, e, evs0, f, res, u, drops, _, hmem, hrep, hpref, hread⟩ := r.returnSite_shows_read hp hl
  cases e with
  | thread start =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (r.pinned.thread start) hpref hread
    have hst := BodyPrefix.to_stepsTo hpref' []
    exact absurd rfl ((hst.readsWithin (threadEntry_noPoolCreateOrSendTask start) hread').2.2)
  | site k a =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (r.pinned.site k a) hpref hread
    have hst := BodyPrefix.to_stepsTo hpref' []
    exact absurd rfl ((hst.readsWithin (siteEntry_noPoolCreateOrSendTask k a) hread').2.2)
  | stagedDrop path =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (r.pinned.stagedDrop path) hpref hread
    have hst := BodyPrefix.to_stepsTo hpref' []
    exact absurd rfl ((hst.readsWithin (stagedDropEntry_noPoolCreateOrSendTask path) hread').2.2)
  | abi c1 a1 =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (r.pinned.abi c1 a1) hpref hread
    have hshows : (sessionEntryCode c1 a1).body.Shows evs0 (.read (.send .task) (th, .Check work' tx)) :=
      ⟨f', hpref', .inl ⟨0, f', .refl f', by simp [hread', Next.shown]⟩⟩
    obtain ⟨f_exp, hpref_exp, hobs⟩ := (sessionEntry_sameHistories c1 a1 evs0 _).1 hshows
    rcases hobs with ⟨n, g_exp, hred, hshown⟩ | ⟨hc, _⟩
    · have hst_exp : StepsTo ((coarseEntry c1 a1).body.expand Twin.fineOp).step
          (.caller (coarseEntry c1 a1).body.entry) (cursorFor act (r.log.take p_tsend)) g_exp [] := by
        have h1 := BodyPrefix.to_stepsTo (hpref_exp.append hred.toPrefix) []
        dsimp only [CursorState.frame] at h1
        change StepsTo ((coarseEntry c1 a1).body.expand Twin.fineOp).step
          (.caller (coarseEntry c1 a1).body.entry) _ g_exp [] at h1
        simpa [hrep] using h1
      have hread_exp : ∃ res_e, ((coarseEntry c1 a1).body.expand Twin.fineOp).next g_exp =
          .read (.send .task) (th, .Check work' tx) res_e := by
        change (((coarseEntry c1 a1).body.expand Twin.fineOp).next g_exp).shown = _ at hshown
        cases hgn : ((coarseEntry c1 a1).body.expand Twin.fineOp).next g_exp with
        | read k' a' r' =>
          rw [hgn] at hshown
          dsimp only [Next.shown] at hshown
          cases hshown
          exact ⟨r', rfl⟩
        | _ => rw [hgn] at hshown; simp [Next.shown] at hshown
      obtain ⟨res_e, hread_exp⟩ := hread_exp
      cases g_exp with
      | caller f_c =>
        simp only [Body.expand] at hread_exp
        cases hcn : (coarseEntry c1 a1).body.next f_c <;> simp [hcn] at hread_exp
      | inOp key arg res_k g_op =>
        obtain ⟨q_op, hpre_op, hop⟩ := StepsTo.of_expand_inOp hst_exp
        have hread_op : ∃ res_o, (Twin.fineOp key arg).next g_op = .read (.send .task) (th, .Check work' tx) res_o := by
          simp only [Body.expand] at hread_exp
          cases hgn : (Twin.fineOp key arg).next g_op with
          | read k' a' r' =>
            rw [hgn] at hread_exp
            cases hread_exp
            exact ⟨r', rfl⟩
          | _ => rw [hgn] at hread_exp; simp at hread_exp
        obtain ⟨res_o, hread_op⟩ := hread_op
        have hkey : key = .checkersRun := by
          by_contra hne
          exact absurd rfl (hop.readsWithin (fineOp_noSendTask key arg hne) hread_op)
        subst hkey
        obtain ⟨c', work''⟩ := arg
        have hq_suf : q_op <:+ cursorFor act (r.log.take p_tsend) := hpre_op.suffix
        have hok_op : SendTaskReplyOK q_op := (r.sendTaskReplyOK hH (Nat.le_of_lt hp) act).of_suffix hq_suf
        obtain ⟨tx', rx', t_ch', q1, hq_eq, htask_eq⟩ := checkersRun_stepsTo_sendTask hok_op hop hread_op
        cases htask_eq
        obtain ⟨pre_ch, hcur_eq, hpre_steps⟩ := hpre_op.truncate
        rw [hq_eq] at hcur_eq
        have hcur_eq' : cursorFor act (r.log.take p_tsend) =
            cursorFor act (r.log.take 0) ++ (pre_ch ++ (⟨.channelNew .result, (), (tx, rx'), t_ch'⟩ :: q1)) := by
          simpa [cursorFor] using hcur_eq
        obtain ⟨p_mid, -, hp_mid_le, hcur_mid, hrem_mid⟩ := cursorFor_advance act r.log pre_ch (Nat.zero_le _) (Nat.le_of_lt hp) hcur_eq'
        obtain ⟨p_ch', -, hp_ch_lt, hlog_ch', hcur_ch', -⟩ := cursorFor_split_head act r.log hp_mid_le (Nat.le_of_lt hp) hrem_mid
        have hpre_eq : cursorFor act (r.log.take p_ch') = pre_ch := by
          simpa [cursorFor] using hcur_ch'.trans hcur_mid
        refine ⟨c1, a1, anc, _, p_ch', hp_ch_lt, rx', t_ch', c', res_k, u, drops, hmem, hlog_ch', ?_⟩
        rw [hpre_eq]
        exact hpre_steps
    · cases hc

/-- End-to-end worker delivery: when `handleWait h` returns `.Ok res` on a live handle `lh` created before `p_cur`,
the worker thread ran `pureSessionProgram.closures.workRun work` on some coarse cursor `cs_work` obeying
`SimpleReplies` (preserving any `σ.draws` with empty handles/staged/published). -/
theorem Run.waitOk_workRun (hH : WellBehavedHost H) (r : Run b H)
    {j p_cur : Nat} (hpj : p_cur ≤ j) (hj : j ≤ r.log.length)
    {owner : Activation r.p} {c0 : Call} {a0 : SessionArgs c0}
    (habi_owner : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (r.states j).activations.stack owner.lane)
    {h : WorkHandle} {work : parse.Work}
    (lh : LiveHandle r owner c0 a0 h work) (hlh_lt : lh.mutexPos < p_cur)
    {q mid : Cursor Generated.signature} {res : WorkerValue}
    (hrun : (Twin.fineOp .handleWait h).eval (Twin.fineOp .handleWait h).entry q = ok (.Ok res, mid))
    (hcur : cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_cur) ++ q) :
    ∃ (cs_work : Cursor pureSignature) (reusable : Bool),
      pureSessionProgram.closures.workRun work cs_work = ok ((res, reusable), []) ∧
      ∀ (ownerInput : Option InputId) (d : Draws),
        SimpleReplies pureSessionProgram.closures ownerInput ⟨d, [], none, none⟩ cs_work ⟨d, [], none, none⟩ := by
  obtain ⟨mxR, rx', t₁, t₂, rfl, hmxR⟩ := handleWait_fine hrun
  obtain ⟨p_mi, hmi_ge, hmi_lt, hlog_mi, -, hrem_mi⟩ := cursorFor_split_head owner r.log hpj hj hcur
  obtain ⟨p_rv, hrv_ge, hrv_lt, hlog_rv, -, -⟩ := cursorFor_split_head owner r.log (by omega) hj hrem_mi
  have hrx_eq : rx' = lh.resultRx := by
    have hmi_res := (r.toPoolCellTrace hH).handleMutex_intoInner (show lh.mutexPos < p_mi by omega) (show p_mi < r.log.length by omega) lh.log_mutexNew hlog_mi
    rcases hmxR with h1 | h1 <;> rcases hmi_res with h2 | h2 <;> rw [h1] at h2 <;> cases h2 <;> rfl
  subst hrx_eq
  have hch_lt_mx := lh.channelPos_lt_mutexPos
  obtain ⟨p_send, hch_lt_send, hsend_lt_rv, thr, tk_s, hlog_send⟩ :=
    (r.toPoolCellTrace hH).resultChannel_origin (show lh.channelPos < p_rv by omega) (show p_rv < r.log.length by omega) lh.log_channelNew hlog_rv
  have hp_send_lt : p_send < r.log.length := by omega
  obtain ⟨_, e_thr, evs_thr, f_thr, res_thr, _, _, _, _, hrep_thr, hpref_thr, hread_thr⟩ :=
    r.returnSite_shows_read hp_send_lt hlog_send
  cases e_thr with
  | abi c_t a_t =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (r.pinned.abi c_t a_t) hpref_thr hread_thr
    exact absurd rfl ((BodyPrefix.to_stepsTo hpref' []).readsWithin (sessionEntry_noSendResult c_t a_t) hread')
  | site k_t a_t =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (r.pinned.site k_t a_t) hpref_thr hread_thr
    exact absurd rfl ((BodyPrefix.to_stepsTo hpref' []).readsWithin (siteEntry_noSendResult k_t a_t) hread')
  | stagedDrop path =>
    obtain ⟨f', res', hpref', hread'⟩ := stepsTo_of_eq_entry (r.pinned.stagedDrop path) hpref_thr hread_thr
    exact absurd rfl ((BodyPrefix.to_stepsTo hpref' []).readsWithin (stagedDropEntry_noSendResult path) hread')
  | thread start =>
    obtain ⟨f', res_f, hpref', hread'⟩ := stepsTo_of_eq_entry (r.pinned.thread start) hpref_thr hread_thr
    have hst_thr : StepsTo (threadEntryCode (A := sessionABI) start).body.step
        (threadEntryCode (A := sessionABI) start).body.entry (cursorFor thr (r.log.take p_send)) f' [] := by
      have h1 := BodyPrefix.to_stepsTo hpref' []
      dsimp only [CursorState.frame] at h1
      simpa [hrep_thr] using h1
    obtain ⟨queue, work', t_rv, reusable, u_w, pre_work, v_w, htrecv_mem, hthr_split, hwork_eval⟩ :=
      serveLoop_stepsTo_sendResult hst_thr hread'
    -- Locate the `.recv .task` label in `r.log.take p_send`
    obtain ⟨l_tr, hl_tr_mem, hdr_tr⟩ := List.mem_filterMap.mp htrecv_mem
    obtain ⟨p_trecv, hp_trecv_take, rfl⟩ := List.getElem_of_mem hl_tr_mem
    have hp_trecv_lt : p_trecv < p_send := by simp only [List.length_take] at hp_trecv_take; omega
    rw [List.getElem_take] at hdr_tr
    have hlog_trecv : r.log[p_trecv]'(by omega) = ⟨thr, .returnSite ⟨.recv .task, queue, .Ok (.Check work' lh.resultTx), t_rv⟩⟩ := by
      generalize hlb : r.log[p_trecv]'(by omega) = lab at hdr_tr
      obtain ⟨act', obs'⟩ := lab
      cases obs' <;> simp only [directReply, reduceCtorEq] at hdr_tr
      case returnSite rep' =>
        split at hdr_tr
        · rename_i hact; cases Option.some.inj hdr_tr; subst hact; rfl
        · cases hdr_tr
    obtain ⟨p_tsend, htsend_lt, act, th, tk_ts, hlog_tsend⟩ :=
      (r.toPoolCellTrace hH).taskChannel_origin (show p_trecv < r.log.length by omega) hlog_trecv
    obtain ⟨c1, a1, anc1, f1, p_ch', hp_ch'_lt, rx'', t_ch', c', res_cr, u1, drops1, hmem1, hlog_ch', hsteps'⟩ :=
      abi_sendTask_origin hH r (by omega) hlog_tsend
    have hp_ch_eq : p_ch' = lh.channelPos :=
      (r.toPoolCellTrace hH).channelNew_tx_unique (show p_ch' < r.log.length by omega) (show lh.channelPos < r.log.length by omega) hlog_ch' lh.log_channelNew rfl
    subst hp_ch_eq
    have hact_eq : act = owner := by
      have := hlog_ch'.symm.trans lh.log_channelNew
      exact congrArg Label.activation this
    subst act
    obtain ⟨anc0, f0, u0, drops0, hmem0⟩ := habi_owner
    obtain ⟨rfl, ha1⟩ := r.abi_entry_unique (by omega) hj hmem1 hmem0
    cases eq_of_heq ha1
    -- Both `lh.stepsTo_checkersRun` and `hsteps'` reach the first read (`.channelNew .result`) on `cursorFor owner (r.log.take lh.channelPos)`
    have hnext_run : ∀ (cx : parse.checkers.Checkers) (wx : parse.Work)
        (resx : PureSite.Reply .checkersRun → (coarseEntry c1 a1).body.Frame),
        ∃ k a rfn, ((coarseEntry c1 a1).body.expand Twin.fineOp).next
          (.inOp .checkersRun (cx, wx) resx (Twin.fineOp .checkersRun (cx, wx)).entry) = .read k a rfn := by
      intro cx wx resx
      exact ⟨.channelNew .result, (), _, rfl⟩
    obtain ⟨k1, arg1, rf1, hn1⟩ := hnext_run c' work' res_cr
    obtain ⟨k2, arg2, rf2, hn2⟩ := hnext_run lh.checkers work lh.cont
    have hfr_eq := stepsTo_read_unique (pre := cursorFor owner (r.log.take lh.channelPos)) (suf₁ := []) (suf₂ := [])
      (by simpa using hsteps') hn1 (by simpa using lh.stepsTo_checkersRun) hn2
    have hwork_eq : work' = work := by
      cases hfr_eq
      rfl
    subst work'
    -- Carry `Work.run work` across `workRun_sameHistories` to coarse `cs_work`
    have hfin := (workRun_sameHistories work).finished_iff.1 (Body.finished_of_eval hwork_eval)
    have hev := Body.finished_eval hfin []
    rw [List.append_nil, cursorEvents_replies] at hev
    obtain ⟨cs_work, hcs_work, hreal_work⟩ := Body.expand_split hev
    -- Bound `pre_work` as a suffix of `cursorFor thr (r.log.take p_work)` for `p_work ≤ p_send`
    have hpref_u : u_w ++ pre_work <+: cursorFor thr (r.log.take p_send) := by
      refine ⟨v_w, ?_⟩
      simpa [List.append_assoc] using hthr_split.symm
    obtain ⟨p_work, hp_work_le, hcur_work⟩ := cursorFor_prefix_take thr (r.log.take p_send) (u_w ++ pre_work) hpref_u
    have hp_work_le_send : p_work ≤ p_send := by
      simp only [List.length_take] at hp_work_le; omega
    have htake_work : (r.log.take p_send).take p_work = r.log.take p_work := by
      rw [List.take_take, Nat.min_eq_left hp_work_le_send]
    rw [htake_work] at hcur_work
    have hpre_suf : pre_work <:+ cursorFor thr (r.log.take p_work) := ⟨u_w, hcur_work.symm⟩
    have hreal_sites : AllReplies (fun x : ReplyAt pureSignature => workRunCoarseSite x.site = true) cs_work := by
      obtain ⟨pre_cs, hpre_cs_eq, hpre_cs⟩ := (twinWorkRun_sites work).eval_consumed hcs_work
      rw [List.append_nil] at hpre_cs_eq
      subst hpre_cs_eq
      exact hpre_cs
    have hnoSuper_pre : AllReplies (fun x : ReplyAt Generated.signature =>
        ∀ k a w t, x ≠ ⟨.onceLockGetOrInit k .super, a, w, t⟩) pre_work := by
      have hall := r.cursor_noSuperGet hH (j := p_work) (by omega) thr
      intro x hx; obtain ⟨u, hu⟩ := hpre_suf; exact hall x (hu ▸ List.mem_append_right u hx)
    have hnoPG_work : AllReplies (fun x : ReplyAt pureSignature => ∀ k, x.site ≠ .pagesGet k) cs_work := by
      refine RealizedBy.allReplies (fun key a q' v' mid' run' hq' t' k' hk => ?_) hreal_work hnoSuper_pre
      cases hk; obtain ⟨p', i'⟩ := a
      exact pagesGet_needs_super k' run' (fun x hx => hq' x hx k')
    have hrow_pre : AllReplies FineRowOK pre_work := by
      have hall := r.cursor_fineRowOK hH (j := p_work) (by omega) thr
      intro x hx; obtain ⟨u, hu⟩ := hpre_suf; exact hall x (hu ▸ List.mem_append_right u hx)
    refine ⟨cs_work, reusable, hcs_work, fun ownerInput d => ?_⟩
    have hrok : ∀ x ∈ cs_work, ∀ σ' : ReplyState,
        ReplyOK pureSessionProgram.closures ownerInput σ' x σ' := by
      -- Build per-reply `ReplyOK` by walking `hreal_work`
      have hwalk : ∀ {q' rest' : Cursor Generated.signature} {cs' : Cursor pureSignature},
          RealizedBy Twin.fineOp q' cs' rest' → q' <:+ pre_work →
          AllReplies (fun x : ReplyAt pureSignature => workRunCoarseSite x.site = true) cs' →
          AllReplies (fun x : ReplyAt pureSignature => ∀ k, x.site ≠ .pagesGet k) cs' →
          ∀ x ∈ cs', ∀ σ' : ReplyState, ReplyOK pureSessionProgram.closures ownerInput σ' x σ' := by
        intro q' rest' cs' hrl
        induction hrl with
        | nil _ => intro _ _ _ _ hm; cases hm
        | @cons k' a' v' t' q0 mid0 rest0 cs0 run0 tail0 ih =>
          intro hq0_suf hs0 hnpg0 x hx σ'
          rcases List.mem_cons.mp hx with rfl | hxt
          · rcases workRunCoarseSite_cases (hs0 _ List.mem_cons_self) (hnpg0 _ List.mem_cons_self) with hst | ⟨ck, rfl⟩
            · have hrow0 : AllReplies FineRowOK q0 := fun y hy =>
                hrow_pre y (by obtain ⟨u, hu⟩ := hq0_suf; exact hu ▸ List.mem_append_right u hy)
              exact fineOp_replyOK_stateless pureSessionProgram.closures ownerInput hst run0 hrow0 σ' t'
            · exact r.catchWorker_replyOK hH (by omega) thr run0 (hq0_suf.trans hpre_suf) ownerInput σ' t'
          · exact ih ((Body.eval_suffix _ _ _ _ _ run0).trans hq0_suf)
              (fun y hy => hs0 y (List.mem_cons_of_mem _ hy))
              (fun y hy => hnpg0 y (List.mem_cons_of_mem _ hy)) x hxt σ'
      exact hwalk hreal_work (List.suffix_refl pre_work) hreal_sites hnoPG_work
    exact simpleReplies_of_stateless hrok ⟨d, [], none, none⟩

/-- `(B)` at `handleWait`: both `waitOk` (via `Run.waitOk_workRun`) and `waitLost`. -/
theorem Run.handleWait_replyOK (hH : WellBehavedHost H) (r : Run b H)
    {j p_cur : Nat} (hpj : p_cur ≤ j) (hj : j ≤ r.log.length)
    {owner : Activation r.p} {c0 : Call} {a0 : SessionArgs c0}
    (habi_owner : ∃ anc f u drops, ⟨owner, anc, .abi c0 a0, f, u, drops⟩ ∈ (r.states j).activations.stack owner.lane)
    {h : WorkHandle} {work : parse.Work}
    (lh : LiveHandle r owner c0 a0 h work) (hlh_lt : lh.mutexPos < p_cur)
    {q mid : Cursor Generated.signature} {ret : PureSite.Reply .handleWait}
    (hrun : (Twin.fineOp .handleWait h).eval (Twin.fineOp .handleWait h).entry q = ok (ret, mid))
    (hcur : cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_cur) ++ q)
    (ownerInput : Option InputId) {σ : ReplyState} {hs' : List (WorkHandle × parse.Work)}
    (hperm : List.Perm σ.handles ((h, work) :: hs')) (t : Nat) :
    ReplyOK pureSessionProgram.closures ownerInput σ ⟨.handleWait, h, ret, t⟩ { σ with handles := hs' } := by
  cases ret with
  | Err e =>
    cases e
    exact .waitLost hperm
  | Ok res =>
    obtain ⟨cs_work, reusable, hwr, hsr⟩ :=
      r.waitOk_workRun hH hpj hj habi_owner lh hlh_lt hrun hcur
    exact .waitOk (σw := ⟨σ.draws, [], none, none⟩) hperm (hsr ownerInput σ.draws) hwr

/-- Constructing a `LiveHandle` witness and advancing `p_cur` at a returning `.checkersRun` returning `.Ok h`. -/
theorem Run.checkersRun_liveHandle (r : Run b H)
    {j p_cur : Nat} (hpj : p_cur ≤ j) (hj : j ≤ r.log.length)
    {owner : Activation r.p} {c0 : Call} {a0 : SessionArgs c0}
    {c : parse.checkers.Checkers} {work : parse.Work}
    {res : PureSite.Reply .checkersRun → (coarseEntry c0 a0).body.Frame}
    (hsteps_cur : StepsTo ((coarseEntry c0 a0).body.expand Twin.fineOp).step
      (.caller (coarseEntry c0 a0).body.entry)
      (cursorFor owner (r.log.take p_cur))
      (.inOp .checkersRun (c, work) res (Twin.fineOp .checkersRun (c, work)).entry) [])
    {q mid : Cursor Generated.signature} {h : WorkHandle}
    (hrun : (Twin.fineOp .checkersRun (c, work)).eval (Twin.fineOp .checkersRun (c, work)).entry q = ok (.Ok h, mid))
    (hcur : cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_cur) ++ q) :
    ∃ (p_next : Nat) (lh : LiveHandle r owner c0 a0 h work),
      p_cur ≤ lh.mutexPos ∧ lh.mutexPos < p_next ∧ p_next ≤ j ∧
      cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_next) ++ mid := by
  obtain ⟨tx, rx, t_ch, q1, startRes, q2, rfl, hstart, hcases⟩ := checkersRun_fine hrun
  rcases hcases with ⟨_, _, hcontra, _⟩ | ⟨rfl, h', t_mx, rfl, hh⟩
  · cases hcontra
  cases hh
  obtain ⟨p_ch, hpch_ge, hpch_lt, hlog_ch, hcur_ch, hrem_ch⟩ := cursorFor_split_head owner r.log hpj hj hcur
  obtain ⟨pre_st, hq1_eq, -⟩ := Body.eval_truncate _ hstart
  rw [hq1_eq] at hrem_ch
  obtain ⟨p_st, hpst_ge, hpst_le, -, hrem_st⟩ := cursorFor_advance owner r.log pre_st (by omega) hj hrem_ch
  obtain ⟨p_mx, hpmx_ge, hpmx_lt, hlog_mx, -, hrem_mx⟩ := cursorFor_split_head owner r.log hpst_le hj hrem_st
  refine ⟨p_mx + 1,
    ⟨p_ch, p_mx, by omega, by omega, tx, rx, t_ch, t_mx, hlog_ch, hlog_mx, c, res, by rw [hcur_ch]; exact hsteps_cur⟩,
    show p_cur ≤ p_mx by omega, Nat.lt_succ_self p_mx, by omega, hrem_mx⟩

/-- `(B)` at `checkersRun`: `runOk` (discharging handle freshness via `Run.handle_cells_ne`) and `runErr`. -/
theorem Run.checkersRun_replyOK (hH : WellBehavedHost H) (r : Run b H)
    {j p_cur : Nat} (hpj : p_cur ≤ j) (hj : j ≤ r.log.length)
    {owner : Activation r.p} {c0 : Call} {a0 : SessionArgs c0}
    {c : parse.checkers.Checkers} {work : parse.Work}
    {res : PureSite.Reply .checkersRun → (coarseEntry c0 a0).body.Frame}
    (hsteps_cur : StepsTo ((coarseEntry c0 a0).body.expand Twin.fineOp).step
      (.caller (coarseEntry c0 a0).body.entry)
      (cursorFor owner (r.log.take p_cur))
      (.inOp .checkersRun (c, work) res (Twin.fineOp .checkersRun (c, work)).entry) [])
    {q mid : Cursor Generated.signature} {ret : PureSite.Reply .checkersRun}
    (hrun : (Twin.fineOp .checkersRun (c, work)).eval (Twin.fineOp .checkersRun (c, work)).entry q = ok (ret, mid))
    (hcur : cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_cur) ++ q)
    (ownerInput : Option InputId) (σ : ReplyState)
    (hlives : ∀ hw ∈ σ.handles, ∃ lh : LiveHandle r owner c0 a0 hw.1 hw.2, lh.mutexPos < p_cur) (t : Nat) :
    match ret with
    | .Ok h =>
        ∃ (p_next : Nat) (lh : LiveHandle r owner c0 a0 h work),
          p_cur ≤ p_next ∧ p_next ≤ j ∧ lh.mutexPos < p_next ∧
          cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_next) ++ mid ∧
          ReplyOK pureSessionProgram.closures ownerInput σ ⟨.checkersRun, (c, work), .Ok h, t⟩
            { σ with handles := (h, work) :: σ.handles }
    | .Err e =>
        ∃ p_next, p_cur ≤ p_next ∧ p_next ≤ j ∧
          cursorFor owner (r.log.take j) = cursorFor owner (r.log.take p_next) ++ mid ∧
          ReplyOK pureSessionProgram.closures ownerInput σ ⟨.checkersRun, (c, work), .Err e, t⟩ σ := by
  cases ret with
  | Err e =>
    obtain ⟨pre, hq_eq, -⟩ := Body.eval_truncate _ hrun
    rw [hq_eq] at hcur
    obtain ⟨p_next, h1, h2, -, hrem⟩ := cursorFor_advance owner r.log pre hpj hj hcur
    exact ⟨p_next, h1, h2, hrem, .runErr⟩
  | Ok h =>
    obtain ⟨p_next, lh, hpmx_ge, hpmx_lt, hpnext_le, hrem⟩ :=
      r.checkersRun_liveHandle hpj hj hsteps_cur hrun hcur
    have hfresh : ∀ hw ∈ σ.handles, hw.1 ≠ h := by
      intro hw hhw_mem hhw_eq
      obtain ⟨lh', hlh'_lt⟩ := hlives hw hhw_mem
      have hne := r.handle_cells_ne hH (show lh'.mutexPos < lh.mutexPos by omega)
        (by rw [List.getElem?_eq_getElem lh'.mutexPos_lt_log]; exact congrArg some lh'.log_mutexNew)
        (by rw [List.getElem?_eq_getElem lh.mutexPos_lt_log]; exact congrArg some lh.log_mutexNew)
      exact hne (by rw [hhw_eq])
    exact ⟨p_next, lh, by omega, hpnext_le, hpmx_lt, hrem, .runOk hfresh⟩

end Leap.EndStatement
