module

public import LeapRefinement.Host.ReadsWithin
public import LeapRefinement.Host.Instructions

/-!
# Relational reachability (`Body.RelOK`) and page-cache value predicates (`PagesPred`)

Defines:
1. `Body.ReachesWith`, `Body.RelOK`, `MBody.ReachesWith`, `MBody.RelOK` — the value-carrying
   generalization of `Body.ReadsWithin` (`ReadsWithin.lean`), with structural rules for `lift`,
   `read`, `bind`, `dite`, `ite`, `ofBody`, `call`, and `Body.mutual`.
2. `PagesPred` (an arbitrary predicate `∀ {T : Type}, storage.page_cache.Pages T → Prop`) and
   the lifted value predicates across all 36 `Types.lean` types that transitively contain `Pages`,
   plus polymorphic container combinators (`Option`, `List`, `Array`, `Slice`, `Vec`, `Prod`, `Sum`,
   `Result`, `core.result.Result`, `Arc`).
-/

@[expose] public section

namespace Leap.Host.PagesRel

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Refinement.Fixpoint

/-! ### 1. Value-carrying reachability (`Body.ReachesWith` and `Body.RelOK`) -/

section RelRules

variable {σ : Signature} {α β : Type}

/-- A frame reachable from `b.entry` along reductions and reads whose replies satisfy `R`. -/
inductive Body.ReachesWith (R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop)
    (b : Body σ α) : b.Frame → Prop where
  | entry : Body.ReachesWith R b b.entry
  | reduce {f g} : Body.ReachesWith R b f → b.next f = .reduce g → Body.ReachesWith R b g
  | read {f k a res} {v : σ.Reply k} :
      Body.ReachesWith R b f → b.next f = .read k a res → R k a v → Body.ReachesWith R b (res v)

theorem Body.ReachesWith.mono {R R' : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {b : Body σ α} {f : b.Frame}
    (hR : ∀ k a v, R k a v → R' k a v) (h : Body.ReachesWith R b f) :
    Body.ReachesWith R' b f := by
  induction h with
  | entry => exact .entry
  | reduce _ hn ih => exact .reduce ih hn
  | read _ hn hr ih => exact .read ih hn (hR _ _ _ hr)

/-- Every read reachable under `R`-valid replies has an `A`-valid argument, and every reachable
`.done v` satisfies `Q v`. -/
def Body.RelOK (A : ∀ (k : σ.Site), σ.Arg k → Prop)
    (R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop)
    (Q : α → Prop) (b : Body σ α) : Prop :=
  (∀ f k a res, Body.ReachesWith R b f → b.next f = .read k a res → A k a) ∧
  (∀ f v, Body.ReachesWith R b f → b.next f = .done v → Q v)

theorem Body.RelOK.weaken {A A' : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {Q Q' : α → Prop} {b : Body σ α}
    (hA : ∀ k a, A k a → A' k a) (hQ : ∀ v, Q v → Q' v)
    (hb : Body.RelOK A R Q b) : Body.RelOK A' R Q' b :=
  ⟨fun f k a res hr hn => hA k a (hb.1 f k a res hr hn),
   fun f v hr hn => hQ v (hb.2 f v hr hn)⟩

theorem Body.RelOK.lift {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {Q : α → Prop} {r : Result α}
    (hr : ∀ v, r = ok v → Q v) :
    Body.RelOK A R Q (Body.lift r) := by
  constructor
  · intro f k a res _ hn
    cases r using Result.cases with
    | ret v => simp [Body.lift] at hn
    | vis e _ => simp [Body.lift] at hn
    | div => simp [Body.lift, Result.match.div] at hn
  · intro f v _ hn
    cases r using Result.cases with
    | ret w =>
      simp only [Body.lift, Result.match.ok] at hn
      cases hn
      exact hr v rfl
    | vis e _ => simp [Body.lift] at hn
    | div => simp [Body.lift, Result.match.div] at hn

private theorem reachesWith_read_some
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {k : σ.Site} {a : σ.Arg k} {f : (Body.read k a).Frame}
    (hreach : Body.ReachesWith R (Body.read k a) f) :
    ∀ w, f = some w → R k a w := by
  induction hreach with
  | entry => intro _ h; cases h
  | @reduce f0 _ _ hnx _ => intro _ _; cases f0 <;> simp [Body.read] at hnx
  | @read f0 k0 a0 res0 v0 _ hnx hv0 _ =>
    intro w hw
    cases f0 with
    | none =>
      simp only [Body.read] at hnx
      cases hnx
      cases hw
      exact hv0
    | some _ => simp [Body.read] at hnx

theorem Body.RelOK.read {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {k : σ.Site} {a : σ.Arg k} {Q : σ.Reply k → Prop}
    (ha : A k a) (hr : ∀ v, R k a v → Q v) :
    Body.RelOK A R Q (Body.read k a) := by
  constructor
  · intro f k' a' res _ hn
    cases f with
    | none =>
      simp only [Body.read] at hn
      cases hn
      exact ha
    | some _ => simp [Body.read] at hn
  · intro f v hreach hn
    cases f with
    | none => simp [Body.read] at hn
    | some w =>
      simp only [Body.read, Next.done.injEq] at hn
      subst hn
      exact hr w (reachesWith_read_some hreach w rfl)

private theorem Body.ReachesWith.bind_inv
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {b₁ : Body σ α} {b₂ : α → Body σ β} {f : (b₁.bind b₂).Frame}
    (h : Body.ReachesWith R (b₁.bind b₂) f) :
    match f with
    | .inl f₁ => Body.ReachesWith R b₁ f₁
    | .inr ⟨v, f₂⟩ => (∃ f₁, Body.ReachesWith R b₁ f₁ ∧ b₁.next f₁ = .done v) ∧ Body.ReachesWith R (b₂ v) f₂ := by
  induction h with
  | entry => exact .entry
  | @reduce f g _ hnx ih =>
    cases f with
    | inl f₁ =>
      change (b₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (b₂ v).entry⟩)) = .reduce g at hnx
      cases h₁ : b₁.next f₁ with
      | reduce f₁' => rw [h₁] at hnx; cases hnx; exact .reduce ih h₁
      | done v => rw [h₁] at hnx; cases hnx; exact ⟨⟨f₁, ih, h₁⟩, .entry⟩
      | _ => rw [h₁] at hnx; cases hnx
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((b₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .reduce g at hnx
      cases h₂ : (b₂ v).next f₂ with
      | reduce f₂' => rw [h₂] at hnx; cases hnx; exact ⟨ih.1, .reduce ih.2 h₂⟩
      | _ => rw [h₂] at hnx; cases hnx
  | @read f k a res w _ hnx hw ih =>
    cases f with
    | inl f₁ =>
      change (b₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (b₂ v).entry⟩)) = .read k a res at hnx
      cases h₁ : b₁.next f₁ with
      | read k' a' res' => rw [h₁] at hnx; cases hnx; exact .read ih h₁ hw
      | _ => rw [h₁] at hnx; cases hnx
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((b₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .read k a res at hnx
      cases h₂ : (b₂ v).next f₂ with
      | read k' a' res' => rw [h₂] at hnx; cases hnx; exact ⟨ih.1, .read ih.2 h₂ hw⟩
      | _ => rw [h₂] at hnx; cases hnx

theorem Body.RelOK.bind {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {Q₁ : α → Prop} {Q₂ : β → Prop}
    {b₁ : Body σ α} {b₂ : α → Body σ β}
    (h₁ : Body.RelOK A R Q₁ b₁)
    (h₂ : ∀ v, Q₁ v → Body.RelOK A R Q₂ (b₂ v)) :
    Body.RelOK A R Q₂ (b₁.bind b₂) := by
  constructor
  · intro f k a res hreach hnx
    have hinv := Body.ReachesWith.bind_inv hreach
    cases f with
    | inl f₁ =>
      change (b₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (b₂ v).entry⟩)) = .read k a res at hnx
      cases hn₁ : b₁.next f₁ with
      | read k' a' res' => rw [hn₁] at hnx; cases hnx; exact h₁.1 f₁ k a res' hinv hn₁
      | _ => rw [hn₁] at hnx; cases hnx
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((b₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .read k a res at hnx
      cases hn₂ : (b₂ v).next f₂ with
      | read k' a' res' =>
        rw [hn₂] at hnx; cases hnx
        obtain ⟨⟨f₁, hf₁, hdone⟩, hf₂⟩ := hinv
        exact (h₂ v (h₁.2 f₁ v hf₁ hdone)).1 f₂ k a res' hf₂ hn₂
      | _ => rw [hn₂] at hnx; cases hnx
  · intro f w hreach hnx
    have hinv := Body.ReachesWith.bind_inv hreach
    cases f with
    | inl f₁ =>
      dsimp only [Body.bind] at hnx
      cases hn₁ : b₁.next f₁ <;> rw [hn₁] at hnx <;> cases hnx
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      dsimp only [Body.bind] at hnx
      cases hn₂ : (b₂ v).next f₂ with
      | done w' =>
        rw [hn₂] at hnx; cases hnx
        obtain ⟨⟨f₁, hf₁, hdone⟩, hf₂⟩ := hinv
        exact (h₂ v (h₁.2 f₁ v hf₁ hdone)).2 f₂ w hf₂ hn₂
      | _ => rw [hn₂] at hnx; cases hnx

theorem Body.RelOK.dite {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {Q : α → Prop} {c : Prop} [Decidable c]
    {t : c → Body σ α} {e : ¬c → Body σ α}
    (ht : ∀ h, Body.RelOK A R Q (t h)) (he : ∀ h, Body.RelOK A R Q (e h)) :
    Body.RelOK A R Q (_root_.dite c t e) := by
  by_cases h : c
  · simp only [h, ↓reduceDIte]; exact ht h
  · simp only [h, ↓reduceDIte]; exact he h

theorem Body.RelOK.ite {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {Q : α → Prop} {c : Prop} [Decidable c]
    {t e : Body σ α}
    (ht : c → Body.RelOK A R Q t) (he : ¬c → Body.RelOK A R Q e) :
    Body.RelOK A R Q (_root_.ite c t e) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact he h

end RelRules

/-! ### 2. Mutual blocks (`MBody.ReachesWith`, `MBody.RelOK`, `Body.RelOK.mutual`) -/

section MRelRules

variable {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}

inductive MBody.ReachesWith
    (R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop)
    (OutOK : ∀ (i : I), Out i → Prop)
    (m : MBody σ I In Out α) : m.Frame → Prop where
  | entry : MBody.ReachesWith R OutOK m m.entry
  | reduce {f g} : MBody.ReachesWith R OutOK m f → m.next f = .reduce g → MBody.ReachesWith R OutOK m g
  | read {f k a res} {v : σ.Reply k} :
      MBody.ReachesWith R OutOK m f → m.next f = .read k a res → R k a v → MBody.ReachesWith R OutOK m (res v)
  | call {f j a res} {v : Out j} :
      MBody.ReachesWith R OutOK m f → m.next f = .call j a res → OutOK j v → MBody.ReachesWith R OutOK m (res v)

def MBody.RelOK
    (A : ∀ (k : σ.Site), σ.Arg k → Prop)
    (R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop)
    (InOK : ∀ (i : I), In i → Prop)
    (OutOK : ∀ (i : I), Out i → Prop)
    (Q : α → Prop)
    (m : MBody σ I In Out α) : Prop :=
  (∀ f k a res, MBody.ReachesWith R OutOK m f → m.next f = .read k a res → A k a) ∧
  (∀ f j a res, MBody.ReachesWith R OutOK m f → m.next f = .call j a res → InOK j a) ∧
  (∀ f v, MBody.ReachesWith R OutOK m f → m.next f = .done v → Q v)

private theorem MBody.ReachesWith.ofBody_inv
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {OutOK : ∀ (i : I), Out i → Prop}
    {b : Body σ α} {f : (MBody.ofBody (I := I) (In := In) (Out := Out) b).Frame}
    (h : MBody.ReachesWith R OutOK (MBody.ofBody (I := I) (In := In) (Out := Out) b) f) :
    Body.ReachesWith R b f := by
  induction h with
  | entry => exact .entry
  | @reduce f g _ hnx ih =>
    change (b.next f).toMNext = .reduce g at hnx
    cases h₀ : b.next f with
    | reduce f' => rw [h₀] at hnx; cases hnx; exact .reduce ih h₀
    | _ => rw [h₀] at hnx; cases hnx
  | @read f k a res v _ hnx hv ih =>
    change (b.next f).toMNext = .read k a res at hnx
    cases h₀ : b.next f with
    | read k' a' res' => rw [h₀] at hnx; cases hnx; exact .read ih h₀ hv
    | _ => rw [h₀] at hnx; cases hnx
  | @call f j a res v _ hnx _ _ =>
    change (b.next f).toMNext = .call j a res at hnx
    cases h₀ : b.next f <;> rw [h₀] at hnx <;> cases hnx

theorem MBody.RelOK.ofBody
    {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {InOK : ∀ (i : I), In i → Prop}
    {OutOK : ∀ (i : I), Out i → Prop}
    {Q : α → Prop} {b : Body σ α}
    (hb : Body.RelOK A R Q b) :
    MBody.RelOK A R InOK OutOK Q (MBody.ofBody (I := I) (In := In) (Out := Out) b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f k a res hr hn
    change (b.next f).toMNext = .read k a res at hn
    cases h₀ : b.next f with
    | read k' a' res' =>
      rw [h₀] at hn; cases hn
      exact hb.1 f k a res (MBody.ReachesWith.ofBody_inv hr) h₀
    | _ => rw [h₀] at hn; cases hn
  · intro f j a res _ hn
    change (b.next f).toMNext = .call j a res at hn
    cases h₀ : b.next f <;> rw [h₀] at hn <;> cases hn
  · intro f v hr hn
    change (b.next f).toMNext = .done v at hn
    cases h₀ : b.next f with
    | done v' =>
      rw [h₀] at hn; cases hn
      exact hb.2 f v (MBody.ReachesWith.ofBody_inv hr) h₀
    | _ => rw [h₀] at hn; cases hn

theorem MBody.RelOK.lift
    {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {InOK : ∀ (i : I), In i → Prop}
    {OutOK : ∀ (i : I), Out i → Prop}
    {Q : α → Prop} {r : Result α}
    (hr : ∀ v, r = ok v → Q v) :
    MBody.RelOK A R InOK OutOK Q (MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) r) :=
  MBody.RelOK.ofBody (Body.RelOK.lift hr)

theorem MBody.RelOK.read
    {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {InOK : ∀ (i : I), In i → Prop}
    {OutOK : ∀ (i : I), Out i → Prop}
    {k : σ.Site} {a : σ.Arg k} {Q : σ.Reply k → Prop}
    (ha : A k a) (hr : ∀ v, R k a v → Q v) :
    MBody.RelOK A R InOK OutOK Q (MBody.read (I := I) (In := In) (Out := Out) k a) :=
  MBody.RelOK.ofBody (Body.RelOK.read ha hr)

private theorem reachesWith_call_some
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {OutOK : ∀ (i : I), Out i → Prop}
    {j : I} {a : In j} {f : (MBody.call (σ := σ) (Out := Out) j a).Frame}
    (hr : MBody.ReachesWith R OutOK (MBody.call (σ := σ) (Out := Out) j a) f) :
    ∀ w, f = some w → OutOK j w := by
  induction hr with
  | entry => intro _ h; cases h
  | @reduce f0 _ _ hnx _ => intro _ _; cases f0 <;> simp [MBody.call] at hnx
  | @read f0 _ _ _ _ _ hnx _ _ => intro _ _; cases f0 <;> simp [MBody.call] at hnx
  | @call f0 j0 a0 res0 v0 _ hnx hv0 _ =>
    intro w hw
    cases f0 with
    | none =>
      simp only [MBody.call] at hnx
      cases hnx
      cases hw
      exact hv0
    | some _ => simp [MBody.call] at hnx

theorem MBody.RelOK.call
    {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {InOK : ∀ (i : I), In i → Prop}
    {OutOK : ∀ (i : I), Out i → Prop}
    {j : I} {a : In j} (ha : InOK j a) :
    MBody.RelOK A R InOK OutOK (OutOK j) (MBody.call (σ := σ) (Out := Out) j a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f _ _ _ _ hn; cases f <;> simp [MBody.call] at hn
  · intro f j' a' res _ hn
    cases f with
    | none =>
      simp only [MBody.call] at hn
      cases hn
      exact ha
    | some _ => simp [MBody.call] at hn
  · intro f v hr hn
    cases f with
    | none => simp [MBody.call] at hn
    | some w =>
      simp only [MBody.call, MNext.done.injEq] at hn
      subst hn
      exact reachesWith_call_some hr w rfl

private theorem MBody.ReachesWith.bind_inv
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {OutOK : ∀ (i : I), Out i → Prop}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β}
    {f : (m₁.bind m₂).Frame}
    (h : MBody.ReachesWith R OutOK (m₁.bind m₂) f) :
    match f with
    | .inl f₁ => MBody.ReachesWith R OutOK m₁ f₁
    | .inr ⟨v, f₂⟩ =>
      (∃ f₁, MBody.ReachesWith R OutOK m₁ f₁ ∧ m₁.next f₁ = .done v) ∧
      MBody.ReachesWith R OutOK (m₂ v) f₂ := by
  induction h with
  | entry => exact .entry
  | @reduce f g _ hnx ih =>
    cases f with
    | inl f₁ =>
      change (m₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (m₂ v).entry⟩)) = .reduce g at hnx
      cases h₁ : m₁.next f₁ with
      | reduce f₁' => rw [h₁] at hnx; cases hnx; exact .reduce ih h₁
      | done v => rw [h₁] at hnx; cases hnx; exact ⟨⟨f₁, ih, h₁⟩, .entry⟩
      | _ => rw [h₁] at hnx; cases hnx
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((m₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .reduce g at hnx
      cases h₂ : (m₂ v).next f₂ with
      | reduce f₂' => rw [h₂] at hnx; cases hnx; exact ⟨ih.1, .reduce ih.2 h₂⟩
      | _ => rw [h₂] at hnx; cases hnx
  | @read f k a res w _ hnx hw ih =>
    cases f with
    | inl f₁ =>
      change (m₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (m₂ v).entry⟩)) = .read k a res at hnx
      cases h₁ : m₁.next f₁ with
      | read k' a' res' => rw [h₁] at hnx; cases hnx; exact .read ih h₁ hw
      | _ => rw [h₁] at hnx; cases hnx
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((m₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .read k a res at hnx
      cases h₂ : (m₂ v).next f₂ with
      | read k' a' res' => rw [h₂] at hnx; cases hnx; exact ⟨ih.1, .read ih.2 h₂ hw⟩
      | _ => rw [h₂] at hnx; cases hnx
  | @call f j a res w _ hnx hw ih =>
    cases f with
    | inl f₁ =>
      change (m₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (m₂ v).entry⟩)) = .call j a res at hnx
      cases h₁ : m₁.next f₁ with
      | call j' a' res' => rw [h₁] at hnx; cases hnx; exact .call ih h₁ hw
      | _ => rw [h₁] at hnx; cases hnx
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((m₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .call j a res at hnx
      cases h₂ : (m₂ v).next f₂ with
      | call j' a' res' => rw [h₂] at hnx; cases hnx; exact ⟨ih.1, .call ih.2 h₂ hw⟩
      | _ => rw [h₂] at hnx; cases hnx

theorem MBody.RelOK.bind
    {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {InOK : ∀ (i : I), In i → Prop}
    {OutOK : ∀ (i : I), Out i → Prop}
    {Q₁ : α → Prop} {Q₂ : β → Prop}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β}
    (h₁ : MBody.RelOK A R InOK OutOK Q₁ m₁)
    (h₂ : ∀ v, Q₁ v → MBody.RelOK A R InOK OutOK Q₂ (m₂ v)) :
    MBody.RelOK A R InOK OutOK Q₂ (m₁.bind m₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f k a res hr hn
    have hinv := MBody.ReachesWith.bind_inv hr
    cases f with
    | inl f₁ =>
      change (m₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (m₂ v).entry⟩)) = .read k a res at hn
      cases hn₁ : m₁.next f₁ with
      | read k' a' res' => rw [hn₁] at hn; cases hn; exact h₁.1 f₁ k a res' hinv hn₁
      | _ => rw [hn₁] at hn; cases hn
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((m₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .read k a res at hn
      cases hn₂ : (m₂ v).next f₂ with
      | read k' a' res' =>
        rw [hn₂] at hn; cases hn
        obtain ⟨⟨f₁, hf₁, hd⟩, hf₂⟩ := hinv
        exact (h₂ v (h₁.2.2 f₁ v hf₁ hd)).1 f₂ k a res' hf₂ hn₂
      | _ => rw [hn₂] at hn; cases hn
  · intro f j a res hr hn
    have hinv := MBody.ReachesWith.bind_inv hr
    cases f with
    | inl f₁ =>
      change (m₁.next f₁).translate .inl (fun v => .reduce (.inr ⟨v, (m₂ v).entry⟩)) = .call j a res at hn
      cases hn₁ : m₁.next f₁ with
      | call j' a' res' => rw [hn₁] at hn; cases hn; exact h₁.2.1 f₁ j a res' hinv hn₁
      | _ => rw [hn₁] at hn; cases hn
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      change ((m₂ v).next f₂).translate (fun s => .inr ⟨v, s⟩) .done = .call j a res at hn
      cases hn₂ : (m₂ v).next f₂ with
      | call j' a' res' =>
        rw [hn₂] at hn; cases hn
        obtain ⟨⟨f₁, hf₁, hd⟩, hf₂⟩ := hinv
        exact (h₂ v (h₁.2.2 f₁ v hf₁ hd)).2.1 f₂ j a res' hf₂ hn₂
      | _ => rw [hn₂] at hn; cases hn
  · intro f w hr hn
    have hinv := MBody.ReachesWith.bind_inv hr
    cases f with
    | inl f₁ =>
      dsimp only [MBody.bind] at hn
      cases hn₁ : m₁.next f₁ <;> rw [hn₁] at hn <;> cases hn
    | inr p =>
      obtain ⟨v, f₂⟩ := p
      dsimp only [MBody.bind] at hn
      cases hn₂ : (m₂ v).next f₂ with
      | done w' =>
        rw [hn₂] at hn; cases hn
        obtain ⟨⟨f₁, hf₁, hd⟩, hf₂⟩ := hinv
        exact (h₂ v (h₁.2.2 f₁ v hf₁ hd)).2.2 f₂ w hf₂ hn₂
      | _ => rw [hn₂] at hn; cases hn

theorem MBody.RelOK.dite
    {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {InOK : ∀ (i : I), In i → Prop}
    {OutOK : ∀ (i : I), Out i → Prop}
    {Q : α → Prop} {c : Prop} [Decidable c]
    {t : c → MBody σ I In Out α} {e : ¬c → MBody σ I In Out α}
    (ht : ∀ h, MBody.RelOK A R InOK OutOK Q (t h))
    (he : ∀ h, MBody.RelOK A R InOK OutOK Q (e h)) :
    MBody.RelOK A R InOK OutOK Q (_root_.dite c t e) := by
  by_cases h : c
  · simp only [h, ↓reduceDIte]; exact ht h
  · simp only [h, ↓reduceDIte]; exact he h

theorem MBody.RelOK.ite
    {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {InOK : ∀ (i : I), In i → Prop}
    {OutOK : ∀ (i : I), Out i → Prop}
    {Q : α → Prop} {c : Prop} [Decidable c]
    {t e : MBody σ I In Out α}
    (ht : c → MBody.RelOK A R InOK OutOK Q t)
    (he : ¬c → MBody.RelOK A R InOK OutOK Q e) :
    MBody.RelOK A R InOK OutOK Q (_root_.ite c t e) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact he h

private def Cont.ReachesWith {M : ∀ i, In i → MBody σ I In Out (Out i)}
    (R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop)
    (InOK : ∀ (i : I), In i → Prop)
    (OutOK : ∀ (i : I), Out i → Prop) {i₀ : I} :
    ∀ {c : I}, Cont M i₀ c → Prop
  | _, .nil => True
  | _, .cons (caller := caller) (arg := arg) res tail =>
    InOK caller arg ∧
    (∀ v, OutOK _ v → MBody.ReachesWith R OutOK (M caller arg) (res v)) ∧
    Cont.ReachesWith R InOK OutOK tail

private theorem Body.ReachesWith.mutual_inv
    {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {InOK : ∀ (i : I), In i → Prop}
    {OutOK : ∀ (i : I), Out i → Prop}
    {M : ∀ i, In i → MBody σ I In Out (Out i)}
    (hM : ∀ i x, InOK i x → MBody.RelOK A R InOK OutOK (OutOK i) (M i x))
    {i₀ : I} {x₀ : In i₀} (hx₀ : InOK i₀ x₀)
    {f : (Body.mutual M i₀ x₀).Frame}
    (h : Body.ReachesWith R (Body.mutual M i₀ x₀) f) :
    InOK f.cur f.arg ∧
    MBody.ReachesWith R OutOK (M f.cur f.arg) f.frame ∧
    Cont.ReachesWith R InOK OutOK f.cont := by
  induction h with
  | entry => exact ⟨hx₀, .entry, trivial⟩
  | @reduce f g _ hnx ih =>
    obtain ⟨cur, arg, fr, cont⟩ := f
    obtain ⟨harg, hfr, hcont⟩ := ih
    simp only [Body.mutual] at hnx
    cases h₀ : (M cur arg).next fr with
    | reduce f' => rw [h₀] at hnx; cases hnx; exact ⟨harg, .reduce hfr h₀, hcont⟩
    | call j a' res =>
      rw [h₀] at hnx; cases hnx
      have ha' := (hM cur arg harg).2.1 fr j a' res hfr h₀
      exact ⟨ha', .entry, ⟨harg, fun v hv => .call hfr h₀ hv, hcont⟩⟩
    | done v =>
      rw [h₀] at hnx
      cases cont with
      | nil => simp at hnx
      | cons res tail =>
        cases hnx
        have hv := (hM cur arg harg).2.2 fr v hfr h₀
        exact ⟨hcont.1, hcont.2.1 v hv, hcont.2.2⟩
    | _ => simp [h₀] at hnx
  | @read f k a res w _ hnx hw ih =>
    obtain ⟨cur, arg, fr, cont⟩ := f
    obtain ⟨harg, hfr, hcont⟩ := ih
    simp only [Body.mutual] at hnx
    cases h₀ : (M cur arg).next fr with
    | read s a' res' =>
      rw [h₀] at hnx; cases hnx
      exact ⟨harg, .read hfr h₀ hw, hcont⟩
    | done v =>
      simp only [h₀] at hnx
      cases cont <;> simp at hnx
    | _ => simp [h₀] at hnx

theorem Body.RelOK.block
    {A : ∀ (k : σ.Site), σ.Arg k → Prop}
    {R : ∀ (k : σ.Site), σ.Arg k → σ.Reply k → Prop}
    {InOK : ∀ (i : I), In i → Prop}
    {OutOK : ∀ (i : I), Out i → Prop}
    {M : ∀ i, In i → MBody σ I In Out (Out i)}
    (hM : ∀ i x, InOK i x → MBody.RelOK A R InOK OutOK (OutOK i) (M i x))
    (i₀ : I) (x₀ : In i₀) (hx₀ : InOK i₀ x₀) :
    Body.RelOK A R (OutOK i₀) (Body.mutual M i₀ x₀) := by
  constructor
  · intro f k a res hr hn
    obtain ⟨cur, arg, fr, cont⟩ := f
    obtain ⟨harg, hfr, _⟩ := Body.ReachesWith.mutual_inv hM hx₀ hr
    simp only [Body.mutual] at hn
    cases h₀ : (M cur arg).next fr with
    | read s a' res' =>
      rw [h₀] at hn; cases hn
      exact (hM cur arg harg).1 fr k a res' hfr h₀
    | done v =>
      simp only [h₀] at hn
      cases cont <;> simp at hn
    | _ => simp [h₀] at hn
  · intro f v hr hn
    obtain ⟨cur, arg, fr, cont⟩ := f
    obtain ⟨harg, hfr, _⟩ := Body.ReachesWith.mutual_inv hM hx₀ hr
    simp only [Body.mutual] at hn
    cases h₀ : (M cur arg).next fr with
    | done w =>
      simp only [h₀] at hn
      cases cont with
      | nil =>
        cases hn
        exact (hM i₀ arg harg).2.2 fr v hfr h₀
      | cons _ _ => simp at hn
    | _ => simp [h₀] at hn

end MRelRules

/-! ### 3. Polymorphic container combinators and the 36 `Types.lean` value predicates -/

/-- Any predicate on `storage.page_cache.Pages T` (uniform across record element types `T`). -/
abbrev PagesPred := ∀ {T : Type}, storage.page_cache.Pages T → Prop

def OptionOK.{u} {α : Type u} (Q : α → Prop) : Option α → Prop
  | none => True
  | some x => Q x

def ListOK {α : Type} (Q : α → Prop) (xs : List α) : Prop :=
  ∀ x ∈ xs, Q x

def VecOK {α : Type} (Q : α → Prop) (v : alloc.vec.Vec α) : Prop :=
  ∀ x ∈ v.val, Q x

def SliceOK {α : Type} (Q : α → Prop) (s : Slice α) : Prop :=
  ∀ x ∈ s.val, Q x

def ProdOK.{u, v} {α : Type u} {β : Type v} (Q₁ : α → Prop) (Q₂ : β → Prop) (p : α × β) : Prop :=
  Q₁ p.1 ∧ Q₂ p.2

def ProdFstOK.{u, v} {α : Type u} {β : Type v} (Q₁ : α → Prop) (p : α × β) : Prop :=
  Q₁ p.1

def ProdSndOK.{u, v} {α : Type u} {β : Type v} (Q₂ : β → Prop) (p : α × β) : Prop :=
  Q₂ p.2

def SumOK.{u, v} {α : Type u} {β : Type v} (Q₁ : α → Prop) (Q₂ : β → Prop) : Sum α β → Prop
  | .inl a => Q₁ a
  | .inr b => Q₂ b

def ResultOK.{u} {α : Type u} (Q : α → Prop) (r : Result α) : Prop :=
  ∀ v, r = ok v → Q v

def CoreResultOK.{u, v} {α : Type u} {ε : Type v} (Q₁ : α → Prop) (Q₂ : ε → Prop) : core.result.Result α ε → Prop
  | .Ok a => Q₁ a
  | .Err e => Q₂ e

def ErrorAstOK.{u} {E : Type u} (Q : E → Prop) : error_ast.Error E → Prop
  | .Invalid e => Q e
  | .Unsupported e => Q e
  | .Internal e => Q e

def FunOK.{u, v} {α : Type u} {β : Type v} (Q₁ : α → Prop) (Q₂ : β → Prop) (f : α → β) : Prop :=
  ∀ a, Q₁ a → Q₂ (f a)

/-! #### The 36 `Types.lean` types containing `Pages` -/

def FlatOK (P : PagesPred) {T : Type} (x : storage.Flat T) : Prop :=
  OptionOK P x.pages

def BaseOK (P : PagesPred) {T : Type} (x : storage.Base T) : Prop :=
  OptionOK (FlatOK P) x.flat

def FlatMapOK (P : PagesPred) {K V : Type} (x : storage.FlatMap K V) : Prop :=
  BaseOK P x.entries

def MapOK (P : PagesPred) {K V : Type} (x : storage.Map K V) : Prop :=
  OptionOK (FlatMapOK P) x.flat

def VacantEntryOK (P : PagesPred) {K V : Type} : storage.VacantEntry K V → Prop
  | .Local _ => True
  | .Overlay m _ => MapOK P m

def EntryOK (P : PagesPred) {K V : Type} : storage.Entry K V → Prop
  | .Occupied _ => True
  | .Vacant v => VacantEntryOK P v

def ArenaOK (P : PagesPred) {T : Type} (x : verified_arena.Arena T) : Prop :=
  BaseOK P x.base

def InternerOK (P : PagesPred) {K V : Type} (x : verified_interner.Interner K V) : Prop :=
  MapOK P x.base

def UniversesOK (P : PagesPred) (x : term.Universes) : Prop :=
  ArenaOK P x.levels ∧ InternerOK P x.map

def TermHintsOK (P : PagesPred) (x : scope_backend.TermHints) : Prop :=
  InternerOK P x.heads ∧ InternerOK P x.previous

def StorageOK (P : PagesPred) (x : scope_backend.Storage) : Prop :=
  ArenaOK P x.packed ∧ ArenaOK P x.extra ∧ ArenaOK P x.level_args ∧
  ArenaOK P x.wide_masks ∧ ArenaOK P x.nats ∧ ArenaOK P x.strs ∧
  ArenaOK P x.free_bounds ∧ TermHintsOK P x.hints

def StorageViewOK (P : PagesPred) (x : scope_backend.StorageView) : Prop :=
  StorageOK P x.storage

def FrozenStorageOK (P : PagesPred) (x : scope_backend.FrozenStorage) : Prop :=
  BaseOK P x.packed ∧ BaseOK P x.extra ∧ BaseOK P x.level_args ∧
  BaseOK P x.wide_masks ∧ BaseOK P x.nats ∧ BaseOK P x.strs ∧
  BaseOK P x.free_bounds

def TermsOK (P : PagesPred) (x : term.Terms) : Prop :=
  StorageOK P x.scope ∧ UniversesOK P x.u

def TermFrozenOK (P : PagesPred) (x : term.Frozen) : Prop :=
  BaseOK P x.packed ∧ BaseOK P x.extra

def EnvironmentOK (P : PagesPred) (x : env.Environment) : Prop :=
  MapOK P x.decls ∧ ArenaOK P x.names ∧ MapOK P x.name_map ∧
  ArenaOK P x.name_keys ∧ MapOK P x.name_intern

def SavedDeclsOK (P : PagesPred) (x : env.SavedDecls) : Prop :=
  OptionOK (MapOK P) x.map

def ModuleViewsOK (P : PagesPred) (x : parse.views.ModuleViews) : Prop :=
  MapOK P x.modules ∧ MapOK P x.ordinals_by_name ∧ BaseOK P x.names ∧
  BaseOK P x.parents ∧ BaseOK P x.closures ∧ MapOK P x.native_modules ∧
  MapOK P x.native_indices ∧ MapOK P x.artifacts ∧ BaseOK P x.identities ∧
  MapOK P x.copies ∧ MapOK P x.copy_of ∧ BaseOK P x.repeated ∧
  MapOK P x.local ∧ MapOK P x.minted

def FrozenOK (P : PagesPred) (x : snapshot.thaw.Frozen) : Prop :=
  FrozenStorageOK P x.storage ∧ BaseOK P x.levels ∧ MapOK P x.level_map ∧
  BaseOK P x.names ∧ BaseOK P x.name_keys ∧ MapOK P x.name_map ∧
  MapOK P x.name_intern ∧ MapOK P x.decls ∧ ModuleViewsOK P x.views

def ErrorStorageOK (P : PagesPred) (x : error.Storage) : Prop :=
  TermsOK P x.terms

def ErrorDetailsOK (P : PagesPred) (x : error.Details) : Prop :=
  OptionOK (ErrorStorageOK P) x.storage

def ErrorImporterOK (P : PagesPred) (x : error.Importer) : Prop :=
  TermsOK P x.source ∧ TermsOK P x.target

def DiagnosticKindOK (P : PagesPred) : nbe.diagnostic.DiagnosticKind → Prop
  | .FunExpected _ e => ErrorAstOK (ErrorDetailsOK P) e
  | .InvalidProj _ e => ErrorAstOK (ErrorDetailsOK P) e
  | _ => True

def PendingDiagnosticOK (P : PagesPred) (x : nbe.diagnostic.PendingDiagnostic) : Prop :=
  DiagnosticKindOK P x.kind

def NbeFailureOK (P : PagesPred) : nbe.Failure → Prop
  | .Error e => ErrorAstOK (ErrorDetailsOK P) e
  | .Diagnostic d => PendingDiagnosticOK P d

def StoreOK (P : PagesPred) (x : nbe.Store) : Prop :=
  UniversesOK P x.u

def ViewOK (P : PagesPred) (x : nbe.View) : Prop :=
  TermsOK P x.t ∧ StoreOK P x.s ∧ EnvironmentOK P x.env

def EngineOK (P : PagesPred) (x : nbe.Engine) : Prop :=
  TermsOK P x.t ∧ EnvironmentOK P x.env ∧ StoreOK P x.s ∧ OptionOK (NbeFailureOK P) x.failure

def VerifierOK (P : PagesPred) (x : native.Verifier) : Prop :=
  EngineOK P x.en

def CheckerOK (P : PagesPred) (x : check.Checker) : Prop :=
  EngineOK P x.en

def DependencyWalkOK (P : PagesPred) (x : inductive.dependencies.DependencyWalk) : Prop :=
  TermsOK P x.terms

def BatchOK (P : PagesPred) (x : parse.Batch) : Prop :=
  EnvironmentOK P x.env

def InputOK (P : PagesPred) (x : parse.Input) : Prop :=
  TermsOK P x.t ∧ EnvironmentOK P x.env ∧ VecOK (StoreOK P) x.stores ∧ ModuleViewsOK P x.views

def RecheckStateOK (P : PagesPred) (x : parse.RecheckState) : Prop :=
  TermsOK P x.terms ∧ StoreOK P x.store ∧ BatchOK P x.batch

def WorkOK (P : PagesPred) (x : parse.Work) : Prop :=
  TermsOK P x.terms ∧ EnvironmentOK P x.env ∧ StoreOK P x.store

def WorkerStateOK (P : PagesPred) {R : Type} (x : parse.WorkerState R) : Prop :=
  TermsOK P x.terms ∧ StoreOK P x.store ∧ EnvironmentOK P x.env

def EncoderOK (P : PagesPred) (x : parse.artifact.arena.Encoder) : Prop :=
  InputOK P x.input

def TaskOK (P : PagesPred) : parse.checkers.Task → Prop
  | .Check w _ => WorkOK P w

def WorkerValueOK (P : PagesPred) (x : WorkerValue) : Prop :=
  CoreResultOK (fun _ => True) (ProdSndOK (ErrorAstOK (ErrorDetailsOK P))) x.1 ∧
  StoreOK P x.2.1

def MsgOK (P : PagesPred) : (k : MessageKind) → k.Msg → Prop
  | .task, t => TaskOK P t
  | .result, r => WorkerValueOK P r

/-! ### 4. Monotonicity in `PagesPred` -/

/-- Pointwise implication between page-cache predicates. -/
def PagesPred.Le (P Q : PagesPred) : Prop :=
  ∀ {T : Type} (p : storage.page_cache.Pages T), P p → Q p

theorem OptionOK.mono {α : Type} {Q₁ Q₂ : α → Prop} (h : ∀ x, Q₁ x → Q₂ x) :
    ∀ {o : Option α}, OptionOK Q₁ o → OptionOK Q₂ o
  | none, _ => trivial
  | some x, hx => h x hx

theorem VecOK.mono {α : Type} {Q₁ Q₂ : α → Prop} (h : ∀ x, Q₁ x → Q₂ x)
    {v : alloc.vec.Vec α} (hv : VecOK Q₁ v) : VecOK Q₂ v :=
  fun x hx => h x (hv x hx)

theorem FlatOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {T : Type} {x : storage.Flat T}
    (hx : FlatOK P x) : FlatOK Q x :=
  OptionOK.mono (fun p hp => h p hp) hx

theorem BaseOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {T : Type} {x : storage.Base T}
    (hx : BaseOK P x) : BaseOK Q x :=
  OptionOK.mono (fun _ => FlatOK.mono h) hx

theorem FlatMapOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {K V : Type}
    {x : storage.FlatMap K V} (hx : FlatMapOK P x) : FlatMapOK Q x :=
  BaseOK.mono h hx

theorem MapOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {K V : Type}
    {x : storage.Map K V} (hx : MapOK P x) : MapOK Q x :=
  OptionOK.mono (fun _ => FlatMapOK.mono h) hx

theorem ArenaOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {T : Type}
    {x : verified_arena.Arena T} (hx : ArenaOK P x) : ArenaOK Q x :=
  BaseOK.mono h hx

theorem InternerOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {K V : Type}
    {x : verified_interner.Interner K V} (hx : InternerOK P x) : InternerOK Q x :=
  MapOK.mono h hx

theorem UniversesOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : term.Universes}
    (hx : UniversesOK P x) : UniversesOK Q x :=
  ⟨ArenaOK.mono h hx.1, InternerOK.mono h hx.2⟩

theorem TermHintsOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : scope_backend.TermHints}
    (hx : TermHintsOK P x) : TermHintsOK Q x :=
  ⟨InternerOK.mono h hx.1, InternerOK.mono h hx.2⟩

theorem StorageOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : scope_backend.Storage}
    (hx : StorageOK P x) : StorageOK Q x :=
  ⟨ArenaOK.mono h hx.1, ArenaOK.mono h hx.2.1, ArenaOK.mono h hx.2.2.1,
   ArenaOK.mono h hx.2.2.2.1, ArenaOK.mono h hx.2.2.2.2.1, ArenaOK.mono h hx.2.2.2.2.2.1,
   ArenaOK.mono h hx.2.2.2.2.2.2.1, TermHintsOK.mono h hx.2.2.2.2.2.2.2⟩

theorem FrozenStorageOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q)
    {x : scope_backend.FrozenStorage} (hx : FrozenStorageOK P x) : FrozenStorageOK Q x :=
  ⟨BaseOK.mono h hx.1, BaseOK.mono h hx.2.1, BaseOK.mono h hx.2.2.1,
   BaseOK.mono h hx.2.2.2.1, BaseOK.mono h hx.2.2.2.2.1, BaseOK.mono h hx.2.2.2.2.2.1,
   BaseOK.mono h hx.2.2.2.2.2.2⟩

theorem TermsOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : term.Terms}
    (hx : TermsOK P x) : TermsOK Q x :=
  ⟨StorageOK.mono h hx.1, UniversesOK.mono h hx.2⟩

theorem EnvironmentOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : env.Environment}
    (hx : EnvironmentOK P x) : EnvironmentOK Q x :=
  ⟨MapOK.mono h hx.1, ArenaOK.mono h hx.2.1, MapOK.mono h hx.2.2.1,
   ArenaOK.mono h hx.2.2.2.1, MapOK.mono h hx.2.2.2.2⟩

theorem ModuleViewsOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q)
    {x : parse.views.ModuleViews} (hx : ModuleViewsOK P x) : ModuleViewsOK Q x :=
  ⟨MapOK.mono h hx.1, MapOK.mono h hx.2.1, BaseOK.mono h hx.2.2.1,
   BaseOK.mono h hx.2.2.2.1, BaseOK.mono h hx.2.2.2.2.1, MapOK.mono h hx.2.2.2.2.2.1,
   MapOK.mono h hx.2.2.2.2.2.2.1, MapOK.mono h hx.2.2.2.2.2.2.2.1,
   BaseOK.mono h hx.2.2.2.2.2.2.2.2.1, MapOK.mono h hx.2.2.2.2.2.2.2.2.2.1,
   MapOK.mono h hx.2.2.2.2.2.2.2.2.2.2.1, BaseOK.mono h hx.2.2.2.2.2.2.2.2.2.2.2.1,
   MapOK.mono h hx.2.2.2.2.2.2.2.2.2.2.2.2.1, MapOK.mono h hx.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem FrozenOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : snapshot.thaw.Frozen}
    (hx : FrozenOK P x) : FrozenOK Q x :=
  ⟨FrozenStorageOK.mono h hx.1, BaseOK.mono h hx.2.1, MapOK.mono h hx.2.2.1,
   BaseOK.mono h hx.2.2.2.1, BaseOK.mono h hx.2.2.2.2.1, MapOK.mono h hx.2.2.2.2.2.1,
   MapOK.mono h hx.2.2.2.2.2.2.1, MapOK.mono h hx.2.2.2.2.2.2.2.1,
   ModuleViewsOK.mono h hx.2.2.2.2.2.2.2.2⟩

theorem StoreOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : nbe.Store}
    (hx : StoreOK P x) : StoreOK Q x :=
  UniversesOK.mono h hx

theorem BatchOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : parse.Batch}
    (hx : BatchOK P x) : BatchOK Q x :=
  EnvironmentOK.mono h hx

theorem InputOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : parse.Input}
    (hx : InputOK P x) : InputOK Q x :=
  ⟨TermsOK.mono h hx.1, EnvironmentOK.mono h hx.2.1,
   VecOK.mono (fun _ => StoreOK.mono h) hx.2.2.1, ModuleViewsOK.mono h hx.2.2.2⟩

theorem RecheckStateOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : parse.RecheckState}
    (hx : RecheckStateOK P x) : RecheckStateOK Q x :=
  ⟨TermsOK.mono h hx.1, StoreOK.mono h hx.2.1, BatchOK.mono h hx.2.2⟩

theorem WorkOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : parse.Work}
    (hx : WorkOK P x) : WorkOK Q x :=
  ⟨TermsOK.mono h hx.1, EnvironmentOK.mono h hx.2.1, StoreOK.mono h hx.2.2⟩

theorem WorkerStateOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {R : Type}
    {x : parse.WorkerState R} (hx : WorkerStateOK P x) : WorkerStateOK Q x :=
  ⟨TermsOK.mono h hx.1, StoreOK.mono h hx.2.1, EnvironmentOK.mono h hx.2.2⟩

theorem TaskOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) :
    ∀ {x : parse.checkers.Task}, TaskOK P x → TaskOK Q x
  | .Check _ _, hx => WorkOK.mono h hx

theorem ErrorAstOK.mono {E : Type} {Q₁ Q₂ : E → Prop} (h : ∀ x, Q₁ x → Q₂ x) :
    ∀ {e : error_ast.Error E}, ErrorAstOK Q₁ e → ErrorAstOK Q₂ e
  | .Invalid _, hx => h _ hx
  | .Unsupported _, hx => h _ hx
  | .Internal _, hx => h _ hx

theorem ErrorStorageOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : error.Storage}
    (hx : ErrorStorageOK P x) : ErrorStorageOK Q x :=
  TermsOK.mono h hx

theorem ErrorDetailsOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : error.Details}
    (hx : ErrorDetailsOK P x) : ErrorDetailsOK Q x :=
  OptionOK.mono (fun _ => ErrorStorageOK.mono h) hx

theorem WorkerValueOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) {x : WorkerValue}
    (hx : WorkerValueOK P x) : WorkerValueOK Q x :=
  ⟨match x.1, hx.1 with
   | .Ok _, _ => trivial
   | .Err _, he => ErrorAstOK.mono (fun _ => ErrorDetailsOK.mono h) he,
   StoreOK.mono h hx.2⟩

theorem MsgOK.mono {P Q : PagesPred} (h : PagesPred.Le P Q) :
    ∀ {k : MessageKind} {x : k.Msg}, MsgOK P k x → MsgOK Q k x
  | .task, _, hx => TaskOK.mono h hx
  | .result, _, hx => WorkerValueOK.mono h hx

end Leap.Host.PagesRel
