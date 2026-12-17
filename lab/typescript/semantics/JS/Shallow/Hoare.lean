import JS.Shallow.Model

/-!
# Loop invariants of models

The obligations of a loop's `@invariant` tags are stated over the loop's pieces: its test `c`, its
body `b`, its measure `μ` and, for a `for` loop, its update `u`. `LoopStep` says that from a state
of the invariant the test is defined, and when it holds the body runs without getting stuck or
leaving by a labelled `break` or `continue`, either to a state of the invariant with a smaller
measure or out of the loop. `whileLoop_inv` and `forLoop_inv` give the loop's outcome from these
facts: `LoopExit`.
-/

namespace JS.Shallow

namespace SM

variable {σ ρ : Type}

/-- An iteration of `while (c) b` from a state of the invariant `I`. -/
def LoopStep (c : σ → Option Bool) (b : SM σ ρ Unit) (μ : σ → Nat) (I : σ → Prop) (s : σ) : Prop :=
  match c s with
  | some true =>
    match b s with
    | .ok () s' | .cont none s' => I s' ∧ μ s' < μ s
    | .brk none _ | .ret _ _ => True
    | _ => False
  | some false => True
  | none => False

/-- An iteration of `for (; c; u) b` from a state of the invariant `I`. -/
def ForStep (c : σ → Option Bool) (u b : SM σ ρ Unit) (μ : σ → Nat) (I : σ → Prop) (s : σ) : Prop :=
  match c s with
  | some true =>
    match b s with
    | .ok () s' | .cont none s' =>
      match u s' with
      | .ok () s'' => I s'' ∧ μ s'' < μ s
      | _ => False
    | .brk none _ | .ret _ _ => True
    | _ => False
  | some false => True
  | none => False

/-- The outcome `r` of a loop from a state of the invariant: a normal completion at a state of
the invariant whose test is false or by a `break` of the body, or a `return` of the body, each
from a state of the invariant whose test holds. -/
def LoopExit (c : σ → Option Bool) (b : SM σ ρ Unit) (I : σ → Prop) : Res σ ρ Unit → Prop
  | .ok () s' => (I s' ∧ c s' = some false) ∨ ∃ s₀, I s₀ ∧ c s₀ = some true ∧ b s₀ = .brk none s'
  | .ret v s' => ∃ s₀, I s₀ ∧ c s₀ = some true ∧ b s₀ = .ret v s'
  | _ => False

/-- A loop exit carrying the predicate established by a breaking branch. -/
def LoopExitWithBreak (c : σ → Option Bool) (b : SM σ ρ Unit) (I B : σ → Prop) : Res σ ρ Unit → Prop
  | .ok () s' => (I s' ∧ c s' = some false) ∨ ∃ s₀, I s₀ ∧ c s₀ = some true ∧ b s₀ = .brk none s' ∧ B s'
  | .ret v s' => ∃ s₀, I s₀ ∧ c s₀ = some true ∧ b s₀ = .ret v s'
  | _ => False

/-- Attaches a proved breaking-branch fact to the invariant-based exit. -/
theorem LoopExit.withBreak {c : σ → Option Bool} {b : SM σ ρ Unit} {I B : σ → Prop}
    {r : Res σ ρ Unit} (h : LoopExit c b I r)
    (hb : ∀ s s', b s = .brk none s' → B s') : LoopExitWithBreak c b I B r := by
  cases r with
  | ok a s =>
    rcases h with h | ⟨s₀, hI, hc, he⟩
    · exact .inl h
    · exact .inr ⟨s₀, hI, hc, he, hb s₀ s he⟩
  | ret v s => exact h
  | _ => exact h

/-- A loop whose body cannot break or return finishes at a false test with its invariant. -/
theorem LoopExit.normal {c : σ → Option Bool} {b : SM σ ρ Unit} {I : σ → Prop}
    {r : Res σ ρ Unit} (h : LoopExit c b I r)
    (hb : ∀ s s' label, (b s = .brk label s') = False)
    (hr : ∀ s s' value, (b s = .ret value s') = False) :
    ∃ s, r = .ok () s ∧ I s ∧ c s = some false := by
  cases r with
  | ok u s =>
    rcases h with h | ⟨s₀, _, _, he⟩
    · exact ⟨s, rfl, h⟩
    · rw [hb] at he
      contradiction
  | ret value s =>
    obtain ⟨s₀, _, _, he⟩ := h
    rw [hr] at he
    contradiction
  | _ => exact h.elim

theorem whileLoop_inv {c : σ → Option Bool} {b : SM σ ρ Unit} {μ : σ → Nat} {I : σ → Prop}
    (h : ∀ s, I s → LoopStep c b μ I s) : ∀ s, I s → LoopExit c b I (whileLoop [] μ (lift c) b s) := by
  intro s
  induction hn : μ s using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro hI
    have hs := h s hI
    rw [whileLoop_eq]
    unfold LoopStep at hs
    cases hc : c s with
    | none => rw [hc] at hs; exact hs.elim
    | some v =>
      rw [hc] at hs
      cases v with
      | false =>
        simp only [lift, hc]
        exact .inl ⟨hI, hc⟩
      | true =>
        simp only [lift, hc]
        cases hb : b s with
        | stuck => rw [hb] at hs; exact hs.elim
        | ok u s' =>
          rw [hb] at hs
          obtain ⟨hI', hlt⟩ := hs
          simp only [afterBody, hlt, ↓reduceIte]
          exact ih _ (hn ▸ hlt) s' rfl hI'
        | cont l s' =>
          cases l with
          | none =>
            rw [hb] at hs
            obtain ⟨hI', hlt⟩ := hs
            simp only [afterBody, continues, hlt, ↓reduceIte]
            exact ih _ (hn ▸ hlt) s' rfl hI'
          | some l => rw [hb] at hs; exact hs.elim
        | brk l s' =>
          cases l with
          | none =>
            simp only [afterBody]
            exact .inr ⟨s, hI, hc, hb⟩
          | some l => rw [hb] at hs; exact hs.elim
        | ret r s' =>
          simp only [afterBody]
          exact ⟨s, hI, hc, hb⟩

theorem forLoop_inv {c : σ → Option Bool} {u b : SM σ ρ Unit} {μ : σ → Nat} {I : σ → Prop}
    (h : ∀ s, I s → ForStep c u b μ I s) : ∀ s, I s → LoopExit c b I (forLoop [] μ (lift c) u b s) := by
  intro s
  induction hn : μ s using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro hI
    have hs := h s hI
    rw [forLoop_eq]
    unfold ForStep at hs
    cases hc : c s with
    | none => simp only [hc] at hs
    | some v =>
      simp only [hc] at hs
      cases v with
      | false =>
        simp only [lift, hc]
        exact .inl ⟨hI, hc⟩
      | true =>
        simp only [lift, hc]
        have next : ∀ s', I s' → μ s' < μ s → LoopExit c b I (forLoop [] μ (lift c) u b s') :=
          fun s' hI' hlt => ih _ (hn ▸ hlt) s' rfl hI'
        have step : ∀ s', (match u s' with | .ok () s'' => I s'' ∧ μ s'' < μ s | _ => False) →
            LoopExit c b I (match u s' with
              | .ok () s₃ => if μ s₃ < μ s then forLoop [] μ (lift c) u b s₃ else .stuck
              | .brk l s₃ => .brk l s₃
              | .cont l s₃ => .cont l s₃
              | .ret r s₃ => .ret r s₃
              | .stuck => .stuck) := by
          intro s' hu
          cases hu' : u s' with
          | ok y s'' => rw [hu'] at hu; obtain ⟨hI', hlt⟩ := hu; simp only [hlt, ↓reduceIte]; exact next s'' hI' hlt
          | _ => rw [hu'] at hu; exact hu.elim
        cases hb : b s with
        | stuck => simp only [hb] at hs
        | ok x s' =>
          simp only [hb] at hs
          exact step s' hs
        | cont l s' =>
          cases l with
          | none =>
            simp only [hb] at hs
            simp only [afterBody, continues, ↓reduceIte]
            exact step s' hs
          | some l => simp only [hb] at hs
        | brk l s' =>
          cases l with
          | none =>
            simp only [afterBody]
            exact .inr ⟨s, hI, hc, hb⟩
          | some l => simp only [hb] at hs
        | ret r s' =>
          simp only [afterBody]
          exact ⟨s, hI, hc, hb⟩

/-- One iteration of an array iterator, including preservation of its pinned array. -/
def ForOfStep {α : Type} [DecidableEq α] (get : σ → Array α) (set : σ → α → σ)
    (b : SM σ ρ Unit) (I : Nat → σ → Prop) (i : Nat) (s : σ) : Prop :=
  if h : i < (get s).size then
    match b (set s (get s)[i]) with
    | .ok () s' | .cont none s' => get s' = get s ∧ I (i + 1) s'
    | .brk none s' | .ret _ s' => get s' = get s
    | _ => False
  else True

/-- An iterator finishes after consuming its array, or exits through its body's break or return. -/
def ForOfExit {α : Type} [DecidableEq α] (get : σ → Array α) (set : σ → α → σ)
    (b : SM σ ρ Unit) (I : Nat → σ → Prop) : Res σ ρ Unit → Prop
  | .ok () s' => (∃ i, I i s' ∧ i = (get s').size) ∨
      ∃ i s, I i s ∧ ∃ h : i < (get s).size, b (set s (get s)[i]) = .brk none s'
  | .ret v s' => ∃ i s, I i s ∧ ∃ h : i < (get s).size, b (set s (get s)[i]) = .ret v s'
  | _ => False

theorem forOf_inv {α : Type} [DecidableEq α] {get : σ → Array α} {set : σ → α → σ}
    {b : SM σ ρ Unit} {I : Nat → σ → Prop}
    (h : ∀ i s, I i s → i ≤ (get s).size ∧ ForOfStep get set b I i s) :
    ∀ i s, I i s → ForOfExit get set b I (forOf [] get set b i s) := by
  intro i s
  induction hn : (get s).size - i using Nat.strongRecOn generalizing i s with
  | _ n ih =>
    intro hI
    obtain ⟨hbound, hs⟩ := h i s hI
    rw [forOf_eq]
    by_cases hi : i < (get s).size
    · simp only [hi, ↓reduceDIte, ForOfStep] at hs ⊢
      cases hb : b (set s (get s)[i]) with
      | stuck => simp [hb] at hs
      | ok u s' =>
        obtain ⟨heq, hI'⟩ := by simpa [hb] using hs
        simp only [keepsArr, heq, decide_true, ↓reduceIte, afterBody]
        exact ih _ (by rw [heq]; omega) (i + 1) s' rfl hI'
      | cont l s' =>
        cases l with
        | some l => simp [hb] at hs
        | none =>
          obtain ⟨heq, hI'⟩ := by simpa [hb] using hs
          simp only [keepsArr, heq, decide_true, ↓reduceIte, afterBody, continues]
          exact ih _ (by rw [heq]; omega) (i + 1) s' rfl hI'
      | brk l s' =>
        cases l with
        | some l => simp [hb] at hs
        | none =>
          have heq : get s' = get s := by simpa [hb] using hs
          simp only [keepsArr, heq, decide_true, ↓reduceIte, afterBody]
          exact .inr ⟨i, s, hI, hi, hb⟩
      | ret v s' =>
        have heq : get s' = get s := by simpa [hb] using hs
        simp only [keepsArr, heq, decide_true, ↓reduceIte, afterBody]
        exact ⟨i, s, hI, hi, hb⟩
    · simp only [hi, ↓reduceDIte]
      exact .inl ⟨i, hI, by omega⟩

/-- A computation that never leaves by `break`. -/
def NoBrk {α : Type} (m : SM σ ρ α) : Prop := ∀ s l s', m s ≠ .brk l s'

/-- A computation that never leaves by `return`. -/
def NoRet {α : Type} (m : SM σ ρ α) : Prop := ∀ s r s', m s ≠ .ret r s'

theorem NoBrk.lift {α : Type} (f : σ → Option α) : NoBrk (lift (ρ := ρ) f) := by
  intro s l s' h; unfold SM.lift at h; split at h <;> cases h

theorem NoRet.lift {α : Type} (f : σ → Option α) : NoRet (lift (ρ := ρ) f) := by
  intro s r s' h; unfold SM.lift at h; split at h <;> cases h

theorem NoBrk.step (f : σ → Option σ) : NoBrk (step (ρ := ρ) f) := by
  intro s l s' h; unfold SM.step at h; split at h <;> cases h

theorem NoRet.step (f : σ → Option σ) : NoRet (step (ρ := ρ) f) := by
  intro s r s' h; unfold SM.step at h; split at h <;> cases h

theorem NoBrk.skip : NoBrk (skip : SM σ ρ Unit) := by intro s l s' h; cases h

theorem NoRet.skip : NoRet (skip : SM σ ρ Unit) := by intro s r s' h; cases h

theorem NoBrk.ret (f : σ → Option ρ) : NoBrk (ret f) := by
  intro s l s' h; unfold SM.ret at h; split at h <;> cases h

theorem NoBrk.retWith (f : σ → Option (ρ × σ)) : NoBrk (retWith f) := by
  intro s l s' h; unfold SM.retWith at h; split at h <;> cases h

theorem NoRet.brk (l : Option String) : NoRet (brk l : SM σ ρ Unit) := by intro s r s' h; cases h

theorem NoBrk.cont (l : Option String) : NoBrk (cont l : SM σ ρ Unit) := by intro s l' s' h; cases h

theorem NoRet.cont (l : Option String) : NoRet (cont l : SM σ ρ Unit) := by intro s r s' h; cases h

theorem NoBrk.bind {α β : Type} {m : SM σ ρ α} {k : α → SM σ ρ β} (hm : NoBrk m) (hk : ∀ a, NoBrk (k a)) :
    NoBrk (SM.bind m k) := by
  intro s l s' h; unfold SM.bind at h; split at h
  · exact hk _ _ _ _ h
  · exact hm _ _ _ (by assumption)
  · cases h
  · cases h
  · cases h

theorem NoRet.bind {α β : Type} {m : SM σ ρ α} {k : α → SM σ ρ β} (hm : NoRet m) (hk : ∀ a, NoRet (k a)) :
    NoRet (SM.bind m k) := by
  intro s r s' h; unfold SM.bind at h; split at h
  · exact hk _ _ _ _ h
  · cases h
  · cases h
  · exact hm _ _ _ (by assumption)
  · cases h

theorem NoBrk.seq {m k : SM σ ρ Unit} (hm : NoBrk m) (hk : NoBrk k) : NoBrk (seq m k) :=
  NoBrk.bind hm fun _ => hk

theorem NoRet.seq {m k : SM σ ρ Unit} (hm : NoRet m) (hk : NoRet k) : NoRet (seq m k) :=
  NoRet.bind hm fun _ => hk

theorem NoBrk.ite {c : SM σ ρ Bool} {t e : SM σ ρ Unit} (hc : NoBrk c) (ht : NoBrk t) (he : NoBrk e) :
    NoBrk (ite c t e) := NoBrk.bind hc fun b => by cases b <;> assumption

theorem NoRet.ite {c : SM σ ρ Bool} {t e : SM σ ρ Unit} (hc : NoRet c) (ht : NoRet t) (he : NoRet e) :
    NoRet (ite c t e) := NoRet.bind hc fun b => by cases b <;> assumption

theorem NoBrk.whileLoop {labels : List String} {μ : σ → Nat} {c : SM σ ρ Bool} {b : SM σ ρ Unit}
    (hc : NoBrk c) (hb : NoBrk b) : NoBrk (whileLoop labels μ c b) := by
  intro s
  induction hn : μ s using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro l s'
    rw [whileLoop_eq]
    cases h : c s with
    | ok v s₁ =>
      cases v with
      | false => simp
      | true =>
        simp only
        cases hb' : b s₁ with
        | ok u s₂ =>
          simp only [afterBody]
          split
          · exact ih _ (by omega) _ rfl _ _
          · simp
        | cont l' s₂ =>
          simp only [afterBody]
          split
          · split
            · exact ih _ (by omega) _ rfl _ _
            · simp
          · simp
        | brk l' s₂ => exact absurd hb' (hb _ _ _)
        | ret r s₂ => simp [afterBody]
        | stuck => simp [afterBody]
    | brk l' s₁ => exact absurd h (hc _ _ _)
    | cont l' s₁ => simp
    | ret r s₁ => simp
    | stuck => simp

theorem NoRet.whileLoop {labels : List String} {μ : σ → Nat} {c : SM σ ρ Bool} {b : SM σ ρ Unit}
    (hc : NoRet c) (hb : NoRet b) : NoRet (whileLoop labels μ c b) := by
  intro s
  induction hn : μ s using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro r s'
    rw [whileLoop_eq]
    cases h : c s with
    | ok v s₁ =>
      cases v with
      | false => simp
      | true =>
        simp only
        cases hb' : b s₁ with
        | ok u s₂ =>
          simp only [afterBody]
          split
          · exact ih _ (by omega) _ rfl _ _
          · simp
        | cont l' s₂ =>
          simp only [afterBody]
          split
          · split
            · exact ih _ (by omega) _ rfl _ _
            · simp
          · simp
        | brk l' s₂ => cases l' <;> simp [afterBody]
        | ret r' s₂ => exact absurd hb' (hb _ _ _)
        | stuck => simp [afterBody]
    | ret r' s₁ => exact absurd h (hc _ _ _)
    | brk l' s₁ => simp
    | cont l' s₁ => simp
    | stuck => simp

theorem NoBrk.forLoop {labels : List String} {μ : σ → Nat} {c : SM σ ρ Bool} {u b : SM σ ρ Unit}
    (hc : NoBrk c) (hu : NoBrk u) (hb : NoBrk b) : NoBrk (SM.forLoop labels μ c u b) := by
  intro s
  induction hn : μ s using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro l s' h
    rw [forLoop_eq] at h
    cases ht : c s with
    | ok v s₁ =>
      cases v <;> simp only [ht] at h
      · cases h
      · have next : ∀ s₂, (match u s₂ with
            | .ok () s₃ => if μ s₃ < μ s then SM.forLoop labels μ c u b s₃ else .stuck
            | .brk l s₃ => .brk l s₃ | .cont l s₃ => .cont l s₃
            | .ret r s₃ => .ret r s₃ | .stuck => .stuck) ≠ .brk l s' := by
          intro s₂ h'
          cases hx : u s₂ <;> simp only [hx] at h'
          case ok a s₃ =>
            split at h'
            · exact ih _ (by omega) _ rfl _ _ h'
            · cases h'
          case brk => exact hu _ _ _ hx
          all_goals cases h'
        cases hx : b s₁ <;> simp only [hx, afterBody] at h
        case ok => exact next _ h
        case cont => split at h <;> first | exact next _ h | cases h
        case brk => exact hb _ _ _ hx
        all_goals cases h
    | brk => exact hc _ _ _ ht
    | _ => simp [ht] at h

theorem NoRet.forLoop {labels : List String} {μ : σ → Nat} {c : SM σ ρ Bool} {u b : SM σ ρ Unit}
    (hc : NoRet c) (hu : NoRet u) (hb : NoRet b) : NoRet (SM.forLoop labels μ c u b) := by
  intro s
  induction hn : μ s using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro r s' h
    rw [forLoop_eq] at h
    cases ht : c s with
    | ok v s₁ =>
      cases v <;> simp only [ht] at h
      · cases h
      · have next : ∀ s₂, (match u s₂ with
            | .ok () s₃ => if μ s₃ < μ s then SM.forLoop labels μ c u b s₃ else .stuck
            | .brk l s₃ => .brk l s₃ | .cont l s₃ => .cont l s₃
            | .ret r s₃ => .ret r s₃ | .stuck => .stuck) ≠ .ret r s' := by
          intro s₂ h'
          cases hx : u s₂ <;> simp only [hx] at h'
          case ok a s₃ =>
            split at h'
            · exact ih _ (by omega) _ rfl _ _ h'
            · cases h'
          case ret => exact hu _ _ _ hx
          all_goals cases h'
        cases hx : b s₁ <;> simp only [hx, afterBody] at h
        case ok => exact next _ h
        case cont => split at h <;> first | exact next _ h | cases h
        case brk l s₂ => cases l <;> cases h
        case ret => exact hb _ _ _ hx
        case stuck => cases h
    | ret => exact hc _ _ _ ht
    | _ => simp [ht] at h

theorem NoBrk.forOf {α : Type} [DecidableEq α] {labels : List String} {get : σ → Array α}
    {set : σ → α → σ} {b : SM σ ρ Unit} (hb : NoBrk b) (i : Nat) :
    NoBrk (SM.forOf labels get set b i) := by
  intro s
  induction hn : (get s).size - i using Nat.strongRecOn generalizing i s with
  | _ n ih =>
    intro l s' h
    rw [forOf_eq] at h
    split at h
    · rename_i hi
      split at h
      · have next : ∀ s₂, (if get s₂ = get s then SM.forOf labels get set b (i + 1) s₂ else .stuck) ≠ .brk l s' := by
          intro s₂ h'
          split at h'
          · rename_i heq
            exact ih _ (by rw [heq]; omega) _ _ rfl _ _ h'
          · cases h'
        cases hx : b (set s (get s)[i]) <;> simp only [hx, afterBody] at h
        case ok => exact next _ h
        case cont => split at h <;> first | exact next _ h | cases h
        case brk => exact hb _ _ _ hx
        all_goals cases h
      · cases h
    · cases h

theorem NoRet.forOf {α : Type} [DecidableEq α] {labels : List String} {get : σ → Array α}
    {set : σ → α → σ} {b : SM σ ρ Unit} (hb : NoRet b) (i : Nat) :
    NoRet (SM.forOf labels get set b i) := by
  intro s
  induction hn : (get s).size - i using Nat.strongRecOn generalizing i s with
  | _ n ih =>
    intro r s' h
    rw [forOf_eq] at h
    split at h
    · rename_i hi
      split at h
      · have next : ∀ s₂, (if get s₂ = get s then SM.forOf labels get set b (i + 1) s₂ else .stuck) ≠ .ret r s' := by
          intro s₂ h'
          split at h'
          · rename_i heq
            exact ih _ (by rw [heq]; omega) _ _ rfl _ _ h'
          · cases h'
        cases hx : b (set s (get s)[i]) <;> simp only [hx, afterBody] at h
        case ok => exact next _ h
        case cont => split at h <;> first | exact next _ h | cases h
        case brk l s₂ => cases l <;> cases h
        case ret => exact hb _ _ _ hx
        case stuck => cases h
      · cases h
    · cases h

end SM

end JS.Shallow
