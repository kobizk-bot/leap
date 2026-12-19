/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.Forall2

/-!
# List lemmas shared by the model and layered proofs
-/

@[expose] public section

universe u v

/-- Corresponding entries of `Forall₂`-related lists are related. -/
theorem List.Forall₂.getElem {α : Type u} {β : Type v} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (i : Nat) (h₁ : i < l₁.length) (h₂ : i < l₂.length) : R l₁[i] l₂[i] :=
  h.get h₁ h₂

/-- Matching `getElem?` indices in `Forall₂`-related lists are related. -/
theorem List.Forall₂.getElem? {α : Type u} {β : Type v} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    {i : Nat} {a : α} {b : β} (h : List.Forall₂ R l₁ l₂) (ha : l₁[i]? = some a)
    (hb : l₂[i]? = some b) : R a b := by
  obtain ⟨h₁, hx⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨h₂, hy⟩ := List.getElem?_eq_some_iff.mp hb
  rw [← hx, ← hy]
  exact h.get h₁ h₂

/-- A successful `getElem?` on the left of a `Forall₂` relation has a matching right entry. -/
theorem List.Forall₂.getElem?_left {α : Type u} {β : Type v} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    {i : Nat} {a : α} (h : List.Forall₂ R l₁ l₂) (ha : l₁[i]? = some a) :
    ∃ b, l₂[i]? = some b ∧ R a b := by
  obtain ⟨h₁, hx⟩ := List.getElem?_eq_some_iff.mp ha
  have h₂ : i < l₂.length := h.length_eq ▸ h₁
  refine ⟨l₂[i], List.getElem?_eq_getElem h₂, ?_⟩
  rw [← hx]
  exact h.get h₁ h₂

/-- A successful `getElem?` on the right of a `Forall₂` relation has a matching left entry. -/
theorem List.Forall₂.getElem?_right {α : Type u} {β : Type v} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    {i : Nat} {b : β} (h : List.Forall₂ R l₁ l₂) (hb : l₂[i]? = some b) :
    ∃ a, l₁[i]? = some a ∧ R a b := by
  obtain ⟨a, ha, hR⟩ := List.Forall₂.getElem?_left h.flip hb
  exact ⟨a, ha, hR⟩

/-- A member of the right list of a `Forall₂` relation has a related member on the left. -/
theorem List.Forall₂.mem_right {α : Type u} {β : Type v} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ b ∈ ys, ∃ a ∈ xs, R a b := by
  intro xs ys h b hb
  obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < xs.length := h.length_eq.symm ▸ hi
  exact ⟨xs[i], List.getElem_mem hi', by rw [← hEq]; exact h.get hi' hi⟩

/-- A member of the left list of a `Forall₂` relation has a related member on the right. -/
theorem List.Forall₂.mem_left {α : Type u} {β : Type v} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {a : α}, a ∈ xs → ∃ b ∈ ys, R a b := by
  intro xs ys h a ha
  exact List.Forall₂.mem_right h.flip a ha

/-- Strengthen a pointwise relation using membership in both lists. -/
theorem List.Forall₂.imp_of_mem {α : Type u} {β : Type v} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (f : ∀ a ∈ xs, ∀ b ∈ ys, R a b → S a b) : List.Forall₂ S xs ys :=
  List.forall₂_of_length_eq_of_get h.length_eq fun _ ha hb =>
    f _ (List.getElem_mem ha) _ (List.getElem_mem hb) (h.get ha hb)
