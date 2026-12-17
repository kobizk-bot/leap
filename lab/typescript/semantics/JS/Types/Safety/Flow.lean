import JS.Types.Safety.Ops

/-!
# Joined facts

The facts of a join hold where either side's do: a joined current type is a supertype of each
side's, and a joined bound is on both sides.
-/

namespace JS.Types

/-- The joined type of two current types. -/
def joinedTy (t u : Ty) : Ty := if sub u t then t else if sub t u then u else Ty.join t u

theorem lookup_filterMap_join (Ψ : List (String × Ty)) (x : String) :
    ∀ (Φ : List (String × Ty)) (r : Ty),
    (Φ.filterMap fun p => (Ψ.lookup p.1).map fun u => (p.1, joinedTy p.2 u)).lookup x = some r →
      ∃ t u, Φ.lookup x = some t ∧ Ψ.lookup x = some u ∧ r = joinedTy t u
  | [], r, h => by simp at h
  | (y, t) :: Φ, r, h => by
    cases hu : Ψ.lookup y with
    | none =>
      simp only [List.filterMap_cons, hu, Option.map_none] at h
      obtain ⟨t', u', h1, h2, h3⟩ := lookup_filterMap_join Ψ x Φ r h
      by_cases hxy : x = y
      · subst hxy; rw [hu] at h2; cases h2
      · exact ⟨t', u', by simp [List.lookup_cons, show (x == y) = false by simp [hxy], h1], h2, h3⟩
    | some u =>
      simp only [List.filterMap_cons, hu, Option.map_some, List.lookup_cons] at h
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, Option.some.injEq] at h
        exact ⟨t, u, by simp, hu, h.symm⟩
      · simp only [show (x == y) = false by simp [hxy]] at h
        obtain ⟨t', u', h1, h2, h3⟩ := lookup_filterMap_join Ψ x Φ r h
        exact ⟨t', u', by simp [List.lookup_cons, show (x == y) = false by simp [hxy], h1], h2, h3⟩

/-- The current type of a variable after a join: joined from both sides' facts, or declared. -/
theorem Flow.join_typeOf {Γ : Ctx} {Φ Ψ : Flow} {x : String} {r : Ty}
    (h : (Φ.join Ψ).typeOf Γ x = some r) :
    (∃ t u, Φ.types.lookup x = some t ∧ Ψ.types.lookup x = some u ∧ r = joinedTy t u) ∨
      (Γ.lookup x).map (·.ty) = some r := by
  unfold Flow.typeOf at h
  split at h
  · rename_i r' hr
    cases h
    exact .inl (lookup_filterMap_join Ψ.types x Φ.types _ hr)
  · exact .inr h

theorem Flow.typeOf_some {Γ : Ctx} {Φ : Flow} {x : String} {t : Ty} (h : Φ.types.lookup x = some t) :
    Φ.typeOf Γ x = some t := by
  simp [Flow.typeOf, h]

theorem FlowOK.join_left {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (Ψ : Flow) (h : FlowOK W s env Γ σ Φ) (hs : StoreOK W s) : FlowOK W s env Γ σ (Φ.join Ψ) := by
  refine h.retype (fun i a hi => (List.mem_filter.mp hi).1) (fun x t hx => ?_) ?_
  · obtain ⟨⟨y, t'⟩, hm, he⟩ := List.mem_filterMap.mp hx
    obtain ⟨u, _, he⟩ := Option.map_eq_some_iff.mp he
    cases he
    exact h.types x t' hm
  · intro x vt l b v t hx hb hv ht
    rcases Flow.join_typeOf ht with ⟨t₁, u₁, h₁, _, rfl⟩ | ht
    · have hv₁ := EnvMatches.current_value (Φ := Φ) h hx (Flow.typeOf_some h₁) hb hv
      unfold joinedTy
      split
      · exact hv₁
      · split
        · rename_i _ htu
          exact hv₁.of_subtype (sub_subst σ _ _ htu)
        · exact ValueHasType.subst_join_iff.mpr (.inl hv₁)
    · simp only [hx, Option.map_some, Option.some.injEq] at ht
      subst t
      obtain ⟨l', b', bs, hb', hw, hm, _⟩ := h.vars x vt hx
      obtain ⟨rfl, rfl⟩ := hb.unique hb'
      exact hs.binding hb hw hm hv

theorem FlowOK.join_right {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Ψ : Flow}
    (Φ : Flow) (h : FlowOK W s env Γ σ Ψ) (hs : StoreOK W s) : FlowOK W s env Γ σ (Φ.join Ψ) := by
  refine h.retype (fun i a hi => ?_) (fun x t hx => ?_) ?_
  · have := (List.mem_filter.mp hi).2
    simpa using this
  · obtain ⟨⟨y, t'⟩, hm, he⟩ := List.mem_filterMap.mp hx
    obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp he
    cases he
    exact h.types x u (lookup_mem hu)
  · intro x vt l b v t hx hb hv ht
    rcases Flow.join_typeOf ht with ⟨t₁, u₁, _, h₂, rfl⟩ | ht
    · have hv₂ := EnvMatches.current_value (Φ := Ψ) h hx (Flow.typeOf_some h₂) hb hv
      unfold joinedTy
      split
      · rename_i hut
        exact hv₂.of_subtype (sub_subst σ _ _ hut)
      · split
        · exact hv₂
        · exact ValueHasType.subst_join_iff.mpr (.inr hv₂)
    · simp only [hx, Option.map_some, Option.some.injEq] at ht
      subst t
      obtain ⟨l', b', bs, hb', hw, hm, _⟩ := h.vars x vt hx
      obtain ⟨rfl, rfl⟩ := hb.unique hb'
      exact hs.binding hb hw hm hv

theorem EnvMatches.join_left {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Fl}
    (Ψ : Fl) (h : EnvMatches W s env Γ σ Φ) (hs : StoreOK W s) :
    EnvMatches W s env Γ σ (Fl.join Φ Ψ) := by
  cases Φ with
  | none => exact absurd h EnvMatches.not_none
  | some Φ =>
    cases Ψ with
    | none => exact h
    | some Ψ => exact FlowOK.join_left Ψ h hs

theorem EnvMatches.join_right {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Ψ : Fl}
    (Φ : Fl) (h : EnvMatches W s env Γ σ Ψ) (hs : StoreOK W s) :
    EnvMatches W s env Γ σ (Fl.join Φ Ψ) := by
  cases Ψ with
  | none => exact absurd h EnvMatches.not_none
  | some Ψ =>
    cases Φ with
    | none => exact h
    | some Φ => exact FlowOK.join_right Φ h hs

/-- The facts after a tested value hold whichever way it tested. -/
theorem EnvMatches.val {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {t f : Fl}
    {b : Bool} (h : EnvMatches W s env Γ σ (if b then t else f)) (hs : StoreOK W s) :
    EnvMatches W s env Γ σ (Fl.val t f) := by
  cases b
  · exact EnvMatches.join_right t h hs
  · exact EnvMatches.join_left f h hs

/-- Facts that hold are reachable facts. -/
theorem EnvMatches.some_of {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Fl}
    (h : EnvMatches W s env Γ σ Φ) : ∃ Ψ, Φ = some Ψ ∧ FlowOK W s env Γ σ Ψ := by
  cases Φ with
  | none => exact absurd h EnvMatches.not_none
  | some Ψ => exact ⟨Ψ, rfl, h⟩

theorem FlowOK.congr {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ Ψ : Flow}
    (h : FlowOK W s env Γ σ Φ) (ht : Ψ.types = Φ.types) (hb : Ψ.bounds = Φ.bounds) :
    FlowOK W s env Γ σ Ψ := by
  have hty : ∀ x, Ψ.typeOf Γ x = Φ.typeOf Γ x := fun x => by simp [Flow.typeOf, ht]
  refine ⟨fun x vt hx => ?_, h.scope, fun x t hx => h.types x t (ht ▸ hx),
    fun i a hi => h.bounds i a (hb ▸ hi), h.this⟩
  obtain ⟨l, b, bs, hb', hw, hm, hmut, hval, hst, hsh⟩ := h.vars x vt hx
  exact ⟨l, b, bs, hb', hw, hm, hmut, fun v hv t ht' => hval v hv t (hty x ▸ ht'), hst, hsh⟩

end JS.Types
