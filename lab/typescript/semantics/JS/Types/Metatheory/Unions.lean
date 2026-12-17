import JS.Types.Semantics

namespace JS.Types

theorem AnyHasType.iff_exists {W : StoreTy} {v : Value} {ts : List Ty} :
    AnyHasType W v ts ↔ ∃ t ∈ ts, ValueHasType W v t := by
  induction ts with
  | nil => simp [AnyHasType]
  | cons t ts ih => simp [AnyHasType, ih]

theorem ValueHasType.union_iff {W : StoreTy} {v : Value} {ts : List Ty} :
    ValueHasType W v (.union ts) ↔ ∃ t ∈ ts, ValueHasType W v t :=
  AnyHasType.iff_exists

theorem ValueHasType.union_intro {W : StoreTy} {v : Value} {ts : List Ty} {t : Ty}
    (ht : t ∈ ts) (hv : ValueHasType W v t) : ValueHasType W v (.union ts) :=
  ValueHasType.union_iff.mpr ⟨t, ht, hv⟩

theorem ValueHasType.union_elim {W : StoreTy} {v : Value} {ts : List Ty} {P : Prop}
    (h : ValueHasType W v (.union ts)) (hm : ∀ t ∈ ts, ValueHasType W v t → P) : P := by
  obtain ⟨t, ht, hv⟩ := ValueHasType.union_iff.mp h
  exact hm t ht hv

theorem ValueHasType.members_iff (W : StoreTy) (v : Value) (t : Ty) :
    ValueHasType W v t ↔ ∃ m ∈ t.members, ValueHasType W v m := by
  cases t with
  | never => simp [Ty.members, ValueHasType]
  | union ts =>
    simp only [Ty.members, ValueHasType.union_iff, List.mem_flatMap, List.mem_attach,
      true_and, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨t, ht, hv⟩
      obtain ⟨m, hm, hv⟩ := (ValueHasType.members_iff W v t).mp hv
      exact ⟨m, ⟨t, ht, hm⟩, hv⟩
    · rintro ⟨m, ⟨t, ht, hm⟩, hv⟩
      exact ⟨t, ht, (ValueHasType.members_iff W v t).mpr ⟨m, hm, hv⟩⟩
  | lit l => cases l <;> simp [Ty.members]
  | _ => simp [Ty.members]
termination_by sizeOf t
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem ht; omega)

theorem ValueHasType.ofMembers_iff {W : StoreTy} {v : Value} {ts : List Ty} :
    ValueHasType W v (Ty.ofMembers ts) ↔ ∃ t ∈ ts, ValueHasType W v t := by
  have pack (ms : List Ty) :
      ValueHasType W v (match ms with | [] => .never | [t] => t | ms => .union ms) ↔
        ∃ t ∈ ms, ValueHasType W v t := by
    cases ms with
    | nil => simp [ValueHasType]
    | cons t ms => cases ms <;> simp [ValueHasType.union_iff]
  unfold Ty.ofMembers
  refine (pack _).trans ?_
  simp only [List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨m, ⟨t, ht, hm⟩, hv⟩
    exact ⟨t, ht, (ValueHasType.members_iff W v t).mpr ⟨m, hm, hv⟩⟩
  · rintro ⟨t, ht, hv⟩
    obtain ⟨m, hm, hv⟩ := (ValueHasType.members_iff W v t).mp hv
    exact ⟨m, ⟨t, ht, hm⟩, hv⟩

theorem ValueHasType.normalize_iff {W : StoreTy} {v : Value} {t : Ty} :
    ValueHasType W v (Ty.ofMembers t.members) ↔ ValueHasType W v t := by
  rw [ValueHasType.ofMembers_iff, ← ValueHasType.members_iff]

theorem ValueHasType.join_iff {W : StoreTy} {v : Value} {s t : Ty} :
    ValueHasType W v (s.join t) ↔ ValueHasType W v s ∨ ValueHasType W v t := by
  simp [Ty.join, ValueHasType.ofMembers_iff]

theorem ValueHasType.join_left {W : StoreTy} {v : Value} {s t : Ty}
    (h : ValueHasType W v s) : ValueHasType W v (s.join t) :=
  ValueHasType.join_iff.mpr (.inl h)

theorem ValueHasType.join_right {W : StoreTy} {v : Value} {s t : Ty}
    (h : ValueHasType W v t) : ValueHasType W v (s.join t) :=
  ValueHasType.join_iff.mpr (.inr h)

theorem ValueHasType.members_nonempty {W : StoreTy} {v : Value} {t : Ty}
    (h : ValueHasType W v t) : t.members.isEmpty = false := by
  obtain ⟨m, hm, _⟩ := (ValueHasType.members_iff W v t).mp h
  cases ht : t.members with
  | nil => simp [ht] at hm
  | cons _ _ => rfl

theorem Ty.member_not_union (t : Ty) {m : Ty} (hm : m ∈ t.members) (ms : List Ty) : m ≠ .union ms := by
  cases t with
  | never => simp [Ty.members] at hm
  | union ts =>
    simp only [Ty.members, List.mem_flatMap, Subtype.exists, List.mem_attach, true_and,
      exists_prop] at hm
    obtain ⟨u, hu, hm⟩ := hm
    exact u.member_not_union hm ms
  | _ => simp only [Ty.members, List.mem_singleton] at hm; subst m; simp
termination_by sizeOf t
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem hu; simp_all; omega)

end JS.Types
