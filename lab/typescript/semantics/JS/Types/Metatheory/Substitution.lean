import JS.Types.Metatheory.Unions

namespace JS.Types

@[simp] theorem Ty.subst_nil (t : Ty) : t.subst [] = t := by
  cases t with
  | union ms =>
    rw [Ty.subst]
    congr 1
    calc
      _ = ms.attach.map Subtype.val := List.map_congr_left fun ⟨m, hm⟩ _ => Ty.subst_nil m
      _ = ms := List.attach_map_subtype_val _
  | tuple ms ro =>
    rw [Ty.subst]
    congr 1
    calc
      _ = ms.attach.map Subtype.val := List.map_congr_left fun ⟨m, hm⟩ _ => Ty.subst_nil m
      _ = ms := List.attach_map_subtype_val _
  | array e ro => rw [Ty.subst, Ty.subst_nil e]
  | object fs =>
    rw [Ty.subst]
    congr 1
    calc
      _ = fs.attach.map Subtype.val := by
        apply List.map_congr_left
        rintro ⟨⟨n, m, t⟩, ht⟩ _
        simp only [Ty.subst_nil t]
      _ = fs := List.attach_map_subtype_val _
  | fn a r ps rest res =>
    rw [Ty.subst]
    simp only [List.filter_nil]
    rw [Ty.subst_nil r, Ty.subst_nil res]
    congr 1
    · calc
        _ = ps.attach.map Subtype.val := List.map_congr_left fun ⟨p, hp⟩ _ => Ty.subst_nil p
        _ = ps := List.attach_map_subtype_val _
    · cases rest with
      | none => rfl
      | some e => simp only [Option.attach_some, Option.map_some, Ty.subst_nil e]
  | intrinsic n c =>
    rw [Ty.subst]
    cases c with
    | none => rfl
    | some g => simp only [Option.attach_some, Option.map_some, Ty.subst_nil g]
  | _ => simp [Ty.subst]
termination_by sizeOf t
decreasing_by all_goals
  simp_wf
  first
  | omega
  | (have := List.sizeOf_lt_of_mem hm; omega)
  | (have := List.sizeOf_lt_of_mem hp; omega)
  | (have := sizeOf_lt_of_mem_triple ht; omega)

theorem ValueHasType.subst_union_iff {W : StoreTy} {v : Value} {σ : List (String × Ty)} {ts : List Ty} :
    ValueHasType W v ((Ty.union ts).subst σ) ↔ ∃ t ∈ ts, ValueHasType W v (t.subst σ) := by
  simp only [Ty.subst, ValueHasType.union_iff, List.mem_map, Subtype.exists, List.mem_attach,
    true_and, exists_prop]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hv⟩; exact ⟨t, ht, hv⟩
  · rintro ⟨t, ht, hv⟩; exact ⟨t.subst σ, ⟨t, ht, rfl⟩, hv⟩

theorem ValueHasType.subst_members_iff (W : StoreTy) (v : Value) (σ : List (String × Ty)) (t : Ty) :
    ValueHasType W v (t.subst σ) ↔ ∃ m ∈ t.members, ValueHasType W v (m.subst σ) := by
  cases t with
  | never => simp [Ty.members, Ty.subst, ValueHasType]
  | union ts =>
    simp only [Ty.members, ValueHasType.subst_union_iff, List.mem_flatMap,
      List.mem_attach, true_and, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨t, ht, hv⟩
      obtain ⟨m, hm, hv⟩ := (ValueHasType.subst_members_iff W v σ t).mp hv
      exact ⟨m, ⟨t, ht, hm⟩, hv⟩
    · rintro ⟨m, ⟨t, ht, hm⟩, hv⟩
      exact ⟨t, ht, (ValueHasType.subst_members_iff W v σ t).mpr ⟨m, hm, hv⟩⟩
  | _ => simp [Ty.members]
termination_by sizeOf t
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem ht; omega)

theorem ValueHasType.subst_ofMembers_iff {W : StoreTy} {v : Value} {σ : List (String × Ty)} {ts : List Ty} :
    ValueHasType W v ((Ty.ofMembers ts).subst σ) ↔ ∃ t ∈ ts, ValueHasType W v (t.subst σ) := by
  have pack (ms : List Ty) :
      ValueHasType W v ((match ms with | [] => Ty.never | [t] => t | ms => .union ms).subst σ) ↔
        ∃ t ∈ ms, ValueHasType W v (t.subst σ) := by
    cases ms with
    | nil => simp [Ty.subst, ValueHasType]
    | cons t ms => cases ms <;> simp [ValueHasType.subst_union_iff]
  unfold Ty.ofMembers
  refine (pack _).trans ?_
  simp only [List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨m, ⟨t, ht, hm⟩, hv⟩
    exact ⟨t, ht, (ValueHasType.subst_members_iff W v σ t).mpr ⟨m, hm, hv⟩⟩
  · rintro ⟨t, ht, hv⟩
    obtain ⟨m, hm, hv⟩ := (ValueHasType.subst_members_iff W v σ t).mp hv
    exact ⟨m, ⟨t, ht, hm⟩, hv⟩

theorem ValueHasType.members_nonempty_of_subst {W : StoreTy} {v : Value} {σ : List (String × Ty)} {t : Ty}
    (h : ValueHasType W v (t.subst σ)) : t.members.isEmpty = false := by
  obtain ⟨m, hm, _⟩ := (ValueHasType.subst_members_iff W v σ t).mp h
  cases ht : t.members with
  | nil => simp [ht] at hm
  | cons _ _ => rfl

theorem ValueHasType.subst_join_iff {W : StoreTy} {v : Value} {σ : List (String × Ty)} {s t : Ty} :
    ValueHasType W v ((s.join t).subst σ) ↔ ValueHasType W v (s.subst σ) ∨ ValueHasType W v (t.subst σ) := by
  simp [Ty.join, ValueHasType.subst_ofMembers_iff]

theorem ValueHasType.subst_read_iff {W : StoreTy} {v : Value} {σ : List (String × Ty)} {t : Ty} {mode : FieldMode} :
    ValueHasType W v ((if mode.optional then Ty.join t .undefined else t).subst σ) ↔
      ValueHasType W v (if mode.optional then Ty.join (t.subst σ) .undefined else t.subst σ) := by
  cases mode.optional <;> simp [ValueHasType.subst_join_iff, ValueHasType.join_iff, Ty.subst]

theorem Ty.field_subst {t : Ty} {name : String} {mode : FieldMode} {ft : Ty}
    (hf : t.field? name = some (mode, ft)) (σ : List (String × Ty)) :
    (t.subst σ).field? name = some (mode, ft.subst σ) := by
  cases t with
  | object fs =>
    simp only [Ty.subst, Ty.field?]
    rw [List.attach_map_val (f := fun (f : Field) => (f.1, f.2.1, f.2.2.subst σ))]
    have hmap (xs : List Field) :
        (xs.map fun f => (f.1, f.2.1, f.2.2.subst σ)).lookup name =
          (xs.lookup name).map (fun (m, t) => (m, t.subst σ)) := by
      induction xs with
      | nil => rfl
      | cons f xs ih =>
        rcases f with ⟨n, m, ty⟩
        simp only [List.map_cons, List.lookup_cons]
        cases name == n <;> simp [ih]
    rw [hmap]
    change fs.lookup name = some (mode, ft) at hf
    rw [hf]
    rfl
  | _ => simp [Ty.field?] at hf

end JS.Types
