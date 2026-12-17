import JS.Types.Metatheory.Unions
import JS.Types.Metatheory.Numbers

namespace JS.Types

theorem allSub_iff {ss : List Ty} {t : Ty} :
    allSub ss t = true ↔ ∀ s ∈ ss, sub s t = true := by
  induction ss <;> simp_all [allSub]

theorem subAny_iff {s : Ty} {ts : List Ty} :
    subAny s ts = true ↔ ∃ t ∈ ts, sub s t = true := by
  induction ts <;> simp_all [subAny]

theorem sub_unknown (s : Ty) : sub s .unknown = true := by simp [sub]

theorem never_sub (t : Ty) : sub .never t = true := by cases t <;> simp [sub]

theorem sub_union_left {ss : List Ty} {t : Ty} :
    sub (.union ss) t = true ↔ ∀ s ∈ ss, sub s t = true := by
  cases t <;> simp [sub, allSub_iff, sub_unknown]

theorem sub_boolean {t : Ty} : sub .boolean t = true ↔
    litBelow (.bool true) t = true ∧ litBelow (.bool false) t = true := by
  cases t <;> simp [sub, litBelow]

theorem litBelow_union_intro {l : Lit} {t : Ty} {ts : List Ty} (ht : t ∈ ts)
    (h : litBelow l t = true) : litBelow l (.union ts) = true := by
  rw [litBelow.eq_def]
  exact List.any_eq_true.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, h⟩

theorem sub_union_intro (s : Ty) {t : Ty} {ts : List Ty} (ht : t ∈ ts)
    (h : sub s t = true) : sub s (.union ts) = true := by
  cases s with
  | never => exact never_sub _
  | union ss =>
    apply sub_union_left.mpr
    intro m hm
    exact sub_union_intro m ht (sub_union_left.mp h m hm)
  | boolean =>
    exact sub_boolean.mpr ⟨litBelow_union_intro ht (sub_boolean.mp h).1,
      litBelow_union_intro ht (sub_boolean.mp h).2⟩
  | _ =>
    rw [sub.eq_def]
    exact subAny_iff.mpr ⟨t, ht, h⟩
termination_by sizeOf s
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem hm; simp_all; omega)

private theorem tupleSub_self (ts : List Ty) (ro : Bool)
    (h : ∀ t ∈ ts, sub t t = true) : tupleSub ts ts ro = true := by
  induction ts with
  | nil => simp [tupleSub]
  | cons t ts ih => simp [tupleSub, h t (by simp), ih (fun u hu => h u (by simp [hu]))]

private theorem paramsSub_self (ps : List Ty) (rest : Option Ty)
    (h : ∀ t ∈ ps, sub t t = true) (hr : ∀ t ∈ rest, sub t t = true) :
    paramsSub ps rest ps rest = true := by
  induction ps with
  | nil => cases rest <;> simp_all [paramsSub]
  | cons p ps ih => simp [paramsSub, h p (by simp), ih (fun u hu => h u (by simp [hu]))]

/-- The supertypes of an intrinsic object's type: `unknown`, unions, its own type, and function
types. -/
theorem intrinsic_sub_cases {n : String} {c : Option Ty} {t : Ty} (h : sub (.intrinsic n c) t = true) :
    t = .unknown ∨ (∃ ts, t = .union ts) ∨ (∃ c', t = .intrinsic n c') ∨
      ∃ a r ps rest res, t = .fn a r ps rest res := by
  cases t with
  | unknown => exact .inl rfl
  | union ts => exact .inr (.inl ⟨ts, rfl⟩)
  | intrinsic n' c' =>
    simp only [sub, Bool.and_eq_true, beq_iff_eq] at h
    exact .inr (.inr (.inl ⟨c', by rw [h.1]⟩))
  | fn a r ps rest res => exact .inr (.inr (.inr ⟨a, r, ps, rest, res, rfl⟩))
  | _ => cases c <;> simp [sub] at h

/-- The view of an intrinsic object's storage type has only these supertypes. -/
theorem ObjTy.intrinsic_view_sub {n : String} {t : Ty} (h : sub (ObjTy.intrinsic n).view t = true) :
    t = .unknown ∨ (∃ ts, t = .union ts) ∨ (∃ c', t = .intrinsic n c') ∨
      ∃ a r ps rest res, t = .fn a r ps rest res :=
  intrinsic_sub_cases h

theorem sub_refl (t : Ty) : sub t t = true := by
  cases t with
  | union ts =>
    apply sub_union_left.mpr
    intro m hm
    exact sub_union_intro m hm (sub_refl m)
  | array e ro => have he := sub_refl e; cases ro <;> simp [sub, he]
  | tuple ts ro =>
    have hh := tupleSub_self ts ro (fun t ht => sub_refl t)
    cases ro <;> simpa [sub] using hh
  | fn a r ps rest res =>
    have hr := sub_refl r
    have hres := sub_refl res
    have hp := paramsSub_self ps rest (fun p hp => sub_refl p) (fun e he => sub_refl e)
    simp [sub, hr, hres, hp]
  | lit l =>
    rw [sub.eq_def]
    change litBelow l (.lit l) = true
    rw [litBelow.eq_def]
    simp
  | _ => simp [sub, litBelow]
termination_by sizeOf t
decreasing_by all_goals
  simp_wf
  first
  | omega
  | (have := List.sizeOf_lt_of_mem hm; simp_all; omega)
  | (have := List.sizeOf_lt_of_mem ht; simp_all; omega)
  | (have := List.sizeOf_lt_of_mem hp; simp_all; omega)
  | (have := sizeOf_lt_of_mem_option he; simp_all; omega)

theorem equiv_refl (t : Ty) : equiv t t = true := by simp [equiv, sub_refl]

theorem equiv_symm (s t : Ty) : equiv s t = equiv t s := by
  simp only [equiv, Bool.and_comm]

theorem litBelow.sound {W : StoreTy} {v : Value} {l : Lit} (t : Ty)
    (hv : ValueHasType W v (.lit l)) (h : litBelow l t = true) : ValueHasType W v t := by
  rw [litBelow.eq_def] at h
  cases t with
  | unknown => trivial
  | union ts =>
    simp only [List.any_eq_true, Subtype.exists, List.mem_attach, true_and] at h
    obtain ⟨t, ht, h⟩ := h
    exact ValueHasType.union_intro ht (litBelow.sound t hv h)
  | lit k =>
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact hv
    · cases l <;> cases k <;> simp_all only [Bool.false_eq_true]
      obtain ⟨n, rfl, hn⟩ := hv
      exact ⟨n, rfl, Number.equal_trans hn h⟩
  | nat =>
    cases l with
    | bool b => simp [Lit.isNat] at h
    | str s => simp [Lit.isNat] at h
    | num n =>
      obtain ⟨m, rfl, hm⟩ := hv
      exact ⟨m, rfl, (Number.isNatValued_eq_of_equal hm).trans h⟩
  | boolean => cases l <;> simp_all [ValueHasType]
  | number =>
    cases l <;> simp_all [ValueHasType]
    obtain ⟨m, rfl, _⟩ := hv
    exact ⟨m, rfl⟩
  | string => cases l <;> simp_all [ValueHasType]
  | _ => simp at h
termination_by sizeOf t
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem ht; simp_all; omega)

def Lit.value : Lit → Value
  | .bool b => .bool b
  | .num n => .number n
  | .str s => .string s

theorem ValueHasType.literal_iff {W : StoreTy} (v : Value) (l : Lit) :
    ValueHasType W v (.lit l) ↔ isStrictlyEqual v l.value = true := by
  cases l <;> cases v <;> simp [ValueHasType, Lit.value, isStrictlyEqual]

theorem literal_sub_of_type {W : StoreTy} {v : Value} (t : Ty) (l : Lit)
    (hv : ValueHasType W v t) (he : isStrictlyEqual v l.value = true) : sub (.lit l) t = true := by
  by_cases hsame : Ty.lit l = t
  · subst t; exact sub_refl _
  · rw [sub.eq_def]
    cases t with
    | unknown => rfl
    | union ts =>
      obtain ⟨m, hm, hv⟩ := ValueHasType.union_iff.mp hv
      change subAny (.lit l) ts = true
      exact subAny_iff.mpr ⟨m, hm, literal_sub_of_type m l hv he⟩
    | lit k =>
      change litBelow l (.lit k) = true
      rw [litBelow.eq_def]
      cases l <;> cases k <;> cases v <;>
        simp_all [ValueHasType, Lit.value, isStrictlyEqual]
      rename_i n k m
      exact Number.equal_trans (by rw [Number.equal_symm]; exact he) hv
    | nat =>
      change litBelow l .nat = true
      obtain ⟨n, rfl, hn⟩ := hv
      cases l <;> simp_all [Lit.value, isStrictlyEqual]
      rename_i m
      simpa only [litBelow, Lit.isNat] using
        (Number.isNatValued_eq_of_equal he).symm.trans hn
    | boolean =>
      obtain ⟨b, rfl⟩ := hv
      cases l <;> simp_all [Lit.value, isStrictlyEqual, litBelow]
    | number =>
      obtain ⟨n, rfl⟩ := hv
      cases l <;> simp_all [Lit.value, isStrictlyEqual, litBelow]
    | string =>
      obtain ⟨str, rfl⟩ := hv
      cases l <;> simp_all [Lit.value, isStrictlyEqual, litBelow]
    | never => exact False.elim hv
    | var _ => exact False.elim hv
    | undefined | null =>
      subst v
      cases l <;> simp [Lit.value, isStrictlyEqual] at he
    | array _ _ | tuple _ _ | object _ | fn _ _ _ _ _ | intrinsic _ _ =>
      obtain ⟨loc, d, rfl, _, _⟩ := hv
      cases l <;> simp [Lit.value, isStrictlyEqual] at he
termination_by sizeOf t
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem hm; simp_all; omega)

/-- A type tested by strict equality with a literal, null or undefined. -/
def SingletonValue : Ty → Value → Prop
  | .lit l, v => v = l.value
  | .null, v => v = .null
  | .undefined, v => v = .undefined
  | _, _ => False

theorem ValueHasType.singleton_iff {W : StoreTy} {t : Ty} {w : Value}
    (h : SingletonValue t w) (v : Value) :
    ValueHasType W v t ↔ isStrictlyEqual v w = true := by
  cases t with
  | lit l => subst w; exact ValueHasType.literal_iff v l
  | null => subst w; cases v <;> simp [ValueHasType, isStrictlyEqual]
  | undefined => subst w; cases v <;> simp [ValueHasType, isStrictlyEqual]
  | _ => contradiction

theorem singleton_sub_of_type {W : StoreTy} {v w : Value} (t u : Ty)
    (hu : SingletonValue u w) (hv : ValueHasType W v t) (he : isStrictlyEqual v w = true) :
    sub u t = true := by
  cases u with
  | lit l => subst w; exact literal_sub_of_type t l hv he
  | null | undefined =>
    subst w
    cases v <;> simp_all only [isStrictlyEqual, beq_iff_eq, reduceCtorEq]
    rw [sub.eq_def]
    cases t with
    | unknown => rfl
    | union ts =>
        obtain ⟨m, hm, hv⟩ := ValueHasType.union_iff.mp hv
        apply subAny_iff.mpr
        exact ⟨m, hm, singleton_sub_of_type m _ rfl hv (by simp [isStrictlyEqual])⟩
      | never | var _ => exact False.elim hv
      | null => cases hv <;> simp_all
      | undefined => cases hv <;> simp_all
      | lit l => cases l <;> simp [ValueHasType] at hv
      | array _ _ | tuple _ _ | object _ | fn _ _ _ _ _ =>
        obtain ⟨_, _, hv, _, _⟩ := hv
        contradiction
      | _ => simp [ValueHasType] at hv
  | _ => contradiction
termination_by sizeOf t
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem hm; simp_all; omega)

/-- Subtyping to a tested singleton preserves its strict-equality denotation. -/
theorem ValueHasType.sub_singleton {W : StoreTy} {v w : Value} (s u : Ty)
    (hu : SingletonValue u w) (hs : sub s u = true) (hv : ValueHasType W v s) :
    ValueHasType W v u := by
  cases s with
  | never => exact False.elim hv
  | union ss =>
    obtain ⟨m, hm, hv⟩ := ValueHasType.union_iff.mp hv
    exact ValueHasType.sub_singleton m u hu (sub_union_left.mp hs m hm) hv
  | boolean =>
    obtain ⟨b, rfl⟩ := hv
    have hh := sub_boolean.mp hs
    cases b
    · exact litBelow.sound (l := .bool false) u rfl hh.2
    · exact litBelow.sound (l := .bool true) u rfl hh.1
  | lit k =>
    have hh : litBelow k u = true := by
      cases u <;> simp_all [SingletonValue, sub]
    exact litBelow.sound u hv hh
  | _ => cases u <;> simp_all [SingletonValue, sub]
termination_by sizeOf s
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem hm; simp_all; omega)

/-- The value-typing step of subsumption, with transitivity isolated as its storage-view obligation. -/
theorem ValueHasType.sub_of_trans
    (htrans : ∀ a b c, sub a b = true → sub b c = true → sub a c = true)
    {W : StoreTy} {v : Value} (s t : Ty) (hst : sub s t = true) (hv : ValueHasType W v s) :
    ValueHasType W v t := by
  cases s with
  | never | var _ => exact False.elim hv
  | union ss =>
    obtain ⟨m, hm, hmv⟩ := ValueHasType.union_iff.mp hv
    exact ValueHasType.sub_of_trans htrans _ _ (sub_union_left.mp hst m hm) hmv
  | boolean =>
    have hh := sub_boolean.mp hst
    obtain ⟨b, rfl⟩ := hv
    cases b
    · exact litBelow.sound (l := .bool false) t rfl hh.2
    · exact litBelow.sound (l := .bool true) t rfl hh.1
  | array _ _ | tuple _ _ | object _ | fn _ _ _ _ _ | intrinsic _ _ =>
    obtain ⟨l, d, he, hw, hview⟩ := hv
    cases t with
    | unknown => trivial
    | union ts =>
      rw [sub.eq_def] at hst
      obtain ⟨u, hu, hsu⟩ := subAny_iff.mp hst
      exact ValueHasType.union_intro hu (ValueHasType.sub_of_trans htrans _ _ hsu ⟨l, d, he, hw, hview⟩)
    | array _ _ | tuple _ _ | object _ | fn _ _ _ _ _ | intrinsic _ _ =>
      exact ⟨l, d, he, hw, htrans _ _ _ hview hst⟩
    | _ => simp [sub] at hst
  | lit l =>
    cases t with
    | unknown => trivial
    | union ts =>
      rw [sub.eq_def] at hst
      obtain ⟨u, hu, hsu⟩ := subAny_iff.mp hst
      exact ValueHasType.union_intro hu (ValueHasType.sub_of_trans htrans _ _ hsu hv)
    | _ => exact litBelow.sound (l := l) _ hv (by simpa only [sub] using hst)
  | undefined | null | number | string | nat | unknown =>
    cases t with
    | unknown => trivial
    | union ts =>
      rw [sub.eq_def] at hst
      obtain ⟨u, hu, hsu⟩ := subAny_iff.mp hst
      exact ValueHasType.union_intro hu (ValueHasType.sub_of_trans htrans _ _ hsu hv)
    | _ => first
      | exact hv
      | exact litBelow.sound _ hv hst
      | (obtain ⟨n, he, _⟩ := hv; exact ⟨n, he⟩)
      | (simp [sub] at hst)
termination_by sizeOf s + sizeOf t
decreasing_by all_goals
  simp_wf
  first
  | (have := List.sizeOf_lt_of_mem hm; simp_all; omega)
  | (have := List.sizeOf_lt_of_mem hu; simp_all; omega)

/-- A write through a mutable array view accepts values of the storage element type. -/
theorem mutable_array_invariant {s t : Ty}
    (h : sub (.array s false) (.array t false) = true) : equiv s t = true := by
  by_cases he : s = t
  · subst t; exact equiv_refl s
  · rw [sub.eq_def] at h
    simpa [he, equiv] using h

/-- A readonly array view accepts covariant reads. -/
theorem readonly_array_covariant {s t : Ty} {ro : Bool}
    (h : sub (.array s ro) (.array t true) = true) : sub s t = true := by
  by_cases he : s = t
  · subst t; exact sub_refl s
  · rw [sub.eq_def] at h
    simpa [he] using h

end JS.Types
