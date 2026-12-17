import JS.Types.Metatheory.Subtyping
import JS.Types.Metatheory.Facts
import JS.Types.Metatheory.Substitution

namespace JS.Types

private def truthyMember (pass : Bool) (m : Ty) : Option Ty :=
  match m, pass with
  | .boolean, b => some (.lit (.bool b))
  | .undefined, true | .null, true => none
  | .lit (.bool b), _ => if b == pass then some m else none
  | .lit (.num n), _ => if n.isZero != pass then some m else none
  | .lit (.str s), _ => if (s.length != 0) == pass then some m else none
  | .array .., false | .tuple .., false | .object _, false | .fn .., false => none
  | _, _ => some m

/-- Truthiness narrowing follows ToBoolean, including both zeros, NaN and empty UTF-16 strings. -/
theorem ValueHasType.narrowTruthy {W : StoreTy} {v : Value} {t : Ty} {pass : Bool}
    (hv : ValueHasType W v t) (hb : toBoolean v = pass) :
    ValueHasType W v (t.narrowTruthy pass) := by
  obtain ⟨m, hm, hv⟩ := (ValueHasType.members_iff W v t).mp hv
  unfold Ty.narrowTruthy
  rw [ValueHasType.ofMembers_iff]
  change ∃ u ∈ t.members.filterMap (truthyMember pass), ValueHasType W v u
  have keep (u : Ty) (hu : truthyMember pass m = some u) (ht : ValueHasType W v u) :
      ∃ u ∈ t.members.filterMap (truthyMember pass), ValueHasType W v u :=
    ⟨u, List.mem_filterMap.mpr ⟨m, hm, hu⟩, ht⟩
  cases m with
  | boolean =>
    obtain ⟨b, rfl⟩ := hv
    simp only [toBoolean] at hb
    subst pass
    exact keep (.lit (.bool b)) rfl rfl
  | undefined =>
    subst v
    simp only [toBoolean] at hb
    subst pass
    exact keep .undefined rfl rfl
  | null =>
    subst v
    simp only [toBoolean] at hb
    subst pass
    exact keep .null rfl rfl
  | lit l =>
    cases l with
    | bool b =>
      change v = .bool b at hv
      subst v
      simp only [toBoolean] at hb
      subst pass
      exact keep (.lit (.bool b)) (by simp [truthyMember]) rfl
    | num n =>
      obtain ⟨m, rfl, hn⟩ := hv
      have hz := Number.isZero_eq_of_equal hn
      have hnan := Number.equal_not_nan hn
      simp only [toBoolean, hnan.1, Bool.or_false, hz] at hb
      exact keep (.lit (.num n)) (by cases h : n.isZero <;> simp_all [truthyMember]) ⟨m, rfl, hn⟩
    | str s =>
      change v = .string s at hv
      subst v
      exact keep (.lit (.str s)) (by simp [truthyMember, ← hb, toBoolean]) rfl

  | array e ro =>
    obtain ⟨l, d, rfl, hw, hs⟩ := hv
    have : pass = true := hb.symm
    subst pass
    exact keep _ rfl ⟨l, d, rfl, hw, hs⟩
  | tuple es ro =>
    obtain ⟨l, d, rfl, hw, hs⟩ := hv
    have : pass = true := hb.symm
    subst pass
    exact keep _ rfl ⟨l, d, rfl, hw, hs⟩
  | object fs =>
    obtain ⟨l, d, rfl, hw, hs⟩ := hv
    have : pass = true := hb.symm
    subst pass
    exact keep _ rfl ⟨l, d, rfl, hw, hs⟩
  | fn a r ps rest res =>
    obtain ⟨l, d, rfl, hw, hs⟩ := hv
    have : pass = true := hb.symm
    subst pass
    exact keep _ rfl ⟨l, d, rfl, hw, hs⟩
  | _ => exact keep _ rfl hv

theorem ValueHasType.narrowTruthy_subst {σ : List (String × Ty)} {W : StoreTy} {v : Value} {t : Ty} {pass : Bool}
    (hv : ValueHasType W v (t.subst σ)) (hb : toBoolean v = pass) :
    ValueHasType W v ((t.narrowTruthy pass).subst σ) := by
  obtain ⟨m, hm, hv⟩ := (ValueHasType.subst_members_iff W v σ t).mp hv
  unfold Ty.narrowTruthy
  rw [ValueHasType.subst_ofMembers_iff]
  change ∃ u ∈ t.members.filterMap (truthyMember pass), ValueHasType W v (u.subst σ)
  have keep (u : Ty) (hu : truthyMember pass m = some u) (ht : ValueHasType W v (u.subst σ)) :
      ∃ u ∈ t.members.filterMap (truthyMember pass), ValueHasType W v (u.subst σ) :=
    ⟨u, List.mem_filterMap.mpr ⟨m, hm, hu⟩, ht⟩
  cases m with
  | boolean =>
    simp only [Ty.subst] at hv
    obtain ⟨b, rfl⟩ := hv
    simp only [toBoolean] at hb
    subst pass
    exact keep (.lit (.bool b)) rfl (by simp [Ty.subst, ValueHasType])
  | undefined =>
    simp only [Ty.subst] at hv
    subst v
    simp only [toBoolean] at hb
    subst pass
    exact keep .undefined rfl (by simp [Ty.subst, ValueHasType])
  | null =>
    simp only [Ty.subst] at hv
    subst v
    simp only [toBoolean] at hb
    subst pass
    exact keep .null rfl (by simp [Ty.subst, ValueHasType])
  | lit l =>
    simp only [Ty.subst] at hv
    cases l with
    | bool b =>
      change v = .bool b at hv
      subst v
      simp only [toBoolean] at hb
      subst pass
      exact keep (.lit (.bool b)) (by simp [truthyMember]) (by simp [Ty.subst, ValueHasType])
    | num n =>
      obtain ⟨m, rfl, hn⟩ := hv
      have hz := Number.isZero_eq_of_equal hn
      have hnan := Number.equal_not_nan hn
      simp only [toBoolean, hnan.1, Bool.or_false, hz] at hb
      exact keep (.lit (.num n)) (by cases h : n.isZero <;> simp_all [truthyMember]) (by simpa only [Ty.subst] using (show ValueHasType W (.number m) (.lit (.num n)) from ⟨m, rfl, hn⟩))
    | str s =>
      change v = .string s at hv
      subst v
      exact keep (.lit (.str s)) (by simp [truthyMember, ← hb, toBoolean]) (by simp [Ty.subst, ValueHasType])

  | array e ro =>
    simp only [Ty.subst] at hv
    obtain ⟨l, d, rfl, hw, hs⟩ := hv
    have : pass = true := hb.symm
    subst pass
    apply keep _ rfl
    simp only [Ty.subst]
    exact ⟨l, d, rfl, hw, hs⟩
  | tuple es ro =>
    simp only [Ty.subst] at hv
    obtain ⟨l, d, rfl, hw, hs⟩ := hv
    have : pass = true := hb.symm
    subst pass
    apply keep _ rfl
    simp only [Ty.subst]
    exact ⟨l, d, rfl, hw, hs⟩
  | object fs =>
    simp only [Ty.subst] at hv
    obtain ⟨l, d, rfl, hw, hs⟩ := hv
    have : pass = true := hb.symm
    subst pass
    apply keep _ rfl
    simp only [Ty.subst]
    exact ⟨l, d, rfl, hw, hs⟩
  | fn a r ps rest res =>
    simp only [Ty.subst] at hv
    obtain ⟨l, d, rfl, hw, hs⟩ := hv
    have : pass = true := hb.symm
    subst pass
    apply keep _ rfl
    simp only [Ty.subst]
    exact ⟨l, d, rfl, hw, hs⟩
  | _ => exact keep _ rfl hv

private def eqMember (u : Ty) (pass : Bool) (m : Ty) : Option Ty :=
  if pass then
    if m matches .var _ then some m else if sub u m then some u else none
  else
    if m == u then none
    else match m, u with
      | .boolean, .lit (.bool b) => some (.lit (.bool !b))
      | _, _ => some m

/-- Literal equality narrowing uses IsStrictlyEqual, so the zero literal denotes both zeros and NaN never passes. -/
theorem ValueHasType.narrowEq {W : StoreTy} {v w : Value} {t u : Ty} {pass : Bool}
    (hv : ValueHasType W v t) (hu : SingletonValue u w) (he : isStrictlyEqual v w = pass) :
    ValueHasType W v (t.narrowEq u pass) := by
  obtain ⟨m, hm, hv⟩ := (ValueHasType.members_iff W v t).mp hv
  unfold Ty.narrowEq
  rw [ValueHasType.ofMembers_iff]
  change ∃ u' ∈ t.members.filterMap (eqMember u pass), ValueHasType W v u'
  have keep (u' : Ty) (hh : eqMember u pass m = some u') (ht : ValueHasType W v u') :
      ∃ u' ∈ t.members.filterMap (eqMember u pass), ValueHasType W v u' :=
    ⟨u', List.mem_filterMap.mpr ⟨m, hm, hh⟩, ht⟩
  cases pass with
  | true =>
    have hvu : ValueHasType W v u := (ValueHasType.singleton_iff hu v).mpr he
    have hs := singleton_sub_of_type m u hu hv he
    cases m with
    | var _ => exact False.elim hv
    | _ => exact keep u (by simp [eqMember, hs]) hvu

  | false =>
    by_cases hmu : m = u
    · subst m
      have hh := (ValueHasType.singleton_iff hu v).mp hv
      rw [he] at hh
      contradiction
    · have hneq : (m == u) = false := by simp [hmu]
      have keepSelf := keep m
      cases m with
      | boolean =>
        cases u with
        | lit l =>
          cases l with
          | num _ | str _ => exact keepSelf (by simp [eqMember, hneq]) hv
          | bool b =>
            change w = .bool b at hu
            subst w
            obtain ⟨c, rfl⟩ := hv
            have hc : c = !b := by cases b <;> cases c <;> simp_all [isStrictlyEqual]
            exact keep (.lit (.bool !b)) (by simp [eqMember]) (congrArg Value.bool hc)
        | boolean => exact False.elim (hmu rfl)
        | _ => exact keepSelf (by simp [eqMember, hneq]) hv
      | _ => exact keepSelf (by simp [eqMember, hneq]) hv

theorem SingletonValue.subst {t : Ty} {w : Value} (h : SingletonValue t w) (σ : List (String × Ty)) :
    t.subst σ = t := by
  cases t <;> simp_all [SingletonValue, Ty.subst]

private theorem SingletonValue.object_ne {t : Ty} {w : Value} (h : SingletonValue t w) (l : Loc) :
    isStrictlyEqual (.object l) w = false := by
  cases t with
  | lit k => subst w; cases k <;> rfl
  | null | undefined => subst w; rfl
  | _ => contradiction

private theorem singleton_sub_of_subst_type {W : StoreTy} {v w : Value} {σ : List (String × Ty)}
    (t u : Ty) (hu : SingletonValue u w) (ha : ∀ ms, t ≠ .union ms)
    (hv : ValueHasType W v (t.subst σ)) (he : isStrictlyEqual v w = true) :
    (t matches .var _) = true ∨ sub u t = true := by
  cases t with
  | var _ => exact Or.inl rfl
  | union ms => exact False.elim (ha ms rfl)
  | array _ _ | tuple _ _ | object _ | fn _ _ _ _ _ | intrinsic _ _ =>
    simp only [Ty.subst] at hv
    obtain ⟨l, d, rfl, _, _⟩ := hv
    rw [hu.object_ne l] at he
    contradiction
  | _ =>
    apply Or.inr
    simp only [Ty.subst] at hv
    exact singleton_sub_of_type _ u hu hv he

/-- Equality narrowing remains sound in a context instantiated with type arguments. -/
theorem ValueHasType.narrowEq_subst {W : StoreTy} {v w : Value} {σ : List (String × Ty)} {t u : Ty} {pass : Bool}
    (hv : ValueHasType W v (t.subst σ)) (hu : SingletonValue u w) (he : isStrictlyEqual v w = pass) :
    ValueHasType W v ((t.narrowEq u pass).subst σ) := by
  obtain ⟨m, hm, hv⟩ := (ValueHasType.subst_members_iff W v σ t).mp hv
  unfold Ty.narrowEq
  rw [ValueHasType.subst_ofMembers_iff]
  change ∃ u' ∈ t.members.filterMap (eqMember u pass), ValueHasType W v (u'.subst σ)
  have keep (u' : Ty) (hh : eqMember u pass m = some u') (ht : ValueHasType W v (u'.subst σ)) :
      ∃ u' ∈ t.members.filterMap (eqMember u pass), ValueHasType W v (u'.subst σ) :=
    ⟨u', List.mem_filterMap.mpr ⟨m, hm, hh⟩, ht⟩
  cases pass with
  | true =>
    have hvu : ValueHasType W v (u.subst σ) := by
      rw [hu.subst σ]
      exact (ValueHasType.singleton_iff hu v).mpr he
    rcases singleton_sub_of_subst_type m u hu (t.member_not_union hm) hv he with hs | hs
    · cases m <;> simp_all only [Bool.false_eq_true]
      exact keep _ (by simp [eqMember]) hv
    · cases m with
      | var _ => exact keep _ (by simp [eqMember]) hv
      | _ => exact keep u (by simp [eqMember, hs]) hvu
  | false =>
    by_cases hmu : m = u
    · subst m
      rw [hu.subst σ] at hv
      have hh := (ValueHasType.singleton_iff hu v).mp hv
      rw [he] at hh
      contradiction
    · have hneq : (m == u) = false := by simp [hmu]
      have keepSelf := keep m
      cases m with
      | boolean =>
        cases u with
        | lit l =>
          cases l with
          | num _ | str _ => exact keepSelf (by simp [eqMember, hneq]) hv
          | bool b =>
            change w = .bool b at hu
            subst w
            obtain ⟨c, hvc⟩ := (by simpa only [Ty.subst] using hv : ValueHasType W v .boolean)
            subst v
            have hc : c = !b := by cases b <;> cases c <;> simp_all [isStrictlyEqual]
            apply keep (.lit (.bool !b)) (by simp [eqMember])
            simp only [Ty.subst, ValueHasType]
            exact congrArg Value.bool hc
        | boolean => exact False.elim (hmu rfl)
        | _ => exact keepSelf (by simp [eqMember, hneq]) hv
      | _ => exact keepSelf (by simp [eqMember, hneq]) hv

/-- Subsumption to a singleton commutes with type instantiation. -/
theorem ValueHasType.sub_singleton_subst {W : StoreTy} {v w : Value} {σ : List (String × Ty)} (s u : Ty)
    (hu : SingletonValue u w) (hs : sub s u = true) (hv : ValueHasType W v (s.subst σ)) :
    ValueHasType W v u := by
  cases s with
  | union ss =>
    obtain ⟨m, hm, hv⟩ := ValueHasType.subst_union_iff.mp hv
    exact ValueHasType.sub_singleton_subst m u hu (sub_union_left.mp hs m hm) hv
  | var _ => cases u <;> simp_all [SingletonValue, sub]
  | _ =>
    simp only [Ty.subst] at hv
    first
    | exact ValueHasType.sub_singleton _ u hu hs hv
    | (cases u <;> simp_all [SingletonValue, sub])
termination_by sizeOf s
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem hm; simp_all; omega)

theorem strictlyEqual_numbers_congr_right {n m : Number} (h : Number.equal n m = true) (v : Value) :
    isStrictlyEqual v (.number n) = isStrictlyEqual v (.number m) := by
  cases v with
  | number k =>
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun hk => Number.equal_trans hk h,
      fun hk => Number.equal_trans hk (by rw [Number.equal_symm]; exact h)⟩
  | _ => rfl

/-- A numeric literal test uses a representative with the same strict-equality behavior, including negative zero. -/
theorem litExprTy_number_test {n : Number} {u : Ty} (h : litExprTy (.num n) = some u) :
    ∃ w, SingletonValue u w ∧ ∀ v, isStrictlyEqual v (.number n) = isStrictlyEqual v w := by
  unfold litExprTy Lit.ofNumber? at h
  by_cases hnan : n.isNaN = true
  · simp [hnan] at h
  · simp only [hnan, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hz : n.isZero = true
    · simp only [hz, ↓reduceIte, Option.map_some, Option.some.injEq] at h
      subst u
      exact ⟨.number .posZero, rfl, strictlyEqual_numbers_congr_right (Number.equal_posZero_of_isZero hz)⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at h
      subst u
      exact ⟨.number n, rfl, fun _ => rfl⟩

/-- NaN has no equality singleton in the judgment. -/
theorem litExprTy_nan_none {n : Number} (h : n.isNaN = true) : litExprTy (.num n) = none := by
  simp [litExprTy, Lit.ofNumber?, h]

/-- Loose equality with `null` narrows by strict equality with `null` and with `undefined`. -/
theorem ValueHasType.narrowNullish_subst {W : StoreTy} {v : Value} {σ : List (String × Ty)} {t : Ty} {pass : Bool}
    (hv : ValueHasType W v (t.subst σ))
    (he : (isStrictlyEqual v .null || isStrictlyEqual v .undefined) = pass) :
    ValueHasType W v ((t.narrowNullish pass).subst σ) := by
  cases pass with
  | true =>
    simp only [Ty.narrowNullish, ↓reduceIte, ValueHasType.subst_join_iff]
    cases hn : isStrictlyEqual v .null
    · rw [hn, Bool.false_or] at he
      exact .inr (hv.narrowEq_subst (u := .undefined) rfl he)
    · exact .inl (hv.narrowEq_subst (u := .null) rfl hn)
  | false =>
    simp only [Bool.or_eq_false_iff] at he
    simp only [Ty.narrowNullish, Bool.false_eq_true, ↓reduceIte]
    exact (hv.narrowEq_subst (u := .null) rfl he.1).narrowEq_subst (u := .undefined) rfl he.2

end JS.Types
