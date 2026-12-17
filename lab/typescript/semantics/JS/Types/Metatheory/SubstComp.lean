import JS.Types.Metatheory.SubstSub

/-!
# Composing substitutions

A substitution acts on a type through the lookups of its free variables, so a type with no free
variables is unchanged by every substitution, and substituting closed types and then others is
one substitution.
-/

namespace JS.Types

@[simp] theorem Ty.freeVars_var (a : String) : (Ty.var a).freeVars = [a] := by rw [Ty.freeVars]

@[simp] theorem Ty.freeVars_union (ms : List Ty) :
    (Ty.union ms).freeVars = ms.flatMap (·.freeVars) := by
  rw [Ty.freeVars]; simp

@[simp] theorem Ty.freeVars_array (t : Ty) (ro : Bool) : (Ty.array t ro).freeVars = t.freeVars := by
  rw [Ty.freeVars]

@[simp] theorem Ty.freeVars_tuple (ts : List Ty) (ro : Bool) :
    (Ty.tuple ts ro).freeVars = ts.flatMap (·.freeVars) := by
  rw [Ty.freeVars]; simp

@[simp] theorem Ty.freeVars_object (fs : List Field) :
    (Ty.object fs).freeVars = fs.flatMap (·.2.2.freeVars) := by
  rw [Ty.freeVars]; simp only [List.flatMap]; congr 1; exact List.attach_map_eq fs (fun f => f.2.2.freeVars)

@[simp] theorem Ty.freeVars_fn (tps : List String) (r : Ty) (ps : List Ty) (rest : Option Ty)
    (res : Ty) :
    (Ty.fn tps r ps rest res).freeVars =
      (r.freeVars ++ res.freeVars ++ ps.flatMap (·.freeVars) ++ ((rest.map (·.freeVars)).getD [])).filter
        (!tps.contains ·) := by
  rw [Ty.freeVars]
  congr 2
  · congr 1; simp
  · cases rest <;> rfl

@[simp] theorem Ty.freeVars_intrinsic (n : String) (c : Option Ty) :
    (Ty.intrinsic n c).freeVars = (c.map (·.freeVars)).getD [] := by
  rw [Ty.freeVars]; cases c <;> rfl

theorem Ty.lookup_under (σ : List (String × Ty)) (tps : List String) (a : String) :
    (Ty.under σ tps).lookup a = if a ∈ tps then none else σ.lookup a := by
  unfold Ty.under
  induction σ with
  | nil => simp
  | cons p σ ih =>
    rcases p with ⟨b, u⟩
    by_cases hb : b ∈ tps
    · rw [List.filter_cons_of_neg (by simpa using hb), ih]
      by_cases ha : a ∈ tps
      · simp [ha]
      · have hab : (a == b) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun h => ha (h ▸ hb)
        simp only [ha, ↓reduceIte, List.lookup, hab]
    · rw [List.filter_cons_of_pos (by simpa using hb)]
      by_cases hab : a = b
      · subst hab; simp [hb]
      · have hab' : (a == b) = false := by simpa using hab
        simp only [List.lookup, hab', ih]

theorem Ty.under_append (A B : List (String × Ty)) (tps : List String) :
    Ty.under (A ++ B) tps = Ty.under A tps ++ Ty.under B tps := by
  simp [Ty.under, List.filter_append]

/-- A substitution acts through the lookups of the free variables. -/
theorem Ty.subst_congr (A B : List (String × Ty)) :
    ∀ (t : Ty), (∀ a ∈ t.freeVars, A.lookup a = B.lookup a) → t.subst A = t.subst B
  | .var a, h => by simp [h a (by simp)]
  | .union ms, h => by
    simp only [Ty.subst_union, Ty.union.injEq]
    exact List.map_congr_left fun m hm => Ty.subst_congr A B m fun a ha =>
      h a (by simp only [Ty.freeVars_union, List.mem_flatMap]; exact ⟨m, hm, ha⟩)
  | .array e ro, h => by
    simp only [Ty.subst_array, Ty.array.injEq, and_true]
    exact Ty.subst_congr A B e fun a ha => h a (by simpa using ha)
  | .tuple ts ro, h => by
    simp only [Ty.subst_tuple, Ty.tuple.injEq, and_true]
    exact List.map_congr_left fun m hm => Ty.subst_congr A B m fun a ha =>
      h a (by simp only [Ty.freeVars_tuple, List.mem_flatMap]; exact ⟨m, hm, ha⟩)
  | .object fs, h => by
    simp only [Ty.subst_object, Ty.object.injEq]
    apply List.map_congr_left
    rintro ⟨n, m, u⟩ hf
    simp only [Prod.mk.injEq, true_and]
    exact Ty.subst_congr A B u fun a ha =>
      h a (by simp only [Ty.freeVars_object, List.mem_flatMap]; exact ⟨(n, m, u), hf, ha⟩)
  | .fn tps r ps rest res, h => by
    simp only [Ty.subst_fn, Ty.fn.injEq, true_and]
    have hl : ∀ (l : List String), l ⊆
        r.freeVars ++ res.freeVars ++ ps.flatMap (·.freeVars) ++ ((rest.map (·.freeVars)).getD []) →
        ∀ a ∈ l, (Ty.under A tps).lookup a = (Ty.under B tps).lookup a := by
      intro l hl a ha
      rw [Ty.lookup_under, Ty.lookup_under]
      split
      · rfl
      · rename_i hc
        exact h a (by rw [Ty.freeVars_fn]; exact List.mem_filter.mpr ⟨hl ha, by simpa using hc⟩)
    refine ⟨Ty.subst_congr _ _ r (hl _ (by intro x hx; simp [hx])),
      List.map_congr_left fun p hp => Ty.subst_congr _ _ p (hl _ (by
        intro x hx; simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨p, hp, hx⟩))),
      ?_, Ty.subst_congr _ _ res (hl _ (by intro x hx; simp [hx]))⟩
    cases rest with
    | none => rfl
    | some u =>
      simp only [Option.map_some, Option.some.injEq]
      exact Ty.subst_congr _ _ u (hl _ (by intro x hx; simp [hx]))
  | .intrinsic n c, h => by
    cases c with
    | none => simp
    | some g =>
      simp only [Ty.subst_intrinsic, Option.map_some, Ty.intrinsic.injEq, Option.some.injEq, true_and]
      exact Ty.subst_congr A B g fun a ha => h a (by simpa using ha)
  | .never, _ | .unknown, _ | .undefined, _ | .null, _ | .boolean, _ | .number, _ | .nat, _
  | .string, _ | .lit _, _ => by simp
termination_by t => sizeOf t
decreasing_by all_goals
  simp_wf
  first
  | omega
  | (have := List.sizeOf_lt_of_mem hm; omega)
  | (have := List.sizeOf_lt_of_mem hp; omega)
  | (have := sizeOf_lt_of_mem_triple hf; omega)
  | (subst_vars; simp; omega)

/-- A type without free variables is unchanged by substitution. -/
theorem Ty.subst_closed {t : Ty} (h : t.freeVars = []) (A : List (String × Ty)) : t.subst A = t := by
  rw [Ty.subst_congr A [] t (fun a ha => by simp [h] at ha), Ty.subst_nil]

theorem Closed.under {σ : List (String × Ty)} (h : Closed σ) (tps : List String) :
    Closed (Ty.under σ tps) := fun p hp => h p (List.mem_filter.mp hp).1

/-- Substituting closed types and then others is substituting both, the closed ones first. -/
theorem Ty.subst_subst {A : List (String × Ty)} (hA : Closed A) (B : List (String × Ty)) :
    ∀ (t : Ty), (t.subst A).subst B = t.subst (A ++ B)
  | .var a => by
    simp only [Ty.subst_var, List.lookup_append]
    cases ha : A.lookup a with
    | none => simp
    | some u =>
      simp only [Option.getD_some, Option.some_or]
      exact Ty.subst_closed (hA (a, u) (lookup_mem ha)) B
  | .union ms => by
    simp only [Ty.subst_union, List.map_map, Ty.union.injEq]
    exact List.map_congr_left fun m hm => Ty.subst_subst hA B m
  | .array e ro => by simp only [Ty.subst_array, Ty.subst_subst hA B e]
  | .tuple ts ro => by
    simp only [Ty.subst_tuple, List.map_map, Ty.tuple.injEq, and_true]
    exact List.map_congr_left fun m hm => Ty.subst_subst hA B m
  | .object fs => by
    simp only [Ty.subst_object, List.map_map, Ty.object.injEq]
    apply List.map_congr_left
    rintro ⟨n, m, u⟩ hf
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    exact Ty.subst_subst hA B u
  | .fn tps r ps rest res => by
    have hA' := hA.under tps
    simp only [Ty.subst_fn, Ty.under_append, Ty.fn.injEq, true_and, List.map_map, Option.map_map]
    refine ⟨Ty.subst_subst hA' _ r, List.map_congr_left fun p hp => Ty.subst_subst hA' _ p, ?_,
      Ty.subst_subst hA' _ res⟩
    cases rest with
    | none => rfl
    | some u => simp only [Option.map_some, Function.comp_apply, Ty.subst_subst hA' _ u]
  | .intrinsic n c => by
    cases c with
    | none => simp
    | some g => simp only [Ty.subst_intrinsic, Option.map_some, Ty.subst_subst hA B g]
  | .never | .unknown | .undefined | .null | .boolean | .number | .nat | .string | .lit _ => by
    simp
termination_by t => sizeOf t
decreasing_by all_goals
  simp_wf
  first
  | omega
  | (have := List.sizeOf_lt_of_mem hm; omega)
  | (have := List.sizeOf_lt_of_mem hp; omega)
  | (have := sizeOf_lt_of_mem_triple hf; omega)

end JS.Types

namespace JS.Types

theorem ArgsHaveTypes.nil_none {W : StoreTy} : ∀ (args : List Value), ArgsHaveTypes W args [] none
  | [] => fun _ h => by cases h
  | _ :: vs => ArgsHaveTypes.nil_none (W := W) vs

/-- Arguments of the parameter types of a function type are arguments of those of a subtype. -/
theorem ArgsHaveTypes.of_paramsSub {W : StoreTy} :
    ∀ (args : List Value) (ps : List Ty) (rest : Option Ty) (ps' : List Ty) (rest' : Option Ty),
    paramsSub ps rest ps' rest' = true → ArgsHaveTypes W args ps' rest' → ArgsHaveTypes W args ps rest
  | [], [], _, _, _, _, _ => fun _ h => by cases h
  | [], p :: ps, rest, [], rest', h, _ => by
    have h' : sub .undefined p = true ∧ paramsSub ps rest [] rest' = true := by
      cases rest' <;> simp only [paramsSub, Bool.and_eq_true] at h <;> exact ⟨h.1.2, h.2⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ValueHasType.of_subtype (s := .undefined) rfl h'.1
    · exact ArgsHaveTypes.of_paramsSub [] ps rest [] rest' h'.2 (fun _ h => by cases h) q hq
  | [], p :: ps, rest, p' :: ps', rest', h, ha => by
    simp only [paramsSub, Bool.and_eq_true] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ValueHasType.of_subtype (ha p' (by simp)) h.1
    · exact ArgsHaveTypes.of_paramsSub [] ps rest ps' rest' h.2
        (fun r hr => ha r (List.mem_cons_of_mem _ hr)) q hq
  | v :: vs, p :: ps, rest, p' :: ps', rest', h, ha => by
    simp only [paramsSub, Bool.and_eq_true] at h
    exact ⟨ValueHasType.of_subtype ha.1 h.1, ArgsHaveTypes.of_paramsSub vs ps rest ps' rest' h.2 ha.2⟩
  | v :: vs, p :: ps, rest, [], none, h, ha => by
    simp only [paramsSub, Bool.and_eq_true] at h
    exact ⟨ValueHasType.of_subtype (s := .unknown) trivial h.1.1,
      ArgsHaveTypes.of_paramsSub vs ps rest [] none h.2 ha⟩
  | v :: vs, p :: ps, rest, [], some u, h, ha => by
    simp only [paramsSub, Bool.and_eq_true] at h
    exact ⟨ValueHasType.of_subtype ha.1 h.1.1, ArgsHaveTypes.of_paramsSub vs ps rest [] (some u) h.2 ha.2⟩
  | v :: vs, [], none, p' :: ps', rest', h, ha => by
    simp only [paramsSub, Bool.and_eq_true] at h
    exact ArgsHaveTypes.of_paramsSub vs [] none ps' rest' h.2 ha.2
  | v :: vs, [], some r, p' :: ps', rest', h, ha => by
    simp only [paramsSub, Bool.and_eq_true] at h
    exact ⟨ValueHasType.of_subtype ha.1 h.1, ArgsHaveTypes.of_paramsSub vs [] (some r) ps' rest' h.2 ha.2⟩
  | v :: vs, [], none, [], _, _, _ => ArgsHaveTypes.nil_none vs
  | v :: vs, [], some r, [], none, h, ha => by
    simp only [paramsSub] at h
    exact ⟨ValueHasType.of_subtype (s := .unknown) trivial h,
      ArgsHaveTypes.of_paramsSub vs [] (some r) [] none (by simpa [paramsSub] using h) ha⟩
  | v :: vs, [], some r, [], some u, h, ha => by
    simp only [paramsSub] at h
    exact ⟨ValueHasType.of_subtype ha.1 h, ArgsHaveTypes.of_paramsSub vs [] (some r) [] (some u)
      (by simpa [paramsSub] using h) ha.2⟩
termination_by args ps _ ps' _ => args.length + ps.length + ps'.length

end JS.Types

namespace JS.Types

@[simp] theorem Ty.binders_union (ms : List Ty) : (Ty.union ms).binders = ms.flatMap (·.binders) := by
  rw [Ty.binders]; simp

@[simp] theorem Ty.binders_array (t : Ty) (ro : Bool) : (Ty.array t ro).binders = t.binders := by
  rw [Ty.binders]

@[simp] theorem Ty.binders_tuple (ts : List Ty) (ro : Bool) :
    (Ty.tuple ts ro).binders = ts.flatMap (·.binders) := by
  rw [Ty.binders]; simp

@[simp] theorem Ty.binders_object (fs : List Field) :
    (Ty.object fs).binders = fs.flatMap (·.2.2.binders) := by
  rw [Ty.binders]; simp only [List.flatMap]; congr 1; exact List.attach_map_eq fs (fun f => f.2.2.binders)

@[simp] theorem Ty.binders_intrinsic (n : String) (c : Option Ty) :
    (Ty.intrinsic n c).binders = (c.map (·.binders)).getD [] := by
  rw [Ty.binders]; cases c <;> rfl

@[simp] theorem Ty.binders_fn (tps : List String) (r : Ty) (ps : List Ty) (rest : Option Ty) (res : Ty) :
    (Ty.fn tps r ps rest res).binders =
      tps ++ r.binders ++ res.binders ++ ps.flatMap (·.binders) ++ ((rest.map (·.binders)).getD []) := by
  rw [Ty.binders]
  cases rest <;> simp

theorem lookup_map_snd {Z : List (String × Ty)} {f : Ty → Ty} {a : String} :
    (Z.map fun p => (p.1, f p.2)).lookup a = (Z.lookup a).map f := by
  induction Z with
  | nil => rfl
  | cons p Z ih =>
    rcases p with ⟨b, u⟩
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp_all

theorem under_map_snd (Z : List (String × Ty)) (f : Ty → Ty) (tps : List String) :
    Ty.under (Z.map fun p => (p.1, f p.2)) tps = (Ty.under Z tps).map fun p => (p.1, f p.2) := by
  simp [Ty.under, List.filter_map, Function.comp_def]

/-- Substituting type arguments and then closed types is one substitution, when no binder inside
the type captures a type variable of the arguments. -/
theorem Ty.subst_subst_args {σ : List (String × Ty)} (hσ : Closed σ) :
    ∀ (Z : List (String × Ty)) (t : Ty), (∀ p ∈ Z, ∀ a ∈ p.2.freeVars, a ∉ t.binders) →
      (t.subst Z).subst σ = t.subst ((Z.map fun p => (p.1, p.2.subst σ)) ++ σ)
  | Z, .var a, _ => by
    simp only [Ty.subst_var, List.lookup_append, lookup_map_snd]
    cases Z.lookup a <;> simp
  | Z, .union ms, h => by
    simp only [Ty.subst_union, List.map_map, Ty.union.injEq]
    exact List.map_congr_left fun m hm => Ty.subst_subst_args hσ Z m fun p hp a ha hb =>
      h p hp a ha (by simp only [Ty.binders_union, List.mem_flatMap]; exact ⟨m, hm, hb⟩)
  | Z, .array e ro, h => by
    simp only [Ty.subst_array, Ty.subst_subst_args hσ Z e fun p hp a ha hb => h p hp a ha (by simpa using hb)]
  | Z, .tuple ts ro, h => by
    simp only [Ty.subst_tuple, List.map_map, Ty.tuple.injEq, and_true]
    exact List.map_congr_left fun m hm => Ty.subst_subst_args hσ Z m fun p hp a ha hb =>
      h p hp a ha (by simp only [Ty.binders_tuple, List.mem_flatMap]; exact ⟨m, hm, hb⟩)
  | Z, .object fs, h => by
    simp only [Ty.subst_object, List.map_map, Ty.object.injEq]
    apply List.map_congr_left
    rintro ⟨n, m, u⟩ hf
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    exact Ty.subst_subst_args hσ Z u fun p hp a ha hb =>
      h p hp a ha (by simp only [Ty.binders_object, List.mem_flatMap]; exact ⟨(n, m, u), hf, hb⟩)
  | Z, .fn tps r ps rest res, h => by
    have hσ' := hσ.under tps
    have hZ : ∀ p ∈ Ty.under Z tps, p.2.subst (Ty.under σ tps) = p.2.subst σ := by
      intro p hp
      apply Ty.subst_congr
      intro a ha
      rw [Ty.lookup_under]
      have : a ∉ tps := fun hat =>
        h p (List.mem_filter.mp hp).1 a ha (by rw [Ty.binders_fn]; simp [hat])
      simp [this]
    have hmap : (Ty.under Z tps).map (fun p => (p.1, p.2.subst (Ty.under σ tps))) =
        (Ty.under Z tps).map (fun p => (p.1, p.2.subst σ)) :=
      List.map_congr_left fun p hp => by rw [hZ p hp]
    have conv : ∀ x : Ty, (x.subst (Ty.under Z tps)).subst (Ty.under σ tps) =
        x.subst ((Ty.under Z tps).map (fun p => (p.1, p.2.subst (Ty.under σ tps))) ++ Ty.under σ tps) →
        (x.subst (Ty.under Z tps)).subst (Ty.under σ tps) =
          x.subst (Ty.under ((Z.map fun p => (p.1, p.2.subst σ)) ++ σ) tps) := by
      intro x e
      rw [e, hmap, Ty.under_append, under_map_snd]
    have hyg : ∀ x : Ty, (∀ b, b ∈ x.binders → b ∈ (Ty.fn tps r ps rest res).binders) →
        ∀ p ∈ Ty.under Z tps, ∀ a ∈ p.2.freeVars, a ∉ x.binders :=
      fun x hx p hp a ha hb => h p (List.mem_filter.mp hp).1 a ha (hx a hb)
    simp only [Ty.subst_fn, Ty.fn.injEq, true_and, List.map_map, Option.map_map]
    refine ⟨conv r (Ty.subst_subst_args hσ' _ r (hyg r fun b hb => by simp [hb])),
      List.map_congr_left fun p hp => conv p (Ty.subst_subst_args hσ' _ p (hyg p fun b hb => by
        rw [Ty.binders_fn]; simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨p, hp, hb⟩))),
      ?_, conv res (Ty.subst_subst_args hσ' _ res (hyg res fun b hb => by simp [hb]))⟩
    cases rest with
    | none => rfl
    | some u =>
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
      exact conv u (Ty.subst_subst_args hσ' _ u (hyg u fun b hb => by simp [hb]))
  | Z, .intrinsic n c, h => by
    cases c with
    | none => simp
    | some g =>
      simp only [Ty.subst_intrinsic, Option.map_some]
      rw [Ty.subst_subst_args hσ Z g fun p hp a ha hb => h p hp a ha (by simpa using hb)]
  | Z, .never, _ | Z, .unknown, _ | Z, .undefined, _ | Z, .null, _ | Z, .boolean, _ | Z, .number, _
  | Z, .nat, _ | Z, .string, _ | Z, .lit _, _ => by simp
termination_by _ t => sizeOf t
decreasing_by all_goals
  simp_wf
  first
  | omega
  | (have := List.sizeOf_lt_of_mem hm; omega)
  | (have := List.sizeOf_lt_of_mem hp; omega)
  | (have := sizeOf_lt_of_mem_triple hf; omega)
  | (subst_vars; simp; omega)

end JS.Types

namespace JS.Types

theorem lookup_isSome_of_mem' {β : Type} : ∀ {l : List (String × β)} {x : String},
    x ∈ l.map (·.1) → (l.lookup x).isSome = true
  | [], _, h => by simp at h
  | (y, b) :: l, x, h => by
    simp only [List.lookup_cons]
    split
    · rfl
    · rename_i hne
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp at hne
      · exact lookup_isSome_of_mem' h

/-- The free variables after substituting closed types are free before and not substituted. -/
theorem Ty.freeVars_subst {σ : List (String × Ty)} (hσ : Closed σ) :
    ∀ (t : Ty), ∀ a ∈ (t.subst σ).freeVars, a ∈ t.freeVars ∧ σ.lookup a = none
  | .var b, a, ha => by
    simp only [Ty.subst_var] at ha
    cases hb : σ.lookup b with
    | none => rw [hb] at ha; simp at ha; subst ha; simp [hb]
    | some u => rw [hb] at ha; simp only [Option.getD_some] at ha; rw [hσ (b, u) (lookup_mem hb)] at ha; cases ha
  | .union ms, a, ha => by
    simp only [Ty.subst_union, Ty.freeVars_union, List.flatMap_map, List.mem_flatMap] at ha ⊢
    obtain ⟨m, hm, ha⟩ := ha
    obtain ⟨h1, h2⟩ := Ty.freeVars_subst hσ m a ha
    exact ⟨⟨m, hm, h1⟩, h2⟩
  | .array e ro, a, ha => by
    simp only [Ty.subst_array, Ty.freeVars_array] at ha ⊢
    exact Ty.freeVars_subst hσ e a ha
  | .tuple ts ro, a, ha => by
    simp only [Ty.subst_tuple, Ty.freeVars_tuple, List.flatMap_map, List.mem_flatMap] at ha ⊢
    obtain ⟨m, hm, ha⟩ := ha
    obtain ⟨h1, h2⟩ := Ty.freeVars_subst hσ m a ha
    exact ⟨⟨m, hm, h1⟩, h2⟩
  | .object fs, a, ha => by
    simp only [Ty.subst_object, Ty.freeVars_object, List.flatMap_map, List.mem_flatMap] at ha ⊢
    obtain ⟨⟨n, m, u⟩, hf, ha⟩ := ha
    obtain ⟨h1, h2⟩ := Ty.freeVars_subst hσ u a ha
    exact ⟨⟨(n, m, u), hf, h1⟩, h2⟩
  | .fn tps r ps rest res, a, ha => by
    have hσ' := hσ.under tps
    simp only [Ty.subst_fn, Ty.freeVars_fn, List.mem_filter, List.mem_append, List.flatMap_map,
      List.mem_flatMap] at ha ⊢
    obtain ⟨ha, hnt⟩ := ha
    have hnt' : a ∉ tps := by simpa using hnt
    have fix : (Ty.under σ tps).lookup a = none → σ.lookup a = none := by
      rw [Ty.lookup_under]; simp [hnt']
    refine ⟨⟨?_, hnt⟩, ?_⟩
    · rcases ha with ((h | h) | ⟨p, hp, h⟩) | h
      · exact .inl (.inl (.inl (Ty.freeVars_subst hσ' r a h).1))
      · exact .inl (.inl (.inr (Ty.freeVars_subst hσ' res a h).1))
      · exact .inl (.inr ⟨p, hp, (Ty.freeVars_subst hσ' p a h).1⟩)
      · cases rest with
        | none => simp at h
        | some u =>
          simp only [Option.map_some, Option.getD_some] at h ⊢
          exact .inr (Ty.freeVars_subst hσ' u a h).1
    · rcases ha with ((h | h) | ⟨p, hp, h⟩) | h
      · exact fix (Ty.freeVars_subst hσ' r a h).2
      · exact fix (Ty.freeVars_subst hσ' res a h).2
      · exact fix (Ty.freeVars_subst hσ' p a h).2
      · cases rest with
        | none => simp at h
        | some u =>
          simp only [Option.map_some, Option.getD_some] at h
          exact fix (Ty.freeVars_subst hσ' u a h).2
  | .intrinsic n c, a, ha => by
    cases c with
    | none => simp at ha
    | some g =>
      simp only [Ty.subst_intrinsic, Option.map_some, Ty.freeVars_intrinsic, Option.getD_some] at ha ⊢
      exact Ty.freeVars_subst hσ g a ha
  | .never, _, ha | .unknown, _, ha | .undefined, _, ha | .null, _, ha | .boolean, _, ha
  | .number, _, ha | .nat, _, ha | .string, _, ha | .lit _, _, ha => by simp [Ty.freeVars] at ha
termination_by t => sizeOf t
decreasing_by all_goals
  simp_wf
  first
  | omega
  | (have := List.sizeOf_lt_of_mem hm; omega)
  | (have := List.sizeOf_lt_of_mem hp; omega)
  | (have := sizeOf_lt_of_mem_triple hf; omega)
  | (subst_vars; simp; omega)

/-- A type mentioning only substituted type parameters becomes closed under closed types. -/
theorem Ty.subst_closed_of_wf {σ : List (String × Ty)} {Γ : Ctx} (hσ : Closed σ)
    (hk : σ.map (·.1) = Γ.tvars) {t : Ty} (ht : Γ.wf t = true) : (t.subst σ).freeVars = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨h1, h2⟩ := Ty.freeVars_subst hσ t a ha
  have : a ∈ Γ.tvars := by simpa using List.all_eq_true.mp ht a h1
  rw [← hk] at this
  have := lookup_isSome_of_mem' this
  rw [h2] at this; cases this

theorem lookup_none_of_keys {σ : List (String × Ty)} {tps : List String} (hσ : σ.map (·.1) = tps) {a : String} (ha : a ∉ tps) : σ.lookup a = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  have : p.1 ∈ tps := hσ ▸ List.mem_map_of_mem hp
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  exact ha this


theorem zip_map_snd {α β : Type} (f : β → β) : ∀ (l : List α) (m : List β),
    (l.zip m).map (fun p => (p.1, f p.2)) = l.zip (m.map f)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by simp [zip_map_snd f l m]

end JS.Types
