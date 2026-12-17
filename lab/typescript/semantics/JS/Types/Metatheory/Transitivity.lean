import JS.Types.Metatheory.Subtyping

namespace JS.Types

theorem sub_lit (l : Lit) (t : Ty) : sub (.lit l) t = litBelow l t := by
  cases t with
  | union ts =>
    rw [sub.eq_def, litBelow.eq_def]
    apply Bool.eq_iff_iff.mpr
    simp only [subAny_iff, List.any_eq_true, Subtype.exists, List.mem_attach, true_and, exists_prop]
    exact exists_congr fun t => and_congr_right fun _ => by rw [sub_lit]
  | _ => simp [sub, litBelow]
termination_by sizeOf t
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

private theorem litBelow_number_equal {n m : Number} (he : Number.equal n m = true) (t : Ty)
    (h : litBelow (.num m) t = true) : litBelow (.num n) t = true := by
  cases t with
  | union ts =>
    rw [litBelow.eq_def] at h ⊢
    obtain ⟨⟨t, ht⟩, _, hh⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, litBelow_number_equal he t hh⟩
  | lit l =>
    cases l with
    | bool _ | str _ => simp [litBelow] at h
    | num k =>
      simp only [litBelow, Bool.or_eq_true, beq_iff_eq, Lit.num.injEq] at h ⊢
      rcases h with rfl | h
      · exact Or.inr he
      · exact Or.inr (Number.equal_trans he h)
  | nat =>
    simp only [litBelow, Lit.isNat] at h ⊢
    exact (Number.isNatValued_eq_of_equal he).trans h
  | _ => first
    | (solve | simp only [litBelow])
    | simpa only [litBelow] using h
termination_by sizeOf t
decreasing_by all_goals (simp_wf; have := List.sizeOf_lt_of_mem ht; simp_all; omega)

private theorem litBelow_trans (l : Lit) (b c : Ty)
    (hab : litBelow l b = true) (hbc : sub b c = true) : litBelow l c = true := by
  cases b with
  | union bs =>
    rw [litBelow.eq_def] at hab
    obtain ⟨⟨m, hm⟩, _, hh⟩ := List.any_eq_true.mp hab
    exact litBelow_trans l m c hh (sub_union_left.mp hbc m hm)
  | boolean =>
    have hh := sub_boolean.mp hbc
    cases l with
    | bool v => cases v <;> simp_all [litBelow]
    | _ => simp [litBelow] at hab
  | lit k =>
    rw [sub_lit] at hbc
    rw [litBelow.eq_def] at hab
    simp only [Bool.or_eq_true, beq_iff_eq] at hab
    rcases hab with rfl | hab
    · exact hbc
    · cases l <;> cases k <;> simp_all only [Bool.false_eq_true]
      exact litBelow_number_equal hab c hbc
  | undefined | null | never | var _ | array _ _ | tuple _ _ | object _ | fn _ _ _ _ _ | intrinsic _ _ =>
    simp [litBelow] at hab
  | unknown | number | string | nat =>
    cases c with
    | unknown => simp [litBelow]
    | union cs =>
      rw [sub.eq_def] at hbc
      obtain ⟨m, hm, hh⟩ := subAny_iff.mp hbc
      exact litBelow_union_intro hm (litBelow_trans l _ m hab hh)
    | _ => first
      | exact hab
      | (cases l <;> simp_all [litBelow, sub, Lit.isNat])
termination_by sizeOf b + sizeOf c
decreasing_by all_goals
  simp_wf
  first
  | (have := List.sizeOf_lt_of_mem hm; simp_all; omega)

private def ParamTypes (ps : List Ty) (r : Option Ty) : List Ty :=
  ps ++ r.toList ++ [.unknown, .undefined]

private theorem paramsSub_trans (ps qs rs : List Ty) (p q r : Option Ty)
    (ht : ∀ a ∈ ParamTypes ps p, ∀ b ∈ ParamTypes qs q, ∀ c ∈ ParamTypes rs r,
      sub c b = true → sub b a = true → sub c a = true)
    (hpq : paramsSub ps p qs q = true) (hqr : paramsSub qs q rs r = true) :
    paramsSub ps p rs r = true := by
  have tail (ps' qs' rs' : List Ty)
      (hp : ∀ a ∈ ps', a ∈ ps) (hq : ∀ b ∈ qs', b ∈ qs) (hr : ∀ c ∈ rs', c ∈ rs) :
      ∀ a ∈ ParamTypes ps' p, ∀ b ∈ ParamTypes qs' q, ∀ c ∈ ParamTypes rs' r,
        sub c b = true → sub b a = true → sub c a = true := by
    intro a ha b hb c hc
    have mem {xs ys : List Ty} (hs : ∀ t ∈ xs, t ∈ ys) {z : Ty} {r : Option Ty}
        (h : z ∈ ParamTypes xs r) : z ∈ ParamTypes ys r := by
      simp only [ParamTypes, List.mem_append] at h ⊢
      exact h.imp (Or.imp (hs z) id) id
    exact ht a (mem hp ha) b (mem hq hb) c (mem hr hc)
  cases ps with
  | nil =>
    cases qs with
    | nil =>
      cases rs with
      | nil =>
        clear tail
        cases p <;> cases q <;> cases r <;>
          simp only [paramsSub] at hpq hqr ⊢ <;>
          simp only [ParamTypes, List.mem_append, List.mem_cons, List.mem_nil_iff,
            Option.toList_none, Option.toList_some, or_false] at ht <;> grind (ematch := 12) [sub_unknown]
      | cons c cs =>
        have ih := paramsSub_trans [] [] cs p q r (tail [] [] cs (by simp) (by simp) (by intro t ht; exact List.mem_cons_of_mem _ ht))
        clear tail
        cases p <;> cases q <;> cases r <;>
          simp only [paramsSub, Bool.and_eq_true] at hpq hqr ih ⊢ <;>
          simp only [ParamTypes, List.mem_append, List.mem_cons, List.mem_nil_iff,
            Option.toList_none, Option.toList_some, or_false] at ht <;> grind (ematch := 12) [sub_unknown]
    | cons b bs =>
      cases rs with
      | nil =>
        have ih := paramsSub_trans [] bs [] p q r (tail [] bs [] (by simp) (by intro t ht; exact List.mem_cons_of_mem _ ht) (by simp))
        clear tail
        cases p <;> cases q <;> cases r <;>
          simp only [paramsSub, Bool.and_eq_true] at hpq hqr ih ⊢ <;>
          simp only [ParamTypes, List.mem_append, List.mem_cons, List.mem_nil_iff,
            Option.toList_none, Option.toList_some, or_false] at ht <;> grind (ematch := 12) [sub_unknown]
      | cons c cs =>
        have ih := paramsSub_trans [] bs cs p q r (tail [] bs cs (by simp) (by intro t ht; exact List.mem_cons_of_mem _ ht) (by intro t ht; exact List.mem_cons_of_mem _ ht))
        clear tail
        cases p <;> cases q <;> cases r <;>
          simp only [paramsSub, Bool.and_eq_true] at hpq hqr ih ⊢ <;>
          simp only [ParamTypes, List.mem_append, List.mem_cons, List.mem_nil_iff,
            Option.toList_none, Option.toList_some, or_false] at ht <;> grind (ematch := 12) [sub_unknown]
  | cons a as =>
    cases qs with
    | nil =>
      cases rs with
      | nil =>
        have ih := paramsSub_trans as [] [] p q r (tail as [] [] (by intro t ht; exact List.mem_cons_of_mem _ ht) (by simp) (by simp))
        clear tail
        cases p <;> cases q <;> cases r <;>
          simp only [paramsSub, Bool.and_eq_true] at hpq hqr ih ⊢ <;>
          simp only [ParamTypes, List.mem_append, List.mem_cons, List.mem_nil_iff,
            Option.toList_none, Option.toList_some, or_false] at ht <;> grind (ematch := 12) [sub_unknown]
      | cons c cs =>
        have ih := paramsSub_trans as [] cs p q r (tail as [] cs (by intro t ht; exact List.mem_cons_of_mem _ ht) (by simp) (by intro t ht; exact List.mem_cons_of_mem _ ht))
        clear tail
        cases p <;> cases q <;> cases r <;>
          simp only [paramsSub, Bool.and_eq_true] at hpq hqr ih ⊢ <;>
          simp only [ParamTypes, List.mem_append, List.mem_cons, List.mem_nil_iff,
            Option.toList_none, Option.toList_some, or_false] at ht <;> grind (ematch := 12) [sub_unknown]
    | cons b bs =>
      cases rs with
      | nil =>
        have ih := paramsSub_trans as bs [] p q r (tail as bs [] (by intro t ht; exact List.mem_cons_of_mem _ ht) (by intro t ht; exact List.mem_cons_of_mem _ ht) (by simp))
        clear tail
        cases p <;> cases q <;> cases r <;>
          simp only [paramsSub, Bool.and_eq_true] at hpq hqr ih ⊢ <;>
          simp only [ParamTypes, List.mem_append, List.mem_cons, List.mem_nil_iff,
            Option.toList_none, Option.toList_some, or_false] at ht <;> grind (ematch := 12) [sub_unknown]
      | cons c cs =>
        have ih := paramsSub_trans as bs cs p q r (tail as bs cs (by intro t ht; exact List.mem_cons_of_mem _ ht) (by intro t ht; exact List.mem_cons_of_mem _ ht) (by intro t ht; exact List.mem_cons_of_mem _ ht))
        simp only [paramsSub, Bool.and_eq_true] at hpq hqr ⊢
        exact ⟨ht a (by simp [ParamTypes]) b (by simp [ParamTypes]) c (by simp [ParamTypes]) hqr.1 hpq.1,
          ih hpq.2 hqr.2⟩
termination_by ps.length + qs.length + rs.length

private def Compose (ss ts us : List Ty) : Prop :=
  ∀ a ∈ ss, ∀ b ∈ ts, ∀ c ∈ us,
    (sub a b = true → sub b c = true → sub a c = true) ∧
    (sub c b = true → sub b a = true → sub c a = true)

private theorem tupleSub_trans (ss ts us : List Ty) (r q : Bool)
    (ht : Compose ss ts us) (hr : r = true → q = true)
    (hab : tupleSub ss ts r = true) (hbc : tupleSub ts us q = true) :
    tupleSub ss us q = true := by
  cases ss with
  | nil => cases ts <;> cases us <;> simp_all [tupleSub]
  | cons a as =>
    cases ts with
    | nil => simp [tupleSub] at hab
    | cons b bs =>
      cases us with
      | nil => simp [tupleSub] at hbc
      | cons c cs =>
        have ih := tupleSub_trans as bs cs r q
          (fun a ha b hb c hc => ht a (by simp [ha]) b (by simp [hb]) c (by simp [hc])) hr
        have hh := ht a (by simp) b (by simp) c (by simp)
        cases r <;> cases q <;> simp_all only [tupleSub, Bool.and_eq_true,
          Bool.false_or, Bool.true_or, true_and, and_true, Bool.false_eq_true] <;> grind
termination_by ss.length

private theorem tupleSub_allSub (ss ts : List Ty) (r : Bool) (u : Ty)
    (ht : ∀ a ∈ ss, ∀ b ∈ ts, sub a b = true → sub b u = true → sub a u = true)
    (hab : tupleSub ss ts r = true) (hbc : allSub ts u = true) : allSub ss u = true := by
  cases ss with
  | nil => simp [allSub]
  | cons a as =>
    cases ts with
    | nil => simp [tupleSub] at hab
    | cons b bs =>
      simp only [tupleSub, Bool.and_eq_true] at hab
      simp only [allSub, Bool.and_eq_true] at hbc ⊢
      exact ⟨ht a (by simp) b (by simp) hab.1.1 hbc.1,
        tupleSub_allSub as bs r u (fun a ha b hb => ht a (by simp [ha]) b (by simp [hb])) hab.2 hbc.2⟩
termination_by ss.length

theorem fieldsSub_iff (fs gs : List Field) : fieldsSub fs gs = true ↔
    ∀ n m t, (n, m, t) ∈ gs → fieldSub fs n m t = true := by
  induction gs with
  | nil => simp [fieldsSub]
  | cons f gs ih => rcases f with ⟨n, m, t⟩; simp [fieldsSub, ih]; grind

theorem fieldSub_iff (fs : List Field) (n : String) (m : FieldMode) (t : Ty) :
    fieldSub fs n m t = true ↔ ∃ k u, fs.lookup n = some (k, u) ∧
      (!k.optional || m.optional) = true ∧
      (if m.readonly then sub u t else !k.readonly && sub u t && sub t u) = true := by
  induction fs with
  | nil => simp [fieldSub]
  | cons f fs ih =>
    rcases f with ⟨name, mode, ty⟩
    by_cases hn : name = n
    · subst name; simp [fieldSub]; grind
    · simp [fieldSub, List.lookup_cons, hn, ih, show (n == name) = false by simp [Ne.symm hn]]

theorem lookup_mem {fs : List (String × α)} {n : String} {v : α}
    (h : fs.lookup n = some v) : (n, v) ∈ fs := by
  obtain ⟨a, b, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem fieldsSub_trans (fs gs hs : List Field)
    (ht : Compose (fs.map (·.2.2)) (gs.map (·.2.2)) (hs.map (·.2.2)))
    (hab : fieldsSub fs gs = true) (hbc : fieldsSub gs hs = true) : fieldsSub fs hs = true := by
  apply (fieldsSub_iff fs hs).mpr
  intro n mode ty hm
  obtain ⟨mid, u, hu, hopt, hsub⟩ := (fieldSub_iff gs n mode ty).mp ((fieldsSub_iff gs hs).mp hbc n mode ty hm)
  have hmu : (n, mid, u) ∈ gs := lookup_mem hu
  obtain ⟨src, v, hv, hopt', hsub'⟩ := (fieldSub_iff fs n mid u).mp ((fieldsSub_iff fs gs).mp hab n mid u hmu)
  apply (fieldSub_iff fs n mode ty).mpr
  refine ⟨src, v, hv, ?_, ?_⟩
  · cases ho : src.optional <;> cases hp : mid.optional <;> cases hq : mode.optional <;> simp_all
  · have hh := ht v (List.mem_map.mpr ⟨(n, src, v), lookup_mem hv, rfl⟩)
      u (List.mem_map.mpr ⟨(n, mid, u), hmu, rfl⟩) ty (List.mem_map.mpr ⟨(n, mode, ty), hm, rfl⟩)
    cases hr : mode.readonly <;> cases hq : mid.readonly <;> simp_all <;> grind

private theorem param_size {ps : List Ty} {r : Option Ty} {t : Ty}
    (h : t ∈ ParamTypes ps r) : sizeOf t ≤ sizeOf ps + sizeOf r := by
  simp only [ParamTypes, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with (h | h) | rfl | rfl
  · have := List.sizeOf_lt_of_mem h; omega
  · cases r with
    | none => simp at h
    | some u => simp only [Option.toList_some, List.mem_singleton] at h; subst t; simp; omega
  · cases ps <;> cases r <;> simp <;> omega
  · cases ps <;> cases r <;> simp <;> omega

private theorem param_bound {ps : List Ty} {r : Option Ty} {t : Ty}
    (h : t ∈ ps ∨ r = some t ∨ t = .unknown ∨ t = .undefined) :
    sizeOf t ≤ sizeOf ps + sizeOf r := by
  apply param_size
  simpa [ParamTypes] using h

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
theorem sub_trans (a b c : Ty) (hab : sub a b = true) (hbc : sub b c = true) : sub a c = true := by
  cases a with
  | never => exact never_sub c
  | union ss =>
    apply sub_union_left.mpr
    intro m hm
    exact sub_trans m b c (sub_union_left.mp hab m hm) hbc
  | boolean =>
    exact sub_boolean.mpr ⟨litBelow_trans _ b c (sub_boolean.mp hab).1 hbc,
      litBelow_trans _ b c (sub_boolean.mp hab).2 hbc⟩
  | lit l =>
    rw [sub_lit] at hab ⊢
    exact litBelow_trans l b c hab hbc
  | intrinsic n g =>
    cases b with
    | union bs =>
      rw [sub.eq_def] at hab
      obtain ⟨m, hm, hsub⟩ := subAny_iff.mp hab
      exact sub_trans _ m c hsub (sub_union_left.mp hbc m hm)
    | unknown =>
      cases c with
      | unknown => exact sub_unknown _
      | union cs =>
        rw [sub.eq_def] at hbc
        obtain ⟨m, hm, hsub⟩ := subAny_iff.mp hbc
        exact sub_union_intro _ hm (sub_trans _ _ m hab hsub)
      | _ => simp [sub] at hbc
    | intrinsic n' g' =>
      simp only [sub, Bool.and_eq_true, beq_iff_eq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      exact hbc
    | fn tps r ps rest res =>
      cases g with
      | none => simp [sub] at hab
      | some g =>
        have hab' : sub g (.fn tps r ps rest res) = true := by simpa only [sub] using hab
        cases c with
        | unknown => exact sub_unknown _
        | union cs =>
          rw [sub.eq_def] at hbc
          obtain ⟨m, hm, hsub⟩ := subAny_iff.mp hbc
          exact sub_union_intro _ hm (sub_trans _ _ m hab hsub)
        | fn tps' r' ps' rest' res' =>
          have := sub_trans g _ _ hab' hbc
          simp only [sub]
          exact this
        | _ => simp [sub] at hbc
    | _ => simp [sub] at hab
  | unknown | undefined | null | number | string | nat | var _
  | array _ _ | tuple _ _ | object _ | fn _ _ _ _ _ =>
    cases b with
    | union bs =>
      rw [sub.eq_def] at hab
      obtain ⟨m, hm, hsub⟩ := subAny_iff.mp hab
      exact sub_trans _ m c hsub (sub_union_left.mp hbc m hm)
    | never | boolean | lit _ => simp [sub] at hab
    | _ => first
      | (solve | simp [sub] at hab)
      | (cases c with
        | unknown => exact sub_unknown _
        | union cs =>
          rw [sub.eq_def] at hbc
          obtain ⟨m, hm, hsub⟩ := subAny_iff.mp hbc
          exact sub_union_intro _ hm (sub_trans _ _ m hab hsub)
        | _ => first
          | (solve | simp [sub] at hbc)
          | (simp only [sub] at hab hbc ⊢ <;>
             first
             | (solve | simp_all only [beq_iff_eq])
             | (solve |
                 rename_i s r t q u p
                 have hf := sub_trans s t u
                 have hr := sub_trans u t s
                 cases r <;> cases q <;> cases p <;>
                   simp only [Bool.and_eq_true, Bool.not_false, Bool.not_true, Bool.true_and,
                     Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hab hbc ⊢ <;> grind)
             | (solve |
                 rename_i ss r t q u p
                 cases q <;> simp only [sub] at hab
                 · contradiction
                 · cases p <;> simp_all only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                   rw [sub.eq_def]
                   exact allSub_iff.mpr fun a ha => sub_trans a t u (allSub_iff.mp hab a ha) hbc)
             | (solve |
                 rename_i ss r ts q u p
                 cases p <;> simp only [sub] at hbc ⊢
                 · contradiction
                 · simp only [Bool.and_eq_true] at hab
                   exact tupleSub_allSub ss ts q u (fun a ha b hb => sub_trans a b u) hab.2 hbc)
             | (solve |
                 rename_i ss r ts q us p
                 have hh : Compose ss ts us := by
                   intro a ha b hb c hc
                   exact ⟨sub_trans a b c, sub_trans c b a⟩
                 have ih := tupleSub_trans ss ts us q p hh
                 cases r <;> cases q <;> cases p <;>
                   simp_all only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true] <;> grind)
             | (solve |
                 rename_i fs gs hs
                 simp only [Bool.or_eq_true, beq_iff_eq] at hab hbc ⊢
                 rcases hab with rfl | hab
                 · exact hbc
                 rcases hbc with rfl | hbc
                 · exact Or.inr hab
                 apply Or.inr
                 apply fieldsSub_trans fs gs hs ?_ hab hbc
                 intro a ha b hb c hc
                 obtain ⟨⟨an, am, a'⟩, ha, rfl⟩ := List.mem_map.mp ha
                 obtain ⟨⟨bn, bm, b'⟩, hb, rfl⟩ := List.mem_map.mp hb
                 obtain ⟨⟨cn, cm, c'⟩, hc, rfl⟩ := List.mem_map.mp hc
                 exact ⟨sub_trans a' b' c', sub_trans c' b' a'⟩)
             | (solve |
                 rename_i aps ar ap ax av bps br bp bx bv cps cr cp cx cv
                 simp only [Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
                 refine ⟨⟨⟨hab.1.1.1.trans hbc.1.1.1,
                   sub_trans cr br ar hbc.1.1.2 hab.1.1.2⟩,
                   sub_trans av bv cv hab.1.2 hbc.1.2⟩, ?_⟩
                 apply paramsSub_trans ap bp cp ax bx cx ?_ hab.2 hbc.2
                 intro a ha b hb c hc
                 exact sub_trans c b a)))
termination_by sizeOf a + sizeOf b + sizeOf c
decreasing_by all_goals
  simp_wf
  simp_all only [ParamTypes]
  first
  | (have := List.sizeOf_lt_of_mem hm; simp_all; omega)
  | (have := List.sizeOf_lt_of_mem ha; have := List.sizeOf_lt_of_mem hb;
      have := List.sizeOf_lt_of_mem hc; simp_all; omega)
  | (have := List.sizeOf_lt_of_mem ha; have := List.sizeOf_lt_of_mem hb; simp_all; omega)
  | (have := List.sizeOf_lt_of_mem ha; simp_all; omega)
  | (simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, Option.mem_toList, or_false, or_assoc] at ha hb hc
     have := param_bound ha
     have := param_bound hb
     have := param_bound hc
     simp_all
     omega)
  | (simp_all <;> omega)

/-- A value can be used through any supertype of its current view. -/
theorem ValueHasType.of_subtype {W : StoreTy} {v : Value} {s t : Ty}
    (hv : ValueHasType W v s) (hst : sub s t = true) : ValueHasType W v t :=
  hv.sub_of_trans sub_trans s t hst

/-- Storage-view compatibility composes without changing the storage type. -/
theorem ObjTy.view_sub {d : ObjTy} {s t : Ty} (hds : sub d.view s = true) (hst : sub s t = true) :
    sub d.view t = true := sub_trans _ _ _ hds hst

/-- A mutable view accepts writes only at a type equivalent to its storage element type. -/
theorem mutable_array_write {W : StoreTy} {v : Value} {storage view : Ty}
    (h : sub (.array storage false) (.array view false) = true) (hv : ValueHasType W v view) :
    ValueHasType W v storage := by
  have hh := mutable_array_invariant h
  simp only [equiv, Bool.and_eq_true] at hh
  exact hv.of_subtype hh.2

/-- Each mutable tuple position has a type equivalent to the corresponding storage position. -/
theorem tupleSub_mutable_iff (ss ts : List Ty) : tupleSub ss ts false = true ↔
    ss.length = ts.length ∧ (ss.zipWith equiv ts).all id = true := by
  induction ss generalizing ts with
  | nil => cases ts <;> simp [tupleSub]
  | cons s ss ih =>
    cases ts with
    | nil => simp [tupleSub]
    | cons t ts => simp [tupleSub, List.zipWith, equiv, ih]; grind

/-- A mutable property view accepts writes at the storage property's type. -/
theorem mutable_field_write {W : StoreTy} {v : Value} {fs gs : List Field} {name : String}
    {src dst : FieldMode} {s t : Ty} (hview : sub (.object fs) (.object gs) = true)
    (hsrc : fs.lookup name = some (src, s)) (hdst : gs.lookup name = some (dst, t))
    (hmut : dst.readonly = false) (hv : ValueHasType W v t) : ValueHasType W v s := by
  simp only [sub, Bool.or_eq_true, beq_iff_eq] at hview
  rcases hview with rfl | hview
  · have hh := Option.some.inj (hsrc.symm.trans hdst)
    cases hh
    exact hv
  · have hf := (fieldsSub_iff fs gs).mp hview name dst t (lookup_mem hdst)
    obtain ⟨mode, u, hu, _, hsub⟩ := (fieldSub_iff fs name dst t).mp hf
    have hh := Option.some.inj (hsrc.symm.trans hu)
    cases hh
    simp only [hmut, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsub
    exact hv.of_subtype hsub.2

theorem eraseDups_length_le : ∀ (n : Nat) (l : List String), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    have h₁ := eraseDups_length_le n (as.filter fun b => !b == a)
      (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))
    have h₂ := List.length_filter_le (fun b => !b == a) as
    simp only [List.length_cons]
    omega
  | 0, _ :: _, h => by simp at h

theorem nodup_of_eraseDups_length : ∀ (n : Nat) (l : List String), l.length ≤ n →
    l.eraseDups.length = l.length → l.Nodup
  | _, [], _, _ => List.nodup_nil
  | n + 1, a :: as, hn, h => by
    rw [List.eraseDups_cons] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have hle := eraseDups_length_le as.length (as.filter fun b => !b == a)
      (List.length_filter_le _ _)
    have hf := List.length_filter_le (fun b => !b == a) as
    have hall : (as.filter fun b => !b == a).length = as.length := by omega
    have heq : as.filter (fun b => !b == a) = as := List.filter_eq_self.mpr (by
      intro b hb
      exact List.length_filter_eq_length_iff.mp hall b hb)
    rw [heq] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_of_eraseDups_length n as (by simp at hn; omega) h⟩
    have := List.length_filter_eq_length_iff.mp hall a ha
    simp at this
  | 0, _ :: _, hn, _ => by simp at hn

end JS.Types
