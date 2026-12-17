import JS.Types.Metatheory.Narrowing
import JS.Types.Metatheory.Branches
import JS.Types.Metatheory.Transitivity
import JS.Types.Metatheory.Substitution

namespace JS.Types

theorem FieldRead.data_value {s : State} {name : PropertyKey} {o : Obj} {v field : Value} {w e c : Bool}
    (hr : FieldRead s name o v) (hp : o.ownProperty? name = some (.data field w e c)) : v = field := by
  cases hr with
  | own hv => cases Option.some.inj (hp.symm.trans hv); rfl
  | root hn _ _ | inherited hn _ _ _ _ => rw [hn] at hp; contradiction

theorem PrototypeLacks.read_undefined {s : State} {name : PropertyKey} {o : Obj} {v : Value}
    (hr : FieldRead s name o v) (hp : o.ownProperty? name = none)
    (ha : PrototypeLacks s name o.proto) : v = .undefined := by
  induction hr with
  | own hv => rw [hp] at hv; contradiction
  | root => rfl
  | inherited hn hu hproto ho hread ih =>
    rw [hproto] at ha
    cases ha with
    | step ho' hp' _ ha' =>
      have hh := Option.some.inj (ho.symm.trans ho')
      subst_vars
      exact ih hp' ha'

/-- A storage field's read type accounts for absence along the whole prototype chain. -/
theorem ObjOK.record_read {W : StoreTy} {s : State} {o : Obj} {fs : List Field}
    (hok : ObjOK W s o (.record fs)) {name : String} {mode : FieldMode} {ty : Ty} {v : Value}
    (hm : fs.lookup name = some (mode, ty)) (hr : FieldRead s (PropertyKey.ofString name) o v) :
    ValueHasType W v (if mode.optional then Ty.join ty .undefined else ty) := by
  have hfield := hok.2.2.2 name mode ty hm
  have hown : o.ownProperty? (PropertyKey.ofString name) = o.props.lookup (PropertyKey.ofString name) := by
    simp [Obj.ownProperty?, hok.1]
  cases hp : o.props.lookup (PropertyKey.ofString name) with
  | none =>
    rw [hp] at hfield
    have hv := hfield.2.2.read_undefined hr (hown.trans hp)
    rw [hv, hfield.1]
    exact ValueHasType.join_right rfl
  | some p =>
    rw [hp] at hfield
    cases p with
    | accessor _ _ _ _ => exact False.elim hfield
    | data field w e c =>
      have he := hr.data_value (hown.trans hp)
      subst v
      cases hm : mode.optional with
      | false => exact hfield.1
      | true => exact hfield.1.join_left

private theorem field_read_sub {W : StoreTy} {v : Value} {s t : Ty} {a b : FieldMode}
    (hv : ValueHasType W v (if a.optional then Ty.join s .undefined else s))
    (ho : (!a.optional || b.optional) = true) (hs : sub s t = true) :
    ValueHasType W v (if b.optional then Ty.join t .undefined else t) := by
  cases ha : a.optional <;> cases hb : b.optional <;> simp_all only [Bool.not_false,
    Bool.not_true, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  · exact hv.of_subtype hs
  · exact (hv.of_subtype hs).join_left
  · rcases ValueHasType.join_iff.mp hv with hv | hv
    · exact (hv.of_subtype hs).join_left
    · exact hv.join_right

/-- A record view's field read is typed by its storage declaration and compatible field modes. -/
theorem ValueHasType.record_read {W : StoreTy} {s : State} {v field : Value} {fs : List Field}
    (hs : StoreOK W s) (hv : ValueHasType W v (.object fs)) {name : String} {mode : FieldMode} {ty : Ty}
    (hf : fs.lookup name = some (mode, ty))
    (hr : ∀ loc o, v = .object loc → s.obj? loc = some o → FieldRead s (PropertyKey.ofString name) o field) :
    ValueHasType W field (if mode.optional then Ty.join ty .undefined else ty) := by
  obtain ⟨loc, d, rfl, hw, hview⟩ := hv
  obtain ⟨o, ho, hok⟩ := hs.objs loc d hw
  have hread := hr loc o rfl ho
  cases d with
  | array _ | tuple _ => simp [ObjTy.view, sub] at hview
  | function F | builtin _ F =>
    obtain ⟨a, r, ps, rest, res, rfl⟩ := hok.1
    simp [ObjTy.view, sub] at hview
  | intrinsic _ =>
    rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> first | cases h | simp_all
  | record ds =>
    simp only [ObjTy.view, sub, Bool.or_eq_true, beq_iff_eq] at hview
    rcases hview with rfl | hview
    · exact hok.record_read hf hread
    · have hfs := (fieldsSub_iff ds fs).mp hview name mode ty (lookup_mem hf)
      obtain ⟨m, t, hlookup, hopt, hsub⟩ := (fieldSub_iff ds name mode ty).mp hfs
      have hvt := hok.record_read hlookup hread
      have hst : sub t ty = true := by cases hm : mode.readonly <;> simp_all
      exact field_read_sub hvt hopt hst

/-- Typed storage supplies the observations needed by discriminant narrowing under instantiation. -/
theorem StoreOK.fieldObservation {W : StoreTy} {s : State} {v field : Value} {t : Ty} {name : String}
    {σ : List (String × Ty)} (hs : StoreOK W s)
    (hr : ∀ loc o, v = .object loc → s.obj? loc = some o → FieldRead s (PropertyKey.ofString name) o field) :
    ∀ m ∈ t.members, ValueHasType W v (m.subst σ) → ∀ mode ft, m.field? name = some (mode, ft) →
      ValueHasType W field ((if mode.optional then Ty.join ft .undefined else ft).subst σ) := by
  intro m _ hv mode ft hf
  have hf' := Ty.field_subst hf σ
  cases m with
  | object fs =>
    simp only [Ty.subst] at hv hf'
    have hread := ValueHasType.record_read hs hv hf' hr
    exact ValueHasType.subst_read_iff.mpr hread
  | _ => simp [Ty.field?] at hf

/-- The value read from a field has the read type of every applicable member of the current type. -/
def FieldObservation (W : StoreTy) (σ : List (String × Ty)) (v field : Value) (t : Ty) (name : String) : Prop :=
  ∀ m ∈ t.members, ValueHasType W v (m.subst σ) → ∀ mode ft, m.field? name = some (mode, ft) →
    ValueHasType W field ((if mode.optional then Ty.join ft .undefined else ft).subst σ)

/-- Discriminant narrowing preserves the members compatible with an observed typed field read. -/
theorem ValueHasType.narrowField_subst {σ : List (String × Ty)} {W : StoreTy} {v field w : Value} {t u : Ty} {name : String} {pass : Bool}
    (hv : ValueHasType W v (t.subst σ)) (hu : SingletonValue u w)
    (hf : FieldObservation W σ v field t name) (he : isStrictlyEqual field w = pass) :
    ValueHasType W v ((t.narrowField name u pass).subst σ) := by
  obtain ⟨m, hm, hv⟩ := (ValueHasType.subst_members_iff W v σ t).mp hv
  unfold Ty.narrowField
  rw [ValueHasType.subst_ofMembers_iff]
  refine ⟨m, List.mem_filter.mpr ⟨hm, ?_⟩, hv⟩
  cases hft : m.field? name with
  | none => rfl
  | some pair =>
    rcases pair with ⟨mode, ft⟩
    have hval := hf m hm hv mode ft hft
    cases pass with
    | true =>
      have hn := hval.narrowEq_subst hu he
      have hne := hn.members_nonempty_of_subst
      simp only [↓reduceIte]
      cases hh : (Ty.narrowEq (if mode.optional then Ty.join ft .undefined else ft) u true).members with
      | nil => simp [hh] at hne
      | cons a as => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hopt : mode.optional with
      | true => simp
      | false =>
        simp only [Bool.false_or]
        by_cases hs : sub ft u = true
        · have hval' : ValueHasType W field (ft.subst σ) := by simpa [hopt] using hval
          have hh := (ValueHasType.singleton_iff hu field).mp (hval'.sub_singleton_subst ft u hu hs)
          rw [he] at hh
          contradiction
        · simp [hs]

theorem EnvMatches.narrowField {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {x : String} {t u : Ty}
    {l : EnvLoc} {b : Binding} {v field w : Value} {name : String} {pass : Bool}
    (hx : (Γ.lookup x).isSome = true) (hb : BindingAt s env x l b) (hv : bindingValue s l x b = some v) (ht : ValueHasType W v (t.subst σ))
    (hu : SingletonValue u w) (hf : FieldObservation W σ v field t name)
    (he : isStrictlyEqual field w = pass) :
    EnvMatches W s env Γ σ (Φ.refine x (t.narrowField name u pass)) := by
  have hn := ht.narrowField_subst hu hf he
  exact h.refine_value hx hb hv hn.members_nonempty_of_subst (by simpa using hn)

/-- An observed data-property test establishes the judgment's discriminant branch facts. -/
theorem EnvMatches.narrowField_test {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx}
    {σ : List (String × Ty)} {Φ : Flow} (h : EnvMatches W s env Γ σ (some Φ)) (hs : StoreOK W s)
    {x : String} {vt : VarTy} {t u : Ty} {l : EnvLoc} {b : Binding} {v field w : Value}
    {name : String} {pass : Bool} (hx : Γ.lookup x = some vt)
    (ht : Φ.typeOf Γ x = some t) (hb : BindingAt s env x l b) (hv : bindingValue s l x b = some v)
    (hu : SingletonValue u w)
    (hr : ∀ loc o, v = .object loc → s.obj? loc = some o → FieldRead s (PropertyKey.ofString name) o field)
    (he : isStrictlyEqual field w = pass) :
    EnvMatches W s env Γ σ (Φ.refine x (t.narrowField name u pass)) :=
  h.narrowField (by simp [hx]) hb hv (h.current_value hx ht hb hv) hu (hs.fieldObservation hr) he

end JS.Types
