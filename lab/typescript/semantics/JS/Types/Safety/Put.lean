import JS.Types.Safety.Write
import JS.Types.Safety.Index

/-!
# Property writes

[[Set]] of a writable own data property replaces its value in place; of a property absent along
the prototype chain of an extensible ordinary object, it appends a writable, enumerable and
configurable data property. An array element below the length is such an own property, and
writing it keeps the length.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- The properties after replacing the value of the property `k`. -/
def setValue (props : List (PropertyKey × Property)) (k : PropertyKey) (p : Property) :
    List (PropertyKey × Property) :=
  props.map fun (k', p') => if k' = k then (k', p) else (k', p')

section put

variable {W : StoreTy} {s : State} {l : Loc} {o : Obj} {k : PropertyKey} {v : Value} {call : CallFn}

theorem validateAndApply_value {ext : Bool} {v₀ : Value} {e c : Bool} :
    validateAndApply ext { value := some v } (some (.data v₀ true e c)) = some (.data v true e c) := by
  cases c <;> simp [validateAndApply, Descriptor.isAccessor, Descriptor.isData, Id.run]

/-- [[Set]] of a writable own data property of an ordinary object. -/
theorem run_putV_own (hs : StoreOK W s) (ho : s.obj? l = some o) (hk : o.kind = .ordinary)
    (hu : o.unmodelled.contains k = false) {v₀ : Value} {e c : Bool}
    (hp : o.props.lookup k = some (.data v₀ true e c)) :
    run (putV call (.object l) k v (.object l)) s =
      (.ok (), { s with objs := s.objs.set! l { o with props := setValue o.props k (.data v true e c) } }) := by
  have hown : o.ownProperty? k = some (.data v₀ true e c) := by simp [Obj.ownProperty?, hk, hp]
  have hfind : FindsProp s k l (some (.data v₀ true e c)) := .own ho hown
  have hu' : k ∉ o.unmodelled := by simpa using hu
  simp only [putV, run_bind, Logic.run_objSet_nonNamespace ho (by simp [hk]), run_findProperty hs hfind]
  simp [setWithOwnDescriptor, getOwnProperty?, run_bind, Logic.run_getObj ho, hu', hown,
    defineOwnProperty, hk, defineInProps, hp, validateAndApply_value, setObj, setValue, Logic.run_map]

/-- [[Set]] of a property absent along the prototype chain of an extensible ordinary object. -/
theorem run_putV_new (hs : StoreOK W s) (ho : s.obj? l = some o) (hk : o.kind = .ordinary)
    (he : o.extensible = true) (hu : o.unmodelled.contains k = false)
    (hp : o.props.lookup k = none) (hf : FindsProp s k l none) :
    run (putV call (.object l) k v (.object l)) s =
      (.ok (), { s with objs := s.objs.set! l { o with props := o.props ++ [(k, .data v true true true)] } }) := by
  have hown : o.ownProperty? k = none := by simp [Obj.ownProperty?, hk, hp]
  have hu' : k ∉ o.unmodelled := by simpa using hu
  simp only [putV, run_bind, Logic.run_objSet_nonNamespace ho (by simp [hk]), run_findProperty hs hf]
  simp [setWithOwnDescriptor, getOwnProperty?, run_bind, Logic.run_getObj ho, hu', hown,
    createDataProperty, defineOwnProperty, hk, defineInProps, hp, he, validateAndApply,
    Descriptor.ofValue, Property.toDescriptor, Descriptor.isAccessor, setObj, Logic.run_map]

/-- [[Set]] of an element of an array below its length. -/
theorem run_putV_element (hs : StoreOK W s) (ho : s.obj? l = some o) {len : Nat} {w : Bool}
    (hk : o.kind = .array len w) (hu : o.unmodelled = []) {n : Nat} (hn : n < len)
    (hlen : len < 2^32) {v₀ : Value}
    (hp : o.props.lookup (.ofNat n) = some (.data v₀ true true true)) :
    run (putV call (.object l) (.ofNat n) v (.object l)) s =
      (.ok (), { s with
        objs := s.objs.set! l { o with props := setValue o.props (.ofNat n) (.data v true true true) } }) := by
  have hne : PropertyKey.ofNat n ≠ .string lengthKey := by
    intro h
    have := Logic.PropertyKey.isArrayIndex?_ofNat (i := n) (by omega)
    rw [h] at this
    have hl : (PropertyKey.string lengthKey).isArrayIndex? = none := by decide
    rw [hl] at this
    cases this
  have hown : o.ownProperty? (.ofNat n) = some (.data v₀ true true true) := by
    simp [Obj.ownProperty?, hk, hp, hne]
  have hfind : FindsProp s (.ofNat n) l (some (.data v₀ true true true)) := .own ho hown
  have hidx := Logic.PropertyKey.isArrayIndex?_ofNat (i := n) (by omega)
  simp only [putV, run_bind, Logic.run_objSet_nonNamespace ho (by simp [hk]), run_findProperty hs hfind]
  simp [setWithOwnDescriptor, getOwnProperty?, run_bind, Logic.run_getObj ho, hu, hown,
    defineOwnProperty, hk, hne, hidx, Nat.not_le.mpr hn, defineInProps, hp, validateAndApply_value,
    setObj, setValue, Logic.run_map]

end put

section objects

variable {W : StoreTy} {s : State} {l : Loc} {o : Obj} {v : Value}

theorem beq_false_of_ne' {a b : PropertyKey} (h : a ≠ b) : (a == b) = false := by
  simpa using h

theorem lookup_setValue {props : List (PropertyKey × Property)} {k k' : PropertyKey} {p : Property} :
    (setValue props k p).lookup k' = if k' = k then (props.lookup k).map (fun _ => p) else props.lookup k' := by
  induction props with
  | nil => simp [setValue]
  | cons kp props ih =>
    obtain ⟨k₁, p₁⟩ := kp
    simp only [setValue, List.map_cons] at ih ⊢
    by_cases h1 : k₁ = k
    · subst h1
      by_cases h2 : k' = k₁
      · subst h2; simp [List.lookup]
      · simp only [↓reduceIte, List.lookup, beq_false_of_ne' h2, h2]
        simpa [h2] using ih
    · by_cases h2 : k' = k₁
      · subst h2; simp [List.lookup, h1]
      · simp only [h1, ↓reduceIte, List.lookup, beq_false_of_ne' h2,
          beq_false_of_ne' (fun h => h1 h.symm)]
        exact ih

theorem lookup_append_new {props : List (PropertyKey × Property)} {k k' : PropertyKey} {p : Property}
    (hk : props.lookup k = none) :
    (props ++ [(k, p)]).lookup k' = if k' = k then some p else props.lookup k' := by
  induction props with
  | nil => by_cases h : k' = k <;> simp [List.lookup, h, beq_false_of_ne']
  | cons kp props ih =>
    obtain ⟨k₁, p₁⟩ := kp
    by_cases h1 : k = k₁
    · subst h1; simp [List.lookup] at hk
    · simp only [List.lookup, beq_false_of_ne' h1] at hk
      by_cases h2 : k' = k₁
      · subst h2; simp [List.lookup, Ne.symm h1]
      · simp only [List.cons_append, List.lookup, beq_false_of_ne' h2]
        exact ih hk

theorem mem_setValue {props : List (PropertyKey × Property)} {k k' : PropertyKey} {p p' : Property}
    (h : (k', p') ∈ setValue props k p) : p' = p ∨ (k', p') ∈ props := by
  simp only [setValue, List.mem_map, Prod.exists] at h
  obtain ⟨k₁, p₁, hm, he⟩ := h
  split at he
  · cases he; exact .inl rfl
  · cases he; exact .inr hm

theorem mem_setValue_key {props : List (PropertyKey × Property)} {k k' : PropertyKey} {p p' : Property}
    (h : (k', p') ∈ setValue props k p) : ∃ p₀, (k', p₀) ∈ props := by
  simp only [setValue, List.mem_map, Prod.exists] at h
  obtain ⟨k₁, p₁, hm, he⟩ := h
  by_cases hk : k₁ = k
  · simp only [hk, ↓reduceIte, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨p₁, hk ▸ hm⟩
  · simp only [hk, ↓reduceIte, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨_, hm⟩

theorem ObjWF.setValue (hwf : Logic.ObjWF s l o) {k : PropertyKey} {w e c : Bool} (hv : v.Valid s) :
    Logic.ObjWF s l { o with props := setValue o.props k (.data v w e c) } := by
  refine ⟨hwf.proto, fun ⟨k', p'⟩ hm => ?_, hwf.kind⟩
  rcases mem_setValue hm with rfl | hm
  · exact hv
  · exact hwf.props _ hm

theorem ObjWF.append (hwf : Logic.ObjWF s l o) {k : PropertyKey} {w e c : Bool} (hv : v.Valid s) :
    Logic.ObjWF s l { o with props := o.props ++ [(k, .data v w e c)] } := by
  refine ⟨hwf.proto, fun kp hm => ?_, hwf.kind⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact hwf.props _ hm
  · simp only [List.mem_singleton] at hm; subst hm; exact hv

/-- A record keeps its storage type when one of its fields receives a value of the field's type
as a writable data property. -/
theorem ObjOK.record_write {o' : Obj} {ds : List Field} (hok : ObjOK W s o (.record ds))
    (hk : o'.kind = o.kind) (he : o'.extensible = o.extensible) (hp : o'.proto = o.proto)
    (hu : o'.unmodelled = o.unmodelled) {name : String} {m : FieldMode} {t : Ty}
    (hl : ds.lookup name = some (m, t)) (hv : ValueHasType W v t)
    (hun : o.unmodelled.contains (.ofString name) = false) {e c : Bool}
    (hnew : o'.props.lookup (.ofString name) = some (.data v true e c))
    (hold : ∀ n, n ≠ name → o'.props.lookup (.ofString n) = o.props.lookup (.ofString n)) :
    ObjOK W s o' (.record ds) := by
  obtain ⟨hk₀, he₀, hp₀, hf⟩ := hok
  refine ⟨hk.trans hk₀, he.trans he₀, hp.trans hp₀, fun n m' t' hl' => ?_⟩
  by_cases hn : n = name
  · subst hn
    rw [hl] at hl'
    cases hl'
    rw [hnew]
    exact ⟨hv, fun _ => ⟨rfl, by rw [hu]; exact hun⟩⟩
  · have := hf n m' t' hl'
    rw [hold n hn, hu, hp]
    exact this

theorem ofString_ne {n name : String} (h : n ≠ name) : PropertyKey.ofString n ≠ PropertyKey.ofString name := by
  intro he
  apply h
  have := congrArg (fun k => match k with | PropertyKey.string str => str.toString | _ => "") he
  simpa [PropertyKey.ofString] using this

theorem ofNat_ne {i n : Nat} (hi : i < 2^32 - 1) (hn : n < 2^32 - 1) (h : i ≠ n) :
    PropertyKey.ofNat i ≠ PropertyKey.ofNat n := by
  intro he
  have h1 := Logic.PropertyKey.isArrayIndex?_ofNat hi
  rw [he, Logic.PropertyKey.isArrayIndex?_ofNat hn] at h1
  exact h (Option.some.inj h1).symm

/-- An array element written in place. -/
theorem elements_setValue {t : Ty} {len n : Nat} (hlen : len < 2^32) (hn : n < len)
    (hv : ∀ i < len, i ≠ n → ∃ v', o.props.lookup (.ofNat i) = some (.data v' true true true) ∧ ValueHasType W v' t)
    (hvn : ValueHasType W v t) (hold : (o.props.lookup (.ofNat n)).isSome = true) :
    ∀ i < len, ∃ v', (setValue o.props (.ofNat n) (.data v true true true)).lookup (.ofNat i) =
      some (.data v' true true true) ∧ ValueHasType W v' t := by
  intro i hi
  rw [lookup_setValue]
  by_cases h : i = n
  · subst h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hold
    exact ⟨v, by simp [hp], hvn⟩
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' (ofNat_ne (by omega) (by omega) h))]
    exact hv i hi h

theorem ArrayRest.setValue {o : Obj} {t : Ty} {k : PropertyKey} (h : ArrayRest W s o t)
    (hvt : ValueHasType W v t) :
    ArrayRest W s { o with props := Types.setValue o.props k (.data v true true true) } t := by
  obtain ⟨hp, he, hu, hr⟩ := h
  refine ⟨hp, he, hu, fun k' p' hm => ?_⟩
  obtain ⟨p₀, hp₀⟩ := mem_setValue_key hm
  rcases mem_setValue hm with rfl | hm
  · exact ⟨(hr k' p₀ hp₀).1, v, rfl, hvt⟩
  · exact hr k' p' hm

end objects

section typed

variable {W : StoreTy} {s : State} {env : EnvLoc} {v : Value}

/-- A storage record field of a written object type: mutable, of a type equivalent to the
written one. -/
theorem ValueHasType.writable_field {σ : List (String × Ty)} {b : Value} {fs : List Field}
    {name : String} {w : Ty} (hs : StoreOK W s) (hb : ValueHasType W b ((Ty.object fs).subst σ))
    (hw : (Ty.object fs).writeField name = some w) :
    ∃ loc o ds m t, b = .object loc ∧ s.obj? loc = some o ∧ W.objs loc = some (.record ds) ∧
      ObjOK W s o (.record ds) ∧ ds.lookup name = some (m, t) ∧ m.readonly = false ∧
      sub (w.subst σ) t = true := by
  simp only [Ty.writeField, Ty.field?] at hw
  cases hf : fs.lookup name with
  | none => rw [hf] at hw; cases hw
  | some mf =>
    obtain ⟨mode, ft⟩ := mf
    rw [hf] at hw
    simp only [Option.ite_none_left_eq_some, Option.some.injEq] at hw
    obtain ⟨hro, rfl⟩ := hw
    rw [Ty.subst_object] at hb
    obtain ⟨loc, d, rfl, hd, hview⟩ := hb
    obtain ⟨o, ho, hok⟩ := hs.objs loc d hd
    have hfs' := lookup_map_field σ fs name
    rw [hf] at hfs'
    cases d with
    | record ds =>
      simp only [ObjTy.view, sub, Bool.or_eq_true, beq_iff_eq] at hview
      rcases hview with heq | hview
      · subst heq
        refine ⟨loc, o, _, mode, ft.subst σ, rfl, ho, hd, hok, by rw [hfs']; rfl, by simpa using hro,
          sub_refl _⟩
      · have := (fieldsSub_iff ds _).mp hview name mode (ft.subst σ) (lookup_mem (by rw [hfs']; rfl))
        obtain ⟨m, u, hl, _, hsub⟩ := (fieldSub_iff ds name mode _).mp this
        have hro' : mode.readonly = false := by simpa using hro
        simp only [hro', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hsub
        exact ⟨loc, o, ds, m, u, rfl, ho, hd, hok, hl, hsub.1.1, hsub.2⟩
    | array _ | tuple _ => simp [ObjTy.view, sub] at hview
    | function F | builtin _ F =>
      obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
      simp [ObjTy.view, sub] at hview
    | intrinsic _ =>
      rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> first | cases h | simp_all

/-- `b.name = v` on a value of an object type with a mutable property `name` writes a storage
record: a step that keeps every flow fact. -/
theorem put_field {j : Nat} {σ : List (String × Ty)} {b : Value} {fs : List Field} {name : String}
    {w : Ty} (hs : StoreOK W s) (hl : LibraryOK W s) (hb : ValueHasType W b ((Ty.object fs).subst σ))
    (hw : (Ty.object fs).writeField name = some w) (hv : ValueHasType W v (w.subst σ))
    (hvv : v.Valid s) :
    ∃ s', run (putRef (j + 1) env (.prop b (.string (JSString.ofString name)) b) v) s = (.ok (), s') ∧
      (∀ sm inits, Step W s W s' env sm inits) ∧
      (∀ Γ σ' Φ, FlowOK W s env Γ σ' Φ → FlowOK W s' env Γ σ' Φ) := by
  obtain ⟨loc, o, ds, m, t, rfl, ho, hd, hok, hlt, hro, hsub⟩ := hb.writable_field hs hw
  have hvt := hv.of_subtype hsub
  have hwf := hs.cells.objs loc o ho
  have hput : run (putRef (j + 1) env (.prop (.object loc) (.string (JSString.ofString name)) (.object loc)) v) s =
      run (putV (callFunction j) (.object loc) (.ofString name) v (.object loc)) s := by
    simp [putRef, run_bind, run_toPropertyKey_string, PropertyKey.ofString]
  rw [hput]
  have hfield := hok.2.2.2 name m t hlt
  revert hfield
  cases hp : o.props.lookup (.ofString name) with
  | none =>
    rintro ⟨_, hun, hlacks⟩
    have hf : FindsProp s (.ofString name) loc none := by
      have hown : o.ownProperty? (.ofString name) = none := by simp [Obj.ownProperty?, hok.1, hp]
      rw [hok.2.2.1] at hlacks
      exact .proto ho hown hun hok.2.2.1 (hlacks.finds _ rfl)
    let o' : Obj := { o with props := o.props ++ [(.ofString name, .data v true true true)] }
    have hok' : ObjOK W s o' (.record ds) :=
      ObjOK.record_write hok rfl rfl rfl rfl hlt hvt hun (e := true) (c := true) (by simp [o', lookup_append_new hp])
        (fun n hn => by simp [o', lookup_append_new hp, ofString_ne hn])
    refine ⟨_, run_putV_new hs ho hok.1 hok.2.1 hun hp hf, fun sm inits => ?_, fun Γ σ' Φ h => ?_⟩
    · exact setObj_step (o' := o') ho hd rfl (.inl rfl) hs hl.toRealmOK hok' (ObjWF.append hwf hvv) env sm inits
    · exact setObj_flowOK (o' := o') ho (.inl rfl) h
  | some p =>
    cases p with
    | accessor => intro h; exact h.elim
    | data v₀ w₀ e c =>
      rintro ⟨_, hmut⟩
      obtain ⟨rfl, hun⟩ := hmut hro
      let o' : Obj := { o with props := setValue o.props (.ofString name) (.data v true e c) }
      have hok' : ObjOK W s o' (.record ds) :=
        ObjOK.record_write hok rfl rfl rfl rfl hlt hvt hun (e := e) (c := c) (by simp [o', lookup_setValue, hp])
          (fun n hn => by simp [o', lookup_setValue, ofString_ne hn])
      refine ⟨_, run_putV_own hs ho hok.1 hun hp, fun sm inits => ?_, fun Γ σ' Φ h => ?_⟩
      · exact setObj_step (o' := o') ho hd rfl (.inl rfl) hs hl.toRealmOK hok' (ObjWF.setValue hwf hvv) env sm inits
      · exact setObj_flowOK (o' := o') ho (.inl rfl) h

theorem run_putRef_number {j : Nat} {loc : Loc} {x : Number} {n : Nat} (hx : x.toRat? = some (n : Rat))
    (hn : n < 2^52) :
    run (putRef (j + 1) env (.prop (.object loc) (.number x) (.object loc)) v) s =
      run (putV (callFunction j) (.object loc) (.ofNat n) v (.object loc)) s := by
  simp [putRef, run_bind, Logic.run_toPropertyKey (v := .number x) rfl, toJSString_of_nat hx hn,
    PropertyKey.ofNat]

/-- `a[i] = v` on an array below its length writes the element in place. -/
theorem put_element {j : Nat} {σ : List (String × Ty)} {loc : Loc} {τ : Ty} {x : Number} {n len : Nat}
    {w : Bool} (hs : StoreOK W s) (hl : LibraryOK W s)
    (hb : ValueHasType W (.object loc) ((Ty.array τ false).subst σ))
    (hk : (s.obj? loc).map (·.kind) = some (.array len w)) (hx : x.toRat? = some (n : Rat)) (hn : n < len)
    (hv : ValueHasType W v (τ.subst σ)) (hvv : v.Valid s) :
    ∃ s', run (putRef (j + 1) env (.prop (.object loc) (.number x) (.object loc)) v) s = (.ok (), s') ∧
      (∀ sm inits, Step W s W s' env sm inits) ∧
      (∀ Γ σ' Φ, FlowOK W s env Γ σ' Φ → FlowOK W s' env Γ σ' Φ) := by
  rw [Ty.subst_array] at hb
  obtain ⟨l, d, hl', hd, hview⟩ := hb
  cases Value.object.inj hl'
  obtain ⟨o, ho, hok⟩ := hs.objs loc d hd
  rw [ho, Option.map_some, Option.some.injEq] at hk
  cases d with
  | array t' =>
    simp only [ObjTy.view, sub, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
      Bool.and_eq_true] at hview
    have hvt := hv.of_subtype hview.2
    obtain ⟨⟨len', hk', hlen, hel⟩, hrest⟩ := hok
    rw [hk'] at hk
    cases hk
    obtain ⟨v₀, hp, _⟩ := hel n hn
    let o' : Obj := { o with props := setValue o.props (.ofNat n) (.data v true true true) }
    have hok' : ObjOK W s o' (.array t') :=
      ⟨⟨len, hk', hlen, elements_setValue hlen hn (fun i hi _ => hel i hi) hvt (by simp [hp])⟩,
        ArrayRest.setValue hrest hvt⟩
    rw [run_putRef_number hx (by omega)]
    refine ⟨_, run_putV_element hs ho hk' hrest.2.2.1 hn hlen hp, fun sm inits => ?_, fun Γ σ' Φ h => ?_⟩
    · exact setObj_step (o' := o') ho hd rfl (.inl rfl) hs hl.toRealmOK hok' (ObjWF.setValue (hs.cells.objs _ o ho) hvv)
        env sm inits
    · exact setObj_flowOK (o' := o') ho (.inl rfl) h
  | tuple _ => simp [ObjTy.view, sub] at hview
  | record _ => simp [ObjTy.view, sub] at hview
  | function F | builtin _ F =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
    simp [ObjTy.view, sub] at hview
  | intrinsic _ =>
    rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> first | cases h | simp_all

theorem tupleSub_get_mut : ∀ {ds ts : List Ty}, tupleSub ds ts false = true →
    ∀ i (h : i < ds.length) (h' : i < ts.length), sub ts[i] ds[i] = true
  | [], [], _ => fun _ h => by simp at h
  | d :: ds, t :: ts, h => by
    simp only [tupleSub, Bool.false_or, Bool.and_eq_true] at h
    intro i hi hi'
    cases i with
    | zero => exact h.1.2
    | succ i => exact tupleSub_get_mut h.2 i (by simpa using hi) (by simpa using hi')
  | [], _ :: _, h | _ :: _, [], h => by simp [tupleSub] at h

/-- `o[i] = v` on a mutable tuple at a position below its length writes the element in place. -/
theorem put_tuple {j : Nat} {σ : List (String × Ty)} {b : Value} {ts : List Ty} {x : Number} {i : Nat}
    (hs : StoreOK W s) (hl : LibraryOK W s) (hb : ValueHasType W b ((Ty.tuple ts false).subst σ))
    (hx : x.toRat? = some (i : Rat)) (hi : i < ts.length) (hv : ValueHasType W v ((ts[i]'hi).subst σ))
    (hvv : v.Valid s) :
    ∃ s', run (putRef (j + 1) env (.prop b (.number x) b) v) s = (.ok (), s') ∧
      (∀ sm inits, Step W s W s' env sm inits) ∧
      (∀ Γ σ' Φ, FlowOK W s env Γ σ' Φ → FlowOK W s' env Γ σ' Φ) := by
  rw [Ty.subst_tuple] at hb
  obtain ⟨l, d, rfl, hd, hview⟩ := hb
  obtain ⟨o, ho, hok⟩ := hs.objs l d hd
  cases d with
  | tuple ds =>
    simp only [ObjTy.view, sub, Bool.and_eq_true, Bool.not_eq_true'] at hview
    obtain ⟨hlen, _⟩ := tupleSub_get hview.2
    have hi' : i < ds.length := by rw [hlen]; simpa using hi
    have hsub := tupleSub_get_mut hview.2 i hi' (by simpa using hi)
    simp only [List.getElem_map] at hsub
    have hvt := hv.of_subtype hsub
    obtain ⟨⟨hk, hdl, hel⟩, hrest⟩ := hok
    obtain ⟨v₀, hp, _⟩ := hel i hi'
    let o' : Obj := { o with props := setValue o.props (.ofNat i) (.data v true true true) }
    have hels : ∀ m (h : m < ds.length), ∃ v', o'.props.lookup (.ofNat m) = some (.data v' true true true) ∧
        ValueHasType W v' ds[m] := by
      intro m hm
      simp only [o', lookup_setValue]
      by_cases h : m = i
      · subst h
        exact ⟨v, by simp [hp], hvt⟩
      · rw [ite_eq_right_iff.mpr (fun h' => absurd h' (ofNat_ne (by omega) (by omega) h))]
        exact hel m hm
    have hok' : ObjOK W s o' (.tuple ds) :=
      ⟨⟨hk, hdl, hels⟩, ArrayRest.setValue hrest (ValueHasType.ofMembers_iff.mpr ⟨_, List.getElem_mem hi', hvt⟩)⟩
    rw [run_putRef_number hx (by omega)]
    refine ⟨_, run_putV_element hs ho hk hrest.2.2.1 hi' hdl hp, fun sm inits => ?_, fun Γ σ' Φ h => ?_⟩
    · exact setObj_step (o' := o') ho hd rfl (.inl rfl) hs hl.toRealmOK hok' (ObjWF.setValue (hs.cells.objs _ o ho) hvv)
        env sm inits
    · exact setObj_flowOK (o' := o') ho (.inl rfl) h
  | array _ => simp [ObjTy.view, sub] at hview
  | record _ => simp [ObjTy.view, sub] at hview
  | function F | builtin _ F =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
    simp [ObjTy.view, sub] at hview
  | intrinsic _ =>
    rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> first | cases h | simp_all

end typed

end JS.Types
