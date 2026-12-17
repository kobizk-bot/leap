import JS.Logic.Object
import JS.Realm

/-!
# The initial realm is a world

`checkWorld` decides the properties of `World` for a state, and `checkWorld_sound` proves it
correct; the kernel evaluates it on `initialState`, the state in which modules are evaluated, so
that `world_initialState` holds by computation. Plain `decide` (the elaborator's `whnf`) on this
state runs out of memory.
-/

namespace JS.Logic

open JSString (ofString)

/-! ## The checker -/

def Value.valid? (s : State) : Value → Bool
  | .object l => l < s.objs.size
  | _ => true

def Property.valid? (s : State) : Property → Bool
  | .data v .. => Value.valid? s v
  | .accessor g st .. => Value.valid? s g && Value.valid? s st

def ClosureWF? (s : State) (c : Closure) : Bool :=
  c.env < s.envs.size && c.homeObject.all (· < s.objs.size) &&
    match c.kind with
    | .classConstructor _ fields => fields.all fun f => f.initializer.all (· < s.objs.size)
    | _ => true

def KindWF? (s : State) : ObjKind → Bool
  | .array length _ => length ≤ 2^32 - 1
  | .closure c => ClosureWF? s c
  | _ => true

def ObjWF? (s : State) (l : Loc) (o : Obj) : Bool :=
  o.proto.all (· < l) && o.props.all (fun kp => Property.valid? s kp.2) && KindWF? s o.kind

def EnvWF? (s : State) (e : EnvLoc) (r : EnvRec) : Bool :=
  r.outer.all (· < e) && r.vars.all (fun xb => xb.2.value.all (Value.valid? s)) &&
    r.thisBinding.all fun b => b.value.all (Value.valid? s) && b.functionObject.all (· < s.objs.size) &&
      Value.valid? s b.newTarget

def CellsWF? (s : State) : Bool :=
  (s.objs.toList.zipIdx.all fun (o, l) => ObjWF? s l o) &&
    s.envs.toList.zipIdx.all fun (r, e) => EnvWF? s e r

def builtinAt? (s : State) (v : Value) (name : String) : Bool :=
  match v with
  | .object f => match s.obj? f with
    | some fo => match fo.kind with
      | .builtin n => n == name
      | _ => false
    | none => false
  | _ => false

def HasBuiltinMethod? (s : State) (o : Obj) (key : PropertyKey) (name : String) : Bool :=
  match o.ownProperty? key with
  | some (.data v ..) => builtinAt? s v name
  | _ => false

def HasBuiltinGetter? (s : State) (o : Obj) (key : PropertyKey) (name : String) : Bool :=
  match o.ownProperty? key with
  | some (.accessor g .undefined ..) => builtinAt? s g name
  | _ => false

def HasArrayConstructor? (s : State) (o : Obj) : Bool :=
  match o.ownProperty? (ofString "constructor") with
  | some (.data (.object f) ..) => match s.obj? f with
    | some fo => (match fo.kind with | .builtin n => n == "Array" | _ => false) &&
        HasBuiltinGetter? s fo (.ofWellKnown .species) "get Array[@@species]"
    | none => false
  | _ => false

def Lacks? (o : Obj) (key : PropertyKey) : Bool :=
  (o.ownProperty? key).isNone && !o.unmodelled.contains key

/-- An ordinary object or an array none of whose own and unmodelled keys is an array index. -/
def NoIndexProps? (o : Obj) : Bool :=
  (match o.kind with | .ordinary | .array .. => true | _ => false) &&
    o.props.all (fun kp => kp.1.isArrayIndex?.isNone) && o.unmodelled.all (·.isArrayIndex?.isNone)

def objAt? (s : State) (l : Loc) (p : Obj → Bool) : Bool :=
  match s.obj? l with
  | some o => p o
  | none => false

def Realm? (s : State) : Bool :=
  let i := s.intrinsics
  objAt? s i.objectPrototype (fun o => o.proto == none && NoIndexProps? o) &&
  objAt? s i.arrayPrototype (fun o => o.proto == some i.objectPrototype && NoIndexProps? o &&
    HasBuiltinMethod? s o (ofString "push") "Array.prototype.push" &&
    HasBuiltinMethod? s o (ofString "slice") "Array.prototype.slice" &&
    HasArrayConstructor? s o &&
    HasBuiltinMethod? s o (.ofWellKnown .iterator) "Array.prototype.values") &&
  objAt? s i.arrayIteratorPrototype (fun o =>
    HasBuiltinMethod? s o (ofString "next") "%ArrayIteratorPrototype%.next" &&
    o.proto == some i.iteratorPrototype && Lacks? o (ofString "return")) &&
  objAt? s i.iteratorPrototype (fun o => o.proto == some i.objectPrototype && Lacks? o (ofString "return")) &&
  objAt? s i.objectPrototype (fun o => Lacks? o (ofString "return")) &&
  i.functionPrototype < s.objs.size && i.throwTypeError < s.objs.size && i.arrayValues < s.objs.size &&
  i.promisePrototype < s.objs.size &&
  (match s.env? s.globalEnv with
  | some g => match g.vars.lookup "Math" with
    | some b => match b.value with
      | some (.object m) => objAt? s m fun mo => HasBuiltinMethod? s mo (ofString "floor") "Math.floor"
      | _ => false
    | none => false
  | none => false) &&
  objAt? s i.stringPrototype (fun o => stringMethodNames.all fun name =>
    HasBuiltinMethod? s o (ofString name) ("String.prototype." ++ name)) &&
  objAt? s i.arrayPrototype (fun o => arrayMethodNames.all fun name =>
    HasBuiltinMethod? s o (ofString name) ("Array.prototype." ++ name))

def checkWorld (s : State) : Bool := CellsWF? s && Realm? s

/-! ## Soundness -/

section sound

variable {s : State}

theorem Value.valid?_sound {v : Value} (h : Value.valid? s v = true) : v.Valid s := by
  cases v <;> simp_all [Value.valid?, Value.Valid]

theorem Property.valid?_sound {p : Property} (h : Property.valid? s p = true) : p.Valid s := by
  cases p with
  | data v => exact Value.valid?_sound h
  | accessor g st =>
    simp only [Property.valid?, Bool.and_eq_true] at h
    exact ⟨Value.valid?_sound h.1, Value.valid?_sound h.2⟩

theorem KindWF?_sound {k : ObjKind} (h : KindWF? s k = true) : KindWF s k := by
  cases k with
  | array => simpa [KindWF?, KindWF] using h
  | closure c =>
    simp only [KindWF?, ClosureWF?, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, fun x hx => by simpa using h2 x hx, fun k fields hk f hf i hi => ?_⟩
    rw [hk] at h3
    simp only [List.all_eq_true, Option.all_eq_true, decide_eq_true_eq] at h3
    exact h3 f hf i hi
  | _ => trivial

theorem ObjWF?_sound {l : Loc} {o : Obj} (h : ObjWF? s l o = true) : ObjWF s l o := by
  simp only [ObjWF?, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨fun p hp => h.1.1 p hp, fun kp hkp => Property.valid?_sound (h.1.2 kp hkp), KindWF?_sound h.2⟩

theorem EnvWF?_sound {e : EnvLoc} {r : EnvRec} (h : EnvWF? s e r = true) : EnvWF s e r := by
  simp only [EnvWF?, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun xb hxb v hv => Value.valid?_sound (h2 xb hxb v hv), fun b hb => ?_⟩
  have := h3 b hb
  exact ⟨fun v hv => Value.valid?_sound (this.1.1 v hv), fun f hf => this.1.2 f hf,
    Value.valid?_sound this.2⟩

theorem CellsWF?_sound (h : CellsWF? s = true) : CellsWF s := by
  simp only [CellsWF?, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun l o ho => ?_, fun e r he => ?_⟩
  · exact ObjWF?_sound (h.1 (o, l) (List.mk_mem_zipIdx_iff_getElem?.2 (by simpa [State.obj?] using ho)))
  · exact EnvWF?_sound (h.2 (r, e) (List.mk_mem_zipIdx_iff_getElem?.2 (by simpa [State.env?] using he)))

theorem builtinAt?_sound {v : Value} {name : String} (h : builtinAt? s v name = true) :
    ∃ f fo, v = .object f ∧ s.obj? f = some fo ∧ fo.kind = .builtin name := by
  unfold builtinAt? at h
  split at h
  · rename_i f
    split at h
    · rename_i fo hfo
      split at h
      · rename_i n hk
        exact ⟨f, fo, rfl, hfo, by rw [hk]; simpa using h⟩
      · cases h
    · cases h
  · cases h

theorem HasBuiltinMethod?_sound {o : Obj} {key : PropertyKey} {name : String}
    (h : HasBuiltinMethod? s o key name = true) : HasBuiltinMethod s o key name := by
  unfold HasBuiltinMethod? at h
  split at h
  · rename_i v w e c hp
    obtain ⟨f, fo, rfl, hf, hk⟩ := builtinAt?_sound h
    exact ⟨f, w, e, c, fo, hp, hf, hk⟩
  · cases h

theorem HasBuiltinGetter?_sound {o : Obj} {key : PropertyKey} {name : String}
    (h : HasBuiltinGetter? s o key name = true) : HasBuiltinGetter s o key name := by
  unfold HasBuiltinGetter? at h
  split at h
  · rename_i g e c hp
    obtain ⟨f, fo, rfl, hf, hk⟩ := builtinAt?_sound h
    exact ⟨f, e, c, fo, hp, hf, hk⟩
  · cases h

theorem HasArrayConstructor?_sound {o : Obj} (h : HasArrayConstructor? s o = true) :
    HasArrayConstructor s o := by
  unfold HasArrayConstructor? at h
  split at h
  · rename_i f w e c hp
    split at h
    · rename_i fo hf
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      split at h1
      · rename_i n hk
        exact ⟨f, w, e, c, fo, hp, hf, by rw [hk]; simpa using h1, HasBuiltinGetter?_sound h2⟩
      · cases h1
    · cases h
  · cases h

theorem Lacks?_sound {o : Obj} {key : PropertyKey} (h : Lacks? o key = true) : Lacks o key := by
  unfold Lacks? at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  exact h

theorem NoIndexProps?_sound {o : Obj} (h : NoIndexProps? o = true) : NoIndexProps o := by
  simp only [NoIndexProps?, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨hk, hp⟩, hu⟩ := h
  intro i hi
  have hidx := PropertyKey.isArrayIndex?_ofNat hi
  have hl : (o.props.lookup (.ofNat i)) = none := by
    rw [List.lookup_eq_none_iff]
    intro kp hkp
    have := hp kp hkp
    simp only [bne_iff_ne, ne_eq]
    intro e
    rw [← e, hidx] at this
    cases this
  refine ⟨?_, ?_⟩
  · split at hk
    · simp [Obj.ownProperty?, *]
    · simp [Obj.ownProperty?, *, PropertyKey.ofNat_ne_lengthKey hi]
    · cases hk
  · simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
    intro k hk' e
    have := hu k hk'
    rw [← e, hidx] at this
    cases this

theorem objAt?_sound {l : Loc} {p : Obj → Bool} (h : objAt? s l p = true) :
    ∃ o, s.obj? l = some o ∧ p o = true := by
  unfold objAt? at h
  split at h
  · rename_i o ho; exact ⟨o, ho, h⟩
  · cases h

theorem Realm?_sound (h : Realm? s = true) : Realm s := by
  simp only [Realm?, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hop, hap⟩, haip⟩, hip⟩, hopr⟩, hfp⟩, htt⟩, hav⟩, hpp⟩, hmath⟩, hstring⟩, harray⟩ := h
  obtain ⟨oo, hoo, hop⟩ := objAt?_sound hop
  obtain ⟨ao, hao, hap⟩ := objAt?_sound hap
  obtain ⟨io, hio, haip⟩ := objAt?_sound haip
  obtain ⟨po, hpo, hip⟩ := objAt?_sound hip
  obtain ⟨oo', hoo', hopr⟩ := objAt?_sound hopr
  rw [hoo] at hoo'; cases hoo'
  simp only [Bool.and_eq_true, beq_iff_eq] at hop hap haip hip
  refine ⟨⟨oo, hoo, hop.1, NoIndexProps?_sound hop.2⟩,
    ⟨ao, hao, hap.1.1.1.1.1, NoIndexProps?_sound hap.1.1.1.1.2, HasBuiltinMethod?_sound hap.1.1.1.2,
      HasBuiltinMethod?_sound hap.1.1.2, HasArrayConstructor?_sound hap.1.2, HasBuiltinMethod?_sound hap.2⟩,
    ⟨io, hio, HasBuiltinMethod?_sound haip.1.1, haip.1.2, Lacks?_sound haip.2⟩,
    ⟨po, hpo, hip.1, Lacks?_sound hip.2⟩, fun o ho => ?_, hfp, htt, hav, hpp, ?_, ?_, ?_⟩
  · rw [hoo] at ho; cases ho; exact Lacks?_sound hopr
  · split at hmath
    · rename_i g hg
      split at hmath
      · rename_i b hb
        split at hmath
        · rename_i m hbv
          obtain ⟨mo, hm, hf⟩ := objAt?_sound hmath
          exact ⟨g, b, m, mo, hg, hb, hbv, hm, HasBuiltinMethod?_sound hf⟩
        · cases hmath
      · cases hmath
    · cases hmath

  · obtain ⟨so, hso, hsm⟩ := objAt?_sound hstring
    exact ⟨so, hso, fun name hn => HasBuiltinMethod?_sound (List.all_eq_true.mp hsm name hn)⟩
  · obtain ⟨am, ham, hamm⟩ := objAt?_sound harray
    exact ⟨am, ham, fun name hn => HasBuiltinMethod?_sound (List.all_eq_true.mp hamm name hn)⟩


theorem checkWorld_sound (h : checkWorld s = true) : World s := by
  simp only [checkWorld, Bool.and_eq_true] at h
  exact ⟨CellsWF?_sound h.1, Realm?_sound h.2⟩

end sound

/-- The state in which modules are evaluated is a world. -/
theorem world_initialState : World initialState :=
  checkWorld_sound (by decide +kernel)

end JS.Logic
