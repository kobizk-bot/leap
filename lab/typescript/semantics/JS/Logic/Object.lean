import JS.Logic.Env

/-!
# Object primitives

Specifications of the object operations of the interpreter, by their outcome and final state.
`findPropertyP s l k` is property lookup along the prototype chain (OrdinaryGet without
accessors) as a function of the state, following prototypes only to older objects, which every
well-formed state has. Reads change nothing; allocation adds one object; the array writes change
the one array they write.

A dense array (`denseArray`) is the object that array literals, `CreateArrayFromList`, `push` and
`slice` build: an extensible array with a writable length, its elements as the own data
properties `"0"` to `"n-1"` in order with default attributes, and no other own properties.
`DenseArray s l vals` says the object at `l` is the dense array of `vals` with the realm's
`Array.prototype`; `DenseNumbers` is the same for an array of Numbers.

These are the only specifications that look into property access: the rules for expressions and
built-ins use `getPropP`, `getMemberP` and the array lemmas below.
-/

namespace JS.Logic

open JSString (ofString)

/-- Property lookup from `l` along prototypes with smaller addresses: `some (some p)` when a
property is found, `some none` when the chain ends without one, `none` when the lookup reaches
something the specification does not cover. -/
def findPropertyP (s : State) (l : Loc) (k : PropertyKey) : Option (Option Property) :=
  match s.obj? l with
  | none => none
  | some o =>
    match o.ownProperty? k with
    | some p => some (some p)
    | none =>
      if o.unmodelled.contains k then none else
      match o.proto with
      | none => some none
      | some p => if p < l then findPropertyP s p k else none
termination_by l

/-- [[Get]] of a property of the object at `l` that is a data property or absent; reading an
accessor property runs code and is not covered. -/
def getPropP (s : State) (l : Loc) (k : PropertyKey) : Option Value :=
  (findPropertyP s l k).bind fun
    | some (.data v ..) => some v
    | some (.accessor ..) => none
    | none => some .undefined

/-- The property key a primitive converts to (ToPropertyKey). -/
def propertyKeyP : Value → Option PropertyKey
  | .undefined => some (.string (ofString "undefined"))
  | .null => some (.string (ofString "null"))
  | .bool b => some (.string (ofString (if b then "true" else "false")))
  | .number n => some (.string n.toJSString)
  | .string s => some (.string s)
  | .symbol s => some (.symbol s)
  | .object _ => none

/-- The value of a property reference with an object base (`getMember`). -/
def getMemberP (s : State) (base key : Value) : Option Value :=
  match base with
  | .object l => (propertyKeyP key).bind (getPropP s l)
  | .string text => (propertyKeyP key).bind fun k =>
      match primitiveOwnProperty? (.string text) k with
      | some (.data v ..) => some v
      | _ => none
  | _ => none

section

variable {s : State} {l : Loc} {k : PropertyKey}

theorem findPropertyP_eq :
    findPropertyP s l k = match s.obj? l with
      | none => none
      | some o =>
        match o.ownProperty? k with
        | some p => some (some p)
        | none =>
          if o.unmodelled.contains k then none else
          match o.proto with
          | none => some none
          | some p => if p < l then findPropertyP s p k else none := by
  rw [findPropertyP]

theorem run_getObj {o : Obj} (h : s.obj? l = some o) : run (getObj l) s = (.ok o, s) := by
  simp [getObj, run_bind, h]

theorem findPropertyP_own {o : Obj} {p : Property} (ho : s.obj? l = some o)
    (hp : o.ownProperty? k = some p) : findPropertyP s l k = some (some p) := by
  rw [findPropertyP_eq, ho]; simp [hp]

theorem findPropertyP_proto {o : Obj} {p : Loc} (ho : s.obj? l = some o)
    (hp : o.ownProperty? k = none) (hu : o.unmodelled.contains k = false) (hpr : o.proto = some p)
    (hlt : p < l) : findPropertyP s l k = findPropertyP s p k := by
  have hu' : k ∉ o.unmodelled := by simpa using hu
  rw [findPropertyP_eq, ho]; simp [hp, hu', hpr, hlt]

theorem findPropertyP_end {o : Obj} (ho : s.obj? l = some o)
    (hp : o.ownProperty? k = none) (hu : o.unmodelled.contains k = false) (hpr : o.proto = none) :
    findPropertyP s l k = some none := by
  have hu' : k ∉ o.unmodelled := by simpa using hu
  rw [findPropertyP_eq, ho]; simp [hp, hu', hpr]

theorem run_getOwnProperty {o : Obj} (ho : s.obj? l = some o) (hu : o.unmodelled.contains k = false) :
    run (getOwnProperty? l k) s = (.ok (o.ownProperty? k), s) := by
  have hu' : k ∉ o.unmodelled := by simpa using hu
  simp [getOwnProperty?, run_bind, run_getObj ho, hu']

theorem lt_of_findPropertyP {r} (h : findPropertyP s l k = some r) : l < s.objs.size := by
  rw [findPropertyP_eq] at h
  split at h
  · cases h
  · exact lt_of_obj? (by assumption)

theorem run_findProperty {r : Option Property} (h : findPropertyP s l k = some r) :
    run (findProperty? l k) s = (.ok r, s) := by
  rw [findProperty?, run_bind_ok run_get]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine run_bind_forIn_walk (rank := id) (P := fun cur => findPropertyP s cur k = some r)
    (res := r) _ _ ?_ _ ?_ _ _ h ?_
  · intro y cur hp
    rw [findPropertyP_eq] at hp
    split at hp
    · cases hp
    · rename_i o ho
      simp only [run_bind, run_getObj ho]
      split at hp
      · rename_i p hp'
        cases hp
        left
        simp [hp']
      · rename_i hp'
        split at hp
        · cases hp
        · rename_i hu
          have hu' : k ∉ o.unmodelled := by simpa using hu
          split at hp
          · rename_i hpr
            cases hp
            left
            simp [hp', hu', hpr]
          · rename_i p hpr
            split at hp
            · rename_i hlt
              right
              refine ⟨p, hlt, hp, ?_⟩
              simp [hp', hu', hpr]
            · cases hp
  · intro c; rfl
  · have := lt_of_findPropertyP h
    simp [Std.Legacy.Range.size]; exact Nat.lt_succ_of_lt this

/-- HasProperty of an object other than a module namespace object: whether the lookup finds a
property. -/
theorem run_hasProperty {o : Obj} {r : Option Property} (ho : s.obj? l = some o)
    (hk : ∀ m e, o.kind ≠ .moduleNamespace m e) (h : findPropertyP s l k = some r) :
    run (hasProperty l k) s = (.ok r.isSome, s) := by
  unfold hasProperty
  simp only [run_bind, run_getObj ho]
  cases hc : o.kind <;> first
    | exact absurd hc (hk _ _)
    | simp [run_findProperty h]

/-- [[Set]] of an object other than a module namespace object: OrdinarySet. -/
theorem run_objSet_nonNamespace {o : Obj} {call : CallFn} {v r : Value} (ho : s.obj? l = some o)
    (hk : ∀ m e, o.kind ≠ .moduleNamespace m e) :
    run (objSet call l k v r) s = run (do setWithOwnDescriptor call k v r (← findProperty? l k)) s := by
  unfold objSet
  simp only [run_bind, run_getObj ho]
  cases hc : o.kind <;> first
    | exact absurd hc (hk _ _)
    | simp [run_bind]

theorem run_objGet {call : CallFn} {receiver v : Value} (h : getPropP s l k = some v) :
    run (objGet call l k receiver) s = (.ok v, s) := by
  simp only [getPropP, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, hv⟩ := h
  simp only [objGet, run_bind, run_findProperty hr]
  rcases r with _ | p
  · cases hv; rfl
  · cases p <;> cases hv; rfl

theorem run_getProp {call : CallFn} {v : Value} (h : getPropP s l k = some v) :
    run (getProp call l k) s = (.ok v, s) := run_objGet h

theorem run_toPropertyKey {call : CallFn} {v : Value} {key : PropertyKey}
    (h : propertyKeyP v = some key) : run (toPropertyKey call v) s = (.ok key, s) := by
  cases v <;> simp_all [propertyKeyP, toPropertyKey, toPrimitive, primitiveToString]

theorem run_getMember {call : CallFn} {base key v : Value} (h : getMemberP s base key = some v) :
    run (getMember call base key) s = (.ok v, s) := by
  cases base with
  | object l =>
    simp only [getMemberP, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, hv⟩ := h
    simp [getMember, run_bind, run_toPropertyKey hk, getV, getPropOf, run_objGet hv]
  | string text =>
    simp only [getMemberP, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, hv⟩ := h
    cases hp : primitiveOwnProperty? (.string text) k with
    | none => simp [hp] at hv
    | some p =>
      cases p with
      | accessor => simp [hp] at hv
      | data w wr en co =>
        simp only [hp, Option.some.injEq] at hv
        subst w
        simp [getMember, run_bind, run_toPropertyKey hk, getV, getPropOf,
          findPrimitiveProperty?, hp, propertyValue]
  | _ => cases h

/-- GetValue of a property reference with an object base and itself as [[ThisValue]]. -/
theorem run_getPropOf {call : CallFn} {v : Value} (h : getPropP s l k = some v) :
    run (getPropOf call (.object l) k (.object l)) s = (.ok v, s) := by
  simp [getPropOf, run_objGet h]

theorem run_allocObj (o : Obj) :
    run (allocObj o) s = (.ok s.objs.size, { s with objs := s.objs.push o }) := by
  simp [allocObj, run_bind, run_map]

theorem run_isCallable_builtin {o : Obj} {name : String} (h : s.obj? l = some o)
    (hk : o.kind = .builtin name) : run (isCallable (.object l)) s = (.ok true, s) := by
  simp [isCallable, run_bind, run_getObj h, hk]

theorem run_isCallable_closure {o : Obj} {c : Closure} (h : s.obj? l = some o)
    (hk : o.kind = .closure c) : run (isCallable (.object l)) s = (.ok true, s) := by
  simp [isCallable, run_bind, run_getObj h, hk]

/-- GetMethod of a property that holds a built-in function object. -/
theorem run_getMethod_builtin {call : CallFn} {f : Loc} {fo : Obj} {name : String}
    (h : getPropP s l k = some (.object f)) (hf : s.obj? f = some fo) (hk : fo.kind = .builtin name) :
    run (getMethod call (.object l) k) s = (.ok (.object f), s) := by
  simp [getMethod, getV, run_bind, run_getPropOf h, run_isCallable_builtin hf hk]

end

/-! ## Array index keys -/

theorem PropertyKey.isArrayIndex?_ofNat {i : Nat} (h : i < 2^32 - 1) :
    (PropertyKey.ofNat i).isArrayIndex? = some i :=
  JSString.isArrayIndex?_ofNat i h

theorem PropertyKey.eq_ofNat_of_isArrayIndex? {k : PropertyKey} {m : Nat}
    (h : k.isArrayIndex? = some m) : k = .ofNat m := by
  cases k with
  | symbol => cases h
  | string s =>
    simp only [PropertyKey.isArrayIndex?, JSString.isArrayIndex?, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    obtain ⟨n, -, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.2]; rfl
    · cases h

theorem PropertyKey.ofNat_ne_lengthKey {i : Nat} (hi : i < 2^32 - 1) :
    PropertyKey.ofNat i ≠ .string lengthKey := by
  intro h
  have := PropertyKey.isArrayIndex?_ofNat hi
  rw [h, show (PropertyKey.string lengthKey).isArrayIndex? = none by decide] at this
  cases this

theorem PropertyKey.ofNat_inj {i j : Nat} (hi : i < 2^32 - 1) (hj : j < 2^32 - 1) :
    PropertyKey.ofNat i = .ofNat j ↔ i = j := by
  constructor
  · intro h
    have h1 := PropertyKey.isArrayIndex?_ofNat hi
    rw [h, PropertyKey.isArrayIndex?_ofNat hj] at h1
    cases h1; rfl
  · rintro rfl; rfl

/-! ## Dense arrays -/

/-- The own properties of a dense array whose elements start at index `i`. -/
def denseProps : Nat → List Value → List (PropertyKey × Property)
  | _, [] => []
  | i, v :: vs => (.ofNat i, .data v) :: denseProps (i + 1) vs

/-- An array with the length `n` whose own properties are the elements `vals` from index 0. -/
def arrayPrefix (proto : Loc) (n : Nat) (vals : List Value) : Obj :=
  { kind := .array n true, props := denseProps 0 vals, proto := some proto }

/-- The dense array with the elements `vals`. -/
def denseArray (proto : Loc) (vals : List Value) : Obj := arrayPrefix proto vals.length vals

/-- The object at `l` is the dense array of `vals` with the realm's `Array.prototype`. -/
def DenseArray (s : State) (l : Loc) (vals : List Value) : Prop :=
  s.obj? l = some (denseArray s.intrinsics.arrayPrototype vals)

/-- The object at `l` is the dense array of the Numbers `xs` with the realm's `Array.prototype`. -/
def DenseNumbers (s : State) (l : Loc) (xs : Array Number) : Prop :=
  DenseArray s l (xs.toList.map .number)

theorem DenseNumbers.dense {s : State} {l : Loc} {xs : Array Number} (h : DenseNumbers s l xs) :
    DenseArray s l (xs.toList.map .number) := h

theorem DenseNumbers.of_dense {s : State} {l : Loc} {vals : List Value} {xs : Array Number}
    (h : DenseArray s l vals) (hv : vals = xs.toList.map .number) : DenseNumbers s l xs := by
  subst hv; exact h

/-- The elements `slice` copies from an array of Numbers. -/
theorem numbers_slice (xs : Array Number) (a stop : Nat) :
    ((xs.toList.map Value.number).drop (min a xs.size)).take (stop - min a xs.size) =
      (xs.extract a stop).toList.map .number := by
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.map_take, List.map_drop]
  by_cases ha : a ≤ xs.size
  · rw [Nat.min_eq_left ha]
  · rw [Nat.min_eq_right (by omega)]
    simp [List.drop_eq_nil_of_le (show (xs.toList.map Value.number).length ≤ xs.size by simp),
      List.drop_eq_nil_of_le (show (xs.toList.map Value.number).length ≤ a by simp; omega)]

/-- The elements of a dense array of Numbers from index `i`. -/
theorem DenseNumbers.of_drop {s : State} {l : Loc} {xs : Array Number} {i : Nat}
    (h : DenseArray s l ((xs.toList.map .number).drop i)) : DenseNumbers s l (xs.extract i xs.size) := by
  refine DenseNumbers.of_dense h ?_
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.map_take, List.map_drop]
  rw [List.take_of_length_le (by simp)]

@[simp] theorem denseProps_length (i : Nat) (vals : List Value) :
    (denseProps i vals).length = vals.length := by
  induction vals generalizing i with
  | nil => rfl
  | cons v vs ih => simp [denseProps, ih]

theorem denseProps_append (i : Nat) (vals vals' : List Value) :
    denseProps i (vals ++ vals') = denseProps i vals ++ denseProps (i + vals.length) vals' := by
  induction vals generalizing i with
  | nil => rfl
  | cons v vs ih => simp [denseProps, ih, Nat.add_assoc, Nat.add_comm 1]

theorem zipIdx_denseProps (i : Nat) (vals : List Value) :
    (vals.zipIdx i).map (fun (v, j) => (PropertyKey.ofNat j, Property.data v)) = denseProps i vals := by
  induction vals generalizing i with
  | nil => rfl
  | cons v vs ih => simp [denseProps, ih]

theorem zipIdx_some_denseProps (i : Nat) (vals : List Value) :
    ((vals.map some).zipIdx i).filterMap
      (fun (v, j) => v.map fun v => ((JSString.ofNat j : PropertyKey), Property.data v)) =
      denseProps i vals := by
  induction vals generalizing i with
  | nil => rfl
  | cons v vs ih => simp [denseProps, ih]; rfl

/-- Lookup of a key among the elements of a dense array starting at index `i`. -/
theorem denseProps_lookup {i : Nat} {vals : List Value} (h : i + vals.length ≤ 2^32 - 1)
    (k : PropertyKey) :
    (denseProps i vals).lookup k = match k.isArrayIndex? with
      | some m => if i ≤ m then vals[m - i]?.map (.data ·) else none
      | none => none := by
  induction vals generalizing i with
  | nil => cases k.isArrayIndex? <;> simp [denseProps]
  | cons v vs ih =>
    simp only [List.length_cons] at h
    have hi : i < 2^32 - 1 := by omega
    by_cases hk : k = .ofNat i
    · subst hk
      simp [denseProps, PropertyKey.isArrayIndex?_ofNat hi]
    · have hne : (k == PropertyKey.ofNat i) = false := by simpa using hk
      simp only [denseProps, List.lookup_cons, hne]
      rw [ih (by omega)]
      cases hm : k.isArrayIndex? with
      | none => rfl
      | some m =>
        have hmi : m ≠ i := fun e => hk (e ▸ PropertyKey.eq_ofNat_of_isArrayIndex? hm)
        by_cases him : i ≤ m
        · have : i + 1 ≤ m := by omega
          simp only [this, ↓reduceIte, him]
          rw [show m - i = (m - (i + 1)) + 1 by omega, List.getElem?_cons_succ]
        · simp [him, show ¬ i + 1 ≤ m by omega]

theorem mem_denseProps {j : Nat} {vals : List Value} {i : Nat} (hi : i < vals.length) :
    (PropertyKey.ofNat (j + i), Property.data vals[i]) ∈ denseProps j vals := by
  induction vals generalizing i j with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero => simp [denseProps]
    | succ i =>
      simp only [denseProps, List.mem_cons]
      right
      have := ih (j := j + 1) (i := i) (by simpa using hi)
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      simpa using this

section dense

variable {p : Loc} {n : Nat} {vals : List Value}

@[simp] theorem arrayPrefix_kind : (arrayPrefix p n vals).kind = .array n true := rfl
@[simp] theorem arrayPrefix_proto : (arrayPrefix p n vals).proto = some p := rfl
@[simp] theorem arrayPrefix_unmodelled : (arrayPrefix p n vals).unmodelled = [] := rfl
@[simp] theorem arrayPrefix_extensible : (arrayPrefix p n vals).extensible = true := rfl

theorem arrayPrefix_ownProperty_index (h : vals.length ≤ 2^32 - 1) {i : Nat} (hi : i < vals.length) :
    (arrayPrefix p n vals).ownProperty? (.ofNat i) = some (.data vals[i]) := by
  simp only [Obj.ownProperty?, arrayPrefix, PropertyKey.ofNat_ne_lengthKey (show i < 2^32 - 1 by omega),
    ↓reduceIte, denseProps_lookup (show 0 + vals.length ≤ 2^32 - 1 by omega),
    PropertyKey.isArrayIndex?_ofNat (show i < 2^32 - 1 by omega), Nat.zero_le, Nat.sub_zero]
  simp [hi]

theorem arrayPrefix_ownProperty_beyond (h : vals.length ≤ 2^32 - 1) {i : Nat} (hi : vals.length ≤ i)
    (hi' : i < 2^32 - 1) : (arrayPrefix p n vals).ownProperty? (.ofNat i) = none := by
  simp only [Obj.ownProperty?, arrayPrefix, PropertyKey.ofNat_ne_lengthKey hi', ↓reduceIte,
    denseProps_lookup (show 0 + vals.length ≤ 2^32 - 1 by omega), PropertyKey.isArrayIndex?_ofNat hi',
    Nat.zero_le, Nat.sub_zero]
  simp [hi]

theorem arrayPrefix_ownProperty_length :
    (arrayPrefix p n vals).ownProperty? (.string lengthKey) =
      some (.data (.number (.ofNat n)) true false false) := by
  simp [Obj.ownProperty?, arrayPrefix]

/-- A key that is neither an array index nor `length` is not an own property of a dense array. -/
theorem arrayPrefix_ownProperty_other (h : vals.length ≤ 2^32 - 1) {k : PropertyKey}
    (hk : k.isArrayIndex? = none) (hl : k ≠ .string lengthKey) :
    (arrayPrefix p n vals).ownProperty? k = none := by
  simp only [Obj.ownProperty?, arrayPrefix, hl, ↓reduceIte,
    denseProps_lookup (show 0 + vals.length ≤ 2^32 - 1 by omega), hk]

end dense

section array

variable {s : State} {l : Loc} {vals : List Value}

theorem DenseArray.lt (h : DenseArray s l vals) : l < s.objs.size := lt_of_obj? h

/-- The value of an element of a dense array. -/
theorem DenseArray.getPropP_index (h : DenseArray s l vals) (hs : vals.length ≤ 2^32 - 1) {i : Nat}
    (hi : i < vals.length) : getPropP s l (.ofNat i) = some vals[i] := by
  rw [getPropP, findPropertyP_own h (arrayPrefix_ownProperty_index hs hi)]; rfl

theorem DenseArray.getPropP_length (h : DenseArray s l vals) :
    getPropP s l (.string lengthKey) = some (.number (.ofNat vals.length)) := by
  rw [getPropP, findPropertyP_own h arrayPrefix_ownProperty_length]; rfl

theorem DenseArray.getMemberP_length (h : DenseArray s l vals) :
    getMemberP s (.object l) (.string (ofString "length")) = some (.number (.ofNat vals.length)) := by
  simp only [getMemberP, propertyKeyP, Option.bind_some]
  exact h.getPropP_length

theorem DenseArray.getMemberP_index (h : DenseArray s l vals) (hs : vals.length ≤ 2^32 - 1)
    {i : Nat} (hi : i < vals.length) :
    getMemberP s (.object l) (.number (.ofNat i)) = some vals[i] := by
  simp only [getMemberP, propertyKeyP, Option.bind_some,
    Number.toJSString_ofNat (show i < 2^52 by omega)]
  exact h.getPropP_index hs hi

theorem DenseNumbers.getMemberP_length {xs : Array Number} (h : DenseNumbers s l xs) :
    getMemberP s (.object l) (.string (ofString "length")) = some (.number (.ofNat xs.size)) := by
  simpa using h.dense.getMemberP_length

theorem DenseNumbers.getMemberP_index {xs : Array Number} (h : DenseNumbers s l xs)
    (hs : xs.size ≤ 2^32 - 1) {i : Nat} (hi : i < xs.size) :
    getMemberP s (.object l) (.number (.ofNat i)) = some (.number xs[i]) := by
  have := h.dense.getMemberP_index (by simpa using hs) (i := i) (by simpa using hi)
  simpa using this

end array

/-! ## Writing arrays -/

section writes

variable {s : State} {l : Loc} {call : CallFn}

theorem setIfInBounds_self {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    a.setIfInBounds i x = a := by
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_setIfInBounds]
  split
  · subst_vars
    obtain ⟨hj, hx⟩ := Array.getElem?_eq_some_iff.1 h
    simp [hj, hx]
  · rfl

/-- CreateDataProperty of the next element of an array whose own properties are its elements. -/
theorem run_createDataProperty_next {p n : Nat} {vals : List Value} {v : Value}
    (ho : s.obj? l = some (arrayPrefix p n vals)) (hs : vals.length < 2^32 - 1) :
    run (createDataProperty call l (.ofNat vals.length) v) s =
      (.ok true, { s with objs := s.objs.set! l (arrayPrefix p (max n (vals.length + 1)) (vals ++ [v])) }) := by
  have hown : (denseProps 0 vals).lookup (.ofNat vals.length) = none := by
    simp only [denseProps_lookup (show 0 + vals.length ≤ 2^32 - 1 by omega),
      PropertyKey.isArrayIndex?_ofNat hs]
    simp
  have hl := lt_of_obj? ho
  simp only [State.obj?] at ho
  by_cases hn : n ≤ vals.length
  · have hmax : max n (vals.length + 1) = vals.length + 1 := by omega
    simp [createDataProperty, defineOwnProperty, run_bind, run_getObj ho,
      PropertyKey.ofNat_ne_lengthKey hs, PropertyKey.isArrayIndex?_ofNat hs, defineInProps, hown,
      validateAndApply, Descriptor.ofValue, Property.toDescriptor, Descriptor.isAccessor, setObj,
      hn, modifyObj, arrayPrefix, run_map]
    rw [run_getObj (by simp [State.obj?, hl]; rfl)]
    simp [hmax, denseProps_append, denseProps]
  · have hmax : max n (vals.length + 1) = n := by omega
    simp [createDataProperty, defineOwnProperty, run_bind, run_getObj ho,
      PropertyKey.ofNat_ne_lengthKey hs, PropertyKey.isArrayIndex?_ofNat hs, defineInProps, hown,
      validateAndApply, Descriptor.ofValue, Property.toDescriptor, Descriptor.isAccessor, setObj,
      hn, hmax, arrayPrefix, denseProps_append, denseProps, run_map]

/-- [[Set]] of an array's `length` to its own length changes nothing. -/
theorem run_objSet_length_same {p n : Nat} {vals : List Value}
    (ho : s.obj? l = some (arrayPrefix p n vals)) (hn : n < 2^32) :
    run (objSet call l (.string lengthKey) (.number (.ofNat n)) (.object l)) s = (.ok true, s) := by
  have hu := Number.toUint32Nat_ofNat hn
  have he := Number.equal_ofNat (a := n) (b := n) (by omega) (by omega)
  have hf := findPropertyP_own ho (arrayPrefix_ownProperty_length (p := p) (n := n) (vals := vals))
  have hset : s.objs.setIfInBounds l (arrayPrefix p n vals) = s.objs := setIfInBounds_self ho
  simp [objSet, setWithOwnDescriptor, run_bind, run_findProperty hf, getOwnProperty?,
    run_getObj ho, arrayPrefix_ownProperty_length, defineOwnProperty, arraySetLength, hu, he,
    validateAndApply, Descriptor.isAccessor, Descriptor.isData, setObj, run_map, Id.run, toNumber]
  simp only [arrayPrefix] at hset ⊢
  rw [hset]

end writes

end JS.Logic
