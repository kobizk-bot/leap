import JS.Shallow.Stmt

/-!
# Nested arrays

Arrays whose elements are objects: arrays of primitives, pairs of primitives (fixed-length arrays
typed as tuples), and arrays of these. `Nested α` gives the encoding of an element type: when a
deep value encodes an element, and the locations of the arrays of that encoding. `Nest.of a` is
the shallow value `SVal.nest` of a variable holding the array `a` of such elements: its own array
at the variable's location, and the arrays inside it at the locations `inner` reads from the
state. Reads of elements of elements, lengths of elements and writes of elements of elements
(`a[i][j] = e` for an array of primitive arrays that the body owns) have simulation lemmas.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-! ## The elements of an object -/

/-- The values of the data properties of the object at `l`, in order. -/
def elemsAt (st : State) (l : Loc) : List Value :=
  match st.obj? l with
  | some o => o.props.filterMap fun p => match p.2 with
    | .data v .. => some v
    | _ => none
  | none => []

theorem filterMap_denseProps (i : Nat) (vals : List Value) :
    (denseProps i vals).filterMap (fun p => match p.2 with | .data v .. => some v | _ => none) = vals := by
  induction vals generalizing i with
  | nil => rfl
  | cons v vs ih => simp [denseProps, ih]

theorem DenseArray.elemsAt {st : State} {l : Loc} {vals : List Value} (h : DenseArray st l vals) :
    elemsAt st l = vals := by
  simp [JS.Shallow.elemsAt, show st.obj? l = _ from h, denseArray, arrayPrefix, filterMap_denseProps]

theorem elemsAt_congr {st st' : State} {l : Loc} (h : st'.obj? l = st.obj? l) : elemsAt st' l = elemsAt st l := by
  simp [JS.Shallow.elemsAt, h]

/-! ## Element types -/

/-- An array element type whose values are objects: `At st v a` says that the deep value `v`
encodes `a` in `st`; `locs st v a` lists the locations of the arrays of that encoding a body may
write (the rows of an array of arrays), and `frozen st v a` those of the immutable pairs, which
nothing writes and which other values may share. All depend only on the objects at these
locations, which are allocated dense arrays, the first the location `v` refers to. -/
class Nested (α : Type) where
  At : State → Value → α → Prop
  locs : State → Value → α → List Loc
  frozen : State → Value → α → List Loc
  frame : ∀ {st st' : State} {v : Value} {a : α}, At st v a →
    (∀ m ∈ locs st v a ++ frozen st v a, st'.obj? m = st.obj? m) →
    st'.intrinsics = st.intrinsics → At st' v a ∧ locs st' v a = locs st v a ∧ frozen st' v a = frozen st v a
  dense : ∀ {st : State} {v : Value} {a : α}, At st v a → ∀ m ∈ locs st v a ++ frozen st v a, ∃ vs, DenseArray st m vs
  head : ∀ {st : State} {v : Value} {a : α}, At st v a → ∃ l, v = .object l ∧ l ∈ locs st v a ++ frozen st v a

theorem Nested.lt {α : Type} [Nested α] {st : State} {v : Value} {a : α} (h : Nested.At st v a) :
    ∀ m ∈ Nested.locs st v a ++ Nested.frozen st v a, m < st.objs.size := fun m hm => by
  obtain ⟨vs, hd⟩ := Nested.dense h m hm
  exact lt_of_obj? hd

/-- An array of primitives. -/
instance Nested.prims {α : Type} [Prim α] : Nested (Array α) where
  At st v a := ∃ l, v = .object l ∧ DenseArray st l (a.toList.map Enc.enc)
  locs _ v _ := match v with
    | .object l => [l]
    | _ => []
  frozen _ _ _ := []
  frame := by
    rintro st st' v a ⟨l, rfl, hd⟩ hm hi
    exact ⟨⟨l, rfl, DenseArray.frame hd (hm l (by simp)) hi⟩, rfl, rfl⟩
  dense := by
    rintro st v a ⟨l, rfl, hd⟩ m hm
    simp only [List.append_nil, List.mem_singleton] at hm; subst hm; exact ⟨_, hd⟩
  head := by
    rintro st v a ⟨l, rfl, hd⟩
    exact ⟨l, rfl, by simp⟩

/-- A pair of primitives: a fixed-length array of two elements, immutable. -/
instance Nested.pair {α β : Type} [Prim α] [Prim β] : Nested (α × β) where
  At st v p := ∃ l, v = .object l ∧ DenseArray st l [Enc.enc p.1, Enc.enc p.2]
  locs _ _ _ := []
  frozen _ v _ := match v with
    | .object l => [l]
    | _ => []
  frame := by
    rintro st st' v a ⟨l, rfl, hd⟩ hm hi
    exact ⟨⟨l, rfl, DenseArray.frame hd (hm l (by simp)) hi⟩, rfl, rfl⟩
  dense := by
    rintro st v a ⟨l, rfl, hd⟩ m hm
    simp only [List.nil_append, List.mem_singleton] at hm; subst hm; exact ⟨_, hd⟩
  head := by
    rintro st v a ⟨l, rfl, hd⟩
    exact ⟨l, rfl, by simp⟩

/-- An array of nested arrays: the array of references to its elements' encodings. -/
def Nested.ArrAt {α : Type} [Nested α] (st : State) (l : Loc) (a : Array α) : Prop :=
  ∃ vals, DenseArray st l vals ∧ vals.length = a.size ∧ ∀ p ∈ vals.zip a.toList, Nested.At st p.1 p.2

/-- The locations of the arrays inside an array of nested arrays at `l` that a body may write. -/
def Nested.innerAt {α : Type} [Nested α] (st : State) (l : Loc) (a : Array α) : List Loc :=
  ((elemsAt st l).zip a.toList).flatMap fun p => Nested.locs st p.1 p.2

/-- The locations of the immutable pairs inside an array of nested arrays at `l`. -/
def Nested.frozenAt {α : Type} [Nested α] (st : State) (l : Loc) (a : Array α) : List Loc :=
  ((elemsAt st l).zip a.toList).flatMap fun p => Nested.frozen st p.1 p.2

theorem Nested.arrAt_frame {α : Type} [Nested α] {st st' : State} {l : Loc} {a : Array α}
    (h : Nested.ArrAt st l a) (hm : ∀ m ∈ l :: (Nested.innerAt st l a ++ Nested.frozenAt st l a), st'.obj? m = st.obj? m)
    (hi : st'.intrinsics = st.intrinsics) :
    Nested.ArrAt st' l a ∧ Nested.innerAt st' l a = Nested.innerAt st l a ∧
      Nested.frozenAt st' l a = Nested.frozenAt st l a := by
  obtain ⟨vals, hd, hlen, hall⟩ := h
  have hl : st'.obj? l = st.obj? l := hm l (List.mem_cons_self ..)
  have hel : elemsAt st' l = elemsAt st l := elemsAt_congr hl
  have hchild : ∀ p ∈ vals.zip a.toList, Nested.At st' p.1 p.2 ∧ Nested.locs st' p.1 p.2 = Nested.locs st p.1 p.2 ∧
      Nested.frozen st' p.1 p.2 = Nested.frozen st p.1 p.2 := by
    intro p hp
    refine Nested.frame (hall p hp) (fun m hm' => hm m (List.mem_cons_of_mem _ ?_)) hi
    simp only [Nested.innerAt, Nested.frozenAt, DenseArray.elemsAt hd, List.mem_append]
    rcases List.mem_append.1 hm' with hm' | hm'
    · exact .inl (List.mem_flatMap.2 ⟨p, hp, hm'⟩)
    · exact .inr (List.mem_flatMap.2 ⟨p, hp, hm'⟩)
  refine ⟨⟨vals, DenseArray.frame hd hl hi, hlen, fun p hp => (hchild p hp).1⟩, ?_, ?_⟩
  · simp only [Nested.innerAt, hel, DenseArray.elemsAt hd]
    exact flatMap_congr' fun p hp => (hchild p hp).2.1
  · simp only [Nested.frozenAt, hel, DenseArray.elemsAt hd]
    exact flatMap_congr' fun p hp => (hchild p hp).2.2

theorem Nested.arrAt_dense {α : Type} [Nested α] {st : State} {l : Loc} {a : Array α}
    (h : Nested.ArrAt st l a) : ∀ m ∈ l :: (Nested.innerAt st l a ++ Nested.frozenAt st l a), ∃ vs, DenseArray st m vs := by
  obtain ⟨vals, hd, hlen, hall⟩ := h
  intro m hm
  rcases List.mem_cons.1 hm with rfl | hm
  · exact ⟨_, hd⟩
  · simp only [Nested.innerAt, Nested.frozenAt, DenseArray.elemsAt hd, List.mem_append, List.mem_flatMap] at hm
    rcases hm with ⟨p, hp, hm⟩ | ⟨p, hp, hm⟩
    · exact Nested.dense (hall p hp) m (List.mem_append_left _ hm)
    · exact Nested.dense (hall p hp) m (List.mem_append_right _ hm)

/-- An array of nested arrays, itself an element. -/
instance (priority := low) Nested.array {α : Type} [Nested α] : Nested (Array α) where
  At st v a := ∃ l, v = .object l ∧ Nested.ArrAt st l a
  locs st v a := match v with
    | .object l => l :: Nested.innerAt st l a
    | _ => []
  frozen st v a := match v with
    | .object l => Nested.frozenAt st l a
    | _ => []
  frame := by
    rintro st st' v a ⟨l, rfl, h⟩ hm hi
    obtain ⟨h1, h2, h3⟩ := Nested.arrAt_frame h (fun m hm' => hm m (by simpa using hm')) hi
    exact ⟨⟨l, rfl, h1⟩, by simp only; rw [h2], by simp only; rw [h3]⟩
  dense := by
    rintro st v a ⟨l, rfl, h⟩ m hm
    exact Nested.arrAt_dense h m (by simpa using hm)
  head := by
    rintro st v a ⟨l, rfl, h⟩
    exact ⟨l, rfl, by simp⟩

/-- An array of primitive arrays has no pairs. -/
theorem Nested.frozenAt_prims {α : Type} [Prim α] (st : State) (l : Loc) (a : Array (Array α)) :
    Nested.frozenAt st l a = [] := by
  simp [Nested.frozenAt, Nested.frozen]

/-- The shallow value of a variable holding an array of nested arrays. -/
def Nest.of {α : Type} [Nested α] (a : Array α) : Nest where
  holds st l := Nested.ArrAt st l a
  inner st l := Nested.innerAt st l a
  frozen st l := Nested.frozenAt st l a
  frame h hm hi := Nested.arrAt_frame h hm hi
  lt h m hm := by
    obtain ⟨vs, hd⟩ := Nested.arrAt_dense h m hm
    exact lt_of_obj? hd
  dense h m hm := Nested.arrAt_dense h m hm

/-! ## Reads -/

/-- The element `i` of an array of nested arrays at `l`: a value that encodes it, at a location
among the arrays inside. -/
theorem Nested.ArrAt.elem {α : Type} [Nested α] {st : State} {l : Loc} {a : Array α}
    (h : Nested.ArrAt st l a) {i : Nat} (hi : i < a.size) :
    ∃ vals, DenseArray st l vals ∧ vals.length = a.size ∧ ∃ hv : i < vals.length,
      Nested.At st vals[i] a[i] ∧ (∀ m ∈ Nested.locs st vals[i] a[i], m ∈ Nested.innerAt st l a) ∧
      ∀ m ∈ Nested.frozen st vals[i] a[i], m ∈ Nested.frozenAt st l a := by
  obtain ⟨vals, hd, hlen, hall⟩ := h
  have hv : i < vals.length := by omega
  have hp : (vals[i], a[i]) ∈ vals.zip a.toList := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  refine ⟨vals, hd, hlen, hv, hall _ hp, fun m hm => ?_, fun m hm => ?_⟩
  · simp only [Nested.innerAt, DenseArray.elemsAt hd]
    exact List.mem_flatMap.2 ⟨(vals[i], a[i]), hp, hm⟩
  · simp only [Nested.frozenAt, DenseArray.elemsAt hd]
    exact List.mem_flatMap.2 ⟨(vals[i], a[i]), hp, hm⟩

/-- `a[i][j]` of an array of primitive arrays at integer keys below `2^32 - 1`: stuck where
`a[i]` is `undefined`. -/
@[inline] def read2 {α : Type} (a : Array (Array α)) (i j : Int) : Option (Option α) :=
  if h : 0 ≤ i ∧ i.toNat < a.size then read a[i.toNat] j else none

/-- `a[i].length` of an array of arrays. -/
@[inline] def len2 {α : Type} (a : Array (Array α)) (i : Int) : Option Int :=
  if h : 0 ≤ i ∧ i.toNat < a.size then some (len a[i.toNat]) else none

section reads

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- A read with an integer key below `2^32 - 1` of a dense array of primitives. -/
theorem getMemberP_read {α : Type} [Prim α] {st : State} (hw : World st) {l : Loc} {a : Array α}
    (hd : DenseArray st l (a.toList.map Enc.enc)) {k : Int} (hb : 0 ≤ k ∧ k < 2^32 - 1) :
    getMemberP st (.object l) (.number (.ofInt k)) = some (Enc.enc (idx a k)) := by
  have hsize := hd.length_le hw
  simp only [List.length_map, Array.length_toList] at hsize
  have hkey : Number.ofInt k = Number.ofNat k.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  rw [hkey]
  by_cases hin : 0 ≤ k ∧ k.toNat < a.size
  · simp only [idx, hin, and_self, ↓reduceDIte]
    rw [hd.getMemberP_index (by simpa using hsize) (by simpa using hin.2)]
    simp [Enc.enc]
  · simp only [idx, hin, ↓reduceDIte]
    have hge : a.size ≤ k.toNat := by omega
    simp only [getMemberP, propertyKeyP, Option.bind_some, Number.toJSString_ofNat (show k.toNat < 2^52 by omega)]
    rw [getPropP, show PropertyKey.string (JSString.ofNat k.toNat) = .ofNat k.toNat from rfl,
      findPropertyP_beyond hw hd (by simpa using hge) (by omega)]
    rfl

/-- The array `a[i]` of an array of nested arrays variable, with an integer key in the array. -/
theorem getMemberP_elem {α : Type} [Nested α] {st : State} (hw : World st) {l : Loc} {a : Array α}
    (h : Nested.ArrAt st l a) {i : Int} (hi : 0 ≤ i ∧ i.toNat < a.size) :
    ∃ v, getMemberP st (.object l) (.number (.ofInt i)) = some v ∧ Nested.At st v a[i.toNat] ∧
      (∀ m ∈ Nested.locs st v a[i.toNat], m ∈ Nested.innerAt st l a) ∧
      ∀ m ∈ Nested.frozen st v a[i.toNat], m ∈ Nested.frozenAt st l a := by
  obtain ⟨vals, hd, hlen, hv, hat, hin, hfz⟩ := h.elem hi.2
  refine ⟨vals[i.toNat], ?_, hat, hin, hfz⟩
  have hsize := hd.length_le hw
  have hkey : Number.ofInt i = Number.ofNat i.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hi.1]
  rw [hkey, hd.getMemberP_index hsize hv]

/-- `a[i][j]` of a variable holding an array of primitive arrays. -/
theorem pure_index2 {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array (Array α)) (hget : ∀ s, Vars.val s sl.var = .nest (Nest.of (get s))) {ei ej : Expr}
    {fi fj : σ → Option Int} (hi : SimPure Δ scs ei fi) (hj : SimPure Δ scs ej fj) :
    SimPure Δ scs (.index (.index (.ident (VarNames.name sl.var)) ei) ej)
      (fun s => (fi s).bind fun i => (fj s).bind fun j => read2 (get s) i j) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨i, hiv, j, hjv, hc⟩ := hc
  simp only [read2] at hc
  split at hc
  · rename_i hin
    simp only [read] at hc
    split at hc <;> cases hc
    rename_i hb
    refine ⟨?_, trivial⟩
    have hl := hr.read_obj hsl hinit (hget s) rfl
    have hh : Nested.ArrAt st (L sl.var) (get s) := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
    obtain ⟨v, hv, ⟨m, rfl, hdm⟩, -⟩ := getMemberP_elem hr.world hh hin
    simp only [evalP, hl, Option.bind_some, (hi L E es s st i hr hiv).1, (hj L E es s st j hr hjv).1, Enc.enc, hv]
    exact getMemberP_read hr.world hdm hb
  · cases hc

/-- `a[i].length` of a variable holding an array of primitive arrays. -/
theorem pure_length2 {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array (Array α)) (hget : ∀ s, Vars.val s sl.var = .nest (Nest.of (get s))) {ei : Expr}
    {fi : σ → Option Int} (hi : SimPure Δ scs ei fi) :
    SimPure Δ scs (.member (.index (.ident (VarNames.name sl.var)) ei) "length")
      (fun s => (fi s).bind fun i => len2 (get s) i) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨i, hiv, hc⟩ := hc
  simp only [len2] at hc
  split at hc <;> cases hc
  rename_i hin
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hh : Nested.ArrAt st (L sl.var) (get s) := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  obtain ⟨v, hv, ⟨m, rfl, hdm⟩, -⟩ := getMemberP_elem hr.world hh hin
  have hsize := hdm.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize
  refine ⟨?_, by show ((get s)[i.toNat].size : Int).natAbs ≤ 2^53; omega⟩
  simp only [evalP, hl, Option.bind_some, (hi L E es s st i hr hiv).1, Enc.enc, hv, hdm.getMemberP_length,
    List.length_map, Array.length_toList, len]
  rfl

/-- `a.length` of a variable holding an array of nested arrays. -/
theorem pure_lengthNest {α : Type} [Nested α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .nest (Nest.of (get s))) :
    SimPure Δ scs (.member (.ident (VarNames.name sl.var)) "length") (fun s => some (len (get s))) := by
  intro L E es s st c hr hc
  cases hc
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hh : Nested.ArrAt st (L sl.var) (get s) := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  obtain ⟨vals, hd, hlen, -⟩ := hh
  have hsize := hd.length_le hr.world
  refine ⟨?_, by show ((get s).size : Int).natAbs ≤ 2^53; omega⟩
  simp only [evalP, hl, Option.bind_some, hd.getMemberP_length, Enc.enc, len, hlen]
  rfl

end reads

/-! ## Arrays of primitive arrays -/

theorem mem_zip_iff_getElem {α β : Type} {xs : List α} {ys : List β} {p : α × β} :
    p ∈ xs.zip ys ↔ ∃ k, ∃ (h1 : k < xs.length) (h2 : k < ys.length), p = (xs[k], ys[k]) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [List.length_zip] at hk
    exact ⟨k, by omega, by omega, by simp⟩
  · rintro ⟨k, h1, h2, rfl⟩
    exact ⟨k, by simp; omega, by simp⟩

/-- The rows of an array of primitive arrays: their locations, in order, which are the arrays
inside it. -/
theorem Nested.rows {α : Type} [Prim α] {st : State} :
    ∀ (vals : List Value) (xs : List (Array α)), vals.length = xs.length →
      (∀ p ∈ vals.zip xs, Nested.At st p.1 p.2) →
      ∃ refs : List Loc, vals = refs.map .object ∧
        (vals.zip xs).flatMap (fun p => Nested.locs st p.1 p.2) = refs ∧
        ∀ k (h : k < refs.length) (h' : k < xs.length), DenseArray st refs[k] (xs[k].toList.map Enc.enc)
  | [], [], _, _ => ⟨[], rfl, rfl, fun k h => by simp at h⟩
  | v :: vs, x :: xs, hlen, hall => by
    obtain ⟨m, rfl, hd⟩ := hall (v, x) (List.mem_cons_self ..)
    obtain ⟨refs, rfl, hfl, hk⟩ := Nested.rows vs xs (by simpa using hlen)
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    refine ⟨m :: refs, rfl, ?_, fun k h h' => ?_⟩
    · simp only [List.zip_cons_cons, List.flatMap_cons, hfl]; rfl
    · cases k with
      | zero => exact hd
      | succ k => exact hk k (by simpa using h) (by simpa using h')
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- The arrays inside an array of primitive arrays are its rows. -/
theorem Nested.flatMap_rows {α : Type} [Prim α] (st : State) :
    ∀ (refs : List Loc) (xs : List (Array α)), refs.length = xs.length →
      ((refs.map .object).zip xs).flatMap (fun p => Nested.locs st p.1 p.2) = refs
  | [], [], _ => rfl
  | m :: refs, x :: xs, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons]
    rw [Nested.flatMap_rows st refs xs (by simpa using h)]; rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- An array of primitive arrays at `l` from its rows. -/
theorem Nested.arrAt_of_rows {α : Type} [Prim α] {st : State} {l : Loc} {a : Array (Array α)}
    {refs : List Loc} (hd : DenseArray st l (refs.map .object)) (hlen : refs.length = a.size)
    (hrows : ∀ k (h : k < refs.length) (h' : k < a.size), DenseArray st refs[k] (a[k].toList.map Enc.enc)) :
    Nested.ArrAt st l a := by
  refine ⟨_, hd, by simpa using hlen, fun p hp => ?_⟩
  obtain ⟨k, h1, h2, rfl⟩ := mem_zip_iff_getElem.1 hp
  simp only [List.length_map] at h1
  simp only [List.getElem_map, Array.getElem_toList]
  exact ⟨refs[k], rfl, hrows k h1 (by simpa using h2)⟩

/-- `a[i][j] = v` inside an array of primitive arrays: stuck where `a[i]` is `undefined` or the
write is outside `a[i]`. -/
@[inline] def upd2 {α : Type} (a : Array (Array α)) (i j : Int) (v : α) : Option (Array (Array α)) :=
  if h : 0 ≤ i ∧ i.toNat < a.size then (upd a[i.toNat] j v).map fun r => a.set! i.toNat r else none

section writes

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- `a[i][j] = e` for a variable holding an array of primitive arrays that the body writes. -/
theorem eff_index2_assign {ρ α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hwr : sl.var ∈ Δ.writable)
    (get : σ → Array (Array α)) (hget : ∀ s, Vars.val s sl.var = .nest (Nest.of (get s)))
    {ei ej e : Expr} {fi fj : σ → Option Int} {fv : σ → Option α} (hi : SimPure Δ scs ei fi)
    (hj : SimPure Δ scs ej fj) (he : SimPure Δ scs e fv) (set : σ → Array (Array α) → σ)
    (hval : ∀ s a, Vars.val (set s a) sl.var = .nest (Nest.of a))
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (set s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (set s a) = Vars.rand s) (hni : ∀ (s : σ) y fs, Vars.val s y ≠ .inst fs) :
    SimEff (ρ := ρ) Δ scs (.assign none (.index (.index (.ident (VarNames.name sl.var)) ei) ej) e)
      (SM.step fun s => (fi s).bind fun i => (fj s).bind fun j => (fv s).bind fun v =>
        (upd2 (get s) i j v).map (set s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs'
  obtain ⟨i, hiv, j, hjv, v, hv, a', ha', rfl⟩ := hs'
  obtain ⟨ei', -⟩ := hi L E es s st i hr hiv
  obtain ⟨ej', -⟩ := hj L E es s st j hr hjv
  obtain ⟨ev, -⟩ := he L E es s st v hr hv
  simp only [upd2] at ha'
  split at ha'
  case isFalse => cases ha'
  rename_i hin
  simp only [upd, Option.map_eq_some_iff] at ha'
  obtain ⟨r', hr', rfl⟩ := ha'
  split at hr' <;> cases hr'
  rename_i hb
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hobj : (Vars.val s sl.var).isObj = true := by rw [hget]; rfl
  have hh : Nested.ArrAt st (L sl.var) (get s) := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  obtain ⟨vals, hd, hlen, hall⟩ := hh
  obtain ⟨refs, rfl, hinner, hrows⟩ := Nested.rows vals (get s).toList (by simpa using hlen) hall
  simp only [List.length_map] at hlen
  have hinnerEq : (Vars.val s sl.var).inner st (L sl.var) = refs := by
    rw [hget]; simp only [SVal.inner, Nest.of, Nested.innerAt, DenseArray.elemsAt hd]; exact hinner
  have hik : i.toNat < refs.length := by omega
  have hrow := hrows i.toNat hik (by simpa using hin.2)
  simp only [Array.getElem_toList] at hrow
  have hm : refs[i.toNat] ∈ (Vars.val s sl.var).inner st (L sl.var) := by rw [hinnerEq]; exact List.getElem_mem hik
  have hnd : (L sl.var :: refs).Nodup := by rw [← hinnerEq]; exact ((hr.nest sl.var ⟨sl, hsl, rfl, hinit⟩).2 hwr)
  have hsize := hrow.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize
  have hkey : Number.ofInt j = Number.ofNat j.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  -- the row after the write
  let row' := (get s)[i.toNat].set! j.toNat v
  let st' : State := { st with
    objs := st.objs.set! refs[i.toNat] (denseArray st.intrinsics.arrayPrototype (row'.toList.map Enc.enc)) }
  have hwf : ObjWF st refs[i.toNat] (denseArray st.intrinsics.arrayPrototype (row'.toList.map Enc.enc)) :=
    ObjWF.denseArray (hrow.proto_lt hr.world) (by simpa [row'] using hsize)
      (fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact Prim.valid x st)
  have hneL : L sl.var ≠ refs[i.toNat] := fun e => (List.nodup_cons.1 hnd).1 (e ▸ List.getElem_mem hik)
  have hrowsNd := (List.nodup_cons.1 hnd).2
  have hobj? : ∀ k (hk : k < refs.length), k ≠ i.toNat → st'.obj? refs[k] = st.obj? refs[k] := by
    intro k hk hne
    have : refs[i.toNat] ≠ refs[k] := fun e => hne (hrowsNd.getElem_inj.1 e).symm
    simp [st', this]
  have hdL : DenseArray st' (L sl.var) (refs.map .object) :=
    DenseArray.frame hd (by simp [st', Ne.symm hneL]) rfl
  have hholds : Nested.ArrAt st' (L sl.var) ((get s).set! i.toNat row') := by
    refine Nested.arrAt_of_rows hdL (by simp; omega) fun k h h' => ?_
    by_cases hk : k = i.toNat
    · subst hk
      simp only [Array.set!_eq_setIfInBounds]
      show st'.obj? _ = _
      simp [st', hrow.lt, row']
    · have h'' : k < (get s).size := by simpa using h'
      rw [show ((get s).set! i.toNat row')[k]'h' = (get s)[k] from by
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.getElem_setIfInBounds h'']; simp [show i.toNat ≠ k from Ne.symm hk]]
      have := hrows k h (by simpa using h'')
      simp only [Array.getElem_toList] at this
      exact DenseArray.frame this (hobj? k h hk) rfl
  have hin' : (Vars.val (set s ((get s).set! i.toNat row')) sl.var).inner st' (L sl.var) =
      (Vars.val s sl.var).inner st (L sl.var) := by
    rw [hval, hinnerEq]
    simp only [SVal.inner, Nest.of, Nested.innerAt, DenseArray.elemsAt hdL]
    exact Nested.flatMap_rows st' refs _ (by simp; omega)
  have hr' := hr.writeInner ⟨sl, hsl, rfl, hinit⟩ hwr hobj hm hwf (s' := set s ((get s).set! i.toNat row'))
    (by rw [hval]; rfl) (by rw [hval]; exact hholds) hin' (by rw [hval]; trivial) (hother s _) (hrand s _) hni
    (fun m hm => by rw [hval] at hm; simp [SVal.frozen, Nest.of, Nested.frozenAt, Nested.frozen] at hm)
  have hkey' : propertyKeyP (Enc.enc (Number.ofInt j) : Value) = some (.ofNat j.toNat) := by
    simp [Enc.enc, propertyKeyP, hkey, Number.toJSString_ofNat (show j.toNat < 2^52 by omega)]; rfl
  have hiKey : Number.ofInt i = Number.ofNat i.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hin.1]
  have hsizeL := hd.length_le hr.world
  simp only [List.length_map] at hsizeL
  refine total_assign_index (l := refs[i.toNat]) (pk := .ofNat j.toNat) ?_ ej' ev hkey' (fun call => ?_)
    ⟨_, ?_, L, hr'⟩
  · simp only [evalP, hl, Option.bind_some, ei', Enc.enc, hiKey]
    rw [hd.getMemberP_index (by simpa using hsizeL) (by simpa using hik)]
    simp
  · rw [run_putV_index hrow (by simpa using hsize) (by simpa using hb.2)]
    simp only [row', Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]
  · have hjs : j < ((get s)[i.toNat].size : Int) := by omega
    simp [SM.step, upd2, upd, hin, hb, hjs, hiv, hjv, hv, row']

end writes

end JS.Shallow
