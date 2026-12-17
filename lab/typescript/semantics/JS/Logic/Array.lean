import JS.Logic.Object

/-!
# Array built-ins

Specifications of the built-ins the logic certifies on dense arrays in a `World`:
`Array.prototype.push` with one argument, `Array.prototype.slice` with one or two safe natural
arguments, and `Math.floor`; and the lookup of the methods of `Array.prototype` on a dense
array. Each is a run equation for the call operation of the interpreter with any fuel that
reaches the getter of `Array[@@species]`.
-/

namespace JS.Logic

open JSString (ofString)
open Builtins.Array Builtins.Object

/-! ## Dense arrays in a world -/

section world

variable {s : State} {l : Loc} {vals : List Value}

theorem DenseArray.proto_lt (hw : World s) (h : DenseArray s l vals) :
    s.intrinsics.arrayPrototype < l :=
  hw.proto_lt h rfl

/-- An array has at most 2^32 − 1 elements in a world. -/
theorem DenseArray.length_le (hw : World s) (h : DenseArray s l vals) : vals.length ≤ 2^32 - 1 :=
  (hw.cells.objs l _ h).kind

/-- The elements of a dense array in a world are valid. -/
theorem DenseArray.valid (hw : World s) (h : DenseArray s l vals) : ∀ v ∈ vals, v.Valid s := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hlen := h.length_le hw
  have hp := (hw.cells.objs l _ h).props (.ofNat i, .data vals[i]) (by
    simpa [denseArray, arrayPrefix] using mem_denseProps (j := 0) hi)
  exact hp

theorem DenseNumbers.size_le {xs : Array Number} (hw : World s) (h : DenseNumbers s l xs) :
    xs.size ≤ 2^32 - 1 := by
  simpa using h.dense.length_le hw

/-- An array index key is found on neither `Array.prototype` nor `Object.prototype`. -/
theorem findPropertyP_arrayPrototype_index (hw : World s) {i : Nat} (hi : i < 2^32 - 1) :
    findPropertyP s s.intrinsics.arrayPrototype (.ofNat i) = some none := by
  obtain ⟨ao, hao, hap, hai, _⟩ := hw.realm.arrayPrototype
  obtain ⟨oo, hoo, hop, hoi⟩ := hw.realm.objectPrototype
  rw [findPropertyP_proto hao (hai i hi).1 (hai i hi).2 hap (hw.proto_lt hao hap)]
  exact findPropertyP_end hoo (hoi i hi).1 (hoi i hi).2 hop

/-- Appending to a dense array: no property at the next index along its prototype chain. -/
theorem DenseArray.findPropertyP_end (hw : World s) (h : DenseArray s l vals)
    (hs : vals.length < 2^32 - 1) :
    findPropertyP s l (.ofNat vals.length) = some none := by
  rw [findPropertyP_proto h (arrayPrefix_ownProperty_beyond (by omega) (Nat.le_refl _) hs) rfl rfl
    (h.proto_lt hw)]
  exact findPropertyP_arrayPrototype_index hw hs

/-- A key of a dense array that is neither an index nor `length` is looked up on
`Array.prototype`. -/
theorem DenseArray.findPropertyP_other (hw : World s) (h : DenseArray s l vals) {key : PropertyKey}
    (hkey : key.isArrayIndex? = none) (hlen : key ≠ .string lengthKey) :
    findPropertyP s l key = findPropertyP s s.intrinsics.arrayPrototype key :=
  findPropertyP_proto h (arrayPrefix_ownProperty_other (h.length_le hw) hkey hlen) rfl rfl
    (h.proto_lt hw)

/-- A method of `Array.prototype` that is neither an index nor `length`, read from a dense array. -/
theorem DenseArray.getPropP_method (hw : World s) (h : DenseArray s l vals) {key : PropertyKey}
    {name : String} (hkey : key.isArrayIndex? = none) (hlen : key ≠ .string lengthKey)
    (hm : ∀ o, s.obj? s.intrinsics.arrayPrototype = some o → HasBuiltinMethod s o key name) :
    ∃ f fo, getPropP s l key = some (.object f) ∧ s.obj? f = some fo ∧ fo.kind = .builtin name := by
  obtain ⟨ao, hao, _⟩ := hw.realm.arrayPrototype
  obtain ⟨f, w, e, c, fo, hp, hf, hk⟩ := hm ao hao
  refine ⟨f, fo, ?_, hf, hk⟩
  rw [getPropP, h.findPropertyP_other hw hkey hlen, findPropertyP_own hao hp]; rfl

end world

/-! ## Conversions -/

theorem rat_floor_natCast (n : Nat) : Rat.floor (n : Rat) = n := by
  rw [← Rat.intCast_natCast, Rat.floor_intCast]

section conversions

variable {s : State} {call : CallFn}

theorem run_toLength_ofNat {n : Nat} (h : n ≤ 2^53 - 1) :
    run (toLength call (.number (.ofNat n))) s = (.ok n, s) := by
  have hb : n ≤ 2^53 := by omega
  simp only [toLength, toNumber, Number.toIntegerOrInfinity_ofNat hb, Number.isNegative_ofNat hb,
    Number.isZero_ofNat hb, Number.isFinite_ofNat hb, Number.toRat?_ofNat hb, run_bind, run_pure]
  by_cases hn : n = 0
  · subst hn; rfl
  · simp [hn, rat_floor_natCast]
    omega

theorem run_lengthOfArrayLike {l : Loc} {vals : List Value} (h : DenseArray s l vals)
    (hs : vals.length ≤ 2^32 - 1) : run (lengthOfArrayLike call l) s = (.ok vals.length, s) := by
  simp [lengthOfArrayLike, run_bind, run_getProp h.getPropP_length,
    run_toLength_ofNat (show vals.length ≤ 2^53 - 1 by omega)]

theorem run_relativeIndex_ofNat {a len : Nat} (ha : a ≤ 2^53) :
    run (relativeIndex call (.number (.ofNat a)) len) s = (.ok (min a len), s) := by
  simp only [relativeIndex, integer, toNumber, Number.toIntegerOrInfinity_ofNat ha,
    Number.isZero_ofNat ha, Number.isFinite_ofNat ha, Number.toRat?_ofNat ha, run_bind, run_pure]
  by_cases h0 : a = 0
  · subst h0; simp
  · have h1 : max (-(len : Int)) (min (len : Int) (a : Int)) = ((min a len : Nat) : Int) := by omega
    simp [h0, rat_floor_natCast, h1]
    omega

end conversions

/-! ## `Array.prototype.push` -/

section push

variable {s : State} {l : Loc} {vals : List Value} {call : CallFn}

/-- `a.push(v)` on a dense array appends `v` and returns the new length. -/
theorem run_push (hw : World s) (h : DenseArray s l vals) {v : Value}
    (hs : vals.length < 2^32 - 1) :
    run (push call (.object l) [v]) s =
      (.ok (.number (.ofNat (vals.length + 1))),
        { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype (vals ++ [v])) }) := by
  have hl := h.lt
  have hown := arrayPrefix_ownProperty_beyond (p := s.intrinsics.arrayPrototype) (n := vals.length)
    (vals := vals) (by omega) (Nat.le_refl _) hs
  have hc := run_createDataProperty_next (call := call) (v := v) h hs
  have hmax : max vals.length (vals.length + 1) = vals.length + 1 := by omega
  rw [hmax] at hc
  have h1 : run (objSet call l (.ofNat vals.length) v (.object l)) s =
      (.ok true, { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype (vals ++ [v])) }) := by
    simp only [Array.set!_eq_setIfInBounds] at hc
    simp [objSet, setWithOwnDescriptor, run_bind, run_getObj h, run_findProperty (h.findPropertyP_end hw hs),
      run_getOwnProperty h (by rfl), hown, hc, denseArray]
  have h2 : run (objSet call l (.string lengthKey) (.number (.ofNat (vals.length + 1))) (.object l))
      { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype (vals ++ [v])) } =
      (.ok true, { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype (vals ++ [v])) }) := by
    have := run_objSet_length_same (call := call)
      (s := { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype (vals ++ [v])) })
      (l := l) (p := s.intrinsics.arrayPrototype) (n := vals.length + 1) (vals := vals ++ [v])
      (by simp [State.obj?, hl, denseArray]) (by omega)
    exact this
  simp only [Array.set!_eq_setIfInBounds] at h1 h2 ⊢
  simp [push, toObject, run_bind, run_lengthOfArrayLike (call := call) h (by omega),
    show ¬ (vals.length + 1 > 9007199254740991) by omega, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, putIndex, Builtins.Object.set, h1, setLength, h2, num, arg]

end push

/-! ## `Array.prototype.slice` -/

/-- A `for` loop over consecutive numbers whose body yields, moving through given states. -/
theorem run_forIn_range' (body : Nat → PUnit → M (ForInStep PUnit)) :
    ∀ (m a : Nat) (st : Nat → State),
      (∀ i, i < m → run (body (a + i) ⟨⟩) (st i) = (.ok (.yield ⟨⟩), st (i + 1))) →
      run (forIn (List.range' a m) ⟨⟩ body) (st 0) = (.ok ⟨⟩, st m) := by
  intro m
  induction m with
  | zero => intro a st _; rfl
  | succ m ih =>
    intro a st h
    rw [List.range'_succ, List.forIn_cons, run_bind, show a = a + 0 by rfl, h 0 (by omega)]
    exact ih (a + 1) (fun i => st (i + 1)) (fun i hi => by
      rw [show a + 1 + i = a + (i + 1) by omega]; exact h (i + 1) (by omega))

theorem push_setIfInBounds {α : Type} (a : Array α) (r r' : α) :
    (a.push r).setIfInBounds a.size r' = a.push r' := by
  apply Array.ext_getElem?
  intro j
  simp only [Array.getElem?_setIfInBounds, Array.getElem?_push, Array.size_push]
  by_cases hj : a.size = j
  · subst hj; simp
  · simp [hj, Ne.symm hj]

section slice

variable {s : State} {l : Loc} {vals : List Value}

/-- The `@@species` of the `constructor` of a dense array is the built-in `Array`. -/
theorem run_speciesCreate (hw : World s) (h : DenseArray s l vals) {count k : Nat}
    (hc : count ≤ 2^32 - 1) :
    run (speciesCreate (callFunction (k + 1)) l count) s = (.ok s.objs.size,
      { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype count []) }) := by
  obtain ⟨ao, hao, _, _, _, _, ⟨f, w, e, c, fo, hp, hf, hk, g, ge, gc, go, hgp, hg, hgk⟩, _⟩ :=
    hw.realm.arrayPrototype
  have hctor : getPropP s l (ofString "constructor") = some (.object f) := by
    rw [getPropP, h.findPropertyP_other hw (by decide) (by decide), findPropertyP_own hao hp]; rfl
  have hspecies : findPropertyP s f (.ofWellKnown .species) =
      some (some (.accessor (.object g) .undefined ge gc)) := findPropertyP_own hf hgp
  have hgetter : run (callFunction (k + 1) (.object g) (.object f) []) s = (.ok (.object f), s) := by
    simp [callFunction, run_bind, run_getObj hg, hgk]; rfl
  have hspec : run (getProp (callFunction (k + 1)) f (.ofWellKnown .species)) s = (.ok (.object f), s) := by
    simp [getProp, objGet, run_bind, run_findProperty hspecies, propertyValue, hgetter]
  simp [speciesCreate, isArrayValue, isArrayConstructor, isConstructorValue, run_bind,
    run_getObj h, denseArray, run_getProp (call := callFunction (k + 1)) hctor, hspec,
    run_getObj hf, hk, arrayCreate,
    arrayCreateWith, intrinsics, show ¬ count > 4294967295 by omega, run_allocObj, arrayPrefix]
  rfl

/-- `a.slice(start, stop)` on a dense array allocates a dense array with the elements from
`start` to `stop`, each clamped to the length; `stop` is the length when absent. -/
theorem run_slice (hw : World s) (h : DenseArray s l vals) {k : Nat} {args : List Value}
    {a stop : Nat} (ha : arg args 0 = .number (.ofNat a)) (ha' : a ≤ 2^53)
    (hstop : (arg args 1 = .undefined ∧ stop = vals.length) ∨
      ∃ b, arg args 1 = .number (.ofNat b) ∧ b ≤ 2^53 ∧ stop = min b vals.length) :
    run (slice (callFunction (k + 1)) (.object l) args) s = (.ok (.object s.objs.size),
      { s with objs := s.objs.push (denseArray s.intrinsics.arrayPrototype
          ((vals.drop (min a vals.length)).take (stop - min a vals.length))) }) := by
  have hn := h.length_le hw
  have hl := h.lt
  have hstop' : stop ≤ vals.length := by rcases hstop with ⟨_, rfl⟩ | ⟨b, _, _, rfl⟩ <;> omega
  generalize hstart : min a vals.length = start
  have hst : start ≤ vals.length := by omega
  generalize hcount : stop - start = count
  let part : Nat → List Value := fun i => (vals.drop start).take i
  have hpart_len : ∀ i, i ≤ count → (part i).length = i := by
    intro i hi; simp [part]; omega
  let st : Nat → State := fun i =>
    { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype count (part i)) }
  have hloop : ∀ i, i < count → run ((fun i (_ : PUnit.{1}) => do
      if ← hasIndex l (start + i) then createIndex (callFunction (k + 1)) s.objs.size i (← getIndex (callFunction (k + 1)) l (start + i))
      pure (ForInStep.yield PUnit.unit) : Nat → PUnit → M (ForInStep PUnit)) (0 + i) ⟨⟩) (st i) =
      (.ok (.yield ⟨⟩), st (i + 1)) := by
    intro i hi
    have hlt : start + i < vals.length := by omega
    have hd : DenseArray (st i) l vals := by
      simp only [DenseArray, st, State.obj?, Array.getElem?_push, Nat.ne_of_lt hl, ↓reduceIte]
      exact h
    have hget := hd.getPropP_index hn hlt
    have hfind : findPropertyP (st i) l (.ofNat (start + i)) = some (some (.data vals[start + i])) :=
      findPropertyP_own hd (arrayPrefix_ownProperty_index hn hlt)
    have hN : (st i).obj? s.objs.size = some (arrayPrefix s.intrinsics.arrayPrototype count (part i)) := by
      simp [st, State.obj?]
    have hc := run_createDataProperty_next (call := callFunction (k + 1)) (v := vals[start + i]) hN
      (by rw [hpart_len i (by omega)]; omega)
    rw [hpart_len i (by omega), show max count (i + 1) = count by omega] at hc
    have hpart : part i ++ [vals[start + i]] = part (i + 1) := by
      simp only [part]
      rw [List.take_add_one, List.getElem?_drop]
      simp [show start + i < vals.length from hlt]
    rw [hpart] at hc
    simp only [Nat.zero_add, run_bind, hasIndex, run_hasProperty hd (by simp [denseArray]) hfind, run_pure,
      Option.isSome_some, ↓reduceIte, getIndex, run_getProp hget, createIndex,
      createDataPropertyOrThrow, hc]
    simp [st, Array.set!_eq_setIfInBounds, push_setIfInBounds]
  have hsp : run (speciesCreate (callFunction (k + 1)) l count) s = (.ok s.objs.size, st 0) := by
    rw [run_speciesCreate hw h (by omega)]
    simp [st, part]
  have hend : run (objSet (callFunction (k + 1)) s.objs.size (.string lengthKey)
      (.number (.ofNat count)) (.object s.objs.size)) (st count) = (.ok true, st count) :=
    run_objSet_length_same (p := s.intrinsics.arrayPrototype) (vals := part count)
      (by simp [st, State.obj?]) (by omega)
  have hfinal : st count = { s with objs := s.objs.push (denseArray s.intrinsics.arrayPrototype
      ((vals.drop start).take count)) } := by
    simp only [st, denseArray, part]
    rw [show ((vals.drop start).take count).length = count by simp; omega]
  have hrun :
      run (do
        let a ← speciesCreate (callFunction (k + 1)) l count
        forIn [:count] PUnit.unit (fun i (_ : PUnit.{1}) => do
          if ← hasIndex l (start + i) then createIndex (callFunction (k + 1)) a i (← getIndex (callFunction (k + 1)) l (start + i))
          pure (ForInStep.yield PUnit.unit))
        setLength (callFunction (k + 1)) a count
        pure (Value.object a)) s = (.ok (.object s.objs.size), st count) := by
    rw [run_bind_ok hsp, Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rw [run_bind_ok (run_forIn_range' _ count 0 st hloop)]
    simp [setLength, Builtins.Object.set, run_bind, hend]
  rw [← hfinal]
  rcases hstop with ⟨h1, rfl⟩ | ⟨b, h1, hb, rfl⟩
  · simp only [slice, toObject, run_bind, run_pure, run_lengthOfArrayLike h hn, ha,
      run_relativeIndex_ofNat ha', hstart, h1]
    simpa [hcount] using hrun
  · simp only [slice, toObject, run_bind, run_pure, run_lengthOfArrayLike h hn, ha,
      run_relativeIndex_ofNat ha', hstart, h1]
    simp only [show (Value.number (Number.ofNat b) == Value.undefined) = false by rfl,
      Bool.false_eq_true, ↓reduceIte, run_bind, run_relativeIndex_ofNat hb, hcount]
    simpa [run_bind, run_map] using hrun

end slice

/-! ## `Math.floor` -/

theorem run_floor {s : State} {call : CallFn} {thisV : Value} {x : Number} {rest : List Value} :
    run (Builtins.Math.exactUnary "floor" call thisV (.number x :: rest)) s =
      (.ok (.number x.floor), s) := by
  simp [Builtins.Math.exactUnary, toNumber, arg]

end JS.Logic
