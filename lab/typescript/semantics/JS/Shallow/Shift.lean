import JS.Logic.Pop
import JS.Shallow.Heap

/-!
# `Array.prototype.shift`

On a nonempty dense array `shift` returns the first element and leaves the dense array of the
others: each element moves down one index in turn, then the last index is deleted and the length
shrinks.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)
open Builtins.Array Builtins.Object

variable {s : State} {l : Loc} {call : CallFn}

theorem run_set_index {vals : List Value} {i : Nat} {v : Value}
    (h : DenseArray s l vals) (hs : vals.length ≤ 2^32 - 1) (hi : i < vals.length) :
    run (Builtins.Object.set call l (.ofNat i) v) s =
      (.ok ⟨⟩, { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype (vals.set i v)) }) := by
  have hown := arrayPrefix_ownProperty_index (p := s.intrinsics.arrayPrototype) (n := vals.length) hs hi
  have hf := findPropertyP_own h hown
  have hi' : i < 2^32 - 1 := by omega
  have hlk : (arrayPrefix s.intrinsics.arrayPrototype vals.length vals).props.lookup (PropertyKey.ofNat i) =
      some (Property.data vals[i]) := by
    simp only [arrayPrefix, denseProps_lookup (show 0 + vals.length ≤ 2^32 - 1 by omega),
      PropertyKey.isArrayIndex?_ofNat hi']
    simp [hi]
  have hset := denseProps_set 0 vals i v hi (by omega)
  simp only [Nat.zero_add] at hset
  simp only [Builtins.Object.set, run_bind, run_objSet_nonNamespace h (by simp [denseArray]), run_findProperty hf,
    setWithOwnDescriptor, Option.getD_some]
  simp [getOwnProperty?, run_bind, run_getObj h, denseArray, hown, defineOwnProperty,
    PropertyKey.ofNat_ne_lengthKey hi', PropertyKey.isArrayIndex?_ofNat hi', defineInProps, hlk,
    validateAndApply, Descriptor.isAccessor, setObj, run_map, Property.configurable, Id.run,
    show ¬ vals.length ≤ i by omega]
  simp only [arrayPrefix] at hset ⊢
  rw [← hset]

/-- The array after `j` steps of `shift`'s loop: the first `j` elements moved down one index. -/
def shiftStep (v : Value) (rest : List Value) (j : Nat) : List Value :=
  rest.take j ++ (v :: rest).drop j

theorem shiftStep_length (v : Value) (rest : List Value) {j : Nat} (hj : j ≤ rest.length) :
    (shiftStep v rest j).length = rest.length + 1 := by
  simp [shiftStep]; omega

theorem shiftStep_getElem (v : Value) (rest : List Value) {j : Nat} (hj : j < rest.length) :
    (shiftStep v rest j)[j + 1]'(by rw [shiftStep_length v rest (by omega)]; omega) = rest[j] := by
  simp only [shiftStep]
  rw [List.getElem_append_right (by simp; omega)]
  simp [show j + 1 - min j rest.length = 1 by omega]

theorem shiftStep_succ (v : Value) (rest : List Value) {j : Nat} (hj : j < rest.length) :
    (shiftStep v rest j).set j rest[j] = shiftStep v rest (j + 1) := by
  apply List.ext_getElem
  · simp [shiftStep]; omega
  · intro k hk hk'
    simp only [List.getElem_set]
    simp only [shiftStep, List.length_set, List.length_append, List.length_take, List.length_drop,
      List.length_cons] at hk hk'
    split
    · rename_i hkj; subst hkj
      simp only [shiftStep]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    · rename_i hkj
      simp only [shiftStep]
      by_cases hlt : k < j
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_take, List.getElem_drop]
        congr 1; omega

theorem shiftStep_full (v : Value) (rest : List Value) : ∃ w, shiftStep v rest rest.length = rest ++ [w] := by
  have hlen : ((v :: rest).drop rest.length).length = 1 := by simp
  obtain ⟨w, hw⟩ : ∃ w, (v :: rest).drop rest.length = [w] := List.length_eq_one_iff.1 hlen
  exact ⟨w, by simp only [shiftStep, List.take_length, hw]⟩

/-- `a.shift()` on a nonempty dense array returns the first element and leaves the dense array of
the others. -/
theorem run_shift {v : Value} {rest : List Value} (h : DenseArray s l (v :: rest))
    (hs : rest.length < 2^32 - 1) :
    run (shift call (.object l) []) s =
      (.ok v, { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype rest) }) := by
  have hl := h.lt
  have hlen : (v :: rest).length ≤ 2^32 - 1 := by simp; omega
  let st : Nat → State := fun j =>
    { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype (shiftStep v rest j)) }
  have hd : ∀ j, j ≤ rest.length → DenseArray (st j) l (shiftStep v rest j) := by
    intro j hj
    simp [st, DenseArray, State.obj?, hl]
  have hst0 : st 0 = s := by
    have : s.objs.set! l (denseArray s.intrinsics.arrayPrototype (shiftStep v rest 0)) = s.objs := by
      simp only [shiftStep, List.take_zero, List.drop_zero, List.nil_append]
      exact setIfInBounds_self h
    simp only [st, this]
  have hloop : run (forIn (List.range' 1 rest.length) PUnit.unit fun k (_ : PUnit) => do
      let b ← hasIndex l k
      if b = true then do
          let x ← getProp call l (PropertyKey.ofNat k)
          (fun _ => ForInStep.yield PUnit.unit) <$> putIndex call l (k - 1) x
        else (fun _ => ForInStep.yield PUnit.unit) <$> deleteIndex l (k - 1)) (st 0) =
      (.ok ⟨⟩, st rest.length) := by
    refine run_forIn_range' _ rest.length 1 st fun j hj => ?_
    have hdj := hd j (by omega)
    have hlj := shiftStep_length v rest (j := j) (by omega)
    have hown := arrayPrefix_ownProperty_index (p := s.intrinsics.arrayPrototype)
      (n := (shiftStep v rest j).length) (by rw [hlj]; omega) (i := j + 1) (by rw [hlj]; omega)
    have hf := findPropertyP_own hdj hown
    have hget := hdj.getPropP_index (by rw [hlj]; omega) (i := j + 1) (by rw [hlj]; omega)
    rw [shiftStep_getElem v rest hj] at hget
    have hput := run_set_index (call := call) (v := rest[j]) hdj (by rw [hlj]; omega) (i := j) (by rw [hlj]; omega)
    rw [shiftStep_succ v rest hj] at hput
    have hput' : run (Builtins.Object.set call l (.ofNat j) rest[j]) (st j) = (.ok ⟨⟩, st (j + 1)) := by
      rw [hput]; simp [st, Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]
    simp [run_bind, hasIndex, run_hasProperty hdj (by simp [denseArray]) hf, run_getProp hget,
      putIndex, show 1 + j = j + 1 by omega, hput', run_map]
  obtain ⟨w, hw⟩ := shiftStep_full v rest
  have hdw : DenseArray (st rest.length) l (rest ++ [w]) := by rw [← hw]; exact hd _ (Nat.le_refl _)
  have hdel := run_deleteIndex_last (vals := rest) (v := w) (p := s.intrinsics.arrayPrototype)
    (n := (rest ++ [w]).length) hdw hs
  have hlen' := run_lengthOfArrayLike (call := call) h hlen
  simp only [List.length_cons] at hlen'
  have hget0 := h.getPropP_index hlen (i := 0) (by simp)
  simp only [List.getElem_cons_zero] at hget0
  rw [hst0] at hloop
  simp only [Array.set!_eq_setIfInBounds] at hdel
  simp [shift, toObject, run_bind, hlen', getIndex, run_getProp hget0, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size]
  rw [hloop]
  simp only [hdel]
  have hset' := run_objSet_length_shrink (call := call) (l := l) (p := s.intrinsics.arrayPrototype)
    (n := rest.length + 1) (m := rest.length) (vals := rest)
    (s := { s with objs := s.objs.setIfInBounds l (arrayPrefix s.intrinsics.arrayPrototype (rest.length + 1) rest) })
    (by simp [State.obj?, hl]) (Nat.le_refl _) (by simp) (by omega)
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds] at hset'
  simp [setLength, Builtins.Object.set, run_bind, st, denseArray, Array.set!_eq_setIfInBounds,
    Array.setIfInBounds_setIfInBounds, hset']

/-- `a.shift()` on an empty dense array returns `undefined` and changes nothing. -/
theorem run_shift_nil (h : DenseArray s l []) : run (shift call (.object l) []) s = (.ok .undefined, s) := by
  have hlen := run_lengthOfArrayLike (call := call) h (by simp)
  simp [shift, toObject, run_bind, hlen, setLength, Builtins.Object.set,
    run_objSet_length_same (n := 0) (vals := []) h (by decide)]

/-- `a.pop()` on an empty dense array returns `undefined` and changes nothing. -/
theorem run_pop_nil (h : DenseArray s l []) : run (pop call (.object l) []) s = (.ok .undefined, s) := by
  have hlen := run_lengthOfArrayLike (call := call) h (by simp)
  simp [pop, toObject, run_bind, hlen, setLength, Builtins.Object.set,
    run_objSet_length_same (n := 0) (vals := []) h (by decide)]

end JS.Shallow
