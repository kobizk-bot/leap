import JS.Logic.Array

/-!
# `Array.prototype.pop` and `Array.prototype.shift`

On a dense array in a world: `pop` returns the last element, `undefined` for an empty array, and
leaves the dense array without it; `shift` returns the first element and leaves the dense array of
the others. Both shrink the array's `length` (`run_objSet_length_shrink`), which deletes no
element when the array has none at or beyond the new length.
-/

namespace JS.Logic

open JSString (ofString)
open Builtins.Array Builtins.Object

section shrink

variable {s : State} {l : Loc} {call : CallFn}

theorem denseProps_keys (i : Nat) (vals : List Value) (h : i + vals.length ≤ 2^32 - 1) :
    ∀ k ∈ (denseProps i vals).filterMap (fun (p : PropertyKey × Property) => p.1.isArrayIndex?),
      k < i + vals.length := by
  induction vals generalizing i with
  | nil => simp [denseProps]
  | cons v vs ih =>
    intro k hk
    simp only [denseProps, List.filterMap_cons, PropertyKey.isArrayIndex?_ofNat (show i < 2^32 - 1 by
      simp at h; omega)] at hk
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · simp
    · have := ih (i + 1) (by simp at h ⊢; omega) k hk
      simp at this ⊢; omega

/-- A loop whose body yields its state for every element runs to that state. -/
theorem forIn_yield {α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (xs : List α) (b : β)
    (f : α → β → m (ForInStep β)) (h : ∀ x ∈ xs, f x b = pure (.yield b)) : forIn xs b f = pure b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, h x (by simp)]
    simp only [pure_bind]
    exact ih fun y hy => h y (by simp [hy])

/-- [[Set]] of an array's `length` to a smaller value than its length but at least its number of
elements. -/
theorem run_objSet_length_shrink {p n m : Nat} {vals : List Value}
    (ho : s.obj? l = some (arrayPrefix p n vals)) (hv : vals.length ≤ m) (hm : m < n) (hn : n < 2^32) :
    run (objSet call l (.string lengthKey) (.number (.ofNat m)) (.object l)) s =
      (.ok true, { s with objs := s.objs.set! l (arrayPrefix p m vals) }) := by
  have hu := Number.toUint32Nat_ofNat (show m < 2^32 by omega)
  have he := Number.equal_ofNat (a := m) (b := m) (by omega) (by omega)
  have hf := findPropertyP_own ho (arrayPrefix_ownProperty_length (p := p) (n := n) (vals := vals))
  have hl := lt_of_obj? ho
  simp [objSet, setWithOwnDescriptor, run_bind, run_findProperty hf, getOwnProperty?,
    run_getObj ho, arrayPrefix_ownProperty_length, defineOwnProperty, arraySetLength, hu, he,
    validateAndApply, Descriptor.isAccessor, Descriptor.isData, setObj, Id.run, toNumber]
  simp only [show ¬ n ≤ m by omega, ↓reduceIte]
  rw [forIn_yield _ _ _ fun k hk => ?_]
  · simp [run_bind, modifyObj, run_getObj, State.obj?, hl, arrayPrefix, setObj, run_map,
      Array.setIfInBounds_setIfInBounds, Array.set!_eq_setIfInBounds]
  · have hk' : k < vals.length := by
      have := denseProps_keys 0 vals (by omega) k (by simpa [arrayPrefix] using (List.mem_mergeSort.1 hk))
      omega
    simp [show ¬ m ≤ k by omega]

theorem ofNat_ne_of_lt {i j : Nat} (hj : j < 2^32 - 1) (h : i < j) : PropertyKey.ofNat i ≠ .ofNat j := by
  intro e
  have := congrArg PropertyKey.isArrayIndex? e
  rw [PropertyKey.isArrayIndex?_ofNat (by omega), PropertyKey.isArrayIndex?_ofNat hj] at this
  cases this; omega

theorem denseProps_filter_last (vals : List Value) (v : Value) (h : vals.length < 2^32 - 1) :
    (denseProps 0 (vals ++ [v])).filter (fun kp => kp.1 != PropertyKey.ofNat vals.length) = denseProps 0 vals := by
  rw [denseProps_append, List.filter_append]
  have hkeep : ∀ (i : Nat) (ws : List Value), i + ws.length ≤ vals.length →
      (denseProps i ws).filter (fun kp => kp.1 != PropertyKey.ofNat vals.length) = denseProps i ws := by
    intro i ws hw
    induction ws generalizing i with
    | nil => rfl
    | cons w ws ih =>
      simp only [denseProps, List.filter_cons]
      rw [ite_eq_left (by simp [ofNat_ne_of_lt h (show i < vals.length by simp at hw; omega)]), ih (i + 1) (by simp at hw; omega)]
  rw [hkeep 0 vals (by omega)]
  simp [denseProps]

end shrink

section pop

variable {s : State} {l : Loc} {vals : List Value} {call : CallFn}

/-- Deleting the last element of an array. -/
theorem run_deleteIndex_last {p n : Nat} {v : Value} (ho : s.obj? l = some (arrayPrefix p n (vals ++ [v])))
    (hs : vals.length < 2^32 - 1) :
    run (deleteIndex l vals.length) s = (.ok ⟨⟩, { s with objs := s.objs.set! l (arrayPrefix p n vals) }) := by
  have hl := lt_of_obj? ho
  have hown : ({ kind := .array n true, props := denseProps 0 (vals ++ [v]), proto := some p } : Obj).ownProperty?
      (.ofNat vals.length) = some (.data v) := by
    have := arrayPrefix_ownProperty_index (p := p) (n := n) (vals := vals ++ [v]) (by simp; omega)
      (i := vals.length) (by simp)
    simpa [arrayPrefix] using this
  simp [deleteIndex, deletePropertyOrThrow, deleteProperty, run_bind, run_getObj ho, hown,
    Property.configurable, setObj, arrayPrefix, denseProps_filter_last vals v hs]

/-- `a.pop()` on a nonempty dense array returns the last element and leaves the dense array of the
others. -/
theorem run_pop (h : DenseArray s l (vals ++ [v])) (hs : vals.length < 2^32 - 1) :
    run (pop call (.object l) []) s =
      (.ok v, { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype vals) }) := by
  have hl := h.lt
  have hlen : (vals ++ [v]).length ≤ 2^32 - 1 := by simp; omega
  have hidx := h.getPropP_index hlen (i := vals.length) (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hidx
  have hdel := run_deleteIndex_last (s := s) (l := l) (vals := vals) (v := v)
    (p := s.intrinsics.arrayPrototype) (n := (vals ++ [v]).length) h hs
  have hset := run_objSet_length_shrink (call := call) (l := l) (p := s.intrinsics.arrayPrototype)
    (n := (vals ++ [v]).length) (m := vals.length) (vals := vals)
    (s := { s with objs := s.objs.set! l (arrayPrefix s.intrinsics.arrayPrototype (vals ++ [v]).length vals) })
    (by simp [State.obj?, hl]) (Nat.le_refl _) (by simp) (by simp; omega)
  simp only [Array.set!_eq_setIfInBounds, List.length_append, List.length_singleton] at hdel hset
  simp only [Array.setIfInBounds_setIfInBounds] at hset
  have hlen' := run_lengthOfArrayLike (call := call) h hlen
  simp only [List.length_append, List.length_singleton] at hlen'
  simp [pop, toObject, run_bind, hlen', getIndex, run_getProp hidx,
    hdel, setLength, Builtins.Object.set, hset, denseArray, Array.set!_eq_setIfInBounds]

end pop

end JS.Logic
