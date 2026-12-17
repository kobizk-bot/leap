import JS.Logic

/-!
# Array element writes

`[[Set]]` of an element inside a dense array replaces that element: the property is a writable,
configurable data property, so the definition keeps its attributes and the array its length.
-/

namespace JS.Shallow

open JS.Logic


theorem denseProps_keys_ge (j : Nat) (vals : List Value) (hn : j + vals.length ≤ 2^32 - 1) :
    ∀ kp ∈ denseProps j vals, ∃ m, j ≤ m ∧ m < j + vals.length ∧ kp.1 = PropertyKey.ofNat m := by
  induction vals generalizing j with
  | nil => simp [denseProps]
  | cons w ws ih =>
    intro kp hkp
    simp only [denseProps, List.mem_cons] at hkp
    rcases hkp with rfl | hkp
    · exact ⟨j, Nat.le_refl _, by simp, rfl⟩
    · obtain ⟨m, h1, h2, h3⟩ := ih (j + 1) (by simp at hn; omega) kp hkp
      exact ⟨m, by omega, by simp; omega, h3⟩

theorem ofNat_inj' {a b : Nat} (ha : a < 2^32 - 1) (hb : b < 2^32 - 1) (h : PropertyKey.ofNat a = PropertyKey.ofNat b) : a = b := by
  have h1 := PropertyKey.isArrayIndex?_ofNat ha
  have h2 := PropertyKey.isArrayIndex?_ofNat hb
  rw [h] at h1; rw [h1] at h2; exact Option.some.inj h2

theorem denseProps_set (j : Nat) (vals : List Value) (i : Nat) (v : Value) (hi : i < vals.length)
    (hn : j + vals.length ≤ 2^32 - 1) :
    (denseProps j vals).map (fun (kp : PropertyKey × Property) =>
        if kp.1 = PropertyKey.ofNat (j + i) then (kp.1, Property.data v) else (kp.1, kp.2)) =
      denseProps j (vals.set i v) := by
  induction vals generalizing i j with
  | nil => simp at hi
  | cons w ws ih =>
    simp only [List.length_cons] at hn hi
    cases i with
    | zero =>
      simp only [denseProps, List.map_cons, Nat.add_zero, ↓reduceIte, List.set_cons_zero, List.cons.injEq, true_and]
      have : ∀ kp ∈ denseProps (j + 1) ws, kp.1 ≠ PropertyKey.ofNat j := by
        intro kp hkp he
        obtain ⟨m, h1, h2, h3⟩ := denseProps_keys_ge (j + 1) ws (by omega) kp hkp
        rw [h3] at he
        have := ofNat_inj' (by omega) (by omega) he
        omega
      conv => rhs; rw [← List.map_id (denseProps (j + 1) ws)]
      exact List.map_congr_left fun kp hkp => by simp [this kp hkp]
    | succ i =>
      simp only [denseProps, List.map_cons, List.set_cons_succ]
      have hne : PropertyKey.ofNat j ≠ PropertyKey.ofNat (j + (i + 1)) := by
        intro he; have := ofNat_inj' (by omega) (by omega) he; omega
      simp only [hne, ↓reduceIte, List.cons.injEq, true_and]
      have := ih (j + 1) i (by omega) (by omega)
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      exact this

theorem run_putV_index {s : State} {call : CallFn} {l : Loc} {vals : List Value} {i : Nat} {v : Value}
    (h : DenseArray s l vals) (hs : vals.length ≤ 2^32 - 1) (hi : i < vals.length) :
    run (putV call (.object l) (.ofNat i) v (.object l)) s =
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
  simp only [putV, run_bind, run_objSet_nonNamespace h (by simp [denseArray]), run_findProperty hf,
    setWithOwnDescriptor, Option.getD_some]
  simp [getOwnProperty?, run_bind, run_getObj h, denseArray, hown, defineOwnProperty,
    PropertyKey.ofNat_ne_lengthKey hi', PropertyKey.isArrayIndex?_ofNat hi', defineInProps, hlk,
    validateAndApply, Descriptor.isAccessor, setObj, run_map, Property.configurable, Id.run,
    show ¬ vals.length ≤ i by omega]
  simp only [arrayPrefix] at hset ⊢
  rw [← hset]

end JS.Shallow
