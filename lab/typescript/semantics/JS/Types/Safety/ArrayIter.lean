import JS.Types.Safety.Write
import JS.Types.Safety.Index
import JS.Logic.Iterator

/-!
# Iterating typed arrays

The iterator of a value of an array type is the built-in array iterator over the array; each step
reads the array's current length and element, and touches only the iterator and the new iterator
result object. Closing the iterator does nothing: no prototype on its chain has `return`.
These hold at every fuel.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

section iter

variable {W : StoreTy} {s : State}

theorem ArrayView.symbol_none {l : Loc} {t : Ty} (h : ArrayView W s l t) {o : Obj} (ho : s.obj? l = some o)
    (sym : SymbolId) : o.ownProperty? (.symbol sym) = none := by
  obtain ⟨o', len, w, ho', hk, _, _, _, _, hr⟩ := h.obj
  rw [ho] at ho'
  cases ho'
  simp only [Obj.ownProperty?, hk]
  split
  · rename_i h; cases h
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  obtain ⟨⟨i, hki⟩, _⟩ := hr p.1 p.2 hp
  simp only [bne_iff_ne, ne_eq]
  intro he
  rw [← he, PropertyKey.ofNat] at hki
  cases hki

/-- The `next` method of the array iterator prototype. -/
theorem LibraryOK.next (hl : LibraryOK W s) :
    ∃ ao nf w e c fo, s.obj? s.intrinsics.arrayIteratorPrototype = some ao ∧
      ao.ownProperty? (.ofString "next") = some (.data (.object nf) w e c) ∧
      s.obj? nf = some fo ∧ fo.kind = .builtin "%ArrayIteratorPrototype%.next" :=
  by
    obtain ⟨ao, w, e, c, nf, fo, hao, hp, _, hfo, hk, _⟩ := hl.arrayNext
    exact ⟨ao, nf, w, e, c, fo, hao, hp, hfo, hk⟩

/-- GetIterator of a value of an array type: a new array iterator at its start. -/
theorem run_getIterator_array (hs : StoreOK W s) (hl : LibraryOK W s) {l : Loc} {t : Ty}
    (hv : ArrayView W s l t) (k : Nat) :
    ∃ nf, run (getIterator (callFunction (k + 1)) (.object l)) s =
      (.ok ⟨s.objs.size, .object nf⟩,
        { s with objs := s.objs.push (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l 0) }) ∧
      ∃ ao w e c fo, s.obj? s.intrinsics.arrayIteratorPrototype = some ao ∧
        ao.ownProperty? (.ofString "next") = some (.data (.object nf) w e c) ∧
        s.obj? nf = some fo ∧ fo.kind = .builtin "%ArrayIteratorPrototype%.next" := by
  obtain ⟨o, len, w, ho, hk, hlen, _, hp, hu, _⟩ := hv.obj
  obtain ⟨ap, wv, ev, cv, vf, vfo, hap, hvp, hvu, hvfo, hvk, _⟩ := hl.arrayValues
  obtain ⟨ao, nf, wn, en, cn, fo, hao, hnp, hfo, hfk⟩ := hl.next
  have hapl : s.intrinsics.arrayPrototype < l := (hs.cells.objs l o ho).proto _ hp
  have hown : o.ownProperty? (.ofWellKnown .iterator) = none := hv.symbol_none ho _
  have hfind : Logic.getPropP s l (.ofWellKnown .iterator) = some (.object vf) := by
    unfold Logic.getPropP
    rw [Logic.findPropertyP_proto ho hown (by simp [hu]) hp hapl, Logic.findPropertyP_own hap hvp]
    rfl
  have haipl : s.intrinsics.arrayIteratorPrototype < s.objs.size := Logic.lt_of_obj? hao
  let it := Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l 0
  generalize hσ' : ({ s with objs := s.objs.push it } : State) = σ'
  have hit : σ'.obj? s.objs.size = some (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l 0) := by
    simp [← hσ', it]
  have hao' : σ'.obj? s.intrinsics.arrayIteratorPrototype = some ao := by
    simp [← hσ', Nat.ne_of_lt haipl, hao]
  have hnext : Logic.getPropP σ' s.objs.size (ofString "next") = some (.object nf) := by
    unfold Logic.getPropP
    rw [Logic.findPropertyP_proto hit rfl rfl rfl haipl, show PropertyKey.string (ofString "next") =
      PropertyKey.ofString "next" from rfl, Logic.findPropertyP_own hao' hnp]
    rfl
  have halloc : run (Builtins.Iterator.createIteratorFromClosure .arrayIterator s.intrinsics.arrayIteratorPrototype
      (.array l .value 0)) s = (.ok (.object s.objs.size), σ') := by
    rw [← hσ']; simp [Builtins.Iterator.createIteratorFromClosure, Logic.run_allocObj, Logic.run_map]; rfl
  refine ⟨nf, ?_, ao, wn, en, cn, fo, hao, hnp, hfo, hfk⟩
  simp [getIterator, run_bind, Logic.run_getMethod_builtin hfind hvfo hvk, getIteratorFromMethod, callValue,
    Logic.run_isCallable_builtin hvfo hvk, Logic.run_callFunction_builtin hvfo hvk Logic.findBuiltin_values,
    Builtins.Array.iterator, Builtins.Object.toObject, JS.intrinsics, halloc, getIteratorDirect,
    Logic.run_getProp hnext, Logic.run_map]

/-- The step of the iterator `it` over the array `l` at index `i`: the element and the iterator
advanced while `i` is below the length, and otherwise no value and the iterator completed. -/
theorem run_iterStep_array {it l nf : Loc} {t : Ty} {i len : Nat} {w : Bool} {o fo : Obj}
    (hcells : Logic.CellsWF s)
    (hit : s.obj? it = some (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l i))
    (hv : ArrayView W s l t) (ho : s.obj? l = some o) (hk : o.kind = .array len w) (hne : l ≠ it)
    (hfo : s.obj? nf = some fo) (hfk : fo.kind = .builtin "%ArrayIteratorPrototype%.next") (k : Nat) :
    (∃ v, i < len ∧ run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s =
        (.ok (some v), Logic.stepped s it (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l (i + 1))
          (Logic.iterResult s.intrinsics.objectPrototype v false)) ∧ v.Valid s ∧ ValueHasType W v t ∧
        o.props.lookup (.ofNat i) = some (.data v true true true) ∧
        run (iteratorStep (callFunction (k + 1)) ⟨it, .object nf⟩) s =
          (.ok (some s.objs.size), Logic.stepped s it (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l (i + 1))
            (Logic.iterResult s.intrinsics.objectPrototype v false))) ∨
    (len ≤ i ∧ run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s =
        (.ok none, Logic.stepped s it (Logic.completedIterator s.intrinsics.arrayIteratorPrototype)
          (Logic.iterResult s.intrinsics.objectPrototype .undefined true)) ∧
      run (iteratorStep (callFunction (k + 1)) ⟨it, .object nf⟩) s =
        (.ok none, Logic.stepped s it (Logic.completedIterator s.intrinsics.arrayIteratorPrototype)
          (Logic.iterResult s.intrinsics.objectPrototype .undefined true))) := by
  obtain ⟨o', len', w', ho', hk', hlen, hel, _, _, hr⟩ := hv.obj
  rw [ho] at ho'
  cases ho'
  rw [hk] at hk'
  cases hk'
  have hitl := Logic.lt_of_obj? hit
  let aip := s.intrinsics.arrayIteratorPrototype
  let s₁ : State := { s with objs := s.objs.setIfInBounds it (Logic.executingIterator aip) }
  have ho₁ : s₁.obj? l = some o := by simp [s₁, State.obj?, Ne.symm hne] at ho ⊢; exact ho
  have hlenP : Logic.getPropP s₁ l (.string lengthKey) = some (.number (.ofNat len)) := by
    unfold Logic.getPropP
    rw [Logic.findPropertyP_own ho₁ (p := .data (.number (.ofNat len)) w false false)
      (by simp [Obj.ownProperty?, hk])]
    rfl
  have hlenR : ∀ call, run (Builtins.Object.lengthOfArrayLike call l) s₁ = (.ok len, s₁) := by
    intro call
    simp [Builtins.Object.lengthOfArrayLike, run_bind, Logic.run_getProp hlenP,
      Logic.run_toLength_ofNat (show len ≤ 2^53 - 1 by omega)]
  have hdv : (PropertyKey.string (ofString "done") == PropertyKey.string (ofString "value")) = false := by
    decide
  have finish : ∀ (res : Option (Value × IteratorClosure)) (σ' : State) (v : Value) (done : Bool),
      run (Builtins.Iterator.resumeClosure (callFunction k) (.array l .value i)) s₁ = (.ok res, s₁) →
      σ' = (match res with
        | some (v, next) => Logic.stepped s it { kind := .generator .arrayIterator (.suspended next), proto := some aip }
            (Logic.iterResult s.intrinsics.objectPrototype v false)
        | none => Logic.stepped s it { kind := .generator .arrayIterator .completed, proto := some aip }
            (Logic.iterResult s.intrinsics.objectPrototype .undefined true)) →
      σ'.obj? s.objs.size = some (Logic.iterResult s.intrinsics.objectPrototype v done) →
      run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s =
        (.ok (if done then none else some v), σ') ∧
      run (iteratorStep (callFunction (k + 1)) ⟨it, .object nf⟩) s =
        (.ok (if done then none else some s.objs.size), σ') := by
    intro res σ' v done hres hσ' hro
    have hc : run (Builtins.Iterator.generatorResume (callFunction k) (.object it) .arrayIterator) s =
        (.ok (.object s.objs.size), σ') := by
      rw [Logic.Iterating.run_generatorResume hit hres, hσ']
      rcases res with _ | ⟨_, _⟩ <;> rfl
    have hdone : Logic.getPropP σ' s.objs.size (ofString "done") = some (.bool done) := by
      unfold Logic.getPropP
      rw [Logic.findPropertyP_own hro (p := .data (.bool done))
        (by simp [Logic.iterResult, Obj.ownProperty?, PropertyKey.ofString, List.lookup_cons, hdv])]
      rfl
    have hvalue : Logic.getPropP σ' s.objs.size (ofString "value") = some v := by
      unfold Logic.getPropP
      rw [Logic.findPropertyP_own hro (p := .data v)
        (by simp [Logic.iterResult, Obj.ownProperty?, PropertyKey.ofString])]
      rfl
    cases done <;>
      simp [iteratorStepValue, iteratorStep, callValue, run_bind, Logic.run_isCallable_builtin hfo hfk,
        Logic.run_callFunction_builtin hfo hfk Logic.findBuiltin_next, hc, Logic.run_getProp hdone,
        Logic.run_getProp hvalue, toBoolean, Logic.run_map]
  by_cases hi : i < len
  · obtain ⟨v, hlv, hvt⟩ := hel i hi
    have hvP : Logic.getPropP s₁ l (.ofNat i) = some v := by
      have hne' : PropertyKey.ofNat i ≠ .string lengthKey := by
        intro h
        have := Logic.PropertyKey.isArrayIndex?_ofNat (i := i) (by omega)
        rw [h] at this
        have hl' : (PropertyKey.string lengthKey).isArrayIndex? = none := by decide
        rw [hl'] at this; cases this
      unfold Logic.getPropP
      rw [Logic.findPropertyP_own ho₁ (p := .data v true true true) (by simp [Obj.ownProperty?, hk, hne', hlv])]
      rfl
    have hres : run (Builtins.Iterator.resumeClosure (callFunction k) (.array l .value i)) s₁ =
        (.ok (some (v, .array l .value (i + 1))), s₁) := by
      simp [Builtins.Iterator.resumeClosure, run_bind, hlenR, show ¬ len ≤ i by omega, Logic.run_getProp hvP, Logic.run_map]
    have hfin := finish _ _ v false hres rfl (by simp [Logic.Iterating.obj?_stepped hitl])
    refine .inl ⟨v, hi, ?_, ?_, hvt, hlv, ?_⟩
    · simpa [Logic.arrayIterator, aip] using hfin.1
    · have := hcells.objs l o ho
      exact this.props (.ofNat i, .data v true true true) (lookup_mem_beq hlv)
    · simpa [Logic.arrayIterator, aip] using hfin.2
  · have hres : run (Builtins.Iterator.resumeClosure (callFunction k) (.array l .value i)) s₁ = (.ok none, s₁) := by
      simp [Builtins.Iterator.resumeClosure, run_bind, hlenR, show len ≤ i by omega]
    have hfin := finish _ _ .undefined true hres rfl (by simp [Logic.Iterating.obj?_stepped hitl])
    exact .inr ⟨by omega, by simpa [Logic.completedIterator, aip] using hfin.1,
      by simpa [Logic.completedIterator, aip] using hfin.2⟩

/-- IteratorClose of an array iterator: no prototype on its chain has `return`. -/
theorem run_iteratorClose_array (hcells : Logic.CellsWF s) (hl : LibraryOK W s) {it : Loc} {g : GeneratorState}
    (hit : s.obj? it = some { kind := .generator .arrayIterator g, proto := some s.intrinsics.arrayIteratorPrototype })
    (nm : Value) (k : Nat) : run (iteratorClose (callFunction k) ⟨it, nm⟩) s = (.ok ⟨⟩, s) := by
  obtain ⟨ao, hao, haop, haor⟩ := hl.arrayIterProto
  obtain ⟨io, hio, hiop, hior⟩ := hl.iterProto
  obtain ⟨oo, hoo, hoop, _⟩ := hl.objectProto
  obtain ⟨oo', hoo', hres⟩ := hl.reserved
  rw [hoo] at hoo'
  cases hoo'
  have hret := hres "return" (by decide)
  have hf : Logic.findPropertyP s it (PropertyKey.ofString "return") = some none := by
    rw [Logic.findPropertyP_proto hit rfl rfl rfl ((hcells.objs it _ hit).proto _ rfl),
      Logic.findPropertyP_proto hao haor.1 haor.2 haop ((hcells.objs _ ao hao).proto _ haop),
      Logic.findPropertyP_proto hio hior.1 hior.2 hiop ((hcells.objs _ io hio).proto _ hiop)]
    exact Logic.findPropertyP_end hoo hret.1 hret.2 hoop
  have hf' : Logic.findPropertyP s it (.string (ofString "return")) = some none := hf
  simp [iteratorClose, getMethod, getV, getPropOf, objGet, run_bind, Logic.run_findProperty hf',
    propertyValue]

/-- A state that differs from `s` only in the iterator object `it` and in new objects, none of
them a closure. -/
structure IterOnly (s s' : State) (it : Loc) : Prop where
  envs : s'.envs = s.envs
  intrinsics : s'.intrinsics = s.intrinsics
  globalEnv : s'.globalEnv = s.globalEnv
  size : s.objs.size ≤ s'.objs.size
  objs : ∀ l, l < s.objs.size → l ≠ it → s'.obj? l = s.obj? l
  closures : ClosuresFrom s s'
  modules : s'.modules = s.modules

theorem IterOnly.refl (s : State) (it : Loc) : IterOnly s s it :=
  ⟨rfl, rfl, rfl, Nat.le_refl _, fun _ _ _ => rfl, fun _ o _ h hk => ⟨o, h, hk⟩, rfl⟩

theorem IterOnly.trans {s₁ s₂ s₃ : State} {it : Loc} (h₁ : IterOnly s₁ s₂ it) (h₂ : IterOnly s₂ s₃ it) :
    IterOnly s₁ s₃ it :=
  ⟨h₂.envs.trans h₁.envs, h₂.intrinsics.trans h₁.intrinsics, h₂.globalEnv.trans h₁.globalEnv,
    Nat.le_trans h₁.size h₂.size, fun l hl hne => (h₂.objs l (Nat.lt_of_lt_of_le hl h₁.size) hne).trans (h₁.objs l hl hne),
    fun l o c h hk => by
      obtain ⟨o', h', hk'⟩ := h₂.closures l o c h hk
      exact h₁.closures l o' c h' hk', h₂.modules.trans h₁.modules⟩

theorem IterOnly.stepped {it : Loc} {o res : Obj} (hit : it < s.objs.size) (ho : ∀ c, o.kind ≠ .closure c)
    (hres : ∀ c, res.kind ≠ .closure c) : IterOnly s (Logic.stepped s it o res) it := by
  refine ⟨rfl, rfl, rfl, by simp [Logic.stepped], fun l hl hne => ?_, fun l o' c h hk => ?_, rfl⟩
  · rw [Logic.Iterating.obj?_stepped hit]
    simp [Nat.ne_of_lt hl, hne]
  · rw [Logic.Iterating.obj?_stepped hit] at h
    split at h
    · cases h; exact absurd hk (hres c)
    split at h
    · cases h; exact absurd hk (ho c)
    · exact ⟨o', h, hk⟩

/-- The cells stay well-formed when the iterator moves and a result object is allocated. -/
theorem cells_stepped (hc : Logic.CellsWF s) {it : Loc} {o res : Obj}
    (ho : Logic.ObjWF s it o) (hres : Logic.ObjWF (Logic.stepped s it o res) s.objs.size res) :
    Logic.CellsWF (Logic.stepped s it o res) := by
  have hc1 := hc.setObj ho
  simp only [Array.set!_eq_setIfInBounds] at hc1
  have hsz : (s.objs.setIfInBounds it o).size = s.objs.size := Array.size_setIfInBounds
  have h := hc1.pushObj (o := res) (by rw [hsz]; exact hres)
  simpa [Logic.stepped] using h

theorem ArrayView.iterOnly {s' : State} {l it : Loc} {t : Ty} (h : ArrayView W s l t) (hr : IterOnly s s' it)
    (hne : l ≠ it) : ArrayView W s' l t := by
  obtain ⟨o, len, w, ho, rest⟩ := h.obj
  have hl := Logic.lt_of_obj? ho
  exact ⟨⟨o, len, w, by rw [hr.objs l hl hne]; exact ho, by rw [hr.intrinsics]; exact rest⟩⟩

/-- An array iterator run to its end: the elements from its index on, typed, with only the
iterator and new objects changed. -/
theorem run_iteratorToList_array {t : Ty} {it l nf : Loc} {len : Nat} {w : Bool} {o fo : Obj} :
    ∀ (n : Nat) (s : State) (i k : Nat), Logic.CellsWF s →
    s.obj? it = some (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l i) →
    s.intrinsics.arrayIteratorPrototype < it → s.intrinsics.objectPrototype < s.objs.size →
    ArrayView W s l t → s.obj? l = some o → o.kind = .array len w → l ≠ it →
    s.obj? nf = some fo → fo.kind = .builtin "%ArrayIteratorPrototype%.next" →
    (run (iteratorToList n (callFunction (k + 1)) ⟨it, .object nf⟩) s).1 = .error .outOfFuel ∨
    ∃ vs s', run (iteratorToList n (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok vs, s') ∧
      (∀ v ∈ vs, v.Valid s' ∧ ValueHasType W v t ∧ ∃ j, i ≤ j ∧ j < len ∧
        o.props.lookup (.ofNat j) = some (.data v true true true)) ∧ IterOnly s s' it ∧ Logic.CellsWF s' ∧
      ∃ g, s'.obj? it = some { kind := .generator .arrayIterator g, proto := some s.intrinsics.arrayIteratorPrototype }
  | 0, s, i, k, _, _, _, _, _, _, _, _, _, _ => .inl (by simp [iteratorToList, run_throw])
  | n + 1, s, i, k, hc, hit, haip, hop, hv, ho, hk, hne, hfo, hfk => by
    have hitl := Logic.lt_of_obj? hit
    have hnfit : nf ≠ it := by intro h; rw [h, hit] at hfo; cases hfo; simp [Logic.arrayIterator] at hfk
    have hnfl := Logic.lt_of_obj? hfo
    have hiterWF : ∀ g, Logic.ObjWF s it
        { kind := .generator .arrayIterator g, proto := some s.intrinsics.arrayIteratorPrototype } :=
      fun g => ⟨fun p hp => by cases hp; exact haip, fun kp hkp => by simp at hkp, trivial⟩
    have hresWF : ∀ (o' : Obj) (v : Value) (done : Bool), v.Valid s →
        Logic.ObjWF (Logic.stepped s it o' (Logic.iterResult s.intrinsics.objectPrototype v done)) s.objs.size
          (Logic.iterResult s.intrinsics.objectPrototype v done) := by
      intro o' v done hvv
      refine ⟨fun p hp => by cases hp; exact hop, fun kp hkp => ?_, trivial⟩
      simp only [Logic.iterResult, List.mem_cons, List.not_mem_nil, or_false] at hkp
      rcases hkp with rfl | rfl
      · exact Value.Valid.mono (by simp [Logic.stepped]) hvv
      · trivial
    rcases run_iterStep_array hc hit hv ho hk hne hfo hfk k with ⟨v, hi, hrun, hvv, hvt, hlv, _⟩ | ⟨hi, hrun, _⟩
    · let s₁ := Logic.stepped s it (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l (i + 1))
        (Logic.iterResult s.intrinsics.objectPrototype v false)
      have hr₁ : IterOnly s s₁ it := IterOnly.stepped hitl (fun _ h => by simp [Logic.arrayIterator] at h)
        (fun _ h => by simp [Logic.iterResult] at h)
      have hc₁ : Logic.CellsWF s₁ := cells_stepped hc (hiterWF _) (hresWF _ v false hvv)
      have hit₁ : s₁.obj? it = some (Logic.arrayIterator s₁.intrinsics.arrayIteratorPrototype l (i + 1)) := by
        simp [s₁, Logic.Iterating.obj?_stepped hitl, Nat.ne_of_lt hitl]
      have ho₁ : s₁.obj? l = some o := by rw [hr₁.objs l (Logic.lt_of_obj? ho) hne]; exact ho
      have hfo₁ : s₁.obj? nf = some fo := by rw [hr₁.objs nf hnfl hnfit]; exact hfo
      rcases run_iteratorToList_array n s₁ (i + 1) k hc₁ hit₁ haip (Nat.lt_of_lt_of_le hop hr₁.size)
          (hv.iterOnly hr₁ hne) ho₁ hk hne hfo₁ hfk with h | ⟨vs, s', hrun', hvs, hr', hc', g, hg⟩
      · refine .inl ?_
        simp only [iteratorToList, run_bind, hrun]
        revert h
        rcases run (iteratorToList n (callFunction (k + 1)) ⟨it, .object nf⟩) s₁ with ⟨r, s''⟩
        intro h; simp only at h; subst h; rfl
      · refine .inr ⟨v :: vs, s', ?_, ?_, hr₁.trans hr', hc', g, hg⟩
        · have h' := hrun'
          simp only [s₁] at h'
          simp only [iteratorToList, run_bind, hrun]
          simp [h', run_pure]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨Value.Valid.mono (Nat.le_trans hr₁.size hr'.size) hvv, hvt, i, Nat.le_refl _, hi, hlv⟩
          · obtain ⟨hxv, hxt, j, hij, hj, hlj⟩ := hvs x hx
            exact ⟨hxv, hxt, j, by omega, hj, hlj⟩
    · refine .inr ⟨[], Logic.stepped s it (Logic.completedIterator s.intrinsics.arrayIteratorPrototype)
        (Logic.iterResult s.intrinsics.objectPrototype .undefined true),
        by simp [iteratorToList, run_bind, hrun, run_pure], fun _ h => by simp at h,
        IterOnly.stepped hitl (fun _ h => by simp [Logic.completedIterator] at h)
          (fun _ h => by simp [Logic.iterResult] at h), cells_stepped hc (hiterWF _) (hresWF _ .undefined true trivial), .completed, ?_⟩
      simp [Logic.Iterating.obj?_stepped hitl, Nat.ne_of_lt hitl, Logic.completedIterator]

end iter

end JS.Types
