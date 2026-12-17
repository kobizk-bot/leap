import JS.Types.Safety.ArrayIter

/-!
# Iterating strings

The iterator of a string is the built-in string iterator over it; each step yields the string of
the next code point and touches only the iterator and the new iterator result object. These hold
at every fuel.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

/-- A string iterator over `str` at code unit `pos`. -/
def stringIterator (proto : Loc) (str : JSString) (pos : Nat) : Obj :=
  { kind := .generator .stringIterator (.suspended (.string str pos)), proto := some proto }

set_option maxRecDepth 100000 in
theorem findBuiltin_stringIterator :
    findBuiltin "String.prototype[@@iterator]" =
      some { name := "String.prototype[@@iterator]", call := fun _ => Builtins.String.iterator } := rfl

set_option maxRecDepth 100000 in
theorem findBuiltin_stringNext :
    findBuiltin "%StringIteratorPrototype%.next" =
      some { name := "%StringIteratorPrototype%.next",
             call := fun _ call this _ => Builtins.Iterator.generatorResume call this .stringIterator } :=
  rfl

section iter

variable {W : StoreTy} {s : State}

/-- GetIterator of a string: a new string iterator at its start. -/
theorem run_getIterator_string (hs : StoreOK W s) (hl : LibraryOK W s) (str : JSString) (k : Nat) :
    ∃ nf, run (getIterator (callFunction (k + 1)) (.string str)) s =
      (.ok ⟨s.objs.size, .object nf⟩,
        { s with objs := s.objs.push (stringIterator s.intrinsics.stringIteratorPrototype str 0) }) ∧
      ∃ so w e c fo, s.obj? s.intrinsics.stringIteratorPrototype = some so ∧
        so.ownProperty? (.ofString "next") = some (.data (.object nf) w e c) ∧
        s.obj? nf = some fo ∧ fo.kind = .builtin "%StringIteratorPrototype%.next" := by
  obtain ⟨sp, wv, ev, cv, vf, vfo, hsp, hvp, hvu, hvfo, hvk, _⟩ := hl.stringIter
  obtain ⟨so, w, e, c, nf, fo, hso, hnp, _, hfo, hfk, _⟩ := hl.stringNext
  obtain ⟨so', hso', hsop, hsor⟩ := hl.stringIterProto
  rw [hso] at hso'
  cases hso'
  have hfind : FindsProp s (.ofWellKnown .iterator) s.intrinsics.stringPrototype
      (some (.data (.object vf) wv ev cv)) := .own hsp hvp
  have hsipl : s.intrinsics.stringIteratorPrototype < s.objs.size := Logic.lt_of_obj? hso
  let it := stringIterator s.intrinsics.stringIteratorPrototype str 0
  generalize hσ' : ({ s with objs := s.objs.push it } : State) = σ'
  have hit : σ'.obj? s.objs.size = some it := by simp [← hσ']
  have hso₁ : σ'.obj? s.intrinsics.stringIteratorPrototype = some so := by
    simp [← hσ', Nat.ne_of_lt hsipl, hso]
  have hnext : Logic.getPropP σ' s.objs.size (ofString "next") = some (.object nf) := by
    unfold Logic.getPropP
    rw [Logic.findPropertyP_proto hit rfl rfl rfl hsipl, show PropertyKey.string (ofString "next") =
      PropertyKey.ofString "next" from rfl, Logic.findPropertyP_own hso₁ hnp]
    rfl
  have halloc : run (Builtins.Iterator.createIteratorFromClosure .stringIterator
      s.intrinsics.stringIteratorPrototype (.string str 0)) s = (.ok (.object s.objs.size), σ') := by
    rw [← hσ']; simp [Builtins.Iterator.createIteratorFromClosure, Logic.run_allocObj, Logic.run_map]; rfl
  refine ⟨nf, ?_, so, w, e, c, fo, hso, hnp, hfo, hfk⟩
  have hprim : primitiveOwnProperty? (.string str) (.ofWellKnown .iterator) = none := by
    simp [primitiveOwnProperty?, PropertyKey.ofWellKnown, PropertyKey.isArrayIndex?]
  simp [getIterator, getMethod, getV, getPropOf, findPrimitiveProperty?, hprim, primitivePrototype, run_bind,
    JS.intrinsics, run_findProperty hs hfind, propertyValue, Logic.run_isCallable_builtin hvfo hvk,
    getIteratorFromMethod, callValue, Logic.run_callFunction_builtin hvfo hvk findBuiltin_stringIterator,
    Builtins.String.iterator, Builtins.String.receiver, toJSString, primitiveToString, halloc,
    getIteratorDirect, Logic.run_getProp hnext, Logic.run_map]

/-- The step of the iterator `it` over the string `str` at code unit `pos`: the string of the code
point there and the iterator advanced past it while `pos` is below the length, and otherwise no
value and the iterator completed. -/
theorem run_iterStep_string {it nf : Loc} {str : JSString} {pos : Nat} {fo : Obj}
    (hit : s.obj? it = some (stringIterator s.intrinsics.stringIteratorPrototype str pos))
    (hfo : s.obj? nf = some fo) (hfk : fo.kind = .builtin "%StringIteratorPrototype%.next") (k : Nat) :
    (pos < str.length ∧ run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s =
        (.ok (some (.string (str.substring pos (pos + Builtins.Iterator.codeUnitCount str pos)))),
          Logic.stepped s it (stringIterator s.intrinsics.stringIteratorPrototype str
            (pos + Builtins.Iterator.codeUnitCount str pos))
          (Logic.iterResult s.intrinsics.objectPrototype
            (.string (str.substring pos (pos + Builtins.Iterator.codeUnitCount str pos))) false)) ∧
      run (iteratorStep (callFunction (k + 1)) ⟨it, .object nf⟩) s =
        (.ok (some s.objs.size), Logic.stepped s it (stringIterator s.intrinsics.stringIteratorPrototype str
            (pos + Builtins.Iterator.codeUnitCount str pos))
          (Logic.iterResult s.intrinsics.objectPrototype
            (.string (str.substring pos (pos + Builtins.Iterator.codeUnitCount str pos))) false))) ∨
    (str.length ≤ pos ∧ run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s =
        (.ok none, Logic.stepped s it
          { kind := .generator .stringIterator .completed, proto := some s.intrinsics.stringIteratorPrototype }
          (Logic.iterResult s.intrinsics.objectPrototype .undefined true)) ∧
      run (iteratorStep (callFunction (k + 1)) ⟨it, .object nf⟩) s =
        (.ok none, Logic.stepped s it
          { kind := .generator .stringIterator .completed, proto := some s.intrinsics.stringIteratorPrototype }
          (Logic.iterResult s.intrinsics.objectPrototype .undefined true))) := by
  let sip := s.intrinsics.stringIteratorPrototype
  let ex : Obj := { kind := .generator .stringIterator .executing, proto := some sip }
  let s₁ : State := { s with objs := s.objs.setIfInBounds it ex }
  have hdv : (PropertyKey.string (ofString "done") == PropertyKey.string (ofString "value")) = false := by
    decide
  have finish : ∀ (res : Option (Value × IteratorClosure)) (σ' : State) (v : Value) (done : Bool),
      run (Builtins.Iterator.resumeClosure (callFunction k) (.string str pos)) s₁ = (.ok res, s₁) →
      σ' = (match res with
        | some (v, next) => Logic.stepped s it { kind := .generator .stringIterator (.suspended next), proto := some sip }
            (Logic.iterResult s.intrinsics.objectPrototype v false)
        | none => Logic.stepped s it { kind := .generator .stringIterator .completed, proto := some sip }
            (Logic.iterResult s.intrinsics.objectPrototype .undefined true)) →
      σ'.obj? s.objs.size = some (Logic.iterResult s.intrinsics.objectPrototype v done) →
      run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s =
        (.ok (if done then none else some v), σ') ∧
      run (iteratorStep (callFunction (k + 1)) ⟨it, .object nf⟩) s =
        (.ok (if done then none else some s.objs.size), σ') := by
    intro res σ' v done hres hσ' hro
    have hc : run (Builtins.Iterator.generatorResume (callFunction k) (.object it) .stringIterator) s =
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
        Logic.run_callFunction_builtin hfo hfk findBuiltin_stringNext, hc, Logic.run_getProp hdone,
        Logic.run_getProp hvalue, toBoolean, Logic.run_map]
  have hitl := Logic.lt_of_obj? hit
  by_cases hp : pos < str.length
  · have hres : run (Builtins.Iterator.resumeClosure (callFunction k) (.string str pos)) s₁ =
        (.ok (some (.string (str.substring pos (pos + Builtins.Iterator.codeUnitCount str pos)),
          .string str (pos + Builtins.Iterator.codeUnitCount str pos))), s₁) := by
      simp [Builtins.Iterator.resumeClosure, show ¬ str.length ≤ pos by omega]
    have hfin := finish _ _ (.string (str.substring pos (pos + Builtins.Iterator.codeUnitCount str pos))) false hres rfl
      (by simp [Logic.Iterating.obj?_stepped hitl])
    exact .inl ⟨hp, by simpa [stringIterator, sip] using hfin.1, by simpa [stringIterator, sip] using hfin.2⟩
  · have hres : run (Builtins.Iterator.resumeClosure (callFunction k) (.string str pos)) s₁ = (.ok none, s₁) := by
      simp [Builtins.Iterator.resumeClosure, show str.length ≤ pos by omega]
    have hfin := finish _ _ .undefined true hres rfl (by simp [Logic.Iterating.obj?_stepped hitl])
    exact .inr ⟨by omega, by simpa [sip] using hfin.1, by simpa [sip] using hfin.2⟩

/-- A string iterator run to its end: strings, with only the iterator and new objects changed. -/
theorem run_iteratorToList_string {it nf : Loc} {str : JSString} {fo : Obj} :
    ∀ (n : Nat) (s : State) (pos k : Nat), Logic.CellsWF s →
    s.obj? it = some (stringIterator s.intrinsics.stringIteratorPrototype str pos) →
    s.intrinsics.stringIteratorPrototype < it → s.intrinsics.objectPrototype < s.objs.size →
    s.obj? nf = some fo → fo.kind = .builtin "%StringIteratorPrototype%.next" →
    (run (iteratorToList n (callFunction (k + 1)) ⟨it, .object nf⟩) s).1 = .error .outOfFuel ∨
    ∃ vs s', run (iteratorToList n (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok vs, s') ∧
      (∀ v ∈ vs, ∃ x, v = .string x) ∧ IterOnly s s' it ∧ Logic.CellsWF s'
  | 0, s, pos, k, _, _, _, _, _, _ => .inl (by simp [iteratorToList, run_throw])
  | n + 1, s, pos, k, hc, hit, hsip, hop, hfo, hfk => by
    have hitl := Logic.lt_of_obj? hit
    have hnfit : nf ≠ it := by intro h; rw [h, hit] at hfo; cases hfo; simp [stringIterator] at hfk
    have hnfl := Logic.lt_of_obj? hfo
    have hiterWF : ∀ g, Logic.ObjWF s it
        { kind := .generator .stringIterator g, proto := some s.intrinsics.stringIteratorPrototype } :=
      fun g => ⟨fun p hp => by cases hp; exact hsip, fun kp hkp => by simp at hkp, trivial⟩
    have hresWF : ∀ (o' : Obj) (v : Value) (done : Bool), v.Valid s →
        Logic.ObjWF (Logic.stepped s it o' (Logic.iterResult s.intrinsics.objectPrototype v done)) s.objs.size
          (Logic.iterResult s.intrinsics.objectPrototype v done) := by
      intro o' v done hvv
      refine ⟨fun p hp => by cases hp; exact hop, fun kp hkp => ?_, trivial⟩
      simp only [Logic.iterResult, List.mem_cons, List.not_mem_nil, or_false] at hkp
      rcases hkp with rfl | rfl
      · exact Value.Valid.mono (by simp [Logic.stepped]) hvv
      · trivial
    rcases run_iterStep_string hit hfo hfk k with ⟨_, hrun, _⟩ | ⟨_, hrun, _⟩
    · let x := str.substring pos (pos + Builtins.Iterator.codeUnitCount str pos)
      let s₁ := Logic.stepped s it (stringIterator s.intrinsics.stringIteratorPrototype str
        (pos + Builtins.Iterator.codeUnitCount str pos)) (Logic.iterResult s.intrinsics.objectPrototype (.string x) false)
      have hr₁ : IterOnly s s₁ it := IterOnly.stepped hitl (fun _ h => by simp [stringIterator] at h)
        (fun _ h => by simp [Logic.iterResult] at h)
      have hc₁ : Logic.CellsWF s₁ := cells_stepped hc (hiterWF _) (hresWF _ (.string x) false trivial)
      have hit₁ : s₁.obj? it = some (stringIterator s₁.intrinsics.stringIteratorPrototype str
          (pos + Builtins.Iterator.codeUnitCount str pos)) := by
        simp [s₁, Logic.Iterating.obj?_stepped hitl, Nat.ne_of_lt hitl]
      have hfo₁ : s₁.obj? nf = some fo := by rw [hr₁.objs nf hnfl hnfit]; exact hfo
      rcases run_iteratorToList_string n s₁ _ k hc₁ hit₁ hsip (Nat.lt_of_lt_of_le hop hr₁.size) hfo₁ hfk with
        h | ⟨vs, s', hrun', hvs, hr', hc'⟩
      · refine .inl ?_
        simp only [iteratorToList, run_bind, hrun]
        revert h
        rcases run (iteratorToList n (callFunction (k + 1)) ⟨it, .object nf⟩) s₁ with ⟨r, s''⟩
        intro h; simp only at h; subst h; rfl
      · refine .inr ⟨.string x :: vs, s', ?_, ?_, hr₁.trans hr', hc'⟩
        · have h' := hrun'
          simp only [s₁] at h'
          simp only [iteratorToList, run_bind, hrun]
          simp [h', run_pure, x]
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact ⟨x, rfl⟩
          · exact hvs v hv
    · refine .inr ⟨[], Logic.stepped s it
        { kind := .generator .stringIterator .completed, proto := some s.intrinsics.stringIteratorPrototype }
        (Logic.iterResult s.intrinsics.objectPrototype .undefined true),
        by simp [iteratorToList, run_bind, hrun, run_pure], fun _ h => by simp at h,
        IterOnly.stepped hitl (fun _ h => by simp at h) (fun _ h => by simp [Logic.iterResult] at h),
        cells_stepped hc (hiterWF _) (hresWF _ .undefined true trivial)⟩

end iter

end JS.Types
