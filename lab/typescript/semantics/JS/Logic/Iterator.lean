import JS.Logic.Array

/-!
# The iterator protocol on dense arrays

Specifications of GetIterator, IteratorStep, IteratorStepValue, IteratorToList and IteratorClose
(§7.4) on a dense array in a world whose realm has its unmodified `Array.prototype[@@iterator]`
(`Array.prototype.values`) and `%ArrayIteratorPrototype%.next`: the iterator is a new generator
object over the array (`arrayIterator`), each step allocates an iterator result object and
advances the iterator, and closing a running iterator finds no `return` method.

`Iterating s₀ σ r l vals i` is the invariant of an iteration: the record `r` is an iterator
over the dense array of `vals` at `l`, allocated after the world `s₀` and now at index `i`, and
the state `σ` keeps the realm of `s₀` and has well-formed cells. Iteration changes only its
iterator and allocates; it keeps the environment records.
-/

namespace JS.Logic

open JSString (ofString)
open Builtins.Iterator

/-- An array iterator (CreateArrayIterator of kind value, §23.1.5.1) over the array at `l`,
suspended before the element at index `i`. -/
def arrayIterator (proto : Loc) (l : Loc) (i : Nat) : Obj :=
  { kind := .generator .arrayIterator (.suspended (.array l .value i)), proto := some proto }

/-- An array iterator that has completed. -/
def completedIterator (proto : Loc) : Obj :=
  { kind := .generator .arrayIterator .completed, proto := some proto }

/-- An array iterator whose closure is running. -/
def executingIterator (proto : Loc) : Obj :=
  { kind := .generator .arrayIterator .executing, proto := some proto }

/-- The object CreateIteratorResultObject creates (§7.4.14). -/
def iterResult (proto : Loc) (v : Value) (done : Bool) : Obj :=
  { kind := .ordinary, props := [(.ofString "value", .data v), (.ofString "done", .data (.bool done))],
    proto := some proto }

/-- The state after a step of an iteration: the iterator set to `o` and the iterator result
object allocated. -/
def stepped (σ : State) (it : Loc) (o res : Obj) : State :=
  { σ with objs := (σ.objs.setIfInBounds it o).push res }

set_option maxRecDepth 100000 in
theorem findBuiltin_values :
    findBuiltin "Array.prototype.values" =
      some { name := "Array.prototype.values", call := fun _ => Builtins.Array.iterator .value } := rfl

set_option maxRecDepth 100000 in
theorem findBuiltin_next :
    findBuiltin "%ArrayIteratorPrototype%.next" =
      some { name := "%ArrayIteratorPrototype%.next",
             call := fun _ call this _ => Builtins.Iterator.generatorResume call this .arrayIterator } :=
  rfl

section run

variable {s : State}

/-- A call of a built-in function object runs its implementation with one less fuel. -/
theorem run_callFunction_builtin {f : Loc} {fo : Obj} {name : String} {b : Builtin} {k : Nat}
    {t : Value} {args : List Value} (ho : s.obj? f = some fo) (hk : fo.kind = .builtin name)
    (hb : findBuiltin name = some b) :
    run (callFunction (k + 1) (.object f) t args) s = run (b.call k (callFunction k) t args) s := by
  simp [callFunction, run_bind, run_getObj ho, hk, hb]

theorem run_createIteratorResultObject (v : Value) (done : Bool) :
    run (createIteratorResultObject v done) s = (.ok (.object s.objs.size),
      { s with objs := s.objs.push (iterResult s.intrinsics.objectPrototype v done) }) := by
  have hdv : (PropertyKey.string (ofString "done") == PropertyKey.string (ofString "value")) = false := by
    decide
  simp [createIteratorResultObject, allocOrdinary, ordinaryObjectCreate, intrinsics, run_bind,
    run_allocObj, getObj, State.obj?, defineInProps, validateAndApply, Descriptor.ofValue,
    Property.toDescriptor, Descriptor.isAccessor, setObj, run_map, Array.set!_eq_setIfInBounds,
    hdv, push_setIfInBounds, iterResult, PropertyKey.ofString, List.lookup_cons]

end run

/-- An iteration over the dense array of `vals` at `l` with the iterator record `r`, at index `i`,
in a state `σ` that keeps the realm of the world `s₀`, after which the iterator was allocated. -/
structure Iterating (s₀ σ : State) (r : IteratorRecord) (l : Loc) (vals : List Value) (i : Nat) :
    Prop where
  base : World s₀
  kept : Kept s₀ σ
  cells : CellsWF σ
  fresh : s₀.objs.size ≤ r.iterator
  iter : σ.obj? r.iterator = some (arrayIterator s₀.intrinsics.arrayIteratorPrototype l i)
  array : DenseArray σ l vals
  next : ∃ nf fo, r.nextMethod = .object nf ∧ σ.obj? nf = some fo ∧
    fo.kind = .builtin "%ArrayIteratorPrototype%.next"
  le : i ≤ vals.length

namespace Iterating

variable {s₀ σ : State} {r : IteratorRecord} {l : Loc} {vals : List Value} {i : Nat}

theorem world (h : Iterating s₀ σ r l vals i) : World σ := h.base.of_kept h.kept h.cells

theorem ne (h : Iterating s₀ σ r l vals i) : l ≠ r.iterator := by
  intro e
  have := h.array
  rw [DenseArray, e, h.iter] at this
  cases this

theorem aip_lt (h : Iterating s₀ σ r l vals i) :
    s₀.intrinsics.arrayIteratorPrototype < s₀.objs.size := by
  obtain ⟨o, ho, _⟩ := h.base.realm.arrayIteratorPrototype
  exact lt_of_obj? ho

/-- The state after the iterator is set to `o` and an object is allocated: the cells stay
well-formed and the realm of `s₀` is kept. -/
theorem setPush (h : Iterating s₀ σ r l vals i) {o res : Obj} (ho : ObjWF σ r.iterator o)
    (hres : ObjWF (stepped σ r.iterator o res) σ.objs.size res) :
    CellsWF (stepped σ r.iterator o res) ∧ Kept s₀ (stepped σ r.iterator o res) := by
  have hc1 := h.cells.setObj ho
  have hk1 := h.kept.setObj h.fresh o
  simp only [Array.set!_eq_setIfInBounds] at hc1 hk1
  have hsz : (σ.objs.setIfInBounds r.iterator o).size = σ.objs.size := Array.size_setIfInBounds
  exact ⟨hc1.pushObj (s := { σ with objs := σ.objs.setIfInBounds r.iterator o }) (by rw [hsz]; exact hres),
    hk1.pushObj (s' := { σ with objs := σ.objs.setIfInBounds r.iterator o }) res⟩

theorem iterResult_wf (h : Iterating s₀ σ r l vals i) {v : Value} (hv : v.Valid σ) (done : Bool)
    {o : Obj} :
    ObjWF (stepped σ r.iterator o (iterResult σ.intrinsics.objectPrototype v done)) σ.objs.size
      (iterResult σ.intrinsics.objectPrototype v done) := by
  obtain ⟨oo, hoo, _⟩ := h.base.realm.objectPrototype
  have hop := lt_of_obj? hoo
  have hsz := h.kept.objs_size
  refine ⟨fun p hp => ?_, fun kp hkp => ?_, trivial⟩
  · simp only [iterResult, Option.some.injEq] at hp
    rw [← hp, h.kept.intrinsics]
    exact Nat.lt_of_lt_of_le hop hsz
  · simp only [iterResult, List.mem_cons, List.mem_nil_iff, or_false] at hkp
    rcases hkp with rfl | rfl
    · exact Value.Valid.mono (by simp only [stepped, Array.size_push, Array.size_setIfInBounds]; omega) hv
    · trivial

theorem iterator_wf (h : Iterating s₀ σ r l vals i) (o : Obj) (ho : o.proto = some s₀.intrinsics.arrayIteratorPrototype)
    (hp : o.props = []) (hk : ∃ st, o.kind = .generator .arrayIterator st) : ObjWF σ r.iterator o := by
  obtain ⟨st, hst⟩ := hk
  refine ⟨fun p hp' => ?_, fun kp hkp => by simp [hp] at hkp, by simp [KindWF, hst]⟩
  rw [ho] at hp'; cases hp'
  exact Nat.lt_of_lt_of_le h.aip_lt h.fresh

@[simp] theorem stepped_objs_size {it : Loc} {o res : Obj} :
    (stepped σ it o res).objs.size = σ.objs.size + 1 := by simp [stepped]

@[simp] theorem stepped_envs {it : Loc} {o res : Obj} : (stepped σ it o res).envs = σ.envs := rfl

@[simp] theorem stepped_intrinsics {it : Loc} {o res : Obj} :
    (stepped σ it o res).intrinsics = σ.intrinsics := rfl

theorem obj?_stepped {it l' : Loc} {o res : Obj} (hit : it < σ.objs.size) :
    (stepped σ it o res).obj? l' =
      if l' = σ.objs.size then some res else if l' = it then some o else σ.obj? l' := by
  simp only [stepped, State.obj?, Array.getElem?_push, Array.size_setIfInBounds,
    Array.getElem?_setIfInBounds]
  by_cases h1 : l' = σ.objs.size
  · simp [h1]
  · by_cases h2 : l' = it
    · subst h2; simp [h1, hit]
    · simp [h1, h2, Ne.symm h2]

/-- GeneratorResume of a built-in iterator whose closure runs to completion or to its next yield
without throwing. -/
theorem run_generatorResume {k : Nat} {it : Loc} {b : GeneratorBrand} {c : IteratorClosure} {proto : Loc}
    (hit : σ.obj? it = some { kind := .generator b (.suspended c), proto := some proto })
    {res : Option (Value × IteratorClosure)}
    (hres : run (resumeClosure (callFunction k) c)
      { σ with objs := σ.objs.setIfInBounds it { kind := .generator b .executing, proto := some proto } } =
      (.ok res, { σ with objs := σ.objs.setIfInBounds it { kind := .generator b .executing, proto := some proto } })) :
    run (Builtins.Iterator.generatorResume (callFunction k) (.object it) b) σ =
      match res with
      | some (v, next) => (.ok (.object σ.objs.size), stepped σ it
          { kind := .generator b (.suspended next), proto := some proto }
          (iterResult σ.intrinsics.objectPrototype v false))
      | none => (.ok (.object σ.objs.size), stepped σ it
          { kind := .generator b .completed, proto := some proto }
          (iterResult σ.intrinsics.objectPrototype .undefined true)) := by
  have hl := lt_of_obj? hit
  have h1 : ({ σ with objs := σ.objs.setIfInBounds it { kind := .generator b .executing, proto := some proto } } :
      State).obj? it = some { kind := .generator b .executing, proto := some proto } := by
    simp [State.obj?, hl]
  simp only [Builtins.Iterator.generatorResume, run_bind, run_getObj hit,
    setGeneratorState, modifyObj, setObj, run_modify, ↓reduceIte, run_tryCatch]
  simp only [Array.set!_eq_setIfInBounds, hres]
  rcases res with _ | ⟨v, next⟩ <;>
    simp [run_bind, run_createIteratorResultObject, stepped, run_getObj h1,
      Array.setIfInBounds_setIfInBounds]

/-- A step of an iteration before its end: the next element, and the iterator advanced.
IteratorStep gives the new iterator result object, IteratorStepValue its value. -/
theorem step (h : Iterating s₀ σ r l vals i) (hi : i < vals.length) :
    ∃ σ', (∀ k, run (iteratorStep (callFunction (k + 1)) r) σ = (.ok (some σ.objs.size), σ')) ∧
      (∀ k, run (iteratorStepValue (callFunction (k + 1)) r) σ = (.ok (some vals[i]), σ')) ∧
      Iterating s₀ σ' r l vals (i + 1) ∧ σ'.envs = σ.envs ∧ σ'.host = σ.host := by
  obtain ⟨nf, fo, hnf, hfo, hfk⟩ := h.next
  have hw := h.world
  have hlen := h.array.length_le hw
  have hne := h.ne
  have hitl := lt_of_obj? h.iter
  have hint := h.kept.intrinsics
  have hd1 : DenseArray { σ with objs := σ.objs.setIfInBounds r.iterator (executingIterator s₀.intrinsics.arrayIteratorPrototype) } l vals := by
    simp only [DenseArray, obj?_setIfInBounds, Ne.symm hne, ite_false]; exact h.array
  have hres : ∀ k, run (resumeClosure (callFunction k) (.array l .value i))
      { σ with objs := σ.objs.setIfInBounds r.iterator (executingIterator s₀.intrinsics.arrayIteratorPrototype) } =
      (.ok (some (vals[i], .array l .value (i + 1))),
        { σ with objs := σ.objs.setIfInBounds r.iterator (executingIterator s₀.intrinsics.arrayIteratorPrototype) }) := by
    intro k
    simp [resumeClosure, run_bind, run_lengthOfArrayLike hd1 hlen, show ¬ vals.length ≤ i by omega,
      run_getProp (hd1.getPropP_index hlen hi), run_map]
  generalize hσ' : stepped σ r.iterator (arrayIterator s₀.intrinsics.arrayIteratorPrototype l (i + 1))
    (iterResult σ.intrinsics.objectPrototype vals[i] false) = σ'
  have hdv : (PropertyKey.string (ofString "done") == PropertyKey.string (ofString "value")) = false := by
    decide
  have hro : σ'.obj? σ.objs.size = some (iterResult σ.intrinsics.objectPrototype vals[i] false) := by
    simp [← hσ', obj?_stepped hitl]
  have hdone : getPropP σ' σ.objs.size (ofString "done") = some (.bool false) := by
    rw [getPropP, findPropertyP_own hro (p := .data (.bool false))
      (by simp [iterResult, Obj.ownProperty?, PropertyKey.ofString, List.lookup_cons, hdv])]; rfl
  have hvalue : getPropP σ' σ.objs.size (ofString "value") = some vals[i] := by
    rw [getPropP, findPropertyP_own hro (p := .data vals[i])
      (by simp [iterResult, Obj.ownProperty?, PropertyKey.ofString])]; rfl
  have hstep : ∀ k, run (iteratorStep (callFunction (k + 1)) r) σ = (.ok (some σ.objs.size), σ') := by
    intro k
    have hc : run (Builtins.Iterator.generatorResume (callFunction k) (.object r.iterator) .arrayIterator) σ =
        (.ok (.object σ.objs.size), σ') := by
      rw [← hσ']; exact run_generatorResume h.iter (hres k)
    simp [iteratorStep, callValue, run_bind, run_isCallable_builtin hfo hfk, hnf,
      run_callFunction_builtin hfo hfk findBuiltin_next, hc, run_getProp hdone, toBoolean]
  refine ⟨σ', hstep, fun k => ?_, ?_, by rw [← hσ']; rfl, by rw [← hσ']; rfl⟩
  · simp [iteratorStepValue, run_bind, hstep k, run_getProp hvalue, run_map]
  · subst hσ'
    have hv : vals[i].Valid σ := h.array.valid hw _ (List.getElem_mem hi)
    obtain ⟨hc, hk⟩ := h.setPush (o := arrayIterator s₀.intrinsics.arrayIteratorPrototype l (i + 1))
      (res := iterResult σ.intrinsics.objectPrototype vals[i] false)
      (h.iterator_wf _ rfl rfl ⟨_, rfl⟩) (h.iterResult_wf hv false)
    obtain ⟨nf', fo', hnf', hfo', hfk'⟩ := h.next
    refine ⟨h.base, hk, hc, h.fresh, ?_, ?_, ⟨nf', fo', hnf', ?_, hfk'⟩, by omega⟩
    · simp [obj?_stepped hitl, Nat.ne_of_lt hitl]
    · simp only [DenseArray, obj?_stepped hitl, Nat.ne_of_lt h.array.lt, hne, ↓reduceIte,
        stepped_intrinsics]
      exact h.array
    · have hnfl := lt_of_obj? hfo'
      have hnfi : nf' ≠ r.iterator := by
        intro e; rw [e, h.iter] at hfo'; cases hfo'; simp [arrayIterator] at hfk'
      simp only [obj?_stepped hitl, Nat.ne_of_lt hnfl, hnfi, ↓reduceIte]
      exact hfo'

/-- The step of an iteration at its end: no result, and the iterator completed. -/
theorem finish (h : Iterating s₀ σ r l vals vals.length) :
    ∃ σ', (∀ k, run (iteratorStep (callFunction (k + 1)) r) σ = (.ok none, σ')) ∧
      (∀ k, run (iteratorStepValue (callFunction (k + 1)) r) σ = (.ok none, σ')) ∧
      CellsWF σ' ∧ Kept s₀ σ' ∧ σ'.envs = σ.envs ∧
      σ' = stepped σ r.iterator (completedIterator s₀.intrinsics.arrayIteratorPrototype)
        (iterResult σ.intrinsics.objectPrototype .undefined true) := by
  obtain ⟨nf, fo, hnf, hfo, hfk⟩ := h.next
  have hw := h.world
  have hlen := h.array.length_le hw
  have hne := h.ne
  have hitl := lt_of_obj? h.iter
  have hd1 : DenseArray
      { σ with objs := σ.objs.setIfInBounds r.iterator (executingIterator s₀.intrinsics.arrayIteratorPrototype) }
      l vals := by
    simp only [DenseArray, obj?_setIfInBounds, Ne.symm hne, ite_false]; exact h.array
  have hres : ∀ k, run (resumeClosure (callFunction k) (.array l .value vals.length))
      { σ with objs := σ.objs.setIfInBounds r.iterator (executingIterator s₀.intrinsics.arrayIteratorPrototype) } =
      (.ok none,
        { σ with objs := σ.objs.setIfInBounds r.iterator (executingIterator s₀.intrinsics.arrayIteratorPrototype) }) := by
    intro k
    simp [resumeClosure, run_bind, run_lengthOfArrayLike hd1 hlen]
  generalize hσ' : stepped σ r.iterator (completedIterator s₀.intrinsics.arrayIteratorPrototype)
    (iterResult σ.intrinsics.objectPrototype .undefined true) = σ'
  have hro : σ'.obj? σ.objs.size = some (iterResult σ.intrinsics.objectPrototype .undefined true) := by
    simp [← hσ', obj?_stepped hitl]
  have hdv : (PropertyKey.string (ofString "done") == PropertyKey.string (ofString "value")) = false := by
    decide
  have hdone : getPropP σ' σ.objs.size (ofString "done") = some (.bool true) := by
    rw [getPropP, findPropertyP_own hro (p := .data (.bool true))
      (by simp [iterResult, Obj.ownProperty?, PropertyKey.ofString, List.lookup_cons, hdv])]; rfl
  have hstep : ∀ k, run (iteratorStep (callFunction (k + 1)) r) σ = (.ok none, σ') := by
    intro k
    have hc : run (Builtins.Iterator.generatorResume (callFunction k) (.object r.iterator) .arrayIterator) σ =
        (.ok (.object σ.objs.size), σ') := by
      rw [← hσ']; exact run_generatorResume h.iter (hres k)
    simp [iteratorStep, callValue, run_bind, run_isCallable_builtin hfo hfk, hnf,
      run_callFunction_builtin hfo hfk findBuiltin_next, hc, run_getProp hdone, toBoolean]
  refine ⟨σ', hstep, fun k => ?_, ?_⟩
  · simp [iteratorStepValue, run_bind, hstep k]
  · subst hσ'
    obtain ⟨hc, hk⟩ := h.setPush (o := completedIterator s₀.intrinsics.arrayIteratorPrototype)
      (res := iterResult σ.intrinsics.objectPrototype .undefined true)
      (h.iterator_wf _ rfl rfl ⟨_, rfl⟩) (h.iterResult_wf (v := .undefined) trivial true)
    exact ⟨hc, hk, rfl, rfl⟩

/-- IteratorToList from index `i`: the remaining elements, with fuel for more steps than remain. -/
theorem toList (h : Iterating s₀ σ r l vals i) :
    ∃ σ', (∀ n k, vals.length - i < n →
        run (iteratorToList n (callFunction (k + 1)) r) σ = (.ok (vals.drop i), σ')) ∧
      CellsWF σ' ∧ Kept s₀ σ' ∧ σ'.envs = σ.envs ∧ σ'.host = σ.host := by
  generalize hd : vals.length - i = d
  induction d generalizing i σ with
  | zero =>
    have hi : i = vals.length := by have := h.le; omega
    subst hi
    obtain ⟨σ', -, hrun, hc, hk, he, hσ'⟩ := h.finish
    refine ⟨σ', fun n k hn => ?_, hc, hk, he, by rw [hσ']; rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [iteratorToList, run_bind, hrun k]
  | succ d ih =>
    have hi : i < vals.length := by omega
    obtain ⟨σ1, -, hrun1, h1, he1, hh1⟩ := h.step hi
    obtain ⟨σ2, hrun2, hc, hk, he2, hh2⟩ := ih h1 (by omega)
    refine ⟨σ2, fun n k hn => ?_, hc, hk, he2.trans he1, hh2.trans hh1⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [iteratorToList, run_bind, hrun1 k]
    rw [hrun2 n k (by omega)]
    simp

/-- IteratorClose of an array iterator that is not done: it has no `return` method. -/
theorem close (h : Iterating s₀ σ r l vals i) (k : Nat) :
    run (iteratorClose (callFunction k) r) σ = (.ok ⟨⟩, σ) := by
  have hw := h.world
  have hint := h.kept.intrinsics
  obtain ⟨ao, hao, -, haop, haor⟩ := hw.realm.arrayIteratorPrototype
  obtain ⟨io, hio, hiop, hior⟩ := hw.realm.iteratorPrototype
  obtain ⟨oo, hoo, hoop, -⟩ := hw.realm.objectPrototype
  have hoor := hw.realm.objectPrototypeReturn oo hoo
  have hlt : σ.intrinsics.arrayIteratorPrototype < r.iterator := by
    rw [hint]; exact Nat.lt_of_lt_of_le h.aip_lt h.fresh
  have hit : σ.obj? r.iterator = some (arrayIterator σ.intrinsics.arrayIteratorPrototype l i) := by
    rw [hint]; exact h.iter
  have hf : findPropertyP σ r.iterator (ofString "return") = some none := by
    rw [findPropertyP_proto hit rfl rfl rfl hlt, findPropertyP_proto hao haor.1 haor.2 haop
      (hw.proto_lt hao haop), findPropertyP_proto hio hior.1 hior.2 hiop (hw.proto_lt hio hiop)]
    exact findPropertyP_end hoo hoor.1 hoor.2 hoop
  simp [iteratorClose, getMethod, getV, getPropOf, objGet, run_bind, run_findProperty hf,
    propertyValue]

end Iterating

/-- GetIterator of a dense array: a new array iterator at its start, whose `next` is the
built-in of the realm. -/
theorem run_getIterator {s₀ σ : State} {l : Loc} {vals : List Value} (hw : World s₀)
    (hk : Kept s₀ σ) (hc : CellsWF σ) (h : DenseArray σ l vals) :
    ∃ r σ', r.iterator = σ.objs.size ∧
      (∀ k, run (getIterator (callFunction (k + 1)) (.object l)) σ = (.ok r, σ')) ∧
      Iterating s₀ σ' r l vals 0 ∧ σ'.envs = σ.envs ∧ σ'.host = σ.host := by
  have hwσ : World σ := hw.of_kept hk hc
  have hint := hk.intrinsics
  obtain ⟨vf, vfo, hvf, hvfo, hvk⟩ := h.getPropP_method hwσ (key := .ofWellKnown .iterator)
    (name := "Array.prototype.values") rfl (by simp [PropertyKey.ofWellKnown]) (fun o ho => by
      obtain ⟨ao, hao, _, _, _, _, _, hiter⟩ := hwσ.realm.arrayPrototype
      rw [hao] at ho; cases ho; exact hiter)
  obtain ⟨io, hio, ⟨nf, w, e, c, fo, hp, hf, hfk⟩, -⟩ := hwσ.realm.arrayIteratorPrototype
  have hlt : σ.intrinsics.arrayIteratorPrototype < σ.objs.size := lt_of_obj? hio
  generalize hσ' : ({ σ with objs := σ.objs.push (arrayIterator σ.intrinsics.arrayIteratorPrototype l 0) } : State) = σ'
  have hit : σ'.obj? σ.objs.size = some (arrayIterator σ.intrinsics.arrayIteratorPrototype l 0) := by
    simp [← hσ']
  have hio' : σ'.obj? σ.intrinsics.arrayIteratorPrototype = some io := by
    simp [← hσ', Nat.ne_of_lt hlt, hio]
  have hnext : getPropP σ' σ.objs.size (ofString "next") = some (.object nf) := by
    rw [getPropP, findPropertyP_proto hit rfl rfl rfl hlt, findPropertyP_own hio' hp]; rfl
  have halloc : run (createIteratorFromClosure .arrayIterator σ.intrinsics.arrayIteratorPrototype
      (.array l .value 0)) σ = (.ok (.object σ.objs.size), σ') := by
    rw [← hσ']; simp [createIteratorFromClosure, run_allocObj, run_map]; rfl
  refine ⟨⟨σ.objs.size, .object nf⟩, σ', rfl, fun k => ?_, ?_, by rw [← hσ'], by rw [← hσ']⟩
  · simp [getIterator, run_bind, run_getMethod_builtin hvf hvfo hvk, getIteratorFromMethod, callValue,
      run_isCallable_builtin hvfo hvk, run_callFunction_builtin hvfo hvk findBuiltin_values,
      Builtins.Array.iterator, Builtins.Object.toObject, intrinsics, halloc, getIteratorDirect,
      run_getProp hnext, run_map]
  · subst hσ'
    refine ⟨hw, hk.pushObj _, hc.pushObj ⟨fun p hp => ?_, fun kp hkp => by simp [arrayIterator] at hkp,
      trivial⟩, by simpa using hk.objs_size, by rw [obj?_pushObj, ite_eq_left rfl, hint], ?_, ⟨nf, fo, rfl, ?_, hfk⟩, Nat.zero_le _⟩
    · simp only [arrayIterator, Option.some.injEq] at hp; rw [← hp]; simpa using hlt
    · simp only [DenseArray, obj?_pushObj, Nat.ne_of_lt h.lt, ↓reduceIte]; exact h
    · simp only [obj?_pushObj, Nat.ne_of_lt (lt_of_obj? hf), ↓reduceIte]; exact hf

end JS.Logic
