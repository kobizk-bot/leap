import JS.Types.Safety.StringLib
import JS.Types.Safety.Spread

/-!
# The contracts of the array methods

The array methods the library types admit (`arrayMethod`) satisfy their contracts against their
implementations. `indexOf` and `includes` read the length and the elements below it, all own data
properties of the typed array, and return a primitive. `slice` reads the same and allocates a
dense array of the element type: the array's `constructor` is the realm's built-in `Array`.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw)
open _root_.JS.JSString (ofString)

section reads

variable {W : StoreTy} {s : State} {l : Loc} {t : Ty} {o : Obj} {len : Nat} {w : Bool}

theorem ArrayView.length (hv : ArrayView W s l t) (ho : s.obj? l = some o) (hk : o.kind = .array len w)
    (call : CallFn) : run (Builtins.Object.lengthOfArrayLike call l) s = (.ok len, s) := by
  obtain ⟨o', len', w', ho', hk', hlen, _⟩ := hv.obj
  rw [ho] at ho'
  cases ho'
  rw [hk] at hk'
  cases hk'
  have hp : Logic.getPropP s l (.string lengthKey) = some (.number (.ofNat len)) := by
    unfold Logic.getPropP
    rw [Logic.findPropertyP_own ho (p := .data (.number (.ofNat len)) w false false) (by simp [Obj.ownProperty?, hk])]
    rfl
  simp [Builtins.Object.lengthOfArrayLike, run_bind, Logic.run_getProp hp,
    Logic.run_toLength_ofNat (show len ≤ 2^53 - 1 by omega)]

theorem ArrayView.element (hv : ArrayView W s l t) (ho : s.obj? l = some o) (hk : o.kind = .array len w)
    {i : Nat} (hi : i < len) :
    ∃ v, Logic.findPropertyP s l (.ofNat i) = some (some (.data v true true true)) ∧ ValueHasType W v t := by
  obtain ⟨o', len', w', ho', hk', hlen, hel, _⟩ := hv.obj
  rw [ho] at ho'
  cases ho'
  rw [hk] at hk'
  cases hk'
  obtain ⟨v, hlv, hvt⟩ := hel i hi
  have hne : PropertyKey.ofNat i ≠ .string lengthKey := Logic.PropertyKey.ofNat_ne_lengthKey (by omega)
  exact ⟨v, Logic.findPropertyP_own ho (by simp [Obj.ownProperty?, hk, hne, hlv]), hvt⟩

theorem ArrayView.hasIndex (hv : ArrayView W s l t) (ho : s.obj? l = some o) (hk : o.kind = .array len w)
    {i : Nat} (hi : i < len) : run (Builtins.Array.hasIndex l i) s = (.ok true, s) := by
  obtain ⟨v, hf, _⟩ := hv.element ho hk hi
  simp [Builtins.Array.hasIndex, Logic.run_hasProperty ho (by simp [hk]) hf]

theorem ArrayView.getIndex (hv : ArrayView W s l t) (ho : s.obj? l = some o) (hk : o.kind = .array len w)
    {i : Nat} (hi : i < len) (call : CallFn) : ∃ v, run (Builtins.Array.getIndex call l i) s = (.ok v, s) := by
  obtain ⟨v, hf, _⟩ := hv.element ho hk hi
  have hp : Logic.getPropP s l (.ofNat i) = some v := by unfold Logic.getPropP; rw [hf]; rfl
  exact ⟨v, Logic.run_getProp hp⟩

/-- An optional Number converts to an integer without running code. -/
theorem run_integer_opt {call : CallFn} {v : Value} (hv : ValueHasType W v optNumber) (bound : Nat) :
    ∃ n, run (Builtins.Array.integer call v bound) s = (.ok n, s) := by
  obtain ⟨x, hx⟩ := run_toNumber_opt (s := s) (call := call) hv
  simp only [Builtins.Array.integer, run_bind, hx]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  rename_i _ hfin
  have hf : x.toIntegerOrInfinity.isFinite = true := by simpa using hfin
  obtain ⟨r, hr⟩ : ∃ r, x.toIntegerOrInfinity.toRat? = some r :=
    Option.isSome_iff_exists.mp (by simp [Number.toRat?, hf])
  simp [hr, run_pure]

/-- A loop over a range whose steps below its end run no code and keep an invariant. -/
theorem run_forIn_range {β : Type} (P : β → Prop) (n : Nat) (f : Nat → β → M (ForInStep β))
    (h : ∀ i acc, i < n → P acc → ∃ r, run (f i acc) s = (.ok r, s) ∧ P r.value) (init : β) (hi : P init) :
    ∃ r, run (forIn [:n] init f) s = (.ok r, s) ∧ P r := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have : ∀ (xs : List Nat), (∀ x ∈ xs, x < n) → ∀ init, P init → ∃ r, run (forIn xs init f) s = (.ok r, s) ∧ P r := by
    intro xs
    induction xs with
    | nil => intro _ init hi; exact ⟨init, rfl, hi⟩
    | cons x xs ih =>
      intro hxs init hi
      rw [List.forIn_cons, run_bind]
      obtain ⟨r, hr, hp⟩ := h x init (hxs x (by simp)) hi
      rw [hr]
      cases r with
      | done b => exact ⟨b, rfl, hp⟩
      | yield b => exact ih (fun y hy => hxs y (by simp [hy])) b hp
  refine this _ (fun x hx => ?_) init hi
  simp only [Std.Legacy.Range.size, List.mem_range'] at hx
  omega

/-- `forIn_then` for a loop over a range. -/
theorem forIn_range_then {β γ : Type} {s : State} (P : β → Prop) {n : Nat} {f : Nat → β → M (ForInStep β)}
    {init : β} {k : β → M γ} {Q : Except Abort γ × State → Prop}
    (h : ∀ i acc, i < n → P acc → ∃ r, run (f i acc) s = (.ok r, s) ∧ P r.value) (hi : P init)
    (hk : ∀ r, P r → Q (run (k r) s)) :
    Q (match run (forIn [:n] init f) s with
      | (.ok a, s') => run (k a) s'
      | (.error e, s') => (.error e, s')) := by
  obtain ⟨r, hr, hp⟩ := run_forIn_range P n f h init hi
  rw [hr]
  exact hk r hp

set_option maxRecDepth 100000 in
theorem findBuiltin_arraySearch {m : String} (h : m = "indexOf" ∨ m = "includes") :
    findBuiltin ("Array.prototype." ++ m) =
      some { name := "Array.prototype." ++ m, call := fun _ => Builtins.Array.search m } := by
  rcases h with rfl | rfl <;> rfl

/-- `indexOf` and `includes` of arrays. -/
theorem builtinOK_arraySearch {m : String} (hm : m = "indexOf" ∨ m = "includes") (t : Ty) :
    BuiltinOK ("Array.prototype." ++ m)
      (.fn [] (.array t true) [t, optNumber] none (if m = "includes" then .boolean else .number)) := by
  refine builtinOK_pure (findBuiltin_arraySearch hm) fun W s call thisV args hs hthis hargs => ?_
  obtain ⟨l, rfl, hview⟩ := ValueHasType.arrayView (σ := []) hs (by simpa using hthis)
  obtain ⟨o, len, w, ho, hk, _⟩ := hview.obj
  have hlen := hview.length ho hk call
  obtain ⟨n, hn⟩ := run_integer_opt (s := s) (call := call) (args_two hargs).2 (len + 1)
  have hk' : ∀ i, i < len → (∃ v, run (Builtins.Array.getIndex call l i) s = (.ok v, s)) ∧
      run (Builtins.Array.hasIndex l i) s = (.ok true, s) :=
    fun i hi => ⟨hview.getIndex ho hk hi call, hview.hasIndex ho hk hi⟩
  generalize hres : (if m = "includes" then Ty.boolean else Ty.number) = res
  have hfail : ValueHasType W (if m = "includes" then .bool false else .number (.ofInt (-1))) res := by
    rcases hm with rfl | rfl <;> simp [← hres, ValueHasType]
  have hfound : ∀ k, ValueHasType W (if m = "includes" then .bool true else Builtins.Array.num k) res := by
    intro k; rcases hm with rfl | rfl <;> simp [← hres, ValueHasType, Builtins.Array.num]
  rcases hm with rfl | rfl <;>
    simp only [Builtins.Array.search, Builtins.Object.toObject, run_bind, run_pure, hlen, String.reduceBEq,
      Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or, Bool.true_or,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at hfail hfound ⊢ <;>
    (by_cases h0 : len = 0
     · simp only [h0, ↓reduceIte, run_pure]; exact ⟨_, rfl, hfail, trivial⟩
     simp only [h0, ↓reduceIte, run_bind, hn]
     split
     · simp only [run_pure]; exact ⟨_, rfl, hfail, trivial⟩
     generalize (if n < 0 then (Int.ofNat len + n).toNat else min n.toNat (len - 1)) = st
     rw [run_bind]
     refine forIn_range_then (init := ((none : Option Value), ()))
       (Q := fun o => ∃ v, o = (.ok v, s) ∧ ValueHasType W v res ∧ v.Valid s)
       (fun (acc : Option Value × Unit) => ∀ v, acc.1 = some v → ValueHasType W v res ∧ v.Valid s)
       (fun i acc hi _ => ?_) (fun v h => by cases h) (fun r hr => ?_)
     · obtain ⟨⟨v, hv⟩, hh⟩ := hk' (st + i) (by omega)
       simp only [run_bind, hh, hv, ↓reduceIte]
       repeat' split
       all_goals first
         | refine ⟨_, run_pure _, fun v' hv' => ?_⟩
           simp only [ForInStep.value, Option.some.injEq] at hv'
           subst hv'
           exact ⟨by first | exact hfound 0 | exact hfound _, by simp [Builtins.Array.num, Value.Valid]⟩
         | exact ⟨_, run_pure _, fun v' hv' => by simp at hv'⟩
     · rcases h : r.1 with _ | v
       · simp only [run_pure]; exact ⟨_, rfl, hfail, trivial⟩
       · simp only [run_pure]; exact ⟨v, rfl, hr v h⟩)

/-- An optional Number converts to an integer within the bound without running code. -/
theorem run_integer_bound {call : CallFn} {v : Value} (hv : ValueHasType W v optNumber) (bound : Nat) :
    ∃ n, run (Builtins.Array.integer call v bound) s = (.ok n, s) ∧ -(bound : Int) ≤ n ∧ n ≤ bound := by
  obtain ⟨x, hx⟩ := run_toNumber_opt (s := s) (call := call) hv
  simp only [Builtins.Array.integer, run_bind, hx]
  split
  · exact ⟨0, rfl, by omega, by omega⟩
  split
  · refine ⟨_, rfl, ?_⟩
    split <;> simp only [Int.ofNat_eq_natCast] <;> omega
  rename_i _ hfin
  have hf : x.toIntegerOrInfinity.isFinite = true := by simpa using hfin
  obtain ⟨r, hr⟩ : ∃ r, x.toIntegerOrInfinity.toRat? = some r :=
    Option.isSome_iff_exists.mp (by simp [Number.toRat?, hf])
  simp only [hr, run_pure, Int.ofNat_eq_natCast]
  exact ⟨_, rfl, by omega, by omega⟩

/-- A relative index of an optional Number, normalized to the length. -/
theorem run_relativeIndex_opt {call : CallFn} {v : Value} (hv : ValueHasType W v optNumber) (len : Nat) :
    ∃ n, run (Builtins.Array.relativeIndex call v len) s = (.ok n, s) ∧ n ≤ len := by
  obtain ⟨m, hm, h1, h2⟩ := run_integer_bound (s := s) (call := call) hv len
  refine ⟨if m < 0 then ((len : Int) + m).toNat else m.toNat,
    by simp [Builtins.Array.relativeIndex, Logic.run_map, hm], ?_⟩
  split <;> omega

/-- The own `constructor` of a typed array is absent: its own keys are numeric. -/
theorem ArrayView.constructor_none (hv : ArrayView W s l t) (ho : s.obj? l = some o) :
    o.ownProperty? (.ofString "constructor") = none := by
  obtain ⟨o', len', w', ho', hk', _, _, _, _, hr⟩ := hv.obj
  rw [ho] at ho'
  cases ho'
  obtain ⟨hki, hkl⟩ := method_key (m := "constructor") (by simp)
  simp only [Obj.ownProperty?, hk']
  split
  · rename_i h; exact absurd (by simpa using h) hkl
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  obtain ⟨⟨i, hpi⟩, _⟩ := hr p.1 p.2 hp
  simp only [bne_iff_ne, ne_eq]
  intro he
  exact hki i (he ▸ hpi)

/-- ArraySpeciesCreate on a typed array: its `constructor` is the built-in `Array`, whose
`@@species` getter returns it, so a new array of the count is allocated. -/
theorem run_speciesCreate_view (hs : StoreOK W s) (hr : RealmOK W s) (hv : ArrayView W s l t) {count : Nat}
    (hc : count ≤ 2^32 - 1) (k : Nat) :
    run (Builtins.Array.speciesCreate (callFunction (k + 1)) l count) s = (.ok s.objs.size,
      { s with objs := s.objs.push (Logic.arrayPrefix s.intrinsics.arrayPrototype count []) }) := by
  obtain ⟨o, len, w, ho, hk, _, _, hp, hu, _⟩ := hv.obj
  obtain ⟨ao, f, w', e, c, fo, g, ge, gc, go, hao, hc', hf, hfk, _, hsp, hg, hgk, _⟩ := hr.arrayCtor
  have hapl : s.intrinsics.arrayPrototype < l := (hs.cells.objs l o ho).proto _ hp
  have hctor : Logic.getPropP s l (ofString "constructor") = some (.object f) := by
    unfold Logic.getPropP
    rw [show PropertyKey.string (ofString "constructor") = PropertyKey.ofString "constructor" from rfl,
      Logic.findPropertyP_proto ho (hv.constructor_none ho) (by simp [hu]) hp hapl,
      Logic.findPropertyP_own hao hc']
    rfl
  have hspecies : Logic.findPropertyP s f (.ofWellKnown .species) =
      some (some (.accessor (.object g) .undefined ge gc)) := Logic.findPropertyP_own hf hsp
  have hgetter : run (callFunction (k + 1) (.object g) (.object f) []) s = (.ok (.object f), s) := by
    simp [callFunction, run_bind, Logic.run_getObj hg, hgk]; rfl
  have hspec : run (getProp (callFunction (k + 1)) f (.ofWellKnown .species)) s = (.ok (.object f), s) := by
    simp [getProp, objGet, run_bind, Logic.run_findProperty hspecies, propertyValue, hgetter]
  simp [Builtins.Array.speciesCreate, Builtins.Array.isArrayValue, Builtins.Array.isArrayConstructor,
    Builtins.Array.isConstructorValue, run_bind, Logic.run_getObj ho, hk,
    Logic.run_getProp (call := callFunction (k + 1)) hctor, hspec, Logic.run_getObj hf, hfk,
    Builtins.Array.arrayCreate, Builtins.Array.arrayCreateWith, JS.intrinsics,
    show ¬ count > 4294967295 by omega, Logic.run_allocObj, Logic.arrayPrefix]
  rfl

/-- ArraySpeciesCreate on a typed array without fuel for the `@@species` getter. -/
theorem run_speciesCreate_zero (hs : StoreOK W s) (hr : RealmOK W s) (hv : ArrayView W s l t) (count : Nat) :
    run (Builtins.Array.speciesCreate (callFunction 0) l count) s = (.error .outOfFuel, s) := by
  obtain ⟨o, len, w, ho, hk, _, _, hp, hu, _⟩ := hv.obj
  obtain ⟨ao, f, w', e, c, fo, g, ge, gc, go, hao, hc', hf, hfk, _, hsp, hg, hgk, _⟩ := hr.arrayCtor
  have hapl : s.intrinsics.arrayPrototype < l := (hs.cells.objs l o ho).proto _ hp
  have hctor : Logic.getPropP s l (ofString "constructor") = some (.object f) := by
    unfold Logic.getPropP
    rw [show PropertyKey.string (ofString "constructor") = PropertyKey.ofString "constructor" from rfl,
      Logic.findPropertyP_proto ho (hv.constructor_none ho) (by simp [hu]) hp hapl,
      Logic.findPropertyP_own hao hc']
    rfl
  have hspecies : Logic.findPropertyP s f (.ofWellKnown .species) =
      some (some (.accessor (.object g) .undefined ge gc)) := Logic.findPropertyP_own hf hsp
  have hsp0 : run (getProp (callFunction 0) f (.ofWellKnown .species)) s = (.error .outOfFuel, s) := by
    simp [getProp, objGet, run_bind, Logic.run_findProperty hspecies, propertyValue, callFunction, run_throw]
  simp [Builtins.Array.speciesCreate, Builtins.Array.isArrayValue, run_bind, Logic.run_getObj ho, hk,
    Logic.run_getProp (call := callFunction 0) hctor, hsp0]

/-- A call outcome from a step that keeps the environment records. -/
theorem CallOutcome.of_step {W' : StoreTy} {s' : State} {env : EnvLoc} {sm : Summary} {inits : List String}
    {v : Value} {τ : Ty} (hst : Step W s W' s' env sm inits) (he : s'.envs = s.envs)
    (hv : ValueHasType W' v τ) (hvv : v.Valid s') : CallOutcome W s τ (.ok v, s') :=
  ⟨W', hst.ext, ⟨hst.newObjs, hst.newEnvs⟩, hst.ok, hst.preserves,
    fun l _ _ _ e e' _ _ _ h h' => by
      rw [show s'.env? l = s.env? l by simp [State.env?, he], h] at h'
      cases h'; rfl, hv, hvv⟩

/-- The value of an element of an object, or `undefined`. -/
def elemVal (o : Obj) (i : Nat) : Value :=
  match o.props.lookup (.ofNat i) with
  | some (.data v ..) => v
  | _ => .undefined

theorem elemVal_eq {v : Value} {i : Nat} (h : o.props.lookup (.ofNat i) = some (.data v true true true)) :
    elemVal o i = v := by
  simp [elemVal, h]

/-- `slice` of arrays. -/
theorem builtinOK_slice (t : Ty) :
    BuiltinOK "Array.prototype.slice" (.fn [] (.array t true) [optNumber, optNumber] none (.array t false)) := by
  intro tps recv ps rest res σ hF hσ W s k l₀ o₀ thisV args hs hr ho₀ hk₀ hthis _ hargs _
  simp only [Ty.fn.injEq] at hF
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
  have := typed_fn_nil hσ
  subst this
  simp only [Ty.subst_nil, Option.map_none, List.map_id'] at hthis hargs ⊢
  cases k with
  | zero => exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
  show CallOutcome W s (.array t false) (run (callFunction (k + 1) (.object l₀) thisV args) s) ∧
    KeepsClosures s (run (callFunction (k + 1) (.object l₀) thisV args) s)
  rw [run_callFunction_builtin ho₀ hk₀ Logic.findBuiltin_slice]
  obtain ⟨l, rfl, hview⟩ := ValueHasType.arrayView (σ := []) hs (by simpa using hthis)
  rw [Ty.subst_nil] at hview
  obtain ⟨o, len, w, ho, hk, hlen32, hel, _⟩ := hview.obj
  have hlen := hview.length ho hk (callFunction k)
  obtain ⟨ha, hb⟩ := args_two hargs
  obtain ⟨start, hstart, hst⟩ := run_relativeIndex_opt (s := s) (call := callFunction k) ha len
  obtain ⟨stop, hstop, hsp⟩ : ∃ stop, run (if (arg args 1 == .undefined) = true then pure len
      else Builtins.Array.relativeIndex (callFunction k) (arg args 1) len) s = (.ok stop, s) ∧ stop ≤ len := by
    split
    · exact ⟨len, rfl, Nat.le_refl _⟩
    · exact run_relativeIndex_opt hb len
  generalize hcount : stop - start = count
  have hc : count ≤ 2^32 - 1 := by omega
  cases k with
  | zero =>
    have hz : run (Builtins.Array.slice (callFunction 0) (.object l) args) s = (.error .outOfFuel, s) := by
      simp only [Builtins.Array.slice, Builtins.Object.toObject, run_bind, run_pure, hlen, hstart]
      by_cases hu : (arg args 1 == Value.undefined) = true
      · simp only [hu, ↓reduceIte, run_pure, Prod.mk.injEq, Except.ok.injEq] at hstop ⊢
        obtain ⟨rfl, -⟩ := hstop
        simp [run_bind, run_speciesCreate_zero hs hr hview]
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hstop ⊢
        rw [run_bind, hstop]
        simp [run_bind, run_speciesCreate_zero hs hr hview]
    rw [hz]
    exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
  let vals := (List.range len).map (elemVal o)
  have hvlen : vals.length = len := by simp [vals]
  have hvals : ∀ j (hj : j < len), ∃ v, o.props.lookup (.ofNat j) = some (.data v true true true) ∧
      vals[j]'(by omega) = v ∧ ValueHasType W v t := by
    intro j hj
    obtain ⟨v, hv, hvt⟩ := hel j hj
    exact ⟨v, hv, by simp [vals, elemVal_eq hv], hvt⟩
  let ap := s.intrinsics.arrayPrototype
  let part : Nat → List Value := fun i => (vals.drop start).take i
  have hpart_len : ∀ i, i ≤ count → (part i).length = i := by
    intro i hi; simp [part]; omega
  let st : Nat → State := fun i => { s with objs := s.objs.push (Logic.arrayPrefix ap count (part i)) }
  have hl := Logic.lt_of_obj? ho
  have hloop : ∀ i, i < count → run ((fun i (_ : PUnit.{1}) => do
      if ← Builtins.Array.hasIndex l (start + i) then
        Builtins.Array.createIndex (callFunction (k + 1)) s.objs.size i
          (← Builtins.Array.getIndex (callFunction (k + 1)) l (start + i))
      pure (ForInStep.yield PUnit.unit) : Nat → PUnit → M (ForInStep PUnit)) (0 + i) ⟨⟩) (st i) =
      (.ok (.yield ⟨⟩), st (i + 1)) := by
    intro i hi
    have hlt : start + i < len := by omega
    have hr' : IterOnly s (st i) s.objs.size := IterOnly.push (fun _ h => by simp [Logic.arrayPrefix] at h) _
    have hvi := hview.iterOnly hr' (Nat.ne_of_lt hl)
    have hoi : (st i).obj? l = some o := by rw [hr'.objs l hl (Nat.ne_of_lt hl)]; exact ho
    obtain ⟨v, hv, hvv, _⟩ := hvals (start + i) hlt
    have hfind : Logic.findPropertyP (st i) l (.ofNat (start + i)) = some (some (.data v true true true)) := by
      have hne : PropertyKey.ofNat (start + i) ≠ .string lengthKey :=
        Logic.PropertyKey.ofNat_ne_lengthKey (by omega)
      exact Logic.findPropertyP_own hoi (by simp [Obj.ownProperty?, hk, hne, hv])
    have hget : Logic.getPropP (st i) l (.ofNat (start + i)) = some v := by
      unfold Logic.getPropP; rw [hfind]; rfl
    have hN : (st i).obj? s.objs.size = some (Logic.arrayPrefix ap count (part i)) := by
      simp [st, State.obj?]
    have hcr := Logic.run_createDataProperty_next (call := callFunction (k + 1)) (v := v) hN
      (by rw [hpart_len i (by omega)]; omega)
    rw [hpart_len i (by omega), show max count (i + 1) = count by omega] at hcr
    have hpart : part i ++ [v] = part (i + 1) := by
      simp only [part]
      rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
      simp [← hvv]
    rw [hpart] at hcr
    simp only [Nat.zero_add, run_bind, Builtins.Array.hasIndex,
      Logic.run_hasProperty hoi (by simp [hk]) hfind, run_pure, Option.isSome_some, ↓reduceIte, Builtins.Array.getIndex,
      Logic.run_getProp hget, Builtins.Array.createIndex, createDataPropertyOrThrow, hcr]
    simp [st, Array.set!_eq_setIfInBounds, Logic.push_setIfInBounds]
  have hsc : run (Builtins.Array.speciesCreate (callFunction (k + 1)) l count) s = (.ok s.objs.size, st 0) := by
    rw [run_speciesCreate_view hs hr hview hc]
    simp [st, part, ap]
  have hend : run (objSet (callFunction (k + 1)) s.objs.size (.string lengthKey)
      (.number (.ofNat count)) (.object s.objs.size)) (st count) = (.ok true, st count) :=
    Logic.run_objSet_length_same (p := ap) (vals := part count) (by simp [st, State.obj?]) (by omega)
  have hrun : run (do
        let a ← Builtins.Array.speciesCreate (callFunction (k + 1)) l count
        forIn [:count] PUnit.unit (fun i (_ : PUnit.{1}) => do
          if ← Builtins.Array.hasIndex l (start + i) then
            Builtins.Array.createIndex (callFunction (k + 1)) a i
              (← Builtins.Array.getIndex (callFunction (k + 1)) l (start + i))
          pure (ForInStep.yield PUnit.unit))
        Builtins.Array.setLength (callFunction (k + 1)) a count
        pure (Value.object a)) s = (.ok (.object s.objs.size), st count) := by
    rw [run_bind_ok hsc, Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rw [run_bind_ok (Logic.run_forIn_range' _ count 0 st hloop)]
    simp [Builtins.Array.setLength, Builtins.Object.set, run_bind, hend]
  have hrun' : run (Builtins.Array.slice (callFunction (k + 1)) (.object l) args) s =
      (.ok (.object s.objs.size), st count) := by
    simp only [Builtins.Array.slice, Builtins.Object.toObject, run_bind, run_pure, hlen, hstart]
    by_cases hu : (arg args 1 == Value.undefined) = true
    · simp only [hu, ↓reduceIte, run_pure, Prod.mk.injEq, Except.ok.injEq] at hstop ⊢
      obtain ⟨rfl, -⟩ := hstop
      simpa [run_bind, hcount] using hrun
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hstop ⊢
      rw [run_bind, hstop]
      simpa [hcount] using hrun
  rw [hrun']
  have hdense : st count = { s with objs := s.objs.push (Logic.denseArray ap (part count)) } := by
    simp only [st, Logic.denseArray, hpart_len count (Nat.le_refl _)]
  have hpl : (part count).length ≤ 2^32 - 1 := by rw [hpart_len count (Nat.le_refl _)]; exact hc
  have hpt : ∀ v ∈ part count, ValueHasType W v t ∧ v.Valid s := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj' : start + j < len := by
      have := hpart_len count (Nat.le_refl _); simp [part] at hj; omega
    obtain ⟨v', hv', hvv', hvt⟩ := hvals (start + j) hj'
    have heq : (part count)[j] = v' := by simp [part, ← hvv']
    rw [heq]
    exact ⟨hvt, (hs.cells.objs l o ho).props (.ofNat (start + j), .data v' true true true)
      (lookup_mem_beq hv')⟩
  rw [hdense]
  have hcells := cells_dense hs hr hpl fun v hv => (hpt v hv).2
  have hok : ObjOK (W.withObj s.objs.size (.array t)) { s with objs := s.objs.push (Logic.denseArray ap (part count)) }
      (Logic.denseArray ap (part count)) (.array t) :=
    ObjOK.dense_array hpl fun v hv => ValueHasType.mono (StoreTy.withObj_ext hs.objs_none) _ (hpt v hv).1
  have hstep : Step W s _ _ s.globalEnv {} [] :=
    Step.alloc_storage hs hcells (fun _ h => by simp [Logic.denseArray, Logic.arrayPrefix] at h) rfl hok
  refine ⟨CallOutcome.of_step hstep rfl ⟨_, .array t, rfl, by simp [StoreTy.withObj], sub_refl _⟩
    (by simp [Value.Valid]), ?_⟩
  exact ClosuresFrom.push s _ (fun _ h => by simp [Logic.denseArray, Logic.arrayPrefix] at h)

end reads

end JS.Types
