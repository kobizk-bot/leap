import JS.Types.Safety.ArrayLib
import JS.Types.Safety.Put

/-!
# The contract of `push`

`push` on a typed array writes each argument at the next key: below the array-index range it
appends an element and grows the length, beyond it creates or replaces an ordinary property;
then it sets the length, which past the array-index range throws a RangeError. The array keeps its
storage type.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw)
open _root_.JS.JSString (ofString)

section keys

theorem ofNat_injective {i j : Nat} (h : PropertyKey.ofNat i = .ofNat j) : i = j := by
  have hi := JSString.decimalValue_ofNat i
  simp only [PropertyKey.ofNat, PropertyKey.string.injEq] at h
  rw [h, JSString.decimalValue_ofNat j] at hi
  exact (Option.some.inj hi).symm

theorem isArrayIndex?_ofNat_large {i : Nat} (h : 2^32 - 1 ≤ i) : (PropertyKey.ofNat i).isArrayIndex? = none := by
  simp [PropertyKey.ofNat, PropertyKey.isArrayIndex?, JSString.isArrayIndex?, JSString.decimalValue_ofNat,
    show ¬ i < 2^32 - 1 by omega]

theorem ofNat_ne_length (i : Nat) : PropertyKey.ofNat i ≠ .string lengthKey := by
  intro h
  have hi := JSString.decimalValue_ofNat i
  simp only [PropertyKey.ofNat, PropertyKey.string.injEq] at h
  rw [h, show JSString.decimalValue lengthKey.units 0 = none by decide] at hi
  cases hi

theorem toUint32Nat_ofNat_mod {n : Nat} (h : n ≤ 2^53) : Number.toUint32Nat (.ofNat n) = n % 2^32 := by
  unfold Number.toUint32Nat
  rw [Number.toRat?_ofNat h]
  simp [Number.ratTrunc]
  omega

end keys

/-- The array with the property `k` appended, holding `v`. -/
def appendProp (o : Obj) (k : PropertyKey) (v : Value) : Obj := { o with props := o.props ++ [(k, .data v)] }

/-- The array with its length set to `n`. -/
def withLength (o : Obj) (n : Nat) : Obj := { o with kind := .array n true }

/-- The object with the value of its property `k` replaced by `v`. -/
def replaceProp (o : Obj) (k : PropertyKey) (v : Value) : Obj := { o with props := setValue o.props k (.data v) }

section set

variable {s : State} {l : Loc} {o : Obj} {call : CallFn} {v : Value}

/-- [[Set]] of a key that the array lacks and below the array-index range at its length: an
appended element, and the length grown. -/
theorem run_set_append {n : Nat} (ho : s.obj? l = some o) (hk : o.kind = .array n true) (hn : n < 2^32 - 1)
    (hu : o.unmodelled = []) (he : o.extensible = true) (hlook : o.props.lookup (.ofNat n) = none)
    (hfind : Logic.findPropertyP s l (.ofNat n) = some none) :
    run (Builtins.Object.set call l (.ofNat n) v) s =
      (.ok (), { s with objs := s.objs.set! l (withLength (appendProp o (.ofNat n) v) (n + 1)) }) := by
  have hl := Logic.lt_of_obj? ho
  have hown : o.ownProperty? (.ofNat n) = none := by simp [Obj.ownProperty?, hk, ofNat_ne_length, hlook]
  simp only [Builtins.Object.set, run_bind, Logic.run_objSet_nonNamespace ho (by simp [hk]), Logic.run_findProperty hfind]
  simp [setWithOwnDescriptor, getOwnProperty?, run_bind, Logic.run_getObj ho, hu, hown, createDataProperty,
    defineOwnProperty, hk, ofNat_ne_length, Logic.PropertyKey.isArrayIndex?_ofNat hn, defineInProps, hlook,
    validateAndApply, Descriptor.ofValue, Property.toDescriptor, Descriptor.isAccessor, he, setObj, modifyObj,
    Logic.run_map]
  rw [Logic.run_getObj (by simp [State.obj?, hl]; rfl)]
  simp [appendProp, withLength, Array.setIfInBounds_setIfInBounds, he, hu]

/-- [[Set]] of a key beyond the array-index range that the array lacks: an appended property. -/
theorem run_set_new {i n : Nat} (ho : s.obj? l = some o) (hk : o.kind = .array n true) (hi : 2^32 - 1 ≤ i)
    (hu : o.unmodelled = []) (he : o.extensible = true) (hlook : o.props.lookup (.ofNat i) = none)
    (hfind : Logic.findPropertyP s l (.ofNat i) = some none) :
    run (Builtins.Object.set call l (.ofNat i) v) s =
      (.ok (), { s with objs := s.objs.set! l (appendProp o (.ofNat i) v) }) := by
  have hown : o.ownProperty? (.ofNat i) = none := by simp [Obj.ownProperty?, hk, ofNat_ne_length, hlook]
  simp only [Builtins.Object.set, run_bind, Logic.run_objSet_nonNamespace ho (by simp [hk]), Logic.run_findProperty hfind]
  simp [setWithOwnDescriptor, getOwnProperty?, run_bind, Logic.run_getObj ho, hu, hown, createDataProperty,
    defineOwnProperty, hk, ofNat_ne_length, isArrayIndex?_ofNat_large hi, defineInProps, hlook,
    validateAndApply, Descriptor.ofValue, Property.toDescriptor, Descriptor.isAccessor, he, setObj,
    Logic.run_map, appendProp]

/-- [[Set]] of a key beyond the array-index range that the array has: its value replaced. -/
theorem run_set_replace {i n : Nat} {v₀ : Value} (ho : s.obj? l = some o) (hk : o.kind = .array n true)
    (hi : 2^32 - 1 ≤ i) (hu : o.unmodelled = []) (hlook : o.props.lookup (.ofNat i) = some (.data v₀)) :
    run (Builtins.Object.set call l (.ofNat i) v) s =
      (.ok (), { s with objs := s.objs.set! l (replaceProp o (.ofNat i) v) }) := by
  have hown : o.ownProperty? (.ofNat i) = some (.data v₀) := by
    simp [Obj.ownProperty?, hk, ofNat_ne_length, hlook]
  have hfind := Logic.findPropertyP_own (k := .ofNat i) ho hown
  simp only [Builtins.Object.set, run_bind, Logic.run_objSet_nonNamespace ho (by simp [hk]), Logic.run_findProperty hfind]
  simp [setWithOwnDescriptor, getOwnProperty?, run_bind, Logic.run_getObj ho, hu, hown, defineOwnProperty, hk,
    ofNat_ne_length, isArrayIndex?_ofNat_large hi, defineInProps, hlook, validateAndApply_value, setObj,
    setValue, Logic.run_map, replaceProp]

end set

section loop

variable {W : StoreTy} {s₀ : State} {s : State} {l ap : Loc} {t : Ty} {call : CallFn}

/-- The array at `l` after writing the keys before `m` of `push`: its length is `m` capped at the
array-index range, it has every element below the length, and its own properties are numeric
keys below the length or beyond the index range, holding valid values of the element type. -/
def PushInv (W : StoreTy) (s₀ : State) (ap : Loc) (t : Ty) (m : Nat) (o : Obj) : Prop :=
  o.kind = .array (min m (2^32 - 1)) true ∧ o.proto = some ap ∧ o.extensible = true ∧ o.unmodelled = [] ∧
  (∀ j < min m (2^32 - 1), ∃ v, o.props.lookup (.ofNat j) = some (.data v)) ∧
  ∀ k p, (k, p) ∈ o.props → (∃ j, k = .ofNat j ∧ (j < min m (2^32 - 1) ∨ 2^32 - 1 ≤ j)) ∧
    ∃ v, p = .data v ∧ ValueHasType W v t ∧ v.Valid s₀

theorem lookup_none_of_inv {m : Nat} {o : Obj} (h : PushInv W s₀ ap t m o) (hm : m < 2^32 - 1) :
    o.props.lookup (.ofNat m) = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  obtain ⟨⟨j, hj, hb⟩, _⟩ := h.2.2.2.2.2 p.1 p.2 hp
  simp only [bne_iff_ne, ne_eq]
  intro he
  rw [← he] at hj
  have := ofNat_injective hj
  omega

/-- One write of `push`, at the key `m`. -/
theorem run_push_step {m : Nat} {o : Obj} {v : Value} (ho : s.obj? l = some o) (hinv : PushInv W s₀ ap t m o)
    (hchain : ∀ i, Logic.findPropertyP s ap (.ofNat i) = some none) (hapl : ap < l)
    (hv : ValueHasType W v t) (hvv : v.Valid s₀) :
    ∃ o', run (Builtins.Array.putIndex call l m v) s = (.ok (), { s with objs := s.objs.set! l o' }) ∧
      PushInv W s₀ ap t (m + 1) o' := by
  obtain ⟨hk, hp, he, hu, hel, hr⟩ := hinv
  have hfind : ∀ i, o.props.lookup (.ofNat i) = none → Logic.findPropertyP s l (.ofNat i) = some none := by
    intro i hi
    rw [Logic.findPropertyP_proto ho (by simp [Obj.ownProperty?, hk, ofNat_ne_length, hi]) (by simp [hu]) hp hapl]
    exact hchain i
  by_cases hm : m < 2^32 - 1
  · have hmin : min m (2^32 - 1) = m := by omega
    rw [hmin] at hk hel hr
    have hlook : o.props.lookup (.ofNat m) = none :=
      lookup_none_of_inv ⟨by rw [hmin]; exact hk, hp, he, hu, by rw [hmin]; exact hel, by rw [hmin]; exact hr⟩ hm
    refine ⟨_, run_set_append ho hk hm hu he hlook (hfind m hlook), ?_⟩
    have hmin' : min (m + 1) (2^32 - 1) = m + 1 := by omega
    refine ⟨by simp [withLength, hmin'], hp, he, hu, fun j hj => ?_, fun k p hkp => ?_⟩
    · simp only [withLength, appendProp, lookup_append_new hlook]
      by_cases hjm : j = m
      · subst hjm; simp
      · split
        · rename_i h; exact absurd (ofNat_injective h) hjm
        · exact hel j (by omega)
    · simp only [withLength, appendProp, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hkp
      rcases hkp with hkp | ⟨rfl, rfl⟩
      · obtain ⟨⟨j, hj, hb⟩, rest⟩ := hr k p hkp
        exact ⟨⟨j, hj, by omega⟩, rest⟩
      · exact ⟨⟨m, rfl, by omega⟩, v, rfl, hv, hvv⟩
  · have hmin : min m (2^32 - 1) = 2^32 - 1 := by omega
    have hmin' : min (m + 1) (2^32 - 1) = 2^32 - 1 := by omega
    rw [hmin] at hk hel hr
    cases hlook : o.props.lookup (.ofNat m) with
    | none =>
      refine ⟨_, run_set_new ho hk (by omega) hu he hlook (hfind m hlook), ?_⟩
      refine ⟨by rw [hmin']; exact hk, hp, he, hu, fun j hj => ?_, fun k p hkp => ?_⟩
      · rw [hmin'] at hj
        simp only [appendProp, lookup_append_new hlook]
        split
        · rename_i h; have := ofNat_injective h; omega
        · exact hel j hj
      · simp only [appendProp, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hkp
        rw [hmin']
        rcases hkp with hkp | ⟨rfl, rfl⟩
        · exact hr k p hkp
        · exact ⟨⟨m, rfl, by omega⟩, v, rfl, hv, hvv⟩
    | some p₀ =>
      obtain ⟨_, v₀, rfl, _⟩ := hr _ _ (lookup_mem_beq hlook)
      refine ⟨_, run_set_replace ho hk (by omega) hu hlook, ?_⟩
      refine ⟨by rw [hmin']; exact hk, hp, he, hu, fun j hj => ?_, fun k p hkp => ?_⟩
      · rw [hmin'] at hj
        simp only [replaceProp, lookup_setValue]
        split
        · rename_i h; have := ofNat_injective h; omega
        · exact hel j hj
      · simp only [replaceProp] at hkp
        rw [hmin']
        obtain ⟨p₁, hp₁⟩ := mem_setValue_key hkp
        rcases mem_setValue hkp with rfl | hkp'
        · exact ⟨(hr k p₁ hp₁).1, v, rfl, hv, hvv⟩
        · exact hr k p hkp'

end loop

section loop2

variable {W : StoreTy} {s₀ : State} {l ap : Loc} {t : Ty} {call : CallFn}

theorem set_set (s : State) (l : Loc) (o o' : Obj) :
    ({ ({ s with objs := s.objs.set! l o } : State) with objs := (s.objs.set! l o).set! l o' } : State) =
      { s with objs := s.objs.set! l o' } := by
  simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]

/-- The writes of `push` from the key `len + a`, keeping the invariant. -/
theorem run_push_writes {len : Nat} {args : List Value} (hl : l < s₀.objs.size)
    (hchain : ∀ o i, Logic.findPropertyP { s₀ with objs := s₀.objs.set! l o } ap (.ofNat i) = some none)
    (hapl : ap < l) (hargs : ∀ i < args.length, ValueHasType W (arg args i) t ∧ (arg args i).Valid s₀) :
    ∀ (c a : Nat) (o : Obj), a + c ≤ args.length → PushInv W s₀ ap t (len + a) o →
    ∃ o', run (forIn (List.range' a c) PUnit.unit fun i (_ : PUnit) => do
        Builtins.Array.putIndex call l (len + i) (arg args i)
        pure (ForInStep.yield PUnit.unit)) { s₀ with objs := s₀.objs.set! l o } =
      (.ok PUnit.unit, { s₀ with objs := s₀.objs.set! l o' }) ∧ PushInv W s₀ ap t (len + a + c) o'
  | 0, a, o, _, h => ⟨o, rfl, by simpa using h⟩
  | c + 1, a, o, hac, h => by
    have ho : ({ s₀ with objs := s₀.objs.set! l o } : State).obj? l = some o := by
      simp [State.obj?, hl]
    obtain ⟨o₁, hrun₁, h₁⟩ := run_push_step (call := call) ho h (hchain o) hapl (hargs a (by omega)).1
      (hargs a (by omega)).2
    obtain ⟨o₂, hrun₂, h₂⟩ := run_push_writes hl hchain hapl hargs c (a + 1) o₁ (by omega)
      (by simpa [Nat.add_assoc] using h₁)
    refine ⟨o₂, ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using h₂⟩
    rw [set_set] at hrun₁
    rw [List.range'_succ, List.forIn_cons, run_bind, run_bind, hrun₁]
    exact hrun₂

/-- [[Set]] of an array's `length` to its own length changes nothing. -/
theorem run_setLength_same {s : State} {o : Obj} {n : Nat} (ho : s.obj? l = some o)
    (hk : o.kind = .array n true) (hu : o.unmodelled = []) (hn : n < 2^32) :
    run (Builtins.Array.setLength call l n) s = (.ok (), s) := by
  have hu32 := Number.toUint32Nat_ofNat hn
  have he := Number.equal_ofNat (a := n) (b := n) (by omega) (by omega)
  have hown : o.ownProperty? (.string lengthKey) = some (.data (.number (.ofNat n)) true false false) := by
    simp [Obj.ownProperty?, hk]
  have hf := Logic.findPropertyP_own ho hown
  have hoeq : ({ kind := .array n true, props := o.props, proto := o.proto, extensible := o.extensible } : Obj) = o := by
    cases o; simp_all
  have hset : s.objs.setIfInBounds l
      { kind := .array n true, props := o.props, proto := o.proto, extensible := o.extensible } = s.objs := by
    rw [hoeq]; exact Logic.setIfInBounds_self ho
  simp [Builtins.Array.setLength, Builtins.Object.set, Logic.run_objSet_nonNamespace ho (by simp [hk]), setWithOwnDescriptor, run_bind,
    Logic.run_findProperty hf, getOwnProperty?, Logic.run_getObj ho, hown, hu, defineOwnProperty, hk,
    arraySetLength, hu32, he, validateAndApply, Descriptor.isAccessor, Descriptor.isData, setObj,
    Id.run, toNumber, hset, Logic.run_map]

/-- [[Set]] of an array's `length` past the array-index range throws a RangeError. -/
theorem run_setLength_large {s : State} {o : Obj} {n : Nat} (ho : s.obj? l = some o)
    (hk : o.kind = .array (2^32 - 1) true) (hu : o.unmodelled = []) (hn : 2^32 ≤ n) (hn' : n ≤ 2^53) :
    run (Builtins.Array.setLength call l n) s = run (throwError .range "Invalid array length" : M Unit) s := by
  have hu32 := toUint32Nat_ofNat_mod hn'
  have he := Number.equal_ofNat (a := n % 2^32) (b := n) (by omega) hn'
  have hne : (n % 2^32 = n) = False := by simp; omega
  have hown : o.ownProperty? (.string lengthKey) = some (.data (.number (.ofNat (2^32 - 1))) true false false) := by
    simp [Obj.ownProperty?, hk]
  have hf := Logic.findPropertyP_own ho hown
  simp [Builtins.Array.setLength, Builtins.Object.set, Logic.run_objSet_nonNamespace ho (by simp [hk]), setWithOwnDescriptor, run_bind,
    Logic.run_findProperty hf, getOwnProperty?, Logic.run_getObj ho, hown, hu, defineOwnProperty, hk,
    arraySetLength, hu32, he, hne, toNumber, run_throwError]

end loop2

section contract

variable {W : StoreTy} {s : State}

/-- A call outcome that throws a valid value after a step that keeps the environment records. -/
theorem CallOutcome.of_throw {W' : StoreTy} {s' : State} {env : EnvLoc} {sm : Summary} {inits : List String}
    {v : Value} {τ : Ty} (hst : Step W s W' s' env sm inits) (he : s'.envs = s.envs) (hvv : v.Valid s') :
    CallOutcome W s τ (.error (.throw v), s') :=
  ⟨W', hst.ext, ⟨hst.newObjs, hst.newEnvs⟩, hst.ok, hst.preserves,
    fun l _ _ _ e e' _ _ _ h h' => by
      rw [show s'.env? l = s.env? l by simp [State.env?, he], h] at h'
      cases h'; rfl, hvv⟩

/-- A native error thrown after a step that keeps the environment records. -/
theorem push_throwError {W' : StoreTy} {s' : State} {env : EnvLoc} {τ : Ty} (hs : StoreOK W s)
    (henv : ∃ e, s.env? env = some e) (hst : Step W s W' s' env {} []) (he : s'.envs = s.envs)
    (hr : RealmOK W' s') (hcl : ClosuresFrom s s') (kind : ErrorKind) (msg : String) :
    CallOutcome W s τ (run (throwError kind msg : M Value) s') ∧ KeepsClosures s (run (throwError kind msg : M Value) s') := by
  rw [run_throwError]
  have h₂ : Step W' s' W' { s' with objs := s'.objs.push (errorObj s'.intrinsics kind) } env {} [] :=
    (Grows.push s' _).step hst.ok (cells_pushError hst.ok hr kind)
      (ClosuresFrom.push s' _ (fun _ h => by simp [errorObj] at h)) env {} []
  refine ⟨CallOutcome.of_throw (Step.trans hs henv hst h₂) (by simp [he]) (by simp [Value.Valid]), ?_⟩
  intro l o c ho hk
  simp only [Logic.obj?_pushObj] at ho
  split at ho
  · cases ho; simp [errorObj] at hk
  · exact hcl l o c ho hk

theorem ArgsHaveTypes.rest_get {τ : Ty} : ∀ {args : List Value}, ArgsHaveTypes W args [] (some τ) →
    ∀ i < args.length, ValueHasType W (arg args i) τ ∧ arg args i ∈ args
  | [], _, i, hi => absurd hi (by simp)
  | a :: as, h, i, hi => by
    cases i with
    | zero => exact ⟨h.1, by simp [arg]⟩
    | succ i =>
      obtain ⟨h₁, h₂⟩ := ArgsHaveTypes.rest_get h.2 i (by simpa using hi)
      exact ⟨by simpa [arg] using h₁, List.mem_cons_of_mem _ (by simpa [arg] using h₂)⟩

/-- `push` of arrays. -/
theorem builtinOK_push (t : Ty) :
    BuiltinOK "Array.prototype.push" (.fn [] (.array t false) [] (some t) .nat) := by
  intro tps recv ps rest res σ hF hσ W s k l₀ o₀ thisV args hs hr ho₀ hk₀ hthis _ hargs hav
  simp only [Ty.fn.injEq] at hF
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
  have := typed_fn_nil hσ
  subst this
  simp only [Ty.subst_nil, Option.map_some, List.map_nil] at hthis hargs ⊢
  cases k with
  | zero => exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
  show CallOutcome W s .nat (run (callFunction (k + 1) (.object l₀) thisV args) s) ∧
    KeepsClosures s (run (callFunction (k + 1) (.object l₀) thisV args) s)
  rw [run_callFunction_builtin ho₀ hk₀ Logic.findBuiltin_push]
  obtain ⟨l, d, rfl, hd, hview⟩ := hthis
  obtain ⟨o, ho, hok⟩ := hs.objs l d hd
  obtain ⟨genv, hgenv⟩ : ∃ e, s.env? s.globalEnv = some e := by
    obtain ⟨_, e, he, _⟩ := hs.envs _ _ hr.globalTy
    exact ⟨e, he⟩
  cases d with
  | array t' =>
    simp only [ObjTy.view, sub, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
      Bool.and_eq_true] at hview
    have hsub := hview.2
    obtain ⟨⟨len, hk, hlen, hel⟩, hp, he, hu, hrest⟩ := hok
    have hlenwf : len ≤ 2^32 - 1 := by
      have := (hs.cells.objs l o ho).kind
      rw [hk] at this
      exact this
    have hlength : run (Builtins.Object.lengthOfArrayLike (callFunction k) l) s = (.ok len, s) := by
      have hpl : Logic.getPropP s l (.string lengthKey) = some (.number (.ofNat len)) := by
        unfold Logic.getPropP
        rw [Logic.findPropertyP_own ho (p := .data (.number (.ofNat len)) true false false)
          (by simp [Obj.ownProperty?, hk])]
        rfl
      simp [Builtins.Object.lengthOfArrayLike, run_bind, Logic.run_getProp hpl,
        Logic.run_toLength_ofNat (show len ≤ 2^53 - 1 by omega)]
    have hargt : ∀ i < args.length, ValueHasType W (arg args i) t' ∧ (arg args i).Valid s := by
      intro i hi
      obtain ⟨h, hmem⟩ := hargs.rest_get i hi
      exact ⟨h.of_subtype hsub, hav _ hmem⟩
    by_cases hbig : len + args.length > 9007199254740991
    · have hpush : run (Builtins.Array.push (callFunction k) (.object l) args) s =
          run (throwError .type "Invalid array-like length" : M Value) s := by
        simp only [Builtins.Array.push, Builtins.Object.toObject, run_bind, run_pure, hlength]
        split
        · simp [run_bind, run_throwError]
        · contradiction
      rw [hpush]
      exact push_throwError hs ⟨genv, hgenv⟩ (Step.refl hs s.globalEnv {} []) rfl hr
        (fun _ o' _ h hk => ⟨o', h, hk⟩) .type _
    have hpush : run (Builtins.Array.push (callFunction k) (.object l) args) s =
        run (do
          forIn [:args.length] PUnit.unit fun i (_ : PUnit) => do
            Builtins.Array.putIndex (callFunction k) l (len + i) (arg args i)
            pure (ForInStep.yield PUnit.unit)
          Builtins.Array.setLength (callFunction k) l (len + args.length)
          pure (Builtins.Array.num (len + args.length))) s := by
      simp only [Builtins.Array.push, Builtins.Object.toObject, run_bind, run_pure, hlength]
      split
      · contradiction
      · simp only [run_bind, run_pure]
    rw [hpush]
    have hlsto : ∀ l' ∈ libraryObjects s, l' ≠ l := by
      rintro l' hl' rfl
      have := hr.storage l' hl' _ hd
      simp [ObjTy.storage] at this
    obtain ⟨ao, hao, happ, _⟩ := hr.arrayProto
    obtain ⟨oo, hoo, hoop, _⟩ := hr.objectProto
    have hapl : s.intrinsics.arrayPrototype < l := (hs.cells.objs l o ho).proto _ hp
    have hopa : s.intrinsics.objectPrototype < s.intrinsics.arrayPrototype := (hs.cells.objs _ ao hao).proto _ happ
    have hanat := hr.natKeys _ (by simp) ao hao
    have honat := hr.natKeys _ (by simp) oo hoo
    have hane := hlsto s.intrinsics.arrayPrototype (by simp [libraryObjects])
    have hone := hlsto s.intrinsics.objectPrototype (by simp [libraryObjects])
    have hl := Logic.lt_of_obj? ho
    have hchain : ∀ o' i, Logic.findPropertyP { s with objs := s.objs.set! l o' } s.intrinsics.arrayPrototype
        (.ofNat i) = some none := by
      intro o' i
      have hao₂ : s.objs[s.intrinsics.arrayPrototype]? = some ao := hao
      have hoo₂ : s.objs[s.intrinsics.objectPrototype]? = some oo := hoo
      have hao' : ({ s with objs := s.objs.set! l o' } : State).obj? s.intrinsics.arrayPrototype = some ao := by
        simp [State.obj?, Array.set!_eq_setIfInBounds, Ne.symm hane, hao₂]
      have hoo' : ({ s with objs := s.objs.set! l o' } : State).obj? s.intrinsics.objectPrototype = some oo := by
        simp [State.obj?, Array.set!_eq_setIfInBounds, Ne.symm hone, hoo₂]
      rw [Logic.findPropertyP_proto hao' (hanat i).1 (hanat i).2 happ hopa]
      exact Logic.findPropertyP_end hoo' (honat i).1 (honat i).2 hoop
    have hinv₀ : PushInv W s s.intrinsics.arrayPrototype t' (len + 0) o := by
      unfold PushInv
      rw [Nat.add_zero, show min len (2^32 - 1) = len by omega]
      refine ⟨hk, hp, he, hu, fun j hj => ?_, fun k' p' hkp => ?_⟩
      · obtain ⟨v, hv, _⟩ := hel j hj
        exact ⟨v, hv⟩
      · obtain ⟨⟨j, hj, hb⟩, v, rfl, hvt⟩ := hrest k' p' hkp
        exact ⟨⟨j, hj, hb len true hk⟩, v, rfl, hvt, (hs.cells.objs l o ho).props (k', .data v) hkp⟩
    have hseq : ({ s with objs := s.objs.set! l o } : State) = s := by
      simp [Array.set!_eq_setIfInBounds, Logic.setIfInBounds_self ho]
    obtain ⟨oₙ, hrunₙ, hinvₙ⟩ := run_push_writes (call := callFunction k) hl hchain hapl hargt
      args.length 0 o (by omega) hinv₀
    rw [hseq] at hrunₙ
    rw [run_bind, Std.Legacy.Range.forIn_eq_forIn_range',
      show List.range' [:args.length].start [:args.length].size [:args.length].step = List.range' 0 args.length by
        simp [Std.Legacy.Range.size], hrunₙ]
    rw [Nat.add_zero] at hinvₙ
    obtain ⟨hkₙ, hpₙ, heₙ, huₙ, helₙ, hrₙ⟩ := hinvₙ
    have hoₙ : ({ s with objs := s.objs.set! l oₙ } : State).obj? l = some oₙ := by simp [State.obj?, hl]
    have hokₙ : ObjOK W s oₙ (.array t') := by
      refine ⟨⟨_, hkₙ, by omega, fun j hj => ?_⟩, hpₙ, heₙ, huₙ, fun k' p' hkp => ?_⟩
      · obtain ⟨v, hv⟩ := helₙ j hj
        obtain ⟨_, v', hv', hvt, _⟩ := hrₙ _ _ (lookup_mem_beq hv)
        cases hv'
        exact ⟨v, hv, hvt⟩
      · obtain ⟨⟨j, hj, hb⟩, v, rfl, hvt, _⟩ := hrₙ k' p' hkp
        refine ⟨⟨j, hj, fun len' w' hk' => ?_⟩, v, rfl, hvt⟩
        rw [hkₙ] at hk'
        cases hk'
        exact hb
    have hwfₙ : Logic.ObjWF s l oₙ :=
      ⟨fun p' hp' => by rw [hpₙ] at hp'; cases hp'; exact hapl,
        fun kp hkp => by obtain ⟨_, v, hv, _, hvv⟩ := hrₙ kp.1 kp.2 hkp; rw [hv]; exact hvv,
        by show (Logic.KindWF s oₙ.kind); rw [hkₙ]; show min (len + args.length) (2^32 - 1) ≤ 2^32 - 1; omega⟩
    have hgrow : KindGrows o.kind oₙ.kind := .inr (.inl ⟨_, _, true, hk, hkₙ, by omega⟩)
    have hstep := setObj_step ho hd rfl hgrow hs hr hokₙ hwfₙ s.globalEnv {} []
    have hcl := setObj_closuresFrom (o' := oₙ) ho hgrow
    by_cases hfit : len + args.length < 2^32
    · have hkₙ' : oₙ.kind = .array (len + args.length) true := by rw [hkₙ]; congr 1; omega
      dsimp only
      rw [run_bind, run_setLength_same hoₙ hkₙ' huₙ hfit]
      dsimp only
      exact ⟨CallOutcome.of_step hstep rfl ⟨_, rfl, Number.isNatValued_ofNat (by omega)⟩ trivial, hcl⟩
    · have hkₙ' : oₙ.kind = .array (2^32 - 1) true := by rw [hkₙ]; congr 1; omega
      dsimp only
      rw [run_bind, run_setLength_large hoₙ hkₙ' huₙ (by omega) (by omega)]
      have := push_throwError (τ := .nat) hs ⟨genv, hgenv⟩ hstep rfl (hr.step hstep) hcl .range
        "Invalid array length"
      rw [run_throwError] at this ⊢
      exact this
  | tuple _ => simp [ObjTy.view, sub] at hview
  | record _ => simp [ObjTy.view, sub] at hview
  | function F | builtin _ F =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
    simp [ObjTy.view, sub] at hview
  | intrinsic _ =>
    rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> first | cases h | simp_all

/-- Every array method the library admits satisfies its contract. -/
theorem builtinOK_arrayMethod {t : Ty} {ro : Bool} {m : String} {F : Ty} (h : arrayMethod t ro m = some F) :
    BuiltinOK ("Array.prototype." ++ m) F := by
  rcases arrayMethod_name h with rfl | rfl | rfl | rfl
  · cases ro <;> simp only [arrayMethod, Option.some.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    subst h
    exact builtinOK_push t
  · simp only [arrayMethod, Option.some.injEq] at h
    subst h
    exact builtinOK_slice t
  · simp only [arrayMethod, Option.some.injEq] at h
    subst h
    exact builtinOK_arraySearch (.inl rfl) t
  · simp only [arrayMethod, Option.some.injEq] at h
    subst h
    exact builtinOK_arraySearch (.inr rfl) t

end contract

end JS.Types
