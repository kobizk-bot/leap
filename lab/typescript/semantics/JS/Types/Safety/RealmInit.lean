import JS.Types.Safety.StringMethods
import JS.Types.Safety.StringSplit
import JS.Logic.Initial

/-!
# The initial realm is typed

The store typing of the initial realm types the global environment with the globals the library
admits, the `Math` object with its record type and admitted built-in functions with their contracts. A checker
decides the finite facts of `RealmOK` on a state, and the kernel evaluates it on `initialState`.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw)
open _root_.JS.JSString (ofString)

/-! ## Numeric keys -/

/-- A code unit a Number string may start with: a digit, `-`, or the `I` of `Infinity` or the
`N` of `NaN`. -/
def numericHead (c : UInt16) : Bool := c == 45 || c == 73 || c == 78 || (48 ≤ c.toNat && c.toNat ≤ 57)

/-- A key that no Number string and no natural number is: a symbol, or a string that starts
otherwise. -/
def nonNumericKey : PropertyKey → Bool
  | .string s => match s.units with
    | c :: _ => !numericHead c
    | [] => true
  | .symbol _ => true

theorem numericHead_units {s : String} {c : Char} (h : s.toList.head? = some c)
    (hc : c = 'N' ∨ c = '-' ∨ c = 'I' ∨ c.isDigit = true) :
    ∃ u rest, (Number.asciiString s).units = u :: rest ∧ numericHead u = true := by
  cases hs : s.toList with
  | nil => rw [hs] at h; cases h
  | cons c' rest =>
    rw [hs] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    refine ⟨UInt16.ofNat c'.toNat, rest.map fun c => UInt16.ofNat c.toNat, by simp [Number.asciiString, hs], ?_⟩
    rcases hc with rfl | rfl | rfl | hd
    · decide
    · decide
    · decide
    · have := Char.isDigit_iff_toNat.mp hd
      have hlt : c'.toNat < 65536 := by change 48 ≤ c'.toNat ∧ c'.toNat ≤ 57 at this; omega
      simp only [numericHead, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
      right
      rw [UInt16.toNat_ofNat_of_lt' hlt]
      change 48 ≤ c'.toNat ∧ c'.toNat ≤ 57 at this
      exact this

theorem nonNumericKey_number {k : PropertyKey} (h : nonNumericKey k = true) (n : Number) :
    k ≠ .string n.toJSString := by
  rintro rfl
  obtain ⟨s, c, hs, hh, hc⟩ := toJSString_head n
  obtain ⟨u, rest, hu, hn⟩ := numericHead_units hh hc
  simp only [nonNumericKey, hs, hu] at h
  simp [hn] at h

theorem nonNumericKey_nat {k : PropertyKey} (h : nonNumericKey k = true) (i : Nat) : k ≠ .ofNat i := by
  rintro rfl
  obtain ⟨c, rest, hr, hc⟩ := repr_head i
  have hlt : c.toNat < 65536 := by
    have := Char.isDigit_iff_toNat.mp hc; change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at this; omega
  have hunits : (JSString.ofNat i).units = UInt16.ofNat c.toNat :: (rest.flatMap JSString.encodeChar) := by
    change (i.repr.toList.flatMap JSString.encodeChar) = _
    rw [hr]
    simp [JSString.encodeChar, hlt]
  simp only [nonNumericKey, PropertyKey.ofNat, hunits] at h
  have := Char.isDigit_iff_toNat.mp hc
  change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at this
  simp [numericHead, UInt16.toNat_ofNat_of_lt' hlt, this.1, this.2] at h

/-- Whether every own and unmodelled key of an object is non-numeric. -/
def keysNonNumeric (o : Obj) : Bool := o.props.all (nonNumericKey ·.1) && o.unmodelled.all nonNumericKey

/-- The kinds of the prototypes of the initial realm, whose own properties are the listed ones
apart from `length`. -/
def plainKind : ObjKind → Bool
  | .ordinary => true
  | .array 0 _ => true
  | .stringWrapper s => s.units.isEmpty
  | _ => false

theorem lacks_of_check {o : Obj} (hk : plainKind o.kind = true) (h : keysNonNumeric o = true) {k : PropertyKey}
    (hk' : nonNumericKey k = false) (hl : k ≠ .string lengthKey) :
    o.ownProperty? k = none ∧ o.unmodelled.contains k = false := by
  simp only [keysNonNumeric, Bool.and_eq_true, List.all_eq_true] at h
  have hlook : o.props.lookup k = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    simp only [bne_iff_ne, ne_eq]
    intro he
    have := h.1 p hp
    rw [← he, hk'] at this
    cases this
  refine ⟨?_, ?_⟩
  · unfold Obj.ownProperty?
    split
    · simp [hl, hlook]
    · rename_i s hs
      rw [hs] at hk
      simp only [plainKind, List.isEmpty_iff] at hk
      have hcu : ∀ i, s.codeUnitAt? i = none := by intro i; simp [JSString.codeUnitAt?, hk]
      have hb : k.isArrayIndex?.bind s.codeUnitAt? = none := by cases k.isArrayIndex? <;> simp [hcu]
      simp [hb, hl, hlook]
    · exact hlook
  · cases hc : o.unmodelled.contains k with
    | false => rfl
    | true =>
      have := h.2 k (by simpa using hc)
      rw [hk'] at this
      cases this

theorem noNumericKeys_of_check {o : Obj} (hk : plainKind o.kind = true) (h : keysNonNumeric o = true) :
    NoNumericKeys o ∧ NoNatKeys o := by
  refine ⟨fun n => lacks_of_check hk h ?_ (by simpa using toJSString_ne_length n), fun i => lacks_of_check hk h ?_
    (ofNat_ne_length i)⟩
  · cases hc : nonNumericKey (.string n.toJSString) with
    | false => rfl
    | true => exact absurd rfl (nonNumericKey_number hc n)
  · cases hc : nonNumericKey (.ofNat i) with
    | false => rfl
    | true => exact absurd rfl (nonNumericKey_nat hc i)

/-! ## The store typing of a realm -/

/-- The object the global binding `Math` of a state holds. -/
def mathLoc (s : State) : Option Loc :=
  match s.env? s.globalEnv with
  | some g => match g.vars.lookup "Math" with
    | some b => match b.value with
      | some (.object m) => some m
      | _ => none
    | none => none
  | none => none

/-- The type of the `Math` method a built-in function of the given name is. -/
def mathMethodTy : String → Option Ty
  | "Math.abs" | "Math.floor" | "Math.ceil" | "Math.round" | "Math.trunc" | "Math.sign" => some numberFn
  | "Math.sqrt" => some numberFn
  | "Math.max" | "Math.min" => some (.fn [] .unknown [] (some .number) .number)
  | "Math.random" => some (.fn [] .unknown [] none .number)
  | _ => none

/-- The type of the static method of an intrinsic object a built-in function of the given name is. -/
def intrinsicMethodTy : String → Option Ty
  | "Number.isInteger" | "Number.isSafeInteger" | "Number.isFinite" | "Number.isNaN" | "Array.isArray" =>
    some predicateFn
  | _ => none

/-- The admitted namespace methods, callable globals and static methods of intrinsic objects. -/
def realmBuiltinTy (name : String) : Option Ty :=
  ((mathMethodTy name).or (globalFnTy name)).or (intrinsicMethodTy name)

/-- The static methods of intrinsic objects are typed built-in functions of the realm. -/
theorem intrinsicMembers_builtin {n m bn : String} {t : Ty} (h : (m, some bn, t) ∈ intrinsicMembers n) :
    realmBuiltinTy bn = some t ∧ bn ∉ intrinsicNames := by
  unfold intrinsicMembers at h
  split at h
  · simp only [List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ⟨x, hx, rfl, hb, rfl⟩ | ⟨_, _, _, hb, _⟩
    · cases hb
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp [realmBuiltinTy, mathMethodTy, globalFnTy, intrinsicMethodTy, intrinsicNames, errorNames]
    · cases hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    obtain ⟨rfl, hb, rfl⟩ := h
    cases hb
    simp [realmBuiltinTy, mathMethodTy, globalFnTy, intrinsicMethodTy, intrinsicNames, errorNames]
  · simp at h

/-- The store typing of a realm: the global environment has the types of the globals, the `Math`
object its record type, the intrinsic objects typed code names their types, and admitted built-in
functions their contracts. -/
def realmStoreTy (s : State) : StoreTy where
  objs l :=
    if mathLoc s = some l then some (.record mathFields)
    else match s.obj? l with
      | some o => match o.kind with
        | .builtin name =>
          if name ∈ intrinsicNames then some (.intrinsic name) else (realmBuiltinTy name).map (.builtin name)
        | _ => none
      | none => none
  envs e := if e = s.globalEnv then some (globals.map fun xv => (xv.1, xv.2.ty)) else none
  shared _ := []

section realmTy

variable {s : State}

theorem realmStoreTy_objs {l : Loc} {d : ObjTy} (h : (realmStoreTy s).objs l = some d) :
    (mathLoc s = some l ∧ d = .record mathFields) ∨
      (∃ o name, mathLoc s ≠ some l ∧ s.obj? l = some o ∧ o.kind = .builtin name ∧ name ∈ intrinsicNames ∧
        d = .intrinsic name) ∨
      ∃ o name F, mathLoc s ≠ some l ∧ s.obj? l = some o ∧ o.kind = .builtin name ∧ name ∉ intrinsicNames ∧
        realmBuiltinTy name = some F ∧ d = .builtin name F := by
  simp only [realmStoreTy] at h
  split at h
  · exact .inl ⟨by assumption, (Option.some.inj h).symm⟩
  · rename_i hm
    split at h
    · rename_i o ho
      split at h
      · rename_i name hk
        split at h
        · rename_i hin
          exact .inr (.inl ⟨o, name, hm, ho, hk, hin, (Option.some.inj h).symm⟩)
        · rename_i hin
          cases hF : realmBuiltinTy name with
          | none => rw [hF] at h; cases h
          | some F =>
            rw [hF] at h
            exact .inr (.inr ⟨o, name, F, hm, ho, hk, hin, hF, (Option.some.inj h).symm⟩)
      · cases h
    · cases h

/-- Only the `Math` object is storage. -/
theorem realmStoreTy_storage {l : Loc} {d : ObjTy} (h : (realmStoreTy s).objs l = some d)
    (hm : mathLoc s ≠ some l) : d.storage = false := by
  rcases realmStoreTy_objs h with ⟨hm', _⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩
  · exact absurd hm' hm
  · rfl
  · rfl

end realmTy

/-! ## The checker -/

/-- Whether an object kind is ordinary. -/
def isOrdinary : ObjKind → Bool
  | .ordinary => true
  | _ => false

/-- The `Math` object holds the `Math` methods in its fields, is ordinary, extensible, inherits
from `Object.prototype` and is none of the library objects. -/
def mathOK? (s : State) : Bool :=
  match mathLoc s with
  | some m => Logic.objAt? s m (fun mo => isOrdinary mo.kind && mo.extensible && mo.proto == some s.intrinsics.objectPrototype &&
      mathFields.all fun f => match mo.props.lookup (.ofString f.1) with
        | some (.data v ..) => Logic.builtinAt? s v ("Math." ++ f.1)
        | _ => false) && !(libraryObjects s).contains m
  | none => false

/-- The value of a global binding has its type. -/
def globalValue? (s : State) : String → Option Value → Bool
  | "Math", some (.object _) => true
  | "NaN", some (.number _) => true
  | "Infinity", some (.number _) => true
  | name, some v => ((globalFnTy name).isSome || intrinsicNames.contains name) && Logic.builtinAt? s v name
  | _, none => false

/-- The globals are bound in the global environment record, with values of their types. -/
def globals? (s : State) : Bool :=
  match s.env? s.globalEnv with
  | some g => g.indirect.isEmpty && globals.all fun xv => match g.vars.lookup xv.1 with
    | some b => globalValue? s xv.1 b.value
    | none => false
  | none => false

/-- A prototype holds the built-in function under a key, which is not unmodelled. -/
def methodAt? (s : State) (proto : Loc) (key : PropertyKey) (b : String) : Bool :=
  Logic.objAt? s proto fun o => Logic.HasBuiltinMethod? s o key b && !o.unmodelled.contains key

/-- Whether every own and unmodelled key of an object is a reserved name. -/
def reservedKeys (o : Obj) : Bool :=
  o.props.all (fun kp => (reservedNames.map PropertyKey.ofString).contains kp.1) &&
    o.unmodelled.all fun k => (reservedNames.map PropertyKey.ofString).contains k

/-- A static member's value: a method's built-in function, or a constant's Number. -/
def memberValue? (s : State) (v : Value) : Option String → Bool
  | some bn => Logic.builtinAt? s v bn
  | none => v matches .number _

/-- An intrinsic object holds its static members as own data properties that are not unmodelled:
methods as their built-in functions, constants as Numbers; an error constructor's `prototype` is
the realm's prototype of its errors. -/
def intrinsicOK? (s : State) (o : Obj) (name : String) : Bool :=
  ((intrinsicMembers name).all fun (m, b, _) => match o.ownProperty? (.ofString m) with
    | some (.data v ..) => !o.unmodelled.contains (.ofString m) && memberValue? s v b
    | _ => false) &&
  (!errorNames.contains name || match o.ownProperty? (.ofString "prototype") with
    | some (.data (.object p) ..) => p == errorPrototypeOf s.intrinsics name &&
        !o.unmodelled.contains (.ofString "prototype")
    | _ => false)

/-- The finite facts of `RealmOK` and of the library methods. -/
def realm? (s : State) : Bool :=
  let i := s.intrinsics
  mathOK? s && globals? s &&
  Logic.objAt? s i.objectPrototype (fun o => o.proto == none && isOrdinary o.kind && keysNonNumeric o && reservedKeys o) &&
  Logic.objAt? s i.arrayPrototype (fun o => o.proto == some i.objectPrototype && plainKind o.kind && keysNonNumeric o &&
    Logic.HasArrayConstructor? s o) &&
  Logic.objAt? s i.stringPrototype (fun o => o.proto == some i.objectPrototype && plainKind o.kind && keysNonNumeric o) &&
  [i.functionPrototype, i.typeErrorPrototype, i.rangeErrorPrototype, i.referenceErrorPrototype,
    i.syntaxErrorPrototype, i.arrayValues, i.throwTypeError].all (· < s.objs.size) &&
  methodAt? s i.arrayPrototype (.ofWellKnown .iterator) "Array.prototype.values" &&
  methodAt? s i.arrayIteratorPrototype (.ofString "next") "%ArrayIteratorPrototype%.next" &&
  Logic.objAt? s i.arrayIteratorPrototype (fun o => o.proto == some i.iteratorPrototype && Logic.Lacks? o (.ofString "return")) &&
  Logic.objAt? s i.iteratorPrototype (fun o => o.proto == some i.objectPrototype && Logic.Lacks? o (.ofString "return")) &&
  methodAt? s i.stringPrototype (.ofWellKnown .iterator) "String.prototype[@@iterator]" &&
  methodAt? s i.stringIteratorPrototype (.ofString "next") "%StringIteratorPrototype%.next" &&
  Logic.objAt? s i.stringIteratorPrototype (fun o => o.proto == some i.iteratorPrototype && Logic.Lacks? o (.ofString "return")) &&
  ["push", "slice", "indexOf", "includes"].all (fun m => methodAt? s i.arrayPrototype (.ofString m) ("Array.prototype." ++ m)) &&
  stringMethodNames.all (fun m => methodAt? s i.stringPrototype (.ofString m) ("String.prototype." ++ m)) &&
  callbackMethodNames.all (fun m => methodAt? s i.arrayPrototype (.ofString m) ("Array.prototype." ++ m)) &&
  errorNames.all (fun n => Logic.objAt? s (errorPrototypeOf i n) (fun o => isOrdinary o.kind) &&
    mathLoc s != some (errorPrototypeOf i n)) &&
  [i.objectPrototype, i.stringPrototype].all (fun l => Logic.objAt? s l (fun o =>
    Logic.Lacks? o (.ofWellKnown .replace) && Logic.Lacks? o (.ofWellKnown .split))) &&
  s.objs.toList.all fun o => match o.kind with
    | .closure _ => false
    | .builtin n => !intrinsicNames.contains n || intrinsicOK? s o n
    | _ => true

section sound

variable {s : State}

theorem mathOK?_sound (h : mathOK? s = true) : ∃ m mo, mathLoc s = some m ∧ s.obj? m = some mo ∧
    mo.kind = .ordinary ∧ mo.extensible = true ∧ mo.proto = some s.intrinsics.objectPrototype ∧
    m ∉ libraryObjects s ∧ ∀ f ∈ mathFields, ∃ v w e c, mo.props.lookup (.ofString f.1) = some (.data v w e c) ∧
      Logic.builtinAt? s v ("Math." ++ f.1) = true := by
  unfold mathOK? at h
  split at h
  · rename_i m hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hob, hlib⟩ := h
    obtain ⟨mo, hmo, hp⟩ := Logic.objAt?_sound hob
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
    obtain ⟨⟨⟨hk, he⟩, hpr⟩, hf⟩ := hp
    have hnot : m ∉ libraryObjects s := fun hmem => by rw [List.contains_iff_mem.mpr hmem] at hlib; cases hlib
    refine ⟨m, mo, hm, hmo, ?_, he, hpr, hnot, fun f hfm => ?_⟩
    · unfold isOrdinary at hk; split at hk <;> simp_all
    · have := hf f hfm
      split at this
      · rename_i v w e c hl
        exact ⟨v, w, e, c, hl, this⟩
      · cases this
  · cases h

/-- A built-in function object, other than the `Math` object, is not storage. -/
theorem builtin_not_storage (hm : mathOK? s = true) {f : Loc} {fo : Obj} {b : String}
    (hf : s.obj? f = some fo) (hk : fo.kind = .builtin b) :
    ∀ d, (realmStoreTy s).objs f = some d → d.storage = false := by
  intro d hd
  obtain ⟨m, mo, hml, hmo, hmk, _⟩ := mathOK?_sound hm
  refine realmStoreTy_storage hd fun h => ?_
  rw [hml] at h
  cases h
  rw [hf] at hmo
  cases hmo
  rw [hk] at hmk
  cases hmk

theorem methodAt?_sound (hm : mathOK? s = true) {proto : Loc} {key : PropertyKey} {b : String}
    (h : methodAt? s proto key b = true) : MethodAtKey (realmStoreTy s) s proto key b := by
  obtain ⟨o, ho, hp⟩ := Logic.objAt?_sound h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  obtain ⟨f, w, e, c, fo, hown, hf, hk⟩ := Logic.HasBuiltinMethod?_sound hp.1
  exact ⟨o, w, e, c, f, fo, ho, hown, hp.2, hf, hk, builtin_not_storage hm hf hk⟩

theorem reservedKeys_sound {o : Obj} (hk : isOrdinary o.kind = true) (h : reservedKeys o = true) (n : String)
    (hn : n ∉ reservedNames) : o.ownProperty? (.ofString n) = none ∧ o.unmodelled.contains (.ofString n) = false := by
  simp only [reservedKeys, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_map] at h
  have hne : ∀ r ∈ reservedNames, PropertyKey.ofString r ≠ .ofString n := by
    intro r hr he
    simp only [PropertyKey.ofString, PropertyKey.string.injEq] at he
    have := congrArg JSString.toString he
    simp only [JSString.toString_ofString] at this
    exact hn (this ▸ hr)
  have hown : o.ownProperty? (.ofString n) = o.props.lookup (.ofString n) := by
    unfold Obj.ownProperty?; unfold isOrdinary at hk; split <;> simp_all
  refine ⟨?_, ?_⟩
  · rw [hown]
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    simp only [bne_iff_ne, ne_eq]
    intro he
    obtain ⟨r, hr, hre⟩ := h.1 p hp
    exact hne r hr (hre.trans he.symm)
  · cases hc : o.unmodelled.contains (.ofString n) with
    | false => rfl
    | true =>
      obtain ⟨r, hr, hre⟩ := h.2 _ (List.contains_iff_mem.mp hc)
      exact absurd hre (hne r hr)

theorem mathMethodTy_cases {name : String} {F : Ty} (h : mathMethodTy name = some F) :
    (∃ x ∈ ["abs", "floor", "ceil", "round", "trunc", "sign"], name = "Math." ++ x ∧ F = numberFn) ∨
      (name = "Math.sqrt" ∧ F = numberFn) ∨
      ((name = "Math.max" ∨ name = "Math.min") ∧ F = .fn [] .unknown [] (some .number) .number) ∨
      (name = "Math.random" ∧ F = .fn [] .unknown [] none .number) := by
  unfold mathMethodTy at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact .inl ⟨"abs", by simp, rfl, rfl⟩
  · exact .inl ⟨"floor", by simp, rfl, rfl⟩
  · exact .inl ⟨"ceil", by simp, rfl, rfl⟩
  · exact .inl ⟨"round", by simp, rfl, rfl⟩
  · exact .inl ⟨"trunc", by simp, rfl, rfl⟩
  · exact .inl ⟨"sign", by simp, rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨.inl rfl, rfl⟩))
  · exact .inr (.inr (.inl ⟨.inr rfl, rfl⟩))
  · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

/-- The `Math` field of a name and its method's type. -/
theorem mathMethodTy_field {f : Field} (hf : f ∈ mathFields) : mathMethodTy ("Math." ++ f.1) = some f.2.2 := by
  simp only [mathFields, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem intrinsicMethodTy_contract {name : String} {F : Ty} (h : intrinsicMethodTy name = some F) :
    (∃ a r ps rest res, F = .fn a r ps rest res) ∧ BuiltinOK name F := by
  unfold intrinsicMethodTy at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact ⟨⟨_, _, _, _, _, rfl⟩, builtinOK_numberPredicate (m := "isInteger") (by simp)⟩
  · exact ⟨⟨_, _, _, _, _, rfl⟩, builtinOK_numberPredicate (m := "isSafeInteger") (by simp)⟩
  · exact ⟨⟨_, _, _, _, _, rfl⟩, builtinOK_numberPredicate (m := "isFinite") (by simp)⟩
  · exact ⟨⟨_, _, _, _, _, rfl⟩, builtinOK_numberPredicate (m := "isNaN") (by simp)⟩
  · exact ⟨⟨_, _, _, _, _, rfl⟩, builtinOK_isArray⟩

theorem realmBuiltinTy_contract {name : String} {F : Ty} (h : realmBuiltinTy name = some F) :
    (∃ a r ps rest res, F = .fn a r ps rest res) ∧ BuiltinOK name F := by
  unfold realmBuiltinTy at h
  cases hm : mathMethodTy name with
  | none =>
    simp only [hm, Option.or] at h
    cases hg : globalFnTy name with
    | some G =>
      rw [hg] at h
      cases h
      exact globalFnTy_contract hg
    | none =>
      rw [hg] at h
      exact intrinsicMethodTy_contract (by simpa [Option.or] using h)
  | some G =>
    simp only [hm, Option.or, Option.some.injEq] at h
    subst h
    rcases mathMethodTy_cases hm with ⟨x, hx, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hn, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨_, _, _, _, _, rfl⟩, builtinOK_exactUnary hx⟩
    · exact ⟨⟨_, _, _, _, _, rfl⟩, builtinOK_sqrt⟩
    · rcases hn with rfl | rfl
      · exact ⟨⟨_, _, _, _, _, rfl⟩, builtinOK_extremum true⟩
      · exact ⟨⟨_, _, _, _, _, rfl⟩, builtinOK_extremum false⟩
    · exact ⟨⟨_, _, _, _, _, rfl⟩, builtinOK_random⟩

/-- A callable global has its contract in the realm store typing. -/
theorem globalFn_value (hm : mathOK? s = true) {name : String} {F : Ty} {v : Value}
    (hF : globalFnTy name = some F) (hv : Logic.builtinAt? s v name = true) :
    ValueHasType (realmStoreTy s) v F := by
  obtain ⟨l, o, rfl, ho, hk⟩ := Logic.builtinAt?_sound hv
  obtain ⟨m, mo, hml, hmo, hmk, _⟩ := mathOK?_sound hm
  have hne : mathLoc s ≠ some l := by
    rw [hml]; intro he; cases he; rw [ho] at hmo; cases hmo; rw [hk] at hmk; cases hmk
  have hmath : mathMethodTy name = none := by
    unfold globalFnTy at hF
    split at hF <;> simp_all [mathMethodTy]
  have hin : name ∉ intrinsicNames := by
    unfold globalFnTy at hF
    split at hF <;> simp_all [intrinsicNames, errorNames]
  have hW : (realmStoreTy s).objs l = some (.builtin name F) := by
    simp [realmStoreTy, hne, ho, hk, hin, realmBuiltinTy, hmath, hF]
  obtain ⟨a, r, ps, rest, res, rfl⟩ := (globalFnTy_contract hF).1
  exact ⟨l, .builtin name _, rfl, hW, sub_refl _⟩

/-- A global naming an intrinsic object has its type in the realm store typing. -/
theorem intrinsic_value (hm : mathOK? s = true) {name : String} {v : Value} (hn : name ∈ intrinsicNames)
    (hv : Logic.builtinAt? s v name = true) : ValueHasType (realmStoreTy s) v (intrinsicTy name) := by
  obtain ⟨l, o, rfl, ho, hk⟩ := Logic.builtinAt?_sound hv
  obtain ⟨m, mo, hml, hmo, hmk, _⟩ := mathOK?_sound hm
  have hne : mathLoc s ≠ some l := by
    rw [hml]; intro he; cases he; rw [ho] at hmo; cases hmo; rw [hk] at hmk; cases hmk
  have hW : (realmStoreTy s).objs l = some (.intrinsic name) := by
    simp [realmStoreTy, hne, ho, hk, hn]
  have hI : ∃ c, intrinsicTy name = .intrinsic name c := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := hI
  have := sub_refl (intrinsicTy name)
  rw [hc] at this ⊢
  exact ⟨l, .intrinsic name, rfl, hW, by simp only [ObjTy.view, hc]; exact this⟩

end sound

/-! ## Soundness of the checker -/

section main

variable {s : State}

theorem objAt?_and {l : Loc} {p q : Obj → Bool} (h : Logic.objAt? s l (fun o => p o && q o) = true) :
    ∃ o, s.obj? l = some o ∧ p o = true ∧ q o = true := by
  obtain ⟨o, ho, h⟩ := Logic.objAt?_sound h
  simp only [Bool.and_eq_true] at h
  exact ⟨o, ho, h⟩

/-- A state that passes the checker, with well-formed cells, is typed by its realm's store typing,
which satisfies the library's contracts, and has no closures. -/
theorem realm_ok (hc : Logic.CellsWF s) (h : realm? s = true) :
    StoreOK (realmStoreTy s) s ∧ LibraryOK (realmStoreTy s) s ∧ FragmentClosures s := by
  simp only [realm?, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hmath, hglob, hop, hap, hsp, hex, hvals, hnext, haip, hip, hsvals, hsnext, hsip, harr, hstr, hcbm, herrp, hsym, hcl⟩ := h
  obtain ⟨m, mo, hml, hmo, hmk, hme, hmp, hmlib, hmf⟩ := mathOK?_sound hmath
  obtain ⟨g, hg, hgi, hgv⟩ : ∃ g, s.env? s.globalEnv = some g ∧ g.indirect = [] ∧
      ∀ xv ∈ globals, ∃ b, g.vars.lookup xv.1 = some b ∧ globalValue? s xv.1 b.value = true := by
    unfold globals? at hglob
    split at hglob
    · rename_i g hg
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hglob
      refine ⟨g, hg, hglob.1, fun xv hxv => ?_⟩
      have := List.all_eq_true.mp hglob.2 xv hxv
      split at this
      · rename_i b hb; exact ⟨b, hb, this⟩
      · cases this
    · cases hglob
  have hmathTy : ValueHasType (realmStoreTy s) (.object m) (.object mathFields) :=
    ⟨m, .record mathFields, rfl, by simp [realmStoreTy, hml], sub_refl _⟩
  -- the store
  have hstore : StoreOK (realmStoreTy s) s := by
    refine ⟨fun l d hd => ?_, fun l bs hb => ?_, hc, fun l bs hb => ?_⟩
    rotate_right
    · simp only [realmStoreTy] at hb
      split at hb
      · rename_i hl
        subst hl
        exact ⟨g, hg, fun x t y h => by rw [hgi] at h; cases h⟩
      · cases hb
    · rcases realmStoreTy_objs hd with ⟨hl, rfl⟩ | ⟨o, name, hl, ho, hk, hin, rfl⟩ |
          ⟨o, name, F, hl, ho, hk, _, hF, rfl⟩
      · rw [hml] at hl
        cases hl
        refine ⟨mo, hmo, hmk, hme, hmp, fun n md t hn => ?_⟩
        have hmem := lookup_mem_beq hn
        obtain ⟨v, w, e, c, hlv, hb⟩ := hmf (n, md, t) hmem
        obtain ⟨f, fo, rfl, hf, hfk⟩ := Logic.builtinAt?_sound hb
        simp only [hlv]
        have hfm : mathLoc s ≠ some f := by
          rw [hml]; intro he; cases he; rw [hf] at hmo; cases hmo; rw [hfk] at hmk; cases hmk
        have hni : "Math." ++ n ∉ intrinsicNames := by
          intro h
          have := mathMethodTy_field hmem
          simp only [intrinsicNames, errorNames, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h <;> rw [h] at this <;> simp [mathMethodTy] at this
        have hW : (realmStoreTy s).objs f = some (.builtin ("Math." ++ n) t) := by
          simp [realmStoreTy, hfm, hf, hfk, hni, realmBuiltinTy, mathMethodTy_field hmem]
        have hfn : ∃ a r ps rest res, t = .fn a r ps rest res := by
          rcases mathMethodTy_cases (mathMethodTy_field hmem) with ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
            exact ⟨_, _, _, _, _, h⟩
        obtain ⟨a, r, ps, rest, res, rfl⟩ := hfn
        refine ⟨⟨f, .builtin ("Math." ++ n) _, rfl, hW, sub_refl _⟩, fun hro => ?_⟩
        · simp only [mathFields, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h | h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> rw [h.2.1] at hro <;>
            cases hro
      · have hoin : o ∈ s.objs.toList := by
          simp only [State.obj?] at ho
          exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? ho)
        have hchk := List.all_eq_true.mp hcl o hoin
        rw [hk] at hchk
        have hin' : intrinsicNames.contains name = true := List.contains_iff_mem.mpr hin
        change (!intrinsicNames.contains name || intrinsicOK? s o name) = true at hchk
        simp only [hin', Bool.not_true, Bool.false_or, intrinsicOK?, Bool.and_eq_true] at hchk
        obtain ⟨hchk, hproto⟩ := hchk
        refine ⟨o, ho, hk, fun mm b t hmem => ?_, fun hen => ?_⟩
        · have := List.all_eq_true.mp hchk (mm, b, t) hmem
          split at this
          · rename_i v w e c hown
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
            refine ⟨v, w, e, c, hown, this.1, ?_⟩
            cases b with
            | some bn =>
              obtain ⟨f, fo, rfl, hf, hfk⟩ := Logic.builtinAt?_sound (by simpa [memberValue?] using this.2)
              obtain ⟨hF, hbn⟩ := intrinsicMembers_builtin hmem
              have hfm : mathLoc s ≠ some f := by
                rw [hml]; intro he; cases he; rw [hf] at hmo; cases hmo; rw [hfk] at hmk; cases hmk
              exact ⟨f, rfl, by simp [realmStoreTy, hfm, hf, hfk, hbn, hF]⟩
            | none =>
              rcases intrinsicMembers_ty hmem with ⟨h, _⟩ | ⟨_, rfl⟩
              · cases h
              · have := this.2
                cases v <;> simp [memberValue?] at this
                exact ⟨_, rfl⟩
          · cases this
        · have hen' : errorNames.contains name = true := List.contains_iff_mem.mpr hen
          simp only [hen', Bool.not_true, Bool.false_or] at hproto
          split at hproto
          · rename_i p w e c hown
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hproto
            obtain ⟨rfl, hu⟩ := hproto
            exact ⟨w, e, c, hown, hu⟩
          · cases hproto
      · refine ⟨o, ho, ?_, hk⟩
        exact (realmBuiltinTy_contract hF).1
    · simp only [realmStoreTy] at hb
      split at hb
      · rename_i hl
        subst hl
        cases hb
        refine ⟨by decide, g, hg, fun x t hx => ?_⟩
        obtain ⟨xv, hxv, hxe⟩ := List.mem_map.mp hx
        simp only [Prod.mk.injEq] at hxe
        obtain ⟨rfl, rfl⟩ := hxe
        obtain ⟨b, hb, hbv⟩ := hgv xv hxv
        refine ⟨b, hb, fun v hv => ?_⟩
        rw [hv] at hbv
        simp only [globals, List.mem_cons, List.not_mem_nil, or_false] at hxv
        rcases hxv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · cases v <;> simp [globalValue?, globalFnTy, intrinsicNames, errorNames, Logic.builtinAt?] at hbv
          rename_i m'
          have : m' = m := by
            unfold mathLoc at hml
            rw [hg] at hml
            simp only [hb, hv, Option.some.injEq] at hml
            exact hml
          subst this
          exact hmathTy
        · cases v <;> simp [globalValue?, globalFnTy, intrinsicNames, errorNames, Logic.builtinAt?] at hbv
          exact ⟨_, rfl⟩
        · cases v <;> simp [globalValue?, globalFnTy, intrinsicNames, errorNames, Logic.builtinAt?] at hbv
          exact ⟨_, rfl⟩
        · have hvb : Logic.builtinAt? s v "Number" = true := by
            simpa [globalValue?, globalFnTy, intrinsicNames, errorNames] using hbv
          exact intrinsic_value hmath (by simp [intrinsicNames, errorNames]) hvb
        · have hvb : Logic.builtinAt? s v "Boolean" = true := by
            simpa [globalValue?, globalFnTy, intrinsicNames, errorNames] using hbv
          exact globalFn_value hmath rfl hvb
        · have hvb : Logic.builtinAt? s v "Array" = true := by
            simpa [globalValue?, globalFnTy, intrinsicNames, errorNames] using hbv
          exact intrinsic_value hmath (by simp [intrinsicNames, errorNames]) hvb
        · have hvb : Logic.builtinAt? s v "Error" = true := by
            simpa [globalValue?, globalFnTy, intrinsicNames, errorNames] using hbv
          exact intrinsic_value hmath (by simp [intrinsicNames, errorNames]) hvb
        · have hvb : Logic.builtinAt? s v "TypeError" = true := by
            simpa [globalValue?, globalFnTy, intrinsicNames, errorNames] using hbv
          exact intrinsic_value hmath (by simp [intrinsicNames, errorNames]) hvb
        · have hvb : Logic.builtinAt? s v "RangeError" = true := by
            simpa [globalValue?, globalFnTy, intrinsicNames, errorNames] using hbv
          exact intrinsic_value hmath (by simp [intrinsicNames, errorNames]) hvb
      · cases hb
  -- the prototypes
  obtain ⟨oo, hoo, hoo1, hoo2⟩ := objAt?_and hop
  simp only [Bool.and_eq_true, beq_iff_eq] at hoo1 hoo2
  obtain ⟨⟨hoop, hook⟩, hoon⟩ := hoo1
  obtain ⟨ao, hao, hao1, hactor⟩ := objAt?_and hap
  simp only [Bool.and_eq_true, beq_iff_eq] at hao1
  obtain ⟨⟨haop, hapk⟩, haon⟩ := hao1
  obtain ⟨so, hso, hso1, hson⟩ := objAt?_and hsp
  simp only [Bool.and_eq_true, beq_iff_eq] at hso1
  obtain ⟨hsop, hspk⟩ := hso1
  have hplainO : plainKind oo.kind = true := by
    unfold isOrdinary at hook; unfold plainKind; split at hook <;> simp_all
  obtain ⟨hoNum, hoNat⟩ := noNumericKeys_of_check hplainO hoon
  obtain ⟨haNum, haNat⟩ := noNumericKeys_of_check hapk haon
  obtain ⟨hsNum, _⟩ := noNumericKeys_of_check hspk hson
  have hlacks : ∀ {l : Loc}, Logic.objAt? s l (fun o => o.proto == some s.intrinsics.iteratorPrototype &&
      Logic.Lacks? o (.ofString "return")) = true → ∃ o, s.obj? l = some o ∧
      o.proto = some s.intrinsics.iteratorPrototype ∧ Logic.Lacks o (.ofString "return") := by
    intro l h
    obtain ⟨o, ho, h1, h2⟩ := objAt?_and h
    exact ⟨o, ho, by simpa using h1, Logic.Lacks?_sound h2⟩
  obtain ⟨io, hio, hio1, hio2⟩ := objAt?_and hip
  obtain ⟨f, w, e, c, fo, hcp, hf, hfk, gl, ge, gc, go, hgp, hg', hgk⟩ := Logic.HasArrayConstructor?_sound hactor
  have hrealm : RealmOK (realmStoreTy s) s := by
    refine ⟨by simp [realmStoreTy], rfl, fun x vt hx => ?_, ⟨oo, hoo, hoop, hoNum⟩, ⟨ao, hao, haop, haNum⟩,
      ⟨so, hso, hsop, hsNum⟩, fun l hl d hd => realmStoreTy_storage hd (fun he => hmlib (by rw [hml] at he; cases he; exact hl)),
      by simpa using hex, ⟨oo, hoo, reservedKeys_sound hook hoo2⟩, methodAt?_sound hmath hvals,
      methodAt?_sound hmath hnext, hlacks haip, ⟨io, hio, by simpa using hio1, Logic.Lacks?_sound hio2⟩,
      methodAt?_sound hmath hsvals, methodAt?_sound hmath hsnext, hlacks hsip,
      ⟨ao, f, w, e, c, fo, gl, ge, gc, go, hao, hcp, hf, hfk, builtin_not_storage hmath hf hfk, hgp, hg', hgk,
        builtin_not_storage hmath hg' hgk⟩, fun l hl o ho => ?_, fun l hl o ho => ?_, fun n hn => ?_⟩
    · obtain ⟨b, hb, hbv⟩ := hgv (x, vt) (lookup_mem_beq hx)
      refine ⟨b, ⟨.here hg (by simp [hb]), g, hg, hb⟩, ?_⟩
      cases hv : b.value <;> simp_all [globalValue?, globalFnTy, intrinsicNames, errorNames, Logic.builtinAt?]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [hoo] at ho; cases ho; exact hoNat
      · rw [hao] at ho; cases ho; exact haNat
    · obtain ⟨o', ho', hp⟩ := Logic.objAt?_sound (List.all_eq_true.mp hsym l hl)
      rw [ho] at ho'; cases ho'
      simp only [Bool.and_eq_true] at hp
      exact ⟨Logic.Lacks?_sound hp.1, Logic.Lacks?_sound hp.2⟩
    · have := List.all_eq_true.mp herrp n hn
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      obtain ⟨hob, hnm⟩ := this
      obtain ⟨o, ho, hord⟩ := Logic.objAt?_sound hob
      refine ⟨o, ho, by unfold isOrdinary at hord; split at hord <;> simp_all, fun d hd => ?_⟩
      simp only [realmStoreTy, hnm, ↓reduceIte, ho] at hd
      unfold isOrdinary at hord
      split at hd <;> simp_all
  refine ⟨hstore, ⟨hrealm, fun l name F hl => ?_, fun t ro m F hm => ?_, fun m F hm => ?_,
    fun _ _ h => intrinsicCall_contract h,
    fun m hm => methodAt?_sound hmath (List.all_eq_true.mp hcbm m hm)⟩, fun l o c ho hk => ?_⟩
  · rcases realmStoreTy_objs hl with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, hF, h⟩
    · cases h
    · cases h
    · cases h
      exact (realmBuiltinTy_contract hF).2
  · refine ⟨"Array.prototype." ++ m, ?_, builtinOK_arrayMethod hm⟩
    have := List.all_eq_true.mp harr m (by rcases arrayMethod_name hm with rfl | rfl | rfl | rfl <;> simp)
    exact methodAt?_sound hmath this
  · refine ⟨"String.prototype." ++ m, ?_, builtinOK_stringMethod builtinOK_split hm⟩
    have := List.all_eq_true.mp hstr m (stringMethod_name hm)
    exact methodAt?_sound hmath this
  · have hmem : o ∈ s.objs.toList := by
      simp only [State.obj?] at ho
      exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? ho)
    have := List.all_eq_true.mp hcl o hmem
    rw [hk] at this
    cases this

end main

/-- The initial realm is typed by its store typing, which satisfies the library's contracts, and
has no closures. -/
theorem initial_realm :
    StoreOK (realmStoreTy initialState) initialState ∧ LibraryOK (realmStoreTy initialState) initialState ∧
      FragmentClosures initialState :=
  realm_ok Logic.world_initialState.cells (by decide +kernel)

end JS.Types
