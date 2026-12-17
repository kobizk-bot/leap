import JS.Logic
import JS.Shallow.Model

/-!
# The representation relation

How a shallow state represents the deep state of a running function body. `Rep Δ scs s E σ`
says that the deep state `σ`, running in the environment `E`, is represented by the shallow
state `s`, where the environment records from `E` out to the call's function environment record
hold the scopes `scs`:

- each scope is a list of slots, a variable with its mutability and whether it is initialized;
  the record of a scope binds exactly its slots' names, in order, initialized slots to the
  encoding of the variable's shallow value, an array by its location;
- each initialized object variable (an array of primitives, a record of primitive fields, or an
  array of records) holds its shallow contents at its own location, which no other variable
  shares, allocated after the realm, either during the call or passed by the caller;
- the temporaries of the running statements (the iterators of `for-of` loops and the arrays they
  traverse) are kept, at locations of no object the body writes;
- every cell of the caller's state other than the arrays it passed is kept.

The relation is the loop invariant of every loop and the frame of every statement: a statement's
simulation lemma says that from a represented state, the deep statement completes the way the
shallow one does, in a represented state.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-- A record of primitive fields: the data properties of an object literal. -/
abbrev Fields := List (PropertyKey × Property)

/-- A nested array: whether the object at a location of a state holds it, the locations of the
arrays inside it that a body may write (its rows), and those of the immutable pairs inside it,
which the object at that location refers to. All depend only on the objects at these locations,
and every one of them is an allocated array. -/
structure Nest where
  holds : State → Loc → Prop
  inner : State → Loc → List Loc
  frozen : State → Loc → List Loc
  frame : ∀ {st st' : State} {l : Loc}, holds st l → (∀ m ∈ l :: (inner st l ++ frozen st l), st'.obj? m = st.obj? m) →
    st'.intrinsics = st.intrinsics → holds st' l ∧ inner st' l = inner st l ∧ frozen st' l = frozen st l
  lt : ∀ {st : State} {l : Loc}, holds st l → ∀ m ∈ l :: (inner st l ++ frozen st l), m < st.objs.size
  dense : ∀ {st : State} {l : Loc}, holds st l → ∀ m ∈ l :: (inner st l ++ frozen st l), ∃ vs, DenseArray st m vs

/-- The shallow value of a variable: a primitive, or an object given by its contents. -/
inductive SVal where
  | num (n : Number)
  | int (k : Int)
  | bool (b : Bool)
  | str (t : JSString)
  /-- A dense array of primitive values. -/
  | arr (vs : List Value)
  /-- An ordinary object with the given data properties. -/
  | record (fs : Fields)
  /-- A dense array of references to records. -/
  | records (rs : List Fields)
  /-- A dense array of arrays. -/
  | nest (N : Nest)
  /-- A function value, whose behavior a callback hypothesis on its location gives. -/
  | fn
  /-- A class instance: an ordinary object whose own data properties are its fields in order,
  each a primitive, or an array or a record at a location of its own. -/
  | inst (fs : List (PropertyKey × SVal))

/-- The deep value a shallow value encodes, with `l` the location of an object. -/
def SVal.enc (l : Loc) : SVal → Value
  | .num n => .number n
  | .int k => .number (.ofInt k)
  | .bool b => .bool b
  | .str t => .string t
  | .arr _ | .record _ | .records _ | .nest _ | .fn | .inst _ => .object l

/-- The shallow values that are objects. -/
def SVal.isObj : SVal → Bool
  | .arr _ | .record _ | .records _ | .nest _ | .fn | .inst _ => true
  | _ => false

/-- The locations of the arrays inside a nested array at `l`; none for other values. -/
def SVal.inner (st : State) (l : Loc) : SVal → List Loc
  | .nest N => N.inner st l
  | _ => []

/-- The representation invariant of a value: integers, also those of an instance's fields, are
exact Numbers. -/
def SVal.Ok : SVal → Prop
  | .int k => k.natAbs ≤ 2^53
  | .inst fs => ∀ p ∈ fs, ∀ k, p.2 = .int k → k.natAbs ≤ 2^53
  | _ => True

/-- The object at `l` of `st` holds the object field `v` of an instance: an array, a record, or an
array of pairs. -/
def SVal.FieldHolds (st : State) (l : Loc) : SVal → Prop
  | .arr vs => DenseArray st l vs
  | .record fs => st.obj? l = some (recordObject st.intrinsics.objectPrototype fs)
  | .nest N => N.holds st l ∧ N.inner st l = []
  | _ => False

/-- The immutable pairs of an object field of an instance at `l`. -/
def SVal.fieldFrozen (st : State) (l : Loc) : SVal → List Loc
  | .nest N => N.frozen st l
  | _ => []

/-- The immutable pairs of the object fields of an instance, from the properties of its object. -/
def instFrozen (st : State) (fs : List (PropertyKey × SVal)) (props : Fields) : List Loc :=
  (fs.zip props).flatMap fun p => match p.2.2 with
    | .data (.object m) .. => p.1.2.fieldFrozen st m
    | _ => []

/-- The data properties of an instance's fields, with `ls` the locations of its object fields. -/
def instProps (fs : List (PropertyKey × SVal)) (ls : List Loc) : Fields :=
  (fs.zip ls).map fun p => (p.1.1, .data (p.1.2.enc p.2))

/-- The locations of an instance's object fields. -/
def objLocs (fs : List (PropertyKey × SVal)) (ls : List Loc) : List Loc :=
  ((fs.zip ls).filter fun p => p.1.2.isObj).map Prod.snd

/-- The locations the data properties of an object refer to. -/
def propLocs (props : Fields) : List Loc :=
  props.filterMap fun p => match p.2 with
    | .data (.object m) .. => some m
    | _ => none

/-- The object at `l` of `st` holds the shallow object `v`. -/
def SVal.Holds (st : State) (l : Loc) : SVal → Prop
  | .arr vs => DenseArray st l vs
  | .record fs => st.obj? l = some (recordObject st.intrinsics.objectPrototype fs)
  | .records rs => ∃ refs : List Loc, DenseArray st l (refs.map .object) ∧ refs.length = rs.length ∧
      ∀ p ∈ refs.zip rs, st.obj? p.1 = some (recordObject st.intrinsics.objectPrototype p.2)
  | .inst fs => ∃ P ls, ls.length = fs.length ∧ st.obj? l = some (recordObject P (instProps fs ls)) ∧
      (∀ p ∈ fs.zip ls, p.1.2.isObj = true → p.1.2.FieldHolds st p.2 ∧ p.2 ≠ l) ∧ (objLocs fs ls).Nodup ∧
      (fs.map Prod.fst).Nodup
  | .nest N => N.holds st l
  | .fn => ∃ o c, st.obj? l = some o ∧ o.kind = .closure c
  | _ => True

/-- The locations of the object fields of an instance at `l`, which only the instance refers to;
none for other values. -/
def SVal.fieldLocs (st : State) (l : Loc) : SVal → List Loc
  | .inst _ => match st.obj? l with
    | some o => propLocs o.props
    | none => []
  | _ => []

/-- The locations of the immutable pairs inside the object at `l`: those of a nested array and of
an instance's fields. -/
def SVal.frozen (st : State) (l : Loc) : SVal → List Loc
  | .nest N => N.frozen st l
  | .inst fs => match st.obj? l with
    | some o => instFrozen st fs o.props
    | none => []
  | _ => []

/-- The prototype of the object at `l`. -/
def protoOf (st : State) (l : Loc) : Option Loc := (st.obj? l).bind (·.proto)

/-- The JavaScript names of the variables of a function. -/
class VarNames (ν : Type) where
  name : ν → String

/-- The host's random samples and the position of the next one, as a model draws them. -/
structure Rand where
  oracle : RandomOracle
  cursor : Nat

/-- `Math.random()`: the next sample and the stream after it. -/
@[inline] def Rand.next (r : Rand) : Number × Rand :=
  ((r.oracle r.cursor).value, { r with cursor := r.cursor + 1 })

/-- The variables of a shallow state and their shallow values, and the random stream of a
function that calls `Math.random`, directly or through its callees (`none` for one that does
not). -/
class Vars (σ : Type) (ν : outParam Type) where
  val : σ → ν → SVal
  rand : σ → Option Rand

/-- A variable in a scope: whether it is mutable (`let`) and whether it is initialized. -/
structure Slot (ν : Type) where
  var : ν
  mutable : Bool
  init : Bool
  deriving DecidableEq

abbrev Scope (ν : Type) := List (Slot ν)

section

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

/-- The binding a slot has in its record. -/
def bindingOf (L : ν → Loc) (s : σ) (sl : Slot ν) : String × Binding :=
  (VarNames.name sl.var, ⟨if sl.init then some ((Vars.val s sl.var).enc (L sl.var)) else none, sl.mutable⟩)

/-- The names of the scopes. -/
def names (scs : List (Scope ν)) : List String := scs.flatten.map fun sl => VarNames.name sl.var

end

/-- A scope after the declaration of `x` initializes it. -/
def Scope.initSlot {ν : Type} [DecidableEq ν] (sc : Scope ν) (x : ν) : Scope ν :=
  sc.map fun sl => if sl.var = x then { sl with init := true } else sl

/-- `s'` keeps every object of `s` except those at `owned`, every environment record, the
intrinsics and the global environment. -/
structure KeepsBut (s s' : State) (owned : List Loc) : Prop where
  objs_size : s.objs.size ≤ s'.objs.size
  envs_size : s.envs.size ≤ s'.envs.size
  obj : ∀ l, l < s.objs.size → l ∉ owned → s'.obj? l = s.obj? l
  env : ∀ e, e < s.envs.size → s'.env? e = s.env? e
  intrinsics : s'.intrinsics = s.intrinsics
  globalEnv : s'.globalEnv = s.globalEnv
  /-- The objects at `owned` keep their prototypes. -/
  proto : ∀ l, l < s.objs.size → protoOf s' l = protoOf s l

theorem KeepsBut.trans {s s' s'' : State} {owned : List Loc} (h : KeepsBut s s' owned)
    (h' : KeepsBut s' s'' owned) : KeepsBut s s'' owned :=
  ⟨Nat.le_trans h.objs_size h'.objs_size, Nat.le_trans h.envs_size h'.envs_size,
   fun l hl ho => (h'.obj l (Nat.lt_of_lt_of_le hl h.objs_size) ho).trans (h.obj l hl ho),
   fun e he => (h'.env e (Nat.lt_of_lt_of_le he h.envs_size)).trans (h.env e he),
   h'.intrinsics.trans h.intrinsics, h'.globalEnv.trans h.globalEnv,
   fun l hl => (h'.proto l (Nat.lt_of_lt_of_le hl h.objs_size)).trans (h.proto l hl)⟩

theorem KeepsBut.of_extends {s s' : State} {owned : List Loc} (h : Extends s s') : KeepsBut s s' owned :=
  ⟨h.objs_size, h.envs_size, fun l hl _ => h.obj l hl, h.env, h.intrinsics, h.globalEnv,
   fun l hl => by simp [protoOf, h.obj l hl]⟩

theorem KeepsBut.refl (s : State) (owned : List Loc) : KeepsBut s s owned :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Keeping all but more objects. -/
theorem KeepsBut.mono {s s' : State} {owned owned' : List Loc} (h : KeepsBut s s' owned)
    (hsub : ∀ l ∈ owned, l ∈ owned') : KeepsBut s s' owned' :=
  ⟨h.objs_size, h.envs_size, fun l hl hn => h.obj l hl fun hm => hn (hsub l hm), h.env, h.intrinsics,
   h.globalEnv, h.proto⟩

/-- A state whose objects are those of `s'` keeps what `s'` keeps. -/
theorem KeepsBut.of_objs {s s' s'' : State} {owned : List Loc} (h : KeepsBut s s' owned)
    (ho : s''.objs = s'.objs) (he : s'.envs.size ≤ s''.envs.size)
    (henv : ∀ e, e < s.envs.size → s''.env? e = s'.env? e) (hi : s''.intrinsics = s'.intrinsics)
    (hg : s''.globalEnv = s'.globalEnv) : KeepsBut s s'' owned := by
  have hobj : ∀ l, s''.obj? l = s'.obj? l := fun l => by simp [State.obj?, ho]
  exact ⟨by rw [ho]; exact h.objs_size, Nat.le_trans h.envs_size he,
    fun l hl hn => (hobj l).trans (h.obj l hl hn), fun e he' => (henv e he').trans (h.env e he'),
    hi.trans h.intrinsics, hg.trans h.globalEnv, fun l hl => by simp only [protoOf, hobj]; exact h.proto l hl⟩

/-- Writing the object at `m` with one of the same prototype. -/
theorem KeepsBut.setObj {s s' : State} {owned : List Loc} (h : KeepsBut s s' owned) {m : Loc} {o : Obj}
    (hm : s.objs.size ≤ m ∨ m ∈ owned) (hlt : m < s'.objs.size)
    (hp : m < s.objs.size → protoOf s' m = o.proto) :
    KeepsBut s { s' with objs := s'.objs.set! m o } owned := by
  refine ⟨by simpa using h.objs_size, h.envs_size, fun l hl hn => ?_, h.env, h.intrinsics, h.globalEnv,
    fun l hl => ?_⟩
  · have hne : m ≠ l := by
      rintro rfl
      rcases hm with hm | hm
      · lomega
      · exact hn hm
    simp only [obj?_setObj, hne, ↓reduceIte]
    exact h.obj l hl hn
  · by_cases hml : m = l
    · subst hml
      rw [← h.proto m hl, hp hl]
      simp [protoOf, hlt]
    · simp only [protoOf, obj?_setObj, hml, ↓reduceIte]
      exact h.proto l hl

/-- The fixed parts of a running call: the caller's state `s₀`, an earlier world `realm` whose
cells the call keeps, the function environment record and the closure's environment, the
record's `this` binding and arguments object, the caller's arrays the call may write, the
object parameters with the locations they hold, the object variables the body may write, and
the temporaries of the running statements with their objects. -/
structure Fn (ν : Type) where
  s₀ : State
  realm : State
  fenv : EnvLoc
  menv : EnvLoc
  this : ThisBinding
  argsL : Loc
  owned : List Loc
  pins : List (ν × Loc)
  writable : List ν
  temps : List (Loc × Obj) := []
  /-- Whether the function is an arrow function, whose record binds neither `arguments` nor
  `this`. -/
  arrow : Bool := false
  /-- The receiver of a method, the instance `this` denotes, which is not a binding. -/
  recv : Option ν := none
  /-- The prototypes of the instance variables, by their classes. -/
  protos : List (ν × Loc) := []
  /-- The variables holding immutable pairs, which other values may share. -/
  frozenVars : List ν := []
  /-- The immutable pairs the caller lends: those inside the arguments and the receiver. -/
  shared : List Loc := []

section

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

/-- The bindings of the function environment record before those of the function scope: the
arguments object, except for an arrow function. -/
def Fn.pre (Δ : Fn ν) : List (String × Binding) :=
  if Δ.arrow then [] else [("arguments", ⟨some (.object Δ.argsL), false⟩)]

/-- The function environment record with the bindings of the function scope. -/
def Fn.record (Δ : Fn ν) (vars : List (String × Binding)) : EnvRec :=
  { vars := Δ.pre ++ vars, outer := some Δ.menv, thisBinding := if Δ.arrow then none else some Δ.this }

/-- The record of a block or loop scope. -/
def blockRec (vars : List (String × Binding)) (outer : EnvLoc) : EnvRec :=
  { vars, outer := some outer }

/-- The records at `Es`, from the current one out to the function environment record, hold the
scopes. -/
inductive Chain (Δ : Fn ν) (L : ν → Loc) (s : σ) (st : State) : List EnvLoc → List (Scope ν) → Prop
  | fn {sc : Scope ν} : st.env? Δ.fenv = some (Δ.record (sc.map (bindingOf L s))) → Chain Δ L s st [Δ.fenv] [sc]
  | blk {e e' : EnvLoc} {es : List EnvLoc} {sc : Scope ν} {scs : List (Scope ν)} :
      st.env? e = some (blockRec (sc.map (bindingOf L s)) e') → e' < e → Chain Δ L s st (e' :: es) scs →
      Chain Δ L s st (e :: e' :: es) (sc :: scs)

/-- An initialized slot of the scopes. -/
def Live (scs : List (Scope ν)) (x : ν) : Prop := ∃ sl ∈ scs.flatten, sl.var = x ∧ sl.init = true

theorem isObj_of_inst {v : SVal} (h : ∃ fs, v = .inst fs) : v.isObj = true := by
  obtain ⟨fs, rfl⟩ := h; rfl

/-- A variable of the scopes or the receiver. -/
def LiveR (Δ : Fn ν) (scs : List (Scope ν)) (x : ν) : Prop := Live scs x ∨ Δ.recv = some x

/-- The receiver: named `this`, an instance at a location no variable or temporary has, which the
call may write only where it may write the receiver. -/
def RecvOk (Δ : Fn ν) (L : ν → Loc) (scs : List (Scope ν)) (s : σ) (st : State) : Prop :=
  ∀ r, Δ.recv = some r → VarNames.name r = "this" ∧ (∃ fs, Vars.val s r = .inst fs) ∧
    (Vars.val s r).Ok ∧ (Vars.val s r).Holds st (L r) ∧ Δ.realm.objs.size ≤ L r ∧
    (r ∈ Δ.writable → Δ.s₀.objs.size ≤ L r ∨ L r ∈ Δ.owned) ∧
    (∀ y, Live scs y → (Vars.val s y).isObj = true → L y ≠ L r) ∧ ∀ p ∈ Δ.temps, L r ≠ p.1

/-- The object fields of instances: allocated after the realm, written only where their instance
may be, and referred to by no variable, temporary, other instance or nested array. -/
def InnerOk (Δ : Fn ν) (L : ν → Loc) (scs : List (Scope ν)) (s : σ) (st : State) : Prop :=
  ∀ x, LiveR Δ scs x → ∀ m ∈ (Vars.val s x).fieldLocs st (L x), Δ.realm.objs.size ≤ m ∧
    (x ∈ Δ.writable → Δ.s₀.objs.size ≤ m ∨ m ∈ Δ.owned) ∧
    (∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → L y ≠ m) ∧
    (∀ y, LiveR Δ scs y → y ≠ x → m ∉ (Vars.val s y).fieldLocs st (L y)) ∧ (∀ p ∈ Δ.temps, m ≠ p.1) ∧
    ∀ y, LiveR Δ scs y → m ∉ (Vars.val s y).inner st (L y)

/-- Instances have their classes' prototypes. -/
def ProtosOk (Δ : Fn ν) (L : ν → Loc) (scs : List (Scope ν)) (s : σ) (st : State) : Prop :=
  ∀ p ∈ Δ.protos, LiveR Δ scs p.1 → ∀ fs, Vars.val s p.1 = .inst fs → protoOf st (L p.1) = some p.2
/-- The arrays inside the nested arrays of the variables: allocated after the realm, and during
the call and not temporaries where the call writes their variable; no object of another variable
where the call writes either variable; distinct from each other and from their variable's array
where the call writes it. -/
def NestOk (Δ : Fn ν) (L : ν → Loc) (scs : List (Scope ν)) (s : σ) (st : State) : Prop :=
  ∀ x, Live scs x → (∀ m ∈ (Vars.val s x).inner st (L x), Δ.realm.objs.size ≤ m ∧
      (x ∈ Δ.writable → Δ.s₀.objs.size ≤ m ∧ ∀ p ∈ Δ.temps, m ≠ p.1) ∧
      ∀ y, Live scs y → (Vars.val s y).isObj = true → y ≠ x → (x ∈ Δ.writable ∨ y ∈ Δ.writable) →
        L y ≠ m ∧ m ∉ (Vars.val s y).inner st (L y)) ∧
    (x ∈ Δ.writable → (L x :: (Vars.val s x).inner st (L x)).Nodup)

/-- The immutable pairs of a variable: its own object for a pair variable, and the pairs inside its
value. -/
def FrozenAt (Δ : Fn ν) (L : ν → Loc) (s : σ) (st : State) (x : ν) (m : Loc) : Prop :=
  (x ∈ Δ.frozenVars ∧ (Vars.val s x).isObj = true ∧ m = L x) ∨ m ∈ (Vars.val s x).frozen st (L x)

/-- A location values may share as an immutable pair: newer than the realm, allocated during the
call, pinned or lent by the caller, and neither the object of a variable the body may write or of
an instance, nor an array inside one or an object field. -/
abbrev FrozenSafe (Δ : Fn ν) (L : ν → Loc) (scs : List (Scope ν)) (s : σ) (st : State) (m : Loc) : Prop :=
  (Δ.realm.objs.size ≤ m ∧ (Δ.s₀.objs.size ≤ m ∨ m ∈ Δ.pins.map Prod.snd ∨ m ∈ Δ.shared)) ∧
    ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → (y ∈ Δ.writable ∨ ∃ fs, Vars.val s y = .inst fs) →
      L y ≠ m ∧ m ∉ (Vars.val s y).inner st (L y) ∧ m ∉ (Vars.val s y).fieldLocs st (L y)

/-- The immutable pairs of the live values are shareable. -/
def FrozenOk (Δ : Fn ν) (L : ν → Loc) (scs : List (Scope ν)) (s : σ) (st : State) : Prop :=
  ∀ x, LiveR Δ scs x → ∀ m, FrozenAt Δ L s st x m → FrozenSafe Δ L scs s st m

/-- The host `h` with the random stream `r`: its oracle, and its cursor at the next sample. -/
def Rand.host (h : HostState) (r : Rand) : HostState := { h with randomOracle := r.oracle, randomCursor := r.cursor }

/-- The host `h` after a run with the random stream `r`: unchanged without one. -/
def hostOf (h : HostState) : Option Rand → HostState
  | none => h
  | some r => r.host h

@[simp] theorem Rand.host_host (h : HostState) (r r' : Rand) : r'.host (r.host h) = r'.host h := rfl

/-- The host of a running call's state `st`, from the caller's state `s₀`: a function without
randomness keeps it; one with randomness has the oracle of its stream, at the stream's cursor. -/
def HostRep (s₀ : State) (r : Option Rand) (st : State) : Prop := st.host = hostOf s₀.host r

theorem HostRep.congr {s₀ st st' : State} {r : Option Rand} (h : HostRep s₀ r st) (he : st'.host = st.host) :
    HostRep s₀ r st' := he.trans h

/-- A call of a function without randomness starts with the caller's host. -/
theorem HostRep.keep (s : State) : HostRep s none s := rfl

/-- The representation relation with the locations `L` of the object variables, for the records
at `Es`. -/
structure RepL (Δ : Fn ν) (L : ν → Loc) (Es : List EnvLoc) (scs : List (Scope ν)) (s : σ) (st : State) : Prop where
  realmWorld : World Δ.realm
  world : World st
  realm : Extends Δ.realm st
  keeps : KeepsBut Δ.s₀ st Δ.owned
  realm_s₀ : Extends Δ.realm Δ.s₀
  fresh : Δ.s₀.envs.size ≤ Δ.fenv
  menv : Δ.menv < Δ.s₀.envs.size
  chain : Chain Δ L s st Es scs
  nodup : ("arguments" :: "this" :: names scs).Nodup
  oks : ∀ x, Live scs x → (Vars.val s x).Ok
  objs : ∀ x, Live scs x → (Vars.val s x).isObj →
    (Vars.val s x).Holds st (L x) ∧ Δ.realm.objs.size ≤ L x ∧
      (x ∈ Δ.writable → Δ.s₀.objs.size ≤ L x ∨ L x ∈ Δ.owned) ∧
      (x ∉ Δ.frozenVars → Δ.s₀.objs.size ≤ L x ∨ L x ∈ Δ.pins.map Prod.snd)
  distinct : ∀ x y, Live scs x → Live scs y → (Vars.val s x).isObj → (Vars.val s y).isObj →
    x ≠ y → (x ∈ Δ.writable ∨ y ∈ Δ.writable) → L x ≠ L y
  pins : ∀ p ∈ Δ.pins, L p.1 = p.2
  temps : ∀ p ∈ Δ.temps, st.obj? p.1 = some p.2 ∧
    ∀ x, Live scs x → (Vars.val s x).isObj → x ∈ Δ.writable → L x ≠ p.1
  nest : NestOk Δ L scs s st
  recv : RecvOk Δ L scs s st
  inner : InnerOk Δ L scs s st
  protos : ProtosOk Δ L scs s st
  frozen : FrozenOk Δ L scs s st
  host : HostRep Δ.s₀ (Vars.rand s) st

/-- The representation relation: the code runs in the first record of `Es`. -/
def Rep (Δ : Fn ν) (Es : List EnvLoc) (scs : List (Scope ν)) (s : σ) (st : State) : Prop :=
  ∃ L, RepL Δ L Es scs s st

end

/-! ## Lists of bindings -/

section lists

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

theorem lookup_map_bindingOf {L : ν → Loc} {s : σ} {sc : Scope ν} {x : String} :
    (sc.map (bindingOf L s)).lookup x =
      ((sc.find? fun sl => VarNames.name sl.var == x).map fun sl => (bindingOf L s sl).2) := by
  induction sc with
  | nil => rfl
  | cons sl sc ih =>
    rw [List.map_cons, List.find?_cons]
    by_cases h : VarNames.name sl.var = x
    · have h1 : (x == VarNames.name sl.var) = true := beq_iff_eq.2 h.symm
      have h2 : (VarNames.name sl.var == x) = true := beq_iff_eq.2 h
      rw [h2]; simp only [bindingOf, List.lookup, h1, Option.map_some]
    · have h1 : (x == VarNames.name sl.var) = false := beq_false_of_ne fun e => h e.symm
      have h2 : (VarNames.name sl.var == x) = false := beq_false_of_ne h
      rw [h2, ← ih]; simp only [bindingOf, List.lookup, h1]

theorem find?_name_of_mem {sc : Scope ν} (hnd : (sc.map fun sl => VarNames.name sl.var).Nodup)
    {sl : Slot ν} (hsl : sl ∈ sc) :
    sc.find? (fun sl' => VarNames.name sl'.var == VarNames.name sl.var) = some sl := by
  induction sc with
  | nil => cases hsl
  | cons a sc ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.1 hsl with rfl | hm
    · simp
    · have hne : VarNames.name a.var ≠ VarNames.name sl.var := fun e => hnd.1 sl hm e.symm
      rw [beq_false_of_ne hne]; exact ih hnd.2 hm

theorem find?_name_none {sc : Scope ν} {x : String}
    (hx : x ∉ sc.map fun sl => VarNames.name sl.var) :
    sc.find? (fun sl => VarNames.name sl.var == x) = none := by
  rw [List.find?_eq_none]
  intro sl hsl
  simp only [beq_iff_eq]
  intro e; exact hx (List.mem_map.2 ⟨sl, hsl, e⟩)

end lists

/-! ## Scopes -/

section scopes

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

theorem nodup_cons_scope {sc : Scope ν} {scs : List (Scope ν)}
    (h : ("arguments" :: names (sc :: scs)).Nodup) :
    ("arguments" :: names scs).Nodup ∧ (sc.map fun sl => VarNames.name sl.var).Nodup ∧
      (∀ sl ∈ sc, VarNames.name sl.var ∉ names scs) ∧ (∀ sl ∈ sc, VarNames.name sl.var ≠ "arguments") := by
  simp only [names, List.flatten_cons, List.map_append, List.nodup_cons, List.mem_append, not_or,
    List.nodup_append] at h
  obtain ⟨⟨ha, hb⟩, hsc, hscs, hdisj⟩ := h
  refine ⟨List.nodup_cons.2 ⟨hb, hscs⟩, hsc, fun sl hsl hm => ?_, fun sl hsl he => ?_⟩
  · exact hdisj _ (List.mem_map_of_mem hsl) _ hm rfl
  · exact ha (he ▸ List.mem_map_of_mem hsl)

/-- The names of the scopes below the innermost one, with `this` reserved. -/
theorem nodup_cons_scope' {sc : Scope ν} {scs : List (Scope ν)}
    (h : ("arguments" :: "this" :: names (sc :: scs)).Nodup) : ("arguments" :: "this" :: names scs).Nodup := by
  simp only [names, List.flatten_cons, List.map_append] at h ⊢
  exact h.sublist (.cons_cons _ (.cons_cons _ (List.sublist_append_right _ _)))

/-- The names of the scopes, with `this` reserved: `this` names no slot. -/
theorem this_not_mem_names {scs : List (Scope ν)} (h : ("arguments" :: "this" :: names scs).Nodup) :
    "this" ∉ names scs :=
  (List.nodup_cons.1 (List.nodup_cons.1 h).2).1

theorem nodup_drop_this {scs : List (Scope ν)} (h : ("arguments" :: "this" :: names scs).Nodup) :
    ("arguments" :: names scs).Nodup :=
  h.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))

theorem map_bindingOf_congr {L : ν → Loc} {s s' : σ} {sc : Scope ν}
    (h : ∀ sl ∈ sc, Vars.val s' sl.var = Vars.val s sl.var) :
    sc.map (bindingOf L s') = sc.map (bindingOf L s) :=
  List.map_congr_left fun sl hsl => by simp [bindingOf, h sl hsl]

theorem slot_eq_of_name {sc : Scope ν} (hnd : (sc.map fun sl => VarNames.name sl.var).Nodup)
    {a b : Slot ν} (ha : a ∈ sc) (hb : b ∈ sc) (h : VarNames.name a.var = VarNames.name b.var) : a = b := by
  induction sc with
  | nil => cases ha
  | cons c sc ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd h.symm (hnd.1 b hb')
    · subst hb'; exact absurd h (hnd.1 a ha')
    · exact ih hnd.2 ha' hb'

theorem updateVars_map_bindingOf {L : ν → Loc} {s s' : σ} {sc : Scope ν}
    (hnd : (sc.map fun sl => VarNames.name sl.var).Nodup) {sl : Slot ν} (hsl : sl ∈ sc)
    (hinit : sl.init = true) (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) :
    updateVars (sc.map (bindingOf L s)) (VarNames.name sl.var)
        ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩ = sc.map (bindingOf L s') := by
  simp only [updateVars, List.map_map]
  refine List.map_congr_left fun sl' hsl' => ?_
  simp only [Function.comp, bindingOf]
  by_cases hn : VarNames.name sl'.var = VarNames.name sl.var
  · have := slot_eq_of_name hnd hsl' hsl hn
    subst this
    simp [hinit]
  · have hv : sl'.var ≠ sl.var := fun e => hn (e ▸ rfl)
    simp [hn, hother _ hv]

theorem lookup_scope {L : ν → Loc} {s : σ} {sc : Scope ν}
    (hnd : (sc.map fun sl => VarNames.name sl.var).Nodup) {sl : Slot ν} (hsl : sl ∈ sc) :
    (sc.map (bindingOf L s)).lookup (VarNames.name sl.var) = some (bindingOf L s sl).2 := by
  rw [lookup_map_bindingOf, find?_name_of_mem hnd hsl]; rfl

theorem lookup_scope_none {L : ν → Loc} {s : σ} {sc : Scope ν} {x : String}
    (hx : ∀ sl ∈ sc, VarNames.name sl.var ≠ x) : (sc.map (bindingOf L s)).lookup x = none := by
  rw [lookup_map_bindingOf, find?_name_none]
  · rfl
  · intro hm
    obtain ⟨sl, hsl, he⟩ := List.mem_map.1 hm
    exact hx sl hsl he

theorem lookup_args_ne {vars : List (String × Binding)} {b : Binding} {x : String} (hx : x ≠ "arguments") :
    (("arguments", b) :: vars).lookup x = vars.lookup x := by
  simp [List.lookup, beq_false_of_ne hx]

theorem updateVars_args_ne {vars : List (String × Binding)} {b b' : Binding} {x : String}
    (hx : x ≠ "arguments") :
    updateVars (("arguments", b) :: vars) x b' = ("arguments", b) :: updateVars vars x b' := by
  simp [updateVars, Ne.symm hx]

omit [VarNames ν] in
theorem lookup_pre_ne {Δ : Fn ν} {vars : List (String × Binding)} {x : String} (hx : x ≠ "arguments") :
    (Δ.pre ++ vars).lookup x = vars.lookup x := by
  unfold Fn.pre; split
  · rfl
  · exact lookup_args_ne hx

omit [VarNames ν] in
theorem updateVars_pre_ne {Δ : Fn ν} {vars : List (String × Binding)} {b' : Binding} {x : String}
    (hx : x ≠ "arguments") : updateVars (Δ.pre ++ vars) x b' = Δ.pre ++ updateVars vars x b' := by
  unfold Fn.pre; split
  · rfl
  · exact updateVars_args_ne hx

end scopes

/-! ## Chains -/

namespace Chain

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {L : ν → Loc} {s : σ} {st : State}

theorem lt {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st (E :: es) scs) :
    E < st.envs.size := by
  cases h with
  | fn he => exact lt_of_env? he
  | blk he => exact lt_of_env? he

theorem fenv_le {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st (E :: es) scs) :
    Δ.fenv ≤ E := by
  generalize hE : E :: es = Es at h
  induction h generalizing E es with
  | fn => cases hE; exact Nat.le_refl _
  | blk _ hlt _ ih => cases hE; have := ih rfl; lomega

/-- A chain is kept by a state that keeps its records. -/
theorem mono {st' : State} {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)}
    (h : Chain Δ L s st (E :: es) scs)
    (hk : ∀ e, Δ.fenv ≤ e → e ≤ E → st'.env? e = st.env? e) : Chain Δ L s st' (E :: es) scs := by
  generalize hE : E :: es = Es at h
  induction h generalizing E es with
  | fn he => cases hE; exact .fn ((hk _ (Nat.le_refl _) (Nat.le_refl _)).trans he)
  | @blk e e' es' sc scs he hlt hc ih =>
    cases hE
    exact .blk ((hk e (by have := hc.fenv_le; lomega) (Nat.le_refl _)).trans he) hlt
      (ih (fun e'' h1 h2 => hk e'' h1 (by lomega)) rfl)

/-- A chain for a shallow state whose variables have the same bindings. -/
theorem congr_bindings {s' : σ} {Es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st Es scs)
    (hv : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl) : Chain Δ L s' st Es scs := by
  induction h with
  | fn he => exact .fn (by rw [List.map_congr_left (by simpa using hv)]; exact he)
  | @blk e e' es sc scs he hlt hc ih =>
    refine .blk (by rw [List.map_congr_left fun sl hsl => hv sl (by simp [hsl])]; exact he) hlt
      (ih fun sl hsl => hv sl (by simp only [List.flatten_cons, List.mem_append]; exact .inr hsl))

/-- A chain for other locations of the variables, with the same bindings. -/
theorem congr_bindings' {L' : ν → Loc} {Es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st Es scs)
    (hv : ∀ sl ∈ scs.flatten, bindingOf L' s sl = bindingOf L s sl) : Chain Δ L' s st Es scs := by
  induction h with
  | fn he => exact .fn (by rw [List.map_congr_left (by simpa using hv)]; exact he)
  | @blk e e' es sc scs he hlt hc ih =>
    refine .blk (by rw [List.map_congr_left fun sl hsl => hv sl (by simp [hsl])]; exact he) hlt
      (ih fun sl hsl => hv sl (by simp only [List.flatten_cons, List.mem_append]; exact .inr hsl))

/-- A chain for a shallow state that agrees on the chain's variables. -/
theorem congr {s' : σ} {Es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st Es scs)
    (hv : ∀ sl ∈ scs.flatten, Vars.val s' sl.var = Vars.val s sl.var) : Chain Δ L s' st Es scs :=
  h.congr_bindings fun sl hsl => by simp [bindingOf, hv sl hsl]

/-- A chain is kept by a state that keeps every record. -/
theorem extend {st' : State} {Es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st Es scs)
    (hx : ∀ e, e < st.envs.size → st'.env? e = st.env? e) : Chain Δ L s st' Es scs := by
  induction h with
  | fn he => exact .fn ((hx _ (lt_of_env? he)).trans he)
  | blk he hlt _ ih => exact .blk ((hx _ (lt_of_env? he)).trans he) hlt ih

/-- The chain below the innermost record. -/
theorem tail {E e : EnvLoc} {es : List EnvLoc} {sc : Scope ν} {scs : List (Scope ν)}
    (h : Chain Δ L s st (E :: e :: es) (sc :: scs)) : Chain Δ L s st (e :: es) scs := by
  cases h with
  | blk _ _ hc => exact hc

/-- A variable of the chain resolves to its slot's binding. -/
theorem lookupBinding_slot {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)}
    (h : Chain Δ L s st (E :: es) scs)
    (hnd : ("arguments" :: names scs).Nodup) {sl : Slot ν} (hsl : sl ∈ scs.flatten) :
    ∃ e r, lookupBinding st E (VarNames.name sl.var) = some (e, (bindingOf L s sl).2) ∧
      st.env? e = some r ∧ Δ.fenv ≤ e ∧ e ≤ E := by
  generalize hE : E :: es = Es at h
  induction h generalizing E es with
  | @fn sc he =>
    cases hE
    have hn := nodup_cons_scope (scs := []) hnd
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hsl
    refine ⟨_, _, lookupBinding_here he ?_, he, Nat.le_refl _, Nat.le_refl _⟩
    simp only [Fn.record]
    rw [lookup_pre_ne (hn.2.2.2 sl hsl), lookup_scope hn.2.1 hsl]
  | @blk e e' es' sc scs he hlt hc ih =>
    cases hE
    have hn := nodup_cons_scope hnd
    simp only [List.flatten_cons, List.mem_append] at hsl
    rcases hsl with hsl | hsl
    · exact ⟨_, _, lookupBinding_here he (lookup_scope hn.2.1 hsl), he, by have := hc.fenv_le; lomega,
        Nat.le_refl _⟩
    · obtain ⟨e₁, r₁, hl, hr, h1, h2⟩ := ih hn.1 hsl rfl
      have hnot : ∀ sl' ∈ sc, VarNames.name sl'.var ≠ VarNames.name sl.var := by
        intro sl' hsl' he'
        exact hn.2.2.1 sl' hsl' (he' ▸ List.mem_map_of_mem hsl)
      refine ⟨e₁, r₁, ?_, hr, h1, by lomega⟩
      rw [JS.Logic.lookupBinding_outer he (lookup_scope_none hnot) rfl rfl hlt, hl]

theorem lookupVar_slot {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)}
    (h : Chain Δ L s st (E :: es) scs)
    (hnd : ("arguments" :: names scs).Nodup) {sl : Slot ν} (hsl : sl ∈ scs.flatten) :
    lookupVar st E (VarNames.name sl.var) = (bindingOf L s sl).2.value := by
  obtain ⟨e, r, hl, -⟩ := h.lookupBinding_slot hnd hsl
  simp [lookupVar, hl]

/-- A name the chain does not bind resolves from the closure's environment. -/
theorem lookupBinding_outer {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)}
    (h : Chain Δ L s st (E :: es) scs)
    (hm : Δ.menv < Δ.fenv) {x : String} (hx : x ∉ names scs) (ha : x ≠ "arguments") :
    lookupBinding st E x = lookupBinding st Δ.menv x := by
  generalize hE : E :: es = Es at h
  induction h generalizing E es with
  | @fn sc he =>
    cases hE
    have hnot : ∀ sl ∈ sc, VarNames.name sl.var ≠ x := fun sl hsl e =>
      hx (by simp only [names, List.flatten_cons, List.flatten_nil, List.append_nil]; exact e ▸ List.mem_map_of_mem hsl)
    rw [JS.Logic.lookupBinding_outer he (by simp only [Fn.record]; rw [lookup_pre_ne ha, lookup_scope_none hnot]) rfl rfl hm]
  | @blk e e' es' sc scs he hlt hc ih =>
    cases hE
    have hnot : ∀ sl ∈ sc, VarNames.name sl.var ≠ x := fun sl hsl e =>
      hx (by simp only [names, List.flatten_cons, List.map_append, List.mem_append]; exact .inl (e ▸ List.mem_map_of_mem hsl))
    rw [JS.Logic.lookupBinding_outer he (lookup_scope_none hnot) rfl rfl hlt]
    exact ih (fun hm' => hx (by simp only [names, List.flatten_cons, List.map_append, List.mem_append]; exact .inr hm')) rfl

theorem not_mem_tail {sc : Scope ν} {scs : List (Scope ν)} (hnd : ("arguments" :: names (sc :: scs)).Nodup)
    {a b : Slot ν} (ha : a ∈ sc) (hb : b ∈ scs.flatten) : a.var ≠ b.var := by
  intro e
  exact (nodup_cons_scope hnd).2.2.1 a ha (e ▸ List.mem_map_of_mem hb)

/-- The record a variable of the chain is in, and the chain after writing that variable. -/
theorem write {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st (E :: es) scs)
    (hnd : ("arguments" :: names scs).Nodup) {sl : Slot ν} (hsl : sl ∈ scs.flatten)
    (hinit : sl.init = true) {s' : σ} (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) :
    ∃ e r, st.env? e = some r ∧ Δ.fenv ≤ e ∧ e ≤ E ∧
      lookupBinding st E (VarNames.name sl.var) = some (e, (bindingOf L s sl).2) ∧
      Chain Δ L s' (writeBinding st e r (VarNames.name sl.var)
          ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩) (E :: es) scs := by
  generalize hE : E :: es = Es at h
  induction h generalizing E es with
  | @fn sc he =>
    cases hE
    have hn := nodup_cons_scope (scs := []) hnd
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hsl
    refine ⟨_, _, he, Nat.le_refl _, Nat.le_refl _, lookupBinding_here he ?_, .fn ?_⟩
    · simp only [Fn.record]; rw [lookup_pre_ne (hn.2.2.2 sl hsl), lookup_scope hn.2.1 hsl]
    · rw [writeBinding_env?]
      simp only [lt_of_env? he, ↓reduceIte, Fn.record, Option.some.injEq]
      rw [updateVars_pre_ne (hn.2.2.2 sl hsl), updateVars_map_bindingOf hn.2.1 hsl hinit hother]
  | @blk e₀ e' es' sc scs he hlt hc ih =>
    cases hE
    have hn := nodup_cons_scope hnd
    simp only [List.flatten_cons, List.mem_append] at hsl
    rcases hsl with hsl | hsl
    · refine ⟨_, _, he, by have := hc.fenv_le; lomega, Nat.le_refl _,
        lookupBinding_here he (lookup_scope hn.2.1 hsl), .blk ?_ hlt ?_⟩
      · rw [writeBinding_env?]
        simp only [lt_of_env? he, ↓reduceIte, blockRec, Option.some.injEq]
        rw [updateVars_map_bindingOf hn.2.1 hsl hinit hother]
      · refine (hc.mono fun e h1 h2 => ?_).congr fun sl' hsl' => hother _ fun e => not_mem_tail hnd hsl hsl' e.symm
        rw [writeBinding_env?]; simp [show e₀ ≠ e by lomega]
    · obtain ⟨e₁, r₁, hr₁, h1, h2, hl₁, hc₁⟩ := ih hn.1 hsl rfl
      have hnot : ∀ sl' ∈ sc, VarNames.name sl'.var ≠ VarNames.name sl.var := by
        intro sl' hsl' he'
        exact hn.2.2.1 sl' hsl' (he' ▸ List.mem_map_of_mem hsl)
      refine ⟨e₁, r₁, hr₁, h1, by lomega, ?_, .blk ?_ hlt hc₁⟩
      · rw [JS.Logic.lookupBinding_outer he (lookup_scope_none hnot) rfl rfl hlt, hl₁]
      · rw [writeBinding_env?]
        simp only [show e₁ ≠ e₀ by lomega, ↓reduceIte, he, Option.some.injEq]
        rw [map_bindingOf_congr fun sl' hsl' => hother _ fun e => not_mem_tail hnd hsl' hsl e]

/-- SetMutableBinding of a mutable variable of the chain writes its record, which then holds the
new shallow value. -/
theorem setBinding {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st (E :: es) scs)
    (hnd : ("arguments" :: names scs).Nodup) {sl : Slot ν} (hsl : sl ∈ scs.flatten)
    (hinit : sl.init = true) (hmut : sl.mutable = true) {s' : σ}
    (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) :
    ∃ e r, st.env? e = some r ∧ Δ.fenv ≤ e ∧ e ≤ E ∧
      run (JS.setBinding E (VarNames.name sl.var) ((Vars.val s' sl.var).enc (L sl.var))) st =
        (.ok ⟨⟩, writeBinding st e r (VarNames.name sl.var)
          ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩) ∧
      Chain Δ L s' (writeBinding st e r (VarNames.name sl.var)
          ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩) (E :: es) scs := by
  obtain ⟨e, r, hr, h1, h2, hl, hc⟩ := h.write hnd hsl hinit hother
  have hrun := run_setBinding (v := (Vars.val s' sl.var).enc (L sl.var)) hl hr
    (by simp [bindingOf, hinit]) (by simpa [bindingOf] using hmut)
  exact ⟨e, r, hr, h1, h2, by simpa [bindingOf] using hrun, hc⟩

end Chain

/-! ## The representation relation -/

section live

variable {ν : Type}

theorem Live.tail {sc : Scope ν} {scs : List (Scope ν)} {x : ν} (h : Live scs x) : Live (sc :: scs) x := by
  obtain ⟨sl, hsl, hx, hi⟩ := h
  exact ⟨sl, by simp only [List.flatten_cons, List.mem_append]; exact .inr hsl, hx, hi⟩

end live

/-! ## Objects -/

section holds

theorem SVal.enc_obj {v : SVal} (h : v.isObj = true) (l : Loc) : v.enc l = .object l := by
  cases v <;> simp_all [SVal.isObj, SVal.enc]

theorem propLocs_instProps (fs : List (PropertyKey × SVal)) (ls : List Loc) :
    propLocs (instProps fs ls) = objLocs fs ls := by
  induction fs generalizing ls with
  | nil => simp [propLocs, instProps, objLocs]
  | cons f fs ih =>
    cases ls with
    | nil => simp [propLocs, instProps, objLocs]
    | cons m ls =>
      have := ih ls
      simp only [propLocs, instProps, objLocs, List.zip_cons_cons, List.map_cons, List.filterMap_cons,
        List.filter_cons] at this ⊢
      rcases f with ⟨k, v⟩
      cases v <;> simp_all [SVal.enc, SVal.isObj]

/-- The locations of the object fields of an instance. -/
theorem SVal.fieldLocs_inst {st : State} {l : Loc} {fs : List (PropertyKey × SVal)} {P : Loc} {ls : List Loc}
    (h : st.obj? l = some (recordObject P (instProps fs ls))) :
    (SVal.inst fs).fieldLocs st l = objLocs fs ls := by
  simp [SVal.fieldLocs, h, recordObject, propLocs_instProps]

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem DenseArray.frame {st st' : State} {l : Loc} {vals : List Value} (h : DenseArray st l vals)
    (ho : st'.obj? l = st.obj? l) (hi : st'.intrinsics = st.intrinsics) : DenseArray st' l vals := by
  simp only [DenseArray] at h ⊢; rw [ho, hi]; exact h

theorem SVal.fieldFrozen_of_not_obj {v : SVal} (h : v.isObj = false) (st : State) (l : Loc) :
    v.fieldFrozen st l = [] := by
  cases v <;> first | rfl | cases h

theorem instFrozen_instProps (st : State) (fs : List (PropertyKey × SVal)) (ls : List Loc) :
    instFrozen st fs (instProps fs ls) = (fs.zip ls).flatMap fun p => p.1.2.fieldFrozen st p.2 := by
  induction fs generalizing ls with
  | nil => simp [instFrozen, instProps]
  | cons f fs ih =>
    cases ls with
    | nil => simp [instFrozen, instProps]
    | cons m ls =>
      have := ih ls
      simp only [instFrozen, instProps, List.zip_cons_cons, List.map_cons, List.flatMap_cons] at this ⊢
      rw [this]
      rcases f with ⟨k, v⟩
      cases v <;> simp [SVal.enc, SVal.fieldFrozen]

/-- The immutable pairs of an instance: those of its object fields. -/
theorem SVal.frozen_inst {st : State} {l : Loc} {fs : List (PropertyKey × SVal)} {P : Loc} {ls : List Loc}
    (h : st.obj? l = some (recordObject P (instProps fs ls))) :
    (SVal.inst fs).frozen st l = (fs.zip ls).flatMap fun p => p.1.2.fieldFrozen st p.2 := by
  simp [SVal.frozen, h, recordObject, instFrozen_instProps]

theorem SVal.FieldHolds.kept {st st' : State} {l : Loc} {v : SVal} (h : v.FieldHolds st l) (hk : Kept st st') :
    v.FieldHolds st' l ∧ v.fieldFrozen st' l = v.fieldFrozen st l := by
  cases v with
  | arr vs => exact ⟨DenseArray.kept hk h, rfl⟩
  | record fs =>
    refine ⟨?_, rfl⟩
    show st'.obj? l = _
    rw [hk.intrinsics, hk.obj l (lt_of_obj? h)]; exact h
  | nest N =>
    obtain ⟨h1, h2⟩ := h
    have := N.frame h1 (fun m hm => hk.obj m (N.lt h1 m hm)) hk.intrinsics
    exact ⟨⟨this.1, this.2.1.trans h2⟩, this.2.2⟩
  | _ => exact h.elim

/-- An object field is kept by a state that keeps its object and its pairs. -/
theorem SVal.FieldHolds.frame {st st' : State} {l : Loc} {v : SVal} (h : v.FieldHolds st l)
    (hobj : ∀ m ∈ l :: v.fieldFrozen st l, st'.obj? m = st.obj? m) (hi : st'.intrinsics = st.intrinsics) :
    v.FieldHolds st' l ∧ v.fieldFrozen st' l = v.fieldFrozen st l := by
  cases v with
  | arr vs => exact ⟨DenseArray.frame h (hobj l (List.mem_cons_self ..)) hi, rfl⟩
  | record fs =>
    refine ⟨?_, rfl⟩
    show st'.obj? l = _
    rw [hobj l (List.mem_cons_self ..), hi]; exact h
  | nest N =>
    obtain ⟨h1, h2⟩ := h
    have := N.frame h1 (fun m hm => hobj m (by
      simp only [SVal.fieldFrozen]
      rcases List.mem_cons.1 hm with rfl | hm
      · exact List.mem_cons_self ..
      · rw [h2, List.nil_append] at hm; exact List.mem_cons_of_mem _ hm)) hi
    exact ⟨⟨this.1, this.2.1.trans h2⟩, this.2.2⟩
  | _ => exact h.elim

theorem SVal.FieldHolds.setObj {st : State} {l m : Loc} {o : Obj} {v : SVal} (h : v.FieldHolds st l)
    (hl : l ≠ m) (hz : m ∉ v.fieldFrozen st l) :
    v.FieldHolds { st with objs := st.objs.set! m o } l ∧
      v.fieldFrozen { st with objs := st.objs.set! m o } l = v.fieldFrozen st l :=
  h.frame (fun k hk => by
    have hne : m ≠ k := by
      rintro rfl
      rcases List.mem_cons.1 hk with hk | hk
      · exact hl hk.symm
      · exact hz hk
    simp [hne]) rfl

theorem SVal.FieldHolds.of_objs {st st' : State} {l : Loc} {v : SVal} (h : v.FieldHolds st l)
    (ho : st'.objs = st.objs) (hi : st'.intrinsics = st.intrinsics) :
    v.FieldHolds st' l ∧ v.fieldFrozen st' l = v.fieldFrozen st l :=
  h.frame (fun m _ => by simp [State.obj?, ho]) hi

theorem SVal.FieldHolds.frozen_lt {st : State} {l : Loc} {v : SVal} (h : v.FieldHolds st l) :
    ∀ m ∈ v.fieldFrozen st l, ∃ vs, DenseArray st m vs := by
  cases v with
  | nest N => exact fun m hm => N.dense h.1 m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
  | _ => intro m hm; cases hm

theorem SVal.FieldHolds.lt {st : State} {l : Loc} {v : SVal} (h : v.FieldHolds st l) : l < st.objs.size := by
  cases v with
  | arr vs => exact lt_of_obj? h
  | record fs => exact lt_of_obj? h
  | nest N => exact N.lt h.1 l (List.mem_cons_self ..)
  | _ => exact h.elim

theorem mem_objLocs {fs : List (PropertyKey × SVal)} {ls : List Loc} {p : (PropertyKey × SVal) × Loc}
    (hp : p ∈ fs.zip ls) (ho : p.1.2.isObj = true) : p.2 ∈ objLocs fs ls :=
  List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, ho⟩, rfl⟩

/-- The pairs of the object fields of an instance whose fields keep them. -/
theorem flatMap_fieldFrozen_congr {st st' : State} {fs : List (PropertyKey × SVal)} {ls : List Loc}
    (h : ∀ p ∈ fs.zip ls, p.1.2.isObj = true → p.1.2.fieldFrozen st' p.2 = p.1.2.fieldFrozen st p.2) :
    ((fs.zip ls).flatMap fun p => p.1.2.fieldFrozen st' p.2) = (fs.zip ls).flatMap fun p => p.1.2.fieldFrozen st p.2 := by
  refine flatMap_congr' fun p hp => ?_
  cases hob : p.1.2.isObj
  · rw [SVal.fieldFrozen_of_not_obj hob, SVal.fieldFrozen_of_not_obj hob]
  · exact h p hp hob

theorem SVal.Holds.kept {st st' : State} {l : Loc} {v : SVal} (h : v.Holds st l) (hk : Kept st st') :
    v.Holds st' l := by
  cases v with
  | arr vs => exact DenseArray.kept hk h
  | record fs =>
    show st'.obj? l = _
    rw [hk.intrinsics, hk.obj l (lt_of_obj? h)]; exact h
  | records rs =>
    obtain ⟨refs, hd, hn, hf⟩ := h
    refine ⟨refs, DenseArray.kept hk hd, hn, fun p hp => ?_⟩
    have hr := hf p hp
    rw [hk.intrinsics, hk.obj p.1 (lt_of_obj? hr)]; exact hr
  | nest N => exact (N.frame h (fun m hm => hk.obj m (N.lt h m hm)) hk.intrinsics).1
  | fn => obtain ⟨o, c, ho, hc⟩ := h; exact ⟨o, c, (hk.obj l (lt_of_obj? ho)).trans ho, hc⟩
  | inst fs =>
    obtain ⟨P, ls, hlen, ho, hf, hnd⟩ := h
    exact ⟨P, ls, hlen, (hk.obj l (lt_of_obj? ho)).trans ho,
      fun p hp hob => ⟨((hf p hp hob).1.kept hk).1, (hf p hp hob).2⟩, hnd⟩
  | _ => trivial

/-- The pairs inside an object are kept by a state that keeps its objects. -/
theorem SVal.frozen_kept {st st' : State} {l : Loc} {v : SVal} (h : v.Holds st l) (hk : Kept st st') :
    v.frozen st' l = v.frozen st l := by
  cases v with
  | nest N => exact (N.frame h (fun m hm => hk.obj m (N.lt h m hm)) hk.intrinsics).2.2
  | inst fs =>
    obtain ⟨P, ls, hlen, ho, hf, -⟩ := h
    rw [SVal.frozen_inst ho, SVal.frozen_inst ((hk.obj l (lt_of_obj? ho)).trans ho)]
    exact flatMap_fieldFrozen_congr fun p hp hob => ((hf p hp hob).1.kept hk).2
  | _ => rfl

/-- The arrays inside a nested array are kept by a state that keeps its objects. -/
theorem SVal.inner_frame {st st' : State} {l : Loc} {v : SVal} (h : v.Holds st l)
    (hobj : ∀ m ∈ l :: (v.inner st l ++ v.frozen st l), st'.obj? m = st.obj? m) (hi : st'.intrinsics = st.intrinsics) :
    v.inner st' l = v.inner st l := by
  cases v with
  | nest N => exact (N.frame h hobj hi).2.1
  | _ => rfl

theorem SVal.inner_kept {st st' : State} {l : Loc} {v : SVal} (h : v.Holds st l) (hk : Kept st st') :
    v.inner st' l = v.inner st l := by
  cases v with
  | nest N => exact (N.frame h (fun m hm => hk.obj m (N.lt h m hm)) hk.intrinsics).2.1
  | _ => rfl

theorem SVal.inner_of_not_obj {st : State} {l : Loc} {v : SVal} (h : v.isObj = false) : v.inner st l = [] := by
  cases v <;> first | rfl | cases h

theorem SVal.frozen_of_not_obj {st : State} {l : Loc} {v : SVal} (h : v.isObj = false) : v.frozen st l = [] := by
  cases v <;> first | rfl | cases h

theorem SVal.inner_lt {st : State} {l : Loc} {v : SVal} (h : v.Holds st l) :
    ∀ m ∈ v.inner st l, m < st.objs.size := by
  cases v with
  | nest N => exact fun m hm => N.lt h m (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
  | _ => intro m hm; cases hm

/-- The pairs inside an object are allocated arrays. -/
theorem SVal.frozen_dense {st : State} {l : Loc} {v : SVal} (h : v.Holds st l) :
    ∀ m ∈ v.frozen st l, ∃ vs, DenseArray st m vs := by
  cases v with
  | nest N => exact fun m hm => N.dense h m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
  | inst fs =>
    obtain ⟨P, ls, hlen, ho, hf, -⟩ := h
    intro m hm
    rw [SVal.frozen_inst ho, List.mem_flatMap] at hm
    obtain ⟨p, hp, hm⟩ := hm
    cases hob : p.1.2.isObj
    · rw [SVal.fieldFrozen_of_not_obj hob] at hm; cases hm
    · exact SVal.FieldHolds.frozen_lt (hf p hp hob).1 m hm
  | _ => intro m hm; cases hm

theorem SVal.frozen_lt {st : State} {l : Loc} {v : SVal} (h : v.Holds st l) :
    ∀ m ∈ v.frozen st l, m < st.objs.size := fun m hm => by
  obtain ⟨vs, hd⟩ := SVal.frozen_dense h m hm
  exact lt_of_obj? hd

theorem SVal.inner_of_objs {st st' : State} {l : Loc} {v : SVal} (h : v.Holds st l)
    (ho : st'.objs = st.objs) (hi : st'.intrinsics = st.intrinsics) : v.inner st' l = v.inner st l :=
  SVal.inner_frame h (fun m _ => by simp [State.obj?, ho]) hi

/-- The locations of an instance's object fields are kept by a state that keeps its object. -/
theorem SVal.fieldLocs_kept {st st' : State} {l : Loc} {v : SVal} (h : st'.obj? l = st.obj? l) :
    v.fieldLocs st' l = v.fieldLocs st l := by
  cases v <;> simp [SVal.fieldLocs, h]

/-- The pairs inside an object are kept by a state that keeps the object, the arrays inside it and
its object fields, and its pairs. -/
theorem SVal.frozen_frame {st st' : State} {l : Loc} {v : SVal} (h : v.Holds st l)
    (hobj : ∀ m ∈ l :: (v.inner st l ++ v.frozen st l ++ v.fieldLocs st l), st'.obj? m = st.obj? m)
    (hi : st'.intrinsics = st.intrinsics) :
    v.frozen st' l = v.frozen st l := by
  cases v with
  | nest N => exact (N.frame h (fun m hm => hobj m (by
      rcases List.mem_cons.1 hm with rfl | hm
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm))) hi).2.2
  | inst fs =>
    obtain ⟨P, ls, hlen, ho, hf, -⟩ := h
    have hl : st'.obj? l = st.obj? l := hobj l (List.mem_cons_self ..)
    rw [SVal.frozen_inst ho, SVal.frozen_inst (hl.trans ho)]
    refine flatMap_fieldFrozen_congr fun p hp hob => (SVal.FieldHolds.frame (hf p hp hob).1 (fun m hm => hobj m ?_) hi).2
    refine List.mem_cons_of_mem _ (List.mem_append.2 ?_)
    rcases List.mem_cons.1 hm with rfl | hm
    · exact .inr (by rw [SVal.fieldLocs_inst ho]; exact mem_objLocs hp hob)
    · refine .inl (List.mem_append_right _ ?_)
      rw [SVal.frozen_inst ho]; exact List.mem_flatMap.2 ⟨p, hp, hm⟩
  | _ => rfl

/-- Writing the object at `m` keeps an object at another location, unless it is an array of
records and `m` holds a record, a nested array with an array at `m`, or an instance whose object
field is at `m`, or `m` is one of its pairs. -/
theorem SVal.Holds.setObj {st : State} {l m : Loc} {o : Obj} {v : SVal} (h : v.Holds st l) (hl : l ≠ m)
    (hr : ∀ rs, v = .records rs → ∀ fs, st.obj? m ≠ some (recordObject st.intrinsics.objectPrototype fs))
    (hn : m ∉ v.inner st l) (hi : m ∉ v.fieldLocs st l) (hz : m ∉ v.frozen st l) :
    v.Holds { st with objs := st.objs.set! m o } l := by
  cases v with
  | inst fs =>
    obtain ⟨P, ls, hlen, ho, hf, hnd⟩ := h
    rw [SVal.fieldLocs_inst ho] at hi
    rw [SVal.frozen_inst ho] at hz
    refine ⟨P, ls, hlen, by simpa [Ne.symm hl] using ho, fun p hp hob => ⟨?_, (hf p hp hob).2⟩, hnd⟩
    exact ((hf p hp hob).1.setObj (fun e => hi (by rw [← e]; exact mem_objLocs hp hob))
      fun hm => hz (List.mem_flatMap.2 ⟨p, hp, hm⟩)).1
  | arr vs => simpa [SVal.Holds, DenseArray, Ne.symm hl] using h
  | record fs => simpa [SVal.Holds, Ne.symm hl] using h
  | records rs =>
    obtain ⟨refs, hd, hn, hf⟩ := h
    refine ⟨refs, by simpa [DenseArray, Ne.symm hl] using hd, hn, fun p hp => ?_⟩
    have hr' := hf p hp
    have hne : m ≠ p.1 := by intro e; rw [← e] at hr'; exact hr rs rfl p.2 hr'
    simpa [hne] using hr'
  | nest N =>
    refine (N.frame (st' := { st with objs := st.objs.set! m o }) h (fun k hk => ?_) rfl).1
    have hne : m ≠ k := by
      rintro rfl
      rcases List.mem_cons.1 hk with hk | hk
      · exact hl hk.symm
      · rcases List.mem_append.1 hk with hk | hk
        · exact hn hk
        · exact hz hk
    simp [hne]
  | fn => obtain ⟨o, c, ho, hc⟩ := h; exact ⟨o, c, by simpa [Ne.symm hl] using ho, hc⟩
  | _ => trivial

/-- The arrays inside a nested array are kept by writing the object at another location. -/
theorem SVal.inner_setObj {st : State} {l m : Loc} {o : Obj} {v : SVal} (h : v.Holds st l) (hl : l ≠ m)
    (hn : m ∉ v.inner st l) (hz : m ∉ v.frozen st l) :
    v.inner { st with objs := st.objs.set! m o } l = v.inner st l := by
  refine SVal.inner_frame h (fun k hk => ?_) rfl
  have hne : m ≠ k := by
    rintro rfl
    rcases List.mem_cons.1 hk with hk | hk
    · exact hl hk.symm
    · rcases List.mem_append.1 hk with hk | hk
      · exact hn hk
      · exact hz hk
  simp [hne]

/-- The pairs inside an object are kept by writing the object at another location. -/
theorem SVal.frozen_setObj {st : State} {l m : Loc} {o : Obj} {v : SVal} (h : v.Holds st l) (hl : l ≠ m)
    (hn : m ∉ v.inner st l) (hi : m ∉ v.fieldLocs st l) (hz : m ∉ v.frozen st l) :
    v.frozen { st with objs := st.objs.set! m o } l = v.frozen st l := by
  refine SVal.frozen_frame h (fun k hk => ?_) rfl
  have hne : m ≠ k := by
    rintro rfl
    rcases List.mem_cons.1 hk with hk | hk
    · exact hl hk.symm
    · rcases List.mem_append.1 hk with hk | hk
      · rcases List.mem_append.1 hk with hk | hk
        · exact hn hk
        · exact hz hk
      · exact hi hk
  simp [hne]

theorem SVal.Holds.of_objs {st st' : State} {l : Loc} {v : SVal} (h : v.Holds st l)
    (ho : st'.objs = st.objs) (hi : st'.intrinsics = st.intrinsics) : v.Holds st' l := by
  have hobj : ∀ m, st'.obj? m = st.obj? m := fun m => by simp [State.obj?, ho]
  cases v with
  | arr vs => simp only [SVal.Holds, DenseArray, hobj, hi]; exact h
  | record fs => simp only [SVal.Holds, hobj, hi]; exact h
  | records rs => simp only [SVal.Holds, DenseArray, hobj, hi]; exact h
  | nest N => exact (N.frame h (fun m _ => hobj m) hi).1
  | fn => simp only [SVal.Holds, hobj]; exact h
  | inst fs =>
    obtain ⟨P, ls, hlen, hob, hf, hnd⟩ := h
    exact ⟨P, ls, hlen, by rw [hobj]; exact hob, fun p hp hb => ⟨((hf p hp hb).1.of_objs ho hi).1, (hf p hp hb).2⟩, hnd⟩
  | _ => trivial

theorem SVal.frozen_of_objs {st st' : State} {l : Loc} {v : SVal} (h : v.Holds st l)
    (ho : st'.objs = st.objs) (hi : st'.intrinsics = st.intrinsics) : v.frozen st' l = v.frozen st l :=
  SVal.frozen_frame h (fun m _ => by simp [State.obj?, ho]) hi

/-- An object is kept by a state that keeps every object except those at `ms`, which are not its
own, not its arrays, object fields or pairs and, for an array of records, not records. -/
theorem SVal.Holds.frame {st st' : State} {l : Loc} {ms : List Loc} {v : SVal} (h : v.Holds st l)
    (hobj : ∀ k, k < st.objs.size → k ∉ ms → st'.obj? k = st.obj? k) (hint : st'.intrinsics = st.intrinsics)
    (hl : l ∉ ms)
    (hr : ∀ rs, v = .records rs → ∀ m ∈ ms, ∀ fs, st.obj? m ≠ some (recordObject st.intrinsics.objectPrototype fs))
    (hn : ∀ m ∈ ms, m ∉ v.inner st l) (hi : ∀ m ∈ ms, m ∉ v.fieldLocs st l)
    (hz : ∀ m ∈ ms, m ∉ v.frozen st l) : v.Holds st' l := by
  cases v with
  | arr ws => simp only [SVal.Holds, DenseArray] at h ⊢; rw [hobj l (lt_of_obj? h) hl, hint]; exact h
  | record fs => simp only [SVal.Holds] at h ⊢; rw [hobj l (lt_of_obj? h) hl, hint]; exact h
  | records rs =>
    obtain ⟨refs, hdr, hn, hf⟩ := h
    refine ⟨refs, ?_, hn, fun p hp => ?_⟩
    · simp only [DenseArray] at hdr ⊢; rw [hobj l (lt_of_obj? hdr) hl, hint]; exact hdr
    · have hr' := hf p hp
      have hne : p.1 ∉ ms := by intro hm; exact hr rs rfl p.1 hm p.2 hr'
      rw [hobj p.1 (lt_of_obj? hr') hne, hint]; exact hr'
  | inst fs =>
    obtain ⟨P, ls, hlen, ho, hf, hnd⟩ := h
    have hi' : ∀ m ∈ ms, m ∉ objLocs fs ls := fun m hm => by rw [← SVal.fieldLocs_inst ho]; exact hi m hm
    have hz' : ∀ m ∈ ms, m ∉ (fs.zip ls).flatMap fun p => p.1.2.fieldFrozen st p.2 := fun m hm => by
      rw [← SVal.frozen_inst ho]; exact hz m hm
    refine ⟨P, ls, hlen, by rw [hobj l (lt_of_obj? ho) hl]; exact ho, fun p hp hob => ⟨?_, (hf p hp hob).2⟩, hnd⟩
    have hfh := (hf p hp hob).1
    refine (SVal.FieldHolds.frame hfh (fun k hk => ?_) hint).1
    rcases List.mem_cons.1 hk with rfl | hk
    · exact hobj _ (SVal.FieldHolds.lt hfh) fun hm => hi' _ hm (mem_objLocs hp hob)
    · obtain ⟨vs, hd⟩ := SVal.FieldHolds.frozen_lt hfh k hk
      exact hobj k (lt_of_obj? hd) fun hm => hz' _ hm (List.mem_flatMap.2 ⟨p, hp, hk⟩)
  | nest N =>
    refine (N.frame h (fun k hk => ?_) hint).1
    refine hobj k (N.lt h k hk) fun hm => ?_
    rcases List.mem_cons.1 hk with rfl | hk
    · exact hl hm
    · rcases List.mem_append.1 hk with hk | hk
      · exact hn _ hm hk
      · exact hz _ hm hk
  | fn => obtain ⟨o, c, ho, hc⟩ := h; exact ⟨o, c, by rw [hobj l (lt_of_obj? ho) hl]; exact ho, hc⟩
  | _ => trivial

/-- The object fields of an instance are allocated. -/
theorem SVal.fieldLocs_lt {st : State} {l : Loc} {v : SVal} (h : v.Holds st l) :
    ∀ m ∈ v.fieldLocs st l, m < st.objs.size := by
  cases v with
  | inst fs =>
    obtain ⟨P, ls, -, ho, hf, -⟩ := h
    intro m hm
    rw [SVal.fieldLocs_inst ho] at hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    obtain ⟨hp, hob⟩ := List.mem_filter.1 hp
    exact SVal.FieldHolds.lt (hf p hp hob).1
  | _ => intro m hm; simp [SVal.fieldLocs] at hm

theorem SVal.Holds.lt {st : State} {l : Loc} {v : SVal} (h : v.Holds st l) (hv : v.isObj = true) :
    l < st.objs.size := by
  cases v with
  | arr vs => exact lt_of_obj? h
  | record fs => exact lt_of_obj? h
  | records rs => obtain ⟨_, hd, _, _⟩ := h; exact lt_of_obj? hd
  | inst fs => obtain ⟨_, _, _, ho, _⟩ := h; exact lt_of_obj? ho
  | nest N => exact N.lt h l (List.mem_cons_self ..)
  | fn => obtain ⟨_, _, ho, _⟩ := h; exact lt_of_obj? ho
  | _ => simp [SVal.isObj] at hv

/-- A dense array is not a record. -/
theorem DenseArray.not_record {st : State} {m : Loc} {vs : List Value} (hm : DenseArray st m vs) :
    ∀ fs, st.obj? m ≠ some (recordObject st.intrinsics.objectPrototype fs) := by
  intro fs he
  rw [hm] at he
  cases he

theorem SVal.inner_scalar {v : SVal} (h : v.isObj = false) (st : State) (l : Loc) : v.inner st l = [] := by
  cases v <;> simp_all [SVal.isObj, SVal.inner]

/-- The arrays inside a nested array are arrays. -/
theorem SVal.inner_dense {st : State} {l : Loc} {v : SVal} (h : v.Holds st l) :
    ∀ m ∈ v.inner st l, ∃ vs, DenseArray st m vs := by
  cases v with
  | nest N => exact fun m hm => N.dense h m (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
  | _ => intro m hm; cases hm

/-- An object that is not an array is not inside a nested array. -/
theorem SVal.not_mem_inner {st : State} {l m : Loc} {v : SVal} (h : v.Holds st l) {o : Obj}
    (hm : st.obj? m = some o) (hk : ∀ n, o.kind ≠ .array n true) : m ∉ v.inner st l := by
  intro hin
  obtain ⟨vs, hd⟩ := SVal.inner_dense h m hin
  rw [show st.obj? m = _ from hd] at hm; cases hm
  exact hk _ rfl

/-- An object that is not an array is not one of the pairs inside an object. -/
theorem SVal.not_mem_frozen {st : State} {l m : Loc} {v : SVal} (h : v.Holds st l) {o : Obj}
    (hm : st.obj? m = some o) (hk : ∀ n, o.kind ≠ .array n true) : m ∉ v.frozen st l := by
  intro hin
  obtain ⟨vs, hd⟩ := SVal.frozen_dense h m hin
  rw [show st.obj? m = _ from hd] at hm; cases hm
  exact hk _ rfl

theorem SVal.fieldLocs_nil {v : SVal} (h : v.isObj = false) (st : State) (l : Loc) :
    v.fieldLocs st l = [] := by
  cases v <;> simp_all [SVal.isObj, SVal.fieldLocs]

/-- The locations an object's contents depend on are allocated. -/
theorem SVal.deps_lt {st : State} {l : Loc} {v : SVal} (h : v.Holds st l) (hv : v.isObj = true) :
    ∀ m ∈ l :: (v.inner st l ++ v.frozen st l ++ v.fieldLocs st l), m < st.objs.size := by
  intro m hm
  rcases List.mem_cons.1 hm with rfl | hm
  · exact h.lt hv
  · rcases List.mem_append.1 hm with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · exact SVal.inner_lt h m hm
      · exact SVal.frozen_lt h m hm
    · exact SVal.fieldLocs_lt h m hm

/-- The arrays inside an object, its pairs and its object fields are kept by a state that keeps the
objects they are at. -/
theorem SVal.deps_frame {st st' : State} {l : Loc} {v : SVal} (h : v.Holds st l)
    (hall : ∀ m ∈ l :: (v.inner st l ++ v.frozen st l ++ v.fieldLocs st l), st'.obj? m = st.obj? m)
    (hi : st'.intrinsics = st.intrinsics) :
    v.inner st' l = v.inner st l ∧ v.frozen st' l = v.frozen st l ∧ v.fieldLocs st' l = v.fieldLocs st l := by
  refine ⟨SVal.inner_frame h (fun m hm => hall m ?_) hi, SVal.frozen_frame h hall hi,
    SVal.fieldLocs_kept (hall l (List.mem_cons_self ..))⟩
  rcases List.mem_cons.1 hm with rfl | hm
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)

theorem SVal.deps_kept {st st' : State} {l : Loc} {v : SVal} (h : v.Holds st l) (hv : v.isObj = true)
    (hk : ∀ k, k < st.objs.size → st'.obj? k = st.obj? k) (hi : st'.intrinsics = st.intrinsics) :
    v.inner st' l = v.inner st l ∧ v.frozen st' l = v.frozen st l ∧ v.fieldLocs st' l = v.fieldLocs st l :=
  SVal.deps_frame h (fun m hm => hk m (SVal.deps_lt h hv m hm)) hi

end holds

section okKept

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

/-- The receiver clause in a state that keeps the objects. -/
theorem RecvOk.kept {Δ : Fn ν} {L : ν → Loc} {scs : List (Scope ν)} {s : σ} {st st' : State}
    (h : RecvOk Δ L scs s st) (hk : Kept st st') : RecvOk Δ L scs s st' := by
  intro r hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := h r hr
  exact ⟨h1, h2, h3, h4.kept hk, h5⟩

omit [VarNames ν] in
/-- The instance clause in a state that keeps the objects, the instances being older. -/
theorem InnerOk.kept {Δ : Fn ν} {L : ν → Loc} {scs : List (Scope ν)} {s : σ} {st st' : State}
    (h : InnerOk Δ L scs s st) (hk : Kept st st')
    (hl : ∀ x, LiveR Δ scs x → ∀ fs, Vars.val s x = .inst fs → L x < st.objs.size)
    (hin : ∀ y, LiveR Δ scs y → (Vars.val s y).inner st' (L y) = (Vars.val s y).inner st (L y)) :
    InnerOk Δ L scs s st' := by
  have he : ∀ x, LiveR Δ scs x → (Vars.val s x).fieldLocs st' (L x) = (Vars.val s x).fieldLocs st (L x) := by
    intro x hx
    cases hv : Vars.val s x with
    | inst fs => exact SVal.fieldLocs_kept (hk.obj _ (hl x hx fs hv))
    | _ => rfl
  intro x hx m hm
  rw [he x hx] at hm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h x hx m hm
  exact ⟨h1, h2, h3, fun y hy hne => by rw [he y hy]; exact h4 y hy hne, h5, fun y hy => by rw [hin y hy]; exact h6 y hy⟩

omit [VarNames ν] in
/-- The prototype clause in a state that keeps the objects. -/
theorem ProtosOk.kept {Δ : Fn ν} {L : ν → Loc} {scs : List (Scope ν)} {s : σ} {st st' : State}
    (h : ProtosOk Δ L scs s st) (hk : Kept st st') : ProtosOk Δ L scs s st' := by
  intro p hp hx fs hfs
  have := h p hp hx fs hfs
  have hlt : L p.1 < st.objs.size := by
    simp only [protoOf, Option.bind_eq_some_iff] at this
    obtain ⟨o, ho, -⟩ := this; exact lt_of_obj? ho
  simp only [protoOf, hk.obj _ hlt]; exact this

end okKept
section nestOk

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

omit [VarNames ν] in
/-- `NestOk` for other scopes, states and contexts in which the object variables were object
variables, with the same locations and the same arrays inside them. -/
theorem NestOk.transport {Δ Δ' : Fn ν} {L L' : ν → Loc} {scs scs' : List (Scope ν)} {s s' : σ}
    {st st' : State} (h : NestOk Δ L scs s st)
    (hx : ∀ x, Live scs' x → (Vars.val s' x).isObj = true → Live scs x ∧ (Vars.val s x).isObj = true ∧
      L' x = L x ∧ (Vars.val s' x).inner st' (L' x) = (Vars.val s x).inner st (L x))
    (hrealm : Δ'.realm.objs.size = Δ.realm.objs.size) (hs₀ : Δ'.s₀.objs.size = Δ.s₀.objs.size)
    (hwr : Δ'.writable = Δ.writable) (htemps : ∀ p ∈ Δ'.temps, p ∈ Δ.temps) :
    NestOk Δ' L' scs' s' st' := by
  intro x hx'
  by_cases ho : (Vars.val s' x).isObj = true
  · obtain ⟨hl, ho', hL, hin⟩ := hx x hx' ho
    obtain ⟨h1, h2⟩ := h x hl
    rw [hin, hwr, hL]
    refine ⟨fun m hm => ?_, h2⟩
    obtain ⟨a, b, d⟩ := h1 m hm
    refine ⟨hrealm ▸ a, fun hw => ⟨hs₀ ▸ (b hw).1, fun p hp => (b hw).2 p (htemps p hp)⟩, fun y hy hoy hne hw => ?_⟩
    obtain ⟨hly, hoy', hLy, hiny⟩ := hx y hy hoy
    rw [hiny, hLy]
    exact d y hly hoy' hne hw
  · rw [SVal.inner_scalar (by simpa using ho)]
    exact ⟨fun m hm => (by cases hm), fun _ => by simp⟩

omit [VarNames ν] in
/-- `NestOk` for a state with the same objects. -/
theorem NestOk.of_objs {Δ : Fn ν} {L : ν → Loc} {scs : List (Scope ν)} {s : σ} {st st' : State}
    (h : NestOk Δ L scs s st)
    (hin : ∀ x, Live scs x → (Vars.val s x).inner st' (L x) = (Vars.val s x).inner st (L x)) :
    NestOk Δ L scs s st' :=
  h.transport (fun x hx ho => ⟨hx, ho, rfl, hin x hx⟩) rfl rfl rfl fun _ hp => hp

omit [VarNames ν] in
/-- `NestOk` where no variable holds a nested array. -/
theorem NestOk.of_flat {Δ : Fn ν} {L : ν → Loc} {scs : List (Scope ν)} {s : σ} {st : State}
    (hflat : ∀ (s : σ) y st l, (Vars.val s y).inner st l = []) : NestOk Δ L scs s st :=
  fun x _ => ⟨fun m hm => by simp [hflat] at hm, fun _ => by simp [hflat]⟩

end nestOk

section frozenOk

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

omit [VarNames ν] in
/-- `FrozenOk` for other scopes, states and contexts in which the variables have the same
locations, no more pairs, and, for objects, no more arrays inside them and object fields. -/
theorem FrozenOk.transport {Δ Δ' : Fn ν} {L L' : ν → Loc} {scs scs' : List (Scope ν)} {s s' : σ}
    {st st' : State} (h : FrozenOk Δ L scs s st)
    (hx : ∀ x, LiveR Δ' scs' x →
      (∀ m, FrozenAt Δ' L' s' st' x m → LiveR Δ scs x ∧ FrozenAt Δ L s st x m) ∧
      ((Vars.val s' x).isObj = true → (x ∈ Δ'.writable ∨ ∃ fs, Vars.val s' x = .inst fs) →
        LiveR Δ scs x ∧ L' x = L x ∧ (Vars.val s x).isObj = true ∧
        (∀ m ∈ (Vars.val s' x).inner st' (L' x), m ∈ (Vars.val s x).inner st (L x)) ∧
        (∀ m ∈ (Vars.val s' x).fieldLocs st' (L' x), m ∈ (Vars.val s x).fieldLocs st (L x)) ∧
        (x ∈ Δ.writable ∨ ∃ fs, Vars.val s x = .inst fs)))
    (hprov : ∀ m, Δ.realm.objs.size ≤ m ∧ (Δ.s₀.objs.size ≤ m ∨ m ∈ Δ.pins.map Prod.snd ∨ m ∈ Δ.shared) →
      Δ'.realm.objs.size ≤ m ∧ (Δ'.s₀.objs.size ≤ m ∨ m ∈ Δ'.pins.map Prod.snd ∨ m ∈ Δ'.shared)) :
    FrozenOk Δ' L' scs' s' st' := by
  intro x hx' m hm
  obtain ⟨hxl, hfz⟩ := (hx x hx').1 m hm
  obtain ⟨hp, hdis⟩ := h x hxl m hfz
  refine ⟨hprov m hp, fun y hy hoy hwy => ?_⟩
  obtain ⟨hyl, hLy, hoy', hin, hfl, hw⟩ := (hx y hy).2 hoy hwy
  obtain ⟨h1, h2, h3⟩ := hdis y hyl hoy' hw
  exact ⟨by rw [hLy]; exact h1, fun hm' => h2 (hin m hm'), fun hm' => h3 (hfl m hm')⟩

omit [VarNames ν] in
/-- `FrozenOk` in a state that keeps the objects of the live values. -/
theorem FrozenOk.kept {Δ : Fn ν} {L : ν → Loc} {scs : List (Scope ν)} {s : σ} {st st' : State}
    (h : FrozenOk Δ L scs s st) (hk : ∀ k, k < st.objs.size → st'.obj? k = st.obj? k)
    (hi : st'.intrinsics = st.intrinsics)
    (hd : ∀ x, LiveR Δ scs x → (Vars.val s x).isObj = true → (Vars.val s x).Holds st (L x)) :
    FrozenOk Δ L scs s st' := by
  have hdeps : ∀ x, LiveR Δ scs x →
      (Vars.val s x).inner st' (L x) = (Vars.val s x).inner st (L x) ∧
      (Vars.val s x).frozen st' (L x) = (Vars.val s x).frozen st (L x) ∧
      (Vars.val s x).fieldLocs st' (L x) = (Vars.val s x).fieldLocs st (L x) := by
    intro x hx
    by_cases ho : (Vars.val s x).isObj = true
    · exact SVal.deps_kept (hd x hx ho) ho hk hi
    · have ho' : (Vars.val s x).isObj = false := by simpa using ho
      simp [SVal.inner_of_not_obj ho', SVal.frozen_of_not_obj ho', SVal.fieldLocs_nil ho']
  exact h.transport (fun x hx => ⟨fun m hm => ⟨hx, by unfold FrozenAt at hm ⊢; rwa [(hdeps x hx).2.1] at hm⟩,
    fun ho hw => ⟨hx, rfl, ho, fun m hm => by rwa [(hdeps x hx).1] at hm,
      fun m hm => by rwa [(hdeps x hx).2.2] at hm, hw⟩⟩) fun _ h => h

omit [VarNames ν] in
/-- `FrozenOk` where no variable holds a pair. -/
theorem FrozenOk.of_none {Δ : Fn ν} {L : ν → Loc} {scs : List (Scope ν)} {s : σ} {st : State}
    (hv : Δ.frozenVars = []) (hz : ∀ x, LiveR Δ scs x → (Vars.val s x).frozen st (L x) = []) :
    FrozenOk Δ L scs s st := by
  rintro x hx m (⟨hm, -, -⟩ | hm)
  · rw [hv] at hm; cases hm
  · rw [hz x hx] at hm; cases hm

end frozenOk

namespace RepL

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {L : ν → Loc} {s : σ} {st : State}

theorem nodup' {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) :
    ("arguments" :: names scs).Nodup :=
  h.nodup.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))

theorem this_not_mem {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) :
    "this" ∉ names scs :=
  (List.nodup_cons.1 (List.nodup_cons.1 h.nodup).2).1

/-- No variable of the scopes is the receiver. -/
theorem live_ne_recv {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {y r : ν}
    (hy : Live scs y) (hr : Δ.recv = some r) : y ≠ r := by
  rintro rfl
  obtain ⟨sl, hsl, rfl, -⟩ := hy
  exact h.this_not_mem ((h.recv _ hr).1 ▸ List.mem_map_of_mem (f := fun sl => VarNames.name sl.var) hsl)

/-- The contents of a variable of the scopes or the receiver that holds an object. -/
theorem holdsR {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : LiveR Δ scs x) (ho : (Vars.val s x).isObj = true) : (Vars.val s x).Holds st (L x) := by
  rcases hx with hx | hx
  · exact (h.objs x hx ho).1
  · exact (h.recv x hx).2.2.2.1

/-- The object fields of a variable are kept by a state that keeps the objects. -/
theorem fieldLocs_eq {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {st' : State}
    (hk : ∀ l, l < st.objs.size → st'.obj? l = st.obj? l) {x : ν} (hx : LiveR Δ scs x) :
    (Vars.val s x).fieldLocs st' (L x) = (Vars.val s x).fieldLocs st (L x) := by
  cases hv : Vars.val s x with
  | inst fs =>
    have := h.holdsR hx (by rw [hv]; rfl)
    rw [hv] at this
    exact SVal.fieldLocs_kept (hk _ (this.lt rfl))
  | _ => rfl

theorem recvOk_kept {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {st' : State}
    (hk : ∀ (v : SVal) l, v.Holds st l → v.Holds st' l) : RecvOk Δ L scs s st' := by
  intro r hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.recv r hr
  exact ⟨h1, h2, h3, hk _ _ h4, h5⟩

theorem protosOk_kept {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {st' : State}
    (hk : ∀ l, l < st.objs.size → st'.obj? l = st.obj? l) : ProtosOk Δ L scs s st' := by
  intro p hp hx fs hfs
  have := h.protos p hp hx fs hfs
  have hlt : L p.1 < st.objs.size := by
    simp only [protoOf, Option.bind_eq_some_iff] at this
    obtain ⟨o, ho, -⟩ := this; exact lt_of_obj? ho
  simp only [protoOf, hk _ hlt]; exact this

/-- The arrays inside a variable, its pairs and its object fields are kept by a state that keeps the
objects. -/
theorem deps_eq {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {st' : State}
    (hk : ∀ l, l < st.objs.size → st'.obj? l = st.obj? l) (hi : st'.intrinsics = st.intrinsics) {x : ν}
    (hx : LiveR Δ scs x) :
    (Vars.val s x).inner st' (L x) = (Vars.val s x).inner st (L x) ∧
      (Vars.val s x).frozen st' (L x) = (Vars.val s x).frozen st (L x) ∧
      (Vars.val s x).fieldLocs st' (L x) = (Vars.val s x).fieldLocs st (L x) := by
  by_cases ho : (Vars.val s x).isObj = true
  · exact SVal.deps_kept (h.holdsR hx ho) ho hk hi
  · have ho' : (Vars.val s x).isObj = false := by simpa using ho
    simp [SVal.inner_of_not_obj ho', SVal.frozen_of_not_obj ho', SVal.fieldLocs_nil ho']

theorem innerOk_kept {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {st' : State}
    (hk : ∀ l, l < st.objs.size → st'.obj? l = st.obj? l) (hi : st'.intrinsics = st.intrinsics) :
    InnerOk Δ L scs s st' := by
  intro x hx m hm
  rw [h.fieldLocs_eq hk hx] at hm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner x hx m hm
  exact ⟨h1, h2, h3, fun y hy hne => by rw [h.fieldLocs_eq hk hy]; exact h4 y hy hne, h5,
    fun y hy => by rw [(h.deps_eq hk hi hy).1]; exact h6 y hy⟩

theorem frozenOk_of_deps {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {st' : State}
    (hdep : ∀ x, LiveR Δ scs x → (Vars.val s x).isObj = true →
      (Vars.val s x).inner st' (L x) = (Vars.val s x).inner st (L x) ∧
      (Vars.val s x).frozen st' (L x) = (Vars.val s x).frozen st (L x) ∧
      (Vars.val s x).fieldLocs st' (L x) = (Vars.val s x).fieldLocs st (L x)) :
    FrozenOk Δ L scs s st' := by
  refine h.frozen.transport (fun x hx => ⟨fun m hm => ⟨hx, ?_⟩,
    fun ho hw => ⟨hx, rfl, ho, fun m hm => by rwa [(hdep x hx ho).1] at hm,
      fun m hm => by rwa [(hdep x hx ho).2.2] at hm, hw⟩⟩) fun _ h => h
  unfold FrozenAt at hm ⊢
  by_cases ho : (Vars.val s x).isObj = true
  · rwa [(hdep x hx ho).2.1] at hm
  · have ho' : (Vars.val s x).isObj = false := by simpa using ho
    simp only [SVal.frozen_of_not_obj ho'] at hm ⊢; exact hm

theorem frozenOk_kept {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {st' : State}
    (hk : ∀ l, l < st.objs.size → st'.obj? l = st.obj? l) (hi : st'.intrinsics = st.intrinsics) :
    FrozenOk Δ L scs s st' :=
  h.frozen.transport (fun x hx => ⟨fun m hm => ⟨hx, by
      unfold FrozenAt at hm ⊢; rwa [(h.deps_eq hk hi hx).2.1] at hm⟩,
    fun ho hw => ⟨hx, rfl, ho, fun m hm => by rwa [(h.deps_eq hk hi hx).1] at hm,
      fun m hm => by rwa [(h.deps_eq hk hi hx).2.2] at hm, hw⟩⟩) fun _ h => h

/-- The receiver, instance, prototype and pair clauses in a state with the same objects. -/
theorem ext_objs {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {st' : State}
    (hobjs : st'.objs = st.objs) (hi : st'.intrinsics = st.intrinsics) :
    RecvOk Δ L scs s st' ∧ InnerOk Δ L scs s st' ∧ ProtosOk Δ L scs s st' ∧ FrozenOk Δ L scs s st' :=
  have hk : ∀ l, l < st.objs.size → st'.obj? l = st.obj? l := fun l _ => by simp [State.obj?, hobjs]
  ⟨h.recvOk_kept fun _ _ hd => hd.of_objs hobjs hi, h.innerOk_kept hk hi, h.protosOk_kept hk, h.frozenOk_kept hk hi⟩

/-- The receiver, instance, prototype and pair clauses after a step that changes, among the
objects, only those of the variables `xs` of the scopes, which may be written, and hold objects
other than instances before and after, with no new pairs or arrays inside them. -/
theorem ext_changes {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) (xs : List ν)
    (hxs : ∀ x ∈ xs, Live scs x ∧ x ∈ Δ.writable ∧ (Vars.val s x).isObj = true)
    {s' : σ} (hni' : ∀ x ∈ xs, ∀ fs, Vars.val s' x ≠ .inst fs) (hother : ∀ y, y ∉ xs → Vars.val s' y = Vars.val s y)
    (hkind : ∀ y, (Vars.val s' y).isObj = (Vars.val s y).isObj)
    {st' : State} (hobj : ∀ l, l < st.objs.size → l ∉ xs.map L → st'.obj? l = st.obj? l)
    (hint : st'.intrinsics = st.intrinsics)
    (hrecs : ∀ y, LiveR Δ scs y → ∀ rs, Vars.val s y = .records rs → ∀ x ∈ xs,
      ∀ fs, st.obj? (L x) ≠ some (recordObject st.intrinsics.objectPrototype fs))
    (hfx : ∀ x ∈ xs, ∀ m ∈ (Vars.val s' x).frozen st' (L x), m ∈ (Vars.val s x).frozen st (L x))
    (hix : ∀ x ∈ xs, ∀ m ∈ (Vars.val s' x).inner st' (L x), m ∈ (Vars.val s x).inner st (L x)) :
    RecvOk Δ L scs s' st' ∧ InnerOk Δ L scs s' st' ∧ ProtosOk Δ L scs s' st' ∧ FrozenOk Δ L scs s' st' := by
  have hxr' : ∀ r, Δ.recv = some r → r ∉ xs := fun r hr hm => h.live_ne_recv (hxs r hm).1 hr rfl
  have hneR : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → y ∉ xs → L y ∉ xs.map L := by
    intro y hy hoy hne hm
    obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
    obtain ⟨hxl, hxw, hxo⟩ := hxs x hx
    rcases hy with hy | hy
    · exact h.distinct y x hy hxl hoy hxo (fun e => hne (e ▸ hx)) (.inr hxw) he.symm
    · exact (h.recv y hy).2.2.2.2.2.2.1 x hxl hxo he
  have hnin : ∀ y, LiveR Δ scs y → ∀ m ∈ xs.map L, m ∉ (Vars.val s y).fieldLocs st (L y) := by
    intro y hy m hm hm'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    exact (h.inner y hy _ hm').2.2.1 x (.inl (hxs x hx).1) (hxs x hx).2.2 rfl
  have hin : ∀ y, LiveR Δ scs y → y ∉ xs → (Vars.val s' y).fieldLocs st' (L y) = (Vars.val s y).fieldLocs st (L y) := by
    intro y hy hne
    rw [hother y hne]
    cases hv : Vars.val s y with
    | inst fs =>
      have hd := h.holdsR hy (by rw [hv]; rfl)
      rw [hv] at hd
      exact SVal.fieldLocs_kept (hobj _ (hd.lt rfl) (hneR y hy (by rw [hv]; rfl) hne))
    | _ => rfl
  have hinx : ∀ x ∈ xs, (Vars.val s' x).fieldLocs st' (L x) = [] := by
    intro x hx
    cases hv : Vars.val s' x with
    | inst fs => exact absurd hv (hni' x hx fs)
    | _ => rfl
  have hzx : ∀ y, LiveR Δ scs y → ∀ m ∈ xs.map L, m ∉ (Vars.val s y).frozen st (L y) := by
    intro y hy m hm hm'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    exact ((h.frozen y hy _ (.inr hm')).2 x (.inl (hxs x hx).1) (hxs x hx).2.2 (.inl (hxs x hx).2.1)).1 rfl
  have hdep : ∀ y, LiveR Δ scs y → y ∉ xs → (Vars.val s y).isObj = true →
      (Vars.val s y).inner st' (L y) = (Vars.val s y).inner st (L y) ∧
      (Vars.val s y).frozen st' (L y) = (Vars.val s y).frozen st (L y) ∧
      (Vars.val s y).fieldLocs st' (L y) = (Vars.val s y).fieldLocs st (L y) := by
    intro y hy hyx hoy
    have hd := h.holdsR hy hoy
    refine SVal.deps_frame hd (fun m hm => hobj m (SVal.deps_lt hd hoy m hm) fun hmx => ?_) hint
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hneR y hy hoy hyx hmx
    · rcases List.mem_append.1 hm with hm | hm
      · rcases List.mem_append.1 hm with hm | hm
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hmx
          obtain ⟨hxl, hxw, hxo⟩ := hxs x hx
          rcases hy with hy | hy
          · exact ((h.nest y hy).1 _ hm).2.2 x hxl hxo (fun e => hyx (e ▸ hx)) (.inr hxw) |>.1 rfl
          · obtain ⟨fs, hfs⟩ := (h.recv y hy).2.1
            rw [hfs] at hm; cases hm
        · exact hzx y hy m hmx hm
      · exact hnin y hy m hmx hm
  refine ⟨fun r hr => ?_, fun y hy m hm => ?_, fun p hp hy fs hfs => ?_, ?_⟩
  · have hrx := hxr' r hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
    rw [hother r hrx]
    exact ⟨h1, h2, h3, h4.frame hobj hint (hneR r (.inr hr) (isObj_of_inst h2) hrx) (fun rs e m hm => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm; exact hrecs r (.inr hr) rs e x hx)
        (fun m _ => by obtain ⟨fs, hfs⟩ := h2; rw [hfs]; exact List.not_mem_nil) (hnin r (.inr hr))
        (hzx r (.inr hr)), h5, h6,
      fun z hz hoz => by rw [hkind] at hoz; exact h7 z hz hoz, h8⟩
  · have hyx : y ∉ xs := by intro hm'; rw [hinx y hm'] at hm; cases hm
    rw [hin y hy hyx] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner y hy m hm
    refine ⟨h1, h2, fun z hz hoz => by rw [hkind] at hoz; exact h3 z hz hoz, fun z hz hzy => ?_, h5, fun z hz => ?_⟩
    · by_cases hzx : z ∈ xs
      · rw [hinx z hzx]; exact List.not_mem_nil
      · rw [hin z hz hzx]; exact h4 z hz hzy
    · by_cases hzx : z ∈ xs
      · exact fun hm' => h6 z hz (hix z hzx m hm')
      · rw [hother z hzx]
        by_cases hoz : (Vars.val s z).isObj = true
        · rw [(hdep z hz hzx hoz).1]; exact h6 z hz
        · rw [SVal.inner_scalar (by simpa using hoz)]; exact List.not_mem_nil
  · have hyx : p.1 ∉ xs := fun hm => hni' p.1 hm fs hfs
    rw [hother _ hyx] at hfs
    have hne := hneR p.1 hy (by rw [hfs]; rfl) hyx
    have := h.protos p hp hy fs hfs
    have hlt : L p.1 < st.objs.size := by
      simp only [protoOf, Option.bind_eq_some_iff] at this
      obtain ⟨o, ho, -⟩ := this; exact lt_of_obj? ho
    simp only [protoOf, hobj _ hlt hne]
    exact this
  · refine h.frozen.transport (fun x hx => ⟨fun m hm => ⟨hx, ?_⟩, fun hox hwx => ⟨hx, rfl, ?_⟩⟩) fun _ h => h
    · by_cases hxx : x ∈ xs
      · rcases hm with hm | hm
        · exact .inl ⟨hm.1, by rw [← hkind]; exact hm.2.1, hm.2.2⟩
        · exact .inr (hfx x hxx m hm)
      · unfold FrozenAt at hm ⊢
        rw [hother x hxx] at hm
        by_cases hox : (Vars.val s x).isObj = true
        · rwa [(hdep x hx hxx hox).2.1] at hm
        · have hox' : (Vars.val s x).isObj = false := by simpa using hox
          simp only [SVal.frozen_of_not_obj hox'] at hm ⊢; exact hm
    · have hox' : (Vars.val s x).isObj = true := by rw [← hkind]; exact hox
      by_cases hxx : x ∈ xs
      · refine ⟨hox', hix x hxx, fun m hm => (by rw [hinx x hxx] at hm; cases hm), .inl (hxs x hxx).2.1⟩
      · rw [hother x hxx] at hwx ⊢
        refine ⟨hox', fun m hm => ?_, fun m hm => ?_, hwx⟩
        · rwa [(hdep x hx hxx hox').1] at hm
        · rwa [(hdep x hx hxx hox').2.2] at hm

/-- The object fields of an instance are older than the state. -/
theorem fieldLocs_lt {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : LiveR Δ scs x) {m : Loc} (hm : m ∈ (Vars.val s x).fieldLocs st (L x)) : m < st.objs.size := by
  cases hv : Vars.val s x with
  | inst fs =>
    have hd := h.holdsR hx (by rw [hv]; rfl)
    rw [hv] at hd hm
    obtain ⟨P, ls, -, ho, hf, -⟩ := hd
    rw [SVal.fieldLocs_inst ho] at hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    obtain ⟨hp, hob⟩ := List.mem_filter.1 hp
    exact SVal.FieldHolds.lt (hf p hp hob).1
  | _ => rw [hv] at hm; simp [SVal.fieldLocs] at hm

/-- The value of an initialized variable. -/
theorem read {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L (E :: es) scs s st)
    {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true) :
    lookupVar st E (VarNames.name sl.var) = some ((Vars.val s sl.var).enc (L sl.var)) := by
  rw [h.chain.lookupVar_slot h.nodup' hsl]; simp [bindingOf, hinit]

theorem menv_lt_fenv {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) :
    Δ.menv < Δ.fenv := Nat.lt_of_lt_of_le h.menv h.fresh

/-- The contents of a live object variable. -/
theorem holds {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : Live scs x) {v : SVal} (hv : Vars.val s x = v) (ho : v.isObj = true) : v.Holds st (L x) := by
  subst hv; exact (h.objs x hx ho).1

/-- The arrays inside the variables' nested arrays are kept by a state that keeps the objects. -/
theorem inner_kept {Es : List EnvLoc} {scs : List (Scope ν)} {st' : State} (h : RepL Δ L Es scs s st)
    (hk : Kept st st') : ∀ x, Live scs x → (Vars.val s x).inner st' (L x) = (Vars.val s x).inner st (L x) := by
  intro x hx
  by_cases ho : (Vars.val s x).isObj = true
  · exact SVal.inner_kept (h.objs x hx ho).1 hk
  · simp only [SVal.inner_scalar (by simpa using ho)]

/-- The arrays inside the variables' nested arrays in a state with the same objects. -/
theorem inner_of_objs {Es : List EnvLoc} {scs : List (Scope ν)} {st' : State} (h : RepL Δ L Es scs s st)
    (ho : st'.objs = st.objs) (hi : st'.intrinsics = st.intrinsics) :
    ∀ x, Live scs x → (Vars.val s x).inner st' (L x) = (Vars.val s x).inner st (L x) := by
  intro x hx
  by_cases hob : (Vars.val s x).isObj = true
  · exact SVal.inner_of_objs (h.objs x hx hob).1 ho hi
  · simp only [SVal.inner_scalar (by simpa using hob)]

/-- A later world that keeps every cell. -/
theorem extend {Es : List EnvLoc} {scs : List (Scope ν)} {st' : State} (h : RepL Δ L Es scs s st)
    (hw : World st') (hx : Extends st st') (hh : st'.host = st.host) : RepL Δ L Es scs s st' where
  realmWorld := h.realmWorld
  world := hw
  realm := h.realm.trans hx
  keeps := h.keeps.trans (KeepsBut.of_extends hx)
  realm_s₀ := h.realm_s₀
  fresh := h.fresh
  menv := h.menv
  chain := h.chain.extend hx.env
  nodup := h.nodup
  oks := h.oks
  objs := fun x hx' ho => by
    obtain ⟨hd, h1, h3⟩ := h.objs x hx' ho
    exact ⟨hd.kept hx.kept, h1, h3⟩
  distinct := h.distinct
  pins := h.pins
  temps := fun p hp => by
    obtain ⟨h1, h3⟩ := h.temps p hp
    exact ⟨(hx.obj _ (lt_of_obj? h1)).trans h1, h3⟩
  nest := h.nest.of_objs (h.inner_kept hx.kept)
  recv := h.recvOk_kept fun _ _ hd => hd.kept hx.kept
  inner := h.innerOk_kept hx.obj hx.intrinsics
  protos := h.protosOk_kept hx.obj
  frozen := h.frozenOk_kept hx.obj hx.intrinsics
  host := h.host.congr hh

/-- The same state for a shallow state that agrees on the variables of the scopes and the
receiver. -/
theorem congr {Es : List EnvLoc} {scs : List (Scope ν)} {s' : σ} (h : RepL Δ L Es scs s st)
    (hv : ∀ sl ∈ scs.flatten, Vars.val s' sl.var = Vars.val s sl.var)
    (hrv : ∀ r, Δ.recv = some r → Vars.val s' r = Vars.val s r)
    (hrand : Vars.rand s' = Vars.rand s) : RepL Δ L Es scs s' st := by
  have hl : ∀ x, Live scs x → Vars.val s' x = Vars.val s x := by
    rintro x ⟨sl, hsl, rfl, -⟩; exact hv sl hsl
  have hlr : ∀ x, LiveR Δ scs x → Vars.val s' x = Vars.val s x := by
    rintro x (hx | hx)
    · exact hl x hx
    · exact hrv x hx
  exact ⟨h.realmWorld, h.world, h.realm, h.keeps, h.realm_s₀, h.fresh, h.menv, h.chain.congr hv, h.nodup,
    fun x hx => (hl x hx) ▸ h.oks x hx,
    fun x hx ho => by rw [hl x hx] at ho ⊢; exact h.objs x hx ho,
    fun x y hx hy ho1 ho2 => by rw [hl x hx] at ho1; rw [hl y hy] at ho2; exact h.distinct x y hx hy ho1 ho2,
    h.pins, fun p hp => by
      obtain ⟨h1, h3⟩ := h.temps p hp
      exact ⟨h1, fun x hx ho => by rw [hl x hx] at ho; exact h3 x hx ho⟩,
    h.nest.transport (fun x hx ho => ⟨hx, by rw [hl x hx] at ho; exact ho, rfl, by rw [hl x hx]⟩)
      rfl rfl rfl fun _ hp => hp,
    fun r hr => by
      rw [hrv r hr]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
      exact ⟨h1, h2, h3, h4, h5, h6, fun y hy ho => by rw [hl y hy] at ho; exact h7 y hy ho, h8⟩,
    fun x hx m hm => by
      rw [hlr x hx] at hm
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner x hx m hm
      exact ⟨h1, h2, fun y hy ho => by rw [hlr y hy] at ho; exact h3 y hy ho,
        fun y hy hne => by rw [hlr y hy]; exact h4 y hy hne, h5, fun y hy => by rw [hlr y hy]; exact h6 y hy⟩,
    fun p hp hx fs hfs => h.protos p hp hx fs (by rw [← hlr p.1 hx]; exact hfs),
    h.frozen.transport (fun x hx => ⟨fun m hm => ⟨hx, by unfold FrozenAt at hm ⊢; rwa [hlr x hx] at hm⟩,
      fun ho hw => by rw [hlr x hx] at ho hw ⊢; exact ⟨hx, rfl, ho, fun _ h => h, fun _ h => h, hw⟩⟩) fun _ h => h,
    by rw [hrand]; exact h.host⟩

/-- The receiver, instance and prototype clauses after a variable `x` that is not the receiver
gets a value that is not an object, the scopes making no other variable live, in a state with
the same objects. -/
theorem ext_scalar {Es : List EnvLoc} {scs scs' : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν} {s' : σ}
    {st' : State} (hlive : ∀ y, Live scs' y → y = x ∨ Live scs y) (hxr : ∀ r, Δ.recv = some r → r ≠ x)
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y) (hscalar' : (Vars.val s' x).isObj = false)
    (hobjs : st'.objs = st.objs) (hi : st'.intrinsics = st.intrinsics) :
    RecvOk Δ L scs' s' st' ∧ InnerOk Δ L scs' s' st' ∧ ProtosOk Δ L scs' s' st' ∧ FrozenOk Δ L scs' s' st' := by
  have hobj : ∀ l, st'.obj? l = st.obj? l := fun l => by simp [State.obj?, hobjs]
  have hliveR : ∀ y, LiveR Δ scs' y → y ≠ x → LiveR Δ scs y := by
    rintro y (hy | hy) hne
    · exact .inl ((hlive y hy).resolve_left hne)
    · exact .inr hy
  have hin : ∀ y, y ≠ x → (Vars.val s' y).fieldLocs st' (L y) = (Vars.val s y).fieldLocs st (L y) := by
    intro y hy
    rw [hother y hy]; exact SVal.fieldLocs_kept (hobj _)
  have hinx : (Vars.val s' x).fieldLocs st' (L x) = [] := SVal.fieldLocs_nil hscalar' _ _
  have hne : ∀ y, (Vars.val s' y).isObj = true → y ≠ x := fun y hy e => by
    subst e; rw [hscalar'] at hy; cases hy
  refine ⟨fun r hr => ?_, fun y hy m hm => ?_, fun p hp hy fs hfs => ?_, ?_⟩
  rotate_left 3
  · refine h.frozen.transport (fun y hy => ⟨fun m hm => ?_, fun hoy hwy => ?_⟩) fun _ h => h
    · have hyx : y ≠ x := by
        rintro rfl
        rcases hm with ⟨-, ho, -⟩ | hm
        · rw [hscalar'] at ho; cases ho
        · rw [SVal.frozen_of_not_obj hscalar'] at hm; cases hm
      refine ⟨hliveR y hy hyx, ?_⟩
      unfold FrozenAt at hm ⊢; rw [hother y hyx] at hm; rwa [(h.deps_eq (st' := st') (fun l _ => hobj l) hi (hliveR y hy hyx)).2.1] at hm
    · have hyx := hne y hoy
      rw [hother y hyx] at hoy hwy ⊢
      exact ⟨hliveR y hy hyx, rfl, hoy, fun m hm => by rwa [(h.deps_eq (st' := st') (fun l _ => hobj l) hi (hliveR y hy hyx)).1] at hm,
        fun m hm => by rwa [(h.deps_eq (st' := st') (fun l _ => hobj l) hi (hliveR y hy hyx)).2.2] at hm, hwy⟩
  · have hrx := hxr r hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
    rw [hother r hrx]
    refine ⟨h1, h2, h3, h4.of_objs hobjs hi, h5, h6, fun z hz ho => ?_, h8⟩
    have hzx := hne z ho
    rw [hother z hzx] at ho
    exact h7 z ((hlive z hz).resolve_left hzx) ho
  · have hyx : y ≠ x := by rintro rfl; rw [hinx] at hm; cases hm
    rw [hin y hyx] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner y (hliveR y hy hyx) m hm
    refine ⟨h1, h2, fun z hz ho => ?_, fun z hz hzy => ?_, h5, fun z hz => ?_⟩
    · have hzx := hne z ho
      rw [hother z hzx] at ho
      exact h3 z (hliveR z hz hzx) ho
    · by_cases hzx : z = x
      · subst hzx; rw [hinx]; exact List.not_mem_nil
      · rw [hin z hzx]; exact h4 z (hliveR z hz hzx) hzy
    · by_cases hzx : z = x
      · subst hzx; rw [SVal.inner_scalar hscalar']; exact List.not_mem_nil
      · rw [hother z hzx, (h.deps_eq (st' := st') (fun l _ => hobj l) hi (hliveR z hz hzx)).1]
        exact h6 z (hliveR z hz hzx)
  · have hyx : p.1 ≠ x := by
      intro e; rw [e] at hfs; rw [hfs] at hscalar'; cases hscalar'
    rw [hother _ hyx] at hfs
    simp only [protoOf, hobj]
    exact h.protos p hp (hliveR _ hy hyx) fs hfs

/-- Writing a scalar variable. -/
theorem assign {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L (E :: es) scs s st)
    {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true) (hmut : sl.mutable = true)
    {s' : σ} (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) (hrand : Vars.rand s' = Vars.rand s)
    (hscalar' : (Vars.val s' sl.var).isObj = false)
    (hok : (Vars.val s' sl.var).Ok) :
    ∃ st', run (JS.setBinding E (VarNames.name sl.var) ((Vars.val s' sl.var).enc (L sl.var))) st = (.ok ⟨⟩, st') ∧
      RepL Δ L (E :: es) scs s' st' ∧ st'.objs = st.objs := by
  obtain ⟨e, r, hr, h1, h2, hrun, hc⟩ := h.chain.setBinding h.nodup' hsl hinit hmut hother
  refine ⟨_, hrun, ?_, rfl⟩
  have hv : ∀ v, (some ((Vars.val s' sl.var).enc (L sl.var)) : Option Value) = some v → v.Valid st := by
    intro v hv; cases hv
    cases hs : Vars.val s' sl.var <;> simp_all [SVal.isObj, SVal.enc, Value.Valid]
  have hfresh : Δ.realm.envs.size ≤ e := by
    have := h.realm_s₀.envs_size; have := h.fresh; lomega
  obtain ⟨hw, hx⟩ := World.write (x := VarNames.name sl.var)
    (b := ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩) h.realmWorld h.realm h.world.cells hfresh hr hv
  have hval : ∀ x, x ≠ sl.var → Vars.val s' x = Vars.val s x := hother
  have hne : ∀ x, (Vars.val s' x).isObj = true → x ≠ sl.var := fun x hx e => by
    subst e; rw [hscalar'] at hx; cases hx
  have hslive : Live scs sl.var := ⟨sl, hsl, rfl, hinit⟩
  obtain ⟨hre, hin, hpr, hfz⟩ := h.ext_scalar (scs' := scs)
    (st' := writeBinding st e r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩)
    (fun y hy => .inr hy) (fun r hr e => h.live_ne_recv hslive hr e.symm) hother hscalar' rfl rfl
  refine ⟨h.realmWorld, hw, hx, ?_, h.realm_s₀, h.fresh, h.menv, hc, h.nodup, ?_, ?_, ?_, h.pins, ?_, ?_,
    hre, hin, hpr, hfz, by rw [hrand]; exact h.host.congr rfl⟩
  · exact h.keeps.of_objs rfl (by simp) (fun e' he' => by
      rw [writeBinding_env?]; simp only [show e ≠ e' by have := h.fresh; lomega, ↓reduceIte]) rfl rfl
  rotate_left 4
  · refine h.nest.transport (fun x hx ho => ?_) rfl rfl rfl fun _ hp => hp
    have hxe := hne x ho
    rw [hval x hxe] at ho ⊢
    exact ⟨hx, ho, rfl, h.inner_of_objs (by rfl) (by rfl) x hx⟩
  · intro x hx
    by_cases hxe : x = sl.var
    · subst hxe; exact hok
    · rw [hval x hxe]; exact h.oks x hx
  · intro x hx ho
    have hxe := hne x ho
    rw [hval x hxe] at ho ⊢
    obtain ⟨hd, h3, h4, h5⟩ := h.objs x hx ho
    exact ⟨hd.of_objs rfl rfl, h3, h4, h5⟩
  · intro x y hx hy ho1 ho2 hxy
    have hxe := hne x ho1
    have hye := hne y ho2
    rw [hval x hxe] at ho1; rw [hval y hye] at ho2
    exact h.distinct x y hx hy ho1 ho2 hxy
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    exact ⟨by simpa using h1, fun x hx ho => by
      have hxe := hne x ho; rw [hval x hxe] at ho; exact h3 x hx ho⟩

/-- An object the body may write is none of the pairs. -/
theorem notin_frozen {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : LiveR Δ scs x) (hobj : (Vars.val s x).isObj = true) (hwr : x ∈ Δ.writable ∨ ∃ fs, Vars.val s x = .inst fs)
    (y : ν) (hy : LiveR Δ scs y) : L x ∉ (Vars.val s y).frozen st (L y) := fun hm =>
  ((h.frozen y hy _ (.inr hm)).2 x hx hobj hwr).1 rfl

/-- `FrozenOk` after a write of the object at `w`, the object of a variable `x` the body writes, an
array inside it or one of its object fields, which is no object of another variable: `x` has no
new pairs, arrays inside it or object fields. -/
theorem frozenOk_write {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : LiveR Δ scs x) (hobx : (Vars.val s x).isObj = true) (hwr : x ∈ Δ.writable) {w : Loc}
    (hw : w = L x ∨ w ∈ (Vars.val s x).inner st (L x) ∨ w ∈ (Vars.val s x).fieldLocs st (L x))
    {s' : σ} {st' : State} (hst : ∀ k, k ≠ w → st'.obj? k = st.obj? k) (hi : st'.intrinsics = st.intrinsics)
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y)
    (hwd : ∀ y, LiveR Δ scs y → y ≠ x → (Vars.val s y).isObj = true →
      L y ≠ w ∧ w ∉ (Vars.val s y).inner st (L y) ∧ w ∉ (Vars.val s y).fieldLocs st (L y))
    (hxo : (Vars.val s' x).isObj = true)
    (hxz : ∀ m ∈ (Vars.val s' x).frozen st' (L x), m ∈ (Vars.val s x).frozen st (L x))
    (hxi : ∀ m ∈ (Vars.val s' x).inner st' (L x), m ∈ (Vars.val s x).inner st (L x))
    (hxf : ∀ m ∈ (Vars.val s' x).fieldLocs st' (L x), m ∈ (Vars.val s x).fieldLocs st (L x)) :
    FrozenOk Δ L scs s' st' := by
  have hwz : ∀ y, LiveR Δ scs y → w ∉ (Vars.val s y).frozen st (L y) := by
    intro y hy hm
    obtain ⟨h1, h2, h3⟩ := (h.frozen y hy w (.inr hm)).2 x hx hobx (.inl hwr)
    rcases hw with rfl | hw | hw
    · exact h1 rfl
    · exact h2 hw
    · exact h3 hw
  have hdep : ∀ y, LiveR Δ scs y → y ≠ x → (Vars.val s y).isObj = true →
      (Vars.val s y).inner st' (L y) = (Vars.val s y).inner st (L y) ∧
      (Vars.val s y).frozen st' (L y) = (Vars.val s y).frozen st (L y) ∧
      (Vars.val s y).fieldLocs st' (L y) = (Vars.val s y).fieldLocs st (L y) := by
    intro y hy hne hoy
    obtain ⟨h1, h2, h3⟩ := hwd y hy hne hoy
    refine SVal.deps_frame (h.holdsR hy hoy) (fun k hk => hst k fun e => ?_) hi
    subst e
    rcases List.mem_cons.1 hk with he | hk
    · exact h1 he.symm
    · rcases List.mem_append.1 hk with hk | hk
      · rcases List.mem_append.1 hk with hk | hk
        · exact h2 hk
        · exact hwz y hy hk
      · exact h3 hk
  refine h.frozen.transport (fun y hy => ⟨fun m hm => ⟨hy, ?_⟩, fun hoy hwy => ⟨hy, rfl, ?_⟩⟩) fun _ h => h
  · by_cases hye : y = x
    · subst hye
      rcases hm with ⟨h1, -, h3⟩ | hm
      · exact .inl ⟨h1, hobx, h3⟩
      · exact .inr (hxz m hm)
    · unfold FrozenAt at hm ⊢
      rw [hother y hye] at hm
      by_cases hoy : (Vars.val s y).isObj = true
      · rwa [(hdep y hy hye hoy).2.1] at hm
      · have hoy' : (Vars.val s y).isObj = false := by simpa using hoy
        simp only [SVal.frozen_of_not_obj hoy'] at hm ⊢; exact hm
  · by_cases hye : y = x
    · subst hye; exact ⟨hobx, hxi, hxf, .inl hwr⟩
    · rw [hother y hye] at hoy hwy ⊢
      exact ⟨hoy, fun m hm => by rwa [(hdep y hy hye hoy).1] at hm,
        fun m hm => by rwa [(hdep y hy hye hoy).2.2] at hm, hwy⟩

/-- Writing the object of an object variable that is not an instance: the object at its
location becomes `o`, of the same prototype, which holds the variable's new contents. Arrays of
records stay intact unless `x` holds a record. -/
theorem writeObj {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : Live scs x) (hwr : x ∈ Δ.writable) (hobj : (Vars.val s x).isObj = true) {o : Obj}
    (ho : ObjWF st (L x) o) (hproto : protoOf st (L x) = o.proto) {s' : σ} (hobj' : (Vars.val s' x).isObj = true)
    (hholds : (Vars.val s' x).Holds { st with objs := st.objs.set! (L x) o } (L x))
    (hok : (Vars.val s' x).Ok)
    (hni : ∀ fs, Vars.val s x ≠ .inst fs) (hni' : ∀ fs, Vars.val s' x ≠ .inst fs)
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y) (hrand : Vars.rand s' = Vars.rand s)
    (hrecs : ∀ y, LiveR Δ scs y → ∀ rs, Vars.val s y = .records rs →
      ∀ fs, st.obj? (L x) ≠ some (recordObject st.intrinsics.objectPrototype fs))
    (hflat : ∀ st l, (Vars.val s x).inner st l = []) (hflat' : ∀ st l, (Vars.val s' x).inner st l = [])
    (hfz : ∀ m ∈ (Vars.val s' x).frozen { st with objs := st.objs.set! (L x) o } (L x), m ∈ (Vars.val s x).frozen st (L x)) :
    RepL Δ L Es scs s' { st with objs := st.objs.set! (L x) o } := by
  obtain ⟨hd, hrealm, hown, horig⟩ := h.objs x hx hobj
  have hzx := h.notin_frozen (.inl hx) hobj (.inl hwr)
  have hout : ∀ y, Live scs y → (Vars.val s y).isObj = true → y ≠ x → L x ∉ (Vars.val s y).inner st (L y) := by
    intro y hy hoy hne hm
    exact ((h.nest y hy).1 _ hm).2.2 x hx hobj (Ne.symm hne) (.inr hwr) |>.1 rfl
  obtain ⟨hw, hxr⟩ := World.setObj h.realmWorld h.realm h.world.cells hrealm ho
  have hlt := hd.lt hobj
  have hbind : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    by_cases hv : sl.var = x
    · simp [bindingOf, hv, SVal.enc_obj hobj, SVal.enc_obj hobj']
    · simp [bindingOf, hother _ hv]
  have hkind : ∀ y, (Vars.val s' y).isObj = (Vars.val s y).isObj := by
    intro y; by_cases hy : y = x
    · subst hy; rw [hobj, hobj']
    · rw [hother y hy]
  have hinil : ∀ (v : SVal) (st : State), (∀ fs, v ≠ .inst fs) → v.fieldLocs st (L x) = [] := by
    intro v st hv; cases v <;> simp_all [SVal.fieldLocs]
  have hxr' : ∀ r, Δ.recv = some r → r ≠ x := fun r hr e => h.live_ne_recv hx hr e.symm
  -- The location `L x` is no other variable's and in no instance.
  have hneR : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → y ≠ x → L y ≠ L x := by
    rintro y (hy | hy) hoy hne
    · exact h.distinct y x hy hx hoy hobj hne (.inr hwr)
    · exact fun e => (h.recv y hy).2.2.2.2.2.2.1 x hx hobj e.symm
  have hnin : ∀ y, LiveR Δ scs y → L x ∉ (Vars.val s y).fieldLocs st (L y) := fun y hy hm =>
    (h.inner y hy _ hm).2.2.1 x (.inl hx) hobj rfl
  have hst : ∀ l, l ≠ L x → ({ st with objs := st.objs.set! (L x) o } : State).obj? l = st.obj? l := by
    intro l hl; simp [Ne.symm hl]
  have hin : ∀ y, LiveR Δ scs y → y ≠ x →
      (Vars.val s' y).fieldLocs { st with objs := st.objs.set! (L x) o } (L y) = (Vars.val s y).fieldLocs st (L y) := by
    intro y hy hne
    rw [hother y hne]
    cases hv : Vars.val s y with
    | inst fs => exact SVal.fieldLocs_kept (hst _ (hneR y hy (by rw [hv]; rfl) hne))
    | _ => rfl
  have hinx : (Vars.val s' x).fieldLocs { st with objs := st.objs.set! (L x) o } (L x) = [] := hinil _ _ hni'
  have hliveR : ∀ y, Live scs y → LiveR Δ scs y := fun y hy => .inl hy
  have hrin : ∀ r, Δ.recv = some r → L x ∉ (Vars.val s r).inner st (L r) := fun r hr => by
    obtain ⟨fs, hfs⟩ := (h.recv r hr).2.1; rw [hfs]; exact List.not_mem_nil
  refine ⟨h.realmWorld, hw, hxr, h.keeps.setObj (hown hwr) hlt (fun _ => hproto), h.realm_s₀, h.fresh, h.menv,
    (h.chain.congr_bindings hbind).extend fun _ _ => rfl, h.nodup, ?_, ?_, ?_, h.pins, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hrand]; exact h.host.congr rfl⟩
  rotate_left 4
  · refine h.nest.transport (fun y hy hoy => ?_) rfl rfl rfl fun _ hp => hp
    rw [hkind] at hoy
    by_cases hye : y = x
    · subst hye; exact ⟨hy, hoy, rfl, by rw [hflat, hflat']⟩
    · rw [hother y hye]
      exact ⟨hy, hoy, rfl, SVal.inner_setObj (h.objs y hy hoy).1
        (h.distinct y x hy hx hoy hobj hye (.inr hwr)) (hout y hy hoy hye) (hzx y (.inl hy))⟩
  rotate_left 3
  · refine h.frozen.transport (fun y hy => ⟨fun m hm => ?_, fun hoy hwy => ?_⟩) fun _ h => h
    · by_cases hye : y = x
      · subst hye
        refine ⟨hy, ?_⟩
        rcases hm with ⟨h1, h2, h3⟩ | hm
        · exact .inl ⟨h1, by rw [← hkind]; exact h2, h3⟩
        · exact .inr (hfz m hm)
      · refine ⟨hy, ?_⟩
        unfold FrozenAt at hm ⊢
        rw [hother y hye] at hm
        by_cases hoy : (Vars.val s y).isObj = true
        · rwa [SVal.frozen_setObj (h.holdsR hy hoy) (hneR y hy hoy hye) (by
            rcases hy with hy | hy
            · exact hout y hy hoy hye
            · exact hrin y hy) (hnin y hy) (hzx y hy)] at hm
        · have hoy' : (Vars.val s y).isObj = false := by simpa using hoy
          simp only [SVal.frozen_of_not_obj hoy'] at hm ⊢; exact hm
    · by_cases hye : y = x
      · subst hye
        exact ⟨hy, rfl, hobj, fun m hm => (by rw [hflat'] at hm; cases hm),
          fun m hm => (by rw [hinx] at hm; cases hm), .inl hwr⟩
      · rw [hother y hye] at hoy hwy ⊢
        refine ⟨hy, rfl, hoy, fun m hm => ?_, fun m hm => ?_, hwy⟩
        · rwa [SVal.inner_setObj (h.holdsR hy hoy) (hneR y hy hoy hye) (by
            rcases hy with hy | hy
            · exact hout y hy hoy hye
            · exact hrin y hy) (hzx y hy)] at hm
        · have := hin y hy hye; rw [hother y hye] at this; rwa [this] at hm
  · intro y hy
    by_cases hye : y = x
    · subst hye; exact hok
    · rw [hother y hye]; exact h.oks y hy
  · intro y hy hoy
    by_cases hye : y = x
    · subst hye
      exact ⟨hholds, hrealm, hown, horig⟩
    · rw [hother y hye] at hoy ⊢
      obtain ⟨hdy, h3, h4, h5⟩ := h.objs y hy hoy
      exact ⟨hdy.setObj (hneR y (.inl hy) hoy hye) (hrecs y (.inl hy)) (hout y hy hoy hye) (hnin y (.inl hy))
        (hzx y (.inl hy)), h3, h4, h5⟩
  · intro y z hy hz hoy hoz hne
    rw [hkind] at hoy hoz
    exact h.distinct y z hy hz hoy hoz hne
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    have hne : L x ≠ p.1 := h3 x hx hobj hwr
    exact ⟨by simpa [hne] using h1, fun y hy hoy => by rw [hkind] at hoy; exact h3 y hy hoy⟩
  · intro r hr
    have hrx := hxr' r hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
    rw [hother r hrx]
    refine ⟨h1, h2, h3, h4.setObj (hneR r (.inr hr) (isObj_of_inst h2) hrx) (hrecs r (.inr hr)) (hrin r hr) (hnin r (.inr hr))
      (hzx r (.inr hr)), h5, h6, fun z hz hoz => by rw [hkind] at hoz; exact h7 z hz hoz, h8⟩
  · intro y hy m hm
    have hyx : y ≠ x := by rintro rfl; rw [hinx] at hm; cases hm
    rw [hin y hy hyx] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner y hy m hm
    refine ⟨h1, h2, fun z hz hoz => by rw [hkind] at hoz; exact h3 z hz hoz, fun z hz hzy => ?_, h5, fun z hz => ?_⟩
    · by_cases hzx : z = x
      · subst hzx; rw [hinx]; exact List.not_mem_nil
      · rw [hin z hz hzx]; exact h4 z hz hzy
    · by_cases hze : z = x
      · subst hze; rw [hflat']; exact List.not_mem_nil
      · rw [hother z hze]
        by_cases hoz : (Vars.val s z).isObj = true
        · rw [SVal.inner_setObj (h.holdsR hz hoz) (hneR z hz hoz hze) (by
            rcases hz with hz | hz
            · exact hout z hz hoz hze
            · exact hrin z hz) (hzx z hz)]
          exact h6 z hz
        · rw [SVal.inner_scalar (by simpa using hoz)]; exact List.not_mem_nil
  · intro p hp hy fs hfs
    have hyx : p.1 ≠ x := by intro e; rw [e] at hfs; exact hni' fs hfs
    rw [hother _ hyx] at hfs
    have hne := hneR p.1 hy (by rw [hfs]; rfl) hyx
    simp only [protoOf, hst _ hne]
    exact h.protos p hp hy fs hfs

/-- Writing an array inside the nested array of a variable the body writes: the object at `m`
becomes `o`, after which the variable holds its new contents with the same arrays inside. -/
theorem writeInner {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : Live scs x) (hwr : x ∈ Δ.writable) (hobj : (Vars.val s x).isObj = true) {m : Loc}
    (hm : m ∈ (Vars.val s x).inner st (L x)) {o : Obj} (ho : ObjWF st m o) {s' : σ}
    (hobj' : (Vars.val s' x).isObj = true)
    (hholds : (Vars.val s' x).Holds { st with objs := st.objs.set! m o } (L x))
    (hinner : (Vars.val s' x).inner { st with objs := st.objs.set! m o } (L x) = (Vars.val s x).inner st (L x))
    (hok : (Vars.val s' x).Ok)
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y) (hrand : Vars.rand s' = Vars.rand s)
    (hni : ∀ (s : σ) y fs, Vars.val s y ≠ .inst fs)
    (hfz : ∀ m' ∈ (Vars.val s' x).frozen { st with objs := st.objs.set! m o } (L x), m' ∈ (Vars.val s x).frozen st (L x)) :
    RepL Δ L Es scs s' { st with objs := st.objs.set! m o } := by
  obtain ⟨hd, hrealm, hown, horig⟩ := h.objs x hx hobj
  obtain ⟨hn1, hnd⟩ := h.nest x hx
  have hzm : ∀ y, LiveR Δ scs y → m ∉ (Vars.val s y).frozen st (L y) := fun y hy hm' =>
    ((h.frozen y hy m (.inr hm')).2 x (.inl hx) hobj (.inl hwr)).2.1 hm
  have hfl : ∀ (s : σ) (st : State) y, (Vars.val s y).fieldLocs st (L y) = [] := fun s st y => by
    simp [SVal.fieldLocs.eq_def, hni s y]
  obtain ⟨hmr, hms, hmy⟩ := hn1 m hm
  have hm₀ : Δ.s₀.objs.size ≤ m := (hms hwr).1
  have hmt : ∀ p ∈ Δ.temps, m ≠ p.1 := (hms hwr).2
  obtain ⟨hw, hxr⟩ := World.setObj h.realmWorld h.realm h.world.cells hmr ho
  have hLx : L x ≠ m := by
    intro e; have := (List.nodup_cons.1 (hnd hwr)).1; rw [← e] at hm; exact this hm
  have hbind : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    by_cases hv : sl.var = x
    · simp [bindingOf, hv, SVal.enc_obj hobj, SVal.enc_obj hobj']
    · simp [bindingOf, hother _ hv]
  have hkind : ∀ y, (Vars.val s' y).isObj = (Vars.val s y).isObj := by
    intro y; by_cases hy : y = x
    · subst hy; rw [hobj, hobj']
    · rw [hother y hy]
  have hnotrec : ∀ fs, st.obj? m ≠ some (recordObject st.intrinsics.objectPrototype fs) := by
    obtain ⟨vs, hdm⟩ := SVal.inner_dense hd m hm
    exact DenseArray.not_record hdm
  refine ⟨h.realmWorld, hw, hxr, ?_, h.realm_s₀, h.fresh, h.menv,
    (h.chain.congr_bindings hbind).extend fun _ _ => rfl, h.nodup, ?_, ?_, ?_, h.pins, ?_, ?_,
    fun r hr => absurd (h.recv r hr).2.1.choose_spec (hni s r _),
    fun y _ m hm => by simp [SVal.fieldLocs.eq_def, hni s' y] at hm,
    fun p _ _ fs hfs => absurd hfs (hni s' p.1 fs), ?_,
    by rw [hrand]; exact h.host.congr rfl⟩
  rotate_left 6
  · have hyL : ∀ y, LiveR Δ scs y → Live scs y := fun y hy => hy.resolve_right fun hr =>
      absurd (h.recv y hr).2.1.choose_spec (hni s y _)
    refine h.frozen.transport (fun y hy => ⟨fun m' hm' => ⟨hy, ?_⟩, fun hoy hwy => ?_⟩) fun _ h => h
    · by_cases hye : y = x
      · subst hye
        rcases hm' with ⟨h1, h2, h3⟩ | hm'
        · exact .inl ⟨h1, by rw [← hkind]; exact h2, h3⟩
        · exact .inr (hfz m' hm')
      · unfold FrozenAt at hm' ⊢
        rw [hother y hye] at hm'
        by_cases hoy : (Vars.val s y).isObj = true
        · obtain ⟨hne, hnin⟩ := hmy y (hyL y hy) hoy hye (.inl hwr)
          rwa [SVal.frozen_setObj (h.holdsR hy hoy) hne hnin (by rw [hfl]; exact List.not_mem_nil) (hzm y hy)] at hm'
        · have hoy' : (Vars.val s y).isObj = false := by simpa using hoy
          simp only [SVal.frozen_of_not_obj hoy'] at hm' ⊢; exact hm'
    · rw [hkind] at hoy
      by_cases hye : y = x
      · subst hye
        exact ⟨hy, rfl, hoy, fun m' hm' => (by rwa [hinner] at hm'), fun m' hm' => (by rw [hfl] at hm'; cases hm'),
          .inl hwr⟩
      · rw [hother y hye] at hwy ⊢
        obtain ⟨hne, hnin⟩ := hmy y (hyL y hy) hoy hye (.inl hwr)
        exact ⟨hy, rfl, hoy, fun m' hm' => (by rwa [SVal.inner_setObj (h.holdsR hy hoy) hne hnin (hzm y hy)] at hm'),
          fun m' hm' => (by rw [hfl] at hm'; cases hm'), hwy⟩
  rotate_right 6
  · refine ⟨by simpa using h.keeps.objs_size, by simpa using h.keeps.envs_size,
      fun l hl ho' => ?_, fun e he => h.keeps.env e he, h.keeps.intrinsics, h.keeps.globalEnv, fun l hl => ?_⟩
    · have hne : m ≠ l := by rintro rfl; lomega
      simp only [obj?_setObj, hne, ↓reduceIte]
      exact h.keeps.obj l hl ho'
    · have hne : m ≠ l := by rintro rfl; lomega
      simp only [protoOf, obj?_setObj, hne, ↓reduceIte]
      exact h.keeps.proto l hl
  · intro y hy
    by_cases hye : y = x
    · subst hye; exact hok
    · rw [hother y hye]; exact h.oks y hy
  · intro y hy hoy
    by_cases hye : y = x
    · subst hye
      exact ⟨hholds, hrealm, hown, horig⟩
    · rw [hother y hye] at hoy ⊢
      obtain ⟨hdy, h3, h4, h5⟩ := h.objs y hy hoy
      obtain ⟨hne, hnin⟩ := hmy y hy hoy hye (.inl hwr)
      exact ⟨hdy.setObj hne (fun _ _ => hnotrec) hnin (by simp [SVal.fieldLocs.eq_def, hni s y]) (hzm y (.inl hy)),
        h3, h4, h5⟩
  · intro y z hy hz hoy hoz hne
    rw [hkind] at hoy hoz
    exact h.distinct y z hy hz hoy hoz hne
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    have hne : m ≠ p.1 := hmt p hp
    exact ⟨by simpa [hne] using h1, fun y hy hoy => by rw [hkind] at hoy; exact h3 y hy hoy⟩
  · refine h.nest.transport (fun y hy hoy => ?_) rfl rfl rfl fun _ hp => hp
    rw [hkind] at hoy
    by_cases hye : y = x
    · subst hye; exact ⟨hy, hoy, rfl, hinner⟩
    · rw [hother y hye]
      obtain ⟨hne, hnin⟩ := hmy y hy hoy hye (.inl hwr)
      exact ⟨hy, hoy, rfl, SVal.inner_setObj (h.objs y hy hoy).1 hne hnin (hzm y (.inl hy))⟩

/-- The state after writing the contents of an array variable. -/
def arrayWrite (st : State) (l : Loc) (vs : List Value) : State :=
  { st with objs := st.objs.set! l (denseArray st.intrinsics.arrayPrototype vs) }

/-- Writing the contents of an array variable. -/
theorem writeArr {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : Live scs x) (hwr : x ∈ Δ.writable) {vs : List Value} (ha : Vars.val s x = .arr vs) {vs' : List Value}
    (hsize : vs'.length ≤ 2^32 - 1) (hvalid : ∀ v ∈ vs', v.Valid st) {s' : σ} (hx' : Vars.val s' x = .arr vs')
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y) (hrand : Vars.rand s' = Vars.rand s) :
    RepL Δ L Es scs s' (arrayWrite st (L x) vs') := by
  have hobj : (Vars.val s x).isObj = true := by rw [ha]; rfl
  have hd : DenseArray st (L x) vs := by have := h.holds hx ha (by rfl); exact this
  refine h.writeObj hx hwr hobj (ObjWF.denseArray (hd.proto_lt h.world) hsize hvalid)
    (by unfold DenseArray at hd; simp [protoOf, hd, denseArray]) (by rw [hx']; rfl) ?_ (by rw [hx']; trivial)
    (by rw [ha]; intro _ e; cases e) (by rw [hx']; intro _ e; cases e) hother hrand ?_ (fun _ _ => by rw [ha]; rfl)
    (fun _ _ => by rw [hx']; rfl) (fun _ hm => by rw [hx'] at hm; cases hm)
  · rw [hx']; simp [SVal.Holds, DenseArray, hd.lt]
  · intro _ _ _ _
    exact DenseArray.not_record hd

/-- Leaving a block: the representation of the enclosing scopes. -/
theorem tail {E e : EnvLoc} {es : List EnvLoc} {sc : Scope ν} {scs : List (Scope ν)}
    (h : RepL Δ L (E :: e :: es) (sc :: scs) s st) : RepL Δ L (e :: es) scs s st :=
  have hR : ∀ x, LiveR Δ scs x → LiveR Δ (sc :: scs) x := fun x hx => hx.imp Live.tail id
  ⟨h.realmWorld, h.world, h.realm, h.keeps, h.realm_s₀, h.fresh, h.menv, h.chain.tail,
    nodup_cons_scope' h.nodup,
    fun x hx => h.oks x hx.tail, fun x hx => h.objs x hx.tail,
    fun x y hx hy => h.distinct x y hx.tail hy.tail, h.pins,
    fun p hp => by
      obtain ⟨h1, h3⟩ := h.temps p hp
      exact ⟨h1, fun x hx => h3 x hx.tail⟩,
    h.nest.transport (fun x hx ho => ⟨hx.tail, ho, rfl, rfl⟩) rfl rfl rfl fun _ hp => hp,
    fun r hr => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
      exact ⟨h1, h2, h3, h4, h5, h6, fun y hy => h7 y hy.tail, h8⟩,
    fun x hx m hm => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner x (hR x hx) m hm
      exact ⟨h1, h2, fun y hy => h3 y (hR y hy), fun y hy => h4 y (hR y hy), h5, fun y hy => h6 y (hR y hy)⟩,
    fun p hp hx => h.protos p hp (hR _ hx),
    h.frozen.transport (fun x hx => ⟨fun m hm => ⟨hR x hx, hm⟩, fun ho hw => ⟨hR x hx, rfl, ho, fun _ h => h,
      fun _ h => h, hw⟩⟩) fun _ h => h, h.host⟩

end RepL

/-! ## Declarations, blocks and iterations -/

section decl

variable {σ ν : Type} [VarNames ν] [Vars σ ν] [DecidableEq ν]

theorem initSlot_names (sc : Scope ν) (x : ν) :
    (sc.initSlot x).map (fun sl => VarNames.name sl.var) = sc.map fun sl => VarNames.name sl.var := by
  simp only [Scope.initSlot, List.map_map]
  exact List.map_congr_left fun sl _ => by by_cases h : sl.var = x <;> simp [h]

theorem names_initSlot (sc : Scope ν) (scs : List (Scope ν)) (x : ν) :
    names (sc.initSlot x :: scs) = names (sc :: scs) := by
  simp only [names, List.flatten_cons, List.map_append]
  rw [initSlot_names]

omit [VarNames ν] in
theorem mem_initSlot {sc : Scope ν} {x : ν} {sl : Slot ν} (h : sl ∈ sc.initSlot x) :
    (sl.var = x ∧ sl.init = true) ∨ (sl.var ≠ x ∧ sl ∈ sc) := by
  simp only [Scope.initSlot, List.mem_map] at h
  obtain ⟨sl', hm, rfl⟩ := h
  by_cases hx : sl'.var = x
  · simp [hx]
  · simp [hx, hm]

theorem updateVars_initSlot {L : ν → Loc} {s s' : σ} {sc : Scope ν}
    (hnd : (sc.map fun sl => VarNames.name sl.var).Nodup) {sl : Slot ν} (hsl : sl ∈ sc)
    (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) :
    updateVars (sc.map (bindingOf L s)) (VarNames.name sl.var)
        ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩ = (sc.initSlot sl.var).map (bindingOf L s') := by
  simp only [updateVars, Scope.initSlot, List.map_map]
  refine List.map_congr_left fun sl' hsl' => ?_
  simp only [Function.comp, bindingOf]
  by_cases hn : VarNames.name sl'.var = VarNames.name sl.var
  · have := slot_eq_of_name hnd hsl' hsl hn
    subst this
    simp
  · have hv : sl'.var ≠ sl.var := fun e => hn (e ▸ rfl)
    simp [hn, hv, hother _ hv]

/-- Initializing a variable of the innermost scope. -/
theorem Chain.declare {Δ : Fn ν} {L : ν → Loc} {s : σ} {st : State} {E : EnvLoc} {es : List EnvLoc}
    {sc : Scope ν} {scs : List (Scope ν)} (h : Chain Δ L s st (E :: es) (sc :: scs))
    (hnd : ("arguments" :: names (sc :: scs)).Nodup) {sl : Slot ν} (hsl : sl ∈ sc) (hun : sl.init = false)
    {s' : σ} (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) :
    ∃ r, st.env? E = some r ∧ r.vars.lookup (VarNames.name sl.var) = some ⟨none, sl.mutable⟩ ∧ Δ.fenv ≤ E ∧
      Chain Δ L s' (writeBinding st E r (VarNames.name sl.var)
        ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩) (E :: es) (sc.initSlot sl.var :: scs) := by
  have hn := nodup_cons_scope hnd
  have hb : (sc.map (bindingOf L s)).lookup (VarNames.name sl.var) = some ⟨none, sl.mutable⟩ := by
    rw [lookup_scope hn.2.1 hsl]; simp [bindingOf, hun]
  have htail : ∀ sl' ∈ scs.flatten, Vars.val s' sl'.var = Vars.val s sl'.var :=
    fun sl' hsl' => hother _ fun e => Chain.not_mem_tail hnd hsl hsl' e.symm
  cases h with
  | fn he =>
    refine ⟨_, he, ?_, Nat.le_refl _, .fn ?_⟩
    · simp only [Fn.record]; rw [lookup_pre_ne (hn.2.2.2 sl hsl), hb]
    · rw [writeBinding_env?]
      simp only [lt_of_env? he, ↓reduceIte, Fn.record, Option.some.injEq]
      rw [updateVars_pre_ne (hn.2.2.2 sl hsl), updateVars_initSlot hn.2.1 hsl hother]
  | blk he hlt hc =>
    refine ⟨_, he, hb, by have := hc.fenv_le; lomega, .blk ?_ hlt ?_⟩
    · rw [writeBinding_env?]
      simp only [lt_of_env? he, ↓reduceIte, blockRec, Option.some.injEq]
      rw [updateVars_initSlot hn.2.1 hsl hother]
    · refine (hc.mono fun e h1 h2 => ?_).congr htail
      rw [writeBinding_env?]; simp [show E ≠ e by lomega]

omit [VarNames ν] in
/-- A live variable after a declaration is the declared one or was live before. -/
theorem Live.of_initSlot {sc : Scope ν} {scs : List (Scope ν)} {x y : ν} (h : Live (sc.initSlot x :: scs) y) :
    y = x ∨ Live (sc :: scs) y := by
  obtain ⟨sl, hsl, rfl, hi⟩ := h
  simp only [List.flatten_cons, List.mem_append] at hsl
  rcases hsl with hsl | hsl
  · rcases mem_initSlot hsl with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact .inl h1
    · exact .inr ⟨sl, by simp [h2], rfl, hi⟩
  · exact .inr ⟨sl, by simp [hsl], rfl, hi⟩

/-- The conditions of `NestOk` on a new object variable `x` with the value `v` at `l`: no array
inside the nested array of another variable is at `l`, and the arrays inside `v` satisfy them. -/
def NestNew (Δ : Fn ν) (L : ν → Loc) (scs : List (Scope ν)) (s : σ) (st : State) (x : ν) (v : SVal) (l : Loc) :
    Prop :=
  (∀ y, Live scs y → (Vars.val s y).isObj = true → (x ∈ Δ.writable ∨ y ∈ Δ.writable) →
    l ∉ (Vars.val s y).inner st (L y)) ∧
  (∀ m ∈ v.inner st l, Δ.realm.objs.size ≤ m ∧ (x ∈ Δ.writable → Δ.s₀.objs.size ≤ m ∧ ∀ p ∈ Δ.temps, m ≠ p.1) ∧
    ∀ y, Live scs y → (Vars.val s y).isObj = true →
      (x ∈ Δ.writable ∨ y ∈ Δ.writable) → L y ≠ m ∧ m ∉ (Vars.val s y).inner st (L y)) ∧
  (x ∈ Δ.writable → (l :: v.inner st l).Nodup) ∧
  ∀ y, LiveR Δ scs y → ∀ m ∈ (Vars.val s y).fieldLocs st (L y), m ∉ v.inner st l

omit [VarNames ν] [DecidableEq ν] in
/-- `NestNew` for a new object without arrays inside, at a location after those of the arrays
inside the other variables. -/
theorem nestNew_flat {Δ : Fn ν} {L : ν → Loc} {scs : List (Scope ν)} {s : σ} {st : State} {x : ν}
    {v : SVal} {l : Loc}
    (hl : ∀ y, Live scs y → (Vars.val s y).isObj = true → ∀ m ∈ (Vars.val s y).inner st (L y), m < l)
    (hflat : v.inner st l = []) : NestNew Δ L scs s st x v l := by
  rw [NestNew, hflat]
  refine ⟨fun y hy hoy _ hm => ?_, fun m hm => (by cases hm), fun _ => by simp, fun _ _ _ _ hm => (by cases hm)⟩
  exact absurd (hl y hy hoy l hm) (Nat.lt_irrefl _)

omit [DecidableEq ν] in
/-- `NestNew` for a new object without arrays inside, allocated after the state. -/
theorem RepL.nestNew_fresh {Δ : Fn ν} {L : ν → Loc} {Es : List EnvLoc} {scs : List (Scope ν)} {s : σ}
    {st : State} (h : RepL Δ L Es scs s st) {x : ν} {v : SVal} {l : Loc} (hl : st.objs.size ≤ l)
    (hflat : v.inner st l = []) : NestNew Δ L scs s st x v l :=
  nestNew_flat (fun y hy hoy _ hm => Nat.lt_of_lt_of_le (SVal.inner_lt (h.objs y hy hoy).1 _ hm) hl) hflat

/-- The conditions of `FrozenOk` on a new object variable `x` with the value `v` at `l`: its pairs
(and its own object, for a pair variable) are allocated during the call, pinned or lent, and are
no object of the other variables that the body may write or that is an instance; where the body
may write `x`, they and the pairs of the other variables are neither its object nor inside it. -/
def FrozenNew (Δ : Fn ν) (L : ν → Loc) (scs : List (Scope ν)) (s : σ) (st : State) (x : ν) (v : SVal) (l : Loc) :
    Prop :=
  (∀ m, (x ∈ Δ.frozenVars ∧ m = l) ∨ m ∈ v.frozen st l →
    (Δ.realm.objs.size ≤ m ∧ (Δ.s₀.objs.size ≤ m ∨ m ∈ Δ.pins.map Prod.snd ∨ m ∈ Δ.shared)) ∧
    (∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → (y ∈ Δ.writable ∨ ∃ fs, Vars.val s y = .inst fs) →
      L y ≠ m ∧ m ∉ (Vars.val s y).inner st (L y) ∧ m ∉ (Vars.val s y).fieldLocs st (L y)) ∧
    ((x ∈ Δ.writable ∨ ∃ fs, v = .inst fs) → l ≠ m ∧ m ∉ v.inner st l ∧ m ∉ v.fieldLocs st l)) ∧
  ((x ∈ Δ.writable ∨ ∃ fs, v = .inst fs) → ∀ y, LiveR Δ scs y → ∀ m, FrozenAt Δ L s st y m →
    l ≠ m ∧ m ∉ v.inner st l ∧ m ∉ v.fieldLocs st l)

omit [DecidableEq ν] in
/-- `FrozenNew` for a new object without pairs, not a pair variable, at a location after the
state's objects with the arrays inside it. -/
theorem RepL.frozenNew_fresh {Δ : Fn ν} {L : ν → Loc} {Es : List EnvLoc} {scs : List (Scope ν)} {s : σ}
    {st : State} (h : RepL Δ L Es scs s st) {x : ν} {v : SVal} {l : Loc} (hl : st.objs.size ≤ l)
    (hin : ∀ m ∈ v.inner st l, st.objs.size ≤ m) (hfl : ∀ m ∈ v.fieldLocs st l, st.objs.size ≤ m)
    (hfv : x ∉ Δ.frozenVars) (hz : v.frozen st l = []) :
    FrozenNew Δ L scs s st x v l := by
  refine ⟨fun m hm => ?_, fun _ y hy m hm => ?_⟩
  · rcases hm with ⟨hm, -⟩ | hm
    · exact absurd hm hfv
    · rw [hz] at hm; cases hm
  · have hlt : m < st.objs.size := by
      rcases hm with ⟨-, ho, rfl⟩ | hm
      · exact (h.holdsR hy ho).lt ho
      · by_cases ho : (Vars.val s y).isObj = true
        · exact SVal.frozen_lt (h.holdsR hy ho) m hm
        · rw [SVal.frozen_of_not_obj (by simpa using ho)] at hm; cases hm
    exact ⟨fun e => by subst e; lomega, fun hm' => by have := hin m hm'; lomega,
      fun hm' => by have := hfl m hm'; lomega⟩

omit [VarNames ν] [DecidableEq ν] in
/-- `FrozenNew` for a new object without pairs or arrays inside, not a pair variable, at a location
that is none of the pairs where the body may write it. -/
theorem frozenNew_flat {Δ : Fn ν} {L : ν → Loc} {scs : List (Scope ν)} {s : σ} {st : State} {x : ν}
    {v : SVal} {l : Loc} (hfv : x ∉ Δ.frozenVars) (hz : v.frozen st l = []) (hin : v.inner st l = [])
    (hni : ∀ fs, v ≠ .inst fs) (hne : x ∈ Δ.writable → ∀ y, LiveR Δ scs y → ∀ m, FrozenAt Δ L s st y m → l ≠ m) :
    FrozenNew Δ L scs s st x v l := by
  have hfl : v.fieldLocs st l = [] := by cases v <;> first | rfl | exact absurd rfl (hni _)
  refine ⟨fun m hm => ?_, fun hw y hy m hm => ⟨hne (hw.resolve_right fun ⟨fs, h⟩ => hni fs h) y hy m hm,
    by rw [hin]; exact List.not_mem_nil, by rw [hfl]; exact List.not_mem_nil⟩⟩
  rcases hm with ⟨hm, -⟩ | hm
  · exact absurd hm hfv
  · rw [hz] at hm; cases hm

omit [DecidableEq ν] in
/-- The pairs of a live variable are allocated. -/
theorem RepL.frozenAt_lt {Δ : Fn ν} {L : ν → Loc} {Es : List EnvLoc} {scs : List (Scope ν)} {s : σ}
    {st : State} (h : RepL Δ L Es scs s st) {y : ν} (hy : LiveR Δ scs y) {m : Loc}
    (hm : FrozenAt Δ L s st y m) : m < st.objs.size := by
  rcases hm with ⟨-, ho, rfl⟩ | hm
  · exact (h.holdsR hy ho).lt ho
  · by_cases ho : (Vars.val s y).isObj = true
    · exact SVal.frozen_lt (h.holdsR hy ho) m hm
    · rw [SVal.frozen_of_not_obj (by simpa using ho)] at hm; cases hm

omit [VarNames ν] [DecidableEq ν] in
/-- `FrozenNew` for a new value that is not an object. -/
theorem frozenNew_scalar {Δ : Fn ν} {L : ν → Loc} {scs : List (Scope ν)} {s : σ} {st : State} {x : ν}
    {v : SVal} {l : Loc} (hv : v.isObj = false) (hfv : x ∉ Δ.frozenVars) (hwr : x ∉ Δ.writable) :
    FrozenNew Δ L scs s st x v l := by
  refine ⟨fun m hm => ?_, fun hw => absurd (hw.resolve_right fun ⟨fs, h⟩ => by rw [h] at hv; cases hv) hwr⟩
  rcases hm with ⟨hm, -⟩ | hm
  · exact absurd hm hfv
  · rw [SVal.frozen_of_not_obj hv] at hm; cases hm

namespace RepL

variable {Δ : Fn ν} {L : ν → Loc} {s : σ} {st : State}

/-- Initializing a variable of the innermost scope, with `L'` its location; an instance has the
prototype of its variable's class and new object fields. -/
theorem declareAt {E : EnvLoc} {es : List EnvLoc} {sc : Scope ν} {scs : List (Scope ν)}
    (h : RepL Δ L (E :: es) (sc :: scs) s st) {sl : Slot ν} (hsl : sl ∈ sc) (hun : sl.init = false)
    {s' : σ} (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) (hrand : Vars.rand s' = Vars.rand s)
    {L' : ν → Loc} (hL' : ∀ y, y ≠ sl.var → L' y = L y)
    (hvalid : ((Vars.val s' sl.var).enc (L' sl.var)).Valid st)
    (hok : (Vars.val s' sl.var).Ok)
    (hinst : ∀ fs, Vars.val s' sl.var = .inst fs →
      (∀ p ∈ Δ.protos, p.1 = sl.var → protoOf st (L' sl.var) = some p.2) ∧
      ∀ m ∈ (Vars.val s' sl.var).fieldLocs st (L' sl.var), Δ.realm.objs.size ≤ m ∧
        (sl.var ∈ Δ.writable → Δ.s₀.objs.size ≤ m ∨ m ∈ Δ.owned) ∧ m ≠ L' sl.var ∧
        (∀ y, LiveR Δ (sc :: scs) y → (Vars.val s y).isObj = true →
          L y ≠ m ∧ m ∉ (Vars.val s y).fieldLocs st (L y) ∧ m ∉ (Vars.val s y).inner st (L y)) ∧ ∀ p ∈ Δ.temps, m ≠ p.1)
    (hobj : (Vars.val s' sl.var).isObj = true →
      (Vars.val s' sl.var).Holds st (L' sl.var) ∧ Δ.realm.objs.size ≤ L' sl.var ∧
        (sl.var ∈ Δ.writable → Δ.s₀.objs.size ≤ L' sl.var ∨ L' sl.var ∈ Δ.owned) ∧
        (sl.var ∉ Δ.frozenVars → Δ.s₀.objs.size ≤ L' sl.var ∨ L' sl.var ∈ Δ.pins.map Prod.snd) ∧
        (∀ y, Live (sc :: scs) y → (Vars.val s y).isObj = true → (sl.var ∈ Δ.writable ∨ y ∈ Δ.writable) →
          L y ≠ L' sl.var) ∧
        (sl.var ∈ Δ.writable → ∀ p ∈ Δ.temps, L' sl.var ≠ p.1) ∧
        (∀ r, Δ.recv = some r → L r ≠ L' sl.var) ∧
        (∀ y, LiveR Δ (sc :: scs) y → L' sl.var ∉ (Vars.val s y).fieldLocs st (L y)))
    (hnest : (Vars.val s' sl.var).isObj = true →
      NestNew Δ L (sc :: scs) s st sl.var (Vars.val s' sl.var) (L' sl.var))
    (hfrz : (Vars.val s' sl.var).isObj = true →
      FrozenNew Δ L (sc :: scs) s st sl.var (Vars.val s' sl.var) (L' sl.var))
    (hpin : sl.var ∉ Δ.pins.map Prod.fst ∨ L' sl.var = L sl.var) :
    ∃ r, st.env? E = some r ∧ r.vars.lookup (VarNames.name sl.var) = some ⟨none, sl.mutable⟩ ∧
      RepL Δ L' (E :: es) (sc.initSlot sl.var :: scs) s'
        (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) := by
  have hlive : ∀ y, Live (sc.initSlot sl.var :: scs) y → y ≠ sl.var → Live (sc :: scs) y := fun y hy hne =>
    (Live.of_initSlot hy).resolve_left hne
  have hc0 : Chain Δ L' s st (E :: es) (sc :: scs) := by
    refine h.chain.congr_bindings' (L' := L') fun sl' hsl' => ?_
    by_cases hv : sl'.var = sl.var
    · have hsl'' : sl' = sl := by
        have hn := nodup_cons_scope h.nodup'
        simp only [List.flatten_cons, List.mem_append] at hsl'
        rcases hsl' with hsl' | hsl'
        · exact slot_eq_of_name hn.2.1 hsl' hsl (by rw [hv])
        · exact absurd hv (Chain.not_mem_tail h.nodup' hsl hsl').symm
      subst hsl''; simp [bindingOf, hun]
    · simp [bindingOf, hL' _ hv]
  obtain ⟨r, hrE, hlk, hle, hc⟩ := hc0.declare h.nodup' hsl hun hother
  refine ⟨r, hrE, hlk, ?_⟩
  have hv : ∀ v, (some ((Vars.val s' sl.var).enc (L' sl.var)) : Option Value) = some v → v.Valid st := by
    intro v hv; cases hv; exact hvalid
  have hfresh : Δ.realm.envs.size ≤ E := by
    have := h.realm_s₀.envs_size; have := h.fresh; lomega
  obtain ⟨hw, hx⟩ := World.write (x := VarNames.name sl.var)
    (b := ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) h.realmWorld h.realm h.world.cells hfresh hrE hv
  have hold : ∀ y, Live (sc.initSlot sl.var :: scs) y → y ≠ sl.var →
      Vars.val s' y = Vars.val s y ∧ L' y = L y ∧ Live (sc :: scs) y :=
    fun y hy hne => ⟨hother y hne, hL' y hne, hlive y hy hne⟩
  have hrx : ∀ r, Δ.recv = some r → r ≠ sl.var := by
    intro r hr e
    have hn := h.this_not_mem
    rw [← (h.recv r hr).1, e] at hn
    exact hn (List.mem_map_of_mem (f := fun (sl : Slot ν) => VarNames.name sl.var) (by simp [hsl]))
  have holdR : ∀ y, LiveR Δ (sc.initSlot sl.var :: scs) y → y ≠ sl.var →
      Vars.val s' y = Vars.val s y ∧ L' y = L y ∧ LiveR Δ (sc :: scs) y := by
    rintro y (hy | hy) hne
    · obtain ⟨h1, h2, h3⟩ := hold y hy hne; exact ⟨h1, h2, .inl h3⟩
    · exact ⟨hother y hne, hL' y hne, .inr hy⟩
  have hobjs : ∀ l, (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩).obj? l = st.obj? l := fun l => rfl
  have hin : ∀ y, y ≠ sl.var → (Vars.val s' y).fieldLocs (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) (L' y) = (Vars.val s y).fieldLocs st (L y) := by
    intro y hy; rw [hother y hy, hL' y hy]; exact SVal.fieldLocs_kept (hobjs _)
  have hdeps0 : ∀ y, LiveR Δ (sc :: scs) y → (Vars.val s y).isObj = true →
      (Vars.val s y).inner (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) (L y) =
        (Vars.val s y).inner st (L y) ∧
      (Vars.val s y).frozen (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) (L y) =
        (Vars.val s y).frozen st (L y) ∧
      (Vars.val s y).fieldLocs (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) (L y) =
        (Vars.val s y).fieldLocs st (L y) :=
    fun y hy hoy => SVal.deps_kept (h.holdsR hy hoy) hoy (fun l _ => hobjs l) rfl
  have hinN : (Vars.val s' sl.var).fieldLocs (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) (L' sl.var) = (Vars.val s' sl.var).fieldLocs st (L' sl.var) :=
    SVal.fieldLocs_kept (hobjs _)
  refine ⟨h.realmWorld, hw, hx, ?_, h.realm_s₀, h.fresh, h.menv, hc, by rw [names_initSlot]; exact h.nodup,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hrand]; exact h.host.congr rfl⟩
  · exact h.keeps.of_objs rfl (by simp) (fun e' he' => by
      rw [writeBinding_env?]; simp only [show E ≠ e' by have := h.fresh; lomega, ↓reduceIte])
      rfl rfl
  rotate_left 5
  · -- the arrays inside nested arrays, in a state with the same objects
    have hin : ∀ y, Live (sc :: scs) y → (Vars.val s y).inner
        (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) (L y) =
        (Vars.val s y).inner st (L y) := h.inner_of_objs (by rfl) (by rfl)
    have hin' : (Vars.val s' sl.var).isObj = true → (Vars.val s' sl.var).inner
        (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩)
          (L' sl.var) = (Vars.val s' sl.var).inner st (L' sl.var) :=
      fun ho => SVal.inner_of_objs (hobj ho).1 rfl rfl
    intro x hx'
    by_cases hxe : x = sl.var
    · subst hxe
      by_cases ho : (Vars.val s' sl.var).isObj = true
      · obtain ⟨-, hinn, hnd, -⟩ := hnest ho
        rw [hin' ho]
        refine ⟨fun m hm => ?_, hnd⟩
        obtain ⟨a, b, d⟩ := hinn m hm
        refine ⟨a, b, fun y hy hoy hne hw => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hold y hy hne
        rw [h1] at hoy ⊢; rw [h2, hin y h3]
        exact d y h3 hoy hw
      · rw [SVal.inner_scalar (by simpa using ho)]
        exact ⟨fun m hm => (by cases hm), fun _ => by simp⟩
    · obtain ⟨h1, h2, h3⟩ := hold x hx' hxe
      obtain ⟨n1, n2⟩ := h.nest x h3
      rw [h1, h2, hin x h3]
      refine ⟨fun m hm => ?_, n2⟩
      obtain ⟨a, b, d⟩ := n1 m hm
      refine ⟨a, b, fun y hy hoy hne hw => ?_⟩
      by_cases hye : y = sl.var
      · subst hye
        have hox : (Vars.val s x).isObj = true := by
          cases hb : (Vars.val s x).isObj
          · rw [SVal.inner_scalar hb] at hm; cases hm
          · rfl
        obtain ⟨hout, hinn, -⟩ := hnest hoy
        refine ⟨fun e => hout x h3 hox (hw.symm) (e ▸ hm), fun hm' => ?_⟩
        rw [hin' hoy] at hm'
        exact ((hinn m hm').2.2 x h3 hox hw.symm).2 hm
      · obtain ⟨h1', h2', h3'⟩ := hold y hy hye
        rw [h1'] at hoy ⊢; rw [h2', hin y h3']
        exact d y h3' hoy hne hw
  rotate_left 3
  · -- the pairs, in a state with the same objects
    have hdeps : ∀ y, LiveR Δ (sc :: scs) y → (Vars.val s y).isObj = true →
        (Vars.val s y).inner (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) (L y) =
          (Vars.val s y).inner st (L y) ∧
        (Vars.val s y).frozen (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) (L y) =
          (Vars.val s y).frozen st (L y) ∧
        (Vars.val s y).fieldLocs (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) (L y) =
          (Vars.val s y).fieldLocs st (L y) :=
      fun y hy hoy => SVal.deps_kept (h.holdsR hy hoy) hoy (fun l _ => hobjs l) rfl
    have hdeps' : (Vars.val s' sl.var).isObj = true →
        (Vars.val s' sl.var).inner (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) (L' sl.var) =
          (Vars.val s' sl.var).inner st (L' sl.var) ∧
        (Vars.val s' sl.var).frozen (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) (L' sl.var) =
          (Vars.val s' sl.var).frozen st (L' sl.var) ∧
        (Vars.val s' sl.var).fieldLocs (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) (L' sl.var) =
          (Vars.val s' sl.var).fieldLocs st (L' sl.var) :=
      fun ho => SVal.deps_kept (hobj ho).1 ho (fun l _ => hobjs l) rfl
    -- the pairs of an old variable, as before
    have hfold : ∀ y, LiveR Δ (sc.initSlot sl.var :: scs) y → y ≠ sl.var → ∀ m,
        FrozenAt Δ L' s' (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) y m →
        FrozenAt Δ L s st y m := by
      intro y hy hye m hm
      obtain ⟨h1, h2, h3⟩ := holdR y hy hye
      unfold FrozenAt at hm ⊢
      rw [h1, h2] at hm
      by_cases hoy : (Vars.val s y).isObj = true
      · rwa [(hdeps y h3 hoy).2.1] at hm
      · have hoy' : (Vars.val s y).isObj = false := by simpa using hoy
        simp only [SVal.frozen_of_not_obj hoy'] at hm ⊢; exact hm
    intro y hy m hm
    by_cases hye : y = sl.var
    · subst hye
      have hox : (Vars.val s' sl.var).isObj = true := by
        rcases hm with ⟨-, ho, -⟩ | hm
        · exact ho
        · by_cases ho : (Vars.val s' sl.var).isObj = true
          · exact ho
          · rw [SVal.frozen_of_not_obj (by simpa using ho)] at hm; cases hm
      have hm' : (sl.var ∈ Δ.frozenVars ∧ m = L' sl.var) ∨ m ∈ (Vars.val s' sl.var).frozen st (L' sl.var) := by
        rcases hm with ⟨h1, -, h3⟩ | hm
        · exact .inl ⟨h1, h3⟩
        · rw [(hdeps' hox).2.1] at hm; exact .inr hm
      obtain ⟨hp, hdis, hself⟩ := (hfrz hox).1 m hm'
      refine ⟨hp, fun z hz hoz hwz => ?_⟩
      by_cases hze : z = sl.var
      · subst hze
        obtain ⟨h1, h2, h3⟩ := hself hwz
        exact ⟨h1, by rw [(hdeps' hox).1]; exact h2, by rw [(hdeps' hox).2.2]; exact h3⟩
      · obtain ⟨h1, h2, h3⟩ := holdR z hz hze
        rw [h1] at hoz hwz ⊢; rw [h2, (hdeps z h3 hoz).1, (hdeps z h3 hoz).2.2]
        exact hdis z h3 hoz hwz
    · obtain ⟨h1, h2, h3⟩ := holdR y hy hye
      obtain ⟨hp, hdis⟩ := h.frozen y h3 m (hfold y hy hye m hm)
      refine ⟨hp, fun z hz hoz hwz => ?_⟩
      by_cases hze : z = sl.var
      · subst hze
        obtain ⟨h4, h5, h6⟩ := (hfrz hoz).2 hwz y h3 m (hfold y hy hye m hm)
        exact ⟨h4, by rw [(hdeps' hoz).1]; exact h5, by rw [(hdeps' hoz).2.2]; exact h6⟩
      · obtain ⟨h4, h5, h6⟩ := holdR z hz hze
        rw [h4] at hoz hwz ⊢; rw [h5, (hdeps z h6 hoz).1, (hdeps z h6 hoz).2.2]
        exact hdis z h6 hoz hwz
  · intro y hy
    by_cases hye : y = sl.var
    · subst hye; exact hok
    · obtain ⟨h1, -, h3⟩ := hold y hy hye; rw [h1]; exact h.oks y h3
  · intro y hy ho
    by_cases hye : y = sl.var
    · subst hye
      obtain ⟨hd, hrl, hwl, horig, -, -⟩ := hobj ho
      exact ⟨hd.of_objs rfl rfl, hrl, hwl, horig⟩
    · obtain ⟨h1, h2, h3⟩ := hold y hy hye
      rw [h1] at ho ⊢; rw [h2]
      obtain ⟨hd, h4, h5, h6⟩ := h.objs y h3 ho
      exact ⟨hd.of_objs rfl rfl, h4, h5, h6⟩
  · intro y z hy hz hoy hoz hne
    by_cases hye : y = sl.var
    · subst hye
      have hze : z ≠ sl.var := fun e => hne e.symm
      obtain ⟨h1, h2, h3⟩ := hold z hz hze
      rw [h1] at hoz; rw [h2]
      exact fun hw e => (hobj hoy).2.2.2.2.1 z h3 hoz hw e.symm
    · by_cases hze : z = sl.var
      · subst hze
        obtain ⟨h1, h2, h3⟩ := hold y hy hye
        rw [h1] at hoy; rw [h2]
        exact fun hw => (hobj hoz).2.2.2.2.1 y h3 hoy hw.symm
      · obtain ⟨h1, h2, h3⟩ := hold y hy hye
        obtain ⟨h1', h2', h3'⟩ := hold z hz hze
        rw [h1] at hoy; rw [h1'] at hoz; rw [h2, h2']
        exact h.distinct y z h3 h3' hoy hoz hne
  · intro p hp
    by_cases hpx : p.1 = sl.var
    · rcases hpin with hpin | hpin
      · exact absurd (hpx ▸ List.mem_map.2 ⟨p, hp, rfl⟩) hpin
      · rw [hpx, hpin, ← hpx]; exact h.pins p hp
    · rw [hL' p.1 hpx]; exact h.pins p hp
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    refine ⟨by simpa using h1, fun y hy ho hwy => ?_⟩
    by_cases hye : y = sl.var
    · subst hye; exact (hobj ho).2.2.2.2.2.1 hwy p hp
    · obtain ⟨h4, h5, h6⟩ := hold y hy hye
      rw [h4] at ho; rw [h5]; exact h3 y h6 ho hwy
  · intro r hr
    have hne := hrx r hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
    rw [hother r hne, hL' r hne]
    refine ⟨h1, h2, h3, h4.of_objs rfl rfl, h5, h6, fun y hy hoy => ?_, h8⟩
    by_cases hye : y = sl.var
    · subst hye; exact fun e => (hobj hoy).2.2.2.2.2.2.1 r hr e.symm
    · obtain ⟨h9, h10, h11⟩ := hold y hy hye
      rw [h9] at hoy; rw [h10]; exact h7 y h11 hoy
  · intro y hy m hm
    by_cases hye : y = sl.var
    · subst hye
      obtain ⟨fs, hfs⟩ : ∃ fs, Vars.val s' sl.var = .inst fs := by
        cases hv : Vars.val s' sl.var <;> simp_all [SVal.fieldLocs]
      rw [hinN] at hm
      obtain ⟨h1, h2, h3, h4, h5⟩ := (hinst fs hfs).2 m hm
      refine ⟨h1, h2, fun z hz hoz => ?_, fun z hz hzy => ?_, h5, fun z hz => ?_⟩
      · by_cases hze : z = sl.var
        · subst hze; exact fun e => h3 e.symm
        · obtain ⟨h9, h10, h11⟩ := holdR z hz hze
          rw [h9] at hoz; rw [h10]; exact (h4 z h11 hoz).1
      · obtain ⟨-, -, h11⟩ := holdR z hz hzy
        rw [hin z hzy]
        by_cases hoz : (Vars.val s z).isObj = true
        · exact (h4 z h11 hoz).2.1
        · rw [SVal.fieldLocs_nil (by simpa using hoz)]; exact List.not_mem_nil
      · by_cases hze : z = sl.var
        · subst hze; rw [hfs]; exact List.not_mem_nil
        · obtain ⟨h9, h10, h11⟩ := holdR z hz hze
          rw [h9, h10]
          by_cases hoz : (Vars.val s z).isObj = true
          · rw [(hdeps0 z h11 hoz).1]; exact (h4 z h11 hoz).2.2
          · rw [SVal.inner_scalar (by simpa using hoz)]; exact List.not_mem_nil
    obtain ⟨-, -, hyR⟩ := holdR y hy hye
    rw [hin y hye] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner y hyR m hm
    refine ⟨h1, h2, fun z hz hoz => ?_, fun z hz hzy => ?_, h5, fun z hz => ?_⟩
    rotate_left 2
    · by_cases hze : z = sl.var
      · subst hze
        by_cases hoz : (Vars.val s' sl.var).isObj = true
        · rw [(SVal.deps_kept (hobj hoz).1 hoz (fun l _ => hobjs l) rfl).1]
          exact (hnest hoz).2.2.2 y hyR m hm
        · rw [SVal.inner_scalar (by simpa using hoz)]; exact List.not_mem_nil
      · obtain ⟨h9, h10, h11⟩ := holdR z hz hze
        rw [h9, h10]
        by_cases hoz : (Vars.val s z).isObj = true
        · rw [(hdeps0 z h11 hoz).1]; exact h6 z h11
        · rw [SVal.inner_scalar (by simpa using hoz)]; exact List.not_mem_nil
    · by_cases hze : z = sl.var
      · subst hze; exact fun e => (hobj hoz).2.2.2.2.2.2.2 y hyR (e ▸ hm)
      · obtain ⟨h9, h10, h11⟩ := holdR z hz hze
        rw [h9] at hoz; rw [h10]; exact h3 z h11 hoz
    · by_cases hze : z = sl.var
      · subst hze
        rw [hinN]
        intro hm'
        obtain ⟨fs, hfs⟩ : ∃ fs, Vars.val s' sl.var = .inst fs := by
          cases hv : Vars.val s' sl.var <;> simp_all [SVal.fieldLocs]
        have hoy : (Vars.val s y).isObj = true := by
          cases hb : (Vars.val s y).isObj
          · rw [SVal.fieldLocs_nil hb] at hm; cases hm
          · rfl
        exact ((hinst fs hfs).2 m hm').2.2.2.1 y hyR hoy |>.2.1 hm
      · obtain ⟨-, -, h11⟩ := holdR z hz hze
        rw [hin z hze]; exact h4 z h11 hzy
  · intro p hp hy fs hfs
    by_cases hye : p.1 = sl.var
    · simp only [protoOf, hobjs]
      rw [hye] at hfs ⊢
      exact (hinst fs hfs).1 p hp hye
    obtain ⟨h9, h10, h11⟩ := holdR p.1 hy hye
    rw [h9] at hfs; rw [h10]
    simp only [protoOf, hobjs]
    exact h.protos p hp h11 fs hfs

/-- Initializing a scalar variable of the innermost scope. -/
theorem declare {E : EnvLoc} {es : List EnvLoc} {sc : Scope ν} {scs : List (Scope ν)}
    (h : RepL Δ L (E :: es) (sc :: scs) s st) {sl : Slot ν} (hsl : sl ∈ sc) (hun : sl.init = false)
    {s' : σ} (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) (hrand : Vars.rand s' = Vars.rand s)
    (hscalar' : (Vars.val s' sl.var).isObj = false)
    (hok : (Vars.val s' sl.var).Ok) :
    ∃ r, st.env? E = some r ∧ r.vars.lookup (VarNames.name sl.var) = some ⟨none, sl.mutable⟩ ∧
      RepL Δ L (E :: es) (sc.initSlot sl.var :: scs) s'
        (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩) :=
  h.declareAt hsl hun hother hrand (fun _ _ => rfl)
    (by cases hs : Vars.val s' sl.var <;> simp_all [SVal.isObj, SVal.enc, Value.Valid]) hok
    (fun fs e => by rw [e] at hscalar'; cases hscalar')
    (fun ho => by rw [hscalar'] at ho; cases ho) (fun ho => by rw [hscalar'] at ho; cases ho)
    (fun ho => by rw [hscalar'] at ho; cases ho) (.inr rfl)

omit [DecidableEq ν] in
/-- Entering a block whose declarations are the uninitialized slots of `sc`. -/
theorem push {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L (E :: es) scs s st)
    (sc : Scope ν) (hun : ∀ sl ∈ sc, sl.init = false) (hnd : ("arguments" :: "this" :: names (sc :: scs)).Nodup) :
    RepL Δ L (st.envs.size :: E :: es) (sc :: scs) s
      { st with envs := st.envs.push (blockRec (sc.map (bindingOf L s)) E) } := by
  have hE := h.chain.lt
  have hwf : EnvWF st st.envs.size (blockRec (sc.map (bindingOf L s)) E) := by
    refine ⟨fun o ho => by cases ho; exact hE, fun xb hxb v hv => ?_, fun b hb => by cases hb⟩
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.1 hxb
    simp [bindingOf, hun sl hsl] at hv
  have hlive : ∀ y, Live (sc :: scs) y → Live scs y := by
    rintro y ⟨sl, hsl, rfl, hi⟩
    simp only [List.flatten_cons, List.mem_append] at hsl
    rcases hsl with hsl | hsl
    · rw [hun sl hsl] at hi; cases hi
    · exact ⟨sl, hsl, rfl, hi⟩
  have hx := Extends.pushEnv (s := st) (blockRec (sc.map (bindingOf L s)) E)
  refine ⟨h.realmWorld, h.world.pushEnv hwf, h.realm.trans hx, h.keeps.trans (KeepsBut.of_extends hx),
    h.realm_s₀, h.fresh, h.menv, .blk (by simp) hE (h.chain.extend hx.env), hnd,
    fun y hy => h.oks y (hlive y hy), fun y hy ho => ?_,
    fun y z hy hz => h.distinct y z (hlive y hy) (hlive z hz), h.pins, fun p hp => ?_,
    h.nest.transport (fun x hx ho => ⟨hlive x hx, ho, rfl, h.inner_of_objs (by rfl) (by rfl) x (hlive x hx)⟩)
      rfl rfl rfl fun _ hp => hp, ?_, ?_, ?_, ?_, h.host.congr rfl⟩
  · obtain ⟨hd, h3, h4, h5⟩ := h.objs y (hlive y hy) ho
    exact ⟨hd.of_objs rfl rfl, h3, h4, h5⟩
  · obtain ⟨h1, h3⟩ := h.temps p hp
    exact ⟨by simpa [State.obj?] using h1, fun x hx => h3 x (hlive x hx)⟩
  · intro r hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
    exact ⟨h1, h2, h3, h4.of_objs rfl rfl, h5, h6, fun y hy => h7 y (hlive y hy), h8⟩
  · have hR : ∀ y, LiveR Δ (sc :: scs) y → LiveR Δ scs y := fun y hy => hy.imp (hlive y) id
    intro x hx m hm
    rw [SVal.fieldLocs_kept (st := st) (by simp [State.obj?])] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner x (hR x hx) m hm
    exact ⟨h1, h2, fun y hy => h3 y (hR y hy), fun y hy hne => by
      rw [SVal.fieldLocs_kept (st := st) (by simp [State.obj?])]; exact h4 y (hR y hy) hne, h5, fun y hy => by
      rw [(h.deps_eq (st' := { st with envs := st.envs.push (blockRec (sc.map (bindingOf L s)) E) }) (fun l _ => rfl) rfl
        (hR y hy)).1]; exact h6 y (hR y hy)⟩
  · intro p hp hx fs hfs
    simpa [protoOf, State.obj?] using h.protos p hp (hx.imp (hlive _) id) fs hfs
  · have hR : ∀ y, LiveR Δ (sc :: scs) y → LiveR Δ scs y := fun y hy => hy.imp (hlive y) id
    have hk : ∀ l, l < st.objs.size → ({ st with envs := st.envs.push (blockRec (sc.map (bindingOf L s)) E) } : State).obj? l = st.obj? l :=
      fun l _ => rfl
    exact h.frozen.transport (fun x hx => ⟨fun m hm => ⟨hR x hx, by
        unfold FrozenAt at hm ⊢; rwa [(h.deps_eq hk rfl (hR x hx)).2.1] at hm⟩,
      fun ho hw => ⟨hR x hx, rfl, ho, fun m hm => by rwa [(h.deps_eq hk rfl (hR x hx)).1] at hm,
        fun m hm => by rwa [(h.deps_eq hk rfl (hR x hx)).2.2] at hm, hw⟩⟩) fun _ h => h

end RepL

end decl

end JS.Shallow
