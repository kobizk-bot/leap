import JS.Logic.Values
import JS.Logic.String

namespace JS.Logic
open JSString (ofString)

/-- A plain record has an ordinary object and a fixed list of own data properties. -/
def recordObject (proto : Loc) (fields : List (PropertyKey × Property)) : Obj :=
  { kind := .ordinary, props := fields, proto := some proto }

def RecordValues {α : Type} (encode : α → List (PropertyKey × Property))
    (s : State) (l : Loc) (x : α) : Prop :=
  s.obj? l = some (recordObject s.intrinsics.objectPrototype (encode x))

theorem RecordValues.kept {α : Type} {encode : α → List (PropertyKey × Property)}
    {s σ : State} {l : Loc} {x : α} (h : RecordValues encode s l x) (hk : Kept s σ) :
    RecordValues encode σ l x := by
  unfold RecordValues at *
  rw [hk.intrinsics, hk.obj l (lt_of_obj? h)]
  exact h

theorem RecordValues.getMemberP {α : Type} {encode : α → List (PropertyKey × Property)}
    {s : State} {l : Loc} {x : α} {key : String} {v : Value}
    (h : RecordValues encode s l x)
    (hp : (encode x).lookup (.string (ofString key)) = some (.data v)) :
    getMemberP s (.object l) (.string (ofString key)) = some v := by
  simp only [JS.Logic.getMemberP, propertyKeyP, Option.bind_some]
  exact getPropP_own h (by simpa [recordObject, Obj.ownProperty?] using hp)

theorem run_createDataProperty_ordinary {s : State} {l : Loc} {o : Obj} {k : PropertyKey}
    {v : Value} {call : CallFn} (ho : s.obj? l = some o) (hk : o.kind = .ordinary)
    (he : o.extensible = true) (hu : o.unmodelled = []) (hp : o.props.lookup k = none) :
    run (createDataPropertyOrThrow call l k v) s =
      (.ok (), { s with objs := s.objs.set! l { o with props := o.props ++ [(k, .data v)] } }) := by
  simp [createDataPropertyOrThrow, createDataProperty, defineOwnProperty, run_bind, run_getObj ho,
    hk, he, hu, defineInProps, hp, validateAndApply, Descriptor.ofValue,
    Descriptor.isAccessor, Property.toDescriptor, setObj]

/-- Evaluating the initialized fields of a record, in source order. -/
def recordParts (fuel : Nat) (env : EnvLoc) (l : Loc) : List (JSString × Expr) → M Unit
  | [] => pure ()
  | (key, e) :: rest => do
    if key = ofString "__proto__" then unsupported "__proto__ in an object literal"
    let k ← evalPropName fuel env (.lit key)
    let v ← evalNamed fuel env e (← functionName k)
    createDataPropertyOrThrow (callFunction fuel) l k v
    recordParts fuel env l rest

/-- The property-definition loop for ordinary initialized fields. -/
theorem recordParts_forIn (fuel : Nat) (env : EnvLoc) (l : Loc)
    (parts : List (JSString × Expr)) :
    (forIn parts () fun (key, e) _ => do
      if key = ofString "__proto__" then unsupported "__proto__ in an object literal"
      let k ← evalPropName fuel env (.lit key)
      let v ← evalNamed fuel env e (← functionName k)
      createDataPropertyOrThrow (callFunction fuel) l k v
      pure (.yield ())) = recordParts fuel env l parts := by
  induction parts with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨key, e⟩
    by_cases hk : key = ofString "__proto__"
    · simp [List.forIn_cons, recordParts, hk, unsupported]
    · simp only [List.forIn_cons, recordParts, hk, ↓reduceIte, pure_bind, bind_assoc]
      congr 1
      funext k
      congr 1
      funext name
      congr 1
      funext v
      congr 1
      funext ignored
      exact ih

/-- Entry to a plain object literal. Allocation precedes field evaluation. -/
theorem evalExpr_record {s : State} {env : EnvLoc} {Q : Post Value}
    {parts : List (JSString × Expr)}
    (h : Total (fun k => recordParts k env s.objs.size parts)
      ⟨fun _ => Q.ok (.object s.objs.size), Q.throw⟩
      { s with objs := s.objs.push (recordObject s.intrinsics.objectPrototype []) }) :
    Total (evalExpr · env (.object (parts.map fun (key, e) => .init (.lit key) e))) Q s := by
  apply Total.of_succ
  conv => enter [1, k]; rw [evalExpr]
  refine Total.bind_step (b := s.objs.size) (s' := { s with objs := s.objs.push (recordObject s.intrinsics.objectPrototype []) }) (fun _ => ?_) ?_
  · simp [allocOrdinary, intrinsics, run_bind, ordinaryObjectCreate, run_allocObj, recordObject]
  · simp only [List.forIn_map]
    change Total (fun k => (forIn parts () fun (key, e) _ => do
      if key = ofString "__proto__" then unsupported "__proto__ in an object literal"
      let pk ← evalPropName k env (.lit key)
      let v ← evalNamed k env e (← functionName pk)
      createDataPropertyOrThrow (callFunction k) s.objs.size pk v
      pure (.yield ())) >>= fun _ => pure (.object s.objs.size)) Q _
    simp only [recordParts_forIn]
    apply Total.bind
    exact Total.mono h (fun _ _ h => Total.pure h) (fun _ _ h => h)

theorem recordParts_nil {s : State} {env : EnvLoc} {l : Loc} {Q : Post Unit}
    (h : Q.ok () s) : Total (fun k => recordParts k env l []) Q s := Total.pure h

/-- Initialize a fresh key with an expression whose evaluation is described by its postcondition. -/
theorem recordParts_cons {s : State} {env : EnvLoc} {l : Loc} {Q : Post Unit}
    {key : JSString} {e : Expr} {rest : List (JSString × Expr)}
    (hk : key ≠ ofString "__proto__")
    (hf : ∀ f, e ≠ .function f) (hc : ∀ n cl, e ≠ .class n cl)
    (h : Total (evalExpr · env e) ⟨fun v σ => ∃ o,
      σ.obj? l = some o ∧ o.kind = .ordinary ∧ o.extensible = true ∧ o.unmodelled = [] ∧
      o.props.lookup (.string key) = none ∧
      Total (fun k => recordParts k env l rest)
        Q { σ with objs := σ.objs.set! l { o with props := o.props ++ [(.string key, .data v)] } }, Q.throw⟩ s) :
    Total (fun k => recordParts k env l ((key, e) :: rest)) Q s := by
  apply Total.of_succ
  simp only [recordParts, hk, ↓reduceIte, evalPropName, functionName, pure_bind]
  apply Total.bind
  refine Total.mono (evalNamed_expr hf hc h).succ (fun v σ ⟨o, ho, hok, he, hu, hp, ht⟩ => ?_)
    (fun _ _ h => h)
  exact Total.bind_step (fun _ => run_createDataProperty_ordinary ho hok he hu hp) ht.succ

end JS.Logic

namespace JS.Logic

theorem ObjWF.recordObject {s : State} {l p : Loc} {fields : List (PropertyKey × Property)}
    (hp : p < l) (hv : ∀ kp ∈ fields, kp.2.Valid s) :
    ObjWF s l (recordObject p fields) :=
  ⟨fun _ h => by cases h; exact hp, hv, trivial⟩

theorem World.objectPrototype_lt {s : State} (hw : World s) :
    s.intrinsics.objectPrototype < s.objs.size := by
  obtain ⟨o, ho, _⟩ := hw.realm.objectPrototype
  exact lt_of_obj? ho

theorem RecordValues.of_obj_eq {α : Type} {encode : α → List (PropertyKey × Property)}
    {s σ : State} {l : Loc} {x : α}
    (ho : σ.obj? l = s.obj? l) (hi : σ.intrinsics = s.intrinsics)
    (h : RecordValues encode s l x) : RecordValues encode σ l x := by
  unfold RecordValues at *
  rw [ho, hi]
  exact h

/-- The result is a record with a stated identity or freshness condition. -/
def ReturnsRecord {α : Type} (encode : α → List (PropertyKey × Property)) (s : State) (x : α)
    (identity : Loc → Prop) : Post Value :=
  ⟨fun v σ => ∃ l, v = .object l ∧ RecordValues encode σ l x ∧ identity l ∧ World σ ∧ Extends s σ,
   fun _ _ => False⟩

theorem Frame.returnsRecord {α : Type} {encode : α → List (PropertyKey × Property)}
    {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc} {σ : State} {x : α}
    {identity : Loc → Prop} {l : Loc} (hF : Frame c Γ env σ)
    (hd : RecordValues encode σ l x) (hi : identity l) :
    (StmtPost.ofCall (ReturnsRecord encode c.s₀ x identity)).ret (.object l) σ :=
  ⟨l, rfl, hd, hi, hF.world, hF.ext⟩

theorem Total.returnsRecord {α : Type} {encode : α → List (PropertyKey × Property)}
    {call : Nat → M Value} {s : State} {x : α} {identity : Loc → Prop}
    (h : Total call (ReturnsRecord encode s x identity) s) :
    ∃ k₀ l σ, (∀ k, k₀ ≤ k → run (call k) s = (.ok (.object l), σ)) ∧
      RecordValues encode σ l x ∧ identity l ∧ World σ ∧ Extends s σ := by
  obtain ⟨k₀, ⟨r, σ⟩, hk, hq⟩ := h.converges
  cases r with
  | error e => cases e <;> cases hq
  | ok v => obtain ⟨l, rfl, hd, hi, hw, hx⟩ := hq; exact ⟨k₀, l, σ, hk, hd, hi, hw, hx⟩

end JS.Logic

namespace JS.Logic

def replaceData (fields : List (PropertyKey × Property)) (key : PropertyKey) (v : Value) :=
  fields.map fun (k, p) => if k = key then (k, Property.data v) else (k, p)

theorem run_objSet_ordinary {s : State} {l : Loc} {o : Obj} {key : PropertyKey}
    {old v : Value} {call : CallFn} (ho : s.obj? l = some o) (hk : o.kind = .ordinary)
    (he : o.extensible = true) (hu : o.unmodelled = [])
    (hp : o.props.lookup key = some (.data old)) :
    run (objSet call l key v (.object l)) s =
      (.ok true, { s with objs := s.objs.set! l { o with props := replaceData o.props key v } }) := by
  have hown : o.ownProperty? key = some (.data old) := by simp [Obj.ownProperty?, hk, hp]
  have hfind : findPropertyP s l key = some (some (.data old)) := by
    rw [findPropertyP_eq]; simp [ho, hown]
  simp [objSet, run_bind, run_findProperty hfind, setWithOwnDescriptor, getOwnProperty?,
    run_getObj ho, hown, defineOwnProperty, hu, hk, defineInProps, hp, he,
    validateAndApply, Descriptor.isAccessor, Descriptor.isData, Id.run,
    setObj, replaceData, run_map]

/-- Assignment to an existing writable own field of an ordinary object. -/
theorem evalExpr_assign_member {s : State} {env : EnvLoc} {Q : Post Value}
    {obj rhs : Expr} {key : String} {l : Loc} {o : Obj} {old v : Value}
    (hobj : evalPure s env obj = some (.object l)) (hrhs : evalPure s env rhs = some v)
    (ho : s.obj? l = some o) (hk : o.kind = .ordinary) (he : o.extensible = true)
    (hu : o.unmodelled = []) (hp : o.props.lookup (.string (JSString.ofString key)) = some (.data old))
    (hq : Q.ok v { s with objs := s.objs.set! l { o with props := replaceData o.props (.string (JSString.ofString key)) v } }) :
    Total (evalExpr · env (.assign none (.member obj key) rhs)) Q s := by
  apply Total.of_succ
  apply Total.of_succ
  conv => enter [1, k]; rw [evalExpr, evalRef]; simp only [bind_assoc, pure_bind]
  apply Total.bind
  refine Total.evalPure hobj ?_
  apply Total.bind
  refine (Total.evalPure hrhs ?_).succ
  change Total (fun k => putRef (k + 1) env (.prop (.object l) (.string (JSString.ofString key)) (.object l)) v >>= fun _ => pure v) Q s
  refine Total.of_forall (o := (.ok v, _)) (fun _ => ?_) hq
  simp [putRef, putV, run_bind, run_toPropertyKey (v := .string (JSString.ofString key)) rfl,
    run_objSet_ordinary ho hk he hu hp]

end JS.Logic

namespace JS.Logic

/-- Updating a fixed record field uses the codec of the resulting shallow value. -/
theorem evalExpr_assign_record {α : Type} {encode : α → List (PropertyKey × Property)}
    {s : State} {env : EnvLoc} {obj rhs : Expr} {key : String} {l : Loc}
    {x y : α} {old v : Value} {Q : Post Value}
    (hobj : evalPure s env obj = some (.object l))
    (hrhs : evalPure s env rhs = some v) (hd : RecordValues encode s l x)
    (hp : (encode x).lookup (.string (JSString.ofString key)) = some (.data old))
    (hf : replaceData (encode x) (.string (JSString.ofString key)) v = encode y)
    (hq : Q.ok v { s with objs := s.objs.set! l (recordObject s.intrinsics.objectPrototype (encode y)) }) :
    Total (evalExpr · env (.assign none (.member obj key) rhs)) Q s := by
  refine evalExpr_assign_member hobj hrhs hd rfl rfl rfl hp ?_
  simpa only [recordObject, hf] using hq

/-- An array of references to records. Repeated references retain their shared identity. -/
def DenseRecords {α : Type} (encode : α → List (PropertyKey × Property))
    (s : State) (l : Loc) (xs : Array α) : Prop :=
  ∃ refs : Array Loc, DenseValues Value.object s l refs ∧ refs.size = xs.size ∧
    ∀ i (hi : i < xs.size), RecordValues encode s refs[i]! xs[i]

noncomputable def DenseRecords.refs {α : Type} {encode : α → List (PropertyKey × Property)}
    {s : State} {l : Loc} {xs : Array α} (h : DenseRecords encode s l xs) : Array Loc :=
  Classical.choose h

theorem DenseRecords.refs_size {α : Type} {encode : α → List (PropertyKey × Property)}
    {s : State} {l : Loc} {xs : Array α} (h : DenseRecords encode s l xs) : h.refs.size = xs.size :=
  (Classical.choose_spec h).2.1

theorem DenseRecords.dense {α : Type} {encode : α → List (PropertyKey × Property)}
    {s : State} {l : Loc} {xs : Array α} (h : DenseRecords encode s l xs) :
    DenseArray s l (h.refs.toList.map .object) := (Classical.choose_spec h).1

theorem DenseRecords.at {α : Type} {encode : α → List (PropertyKey × Property)}
    {s : State} {l : Loc} {xs : Array α} (h : DenseRecords encode s l xs) {i : Nat}
    (hi : i < xs.size) : RecordValues encode s h.refs[i]! xs[i] :=
  (Classical.choose_spec h).2.2 i hi

theorem DenseRecords.size_le {α : Type} {encode : α → List (PropertyKey × Property)}
    {s : State} {l : Loc} {xs : Array α} (h : DenseRecords encode s l xs) (hw : World s) :
    xs.size ≤ 2^32 - 1 := by simpa [h.refs_size] using h.dense.length_le hw

theorem DenseRecords.kept {α : Type} {encode : α → List (PropertyKey × Property)}
    {s σ : State} {l : Loc} {xs : Array α} (h : DenseRecords encode s l xs) (hk : Kept s σ) :
    DenseRecords encode σ l xs :=
  ⟨h.refs, h.dense.kept hk, h.refs_size, fun _ hi => (h.at hi).kept hk⟩

theorem DenseRecords.getMemberP_length {α : Type} {encode : α → List (PropertyKey × Property)}
    {s : State} {l : Loc} {xs : Array α} (h : DenseRecords encode s l xs) :
    getMemberP s (.object l) (.string (JSString.ofString "length")) = some (.number (.ofNat xs.size)) := by
  simpa [h.refs_size] using h.dense.getMemberP_length

theorem DenseRecords.getMemberP_index {α : Type} {encode : α → List (PropertyKey × Property)}
    {s : State} {l : Loc} {xs : Array α} (h : DenseRecords encode s l xs) (hs : xs.size ≤ 2^32 - 1)
    {i : Nat} (hi : i < xs.size) :
    getMemberP s (.object l) (.number (.ofNat i)) = some (.object h.refs[i]!) := by
  have hr := h.dense.getMemberP_index (by simpa [h.refs_size] using hs) (i := i)
    (by simpa [h.refs_size] using hi)
  simpa [getElem!_pos h.refs i (show i < h.refs.size by rw [h.refs_size]; exact hi)] using hr

/-- Member evaluation can follow a computation that returns an object reference. -/
theorem evalExpr_member {s : State} {env : EnvLoc} {Q : Post Value} {obj : Expr} {key : String}
    (h : Total (evalExpr · env obj) ⟨fun base σ => ∃ v,
      getMemberP σ base (.string (JSString.ofString key)) = some v ∧ Q.ok v σ, Q.throw⟩ s) :
    Total (evalExpr · env (.member obj key)) Q s := by
  apply Total.of_succ
  change Total (fun k => evalExpr k env obj >>= fun base =>
    getMember (callFunction k) base (.string (JSString.ofString key))) Q s
  apply Total.bind
  exact Total.mono h (fun _ _ ⟨_, hp, hq⟩ => Total.of_forall (fun _ => run_getMember hp) hq)
    (fun _ _ h => h)

end JS.Logic

namespace JS.Logic

/-- The result is an array of record references with a stated identity or freshness condition. -/
def ReturnsRecords {α : Type} (encode : α → List (PropertyKey × Property)) (s : State) (x : Array α)
    (identity : Loc → Prop) : Post Value :=
  ⟨fun v σ => ∃ l, v = .object l ∧ DenseRecords encode σ l x ∧ identity l ∧ World σ ∧ Extends s σ,
   fun _ _ => False⟩

theorem Frame.returnsRecords {α : Type} {encode : α → List (PropertyKey × Property)}
    {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc} {σ : State} {x : Array α}
    {identity : Loc → Prop} {l : Loc} (hF : Frame c Γ env σ)
    (hd : DenseRecords encode σ l x) (hi : identity l) :
    (StmtPost.ofCall (ReturnsRecords encode c.s₀ x identity)).ret (.object l) σ :=
  ⟨l, rfl, hd, hi, hF.world, hF.ext⟩

theorem Total.returnsRecords {α : Type} {encode : α → List (PropertyKey × Property)}
    {call : Nat → M Value} {s : State} {x : Array α} {identity : Loc → Prop}
    (h : Total call (ReturnsRecords encode s x identity) s) :
    ∃ k₀ l σ, (∀ k, k₀ ≤ k → run (call k) s = (.ok (.object l), σ)) ∧
      DenseRecords encode σ l x ∧ identity l ∧ World σ ∧ Extends s σ := by
  obtain ⟨k₀, ⟨r, σ⟩, hk, hq⟩ := h.converges
  cases r with
  | error e => cases e <;> cases hq
  | ok v => obtain ⟨l, rfl, hd, hi, hw, hx⟩ := hq; exact ⟨k₀, l, σ, hk, hd, hi, hw, hx⟩

end JS.Logic
