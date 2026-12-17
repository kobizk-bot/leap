import JS.Shallow.CtorLink

/-!
# Constructors of classes with field initializers

`new C(args)` for a base class `C` whose first fields have initializers that are literals or `[]`
and whose other fields the constructor assigns as in `JS.Shallow.CtorLink`
(`construct_inits`), and for a class without a constructor whose fields all have such
initializers (`construct_default`). The construction allocates the instance, creates the
constructor's function environment record, and defines the fields: each initializer is a method
closure over the class environment (`InitAt`) whose call evaluates its expression (`ClosedInit`)
in a record of its own, newer than the constructor's (`callFunction_init`); the fields without
initializers are `undefined`. The constructor's body then runs in its record, which is no longer
the newest one (`evalBody_at`).
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-! ## A function body in an older environment record -/

section envAt

variable {t : State} {e : EnvLoc}

theorem env?_set_self {R : EnvRec} (he : e < t.envs.size) :
    ({ t with envs := t.envs.set! e R } : State).env? e = some R := by
  simp [State.env?, he]

theorem envs_set_set (a : Array EnvRec) (i : Nat) (x y : EnvRec) : (a.set! i x).set! i y = a.set! i y := by
  apply Array.ext_getElem?
  intro j
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases hj : i = j <;> simp [hj]

theorem run_forIn_declareAt (m : Bool) (he : e < t.envs.size) :
    ∀ (xs : List String) (R : EnvRec), xs.Nodup → (∀ x ∈ xs, R.vars.lookup x = none) →
      run (forIn xs PUnit.unit fun x _ => do
          declare e x m none
          pure (ForInStep.yield PUnit.unit)) { t with envs := t.envs.set! e R } =
        (.ok ⟨⟩, { t with envs := t.envs.set! e { R with vars := R.vars ++ xs.map fun x => (x, ⟨none, m⟩) } }) := by
  intro xs
  induction xs with
  | nil => intro R _ _; simp
  | cons x xs ih =>
    intro R hnd hfresh
    rw [List.forIn_cons, run_bind, run_bind, run_declare (env?_set_self he) (hfresh x (by simp))]
    simp only [run_pure, envs_set_set]
    have := ih { R with vars := R.vars ++ [(x, { value := none, mutable := m })] } (List.nodup_cons.1 hnd).2
      (fun y hy => by
        rw [JS.Logic.lookup_append_none (hfresh y (by simp [hy]))]
        have : (y == x) = false := by
          simpa using (fun h => (List.nodup_cons.1 hnd).1 (h ▸ hy) : y ≠ x)
        simp [List.lookup_cons, this])
    simp only [List.append_assoc, List.singleton_append] at this
    exact this

theorem converges_bindParamsAt (he : e < t.envs.size) :
    ∀ (names : List String) (args : List Value) (pre post : List (String × Binding)) (R : EnvRec),
      R.vars = pre ++ names.map (fun x => (x, ⟨none, true⟩)) ++ post → names.Nodup →
      (∀ x ∈ names, x ∉ pre.map Prod.fst ∧ x ∉ post.map Prod.fst) →
      Converges (bindParams · e (names.map .ident) none args)
        { t with envs := t.envs.set! e R }
        (.ok ⟨⟩, { t with envs := t.envs.set! e { R with vars := pre ++ paramBindings names args ++ post } }) := by
  intro names
  induction names with
  | nil =>
    intro args pre post R hv _ _
    refine Converges.of_succ (Converges.of_forall fun k => ?_)
    have : ({ R with vars := pre ++ paramBindings [] args ++ post } : EnvRec) = R := by
      cases R; simp_all [paramBindings]
    rw [this]; rfl
  | cons x xs ih =>
    intro args pre post R hv hnd hfresh
    have hx := hfresh x (by simp)
    have hxs : x ∉ xs := (List.nodup_cons.1 hnd).1
    have hrest : x ∉ (xs.map (fun x => (x, ({ value := none, mutable := true } : Binding))) ++ post).map Prod.fst := by
      simp only [List.map_append, List.map_map, List.mem_append, not_or]
      exact ⟨by simpa [Function.comp_def] using hxs, hx.2⟩
    have hlook : R.vars.lookup x = some ⟨none, true⟩ := by
      rw [hv, List.map_cons, List.append_assoc, List.cons_append, JS.Logic.lookup_append_none (lookup_none_of_not_mem hx.1)]
      simp
    let a := args.headD .undefined
    let R' : EnvRec :=
      { R with vars := (pre ++ [(x, ⟨some a, true⟩)]) ++ xs.map (fun x => (x, ⟨none, true⟩)) ++ post }
    have hR' : updateVars R.vars x { (⟨none, true⟩ : Binding) with value := some a } = R'.vars := by
      rw [hv, List.map_cons, List.append_assoc, List.cons_append, updateVars_mid hx.1 hrest]
      simp [R']
    have hstep : Converges (bindPattern · e .init (.ident x) a)
        { t with envs := t.envs.set! e R } (.ok ⟨⟩, { t with envs := t.envs.set! e R' }) := by
      refine Converges.of_succ (Converges.of_forall fun k => ?_)
      show run (initializeBinding _ x a) _ = _
      rw [run_initializeBinding (env?_set_self he) hlook]
      simp only [writeBinding, envs_set_set, hR']
      rfl
    have hih := ih args.tail (pre ++ [(x, ⟨some a, true⟩)]) post R' rfl (List.nodup_cons.1 hnd).2
      (fun y hy => by
        have := hfresh y (by simp [hy])
        refine ⟨?_, this.2⟩
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
          not_or]
        exact ⟨this.1, fun h => hxs (h ▸ hy)⟩)
    have heq : ({ R' with vars := (pre ++ [(x, ⟨some a, true⟩)]) ++ paramBindings xs args.tail ++ post } : EnvRec) =
        { R with vars := pre ++ paramBindings (x :: xs) args ++ post } := by
      cases args <;> simp [R', paramBindings, a]
    rw [heq] at hih
    refine Converges.of_succ (Converges.of_eq (hstep.bind_ok
      (d := fun k _ => bindParams k e (xs.map .ident) none args.tail) hih) fun k => ?_)
    cases args <;> rfl

/-- The body of a class constructor without declarations from its function environment record
`e`, which need not be the newest one: the record then binds the arguments object and the
parameters. -/
theorem evalBody_at {c : Closure} {names : List String} {body : List Stmt} {R0 : EnvRec}
    {args : List Value} {Q : Post Value}
    (hkind : ∃ k fields, c.kind = .classConstructor k fields)
    (hc : ∃ name fk, c.code = .function (.mk name (names.map .ident) none body fk))
    (hvar : varNames body = []) (hfun : functionDecls body = []) (hlex : lexicalNames body = [])
    (hnodup : names.Nodup) (harg : "arguments" ∉ names) (he : t.env? e = some R0) (h0 : R0.vars = [])
    (h : Total (evalStmts · e body) (StmtPost.ofCall Q).post
      { t with objs := t.objs.push (argumentsObj t.intrinsics args),
               envs := t.envs.set! e { R0 with vars := bodyVarsOf t.objs.size names args [] } }) :
    Total (evalBody · c e args) Q t := by
  obtain ⟨name, fk, hcode⟩ := hc
  obtain ⟨kk, ff, hkind⟩ := hkind
  have helt : e < t.envs.size := by
    simp only [State.env?] at he
    exact (Array.getElem?_eq_some_iff.1 he).1
  have hargs : names.contains "arguments" = false := by simpa using harg
  let s0 : State := { t with objs := t.objs.push (argumentsObj t.intrinsics args) }
  have hs0 : s0.envs = t.envs := rfl
  have he0 : e < s0.envs.size := helt
  let A : List (String × Binding) := [("arguments", ⟨some (.object t.objs.size), false⟩)]
  let R1 : EnvRec := { R0 with vars := A }
  let R2 : EnvRec := { R1 with vars := A ++ names.map fun x => (x, ⟨none, true⟩) }
  apply Total.of_succ
  conv => enter [1, k]; simp only [evalBody, hcode, hkind]
  apply Total.of_succ
  conv => enter [1, k]; simp only [instantiateFunction, hcode, hkind, flatMap_boundNames_idents,
    any_containsExpression_idents, hvar, hfun, hlex, List.map_nil, List.append_nil, hargs,
    Bool.false_or, Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    List.forIn_nil, pure_bind, bind_assoc, instantiateLexical, List.contains_nil]
  refine Total.bind_step (b := t.objs.size) (s' := s0)
    (fun _ => by rw [run_createUnmappedArgumentsObject]) ?_
  have he0' : s0.env? e = some R0 := he
  refine Total.bind_step (b := ⟨⟩) (s' := { s0 with envs := s0.envs.set! e R1 })
    (fun _ => by rw [run_declare he0' (by simp [h0])]; simp [R1, A, h0]) ?_
  refine Total.bind_step (fun _ => run_forIn_declareAt (t := s0) true he0 names R1 hnodup (fun x hx => ?_)) ?_
  · have : (x == "arguments") = false := by
      simpa using (fun e => harg (by simp [e ▸ hx]) : x ≠ "arguments")
    simp [R1, A, List.lookup_cons, this]
  refine Total.bind_converges (converges_bindParamsAt (t := s0) he0 names args A [] R2 (by simp [R2])
    hnodup (fun x hx => ⟨fun hm => harg (by simp [A] at hm; simp [← hm, hx]), by simp⟩)) ?_
  refine Total.state_eq (s := { s0 with
      envs := t.envs.set! e { R0 with vars := bodyVarsOf t.objs.size names args [] } }) ?_
    (by simp [bodyVarsOf, R2, R1, A, s0])
  apply Total.bind
  refine Total.mono h.succ (fun cpl s1 hc => ?_) (fun _ _ h => h)
  cases cpl <;> exact Total.pure hc

end envAt

/-! ## Field initializers -/

/-- What a field's initializer gives, from `st`: the encoding of `v`, in a later world with the
same host, at a new location that holds it as a field without pairs for an object. -/
def InitPost (st : State) (v : SVal) : Post Value :=
  ⟨fun w st' => World st' ∧ Extends st st' ∧ st'.host = st.host ∧ v.Ok ∧ ∃ l,
    w = v.enc l ∧ (v.isObj = true → v.FieldHolds st' l ∧ v.fieldFrozen st' l = [] ∧ st.objs.size ≤ l),
    fun _ _ => False⟩

/-- An initializer expression that gives `v` from every world, in every environment: a literal or
`[]`, which reads no binding. -/
def ClosedInit (e : Expr) (v : SVal) : Prop :=
  ∀ (E : EnvLoc) (name : JSString) (st : State), World st → Total (evalNamed · E e name) (InitPost st v) st

theorem ClosedInit.ofP {e : Expr} {w : Value} {v : SVal} (hf : ∀ f, e ≠ .function f) (hc : ∀ n c, e ≠ .class n c)
    (h : ∀ st E, evalP st E e = some w) (hv : ∀ l, v.enc l = w) (hs : v.isObj = false) (hok : v.Ok) :
    ClosedInit e v := by
  intro E name st hw
  apply Total.of_succ
  have hn : ∀ k, evalNamed (k + 1) E e name = evalExpr k E e := by
    intro k
    cases e <;> first | rfl | exact absurd rfl (hf _) | exact absurd rfl (hc _ _)
  refine Total.congr (fun k => (hn k).symm) (Total.of_converges (evalP_converges e (h st E)) ?_)
  exact ⟨hw, Extends.refl st, rfl, hok, 0, (hv 0).symm, fun ho => by rw [hs] at ho; cases ho⟩

theorem ClosedInit.num (n : Number) : ClosedInit (.num n) (.num n) :=
  .ofP (fun _ => nofun) (fun _ _ => nofun) (fun _ _ => rfl) (fun _ => rfl) rfl trivial

theorem ClosedInit.int (n : Number) (k : Int) (hn : Number.ofInt k = n) (hk : k.natAbs ≤ 2^53) :
    ClosedInit (.num n) (.int k) :=
  .ofP (fun _ => nofun) (fun _ _ => nofun) (fun _ _ => rfl) (fun _ => by rw [← hn]; rfl) rfl hk

theorem ClosedInit.bool (b : Bool) : ClosedInit (.bool b) (.bool b) :=
  .ofP (fun _ => nofun) (fun _ _ => nofun) (fun _ _ => rfl) (fun _ => rfl) rfl trivial

theorem ClosedInit.str (t : JSString) : ClosedInit (.str t) (.str t) :=
  .ofP (fun _ => nofun) (fun _ _ => nofun) (fun _ _ => rfl) (fun _ => rfl) rfl trivial

/-- `[]` for a field holding an array of primitives. -/
theorem ClosedInit.emptyArr : ClosedInit (.array []) (.arr []) := by
  intro E name st hw
  apply Total.of_succ
  show Total (fun k => evalExpr k E (.array [])) _ st
  refine evalExpr_array (evalElems_nil ⟨by simp, ?_⟩)
  have hpl : st.intrinsics.arrayPrototype < st.objs.size := hw.arrayPrototype_lt
  have hwf : ObjWF { st with objs := st.objs.push (literalArray st.intrinsics.arrayPrototype []) } st.objs.size
      (literalArray st.intrinsics.arrayPrototype []) := by
    rw [show ([] : List (Option Value)) = ([] : List Value).map some from rfl, literalArray_some]
    exact ObjWF.denseArray hpl (by simp) (by simp)
  have hd : DenseArray { st with objs := st.objs.push (literalArray st.intrinsics.arrayPrototype []) } st.objs.size [] := by
    simp [DenseArray, State.obj?, literalArray, denseArray, arrayPrefix, denseProps]
  exact ⟨hw.pushObj hwf, Extends.pushObj _, rfl, trivial, st.objs.size, rfl, fun _ => ⟨hd, rfl, Nat.le_refl _⟩⟩

/-- `[]` for a field holding nested arrays or pairs. -/
theorem ClosedInit.emptyNest {α : Type} [Nested α] : ClosedInit (.array []) (.nest (Nest.of (#[] : Array α))) := by
  intro E name st hw
  apply Total.of_succ
  show Total (fun k => evalExpr k E (.array [])) _ st
  refine evalExpr_array (evalElems_nil ⟨by simp, ?_⟩)
  have hpl : st.intrinsics.arrayPrototype < st.objs.size := hw.arrayPrototype_lt
  have hwf : ObjWF { st with objs := st.objs.push (literalArray st.intrinsics.arrayPrototype []) } st.objs.size
      (literalArray st.intrinsics.arrayPrototype []) := by
    rw [show ([] : List (Option Value)) = ([] : List Value).map some from rfl, literalArray_some]
    exact ObjWF.denseArray hpl (by simp) (by simp)
  have hd : DenseArray { st with objs := st.objs.push (literalArray st.intrinsics.arrayPrototype []) } st.objs.size [] := by
    simp [DenseArray, State.obj?, literalArray, denseArray, arrayPrefix, denseProps]
  have hel : elemsAt { st with objs := st.objs.push (literalArray st.intrinsics.arrayPrototype []) } st.objs.size = [] :=
    DenseArray.elemsAt hd
  refine ⟨hw.pushObj hwf, Extends.pushObj _, rfl, trivial, st.objs.size, rfl, fun _ => ⟨⟨⟨[], hd, rfl, by simp⟩, ?_⟩, ?_, Nat.le_refl _⟩⟩
  · show Nested.innerAt _ _ _ = []
    simp [Nested.innerAt, hel]
  · show Nested.frozenAt _ _ _ = []
    simp [Nested.frozenAt, hel]

/-- The initializer of the field `key` of a class in the realm: the method closure at `i` over
the class environment `cenv` whose code is the initializer expression `e`. -/
def InitAt (realm : State) (i : Loc) (key : JSString) (e : Expr) (cenv : EnvLoc) : Prop :=
  ∃ fo c, realm.obj? i = some fo ∧ fo.kind = .closure c ∧ c.kind = .method ∧
    c.code = .fieldInitializer e (.string key) ∧ c.env = cenv

/-- A call of a field initializer with the instance `O` as its `this`: its expression evaluates in
a new function environment record. -/
theorem callFunction_init {realm st : State} {i O : Loc} {key : JSString} {e : Expr} {cenv : EnvLoc} {v : SVal}
    (hw : World st) (hx : Extends realm st) (hi : InitAt realm i key e cenv) (hO : O < st.objs.size)
    (hcl : ClosedInit e v) :
    Total (callFunction · (.object i) (.object O) []) (InitPost st v) st := by
  obtain ⟨fo, c, hfo, hk, hck, hcode, -⟩ := hi
  have ho : st.obj? i = some fo := (hx.obj i (lt_of_obj? hfo)).trans hfo
  let R : EnvRec :=
    { outer := some c.env, thisBinding := some { value := some (.object O), functionObject := some i, newTarget := .undefined } }
  have hR : EnvWF st st.envs.size R :=
    ⟨fun o h => by simp only [R, Option.some.injEq] at h; subst h; exact hw.closure_env ho hk,
     fun xb hxb => by simp [R] at hxb,
     fun b hb => by
      simp only [R, Option.some.injEq] at hb; subst hb
      exact ⟨fun v hv => by cases hv; exact hO, fun f hf => by cases hf; exact lt_of_obj? ho, trivial⟩⟩
  have hw1 := hw.pushEnv hR
  apply Total.of_succ
  conv => enter [1, k]; simp only [callFunction, newFunctionEnv, hck]
  refine Total.bind_run (fun _ => run_getObj ho) ?_
  simp only [hk, hck, Bool.false_eq_true, ↓reduceIte]
  refine Total.bind_step (fun _ => run_allocEnv _) ?_
  apply Total.of_succ
  conv => enter [1, k]; simp only [evalBody, hcode, hck, functionName, pure_bind]
  refine Total.mono (hcl st.envs.size key _ hw1) (fun w st' ⟨h1, h2, h3, h4, l, h5, h6⟩ =>
    ⟨h1, (Extends.pushEnv _).trans h2, h3, h4, l, h5, fun ho => ?_⟩) (fun _ _ h => h)
  obtain ⟨a, b, c⟩ := h6 ho
  exact ⟨a, b, by simpa using c⟩

/-! ## Defining the fields -/

/-- The fields of a class with initializers, by their keys, the locations of their initializers,
their expressions and the values they give. -/
def initFields (inits : List (String × Loc × Expr × SVal)) : List ClassField :=
  inits.map fun p => ⟨.string (ofString p.1), some p.2.1⟩

/-- The fields with initializers as an instance holds them. -/
def initVals (inits : List (String × Loc × Expr × SVal)) : List (PropertyKey × SVal) :=
  inits.map fun p => (.string (ofString p.1), p.2.2.2)

/-- The constructor of a base class in the realm whose fields with the initializers `inits`
precede those with the keys `ks`, without initializers, and the initializers' closures. -/
def CtorFieldsAt (realm : State) (F P : Loc) (inits : List (String × Loc × Expr × SVal)) (ks : List PropertyKey)
    (code : Code) (cenv : EnvLoc) : Prop :=
  CtorAt realm F P (initFields inits ++ plainFields ks) code cenv ∧ ∀ p ∈ inits, InitAt realm p.2.1 (ofString p.1) p.2.2.1 cenv

theorem forIn_yield_append {α : Type} (g : α → M PUnit) (l₁ l₂ : List α) :
    forIn (l₁ ++ l₂) PUnit.unit (fun x _ => do g x; pure (ForInStep.yield PUnit.unit)) =
      (do forIn l₁ PUnit.unit (fun x _ => do g x; pure (ForInStep.yield PUnit.unit))
          forIn l₂ PUnit.unit (fun x _ => do g x; pure (ForInStep.yield PUnit.unit))) := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp

/-- The fields `fs` of an instance at `O`, with `ls` the locations of its object fields, which hold
them without pairs and are newer than `O`. -/
structure FieldsAt (st : State) (O : Loc) (fs : List (PropertyKey × SVal)) (ls : List Loc) : Prop where
  len : ls.length = fs.length
  holds : ∀ p ∈ fs.zip ls, p.1.2.isObj = true → p.1.2.FieldHolds st p.2 ∧ p.1.2.fieldFrozen st p.2 = [] ∧ O < p.2
  nodup : (objLocs fs ls).Nodup
  oks : ∀ p ∈ fs, p.2.Ok

/-- The instance at `O`, with the prototype `P`, whose fields `fs` hold their values. -/
structure InstFields (st : State) (O P : Loc) (fs : List (PropertyKey × SVal)) (ls : List Loc) : Prop where
  obj : st.obj? O = some (recordObject P (instProps fs ls))
  fields : FieldsAt st O fs ls

/-- The fields `inits` with initializers defined on the instance at `O`, a new object of the
construction from `s₀`: each initializer's call gives its value, which becomes the next field. -/
theorem total_initFields {realm s₀ : State} {cenv : EnvLoc} {O P : Loc} {Q : Post PUnit}
    (hw₀ : World s₀) (hx₀ : Extends realm s₀) (hO : s₀.objs.size ≤ O) (hPO : P < O) :
    ∀ (inits : List (String × Loc × Expr × SVal)) (st : State) (fs : List (PropertyKey × SVal)) (ls : List Loc),
      World st → Extends s₀ st → O < st.objs.size →
      (∀ p ∈ inits, InitAt realm p.2.1 (ofString p.1) p.2.2.1 cenv ∧ ClosedInit p.2.2.1 p.2.2.2) →
      InstFields st O P fs ls → (fs.map Prod.fst ++ (initVals inits).map Prod.fst).Nodup →
      (∀ st' ls', World st' → Extends s₀ st' → st'.host = st.host → (∀ e, e < st.envs.size → st'.env? e = st.env? e) →
        InstFields st' O P (fs ++ initVals inits) ls' → Q.ok PUnit.unit st') →
      Total (fun k => forIn (initFields inits) PUnit.unit fun field _ => do
        defineField k O field
        pure (ForInStep.yield PUnit.unit)) Q st := by
  intro inits
  induction inits with
  | nil =>
    intro st fs ls hw hx _ _ hI _ hQ
    simp only [initFields, List.map_nil, List.forIn_nil]
    exact Total.pure (hQ st ls hw hx rfl (fun _ _ => rfl) (by simpa [initVals] using hI))
  | cons ini inits ih =>
    obtain ⟨key, i, e, v⟩ := ini
    intro st fs ls hw hx hOlt hinits hI hnd hQ
    obtain ⟨⟨hi, hcl⟩, hrest⟩ := List.forall_mem_cons.1 hinits
    simp only [initFields, List.map_cons, List.forIn_cons, bind_assoc, pure_bind]
    apply Total.bind
    apply Total.of_succ
    simp only [defineField]
    apply Total.bind
    refine Total.mono (callFunction_init hw (hx₀.trans hx) hi hOlt hcl) (fun w st1 hpost => ?_) (fun _ _ h => h.elim)
    obtain ⟨hw1, hx1, hh1, hok, l, hwl, hl⟩ := hpost
    have ho1 : st1.obj? O = some (recordObject P (instProps fs ls)) := (hx1.obj O hOlt).trans hI.obj
    have hkey : PropertyKey.string (ofString key) ∉ fs.map Prod.fst := by
      intro hm
      have := (List.nodup_append.1 hnd).2.2 _ hm (.string (ofString key)) (by simp [initVals])
      exact this rfl
    have hlook : (instProps fs ls).lookup (.string (ofString key)) = none :=
      instProps_lookup_none fun q hq e => hkey (e ▸ List.mem_map_of_mem hq)
    let o2 : Obj := recordObject P (instProps fs ls ++ [(.string (ofString key), .data w)])
    have hlt1 : ∀ p ∈ fs.zip ls, p.1.2.isObj = true → p.2 < st.objs.size :=
      fun p hp hob => (hI.fields.holds p hp hob).1.lt
    have hnewlt : v.isObj = true → l < st1.objs.size := fun hob => (hl hob).1.lt
    have hOWF : ObjWF st1 O o2 := by
      refine ⟨fun q hq => by simp only [o2, recordObject, Option.some.injEq] at hq; subst hq; exact hPO, fun kp hkp => ?_, trivial⟩
      simp only [o2, recordObject, List.mem_append, List.mem_singleton] at hkp
      rcases hkp with hkp | rfl
      · exact instProps_valid (fun p hp hob => Nat.lt_of_lt_of_le (hlt1 p hp hob) hx1.objs_size) kp hkp
      · rw [hwl]; exact SVal.enc_valid hnewlt
    obtain ⟨hw2, hx2⟩ := World.setObj hw₀ (hx.trans hx1) hw1.cells hO hOWF
    have hOlt1 : O < st1.objs.size := Nat.lt_of_lt_of_le hOlt hx1.objs_size
    refine Total.of_forall (fun k => run_createDataProperty_ordinary ho1 rfl rfl rfl hlook) ?_
    show Total _ Q _
    have hneO : ∀ m, O < m → m ≠ O := fun m h e => by subst e; exact Nat.lt_irrefl _ h
    refine ih _ (fs ++ [(.string (ofString key), v)]) (ls ++ [l]) hw2 hx2 (by simpa using hOlt1) hrest ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩
      (by simpa [initVals, List.append_assoc] using hnd)
      (fun st' ls' hw' hx' hh' he' hI' => hQ st' ls' hw' hx' (by rw [hh', hh1])
        (fun e he => by rw [he' e (Nat.lt_of_lt_of_le he hx1.envs_size)]; exact hx1.env e he)
        (by simpa [initVals, List.append_assoc] using hI'))
    · rw [obj?_setObj]
      simp only [↓reduceIte, hOlt1]
      rw [instProps_append fs ls hI.fields.len, hwl]
      rfl
    · simp [hI.fields.len]
    · rw [List.zip_append (by rw [hI.fields.len])]
      intro p hp hob
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hI.fields.holds p hp hob
        obtain ⟨h1', h2'⟩ := h1.kept hx1.kept
        obtain ⟨h1'', h2''⟩ := h1'.setObj (o := o2) (hneO _ h3) (by rw [h2', h2]; exact List.not_mem_nil)
        exact ⟨h1'', h2''.trans (h2'.trans h2), h3⟩
      · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        obtain ⟨h1, h2, h3⟩ := hl hob
        have hOl : O < l := Nat.lt_of_lt_of_le hOlt h3
        obtain ⟨h1', h2'⟩ := h1.setObj (o := o2) (hneO _ hOl) (by rw [h2]; exact List.not_mem_nil)
        exact ⟨h1', h2'.trans h2, hOl⟩
    · rw [objLocs_append fs ls hI.fields.len]
      by_cases hob : v.isObj = true
      · simp only [hob, ↓reduceIte]
        refine List.nodup_append.2 ⟨hI.fields.nodup, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun m hm m' hm' => ?_⟩
        simp only [List.mem_singleton] at hm'
        subst hm'
        have := objLocs_lt hlt1 m hm
        have := (hl hob).2.2
        lomega
      · simp only [hob, Bool.false_eq_true, ↓reduceIte, List.append_nil]; exact hI.fields.nodup
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hI.fields.oks p hp
      · simp only [List.mem_singleton] at hp; subst hp; exact hok

theorem FieldsAt.frame {st st' : State} {O : Loc} {fs : List (PropertyKey × SVal)} {ls : List Loc}
    (h : FieldsAt st O fs ls) (hobj : ∀ m, m < st.objs.size → m ≠ O → st'.obj? m = st.obj? m)
    (hi : st'.intrinsics = st.intrinsics) : FieldsAt st' O fs ls := by
  refine ⟨h.len, fun p hp hob => ?_, h.nodup, h.oks⟩
  obtain ⟨h1, h2, h3⟩ := h.holds p hp hob
  have hne : p.2 ≠ O := fun e => by rw [e] at h3; exact Nat.lt_irrefl _ h3
  obtain ⟨h1', h2'⟩ := h1.frame (fun m hm => by
    rw [h2] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    exact hobj _ h1.lt hne) hi
  exact ⟨h1', h2'.trans h2, h3⟩

theorem FieldsAt.lt {st : State} {O : Loc} {fs : List (PropertyKey × SVal)} {ls : List Loc} (h : FieldsAt st O fs ls) :
    ∀ p ∈ fs.zip ls, p.1.2.isObj = true → p.2 < st.objs.size :=
  fun p hp hob => (h.holds p hp hob).1.lt

/-! ## The construction -/

/-- `new C(args)` for a base class `C` whose fields with the initializers `inits` precede the
fields with the keys `ks`, without initializers: the construction allocates the instance at
`s.objs.size`, creates the constructor's function environment record, defines the fields, and
runs the constructor's body in a frame of that record, which binds `this` to the instance, the
arguments object and the parameters. -/
theorem construct_frame_inits {s realm : State} {F P : Loc} {cenv : EnvLoc} {inits : List (String × Loc × Expr × SVal)}
    {ks : List PropertyKey} {fn : Function} {names : List String} {body : List Stmt} {args : List Value}
    {Q : Post Value} (hw : World s) (hx : Extends realm s)
    (hctor : CtorFieldsAt realm F P inits ks (.function fn) cenv) (hcl : ∀ p ∈ inits, ClosedInit p.2.2.1 p.2.2.2)
    (hfn : fn = .mk none (names.map .ident) none body .classConstructor)
    (hvar : varNames body = []) (hfun : functionDecls body = []) (hlex : lexicalNames body = [])
    (hnodup : names.Nodup) (harg : "arguments" ∉ names)
    (hks : ((initVals inits).map Prod.fst ++ ks).Nodup) (hargs : ∀ a ∈ args, a.Valid s)
    (h : ∀ σ' argsL ls, JS.Logic.Frame ⟨s, s.envs.size, cenv, ctorThis s F⟩ (bodyVars argsL names args [])
      s.envs.size σ' → σ'.host = s.host → FieldsAt σ' s.objs.size (initVals inits) ls →
      σ'.obj? s.objs.size = some (recordObject P (ctorProps (initVals inits) ls ks)) →
      Total (evalStmts · s.envs.size body) (StmtPost.ofCall (ctorPost Q s.objs.size)).post σ') :
    Total (construct · (.object F) args (.object F)) Q s := by
  obtain ⟨⟨fo, c, hfo, hk, hck, hcode, hcenv, -, hprot, po, hpo, hpk⟩, hinit⟩ := hctor
  have hinits := fun p hp => And.intro (hinit p hp) (hcl p hp)
  subst hcenv
  have hF : s.obj? F = some fo := (hx.obj F (lt_of_obj? hfo)).trans hfo
  have hP : s.obj? P = some po := (hx.obj P (lt_of_obj? hpo)).trans hpo
  have hFlt : F < s.objs.size := lt_of_obj? hF
  have hPlt : P < s.objs.size := lt_of_obj? hP
  have hcenvlt : c.env < s.envs.size := hw.closure_env hF hk
  let O : Loc := s.objs.size
  let oO : Obj := { kind := .ordinary, proto := some P }
  let R0 : EnvRec := { outer := some c.env, thisBinding := some (ctorThis s F) }
  let S1 : State := { s with objs := s.objs.push oO, envs := s.envs.push R0 }
  -- The worlds of the allocations.
  have hOWF : ObjWF { s with objs := s.objs.push oO } O oO :=
    ⟨fun p hp => by cases hp; exact hPlt, by simp [oO], trivial⟩
  have w0 := hw.pushObj hOWF
  have hR0 : EnvWF { s with objs := s.objs.push oO } s.envs.size R0 := by
    refine ⟨fun o ho => by simp only [R0, Option.some.injEq] at ho; subst ho; exact hcenvlt, fun xb hxb => by simp [R0] at hxb,
      fun b hb => ?_⟩
    simp only [R0, ctorThis, Option.some.injEq] at hb; subst hb
    refine ⟨fun v hv => ?_, fun f hf => ?_, ?_⟩
    · cases hv; simp [Value.Valid]
    · cases hf; simp only [Array.size_push]; lomega
    · simp only [Value.Valid, Array.size_push]; lomega
  have w1 : World S1 := w0.pushEnv hR0
  have x1 : Extends s S1 := (Extends.pushObj _).trans (Extends.pushEnv _)
  have hF1 : S1.obj? F = some fo := by
    simp only [S1, State.obj?, Array.getElem?_push, show F ≠ s.objs.size by lomega, ite_false]; exact hF
  apply Total.of_succ
  conv => enter [1, k]; rw [construct]
  simp only
  refine Total.bind_run (b := fo) (fun _ => run_getObj hF) ?_
  simp only [hk, hck, hcode]
  refine Total.bind_step (b := O) (s' := { s with objs := s.objs.push oO })
    (fun _ => run_ordinaryCreateFromConstructor hF hprot hP hpk) ?_
  simp only [Bool.false_eq_true, ite_false]
  refine Total.bind_step (b := s.envs.size) (s' := S1)
    (fun _ => by simp [newFunctionEnv, hck, run_allocEnv, R0, O, ctorThis, S1]) ?_
  apply Total.bind
  apply Total.of_succ
  conv => enter [1, k]; rw [initializeInstanceElements]
  refine Total.bind_run (fun _ => run_getObj hF1) ?_
  simp only [hk, hck, forIn_yield_append]
  apply Total.bind
  apply Total.bind
  refine total_initFields hw hx (Nat.le_refl _) hPlt inits S1 [] [] w1 x1 (by simp [S1]) hinits
    ⟨by simp [S1, oO, State.obj?, recordObject, instProps], ⟨rfl, by simp, by simp [objLocs], by simp⟩⟩
    (by simpa using (List.nodup_append.1 hks).1) (fun st' ls' hw' hx' hh' he' hI' => ?_)
  -- The fields without initializers.
  simp only [List.nil_append] at hI'
  apply Total.of_succ
  have hnone : ∀ x ∈ ks, (instProps (initVals inits) ls').lookup x = none := by
    intro x hx
    refine instProps_lookup_none fun q hq e => ?_
    exact (List.nodup_append.1 hks).2.2 _ (List.mem_map_of_mem hq) _ hx e
  let o2 : Obj := recordObject P (instProps (initVals inits) ls' ++ ks.map fun x => (x, .data .undefined))
  have hOWF2 : ObjWF st' O o2 := by
    refine ⟨fun q hq => by simp only [o2, recordObject, Option.some.injEq] at hq; subst hq; exact hPlt, fun kp hkp => ?_, trivial⟩
    simp only [o2, recordObject, List.mem_append, List.mem_map] at hkp
    rcases hkp with hkp | ⟨_, -, rfl⟩
    · exact instProps_valid hI'.fields.lt kp hkp
    · trivial
  obtain ⟨hw2, hx2⟩ := World.setObj hw hx' hw'.cells (Nat.le_refl _) hOWF2
  have hOlt' : O < st'.objs.size := lt_of_obj? hI'.obj
  let st2 : State := { st' with objs := st'.objs.set! O o2 }
  refine Total.of_forall (fun k => run_defineFields hI'.obj rfl rfl rfl hnone (List.nodup_append.1 hks).2.1) ?_
  show Total (fun _ => pure PUnit.unit) _ st2
  refine Total.pure ?_
  show Total (fun k => evalBody k c s.envs.size args >>= _) Q st2
  apply Total.bind
  have he2 : st2.env? s.envs.size = some R0 := by
    show st'.env? s.envs.size = _
    rw [he' _ (by simp [S1])]; simp [S1, State.env?]
  refine evalBody_at (t := st2) ⟨_, _, hck⟩ ⟨none, .classConstructor, by rw [hcode, hfn]⟩ hvar hfun hlex hnodup harg he2 rfl ?_
  -- The frame of the body.
  let X : State := { st2 with objs := st2.objs.push (argumentsObj st2.intrinsics args) }
  let R1 : EnvRec := { R0 with vars := bodyVarsOf st2.objs.size names args [] }
  have hx2' : Extends s st2 := hx2
  have hargs2 : ∀ a ∈ args, a.Valid st2 := fun a ha => (hargs a ha).mono hx2'.objs_size
  have hAWF := ObjWF.argumentsObj (s := X) (args := args) (i := st2.intrinsics) (l := st2.objs.size)
    (hw2.realm.objectPrototype.elim fun _ h => lt_of_obj? h.1)
    (by simpa [X, st2] using Nat.lt_succ_of_lt hw2.realm.arrayValues)
    (by simpa [X, st2] using Nat.lt_succ_of_lt hw2.realm.throwTypeError)
    (fun a ha => (hargs2 a ha).mono (by simp [X]))
  have wX := hw2.pushObj hAWF
  have hR1 : EnvWF X s.envs.size R1 := by
    refine ⟨fun o ho => by simp only [R1, R0, Option.some.injEq] at ho; subst ho; exact hcenvlt,
      fun xb hxb v hv => ?_, fun b hb => ?_⟩
    · simp only [R1, bodyVarsOf, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
        List.map_nil, List.append_nil] at hxb
      rcases hxb with rfl | hxb
      · cases hv; simp [Value.Valid, X]
      · rcases paramBindings_values hxb hv with h' | rfl
        · exact (hargs2 v h').mono (by simp [X])
        · trivial
    · simp only [R1, R0, ctorThis, Option.some.injEq] at hb; subst hb
      have : s.objs.size < X.objs.size := by
        have h1 : s.objs.size < st'.objs.size := hOlt'
        simp only [X, st2, Array.size_push, Array.size_set!]; omega
      refine ⟨fun v hv => ?_, fun f hf => ?_, ?_⟩
      · cases hv; exact this
      · cases hf; exact Nat.lt_trans hFlt this
      · simp only [Value.Valid]; exact Nat.lt_trans hFlt this
  have xX : Extends s X := hx2'.trans (Extends.pushObj _)
  have xσ : Extends s { X with envs := X.envs.set! s.envs.size R1 } := xX.setEnv (Nat.le_refl _) R1
  have wσ : World { X with envs := X.envs.set! s.envs.size R1 } := hw.of_extends xσ (wX.cells.setEnv hR1)
  have hFr : JS.Logic.Frame ⟨s, s.envs.size, c.env, ctorThis s F⟩ (bodyVars st2.objs.size names args [])
      s.envs.size { X with envs := X.envs.set! s.envs.size R1 } :=
    ⟨hw, wσ, xσ, Nat.le_refl _, hcenvlt,
      by simp [State.env?, X, R1, R0, Ctx.record, bodyVars, bodyVarsOf, show s.envs.size < st2.envs.size by
        have := lt_of_env? he2; exact this], .refl _⟩
  have hobjσ : ∀ m, m < st2.objs.size → ({ X with envs := X.envs.set! s.envs.size R1 } : State).obj? m = st2.obj? m := by
    intro m hm
    simp [State.obj?, X, Array.getElem?_push, Nat.ne_of_lt hm]
  have hF2 : FieldsAt st2 O (initVals inits) ls' :=
    hI'.fields.frame (fun m _ hm => by rw [obj?_setObj]; exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hm)) rfl
  refine h _ st2.objs.size ls' hFr (by rw [show st2.host = st'.host from rfl, hh'])
    (hF2.frame (fun m hm _ => hobjσ m hm) rfl) ?_
  rw [hobjσ O (by simp [st2]; exact hOlt')]
  simp [st2, o2, hOlt', ctorProps, recordObject]

/-! ## Constructor links -/

section link

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν]

/-- The steps of a constructor's model for its fields with initializers, from the `j`-th field:
each sets the next field to its initializer's value `v` and changes no variable of `scs`. -/
def InitSteps (scs : List (Scope ν)) (G : σ → List (PropertyKey × SVal)) :
    Nat → List (String × SVal) → List (σ → Option σ) → Prop
  | _, [], [] => True
  | j, (k, v) :: vs, f :: fs => (∀ s s', f s = some s' → (∀ x, Live scs x → Vars.val s' x = Vars.val s x) ∧
      Vars.rand s' = Vars.rand s ∧ G s' = (G s).set j (.string (ofString k), v)) ∧ InitSteps scs G (j + 1) vs fs
  | _, _, _ => False

theorem ctorModel_append_ok {fs gs : List (σ → Option σ)} {s s' : σ} (h : ctorModel (ρ := ρ) fs s = .ok () s') :
    ctorModel (ρ := ρ) (fs ++ gs) s = ctorModel (ρ := ρ) gs s' := by
  induction fs generalizing s with
  | nil => cases h; rfl
  | cons f fs ih =>
    simp only [ctorModel, SM.seq, SM.bind, SM.step, List.cons_append] at h ⊢
    cases hf : f s with
    | none => rw [hf] at h; cases h
    | some s1 => rw [hf] at h; exact ih h

omit [VarNames ν] in
/-- The model's steps for the fields with initializers run, unless the model is stuck, and set the
fields to their values. -/
theorem initSteps_run {scs : List (Scope ν)} {G : σ → List (PropertyKey × SVal)} {n : Nat}
    (hlen : ∀ s, (G s).length = n) :
    ∀ (vs : List (String × SVal)) (fs : List (σ → Option σ)) (j : Nat) (s : σ) (gs : List (σ → Option σ)),
      InitSteps scs G j vs fs → j + vs.length ≤ n → ctorModel (ρ := ρ) (fs ++ gs) s ≠ .stuck →
      ∃ s', ctorModel (ρ := ρ) fs s = .ok () s' ∧ (∀ x, Live scs x → Vars.val s' x = Vars.val s x) ∧
        Vars.rand s' = Vars.rand s ∧
        (G s').take (j + vs.length) = (G s).take j ++ vs.map fun p => (.string (ofString p.1), p.2) := by
  intro vs
  induction vs with
  | nil =>
    intro fs j s gs h _ _
    cases fs with
    | nil => exact ⟨s, rfl, fun _ _ => rfl, rfl, by simp⟩
    | cons _ _ => exact h.elim
  | cons p vs ih =>
    obtain ⟨k, v⟩ := p
    intro fs j s gs h hj hns
    cases fs with
    | nil => exact h.elim
    | cons f fs =>
    obtain ⟨hf, hrest⟩ := h
    cases hfs : f s with
    | none => exact absurd (by simp [ctorModel, SM.seq, SM.bind, SM.step, hfs]) hns
    | some s1 =>
    obtain ⟨hv1, hr1, hG1⟩ := hf s s1 hfs
    have hns' : ctorModel (ρ := ρ) (fs ++ gs) s1 ≠ .stuck := by
      simpa [ctorModel, SM.seq, SM.bind, SM.step, hfs] using hns
    obtain ⟨s', hm, hv, hr, hG⟩ := ih fs (j + 1) s1 gs hrest (by simp at hj; omega) hns'
    refine ⟨s', by simpa [ctorModel, SM.seq, SM.bind, SM.step, hfs] using hm, fun x hx => (hv x hx).trans (hv1 x hx),
      hr.trans hr1, ?_⟩
    have hjn : j < (G s).length := by rw [hlen]; simp at hj; omega
    simp only [List.length_cons]
    rw [show j + (vs.length + 1) = j + 1 + vs.length by omega, hG, hG1, take_set_succ _ _ _ hjn]
    simp

/-- `new C(args)` for a base class `C` whose fields with the initializers `inits`, literals or
`[]`, precede those that the constructor assigns in order from its scalar parameters: the new
instance, at `s.objs.size`, holds the fields of the receiver's final state in the model of the
body, the initializers' steps and then the assignments', which runs from the shallow state `s₀`
of the arguments. -/
theorem construct_inits {s realm : State} {F P : Loc} {cenv : EnvLoc} {fn : Function}
    {params : Scope ν} {inits : List (String × Loc × Expr × SVal)} {isteps : List (σ → Option σ)}
    {rest : List (String × Expr × (σ → Option σ))}
    (hw : World s) (hrw : World realm) (hx : Extends realm s)
    (hctor : CtorFieldsAt realm F P inits (rest.map fun p => .string (ofString p.1)) (.function fn) cenv)
    (hcl : ∀ p ∈ inits, ClosedInit p.2.2.1 p.2.2.2)
    (hfn : fn = .mk none (params.map fun sl => .ident (VarNames.name sl.var)) none
      (fieldAssigns (rest.map fun p => (p.1, p.2.1))) .classConstructor)
    {ks : List String} (hks : inits.map Prod.fst ++ rest.map Prod.fst = ks)
    (hnd : (ks.map fun k => PropertyKey.string (ofString k)).Nodup)
    (hp : ∀ sl ∈ params, sl.init = true ∧ sl.mutable = true)
    (hnames : ("arguments" :: "this" :: names [params]).Nodup)
    (L : ν → Loc) (s₀ : σ) (hsc : ∀ (s : σ) x, Live [params] x → (Vars.val s x).isObj = false)
    (hoks : ∀ sl ∈ params, (Vars.val s₀ sl.var).Ok) (hrandc : ∀ s : σ, Vars.rand s = none)
    (G : σ → List (PropertyKey × SVal))
    (hkeys : ∀ s, (G s).map Prod.fst = ks.map fun k => .string (ofString k))
    (histeps : InitSteps [params] G 0 (inits.map fun p => (p.1, p.2.2.2)) isteps)
    (hsteps : ∀ argsL, CtorSteps (ctorCtx s realm F cenv argsL) [params] G inits.length rest)
    (hns : ctorModel (ρ := ρ) (isteps ++ rest.map fun p => p.2.2) s₀ ≠ .stuck) :
    Total (construct · (.object F) (params.map fun sl => (Vars.val s₀ sl.var).enc (L sl.var)) (.object F))
      ⟨fun v st' => ∃ s', ctorModel (ρ := ρ) (isteps ++ rest.map fun p => p.2.2) s₀ = .ok () s' ∧ v = .object s.objs.size ∧
        InstAt st' realm s.objs.size P (G s') ∧ (∀ m ∈ (SVal.inst (G s')).fieldLocs st' s.objs.size, s.objs.size ≤ m) ∧
        (SVal.inst (G s')).frozen st' s.objs.size = [] ∧ World st' ∧ Extends s st' ∧ st'.host = s.host,
        fun _ _ => False⟩ s := by
  subst hks
  let ks := inits.map Prod.fst ++ rest.map Prod.fst
  let n := inits.length
  have hlenG : ∀ s, (G s).length = ks.length := fun s => by simpa [ks] using congrArg List.length (hkeys s)
  obtain ⟨hvar, hfun, hlex⟩ := fieldAssigns_decls (rest.map fun p => (p.1, p.2.1))
  have hPlt : P < s.objs.size := by
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, po, hpo, -⟩, -⟩ := hctor
    exact Nat.lt_of_lt_of_le (lt_of_obj? hpo) hx.objs_size
  -- The initializers' steps of the model.
  obtain ⟨s₁, hm₁, hv₁, hr₁, hG₁⟩ := initSteps_run (ρ := ρ) hlenG _ isteps 0 s₀ _ histeps
    (by simp [ks]) hns
  have hG₁' : (G s₁).take n = initVals inits := by simpa [initVals, n, Function.comp_def] using hG₁
  have hmodel := ctorModel_append_ok (ρ := ρ) (gs := rest.map fun p => p.2.2) hm₁
  have hns₁ : ctorModel (ρ := ρ) (rest.map fun p => p.2.2) s₁ ≠ .stuck := by rw [← hmodel]; exact hns
  have hlive : ∀ x, Live [params] x → ∃ sl ∈ params, sl.var = x := by
    rintro x ⟨sl, hsl, rfl, -⟩
    exact ⟨sl, by simpa using hsl, rfl⟩
  have hval₁ : ∀ sl ∈ params, Vars.val s₁ sl.var = Vars.val s₀ sl.var := fun sl hsl =>
    hv₁ sl.var ⟨sl, by simpa using hsl, rfl, (hp sl hsl).1⟩
  have hsc0 : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = false := fun sl hsl =>
    hsc s₀ sl.var ⟨sl, by simpa using hsl, rfl, (hp sl hsl).1⟩
  have hkeysnd : ((initVals inits).map Prod.fst ++ rest.map fun p => PropertyKey.string (ofString p.1)).Nodup := by
    simpa [initVals, List.map_append, List.map_map, Function.comp_def] using hnd
  refine construct_frame_inits (names := params.map fun sl => VarNames.name sl.var) hw hx hctor hcl
    (by rw [hfn]; simp [List.map_map, Function.comp_def]) hvar hfun hlex
    (by
      have := (List.nodup_cons.1 (List.nodup_cons.1 hnames).2).2
      simpa [names, List.map_map, Function.comp_def] using this)
    (by
      have := (List.nodup_cons.1 hnames).1
      simp only [names, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons, not_or] at this
      simpa [List.map_map, Function.comp_def] using this.2)
    hkeysnd
    (fun a ha => by
      obtain ⟨sl, hsl, rfl⟩ := List.mem_map.1 ha
      have h0 := hsc0 sl hsl
      cases hv : Vars.val s₀ sl.var <;> rw [hv] at h0 <;> simp_all [SVal.isObj, SVal.enc, Value.Valid])
    (fun σ' argsL ls hF hσh hFA hO => ?_)
  let Δ : Fn ν := ctorCtx s realm F cenv argsL
  have hbind : params.map (bindingOf L s₁) = params.map (bindingOf L s₀) :=
    List.map_congr_left fun sl hsl => by simp [bindingOf, hval₁ sl hsl]
  have hrec : σ'.env? Δ.fenv = some (Δ.record ([params].flatten.map (bindingOf L s₁))) := by
    have := hF.record
    simp only [Ctx.record, bodyVars, paramBindings_map params hp, List.map_nil, List.append_nil] at this
    show σ'.env? s.envs.size = _
    rw [this]
    simp [Δ, ctorCtx, Fn.record, Fn.pre, hbind]
  have hr : RepL Δ L [Δ.fenv] [params] s₁ σ' := by
    refine ⟨hrw, hF.world, hx.trans hF.ext, KeepsBut.of_extends hF.ext, hx, Nat.le_refl _, hF.menv,
      .fn (by simpa using hrec), hnames, ?_, ?_, ?_, fun p hp => (by cases hp), fun p hp => (by cases hp), ?_, ?_, ?_, ?_, ?_,
      by unfold HostRep; rw [hrandc]; exact hσh⟩
    · intro x hx'; obtain ⟨sl, hsl, rfl⟩ := hlive x hx'; rw [hval₁ sl hsl]; exact hoks sl hsl
    · intro x hx' ho; rw [hsc s₁ x hx'] at ho; cases ho
    · intro x y hx' _ ho; rw [hsc s₁ x hx'] at ho; cases ho
    · intro x hx'
      rw [SVal.inner_scalar (hsc s₁ x hx')]
      exact ⟨fun m hm => (by cases hm), fun _ => by simp⟩
    · intro r hr; cases hr
    · rintro x (hx' | hx') m hm
      · rw [SVal.fieldLocs_nil (hsc s₁ x hx')] at hm; cases hm
      · cases hx'
    · intro p hp; cases hp
    · rintro x (hx' | hx') m hm
      · rcases hm with ⟨hm, -⟩ | hm
        · cases hm
        · rw [SVal.frozen_of_not_obj (hsc s₁ x hx')] at hm; cases hm
      · cases hx'
  have hOlt : s.objs.size < σ'.objs.size := lt_of_obj? hO
  have hdrop : (ks.drop n).map (fun k => PropertyKey.string (ofString k)) = rest.map fun p => PropertyKey.string (ofString p.1) := by
    simp [ks, n, List.drop_left', List.map_map, Function.comp_def]
  have hlsn : ls.length = n := by rw [hFA.len]; simp [initVals, n]
  refine ctor_run (Δ := Δ) (ks := ks) hkeys hnd hsc rfl rfl rfl rfl (Nat.le_refl _) hPlt rest n s₁ σ' ls
    (by simp [ks, n, List.drop_left']) (hsteps argsL) hr (by rw [hG₁', hdrop]; exact hO) hlsn
    (by rw [hlenG]; simp [ks, n]) (by rw [hG₁']; exact hFA.holds) (by rw [hG₁']; exact hFA.nodup)
    (by rw [hG₁']; exact hFA.oks) hOlt hns₁
    (fun s' st' ls' hm hr' ho' hl' hfh' hnd' hok' => ⟨s', by rw [hmodel]; exact hm, rfl, ?_, ?_, ?_, hr'.world,
      hr'.keeps.toExtends, by have := hr'.host; unfold HostRep at this; rw [hrandc] at this; exact this⟩)
  rotate_left
  · intro m hm
    simp only [SVal.fieldLocs, ho', recordObject, propLocs_instProps] at hm
    simp only [objLocs, List.mem_map, List.mem_filter] at hm
    obtain ⟨q, ⟨hq, hob⟩, rfl⟩ := hm
    exact Nat.le_of_lt (hfh' q hq hob).2.2
  · rw [SVal.frozen_inst ho', List.flatMap_eq_nil_iff]
    intro q hq
    cases hob : q.1.2.isObj
    · exact SVal.fieldFrozen_scalar hob
    · exact (hfh' q hq hob).2.1
  have hfnd : ((G s').map Prod.fst).Nodup := by rw [hkeys]; exact hnd
  refine ⟨⟨P, ls', hl', ho', fun p hp hob => ⟨(hfh' p hp hob).1, fun e => ?_⟩, hnd', hfnd⟩, ?_, ?_,
    hx.objs_size, ?_, ?_⟩
  · have := (hfh' p hp hob).2.2; rw [e] at this; exact Nat.lt_irrefl _ this
  · intro p hp k hk
    have := hok' p hp
    rw [hk] at this
    exact this
  · simp [protoOf, ho', recordObject]
  · intro m hm
    simp only [SVal.fieldLocs, ho', recordObject, propLocs_instProps] at hm
    simp only [objLocs, List.mem_map, List.mem_filter] at hm
    obtain ⟨q, ⟨hq, hob⟩, rfl⟩ := hm
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt hx.objs_size (hfh' q hq hob).2.2)
  · intro m hm
    rw [SVal.frozen_inst ho', List.mem_flatMap] at hm
    obtain ⟨q, hq, hm⟩ := hm
    cases hob : q.1.2.isObj
    · rw [SVal.fieldFrozen_scalar hob] at hm; cases hm
    · rw [(hfh' q hq hob).2.1] at hm; cases hm

omit [VarNames ν] in
/-- `new C()` for a base class `C` without a constructor whose fields all have initializers,
literals or `[]`: the new instance, at `s.objs.size`, holds the fields of the receiver's final
state in the model of the initializers' steps from `s₀`. -/
theorem construct_default {s realm : State} {F P : Loc} {cenv : EnvLoc} {inits : List (String × Loc × Expr × SVal)}
    {isteps : List (σ → Option σ)} {args : List Value}
    (hw : World s) (hx : Extends realm s) (hctor : CtorFieldsAt realm F P inits [] .defaultConstructor cenv)
    (hcl : ∀ p ∈ inits, ClosedInit p.2.2.1 p.2.2.2)
    {ks : List String} (hks : inits.map Prod.fst = ks) (hnd : (ks.map fun k => PropertyKey.string (ofString k)).Nodup)
    (s₀ : σ) (G : σ → List (PropertyKey × SVal)) (hkeys : ∀ s, (G s).map Prod.fst = ks.map fun k => .string (ofString k))
    (histeps : InitSteps [] G 0 (inits.map fun p => (p.1, p.2.2.2)) isteps)
    (hns : ctorModel (ρ := ρ) isteps s₀ ≠ .stuck) :
    Total (construct · (.object F) args (.object F))
      ⟨fun v st' => ∃ s', ctorModel (ρ := ρ) isteps s₀ = .ok () s' ∧ v = .object s.objs.size ∧
        InstAt st' realm s.objs.size P (G s') ∧ (∀ m ∈ (SVal.inst (G s')).fieldLocs st' s.objs.size, s.objs.size ≤ m) ∧
        (SVal.inst (G s')).frozen st' s.objs.size = [] ∧ World st' ∧ Extends s st' ∧ st'.host = s.host,
        fun _ _ => False⟩ s := by
  subst hks
  have hnd : (inits.map fun p => PropertyKey.string (ofString p.1)).Nodup := by simpa [Function.comp_def] using hnd
  have hlenG : ∀ s, (G s).length = inits.length := fun s => by simpa using congrArg List.length (hkeys s)
  obtain ⟨s', hm, -, -, hG⟩ := initSteps_run (ρ := ρ) hlenG _ isteps 0 s₀ [] histeps (by simp)
    (by simpa using hns)
  have hG' : G s' = initVals inits := by
    have := hG; rw [List.take_of_length_le (by simp [hlenG])] at this
    simpa [initVals, Function.comp_def] using this
  obtain ⟨⟨fo, c, hfo, hk, hck, hcode, hcenv, -, hprot, po, hpo, hpk⟩, hinit⟩ := hctor
  have hinits := fun p hp => And.intro (hinit p hp) (hcl p hp)
  subst hcenv
  have hF : s.obj? F = some fo := (hx.obj F (lt_of_obj? hfo)).trans hfo
  have hP : s.obj? P = some po := (hx.obj P (lt_of_obj? hpo)).trans hpo
  have hPlt : P < s.objs.size := lt_of_obj? hP
  let O : Loc := s.objs.size
  let oO : Obj := { kind := .ordinary, proto := some P }
  let S1 : State := { s with objs := s.objs.push oO }
  have hOWF : ObjWF S1 O oO := ⟨fun p hp => by cases hp; exact hPlt, by simp [oO], trivial⟩
  have w1 : World S1 := hw.pushObj hOWF
  have hF1 : S1.obj? F = some fo := by
    simp only [S1, State.obj?, Array.getElem?_push, show F ≠ s.objs.size by have := lt_of_obj? hF; lomega, ite_false]
    exact hF
  apply Total.of_succ
  conv => enter [1, k]; rw [construct]
  simp only
  refine Total.bind_run (b := fo) (fun _ => run_getObj hF) ?_
  simp only [hk, hck, hcode]
  refine Total.bind_step (b := O) (s' := S1) (fun _ => run_ordinaryCreateFromConstructor hF hprot hP hpk) ?_
  simp only [↓reduceIte]
  apply Total.bind
  apply Total.of_succ
  conv => enter [1, k]; rw [initializeInstanceElements]
  refine Total.bind_run (fun _ => run_getObj hF1) ?_
  simp only [hk, hck, plainFields, List.map_nil, List.append_nil]
  apply Total.bind
  refine total_initFields hw hx (Nat.le_refl _) hPlt inits S1 [] [] w1 (Extends.pushObj _) (by simp [S1]) hinits
    ⟨by simp [S1, oO, State.obj?, recordObject, instProps], ⟨rfl, by simp, by simp [objLocs], by simp⟩⟩
    (by simpa [initVals, Function.comp_def] using hnd) (fun st' ls' hw' hx' hh' _ hI' => ?_)
  simp only [List.nil_append] at hI'
  refine Total.pure (Total.pure ⟨s', hm, rfl, ?_, ?_, ?_, hw', hx', hh'⟩)
  all_goals rw [hG']
  · refine ⟨⟨P, ls', hI'.fields.len, hI'.obj, fun p hp hob => ⟨(hI'.fields.holds p hp hob).1, fun e => ?_⟩, hI'.fields.nodup,
      by simpa [initVals, Function.comp_def] using hnd⟩, ?_, by simp [protoOf, hI'.obj, recordObject], hx.objs_size, ?_, ?_⟩
    · have := (hI'.fields.holds p hp hob).2.2; rw [e] at this; exact Nat.lt_irrefl _ this
    · intro p hp k hk
      have := hI'.fields.oks p hp
      rw [hk] at this
      exact this
    · intro m hm
      simp only [SVal.fieldLocs, hI'.obj, recordObject, propLocs_instProps] at hm
      simp only [objLocs, List.mem_map, List.mem_filter] at hm
      obtain ⟨q, ⟨hq, hob⟩, rfl⟩ := hm
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt hx.objs_size (hI'.fields.holds q hq hob).2.2)
    · intro m hm
      rw [SVal.frozen_inst hI'.obj, List.mem_flatMap] at hm
      obtain ⟨q, hq, hm⟩ := hm
      cases hob : q.1.2.isObj
      · rw [SVal.fieldFrozen_scalar hob] at hm; cases hm
      · rw [(hI'.fields.holds q hq hob).2.1] at hm; cases hm
  · intro m hm
    simp only [SVal.fieldLocs, hI'.obj, recordObject, propLocs_instProps] at hm
    simp only [objLocs, List.mem_map, List.mem_filter] at hm
    obtain ⟨q, ⟨hq, hob⟩, rfl⟩ := hm
    exact Nat.le_of_lt (hI'.fields.holds q hq hob).2.2
  · rw [SVal.frozen_inst hI'.obj, List.flatMap_eq_nil_iff]
    intro q hq
    cases hob : q.1.2.isObj
    · exact SVal.fieldFrozen_scalar hob
    · exact (hI'.fields.holds q hq hob).2.1

end link

end JS.Shallow
