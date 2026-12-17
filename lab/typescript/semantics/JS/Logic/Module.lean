import JS.Logic.Frame

/-!
# Modules

Module evaluation for a module whose body consists of declarations of ordinary functions:
the module environment record binds each name to a new closure of its declaration over that
record, and the state stays a world.
-/

namespace JS.Logic

open JSString (ofString)

section closures

variable {s : State}

/-- OrdinaryDefineOwnProperty of a new data property on an extensible object. -/
theorem run_defineInProps_new {l : Loc} {o : Obj} {k : PropertyKey} {v : Value} {w e c : Bool}
    (habs : o.props.lookup k = none) (hext : o.extensible = true) :
    run (defineInProps l o k
        { value := some v, writable := some w, enumerable := some e, configurable := some c }) s =
      (.ok true, { s with objs := s.objs.set! l { o with props := o.props ++ [(k, .data v w e c)] } }) := by
  simp [defineInProps, habs, validateAndApply, hext, Descriptor.isAccessor, setObj, run_map]

/-- The function object and prototype object `makeClosure` creates for a normal function. -/
def closureObj (f : Function) (env : EnvLoc) (name : JSString) (fp : Loc) (protoL : Loc) : Obj :=
  { kind := .closure { code := .function f, env, kind := .normal, homeObject := none },
    props := [(.string lengthKey, .data (.number (.ofNat (expectedArgumentCount (match f with
        | .mk _ ps _ _ _ => ps)))) false false),
      (.string (ofString "name"), .data (.string name) false false),
      (.string (ofString "prototype"), .data (.object protoL) true false false)],
    proto := some fp }

def prototypeObj (op : Loc) (closureL : Loc) : Obj :=
  { kind := .ordinary, props := [(.string (ofString "constructor"), .data (.object closureL) true false true)],
    proto := some op }

theorem run_makeClosure_normal {name : Option String} {ps : List Pattern} {r : Option Pattern}
    {b : List Stmt} {env : EnvLoc} {nm : JSString} :
    run (makeClosure (.mk name ps r b .normal) env nm) s =
      (.ok (.object s.objs.size),
        { s with objs := (s.objs.push (closureObj (.mk name ps r b .normal) env nm
                                          s.intrinsics.functionPrototype (s.objs.size + 1))).push
                           (prototypeObj s.intrinsics.objectPrototype s.objs.size) }) := by
  have hpush2 : ∀ (a : Array Obj) (x y x' y' : Obj),
      (((a.push x).push y).setIfInBounds (a.size + 1) y').setIfInBounds a.size x' = (a.push x').push y' := by
    intro a x y x' y'
    apply Array.ext_getElem?
    intro j
    simp only [Array.getElem?_setIfInBounds, Array.getElem?_push, Array.size_setIfInBounds,
      Array.size_push]
    by_cases h1 : j = a.size
    · subst h1; simp [show a.size < a.size + 1 + 1 by omega]
    · by_cases h2 : j = a.size + 1
      · subst h2; simp
      · simp [Ne.symm h1, Ne.symm h2, h1, h2]
  have h1 : (PropertyKey.string (ofString "prototype") == PropertyKey.string lengthKey) = false := by decide
  have h2 : (PropertyKey.string (ofString "prototype") == PropertyKey.string (ofString "name")) = false := by
    decide
  simp only [makeClosure, run_bind, functionPrototypeOf, intrinsics, run_get, run_pure,
    ordinaryFunctionCreate, run_allocObj, makeOrdinaryConstructor, allocOrdinary,
    ordinaryObjectCreate, Array.size_push, ite_true]
  rw [run_getObj (o := { kind := .ordinary, proto := some s.intrinsics.objectPrototype })
    (by simp [State.obj?, Array.getElem_push])]
  simp only []
  rw [run_defineInProps_new (by simp) rfl]
  simp only []
  rw [run_getObj
    (o := { kind := .closure { code := .function (.mk name ps r b .normal), env := env, kind := .normal,
                               homeObject := none },
            props := [(.string lengthKey, .data (.number (.ofNat (expectedArgumentCount ps))) false false),
                      (.string (ofString "name"), .data (.string nm) false false)],
            proto := some s.intrinsics.functionPrototype })
    (by simp [State.obj?, Array.getElem?_push, Array.set!_eq_setIfInBounds])]
  simp only []
  rw [run_defineInProps_new (by simp [List.lookup, h1, h2]) rfl]
  simp only [Array.set!_eq_setIfInBounds, hpush2]
  rfl

theorem CellsWF.pushObj₂ {s : State} (h : CellsWF s) {o₁ o₂ : Obj}
    (h₁ : ObjWF { s with objs := (s.objs.push o₁).push o₂ } s.objs.size o₁)
    (h₂ : ObjWF { s with objs := (s.objs.push o₁).push o₂ } (s.objs.size + 1) o₂) :
    CellsWF { s with objs := (s.objs.push o₁).push o₂ } := by
  constructor
  · intro l o hl
    simp only [State.obj?, Array.getElem?_push, Array.size_push] at hl
    split at hl
    · cases hl; subst_vars; exact h₂
    · split at hl
      · cases hl; subst_vars; exact h₁
      · exact ObjWF.mono (s := s) (by simp only [Array.size_push]; omega) (Nat.le_refl _) (h.objs l o hl)
  · intro e r he
    exact EnvWF.mono (s := s) (by simp only [Array.size_push]; omega) (h.envs e r he)

end closures

/-! ## Function declarations of a module -/

/-- The bindings of a module environment record to the closures of its function declarations,
created two objects apart from `base`. -/
def functionBindings (base : Nat) : List (String × Function) → List (String × Binding)
  | [] => []
  | (x, _) :: rest => (x, ⟨some (.object base), true⟩) :: functionBindings (base + 2) rest

theorem functionBindings_append (base : Nat) (done : List (String × Function)) (x : String)
    (f : Function) : functionBindings base (done ++ [(x, f)]) =
      functionBindings base done ++ [(x, ⟨some (.object (base + 2 * done.length)), true⟩)] := by
  induction done generalizing base with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y, g⟩ := p
    simp only [List.cons_append, functionBindings, ih, List.length_cons]
    rw [show base + 2 + 2 * ps.length = base + 2 * (ps.length + 1) by omega]

theorem functionBindings_keys (base : Nat) (fs : List (String × Function)) :
    (functionBindings base fs).map Prod.fst = fs.map Prod.fst := by
  induction fs generalizing base with
  | nil => rfl
  | cons p ps ih => obtain ⟨y, g⟩ := p; simp [functionBindings, ih]

theorem functionBindings_lookup (base : Nat) (fs : List (String × Function))
    (hnd : (fs.map Prod.fst).Nodup) (i : Nat) (hi : i < fs.length) :
    (functionBindings base fs).lookup fs[i].1 = some ⟨some (.object (base + 2 * i)), true⟩ := by
  induction fs generalizing base i with
  | nil => simp at hi
  | cons p ps ih =>
    obtain ⟨y, g⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero => simp [functionBindings]
    | succ i =>
      have hi' : i < ps.length := by simpa using hi
      have hne : (ps[i].1 == y) = false := by
        have : ps[i].1 ∈ ps.map Prod.fst := List.mem_map_of_mem (List.getElem_mem _)
        simp only [beq_eq_false_iff_ne]; intro h; exact hnd.1 (h ▸ this)
      simp only [List.getElem_cons_succ, functionBindings, List.lookup_cons, hne]
      rw [ih (base + 2) hnd.2 i hi', show base + 2 + 2 * i = base + 2 * (i + 1) by omega]

/-- What holds after the closures of the declarations `done` are bound in the module environment
record `menv`, allocated after the world `s₀` with the contents `R₀`. -/
structure ModuleInv (s₀ : State) (R₀ : EnvRec) (done : List (String × Function)) (σ : State) : Prop where
  world : World σ
  ext : Extends s₀ σ
  env : σ.env? s₀.envs.size = some { R₀ with vars := functionBindings s₀.objs.size done }
  objs : σ.objs.size = s₀.objs.size + 2 * done.length
  closures : ∀ i (h : i < done.length), ClosureAt σ (s₀.objs.size + 2 * i) done[i].2 s₀.envs.size
  modules : σ.modules = s₀.modules

/-- A function of kind `normal`. -/
def IsNormalFunction (f : Function) : Prop := ∃ n ps r b, f = .mk n ps r b .normal

theorem moduleInv_step {s₀ : State} {R₀ : EnvRec} {done : List (String × Function)} {σ : State}
    (hw₀ : World s₀) (hinv : ModuleInv s₀ R₀ done σ) {x : String} {f : Function}
    (hx : x ∉ done.map Prod.fst) (hf : IsNormalFunction f) :
    ∃ σ', run (do
        declare s₀.envs.size (x, f).fst true none
        let v ← makeClosure (x, f).snd s₀.envs.size (ofString (x, f).fst)
        initializeBinding s₀.envs.size (x, f).fst v
        pure (ForInStep.yield PUnit.unit)) σ = (.ok (.yield ⟨⟩), σ') ∧
      ModuleInv s₀ R₀ (done ++ [(x, f)]) σ' := by
  obtain ⟨n, ps, r, b, rfl⟩ := hf
  have hmenv : s₀.envs.size < σ.envs.size := lt_of_env? hinv.env
  have hlook : (functionBindings s₀.objs.size done).lookup x = none :=
    lookup_none_of_not_mem (by rw [functionBindings_keys]; exact hx)
  let Rd : EnvRec := { R₀ with vars := functionBindings s₀.objs.size done }
  let R1 : EnvRec := { Rd with vars := Rd.vars ++ [(x, ⟨none, true⟩)] }
  let σ1 : State := { σ with envs := σ.envs.set! s₀.envs.size R1 }
  let C := closureObj (.mk n ps r b .normal) s₀.envs.size (ofString x) σ1.intrinsics.functionPrototype (σ1.objs.size + 1)
  let P := prototypeObj σ1.intrinsics.objectPrototype σ1.objs.size
  let σ2 : State := { σ1 with objs := (σ1.objs.push C).push P }
  have h1 : run (declare s₀.envs.size x true none) σ = (.ok ⟨⟩, σ1) := run_declare hinv.env hlook
  have h2 : run (makeClosure (.mk n ps r b .normal) s₀.envs.size (ofString x)) σ1 = (.ok (.object σ1.objs.size), σ2) :=
    run_makeClosure_normal
  have hσ2env : σ2.env? s₀.envs.size = some R1 := by
    simp [σ2, σ1, State.env?, Array.set!_eq_setIfInBounds, hmenv]
  have hR1x : R1.vars.lookup x = some ⟨none, true⟩ := by
    simp only [R1, Rd]; rw [lookup_append_none hlook]; simp
  have h3 := run_initializeBinding (v := .object σ1.objs.size) hσ2env hR1x
  refine ⟨writeBinding σ2 s₀.envs.size R1 x ⟨some (.object σ1.objs.size), true⟩, ?_, ?_⟩
  · simp only [run_bind, h1, h2, h3, run_pure]
  have hobjs : σ1.objs.size = s₀.objs.size + 2 * done.length := hinv.objs
  have hσ3env : (writeBinding σ2 s₀.envs.size R1 x ⟨some (.object σ1.objs.size), true⟩).env? s₀.envs.size =
      some { R₀ with vars := functionBindings s₀.objs.size (done ++ [(x, .mk n ps r b .normal)]) } := by
    rw [writeBinding_env?]
    have : s₀.envs.size < σ2.envs.size := by simp [σ2, σ1, hmenv]
    simp only [this, ↓reduceIte, functionBindings_append, R1, Rd]
    rw [show updateVars (functionBindings s₀.objs.size done ++ [(x, ⟨none, true⟩)]) x
        ⟨some (.object σ1.objs.size), true⟩ =
        functionBindings s₀.objs.size done ++ [(x, ⟨some (.object σ1.objs.size), true⟩)] from
      updateVars_mid (by rw [functionBindings_keys]; exact hx) (by simp)]
    rw [hobjs]
  have hRd := hinv.world.cells.envs _ _ hinv.env
  have hx1 : Extends s₀ σ1 := hinv.ext.setEnv (Nat.le_refl _) R1
  have hR1wf : EnvWF σ s₀.envs.size R1 := by
    refine ⟨hRd.outer, fun xb hxb v hv => ?_, hRd.this⟩
    simp only [R1, List.mem_append, List.mem_singleton] at hxb
    rcases hxb with h | rfl
    · exact hRd.vars xb h v hv
    · cases hv
  have hc1 : CellsWF σ1 := hinv.world.cells.setEnv hR1wf
  have hw1 : World σ1 := hw₀.of_extends hx1 hc1
  have hfp := hw1.realm.functionPrototype
  obtain ⟨oo, hoo, _⟩ := hw1.realm.objectPrototype
  have hop := lt_of_obj? hoo
  have hx2 : Extends s₀ σ2 := hx1.trans ((Extends.pushObj C).trans (Extends.pushObj P))
  have hc2 : CellsWF σ2 := hw1.cells.pushObj₂
    ⟨fun p hp => by cases hp; exact hfp, fun kp hkp => by
      simp only [C, closureObj, List.mem_cons, List.mem_nil_iff, or_false] at hkp
      rcases hkp with rfl | rfl | rfl <;> simp [Property.Valid, Value.Valid] <;> omega,
     by simp [KindWF, ClosureWF, C, closureObj, σ1, hmenv]⟩
    ⟨fun p hp => by cases hp; exact Nat.lt_succ_of_lt hop, fun kp hkp => by
      simp only [P, prototypeObj, List.mem_cons, List.mem_nil_iff, or_false] at hkp
      subst hkp; show σ1.objs.size < ((σ1.objs.push C).push P).size; rw [Array.size_push, Array.size_push]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _), trivial⟩
  have hw2 : World σ2 := hw₀.of_extends hx2 hc2
  obtain ⟨hw3, hx3⟩ := World.write hw₀ hx2 hc2 (Nat.le_refl _) hσ2env
    (b := ⟨some (.object σ1.objs.size), true⟩) (x := x) (fun v hv => by
      cases hv; show σ1.objs.size < ((σ1.objs.push C).push P).size; rw [Array.size_push, Array.size_push]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _))
  refine ⟨hw3, hx3, hσ3env, ?_, ?_, hinv.modules⟩
  · simp [σ2, hobjs]; omega
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hi' : i < done.length
    · obtain ⟨o, c, ho, hk, hc, he, hkd⟩ := hinv.closures i hi'
      have hlt := lt_of_obj? ho
      refine ⟨o, c, ?_, hk, by simpa [List.getElem_append_left hi'] using hc, he, hkd⟩
      simp only [σ2, σ1, State.obj?]
      simp only [State.obj?] at ho
      have h1 : ¬ (s₀.objs.size + 2 * i = σ.objs.size + 1) := by rw [hinv.objs]; omega
      have h2 : ¬ (s₀.objs.size + 2 * i = σ.objs.size) := by rw [hinv.objs]; omega
      show ((σ.objs.push C).push P)[s₀.objs.size + 2 * i]? = some o
      rw [Array.getElem?_push, Array.size_push, ite_eq_right h1, Array.getElem?_push, ite_eq_right h2]
      exact ho
    · have hieq : i = done.length := by omega
      subst hieq
      refine ⟨C, _, ?_, rfl, by simp, rfl, rfl⟩
      simp only [σ2, σ1, State.obj?]
      show ((σ.objs.push C).push P)[s₀.objs.size + 2 * done.length]? = some C
      rw [← hobjs]
      show ((σ.objs.push C).push P)[σ.objs.size]? = some C
      rw [Array.getElem?_push, Array.size_push, ite_eq_right (by omega), Array.getElem?_push, ite_eq_left rfl]


theorem moduleInv_loop {s₀ : State} {R₀ : EnvRec} (hw₀ : World s₀) :
    ∀ (rest done : List (String × Function)) (σ : State), ModuleInv s₀ R₀ done σ →
      ((done ++ rest).map Prod.fst).Nodup → (∀ p ∈ rest, IsNormalFunction p.2) →
      ∃ σ', run (forIn rest PUnit.unit fun p _ => do
          declare s₀.envs.size p.fst true none
          let v ← makeClosure p.snd s₀.envs.size (ofString p.fst)
          initializeBinding s₀.envs.size p.fst v
          pure (ForInStep.yield PUnit.unit)) σ = (.ok ⟨⟩, σ') ∧ ModuleInv s₀ R₀ (done ++ rest) σ' := by
  intro rest
  induction rest with
  | nil => intro done σ h _ _; exact ⟨σ, rfl, by simpa using h⟩
  | cons p rest ih =>
    intro done σ h hnd hn
    obtain ⟨x, f⟩ := p
    have hx : x ∉ done.map Prod.fst := by
      intro hm
      simp only [List.map_append, List.map_cons] at hnd
      exact (List.nodup_append.1 hnd).2.2 x hm x (by simp) rfl
    obtain ⟨σ1, h1, hinv1⟩ := moduleInv_step hw₀ h hx (hn (x, f) (by simp))
    obtain ⟨σ2, h2, hinv2⟩ := ih (done ++ [(x, f)]) σ1 hinv1 (by simpa using hnd)
      (fun q hq => hn q (by simp [hq]))
    refine ⟨σ2, ?_, by simpa using hinv2⟩
    rw [List.forIn_cons, run_bind, h1]
    exact h2

theorem varNames_funDecls (fs : List (String × Function)) :
    varNames (fs.map fun p => .funDecl p.1 p.2) = [] := by
  induction fs with
  | nil => rfl
  | cons p ps ih => simp [varNames, varNames.stmt, ih]

theorem lexicalNames_funDecls (fs : List (String × Function)) :
    lexicalNames (fs.map fun p => .funDecl p.1 p.2) = [] := by
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, lexicalNames, List.flatMap_cons] at ih ⊢
    rw [ih]; rfl

theorem functionDecls_funDecls (fs : List (String × Function)) :
    functionDecls (fs.map fun p => .funDecl p.1 p.2) = fs := by
  induction fs with
  | nil => rfl
  | cons p ps ih => simp_all [functionDecls]

theorem evalStmts_funDecls {σ : State} {env : EnvLoc} (fs : List (String × Function)) :
    Total (evalStmts · env (fs.map fun p => .funDecl p.1 p.2))
      ⟨fun c s' => c = .normal ∧ s' = σ, fun _ _ => False⟩ σ := by
  induction fs with
  | nil => exact Total.of_succ (Total.of_forall (c := fun k => evalStmts (k + 1) env []) (fun _ => rfl) ⟨rfl, rfl⟩)
  | cons p ps ih =>
    apply Total.of_succ
    apply Total.bind
    refine Total.of_succ (Total.of_succ (Total.of_forall
      (c := fun k => evalLabeled (k + 1) env [] (.funDecl p.1 p.2)) (fun _ => rfl) ?_))
    exact ih

theorem listSuspends_funDecls (fs : List (String × Function)) :
    Stmt.listSuspends (fs.map fun p => .funDecl p.1 p.2) = false := by
  induction fs with
  | nil => rfl
  | cons p ps ih => simp [Stmt.listSuspends, Stmt.suspends, ih]

/-- The module environment record with the given bindings. -/
def moduleEnvRec (global : EnvLoc) (vars : List (String × Binding)) : EnvRec :=
  { vars, outer := some global,
    thisBinding := some { value := some .undefined, functionObject := none, newTarget := .undefined } }

/-! ## Programs -/

/-- A promise of %Promise.prototype% in the given state. -/
def promiseObj (i : Intrinsics) (state : PromiseState) : Obj :=
  { kind := .promise state [] [] false, proto := some i.promisePrototype }

/-- A promise's [[AlreadyResolved]] record. -/
def alreadyResolvedObj (b : Bool) : Obj := { kind := .record #[.bool b], proto := none }

/-- A resolving function of a promise. -/
def resolvingObj (i : Intrinsics) (c : BuiltinClosure) : Obj :=
  { kind := .builtinClosure c, proto := some i.functionPrototype,
    props := [(.string lengthKey, .data (.number (.ofNat 1)) false false),
      (.ofString "name", .data (.string (ofString "")) false false)] }

/-- The state after NewPromiseCapability(%Promise%): the promise, its record and its resolving
functions, from `s.objs.size` on. -/
def capabilityState (s : State) : State :=
  let objs := (s.objs.push (promiseObj s.intrinsics .pending)).push (alreadyResolvedObj false)
  let objs := objs.push (resolvingObj s.intrinsics (.promiseResolve s.objs.size (s.objs.size + 1)))
  { s with objs := objs.push (resolvingObj s.intrinsics (.promiseReject s.objs.size (s.objs.size + 1))) }

/-- The capability NewPromiseCapability(%Promise%) creates at `base`. -/
def capabilityAt (base : Nat) : PromiseCapability :=
  { promise := .object base, resolve := .object (base + 2), reject := .object (base + 3) }

theorem run_newIntrinsicPromiseCapability {s : State} :
    run Builtins.Promise.newIntrinsicPromiseCapability s = (.ok (capabilityAt s.objs.size), capabilityState s) := by
  simp [Builtins.Promise.newIntrinsicPromiseCapability, Builtins.Promise.createResolvingFunctions,
    Builtins.Promise.newRecord, Builtins.Promise.createClosure, run_bind, run_map, run_allocObj, intrinsics,
    capabilityState, capabilityAt, promiseObj, alreadyResolvedObj, resolvingObj]

/-- Resolving a pending capability created at `base` with `undefined` fulfills its promise. -/
theorem run_resolve_capability {s : State} {base k : Nat} {i : Intrinsics}
    (hp : s.obj? base = some (promiseObj i .pending)) (hr : s.obj? (base + 1) = some (alreadyResolvedObj false))
    (hf : s.obj? (base + 2) = some (resolvingObj i (.promiseResolve base (base + 1)))) :
    run (callValue (callFunction (k + 1)) (.object (base + 2)) .undefined [.undefined]) s =
      (.ok .undefined, { s with
        objs := (s.objs.set! (base + 1) (alreadyResolvedObj true)).set! base (promiseObj i (.fulfilled .undefined)) }) := by
  have hr' : ({ s with objs := s.objs.setIfInBounds (base + 1) { kind := .record #[.bool true], proto := none } } :
      State).obj? base = some (promiseObj i .pending) := by
    simp [State.obj?]; exact hp
  simp [callValue, isCallable, callFunction, arg, run_bind, run_getObj hf, resolvingObj,
    Builtins.Promise.callClosure, Builtins.Promise.resolveFunction, Builtins.Promise.recordGet,
    Builtins.Promise.recordSet, Builtins.Promise.recordFields, Builtins.Promise.setRecordFields, modifyObj,
    setObj, run_getObj hr, alreadyResolvedObj, Value.sameValue, Builtins.Promise.fulfillPromise,
    Builtins.Promise.pendingPromise, Builtins.Promise.triggerPromiseReactions]
  simp [run_getObj hr', promiseObj]

/-- Rejecting a pending capability created at `base` rejects its promise. -/
theorem run_reject_capability {s : State} {base k : Nat} {i : Intrinsics} {v : Value}
    (hp : s.obj? base = some (promiseObj i .pending)) (hr : s.obj? (base + 1) = some (alreadyResolvedObj false))
    (hf : s.obj? (base + 3) = some (resolvingObj i (.promiseReject base (base + 1)))) :
    run (callValue (callFunction (k + 1)) (.object (base + 3)) .undefined [v]) s =
      (.ok .undefined, { s with
        objs := (s.objs.set! (base + 1) (alreadyResolvedObj true)).set! base (promiseObj i (.rejected v)) }) := by
  have hr' : ({ s with objs := s.objs.setIfInBounds (base + 1) { kind := .record #[.bool true], proto := none } } :
      State).obj? base = some (promiseObj i .pending) := by
    simp [State.obj?]; exact hp
  simp [callValue, isCallable, callFunction, arg, run_bind, run_getObj hf, resolvingObj,
    Builtins.Promise.callClosure, Builtins.Promise.rejectFunction, Builtins.Promise.recordGet,
    Builtins.Promise.recordSet, Builtins.Promise.recordFields, Builtins.Promise.setRecordFields, modifyObj,
    setObj, run_getObj hr, alreadyResolvedObj, Builtins.Promise.rejectPromise,
    Builtins.Promise.pendingPromise, Builtins.Promise.triggerPromiseReactions]
  simp [run_getObj hr', promiseObj]

/-- A statement list of function declarations completes normally and changes nothing. -/
theorem run_evalStmts_funDecls {env : EnvLoc} : ∀ (fs : List (String × Function)) (k : Nat) (σ : State),
    2 * fs.length < k → run (evalStmts k env (fs.map fun p => .funDecl p.1 p.2)) σ = (.ok .normal, σ)
  | [], k + 1, σ, _ => by simp [evalStmts]
  | p :: ps, k + 2 + 1, σ, h => by
    have ih := run_evalStmts_funDecls (env := env) ps (k + 2) σ (by simp at h; omega)
    simp [evalStmts, evalStmt, evalLabeled, ih]
  | p :: ps, 0, _, h | p :: ps, 1, _, h | p :: ps, 2, _, h => by simp at h <;> omega

/-- A program of one module without requests, imports or indirect exports whose body declares
ordinary functions with distinct names: its evaluation, from a world, links the module, which
allocates its environment record and binds each name to a new closure over it, and evaluates its
body, whose promise it fulfills; it ends in a world that keeps every cell of the initial state. -/
theorem evalProgram_functions {s : State} {file : String} {m : Module} {fs : List (String × Function)}
    (hw : World s) (hreq : m.requests = []) (himp : m.imports = []) (hind : m.indirectExports = [])
    (hbody : m.body = fs.map fun p => .funDecl p.1 p.2)
    (hnd : (fs.map Prod.fst).Nodup) (hnormal : ∀ p ∈ fs, IsNormalFunction p.2) :
    ∃ s' v, Converges (evalProgram · ⟨[⟨file, m, []⟩]⟩) s (.ok v, s') ∧ World s' ∧ Extends s s' ∧
      (s'.modules[0]?).bind (·.environment) = some s.envs.size ∧
      s'.env? s.envs.size = some (moduleEnvRec s.globalEnv (functionBindings s.objs.size fs)) ∧
      ∀ i (hi : i < fs.length), lookupVar s' s.envs.size fs[i].1 = some (.object (s.objs.size + 2 * i)) ∧
        ClosureAt s' (s.objs.size + 2 * i) fs[i].2 s.envs.size := by
  let tb : ThisBinding := { value := some .undefined, functionObject := none, newTarget := .undefined }
  let R₀ : EnvRec := { outer := some s.globalEnv, thisBinding := some tb }
  let r₂ : ModuleRecord := { source := m, loaded := [], status := .linking, environment := some s.envs.size }
  let s₀ : State := { s with modules := #[r₂] }
  have hw₀ : World s₀ := hw.modules _
  obtain ⟨g, _, _, _, hg, _⟩ := hw.realm.math
  have hgl := lt_of_env? hg
  have hR₀ : EnvWF s₀ s₀.envs.size R₀ := by
    refine ⟨fun o ho => ?_, fun _ h => ?_, fun b hb => ?_⟩
    · cases ho; exact hgl
    · cases h
    · cases hb
      refine ⟨fun v hv => ?_, fun f hf => ?_, trivial⟩
      · cases hv; trivial
      · cases hf
  have hinv0 : ModuleInv s₀ R₀ [] { s₀ with envs := s₀.envs.push R₀ } :=
    ⟨hw₀.pushEnv hR₀, Extends.pushEnv R₀, by simp [functionBindings, R₀, s₀, State.env?], by simp, fun i h => by simp at h, rfl⟩
  obtain ⟨σ, hloop, hinv⟩ := moduleInv_loop hw₀ fs [] _ hinv0 (by simpa using hnd) hnormal
  simp only [List.nil_append] at hinv
  have hmods : σ.modules = #[{ source := m, loaded := [], status := .linking, environment := some s.envs.size }] :=
    hinv.modules
  let r₃ : ModuleRecord := { source := m, loaded := [], status := .linked, environment := some s.envs.size }
  have hloop' : run (forIn fs PUnit.unit fun x _ => do
        declare s.envs.size x.fst true none
        let v ← makeClosure x.snd s.envs.size (ofString x.fst)
        (fun _ => ForInStep.yield PUnit.unit) <$> initializeBinding s.envs.size x.fst v)
      { s with envs := s.envs.push ⟨[], some s.globalEnv, some ⟨some .undefined, none, .undefined⟩, [], []⟩, modules := #[{ source := m, loaded := [], status := .linking, environment := some s.envs.size }] } =
      (.ok ⟨⟩, σ) := by
    simp only [bind_pure_comp] at hloop
    exact hloop
  have hlink : ∀ k, run (do loadProgram ⟨[⟨file, m, []⟩]⟩; link (k + 2) 0) s = (.ok (), { σ with modules := #[r₃] }) := by
    intro k
    simp [loadProgram, link, innerModuleLinking, initializeEnvironment, moduleEnvironment, getModule,
      modifyModule, setModule, importedModule, hreq, himp, hind, hbody, instantiateLexical, varNames_funDecls,
      lexicalNames_funDecls, functionDecls_funDecls, run_bind, run_get, run_allocEnv, run_map, run_tryCatch, hloop', hmods]
    rfl
  have hsusp := listSuspends_funDecls fs
  let n := σ.objs.size
  let r₆ : ModuleRecord := { source := m, loaded := [], status := .evaluated, environment := some s.envs.size, cycleRoot := some 0, topLevelCapability := some (capabilityAt n) }
  let ρ := capabilityState { σ with modules := #[r₆] }
  let τ : State := { ρ with objs := (ρ.objs.set! (n + 1) (alreadyResolvedObj true)).set! n (promiseObj σ.intrinsics (.fulfilled .undefined)) }
  have hp : ρ.obj? n = some (promiseObj σ.intrinsics .pending) := by
    simp only [ρ, n, capabilityState, State.obj?, Array.getElem?_push, Array.size_push]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial]
  have hr : ρ.obj? (n + 1) = some (alreadyResolvedObj false) := by
    simp only [ρ, n, capabilityState, State.obj?, Array.getElem?_push, Array.size_push]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial]
  have hf : ρ.obj? (n + 2) = some (resolvingObj σ.intrinsics (.promiseResolve n (n + 1))) := by
    simp only [ρ, n, capabilityState, State.obj?, Array.getElem?_push, Array.size_push]
    rw [ite_eq_right (by omega), ite_eq_left trivial]
  have heval : ∀ j, 2 * fs.length < j → run (evaluate (j + 2) 0) { σ with modules := #[r₃] } = (.ok (.object n), τ) := by
    intro j hj
    have hres := run_resolve_capability (k := j + 1) hp hr hf
    simp [ρ, capabilityState, n, r₆, capabilityAt] at hres
    simp [evaluate, innerModuleEvaluation, executeModule, getModule, modifyModule, setModule, importedModule,
      hreq, hbody, hsusp, run_bind, run_get, run_map, run_tryCatch, run_newIntrinsicPromiseCapability,
      run_evalStmts_funDecls _ _ _ hj, capabilityState, r₃, r₆, n, capabilityAt, hres, τ, ρ]
  -- The final state is a world that keeps the cells of `s`.
  let t₀ : State := { σ with modules := #[r₆] }
  have hσ : World σ := hinv.world
  have hpp : σ.intrinsics.promisePrototype < n := hσ.realm.promisePrototype
  have hfp : σ.intrinsics.functionPrototype < n := hσ.realm.functionPrototype
  have hw₁ : World t₀ := hσ.modules _
  let t₁ : State := { t₀ with objs := t₀.objs.push (promiseObj σ.intrinsics .pending) }
  let t₂ : State := { t₁ with objs := t₁.objs.push (alreadyResolvedObj false) }
  let t₃ : State := { t₂ with objs := t₂.objs.push (resolvingObj σ.intrinsics (.promiseResolve n (n + 1))) }
  let t₄ : State := { t₃ with objs := t₃.objs.push (resolvingObj σ.intrinsics (.promiseReject n (n + 1))) }
  have hresolving : ∀ (t : State) (c : BuiltinClosure) (l : Loc), n < l →
      ObjWF t l (resolvingObj σ.intrinsics c) := by
    intro t c l hl
    refine ⟨fun q hq => ?_, fun kp hkp => ?_, trivial⟩
    · simp only [resolvingObj, Option.some.injEq] at hq; subst hq; exact Nat.lt_trans hfp hl
    · simp only [resolvingObj, List.mem_cons, List.mem_nil_iff, or_false] at hkp
      rcases hkp with rfl | rfl <;> trivial
  have hw₂ : World t₁ := hw₁.pushObj ⟨fun q hq => by simp [promiseObj] at hq; subst hq; exact hpp,
    fun _ h => by simp [promiseObj] at h, trivial⟩
  have hw₃ : World t₂ := hw₂.pushObj ⟨fun q hq => by simp [alreadyResolvedObj] at hq,
    fun _ h => by simp [alreadyResolvedObj] at h, trivial⟩
  have hw₄ : World t₃ := hw₃.pushObj (hresolving _ _ _ (by simp only [t₂, t₁, t₀, n, Array.size_push]; omega))
  have hw₅ : World t₄ := hw₄.pushObj (hresolving _ _ _ (by simp only [t₃, t₂, t₁, t₀, n, Array.size_push]; omega))
  have hx₁ : Extends t₀ t₄ :=
    ((Extends.pushObj _).trans (Extends.pushObj _)).trans ((Extends.pushObj _).trans (Extends.pushObj _))
  have hρ : ρ = t₄ := rfl
  obtain ⟨hw₆, hx₂⟩ := World.setObj hw₁ hx₁ hw₅.cells (l := n + 1) (o := alreadyResolvedObj true)
    (by simp [t₀, n]) ⟨fun q hq => by simp [alreadyResolvedObj] at hq, fun _ h => by simp [alreadyResolvedObj] at h, trivial⟩
  obtain ⟨hw₇, hx₃⟩ := World.setObj hw₁ hx₂ hw₆.cells (l := n) (o := promiseObj σ.intrinsics (.fulfilled .undefined))
    (by simp [t₀, n]) ⟨fun q hq => by simp [promiseObj] at hq; subst hq; exact hpp, fun _ h => by simp [promiseObj] at h, trivial⟩
  have hτ : τ = { ({ t₄ with objs := t₄.objs.set! (n + 1) (alreadyResolvedObj true) } : State) with
      objs := (t₄.objs.set! (n + 1) (alreadyResolvedObj true)).set! n (promiseObj σ.intrinsics (.fulfilled .undefined)) } := rfl
  have hxs : Extends s τ := (Extends.modules (s := s) #[r₂]).trans (hinv.ext.trans ((Extends.modules _).trans (hτ ▸ hx₃)))
  have hwτ : World τ := hτ ▸ hw₇
  have henv : τ.env? s.envs.size = σ.env? s.envs.size := rfl
  refine ⟨τ, .object n, ⟨2 * fs.length + 3, fun k hk => ?_⟩, hwτ, hxs, rfl, henv.trans hinv.env, fun i hi => ⟨?_, ?_⟩⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hprog : evalProgram (j + 2) ⟨[⟨file, m, []⟩]⟩ =
        (do loadProgram ⟨[⟨file, m, []⟩]⟩; link (j + 2) 0) >>= fun _ => evaluate (j + 2) 0 := by
      simp [evalProgram, bind_assoc]
    show run (evalProgram (j + 2) _) s = _
    rw [hprog, run_bind, hlink j]
    exact heval j (by omega)
  · have hlk := functionBindings_lookup s.objs.size fs hnd i hi
    have he : τ.env? s.envs.size = some (moduleEnvRec s.globalEnv (functionBindings s.objs.size fs)) :=
      henv.trans hinv.env
    rw [lookupVar_of_env he (by simp only [moduleEnvRec, hlk]; rfl)]
    simp only [moduleEnvRec, hlk]; rfl
  · exact (hinv.closures i hi).kept ((Extends.modules _).trans (hτ ▸ hx₃)).kept

end JS.Logic
