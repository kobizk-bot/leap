import JS.Shallow.Inst

/-!
# Classes

The link of a method: a call of the method's closure with an instance of the class as its `this`
runs the method's body with that instance as the receiver (`link_method`); the caller sees the
instance's new fields (`callPost_exitM`). An instance at a location (`InstAt`) holds its fields,
has its class's prototype, and is, with its object fields, newer than the realm.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-- An instance with the fields `fs` at `l`, with the prototype `P`, newer than the realm with its
object fields and its pairs, which are neither the instance nor its object fields. -/
def InstAt (s realm : State) (l P : Loc) (fs : List (PropertyKey × SVal)) : Prop :=
  (SVal.inst fs).Holds s l ∧ (SVal.inst fs).Ok ∧ protoOf s l = some P ∧ realm.objs.size ≤ l ∧
    (∀ m ∈ (SVal.inst fs).fieldLocs s l, realm.objs.size ≤ m) ∧
    ∀ m ∈ (SVal.inst fs).frozen s l, m ≠ l ∧ m ∉ (SVal.inst fs).fieldLocs s l ∧ realm.objs.size ≤ m

/-- The method `name` on the prototype `P` of a class, in the realm: a data property of `P`, as
class definitions create it, holding the closure at `f` of the method `fn` over the class
environment `cenv`. -/
def MethodAt (realm : State) (P : Loc) (name : String) (f : Loc) (fn : Function) (cenv : EnvLoc) : Prop :=
  ∃ po, realm.obj? P = some po ∧ po.unmodelled = [] ∧
    po.ownProperty? (.string (ofString name)) = some (.data (.object f) true false true) ∧
    ∃ fo c, realm.obj? f = some fo ∧ fo.kind = .closure c ∧ c.code = .function fn ∧ c.env = cenv ∧ c.kind = .method

/-- The getter `name` on the prototype `P` of a class, in the realm: an accessor property, as class
definitions create it, whose getter is the closure at `f` of the function `fn` over `cenv`. -/
def GetterAt (realm : State) (P : Loc) (name : String) (f : Loc) (fn : Function) (cenv : EnvLoc) : Prop :=
  ∃ po, realm.obj? P = some po ∧ po.unmodelled = [] ∧
    po.ownProperty? (.string (ofString name)) = some (.accessor (.object f) .undefined false true) ∧
    ∃ fo c, realm.obj? f = some fo ∧ fo.kind = .closure c ∧ c.code = .function fn ∧ c.env = cenv ∧ c.kind = .method

theorem instProps_lookup_none {fs : List (PropertyKey × SVal)} {ls : List Loc} {k : PropertyKey}
    (hk : ∀ q ∈ fs, q.1 ≠ k) : (instProps fs ls).lookup k = none := by
  induction fs generalizing ls with
  | nil => simp [instProps]
  | cons f fs ih =>
    cases ls with
    | nil => simp [instProps]
    | cons m ls =>
      have h1 : (k == f.1) = false := beq_false_of_ne fun e => hk f (by simp) e.symm
      have := ih (ls := ls) fun q hq => hk q (by simp [hq])
      simp only [instProps, List.zip_cons_cons, List.map_cons, List.lookup, h1] at this ⊢
      exact this

section calls

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν}

/-- An instance variable as a call sees it. -/
theorem RepL.instAt {L : ν → Loc} {s : σ} {st : State} {Es : List EnvLoc} {scs : List (Scope ν)}
    (h : RepL Δ L Es scs s st) {x : ν} (hx : LiveR Δ scs x) {fs : List (PropertyKey × SVal)}
    (hfs : Vars.val s x = .inst fs) {P : Loc} (hp : (x, P) ∈ Δ.protos) : InstAt st Δ.realm (L x) P fs := by
  have hd := h.holdsR hx (by rw [hfs]; rfl)
  rw [hfs] at hd
  refine ⟨hd, ?_, h.protos _ hp hx fs hfs, ?_, fun m hm => ?_, fun m hm => ?_⟩
  rotate_left 3
  · rw [← hfs] at hm
    obtain ⟨⟨hr, -⟩, hdis⟩ := h.frozen x hx m (.inr hm)
    obtain ⟨h1, -, h3⟩ := hdis x hx (by rw [hfs]; rfl) (.inr ⟨fs, hfs⟩)
    rw [hfs] at h3
    exact ⟨h1.symm, h3, hr⟩
  · rcases hx with hx | hx
    · have := h.oks x hx; rwa [hfs] at this
    · have := (h.recv x hx).2.2.1; rwa [hfs] at this
  · rcases hx with hx | hx
    · exact (h.objs x hx (by rw [hfs]; rfl)).2.1
    · exact (h.recv x hx).2.2.2.2.1
  · rw [← hfs] at hm; exact (h.inner x hx m hm).1

/-- A method of an instance variable's class is found on the class prototype. -/
theorem RepL.getPropP_method {L : ν → Loc} {s : σ} {st : State} {Es : List EnvLoc} {scs : List (Scope ν)}
    (h : RepL Δ L Es scs s st) {x : ν} (hx : LiveR Δ scs x) {fs : List (PropertyKey × SVal)}
    (hfs : Vars.val s x = .inst fs) {P : Loc} (hp : (x, P) ∈ Δ.protos) {name : String} {f : Loc}
    {fn : Function} {cenv : EnvLoc} (hm : MethodAt Δ.realm P name f fn cenv)
    (hkey : .string (ofString name) ∉ fs.map Prod.fst) :
    getPropP st (L x) (.string (ofString name)) = some (.object f) := by
  have hkey : ∀ q ∈ fs, q.1 ≠ .string (ofString name) := fun q hq e => hkey (e ▸ List.mem_map_of_mem hq)
  obtain ⟨hd, -, hproto, -⟩ := h.instAt hx hfs hp
  obtain ⟨P', ls, hlen, ho, -⟩ := hd
  obtain ⟨po, hpo, hpu, hpm, -⟩ := hm
  have hP : P' = P := by
    simp only [protoOf, ho, Option.bind_some, recordObject, Option.some.injEq] at hproto; exact hproto
  subst hP
  have hlt : P' < L x := (h.world.cells.objs _ _ ho).proto P' rfl
  have hpo' : st.obj? P' = some po := (h.realm.obj P' (lt_of_obj? hpo)).trans hpo
  rw [getPropP, findPropertyP_proto ho (by simp [Obj.ownProperty?, recordObject, instProps_lookup_none hkey])
    (by simp [recordObject]) rfl hlt, findPropertyP_own hpo' hpm]
  rfl

/-- The closure of a method of a class, in a state that keeps the realm. -/
theorem MethodAt.closure {realm st : State} {P : Loc} {name : String} {f : Loc} {fn : Function}
    {cenv : EnvLoc} (hm : MethodAt realm P name f fn cenv) (hx : Extends realm st) :
    ∃ fo c, st.obj? f = some fo ∧ fo.kind = .closure c ∧ c.code = .function fn ∧ c.env = cenv ∧
      c.kind = .method := by
  obtain ⟨-, -, -, -, fo, c, hfo, h1, h2, h3, h4⟩ := hm
  exact ⟨fo, c, (hx.obj f (lt_of_obj? hfo)).trans hfo, h1, h2, h3, h4⟩

/-- A getter of an instance variable's class is found on the class prototype. -/
theorem RepL.findPropertyP_getter {L : ν → Loc} {s : σ} {st : State} {Es : List EnvLoc} {scs : List (Scope ν)}
    (h : RepL Δ L Es scs s st) {x : ν} (hx : LiveR Δ scs x) {fs : List (PropertyKey × SVal)}
    (hfs : Vars.val s x = .inst fs) {P : Loc} (hp : (x, P) ∈ Δ.protos) {name : String} {f : Loc}
    {fn : Function} {cenv : EnvLoc} (hm : GetterAt Δ.realm P name f fn cenv)
    (hkey : .string (ofString name) ∉ fs.map Prod.fst) :
    findPropertyP st (L x) (.string (ofString name)) = some (some (.accessor (.object f) .undefined false true)) := by
  have hkey : ∀ q ∈ fs, q.1 ≠ .string (ofString name) := fun q hq e => hkey (e ▸ List.mem_map_of_mem hq)
  obtain ⟨hd, -, hproto, -⟩ := h.instAt hx hfs hp
  obtain ⟨P', ls, hlen, ho, -⟩ := hd
  obtain ⟨po, hpo, hpu, hpm, -⟩ := hm
  have hP : P' = P := by
    simp only [protoOf, ho, Option.bind_some, recordObject, Option.some.injEq] at hproto; exact hproto
  subst hP
  have hlt : P' < L x := (h.world.cells.objs _ _ ho).proto P' rfl
  have hpo' : st.obj? P' = some po := (h.realm.obj P' (lt_of_obj? hpo)).trans hpo
  rw [findPropertyP_proto ho (by simp [Obj.ownProperty?, recordObject, instProps_lookup_none hkey])
    (by simp [recordObject]) rfl hlt, findPropertyP_own hpo' hpm]

theorem GetterAt.closure {realm st : State} {P : Loc} {name : String} {f : Loc} {fn : Function}
    {cenv : EnvLoc} (hm : GetterAt realm P name f fn cenv) (hx : Extends realm st) :
    ∃ fo c, st.obj? f = some fo ∧ fo.kind = .closure c ∧ c.code = .function fn ∧ c.env = cenv ∧
      c.kind = .method := by
  obtain ⟨-, -, -, -, fo, c, hfo, h1, h2, h3, h4⟩ := hm
  exact ⟨fo, c, (hx.obj f (lt_of_obj? hfo)).trans hfo, h1, h2, h3, h4⟩

/-- A getter read: the call of the getter with the object as its `this`. -/
theorem evalExpr_member_getter {s : State} {env : EnvLoc} {obj : Expr} {key : String} {l f : Loc}
    {set : Value} {en co : Bool} {Q : Post Value} (hobj : evalP s env obj = some (.object l))
    (hfind : findPropertyP s l (.string (ofString key)) = some (some (.accessor (.object f) set en co)))
    (h : Total (callFunction · (.object f) (.object l) []) Q s) :
    Total (evalExpr · env (.member obj key)) Q s := by
  apply Total.of_succ
  change Total (fun k => evalExpr k env obj >>= fun b => getMember (callFunction k) b (.string (ofString key))) Q s
  apply Total.bind
  refine ⟨_, evalP_converges obj hobj, ?_⟩
  obtain ⟨o, ⟨k₀, hk⟩, hq⟩ := h
  refine ⟨o, ⟨k₀, fun k hk' => ?_⟩, hq⟩
  rw [← hk k hk']
  simp [getMember, run_bind, run_toPropertyKey (v := .string (ofString key)) rfl, getV, getPropOf, objGet,
    run_findProperty hfind, propertyValue]

theorem MethodAt.callable {realm st : State} {P : Loc} {name : String} {f : Loc} {fn : Function}
    {cenv : EnvLoc} (hm : MethodAt realm P name f fn cenv) (hx : Extends realm st) :
    Callable st (.object f) := by
  obtain ⟨fo, c, hfo, hk, -⟩ := hm.closure hx
  exact ⟨f, fo, rfl, hfo, Or.inl ⟨c, hk⟩⟩

variable {ρ : Type} [Ret ρ] {scs : List (Scope ν)}

/-- A call of a method of the object an expression without effects evaluates to: the callee's call
behaves as the shallow computation `m`. -/
theorem simE_method {α : Type} [Enc α] {recvE : Expr} {name : String} {args : List ArrayElem}
    {m : σ → Option (α × σ)}
    (h : ∀ L E es s st a s', RepL Δ L (E :: es) scs s st → m s = some (a, s') →
      ∃ xl fv, evalP st E recvE = some (.object xl) ∧ getPropP st xl (.string (ofString name)) = some fv ∧
        ArgsK E st args fun vs st1 => Callable st1 fv ∧
          Total (callFunction · fv (.object xl) vs)
            ⟨fun v st' => v = Enc.enc a ∧ Enc.ok a ∧ RepL Δ L (E :: es) scs s' st', fun _ _ => False⟩ st1) :
    SimE Δ scs (.call (.member recvE name) args) m := by
  intro L E es s st a s' hr hm
  obtain ⟨xl, fv, hx, hf, hargs⟩ := h L E es s st a s' hr hm
  exact evalExpr_call_memberP hx hf hargs.evalArgs

/-- A read of a getter of the object an expression without effects evaluates to: the getter's call
behaves as the shallow computation `m`. -/
theorem simE_getter {α : Type} [Enc α] {recvE : Expr} {name : String} {m : σ → Option (α × σ)}
    (h : ∀ L E es s st a s', RepL Δ L (E :: es) scs s st → m s = some (a, s') →
      ∃ xl f, evalP st E recvE = some (.object xl) ∧
        findPropertyP st xl (.string (ofString name)) = some (some (.accessor (.object f) .undefined false true)) ∧
        Total (callFunction · (.object f) (.object xl) [])
          ⟨fun v st' => v = Enc.enc a ∧ Enc.ok a ∧ RepL Δ L (E :: es) scs s' st', fun _ _ => False⟩ st) :
    SimE Δ scs (.member recvE name) m := by
  intro L E es s st a s' hr hm
  obtain ⟨xl, f, hx, hf, ht⟩ := h L E es s st a s' hr hm
  exact evalExpr_member_getter hx hf ht

/-- A method call statement. -/
theorem sim_method_stmt {recvE : Expr} {name : String} {args : List ArrayElem} {m : σ → Option σ}
    (h : ∀ L E es s st s', RepL Δ L (E :: es) scs s st → m s = some s' →
      ∃ xl fv, evalP st E recvE = some (.object xl) ∧ getPropP st xl (.string (ofString name)) = some fv ∧
        ArgsK E st args fun vs st1 => Callable st1 fv ∧
          Total (callFunction · fv (.object xl) vs) ⟨fun _ st' => RepL Δ L (E :: es) scs s' st', fun _ _ => False⟩ st1)
    (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ scs (.expr (.call (.member recvE name) args)) (SM.step m) scs A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  have hstep : (SM.step (ρ := ρ) m) s = .ok () s' := by simp [SM.step, hs']
  rw [hstep]
  obtain ⟨xl, fv, hx, hf, hargs⟩ := h L E es s st s' hr hs'
  exact evalStmt_labeled (evalLabeled_expr (evalExpr_call_memberP hx hf (hargs.mono fun vs st1 _ _ _ ⟨hc, ht⟩ =>
    ⟨hc, Total.mono ht (fun _ st' h => ⟨L, h⟩) (fun _ _ h => h.elim)⟩).evalArgs))

/-- A call whose postcondition is the callee's `CallPost` writing the instance variable `x` keeps
the representation with the shallow state `s'`, where `x` holds the new fields. -/
theorem RepL.ofInstCall {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st : State}
    (h : RepL Δ L Es scs s st) {x : ν} (hx : LiveR Δ scs x) (hwr : x ∈ Δ.writable)
    {fs : List (PropertyKey × SVal)} (hfs : Vars.val s x = .inst fs)
    {fs' : List (PropertyKey × SVal)} {s' : σ} (hx' : Vars.val s' x = .inst fs')
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y) (hnorecs : ∀ y rs, Vars.val s y ≠ .records rs)
    (hxin : ∀ y, LiveR Δ scs y → y ≠ x → L x ∉ (Vars.val s y).inner st (L y))
    {fv thisV : Value} {vs : List Value} {ret Q : Value → State → Prop} {sh : List Loc}
    (hsh : ∀ m ∈ sh, m ≠ L x → (Δ.realm.objs.size ≤ m ∧ (Δ.s₀.objs.size ≤ m ∨ m ∈ Δ.pins.map Prod.snd ∨ m ∈ Δ.shared)) ∧
      ∀ y, LiveR Δ scs y → y ≠ x → (Vars.val s y).isObj = true → (y ∈ Δ.writable ∨ ∃ fs, Vars.val s y = .inst fs) →
        L y ≠ m ∧ m ∉ (Vars.val s y).inner st (L y) ∧ m ∉ (Vars.val s y).fieldLocs st (L y))
    (hq : ∀ v st', ret v st' → RepL Δ L Es scs s' st' → Q v st')
    {host : HostState} (ht : Total (callFunction · fv thisV vs) (CallPost st Δ.realm [(L x, .inst fs')] sh ret False host) st)
    (hhost : host = hostOf Δ.s₀.host (Vars.rand s')) :
    Total (callFunction · fv thisV vs) ⟨Q, fun _ _ => False⟩ st := by
  refine Total.mono ht (fun v st' ⟨hret, hw, hrx, hk, hd, hh⟩ => hq v st' hret ?_) (fun _ _ h => h.1)
  obtain ⟨hd, hok, hprov, hz⟩ := hd _ (List.mem_singleton_self _)
  refine h.afterInstCall hx hwr hfs hx' hother hok hnorecs hxin hw hrx ?_ hd ?_ (ext := sh)
    (fun m hm => by
      obtain ⟨h1, h2, -, h4⟩ := hz m hm
      exact ⟨h1, h2, h4.elim (fun h => .inl h) (fun h => .inr (.inr h))⟩) hsh (hh.trans hhost)
  · exact hk.mono fun l hl => by simpa [ownedLocs, SVal.fieldLocs] using hl
  · intro m hm
    rcases hprov m hm with h1 | h1
    · exact .inl h1
    · exact .inr (by simpa [SVal.fieldLocs] using h1)

end calls

section link

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ]

/-- A call of a method whose body simulates `m` from the shallow state `s₀` of its receiver `r`, an
instance at `thisL`, and its arguments, which hold no instances and none of the receiver's
objects. -/
theorem link_method {s realm : State} {l : Loc} {o : Obj} {cl : Closure} {body : List Stmt}
    {frozenVars : List ν} {shared : List Loc}
    (hw : World s) (hrw : World realm) (hrx : Extends realm s)
    (ho : s.obj? l = some o) (hk : o.kind = .closure cl) (params lex : Scope ν)
    (hc : SimpleCall cl (params.map fun sl => VarNames.name sl.var) body)
    (hp : ∀ sl ∈ params, sl.init = true ∧ sl.mutable = true)
    (hlex : lexicalNames body = lex.map fun sl => (VarNames.name sl.var, sl.mutable))
    (hlinit : ∀ sl ∈ lex, sl.init = false)
    (hnd : ("arguments" :: "this" :: names [params ++ lex]).Nodup)
    (L : ν → Loc) (s₀ : σ) (owned : List Loc) (pins : List (ν × Loc)) (writable : List ν)
    (hpins : ∀ p ∈ pins, L p.1 = p.2)
    {r : ν} (hname : VarNames.name r = "this") {thisL P : Loc} {fs : List (PropertyKey × SVal)}
    (hfs : Vars.val s₀ r = .inst fs) (hrl : L r = thisL) (hinst : InstAt s realm thisL P fs)
    (hown : r ∈ writable → thisL ∈ owned ∧ ∀ m ∈ (SVal.inst fs).fieldLocs s thisL, m ∈ owned)
    (hoks : ∀ sl ∈ params, (Vars.val s₀ sl.var).Ok)
    (hobjs : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = true →
      (Vars.val s₀ sl.var).Holds s (L sl.var) ∧ realm.objs.size ≤ L sl.var ∧
        (sl.var ∈ writable → L sl.var ∈ owned) ∧ (sl.var, L sl.var) ∈ pins)
    (hdistinct : ∀ x ∈ params, ∀ y ∈ params, (Vars.val s₀ x.var).isObj = true →
      (Vars.val s₀ y.var).isObj = true → x.var ≠ y.var → (x.var ∈ writable ∨ y.var ∈ writable) →
        L x.var ≠ L y.var)
    (hflat : ∀ sl ∈ params, ∀ fs, Vars.val s₀ sl.var ≠ .inst fs)
    (hsep : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = true →
      L sl.var ≠ thisL ∧ L sl.var ∉ (SVal.inst fs).fieldLocs s thisL)
    (hpsep : ∀ sl ∈ params, ∀ k ∈ (SVal.inst fs).fieldLocs s thisL, k ∉ (Vars.val s₀ sl.var).inner s (L sl.var))
    (hnest : ∀ x ∈ params, ∀ m ∈ (Vars.val s₀ x.var).inner s (L x.var), realm.objs.size ≤ m ∧ x.var ∉ writable ∧
      ∀ y ∈ params, (Vars.val s₀ y.var).isObj = true → y.var ∈ writable →
        L y.var ≠ m ∧ m ∉ (Vars.val s₀ y.var).inner s (L y.var))
    (hfv : ∀ sl ∈ params, sl.var ∉ frozenVars) (hfvr : r ∉ frozenVars)
    (hpz : ∀ sl ∈ params, (Vars.val s₀ sl.var).frozen s (L sl.var) = [])
    (hshr : ∀ m ∈ (SVal.inst fs).frozen s thisL, m ∈ shared)
    (hrz : ∀ m ∈ (SVal.inst fs).frozen s thisL, ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = true →
      sl.var ∈ writable → L sl.var ≠ m ∧ m ∉ (Vars.val s₀ sl.var).inner s (L sl.var))
    (hhost : HostRep s (Vars.rand s₀) s)
    {m : SM σ ρ Unit} {scN : Scope ν}
    (hbody : Sims (fnCtxR s realm l cl (.object thisL) (some r) [(r, P)] owned pins writable frozenVars shared) [params ++ lex]
      body m [scN] (FnA params))
    {α : Type} {onRet : ρ → σ → Option α} {onOk : σ → Option α} {a : α} (hm : runModel m s₀ onRet onOk = some a)
    {Q : Post Value}
    (hret : ∀ r' s', onRet r' s' = some a → ∀ L sc st' w, sc.take params.length = params →
      RepL (fnCtxR s realm l cl (.object thisL) (some r) [(r, P)] owned pins writable frozenVars shared) L [s.envs.size] [sc] s' st' →
        Ret.rel s (pins.map Prod.snd) r' w st' → Q.ok w st')
    (hthrow : ∀ r' s', onRet r' s' = some a → Ret.thrown r' → ∀ L sc st' w, sc.take params.length = params →
      RepL (fnCtxR s realm l cl (.object thisL) (some r) [(r, P)] owned pins writable frozenVars shared) L [s.envs.size] [sc] s' st' →
        Q.throw w st')
    (hok : ∀ s', onOk s' = some a → ∀ L st',
      RepL (fnCtxR s realm l cl (.object thisL) (some r) [(r, P)] owned pins writable frozenVars shared) L [s.envs.size] [scN] s' st' →
        Q.ok .undefined st') :
    Total (callFunction · (.object l) (.object thisL) (params.map fun sl => (Vars.val s₀ sl.var).enc (L sl.var))) Q s := by
  obtain ⟨hd, hok', hproto, hrealm, hinner, hzself⟩ := hinst
  have hlt : thisL < s.objs.size := hd.lt rfl
  have hlive : ∀ x, Live [params ++ lex] x → ∃ sl ∈ params, sl.var = x := by
    rintro x ⟨sl, hsl, rfl, hi⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hsl
    rcases hsl with hsl | hsl
    · exact ⟨sl, hsl, rfl⟩
    · rw [hlinit sl hsl] at hi; cases hi
  have hpinner : ∀ sl ∈ params, ∀ (st : State) l, (Vars.val s₀ sl.var).fieldLocs st l = [] := by
    intro sl hsl st l
    cases hv : Vars.val s₀ sl.var with
    | inst fs' => exact absurd hv (hflat sl hsl fs')
    | _ => rfl
  have hfsi : (Vars.val s₀ r).fieldLocs s (L r) = (SVal.inst fs).fieldLocs s thisL := by rw [hfs, hrl]
  refine link_runR (thisV := .object thisL) hw hrw hrx hlt ho hk params lex hc hp hlex hlinit hnd L s₀ owned pins
    writable hpins hoks hobjs hdistinct hnest ?_ ?_ ?_ ?_ hhost hbody hm hret hthrow hok
  · intro r' hr'
    cases hr'
    refine ⟨hname, ⟨fs, hfs⟩, by rw [hfs]; exact hok', by rw [hfs, hrl]; exact hd, by rw [hrl]; exact hrealm,
      fun hwr => .inr (by rw [hrl]; exact (hown hwr).1), fun y hy hoy => ?_, fun p hp => by cases hp⟩
    obtain ⟨sl, hsl, rfl⟩ := hlive y hy
    rw [hrl]; exact (hsep sl hsl hoy).1
  · rintro x (hx | hx) k hk'
    · obtain ⟨sl, hsl, rfl⟩ := hlive x hx
      rw [hpinner sl hsl] at hk'; cases hk'
    · cases hx
      rw [hfsi] at hk'
      refine ⟨hinner k hk', fun hwr => .inr ((hown hwr).2 k hk'), fun y hy hoy => ?_, fun y hy hne => ?_,
        fun p hp => (by cases hp), fun y hy => ?_⟩
      rotate_left 2
      · rcases hy with hy | hy
        · obtain ⟨sl, hsl, rfl⟩ := hlive y hy
          exact hpsep sl hsl k hk'
        · cases hy; rw [hfs]; exact List.not_mem_nil
      · rcases hy with hy | hy
        · obtain ⟨sl, hsl, rfl⟩ := hlive y hy
          exact fun e => (hsep sl hsl hoy).2 (e ▸ hk')
        · cases hy; rw [hrl]; exact fun e => hd.fieldLocs_ne hk' e.symm
      · rcases hy with hy | hy
        · obtain ⟨sl, hsl, rfl⟩ := hlive y hy
          rw [hpinner sl hsl]; exact List.not_mem_nil
        · cases hy; exact absurd rfl hne
  · intro p hp hx fs' hfs'
    have hp' : p = (r, P) := by simpa [fnCtxR] using hp
    subst hp'
    rw [hrl]; exact hproto
  · -- the pairs: the receiver's, lent by the caller
    have hrecvR : ∀ y, LiveR (fnCtxR s realm l cl (.object thisL) (some r) [(r, P)] owned pins writable frozenVars shared)
        [params ++ lex] y → (∃ sl ∈ params, sl.var = y) ∨ y = r := by
      rintro y (hy | hy)
      · exact .inl (hlive y hy)
      · cases hy; exact .inr rfl
    intro x hx m hm
    have hxr : x = r := by
      rcases hrecvR x hx with ⟨sl, hsl, rfl⟩ | hxr
      · rcases hm with ⟨hm, -, -⟩ | hm
        · exact absurd hm (hfv sl hsl)
        · rw [hpz sl hsl] at hm; cases hm
      · exact hxr
    subst hxr
    have hm' : m ∈ (SVal.inst fs).frozen s thisL := by
      rcases hm with ⟨hm, -, -⟩ | hm
      · exact absurd hm hfvr
      · rw [hfs, hrl] at hm; exact hm
    obtain ⟨hne, hnf, hr⟩ := hzself m hm'
    refine ⟨⟨hr, .inr (.inr (hshr m hm'))⟩, fun y hy hoy hwy => ?_⟩
    rcases hrecvR y hy with ⟨sl, hsl, rfl⟩ | rfl
    · have hwy' : sl.var ∈ writable := hwy.resolve_right fun ⟨fs', hfs'⟩ => hflat sl hsl fs' hfs'
      obtain ⟨h1, h2⟩ := hrz m hm' sl hsl hoy hwy'
      exact ⟨h1, h2, by rw [hpinner sl hsl]; exact List.not_mem_nil⟩
    · rw [hfs, hrl]; exact ⟨hne.symm, by simp [SVal.inner], hnf⟩

end link

section client

/-- An instance after a call of a method that writes it: it holds the fields the call leaves. -/
theorem InstAt.ofCallPost {s realm st' : State} {l P : Loc} {fs fs' : List (PropertyKey × SVal)}
    {ret : Value → State → Prop} {host : HostState} {v : Value} {sh : List Loc} (h : InstAt s realm l P fs)
    (hp : (CallPost s realm [(l, .inst fs')] sh ret False host).ok v st') :
    InstAt st' realm l P fs' ∧ ret v st' ∧ World st' ∧ Extends realm st' ∧
      KeepsBut s st' (ownedLocs s [(l, .inst fs')]) := by
  obtain ⟨hret, hw, hx, hk, hd, -⟩ := hp
  obtain ⟨hd', hok, hprov, hz⟩ := hd _ (List.mem_singleton_self _)
  obtain ⟨hd, -, hproto, hrealm, hinner, -⟩ := h
  have hl : l < s.objs.size := hd.lt rfl
  refine ⟨⟨hd', hok, by rw [hk.proto l hl]; exact hproto, hrealm, fun m hm => ?_,
    fun m hm => ⟨(hz m hm).1, (hz m hm).2.1, (hz m hm).2.2.1⟩⟩, hret, hw, hx, hk⟩
  rcases hprov m hm with h1 | h1
  · exact Nat.le_trans (Nat.le_trans hrealm (Nat.le_of_lt hl)) h1
  · exact hinner m (by simpa [SVal.fieldLocs] using h1)

/-- An instance after a call that writes no object it holds. -/
theorem InstAt.ofCallPost_nil {s realm st' : State} {l P : Loc} {fs : List (PropertyKey × SVal)}
    {ret : Value → State → Prop} {host : HostState} {v : Value} {sh : List Loc} (h : InstAt s realm l P fs)
    (hp : (CallPost s realm [] sh ret False host).ok v st') :
    InstAt st' realm l P fs ∧ ret v st' ∧ World st' ∧ Extends realm st' ∧ Extends s st' := by
  obtain ⟨hret, hw, hx, hk, -, -⟩ := hp
  have hx' : Extends s st' := KeepsBut.extends_nil (by simpa [ownedLocs] using hk)
  obtain ⟨hd, hok, hproto, hrealm, hinner, hz⟩ := h
  have hl : l < s.objs.size := hd.lt rfl
  refine ⟨⟨hd.kept hx'.kept, hok, by rw [protoOf, hx'.obj l hl]; exact hproto, hrealm, fun m hm => ?_,
    fun m hm => ?_⟩, hret, hw, hx, hx'⟩
  · rw [SVal.fieldLocs_kept (hx'.obj l hl)] at hm
    exact hinner m hm
  · rw [SVal.frozen_kept hd hx'.kept] at hm
    rw [SVal.fieldLocs_kept (hx'.obj l hl)]
    exact hz m hm

end client

section exit

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

/-- The caller's view of a method's exit: the objects `ws` the method writes, its receiver and
array parameters, pinned to the caller's locations, hold their final contents, the receiver's
object fields new objects or ones it had. -/
theorem callPost_exitM {s realm : State} {l : Loc} {cl : Closure} {thisV : Value} {r : ν} {P : Loc}
    {owned : List Loc} {pins : List (ν × Loc)} {writable : List ν} {params : Scope ν} {L : ν → Loc}
    {frozenVars : List ν} {shared : List Loc} {sc : Scope ν} {s' : σ} {st' : State}
    (h : RepL (fnCtxR s realm l cl thisV (some r) [(r, P)] owned pins writable frozenVars shared) L [s.envs.size] [sc] s' st')
    (hpre : sc.take params.length = params) (ws : List (ν × Loc))
    (hw : ∀ p ∈ ws, p ∈ pins ∧ p.1 ∈ writable)
    (hlive : ∀ p ∈ ws, (p.1 = r ∨ ∃ sl ∈ params, sl.var = p.1 ∧ sl.init = true) ∧ (Vars.val s' p.1).isObj = true)
    (hflat : ∀ p ∈ ws, p.1 ≠ r → ∀ fs, Vars.val s' p.1 ≠ .inst fs)
    (howned : ∀ x ∈ owned, x ∈ ownedLocs s (ws.map fun p => (p.2, Vars.val s' p.1)))
    {ret : Value → State → Prop} {v : Value} (hret : ret v st') :
    (CallPost s realm (ws.map fun p => (p.2, Vars.val s' p.1)) (pins.map Prod.snd ++ shared) ret False
      (hostOf s.host (Vars.rand s'))).ok v st' := by
  have hliveR : ∀ p ∈ ws, LiveR (fnCtxR s realm l cl thisV (some r) [(r, P)] owned pins writable frozenVars shared) [sc] p.1 := by
    intro p hp
    rcases (hlive p hp).1 with he | ⟨sl, hsl, hv, hi⟩
    · exact .inr (by simp [fnCtxR, he])
    · refine .inl ⟨sl, ?_, hv, hi⟩
      rw [← hpre] at hsl
      simpa using List.mem_of_mem_take hsl
  have hpin : ∀ p ∈ ws, L p.1 = p.2 := fun p hp => h.pins p (hw p hp).1
  refine ⟨hret, h.world, h.realm, h.keeps.mono howned, fun q hq => ?_, h.host⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  have hd := h.holdsR (hliveR p hp) (hlive p hp).2
  rw [hpin p hp] at hd
  have hok : (Vars.val s' p.1).Ok := by
    rcases hliveR p hp with hl | hl
    · exact h.oks p.1 hl
    · exact (h.recv p.1 hl).2.2.1
  refine ⟨hd, hok, fun m hm => ?_, fun m hm => ?_⟩
  rotate_left
  · rw [← hpin p hp] at hm ⊢
    obtain ⟨⟨hr, hpv⟩, hdis⟩ := h.frozen p.1 (hliveR p hp) m (.inr hm)
    obtain ⟨h1, -, h3⟩ := hdis p.1 (hliveR p hp) (hlive p hp).2 (.inl (hw p hp).2)
    refine ⟨h1.symm, h3, hr, ?_⟩
    rcases hpv with hpv | hpv | hpv
    · exact .inl hpv
    · exact .inr (List.mem_append_left _ hpv)
    · exact .inr (List.mem_append_right _ hpv)
  rw [← hpin p hp] at hm
  obtain ⟨-, h2, h3, -⟩ := h.inner p.1 (hliveR p hp) m hm
  rcases h2 (hw p hp).2 with h' | h'
  · exact .inl h'
  · right
    have h'' := howned m h'
    simp only [ownedLocs, List.mem_flatMap, List.mem_map, List.mem_cons] at h''
    obtain ⟨_, ⟨q, hq', rfl⟩, h''⟩ := h''
    rcases h'' with e | hmq
    · exact absurd (by rw [hpin q hq']; exact e.symm) (h3 q.1 (hliveR q hq') (hlive q hq').2)
    · -- the only instance written is the receiver
      have hrq : q.1 = r := by
        by_cases hne : q.1 = r
        · exact hne
        · exfalso
          cases hv : Vars.val s' q.1 with
          | inst fs => exact hflat q hq' hne fs hv
          | _ => simp [hv, SVal.fieldLocs] at hmq
      have hrp : p.1 = r := by
        by_cases hne : p.1 = r
        · exact hne
        · exfalso
          cases hv : Vars.val s' p.1 with
          | inst fs => exact hflat p hp hne fs hv
          | _ => simp [hv, SVal.fieldLocs] at hm
      have hqp : q.2 = p.2 := by rw [← hpin q hq', ← hpin p hp, hrq, hrp]
      rw [hqp] at hmq
      rw [show Vars.val s' q.1 = Vars.val s' p.1 by rw [hrq, hrp]] at hmq
      cases hv : Vars.val s' p.1 with
      | inst fs => rw [hv] at hmq; simpa [SVal.fieldLocs] using hmq
      | _ => simp [hv, SVal.fieldLocs] at hm

end exit

end JS.Shallow
